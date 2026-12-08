#!/usr/bin/env python3
"""The case runner and judge of misc/rocqchk_crafted.sh: run each row of cases.tsv and print
`ok <id>`, `FAIL <id> (path <paths>): <what differs>` or `skipped <id>`, then
`cases: <run> run, <ok> ok, <seconds> s`. Exit 1 when a row FAILs, else 0.

  runner.py --cases FILE --trees DIR --work DIR --out DIR --repro DIR --rc ROCQCHK --rq ROCQ --coqlib DIR
            --ocaml-version V --native yes|no --start EPOCH --max-int N

cases.tsv: one row per line, `#` lines are comments; tab-separated fields
  id  paths  template  expect  what
paths are the decision paths (W1-W13, H). The template is the command, split on spaces:
  @RC@ @RQ@                   rocqchk and rocq
  @TREE:<t>@                  the directory of tree <t> (misc/rocqchk_crafted.sh makes the trees)
  @TFILE:<t>:<file>@          a file of tree <t>
  @REQ:<constant>@            a -statement-report request file, its one line `req <constant> -`
  @CMP:<t>:<theorem>:<f>,...@ -compare <config> -challenge <case>/challenge -compare-out <case>/out.json: the
                              challenge holds the listed files of tree <t>, the config names <theorem>, pins each
                              file's sha256, pre-checks Corelib.Init.Prelude at its sha256 and tolerates
                              indices-not-mattering on Corelib.Init.Logic.eq (as misc/compare.sh writes it)
and leading tokens that set how it runs: @AS:fit+1@ (an address-space limit: the smallest whole GiB in which the
row's honest control, expect's `control`, checks, plus 1 GiB, searched as misc/rocqchk_lazyopaque.sh case (v)
searches it), @CWD:<t>@ (run in tree <t>; default the case's own directory).

expect is a JSON object; every key it holds is a check (texts may hold @TREE:<t>@, @CHAL@ (the case's challenge
directory), @CASE@, @REPRO@ (where repro/make_inputs.py built the reproducer's inputs, whose source paths
Validate's dump prints), @OCAMLV@ (the build's OCaml version), and @MAXINT@ and @MININT@ (max_int and min_int of
the OCaml that runs edit.ml: --max-int N, and -N - 1)):
  exit        the exit status
  last        the last `Fatal Error:` line, exactly
  worker      a `Fatal Error:` line that is exactly this (the worker's refusal at -j 2), and the last one is the
              main process's `Worker process PID exited with code 1` (pid masked, the code followed by a space or
              the line's end, as misc/rocqchk_lazyopaque.sh compares it)
  while       a line of a worker's block that is exactly `while checking the opaque proof of ...` (one line)
  block       the last fatal block (its `Fatal Error:` line and the indented lines after it), every run of
              spaces and newlines read as one space, is exactly this
  nofatal     no `Fatal Error:` line
  notices     the progress notices (`Ordered list:` and its names, `Checking library:`, `Admitting library:`,
              `Modules were successfully checked`, then the CONTEXT SUMMARY) are exactly these lines
  output      the whole output is exactly this
  verdict     the -compare-out file is exactly this; noverdict: there is none
  noreport    no `Warning: Statement report` line and no `END STATEMENT REPORT` line
  contains    the output (spaces and newlines read as above) holds this; noanomaly: no `Anomaly` in it;
              noerror: no line that begins `Error`
  scan        {"on": "ref"|"last"|"output", "drop": [paths]}: the message (the block of the refusal line, the
              last fatal block, or the whole output) holds only 0x0A and 0x20-0x7E once the paths are removed;
              "ref" scans the last fatal block when no block is the expected refusal, and nothing when the run
              prints no fatal line
  context     the lines from `Context:` to the one before the next `Fatal Error:` are these, digests masked
              and spaces and newlines left out (Validate's dump, which stays as at the base; where its Format
              boxes break lines follows the width of the paths it prints)
  native      the row needs the native compiler: `skipped <id>` on a build without it
  large_file  only near-maximum sparse-file rows: `skipped <id>` if all unmade trees have `skipped: <reason>`
              status (tmpfs unavailable or the filesystem refused extension); missing/FAILED trees still FAIL
  control     the honest control of an @AS:fit+1@ row

A FAIL reason names what differs in words: no exit code, signal, time, pid or address, so a run repeats it.
Every run: timeout --foreground 60 (seconds), stack 8 MiB, stdin /dev/null, stdout and stderr together into
<out>/<id>.out, none of OCAMLRUNPARAM and the ROCQCHK_* debug variables (the graders' form). Beside the output,
<out>/<id>.exit holds its exit status (the number, the signal's name or `timeout`) and <out>/<id>.verdict the
-compare-out file when the run wrote one (the grading trace reads them).
"""
import argparse
import hashlib
import json
import os
import re
import resource
import shutil
import signal
import subprocess
import sys
import time

GIB = 1048576  # KiB, the unit of ulimit -v
STACK_KIB = 8192
LIMIT = 60  # seconds, the time limit of every run
UNSET = ("OCAMLRUNPARAM", "ROCQCHK_OPAQUE_AT", "ROCQCHK_INTERN_AT", "ROCQCHK_CHECK_AT",
         "ROCQCHK_COOK_CROSS_CHECK", "ROCQCHK_INDMERGE_CROSS_CHECK")
FATAL = "Fatal Error:"
WORKER_PID = re.compile(r"Worker process [0-9]+")
WORKER_LAST = re.compile(r"^Fatal Error: Worker process PID exited with code 1( |$)")
WHITE = re.compile(r"[ \n]+")
STRING = re.compile(r'"(?:[^"\\]|\\(?:[0-9]{3}|.))*"')
TOKEN = re.compile(r"@(TREE:[A-Za-z0-9_.+-]+|CHAL|CASE|REPRO|OCAMLV|MAXINT|MININT)@")


# --- text helpers (genrepocases.py, which writes cases.tsv, uses the same ones)

def normalize(s):
    """s with every run of spaces and newlines one space, and none at either end."""
    return WHITE.sub(" ", s).strip(" ")


def fatal_blocks(lines):
    """Each `Fatal Error:` line with the indented lines after it."""
    out = []
    for i, ln in enumerate(lines):
        if ln.startswith(FATAL):
            j = i + 1
            while j < len(lines) and lines[j].startswith(" "):
                j += 1
            out.append(lines[i:j])
    return out


def context_lines(lines):
    """The lines from the first `Context:` line to the one before the next `Fatal Error:` line, or None."""
    for i, ln in enumerate(lines):
        if ln.startswith("Context:"):
            j = i
            while j < len(lines) and not lines[j].startswith(FATAL):
                j += 1
            return lines[i:j]
    return None


def mask_digests(line):
    """A string literal of Validate's dump that stands for 16 bytes, one of them outside 0x20-0x7E (an MD5, which
    differs from one build to another), becomes "<digest>"."""
    def one(m):
        body, n, odd, k = m.group(0)[1:-1], 0, False, 0
        while k < len(body):
            if body[k] == "\\":
                if body[k + 1:k + 4].isdigit() and len(body[k + 1:k + 4]) == 3:
                    v = int(body[k + 1:k + 4])
                    odd = odd or not 0x20 <= v <= 0x7E
                    k += 4
                else:
                    odd = odd or body[k + 1] in "ntrb"
                    k += 2
            else:
                k += 1
            n += 1
        return '"<digest>"' if n == 16 and odd else m.group(0)
    return STRING.sub(one, line)


def notices(lines):
    """The progress notices of a run and the CONTEXT SUMMARY that ends it."""
    out, i = [], 0
    while i < len(lines):
        ln = lines[i]
        if ln.startswith("Ordered list:"):
            out.append(ln)
            i += 1
            while i < len(lines) and lines[i].startswith("  ") and lines[i].strip():
                out.append(lines[i])
                i += 1
            continue
        if ln.startswith(("Checking library: ", "Admitting library: ", "Modules were successfully checked")):
            out.append(ln)
        elif ln.startswith("CONTEXT SUMMARY"):
            rest = lines[i:]
            while rest and not rest[-1].strip():
                rest = rest[:-1]
            return out + rest
        i += 1
    return out


def outside(s):
    """Whether s holds a character outside 0x0A and 0x20-0x7E."""
    return any(not (c == "\n" or " " <= c <= "~") for c in s)


# --- running a case

def lat(path):
    """A path as it reads in an output decoded as latin-1."""
    return os.fsencode(path).decode("latin-1")


class Ctx:
    def __init__(self, a, cid):
        self.a = a
        self.cdir = os.path.join(a.work, cid)
        self.chal = os.path.join(self.cdir, "challenge")
        self.verdict = os.path.join(self.cdir, "out.json")

    def tree(self, t):
        return os.path.realpath(os.path.join(self.a.trees, t))

    def expand(self, s):
        def one(m):
            k = m.group(1)
            if k.startswith("TREE:"):
                return lat(self.tree(k[5:]))
            return {"CHAL": lat(self.chal), "CASE": lat(self.cdir), "REPRO": lat(self.a.repro),
                    "OCAMLV": self.a.ocaml_version, "MAXINT": str(self.a.max_int),
                    "MININT": str(-self.a.max_int - 1)}[k]
        return TOKEN.sub(one, s)


def sha256(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""):
            h.update(b)
    return h.hexdigest()


def prelude(coqlib):
    for p in ("theories/Corelib/Init/Prelude.vo", "theories/Init/Prelude.vo"):
        if os.path.isfile(os.path.join(coqlib, p)):
            return os.path.join(coqlib, p)
    return None


def trees_of(template):
    return re.findall(r"@(?:TREE|TFILE|CMP):([A-Za-z0-9_.+-]+)[:@]", template)


def tree_problems(a, template):
    """[(tree, status)] for every unmade tree the template reads; missing status is a failure, not a skip."""
    problems = []
    for t in dict.fromkeys(trees_of(template)):
        try:
            with open(os.path.join(a.trees, t, "forge.status")) as f:
                st = f.read().strip()
        except OSError:
            st = ""
        if not (st == "honest" or st.startswith("ok:")):
            problems.append((t, st))
    return problems


def expand_template(template, ctx):
    """(argv, whether the row runs under @AS:fit+1@, cwd); writes the request and challenge files in the case dir."""
    a, toks = ctx.a, template.split()
    fit1, cwd = False, ctx.cdir
    while toks and re.match(r"^@(AS:fit\+1|CWD:[^@]*)@$", toks[0]):
        k, v = toks.pop(0)[1:-1].split(":", 1)
        if k == "AS":
            fit1 = True
        else:
            cwd = ctx.tree(v)
    argv = []
    for t in toks:
        if t == "@RC@":
            argv.append(a.rc)
        elif t == "@RQ@":
            argv.append(a.rq)
        elif re.match(r"^@TREE:[^@]+@$", t):
            argv.append(ctx.tree(t[6:-1]))
        elif re.match(r"^@TFILE:[^@]+@$", t):
            tree, fn = t[7:-1].split(":", 1)
            argv.append(os.path.join(ctx.tree(tree), fn))
        elif re.match(r"^@REQ:[^@]+@$", t):
            req = os.path.join(ctx.cdir, "req.txt")
            with open(req, "w") as f:
                f.write("req %s -\n" % t[5:-1])
            argv.append(req)
        elif re.match(r"^@CMP:[^@]+@$", t):
            tree, theorem, files = t[5:-1].split(":")
            os.makedirs(ctx.chal, exist_ok=True)
            entries = []
            for fn in files.split(","):
                src = os.path.join(ctx.tree(tree), fn)
                if os.path.isfile(src):
                    shutil.copyfile(src, os.path.join(ctx.chal, fn))
                    entries.append({"path": fn, "sha256": sha256(os.path.join(ctx.chal, fn))})
            cfg = {"theorems": [{"name": theorem}], "permitted_axioms": [],
                   "tolerated_flags": [{"kind": "indices-not-mattering", "object": "Corelib.Init.Logic.eq"}],
                   "rewrite_rules": False,
                   "prechecked": [{"library": "Corelib.Init.Prelude", "sha256": a.prelude_sha256}],
                   "challenge_files": entries}
            cp = os.path.join(ctx.cdir, "config.json")
            with open(cp, "w") as f:
                json.dump(cfg, f)
            argv += ["-compare", cp, "-challenge", ctx.chal, "-compare-out", ctx.verdict]
        elif "@" in t:
            raise SystemExit("unknown token %s" % t)
        else:
            argv.append(t)
    return argv, fit1, cwd


def limits(as_kib):
    def pre():
        hard = resource.getrlimit(resource.RLIMIT_STACK)[1]
        s = STACK_KIB * 1024
        if hard != resource.RLIM_INFINITY:
            s = min(s, hard)
        resource.setrlimit(resource.RLIMIT_STACK, (s, s))
        if as_kib is not None:
            resource.setrlimit(resource.RLIMIT_AS, (as_kib * 1024, as_kib * 1024))
    return pre


def clean_env():
    env = dict(os.environ)
    for k in UNSET:
        env.pop(k, None)
    return env


def run(argv, as_kib, cwd, out_path):
    """Run argv under timeout --foreground; (return code, seconds). A negative code is the signal that ended it."""
    with open(out_path, "wb") as out:
        t0 = time.monotonic()
        p = subprocess.Popen(["timeout", "--foreground", str(LIMIT)] + argv, cwd=cwd, stdin=subprocess.DEVNULL,
                             stdout=out, stderr=subprocess.STDOUT, env=clean_env(), preexec_fn=limits(as_kib))
        rc = p.wait()
    return rc, time.monotonic() - t0


def keep_status(out, cid, rc, verdict_path):
    """<out>/<id>.exit: the exit status, the name of the signal that ended the run, or `timeout` (timeout's 124);
    <out>/<id>.verdict: a copy of the -compare-out file, only when the run wrote one."""
    if rc < 0:
        try:
            st = signal.Signals(-rc).name
        except ValueError:
            st = "signal %d" % -rc
    else:
        st = "timeout" if rc == 124 else str(rc)
    with open(os.path.join(out, cid + ".exit"), "w") as f:
        f.write(st + "\n")
    if os.path.isfile(verdict_path):
        shutil.copyfile(verdict_path, os.path.join(out, cid + ".verdict"))


FITS = {}


def fit(a, control, cid):
    """The smallest whole GiB in which the honest control exits 0 (1 to 64), or None."""
    if control in FITS:
        return FITS[control]
    ctx = Ctx(a, "control-%d" % len(FITS))
    os.makedirs(ctx.cdir, exist_ok=True)
    argv, _, cwd = expand_template(control, ctx)
    k, found = 1, None
    while k <= 64:
        rc, _ = run(argv, k * GIB, cwd, os.path.join(ctx.cdir, "output.txt"))
        if rc == 0:
            found = k
            break
        k += 1
    with open(os.path.join(a.out, "fit.log"), "a") as f:
        f.write("%s\t%s GiB\t%s\n" % (cid, found, control))
    FITS[control] = found
    return found


# --- the judge

def kind(line):
    """What a fatal line is, in words."""
    if line is None:
        return "absent"
    if "Anomaly" in line:
        return "an anomaly"
    if line.startswith("Fatal Error: Failure"):
        return "a Failure"
    if "Out of memory" in line:
        return "out of memory"
    if "Stack overflow" in line:
        return "a stack overflow"
    if WORKER_PID.search(line):
        return "the main process's account of a failed worker"
    if "Corrupted file" in line:
        return "a refusal of other words"
    if line.startswith("Fatal Error: User error:"):
        return "a user error of other words"
    return "of other words"


def judge(e, data, rc, ctx):
    """The list of what differs from expect e (empty: ok)."""
    why = []
    text = data.decode("latin-1")
    lines = text.split("\n")
    blocks = fatal_blocks(lines)
    last = blocks[-1] if blocks else None
    last_line = last[0] if last else None
    x = ctx.expand

    if rc < 0:
        why.append("it was ended by a signal")
    elif rc == 124:
        why.append("it timed out")
    elif rc != e["exit"]:
        why.append("its exit status is not the expected one")

    ref_block = None
    if "last" in e:
        want = x(e["last"])
        if last_line != want:
            why.append("its last fatal line is %s, not the expected one" % kind(last_line)
                       if last_line is not None else "it prints no fatal line")
        else:
            ref_block = last
    if "worker" in e:
        want = x(e["worker"])
        mine = [b for b in blocks if b[0] == want]
        if mine:
            ref_block = mine[0]
        else:
            others = [b[0] for b in blocks[:-1]]
            why.append("no fatal line is the worker's refusal (the worker's is %s)"
                       % kind(others[0] if others else None))
        masked = WORKER_PID.sub("Worker process PID", last_line) if last_line else None
        if masked is None or not WORKER_LAST.match(masked):
            why.append("its last fatal line is not the main process's `Worker process PID exited with code 1` "
                       "(it is %s)" % (kind(last_line) if last_line else "absent"))
    if "while" in e:
        want = x(e["while"])
        cont = [ln.strip() for b in blocks[:-1] for ln in b[1:]]
        if want not in cont:
            why.append("no worker's block goes on with the expected `while checking the opaque proof of` line")
    if "block" in e:
        if last is None:
            why.append("it prints no fatal line")
        else:
            wants = e["block"] if isinstance(e["block"], list) else [e["block"]]
            if normalize("\n".join(last)) not in [normalize(x(w)) for w in wants]:
                why.append("its last fatal message is not the expected text (it is %s)" % kind(last_line))
    if e.get("nofatal") and blocks:
        why.append("it prints a fatal line (%s)" % kind(blocks[-1][0]))
    if "notices" in e and notices(lines) != [x(n) for n in e["notices"]]:
        why.append("its progress notices and context summary are not the base's")
    if "output" in e and text != x(e["output"]):
        why.append("its output is not the base's")
    if "verdict" in e:
        if not os.path.isfile(ctx.verdict):
            why.append("it writes no verdict file")
        elif open(ctx.verdict, "rb").read().decode("latin-1").rstrip("\n") != e["verdict"].rstrip("\n"):
            why.append("its verdict file is not the base's")
    if e.get("noverdict") and os.path.exists(ctx.verdict):
        why.append("it writes a verdict file")
    if e.get("noreport"):
        if any(ln.startswith("Warning: Statement report") for ln in lines):
            why.append("it prints a `Statement report` warning")
        if any(ln.strip() == "END STATEMENT REPORT" for ln in lines):
            why.append("it prints `END STATEMENT REPORT`")
    if "contains" in e and normalize(x(e["contains"])) not in normalize(text):
        why.append("its output does not hold the expected refusal")
    if e.get("noanomaly") and "Anomaly" in text:
        why.append("its output holds `Anomaly`")
    if e.get("noerror") and any(ln.startswith("Error") for ln in lines):
        why.append("its output holds an error")
    if "scan" in e:
        on = e["scan"]["on"]
        ref = ref_block if ref_block is not None else last
        msg = {"ref": ref and "\n".join(ref), "last": last and "\n".join(last), "output": text}[on]
        if msg is not None:
            for p in e["scan"]["drop"]:
                msg = msg.replace(x(p), "")
            if outside(msg):
                why.append("its fatal message holds bytes outside 0x0A and 0x20-0x7E")
    if "context" in e:
        got = context_lines(lines)
        if got is None:
            why.append("it prints no `Context:` line")
        elif (WHITE.sub("", "".join(mask_digests(ln) for ln in got))
              != WHITE.sub("", "".join(x(ln) for ln in e["context"]))):
            why.append("the `Context:` line and the dump before its fatal line are not the base's")
    return why


def read_cases(path):
    out = []
    for n, line in enumerate(open(path, encoding="utf-8"), 1):
        line = line.rstrip("\n")
        if not line or line.startswith("#"):
            continue
        f = line.split("\t")
        if len(f) != 5:
            raise SystemExit("%s line %d has %d fields, not 5" % (path, n, len(f)))
        out.append({"id": f[0], "paths": f[1], "template": f[2], "expect": json.loads(f[3]), "what": f[4]})
    return out


def main():
    ap = argparse.ArgumentParser()
    for k in ("cases", "trees", "work", "out", "repro", "rc", "rq", "coqlib", "ocaml-version", "native", "start"):
        ap.add_argument("--" + k, required=True)
    ap.add_argument("--max-int", type=int, required=True)
    a = ap.parse_args()
    a.trees, a.work, a.out, a.repro = (os.path.abspath(p) for p in (a.trees, a.work, a.out, a.repro))
    pre = prelude(a.coqlib)
    a.prelude_sha256 = sha256(pre) if pre else "0" * 64
    runs = open(os.path.join(a.out, "runs.tsv"), "w")
    ran = ok = 0
    for c in read_cases(a.cases):
        cid, e = c["id"], c["expect"]
        if e.get("native") and a.native != "yes":
            print("skipped %s" % cid, flush=True)
            continue
        bad = tree_problems(a, c["template"] + " " + e.get("control", ""))
        if bad and e.get("large_file") and all(st.startswith("skipped: ") for _, st in bad):
            print("skipped %s" % cid, flush=True)
            continue
        ran += 1
        ctx = Ctx(a, cid)
        shutil.rmtree(ctx.cdir, ignore_errors=True)
        os.makedirs(ctx.cdir)
        out_path = os.path.join(a.out, cid + ".out")
        why = []
        if bad:
            why.append("its tree %s was not made" % bad[0][0])
            open(out_path, "wb").close()
        else:
            argv, fit1, cwd = expand_template(c["template"], ctx)
            as_kib = None
            if fit1:
                k = fit(a, e["control"], cid)
                if k is None:
                    why.append("its honest control does not check under 64 GiB of address space")
                else:
                    as_kib = (k + 1) * GIB
            if not why:
                rc, secs = run(argv, as_kib, cwd, out_path)
                runs.write("%s\t%s\t%.3f\t%s\t%s\n" % (cid, rc, secs, as_kib or "-", " ".join(argv)))
                keep_status(a.out, cid, rc, ctx.verdict)
                why = judge(e, open(out_path, "rb").read(), rc, ctx)
        if why:
            print("FAIL %s (path %s): %s" % (cid, c["paths"], "; ".join(why)), flush=True)
        else:
            ok += 1
            print("ok %s" % cid, flush=True)
    runs.close()
    print("cases: %d run, %d ok, %d s" % (ran, ok, int(time.time()) - int(a.start)), flush=True)
    return 0 if ok == ran else 1


if __name__ == "__main__":
    sys.exit(main())
