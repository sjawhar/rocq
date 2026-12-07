#!/usr/bin/env python3
"""The runner of misc/rocqchk_cyclic.sh (BET-2469; the plan's section "The case inventory", decisions D10-D12,
tables T1-T5).

  python3 misc/rocqchk_cyclic/run.py WORK_DIR INVENTORY

runs from test-suite/ with $BIN and $coqc as the misc rule of test-suite/Makefile exports them. It compiles the
honest fixtures, forges every tree, runs every case of the case table below, judges each id of INVENTORY (the
list misc/rocqchk_cyclic.sh holds) and prints one line per id, in INVENTORY's order: `ok <id>` or
`FAIL <id> (path <W>): <reason>`. A reason is fixed for each kind of failure: it holds no exit code, signal, time,
pid, path or placement, so a run that fails the same way prints the same line. An id with a run that could not be
made (its fixture or forge failed, or the case table has no run for it) is `FAIL <id> (path <W>): not run`.
Nothing else goes to stdout. It exits 1 when an id failed, 0 otherwise. With ROCQCHK_CYCLIC_DETAILS set, each
failed id's runs (command, outcome, reason, the last lines of output) follow on stderr.

Every rocqchk run is `rocqchk -o -bytecode-compiler yes -d checker-scan -Q <tree> T` and the row's arguments,
under `timeout --foreground 60`, `ulimit -s 8192` and an address-space limit of 24 GiB (the planner's kit's guard:
a header that makes the base allocate tens of GiB fails there with Out of memory instead of taking the machine's
memory), with stdin /dev/null, stdout and stderr together, and ROCQCHK_CHECK_AT=before:<the row's library>:<dir>
whose `go` file is already there, so the hook only leaves a before-<pid> mark when the check of that library
begins. The window rows (T1a, T1b, T2a, T2b-*) add ROCQCHK_OPAQUE_AT and drive its stop points.
"""
import concurrent.futures
import hashlib
import json
import os
import re
import shlex
import shutil
import struct
import subprocess
import sys
import time
import traceback

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.dont_write_bytecode = True  # no __pycache__ in the source tree
import vobytes  # noqa: E402

LIMIT = 60
WRAP = ('ulimit -s 8192 || exit 125; '
        'ulimit -v 25165824 2>/dev/null || [ "$(ulimit -H -v)" != unlimited ] || exit 125; '
        'echo $$ > "$0" || exit 125; exec "$@"')
C6_SIZES = (2000, 4000, 8000)
SAFE_PATH = re.compile(r"^[A-Za-z0-9_./+-]+$")


class Env:
    """What every step reads: the work directory, the binaries, the environment of the rocqchk runs."""

    def __init__(self, work):
        self.work = work
        self.bin = os.environ.get("BIN", "")
        self.coqc = os.environ.get("coqc", "")
        self.rocqchk = self.bin + "rocqchk"
        self.log = open(os.path.join(work, "steps.log"), "a")
        env = dict(os.environ)
        for k in ("ROCQCHK_OPAQUE_AT", "ROCQCHK_INTERN_AT", "ROCQCHK_CHECK_AT",
                  "COQ_TEST_SUITE_STATEMENT_REPORT_UNREADABLE"):
            env.pop(k, None)
        self.env = env

    def say(self, text):
        self.log.write(text.rstrip("\n") + "\n")
        self.log.flush()

    def step(self, argv, cwd=None, limit=900):
        """Run a build step (coqc, a forger, ocamlfind) under timeout --foreground; (exit code, output)."""
        p = subprocess.run(["timeout", "--foreground", str(limit)] + argv, cwd=cwd, env=self.env,
                           stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        out = p.stdout.decode("utf-8", "replace")
        self.say("$ %s\n%s[exit %d]" % (" ".join(shlex.quote(a) for a in argv), out, p.returncode))
        return p.returncode, out


# ------------------------------------------------------------------------------------------------ fixtures, trees

SRC = ("X", "ClX", "C4", "ClC4", "C2", "ClC2", "C5", "ClC5", "C5s", "ClC5s", "Swap", "UseSwap")


class Trees:
    """Each tree is a directory of .vo files that a run binds with -Q <tree> T; self.dirs[name] is its path, or
    the tree is missing (self.failed[name] says why)."""

    def __init__(self, E):
        self.E = E
        self.root = os.path.join(E.work, "trees")
        os.makedirs(self.root)
        self.dirs, self.failed = {}, {}

    def make(self, name, files, edit=None, base=None):
        """Tree `name` from `files` (basenames) of tree `base` (default honest), then edit(dir) (it raises
        vobytes.ForgeError or ForgeFailed when an edit or its read-back fails)."""
        base = base or "honest"
        if base not in self.dirs:
            self.failed[name] = "its base tree %s is missing" % base
            return
        d = os.path.join(self.root, name)
        os.makedirs(d)
        try:
            for f in files:
                shutil.copyfile(os.path.join(self.dirs[base], f), os.path.join(d, f))
            if edit:
                line = edit(d)
                if line:
                    self.E.say("tree %s: %s" % (name, line))
            self.dirs[name] = d
        except (vobytes.ForgeError, ForgeFailed, OSError) as e:
            self.failed[name] = str(e)
            self.E.say("tree %s FAILED: %s" % (name, e))


class ForgeFailed(Exception):
    pass


def coqc(E, d, root, f):
    """$coqc (the misc rule's `eval rocq c -q -R prerequisite TestSuite ...`) on d/f, d bound to root."""
    return E.step(["bash", "-c", '$coqc -native-compiler no -R "$1" "$2" "$1/$3"', "_", d, root, f])[0] == 0


def build_fixtures(E, T):
    """The honest fixtures, compiled into the tree `honest` (and swapj, chaldep, lazyu, c6)."""
    def compiled(name, srcdir, files, root="T"):
        d = os.path.join(E.work, "fx", name)
        shutil.copytree(os.path.join(HERE, srcdir), d)
        for f in files:
            if not coqc(E, d, root, f + ".v"):
                T.failed[name] = "%s.v does not compile" % f
                return None
        T.dirs[name] = d
        return d

    compiled("honest", "src", SRC)
    compiled("swapj", "swapj", ["Swap"])
    compiled("chaldep", "chaldep", ["ClC4"])
    # lazyopaque's Dep, compiled as misc/rocqchk_lazyopaque.sh compiles it: rocq c, the empty root (which $coqc's
    # eval cannot pass), so that its (u) edit lands on the same bytes
    d = os.path.join(E.work, "fx", "lazyu")
    shutil.copytree(os.path.join(HERE, "lazyu"), d)
    if E.step([E.bin + "rocq", "c", "-native-compiler", "no", "-R", d, "", os.path.join(d, "Dep.v")])[0] == 0:
        T.dirs["lazyu"] = d
    else:
        T.failed["lazyu"] = "Dep.v does not compile"
    # C6: N = 2,000 physically distinct, structurally equal MEident aliases, then 2N and 4N
    d = os.path.join(E.work, "fx", "c6")
    os.makedirs(d)
    ok = True
    for n in C6_SIZES:
        with open(os.path.join(d, "C6_%d.v" % n), "w") as f:
            f.write("Module M. Definition a := Prop. End M.\n")
            f.write("".join("Module A%d := M.\n" % i for i in range(1, n + 1)))
        ok = coqc(E, d, "T", "C6_%d.v" % n) and ok
    if ok:
        T.dirs["c6"] = d
    else:
        T.failed["c6"] = "a C6 fixture does not compile"


def forge(E, *args):
    """ocaml misc/rocqchk_cyclic/forge.ml ARGS...; its last line must be a "verified" one."""
    rc, out = E.step(["ocaml", "misc/rocqchk_cyclic/forge.ml"] + list(args))
    lines = out.strip().splitlines()
    if rc != 0 or not lines or not lines[-1].startswith("verified"):
        raise ForgeFailed("forge.ml %s: %s" % (args[0], lines[-1] if lines else "no output"))
    return lines[-1]


def tag_limit(E, T):
    """Obj.last_non_constant_constructor_tag of the runtime under test (decision D6(1)), or None."""
    if "honest" not in T.dirs:
        return None
    rc, out = E.step(["ocaml", "misc/rocqchk_cyclic/forge.ml", "taglimit", os.path.join(T.dirs["honest"], "X.vo")])
    m = re.match(r"^(\d+)$", out.strip().splitlines()[-1] if out.strip() else "")
    return int(m.group(1)) if rc == 0 and m else None


# The sixteen placements of the R4 items: (suffix, segment, form, -j). sum-* and lib-* at -j 1.
PLACES = [("sum-rec", "sum", "rec", 1), ("sum-depval", "sum", "depval", 1), ("sum-dep", "sum", "dep", 1),
          ("sum-chal", "sum", "chal", 1),
          ("lib-rec", "lib", "rec", 1), ("lib-depval", "lib", "depval", 1), ("lib-dep", "lib", "dep", 1),
          ("lib-chal", "lib", "chal", 1),
          ("opq-rec-j1", "opq", "rec", 1), ("opq-depval-j1", "opq", "depval", 1), ("opq-dep-j1", "opq", "dep", 1),
          ("opq-chal-j1", "opq", "chal", 1),
          ("opq-rec-j2", "opq", "rec", 2), ("opq-depval-j2", "opq", "depval", 2), ("opq-dep-j2", "opq", "dep", 2),
          ("opq-chal-j2", "opq", "chal", 2)]
DEP_PLACES = ("sum-dep", "sum-chal", "lib-dep", "lib-chal", "opq-dep-j1", "opq-chal-j1", "opq-dep-j2", "opq-chal-j2")
CONTROL_PLACES = ("sum-rec", "sum-depval", "sum-dep", "sum-chal", "lib-rec", "lib-depval", "lib-dep", "lib-chal",
                  "opq-dep-j1", "opq-chal-j1", "opq-dep-j2", "opq-chal-j2")
EDGE_PLACES = ("sum-rec", "sum-dep")
SEGMENT = {"sum": "summary", "lib": "library", "opq": "opaques"}
CONTROLS = ("U1-fwd-double", "U1-fwd-fwd-double")


def u_items(limit):
    """{id: (placements, accepted, item or U4 kind)} of every R4 id this run holds."""
    out = {}
    for k, item in vobytes.UITEMS.items():
        if k == "U1-fwd0":
            out[k] = (EDGE_PLACES, False, item)
        elif k in CONTROLS:
            out[k] = (CONTROL_PLACES, True, item)
        else:
            out[k] = ([p[0] for p in PLACES], False, item)
    for k in vobytes.U4KINDS:
        out[k] = (DEP_PLACES, False, k)
    if limit is not None:
        out["U1-tag-limit"] = (EDGE_PLACES, True, vobytes.tag_item(limit))
        for t in range(limit + 1, 246):
            out["U1-tag-%d" % t] = ([p[0] for p in PLACES], False, vobytes.tag_item(t))
    return out


def build_trees(E, T, limit):
    def x_size(d):
        return os.path.getsize(os.path.join(d, "X.vo"))

    def ocaml_lib(kind, lib, client):
        def edit(d):
            src = T.dirs["honest"]
            return forge(E, kind, os.path.join(src, lib + ".vo"), os.path.join(src, client + ".vo"), "T." + lib,
                         os.path.join(d, lib + ".vo"), os.path.join(d, client + ".vo"))
        return edit

    def ocaml_x(*cmd, lib="X"):
        def edit(d):
            return forge(E, *(list(cmd) + [os.path.join(T.dirs["honest"], lib + ".vo"), os.path.join(d, lib + ".vo")]))
        return edit

    def byte(fn, *args):
        return lambda d: fn(os.path.join(d, "X.vo"), *args)

    XC = ["X.vo", "ClX.vo"]
    T.make("c4f", [], ocaml_lib("c4", "C4", "ClC4"))
    T.make("c2f", [], ocaml_lib("c2", "C2", "ClC2"))
    T.make("c5f", ["ClC5.vo"], ocaml_x("c5", lib="C5"))
    T.make("c5sf", ["ClC5s.vo"], ocaml_x("c5", lib="C5s"))
    for m in ("m5", "m6", "m7", "m8"):
        T.make(m, ["ClX.vo"], ocaml_x("summary", m))
    T.make("vm", XC, lambda d: vobytes.corrupt(os.path.join(d, "X.vo"), "vmlibrary"))
    T.make("m1-past", XC, lambda d: vobytes.set_length(os.path.join(d, "X.vo"), "opaques", x_size(d) + 128))
    T.make("m1-zero", XC, byte(vobytes.set_length, "opaques", 0))
    T.make("m1-neg", XC, byte(vobytes.set_length, "opaques", -17))
    T.make("m1b-digest", XC, byte(vobytes.zero_digest, "opaques"))
    T.make("m1b-nodigest", XC, byte(vobytes.remove_digest, "opaques"))
    for k in (1, 7, 19):
        T.make("m2-cut%d" % k, XC, byte(vobytes.set_position_from_end, "opaques", k))
    for s in ("empty", "badmagic", "datalen-small", "datalen-big", "past", "nobj", "nobj1", "block32", "block64",
              "string32", "dblarr8", "code1a", "shared8-zero", "shared8-far", "noobj"):
        T.make("s-" + s, XC, byte(vobytes.stream, "opaques", s))
    T.make("m2b-plus1", XC, byte(vobytes.whsize, "opaques", "plus1"))
    T.make("m2b-big", XC, byte(vobytes.whsize, "opaques", "big"))
    T.make("m4", XC, byte(vobytes.wrongtype, "opaques", "library"))
    T.make("lazyu-poke", ["Dep.vo"], lambda d: vobytes.poke(os.path.join(d, "Dep.vo"), "opaques", 24,
                                                           bytes.fromhex("deadbeefdeadbeef")), base="lazyu")
    # The R4 trees: the placeholder trees u-ph-<seg> (forge.ml place), then u-<id>-<seg> (vobytes.place; the
    # accepted controls in an extra opaques entry, u-ph-opqx, instead of opq), and for U4 u-<kind>-<seg> from the
    # honest X (vobytes.uheader). A library-segment change is followed by vobytes.redigest of ClX.vo.
    for seg in ("sum", "lib", "opq", "opqx"):
        T.make("u-ph-" + seg, XC, ocaml_x("place", seg))
    honest_x = os.path.join(T.dirs["honest"], "X.vo") if "honest" in T.dirs else None
    for uid, (places, _, item) in sorted(u_items(limit).items()):
        for seg in sorted({PLACE_SEG[p] for p in places}):
            def edit(d, seg=seg, uid=uid, item=item):
                x = os.path.join(d, "X.vo")
                if uid.startswith("U4-"):
                    line = vobytes.uheader(x, SEGMENT[seg], item)
                else:
                    line = vobytes.place(x, SEGMENT[seg], uid, item)
                if seg == "lib":
                    line += "; " + vobytes.redigest(os.path.join(d, "ClX.vo"), honest_x, x)
                return line
            base = None if uid.startswith("U4-") else "u-ph-" + ("opqx" if seg == "opq" and uid in CONTROLS else seg)
            T.make("u-%s-%s" % (uid, seg), XC, edit, base=base)
    # the window rows' two tables must be as long as each other (lazyopaque's (j))
    if "honest" in T.dirs and "swapj" in T.dirs:
        a = vobytes.segment_range(os.path.join(T.dirs["honest"], "Swap.vo"), "opaques")[1]
        b = vobytes.segment_range(os.path.join(T.dirs["swapj"], "Swap.vo"), "opaques")[1]
        if a == b:
            T.dirs["swap"] = T.dirs["honest"]
        else:
            T.failed["swap"] = "the two Swap tables are %d and %d bytes long" % (a, b)


PLACE_SEG = {p[0]: p[1] for p in PLACES}


# ------------------------------------------------------------------------------------------------ the case table

class Spec:
    """One rocqchk run: the answer tree, its arguments, its hook library and its judge."""

    def __init__(self, id, name, tree, sel, j=None, budget=False, sr=None, cmp=None, hook="T.X", judge=None,
                 window=None):
        self.id, self.name, self.tree, self.sel = id, name, tree, sel
        self.j, self.budget, self.sr, self.cmp, self.hook = j, budget, sr, cmp, hook
        self.judge, self.window = judge, window

    def key(self):
        return (self.tree, tuple(self.sel), self.j, self.budget, self.sr, self.cmp and repr(self.cmp))

    def trees(self):
        return [self.tree] + ([self.cmp[0]] if self.cmp else [])


def cmp(tree, files, theorem, extra=()):
    """-compare against the challenge files `files` (and `extra`, in the challenge directory but not in the
    config) of tree `tree`, the config naming `theorem`."""
    return (tree, tuple(files), theorem, tuple(extra))


FORMS = {"rec": (["-norec", "T.X"], "Root", "yes"), "depval": (["-norec", "T.X", "-norec", "T.ClX"], "Dep", "yes"),
         "dep": (["-norec", "T.ClX"], "Dep", "no"), "chal": (["-norec", "T.X"], "Dep", "no")}


def case_table(limit):
    specs = []

    def add(id, tree, sel, judge, suffix="", **kw):
        specs.append(Spec(id, id + suffix, tree, sel, judge=judge, **kw))

    def ref(tree, sel, **kw):
        return Spec(None, None, tree, sel, **kw)

    # --- S: one cycle per segment, route and opaque-table mode
    X, ClX = ["-norec", "T.X"], ["-norec", "T.ClX"]
    add("S1-sum-rec", "m6", X, Refuse("T.X", "summary", "Root", "yes"))
    add("S2-sum-depval", "m6", X + ClX, Refuse("T.X", "summary", "Dep", "yes"))
    add("S3-sum-dep", "m6", ClX, Refuse("T.X", "summary", "Dep", "no"))
    add("S3b-sum-admit", "m6", ["-admit", "T.X"] + ClX, Refuse("T.X", "summary", "Dep", "no"))
    add("S4-sum-chal", "honest", X, Refuse("T.X", "summary", "Dep", "no", side="challenge"),
        cmp=cmp("m6", ["X.vo"], "T.X.q"))
    for c in ("c4", "c2"):
        L, Cl, t = "T." + c.upper(), "T.Cl" + c.upper(), c + "f"
        add("S5-lib-rec-" + c, t, ["-norec", L], Refuse(L, "library", "Root", "yes"), hook=L)
        add("S6-lib-depval-" + c, t, ["-norec", L, "-norec", Cl], Refuse(L, "library", "Dep", "yes"), hook=L)
        add("S7-lib-dep-" + c, t, ["-norec", Cl], Refuse(L, "library", "Dep", "no"), hook=L)
        add("S7b-lib-admit-" + c, t, ["-admit", L, "-norec", Cl], Refuse(L, "library", "Dep", "no"), hook=L)
        add("S8-lib-chal-" + c, "honest", ["-norec", L], Refuse(L, "library", "Dep", "no", side="challenge"),
            hook=L, cmp=cmp(t, [c.upper() + ".vo"], L + ".s"))
    add("S8b-lib-chaldep-c4", "chaldep", ["-norec", "T.ClC4"],
        Refuse("T.C4", "library", "Dep", "no", side="challenge"), hook="T.C4",
        cmp=cmp("c4f", ["ClC4.vo"], "T.ClC4.u", extra=["C4.vo"]))
    C5, ClC5 = ["-norec", "T.C5"], ["-norec", "T.ClC5"]
    add("S9-opaq-rec-j1-o", "c5f", C5, Refuse("T.C5", "opaques", "Root", "yes"), j=1, hook="T.C5")
    add("S9-opaq-rec-j1-sr", "c5f", C5, Refuse("T.C5", "opaques", "Root", "yes"), j=1, hook="T.C5", sr="T.C5.s")
    add("S9-opaq-rec-j1-cmp", "c5f", C5, Refuse("T.C5", "opaques", "Root", "yes"), j=1, hook="T.C5",
        cmp=cmp("honest", ["C5.vo"], "T.C5.q"))
    add("S10-opaq-rec-j2", "c5f", C5, Refuse("T.C5", "opaques", "Root", "yes", scanning=True), j=2, hook="T.C5")
    add("S11-opaq-depval-j1", "c5f", C5 + ClC5, Refuse("T.C5", "opaques", "Dep", "yes"), j=1, hook="T.C5")
    add("S11-opaq-depval-j2", "c5f", C5 + ClC5, Refuse("T.C5", "opaques", "Dep", "yes"), j=2, hook="T.C5")
    for s, j in (("S12", 1), ("S13", 2)):
        scan = j == 2
        add("%s-opaq-dep-j%d-sr" % (s, j), "c5f", ClC5, Refuse("T.C5", "opaques", "Dep", "no", scanning=scan),
            j=j, hook="T.C5", sr="T.ClC5.u")
        add("%s-opaq-dep-j%d-cmp" % (s, j), "c5f", ClC5, Refuse("T.C5", "opaques", "Dep", "no", scanning=scan),
            j=j, hook="T.C5", cmp=cmp("honest", ["ClC5.vo", "C5.vo"], "T.ClC5.u"))
        add("%s-opaq-dep-j%d-o" % (s, j), "c5sf", ["-admit", "T.C5s", "-norec", "T.ClC5s"],
            Refuse("T.C5s", "opaques", "Dep", "no", scanning=scan), j=j, hook="T.C5s")
    add("S14-opaq-chal-j1", "honest", C5, Refuse("T.C5", "opaques", "Dep", "no", side="challenge"), j=1,
        hook="T.C5", cmp=cmp("c5f", ["C5.vo"], "T.C5.q"))
    for j in (2, 4):
        add("S15-opaq-chal-j%d" % j, "honest", C5,
            Refuse("T.C5", "opaques", "Dep", "no", side="challenge", scanning=True), j=j, hook="T.C5",
            cmp=cmp("c5f", ["C5.vo"], "T.C5.q"))
    add("S16-vm", "vm", X, Accept(ref("honest", X)))

    # --- B: each opaque-table mode ran its branch, on honest files
    add("B1-parsed", "honest", X, Parsed(), j=1)
    add("B2-hashed-rec", "honest", X, Hashed(), j=2)
    add("B3-hashed-dep", "honest", ClX, Hashed(), j=2)
    add("B4-chal-unused", "honest", X, ChalUnused(), j=2, cmp=cmp("honest", ["X.vo"], "T.X.q"))

    # --- M: malformed inputs, X's opaques segment unless said
    for v, t in (("past", "m1-past"), ("zero", "m1-zero"), ("neg", "m1-neg")):
        for form, sel in (("rec", X), ("dep", ClX)):
            for j in (1, 2, 4):
                add("M1-len-%s-%s" % (v, form), t, sel, Accept(ref("honest", sel, j=j)), suffix=".j%d" % j, j=j)
    for v, t in (("digest", "m1b-digest"), ("nodigest", "m1b-nodigest")):
        for j in (1, 2):
            add("M1b-%s-dep" % v, t, ClX, Accept(ref("honest", ClX, j=j)), suffix=".j%d" % j, j=j)
    add("M2-empty-rec", "s-empty", X, Stock("T.X", None))
    add("M2-empty-dep", "s-empty", ClX, Stock("T.X", "input_value: bad object"))
    for k in (1, 7, 19):
        add("M2-short%d-dep" % k, "m2-cut%d" % k, ClX, Stock("T.X", "input_value: truncated object"))
    add("M2-short-rec", "m2-cut19", X, Stock("T.X", None))
    add("M2-magic-rec", "s-badmagic", X, Stock("T.X", None))
    add("M2-magic-dep", "s-badmagic", ClX, Stock("T.X", "input_value: bad object"))
    for v in ("small", "big"):
        add("M2-datalen-dep", "s-datalen-" + v, ClX, Refuse("T.X", "opaques", "Dep", "no"), suffix="." + v)
    add("M2-past-dep", "s-past", ClX, Refuse("T.X", "opaques", "Dep", "no"))
    add("M2-nobj-rec", "s-nobj", X, Refuse("T.X", "opaques", "Root", "yes"))
    add("M2-nobj-dep", "s-nobj", ClX, Refuse("T.X", "opaques", "Dep", "no"))
    add("M2-nobj1-dep", "s-nobj1", ClX, Refuse("T.X", "opaques", "Dep", "no"))
    for i, t in (("arity32", "s-block32"), ("arity64", "s-block64"), ("str", "s-string32")):
        add("M2-%s-rec" % i, t, X, Refuse("T.X", "opaques", "Root", "yes"))
        add("M2-%s-dep" % i, t, ClX, Refuse("T.X", "opaques", "Dep", "no"))
    add("M2-code-rec", "s-dblarr8", X, Refuse("T.X", "opaques", "Root", "yes"))
    add("M2-code-dep", "s-code1a", ClX, Stock("T.X", "input_value: ill-formed message"))
    add("M2-chal-frame-j2", "honest", X, Stock("T.X", "input_value: bad object", side="challenge"), j=2,
        cmp=cmp("s-badmagic", ["X.vo"], "T.X.q"))
    add("M2-chal-schema-j2", "honest", X, Accept(ref("honest", X, j=2, cmp=cmp("honest", ["X.vo"], "T.X.q"))), j=2,
        cmp=cmp("m4", ["X.vo"], "T.X.q"))
    for v, t in (("whsize1", "m2b-plus1"), ("whsize-huge", "m2b-big")):
        for j in (1, 2):
            add("M2b-%s-dep-j%d" % (v, j), t, ClX, Refuse("T.X", "opaques", "Dep", "no"), j=j)
    for v, t in (("ref0", "s-shared8-zero"), ("refbig", "s-shared8-far")):
        add("M3-%s-rec" % v, t, X, Refuse("T.X", "opaques", "Root", "yes"))
        add("M3-%s-dep" % v, t, ClX, Refuse("T.X", "opaques", "Dep", "no"))
    add("M3-noobj-dep", "s-noobj", ClX, Refuse("T.X", "opaques", "Dep", "no"))
    add("M4-schema-rec", "m4", X, ValidationFailed())
    add("M4-schema-dep", "m4", ClX, Accept(ref("honest", ClX)))
    add("M5-deep-rec", "m5", X, Deep())
    add("M5-deep-dep", "m5", ClX, Deep())
    for i, t in (("M6-self", "m6"), ("M7-two", "m7")):
        add(i + "-rec", t, X, Refuse("T.X", "summary", "Root", "yes"))
        add(i + "-dep", t, ClX, Refuse("T.X", "summary", "Dep", "no"))
    add("M8-schema-cycle-rec", "m8", X,
        Refuse("T.X", "summary", "Root", "yes", forbid=[("Validation failed", re.compile(r"Validation failed"))]))

    # --- U: the R4 items, each on its placements
    for uid, (places, accepted, _) in sorted(u_items(limit).items()):
        for suffix, seg, form, j in PLACES:
            if suffix not in places:
                continue
            sel, mode, valid = FORMS[form]
            tree = "u-%s-%s" % (uid, seg)
            chal = cmp(tree, ["X.vo"], "T.X.q") if form == "chal" else None
            answer = "honest" if form == "chal" else tree
            if accepted:
                honest_ref = ref("honest", sel, j=j, cmp=cmp("honest", ["X.vo"], "T.X.q") if chal else None)
                judge = Accept(honest_ref)
            else:
                judge = Refuse("T.X", SEGMENT[seg], mode, valid, side="challenge" if chal else "answer",
                               scanning=(seg == "opq" and j == 2))
            add(uid, answer, sel, judge, suffix="." + suffix, j=j, cmp=chal)

    # --- T: the worker and accessor windows on Swap's table
    Swap = ["-norec", "T.Swap"]
    add("T1a-swap", "swap", Swap, WindowRefuse(), j=2, budget=True, hook="T.Swap", window="T1a")
    add("T1b-captured", "swap", Swap, WindowAccept(ref("swap", Swap, j=2, budget=True, hook="T.Swap")), j=2,
        budget=True, hook="T.Swap", window="T1b")
    add("T2a-worker", "swap", Swap, WindowRefuse(worker=True), j=2, hook="T.Swap", window="T2a")
    UseSwap = ["-admit", "T.Swap", "-norec", "T.UseSwap"]
    add("T2b-sr", "swap", UseSwap, WindowRefuse(report=True), j=2, hook="T.Swap", sr="T.UseSwap.use",
        window="T2b")
    add("T2b-cmp", "swap", UseSwap, WindowRefuse(), j=2, hook="T.Swap", window="T2b",
        cmp=cmp("swap", ["UseSwap.vo", "Swap.vo"], "T.UseSwap.use"))

    # --- C6: wide sharing, and the counters' growth
    for n, label in zip(C6_SIZES, ("N", "2N", "4N")):
        add("C6-" + label, "c6", ["-norec", "T.C6_%d" % n], Accept(), j=1, hook="T.C6_%d" % n)
    return specs


# ------------------------------------------------------------------------------------------------ running

class Result:
    def __init__(self, spec, rdir, tree, chal):
        self.spec, self.rdir, self.tree, self.chal = spec, rdir, tree, chal
        self.status, self.lines, self.marks, self.verdict = None, [], [], None
        self.main_pid, self.window = None, None
        self.argv = []


def sha256(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 16), b""):
            h.update(chunk)
    return h.hexdigest()


class Runner:
    def __init__(self, E, T):
        self.E, self.T = E, T
        with open(os.path.join(HERE, "compare-config.json")) as f:
            self.config = json.load(f)
        self.prelude = None
        rc, out = E.step([E.bin + "rocq", "-where"])
        where = out.strip().splitlines()[-1] if rc == 0 and out.strip() else ""
        for p in ("theories/Corelib/Init/Prelude.vo", "theories/Init/Prelude.vo"):
            if where and os.path.isfile(os.path.join(where, p)):
                self.prelude = sha256(os.path.join(where, p))
                break

    def runnable(self, spec):
        return all(t in self.T.dirs for t in spec.trees()) and (not spec.cmp or self.prelude)

    def prepare(self, spec):
        rdir = os.path.join(self.E.work, "runs", spec.name)
        os.makedirs(os.path.join(rdir, "hooks"))
        open(os.path.join(rdir, "hooks", "go"), "w").close()
        tree = self.T.dirs[spec.tree]
        if spec.window:
            # the window rows change Swap.vo in place: a copy of their own
            tree = os.path.join(rdir, "tree")
            os.makedirs(tree)
            for f in ("Swap.vo", "UseSwap.vo"):
                shutil.copyfile(os.path.join(self.T.dirs["swap"], f), os.path.join(tree, f))
        argv = [self.E.rocqchk, "-o", "-bytecode-compiler", "yes", "-d", "checker-scan", "-Q", tree, "T"]
        if spec.j is not None:
            argv += ["-j", str(spec.j)]
        if spec.budget:
            argv += ["-worker-budget", "60"]
        if spec.sr:
            req = os.path.join(rdir, "req.txt")
            with open(req, "w") as f:
                f.write("req %s -\n" % spec.sr)
            argv += ["-statement-report", req]
        chal = None
        if spec.cmp:
            ctree, files, theorem, extra = spec.cmp
            chal = os.path.join(rdir, "challenge")
            os.makedirs(chal)
            for f in files + extra:
                shutil.copyfile(os.path.join(self.T.dirs[ctree], f), os.path.join(chal, f))
            cfg = json.loads(json.dumps(self.config))
            cfg["theorems"][0]["name"] = theorem
            cfg["prechecked"][0]["sha256"] = self.prelude
            cfg["challenge_files"] = [{"path": f, "sha256": sha256(os.path.join(chal, f))} for f in files]
            with open(os.path.join(rdir, "config.json"), "w") as f:
                json.dump(cfg, f)
            argv += ["-compare", os.path.join(rdir, "config.json"), "-challenge", chal,
                     "-compare-out", os.path.join(rdir, "out.json")]
        argv += spec.sel
        env = dict(self.E.env, ROCQCHK_CHECK_AT="before:%s:%s" % (spec.hook, os.path.join(rdir, "hooks")))
        res = Result(spec, rdir, tree, chal)
        res.argv = argv
        return res, env

    def spawn(self, res, env):
        out = open(os.path.join(res.rdir, "output.txt"), "wb")
        p = subprocess.Popen(["timeout", "--foreground", str(LIMIT), "bash", "-c", WRAP,
                              os.path.join(res.rdir, "pid")] + res.argv,
                             cwd=res.rdir, env=env, stdin=subprocess.DEVNULL, stdout=out, stderr=subprocess.STDOUT)
        return p, out

    def finish(self, res, p, out):
        rc = p.wait()
        out.close()
        res.status = "timeout" if rc == 124 else "nostart" if rc in (125, 126, 127) else rc
        with open(os.path.join(res.rdir, "output.txt"), "rb") as f:
            res.lines = f.read().decode("utf-8", "replace").splitlines()
        res.marks = sorted(n for n in os.listdir(os.path.join(res.rdir, "hooks")) if re.match(r"^before-\d+$", n))
        res.main_pid = read_pid(res.rdir)
        vf = os.path.join(res.rdir, "out.json")
        if os.path.exists(vf):
            try:
                with open(vf) as f:
                    res.verdict = json.load(f)
            except ValueError:
                res.verdict = "unreadable"
        return res

    def run(self, spec):
        res, env = self.prepare(spec)
        if spec.window:
            return Window(self, res, env).run()
        p, out = self.spawn(res, env)
        return self.finish(res, p, out)


def read_pid(rdir):
    try:
        with open(os.path.join(rdir, "pid")) as f:
            return int(f.read().strip())
    except (OSError, ValueError):
        return None


MARK = re.compile(r"^(before|captured|decoded)-(\d+)$")


class Window:
    """Drives ROCQCHK_OPAQUE_AT's stop points for one window row (decision D10): a process stops at <point> of
    its read of T.Swap's table, creates <dir>/<point>-<pid> and goes on when <dir>/go or <dir>/go-<point>-<pid>
    exists. Nothing here signals a process; every wait ends when the run ends or 60 s after it started."""

    def __init__(self, runner, res, env):
        self.R, self.res, self.env = runner, res, env
        self.dir = os.path.join(res.rdir, "w")
        os.makedirs(self.dir)
        self.vo = os.path.join(res.tree, "Swap.vo")
        self.pos, self.len = vobytes.segment_range(self.vo, "opaques")
        with open(self.vo, "rb") as f:
            f.seek(self.pos)
            self.original = f.read(self.len)
        with open(os.path.join(runner.T.dirs["swapj"], "Swap.vo"), "rb") as f:
            spos, _ = vobytes.segment_range(os.path.join(runner.T.dirs["swapj"], "Swap.vo"), "opaques")
            f.seek(spos)
            self.swapped = f.read(self.len)
        self.seen, self.queue = set(), []

    def overwrite(self, data):
        with open(self.vo, "r+b") as f:
            f.seek(self.pos)
            f.write(data)
            f.flush()
            os.fsync(f.fileno())

    def touch(self, name):
        open(os.path.join(self.dir, name), "w").close()

    def poll(self):
        for n in sorted(os.listdir(self.dir)):
            m = MARK.match(n)
            if m and n not in self.seen:
                self.seen.add(n)
                self.queue.append((m.group(1), int(m.group(2))))

    def wait(self, pred, other):
        """The first new mark pred takes; other(mark) for each other new mark meanwhile; None when the run ended
        or 60 s passed first."""
        while True:
            self.poll()
            while self.queue:
                mk = self.queue.pop(0)
                if pred(mk):
                    return mk
                other(mk)
            if self.p.poll() is not None:
                self.poll()
                if not self.queue:
                    return None
            elif time.monotonic() > self.deadline:
                return None
            else:
                time.sleep(0.02)

    def run(self):
        points = "before,captured,decoded" if self.res.spec.window == "T1b" else "before"
        env = dict(self.env, ROCQCHK_OPAQUE_AT="%s:T.Swap:%s" % (points, self.dir))
        self.deadline = time.monotonic() + LIMIT
        self.p, out = self.R.spawn(self.res, env)
        main = None
        while main is None and self.p.poll() is None and time.monotonic() < self.deadline:
            main = read_pid(self.res.rdir)
            time.sleep(0.01)
        main = main or read_pid(self.res.rdir)
        try:
            self.res.window = getattr(self, self.res.spec.window)(main)
        finally:
            if self.p.poll() is None:
                self.touch("go")
            self.R.finish(self.res, self.p, out)
            self.overwrite(self.original)
        return self.res

    def hold(self, mk):
        pass

    def release(self, mk):
        self.touch("go-%s-%d" % mk)

    def T1a(self, main):
        # lazyopaque's (j): the table replaced, at `before`, by the other Swap's (as long, well formed, acyclic)
        if not self.wait(lambda m: m[0] == "before", self.hold):
            return "no process stopped at 'before' to read T.Swap's table"
        self.overwrite(self.swapped)
        self.touch("go")
        return None

    def T1b(self, main):
        b = self.wait(lambda m: m[0] == "before", self.hold)
        if not b:
            return "no process stopped at 'before' to read T.Swap's table"
        self.release(b)
        if not self.wait(lambda m: m == ("captured", b[1]), self.hold):
            return "the released process did not stop at 'captured'"
        self.overwrite(b"\x7f" * self.len)
        self.release(("captured", b[1]))
        others = []
        d = self.wait(lambda m: m == ("decoded", b[1]), lambda m: others.append(m) if m[0] != "before" else None)
        self.overwrite(self.original)
        self.touch("go")
        if not d:
            return "the released process did not stop at 'decoded'"
        if others:
            return "another process read T.Swap's table while its bytes were overwritten"
        return None

    def T2a(self, main):
        w = self.wait(lambda m: m[0] == "before", self.hold)
        if not w:
            return "no worker stopped at 'before' to read T.Swap's table"
        if w[1] == main:
            return "the main process read T.Swap's table before any worker"
        self.overwrite(self.swapped)
        self.release(w)
        m = self.wait(lambda m: m == ("before", main), self.release)
        self.overwrite(self.original)
        if not m:
            return "the main process did not stop at 'before' to read T.Swap's table again"
        self.release(m)
        self.touch("go")
        return None

    def T2b(self, main):
        m = self.wait(lambda m: m == ("before", main), self.release)
        if not m:
            return "the main process did not stop at 'before' in its late read of T.Swap's table"
        self.overwrite(self.swapped)
        self.release(m)
        self.touch("go")
        return None


# ------------------------------------------------------------------------------------------------ judges

FORBIDDEN = [("Anomaly", re.compile(r"Anomaly")), ("Stack overflow", re.compile(r"Stack overflow")),
             ("Statement report stopped", re.compile(r"Statement report stopped")),
             ("Worker process", re.compile(r"Worker process")), ("Out of memory", re.compile(r"Out of memory"))]
DEBUG = re.compile(r"^((intern|scan|opaques) \S+ |challenge load (begin|end)$)")
INTERN = re.compile(r"^intern (\S+) (.+) mode=(\w+) validated=(\w+)$")


def same_file(printed, expected, rdir):
    return os.path.realpath(os.path.join(rdir, printed)) == os.path.realpath(expected)


def lib_file(res, lib, side):
    return os.path.join(res.chal if side == "challenge" else res.tree, lib.split(".")[-1] + ".vo")


def status_reason(res, code):
    if res.status == "timeout":
        return "did not end within 60 s"
    if res.status == "nostart":
        return "could not start under its limits"
    if res.status != code:
        return "exit status is not %d" % code
    return None


def forbidden_reason(res, which):
    for name, pat in which:
        if any(pat.search(l) for l in res.lines):
            return "the output holds a '%s' line" % name
    return None


def t3(lib, seg):
    return re.compile(r'^Fatal Error: User error: Corrupted file "([^"]*)": library %s, segment %s: '
                      % (re.escape(lib), re.escape(seg)))


def first(*reasons):
    for r in reasons:
        if r:
            return r
    return None


class Refuse:
    """The inventory's "Refuse" for a new refusal: within 60 s, exit 1, a fatal line matching T3's pattern for
    the row's library and segment (naming the file of that library the run read), the `intern` line of decision
    D10 for that file with the row's mode and validated, no Anomaly, Stack overflow, Statement report stopped,
    Worker process or Out of memory line, no verdict file; an answer-side row leaves no CHECK_AT mark, a challenge
    row refuses between `challenge load begin` and a `challenge load end` it never prints. `scanning`: the Hashed
    scan refused the table (a `scanning at intern` line for its file before the refusal, no `scanned at intern`
    line for it)."""

    def __init__(self, lib, seg, mode, valid, side="answer", scanning=False, forbid=()):
        self.lib, self.seg, self.mode, self.valid, self.side = lib, seg, mode, valid, side
        self.scanning, self.forbid = scanning, list(forbid)

    def __call__(self, res, refs):
        f = lib_file(res, self.lib, self.side)
        pat = t3(self.lib, self.seg)
        hits = [(i, m) for i, m in ((i, pat.match(l)) for i, l in enumerate(res.lines)) if m]
        if not hits:
            return "not refused with the loader's diagnostic for %s, segment %s" % (self.lib, self.seg)
        at = hits[0][0]
        if not any(same_file(m.group(1), f, res.rdir) for _, m in hits):
            return "the loader's diagnostic names another file than %s's" % self.lib
        r = first(status_reason(res, 1), forbidden_reason(res, FORBIDDEN + self.forbid))
        if r:
            return r
        if res.verdict is not None:
            return "a -compare verdict file was written"
        if not any(m and m.group(1) == self.lib and same_file(m.group(2), f, res.rdir)
                   and (m.group(3), m.group(4)) == (self.mode, self.valid)
                   for m in map(INTERN.match, res.lines)):
            return "no intern line for %s's file with mode=%s validated=%s" % (self.lib, self.mode, self.valid)
        if self.side == "answer" and res.marks:
            return "the check of %s began before the refusal" % self.lib
        if self.side == "challenge":
            r = bracket_reason(res, at)
            if r:
                return r
        if self.scanning:
            return scanning_reason(res, self.lib, f, at)
        return None


def bracket_reason(res, at):
    if "challenge load end" in res.lines or "challenge load begin" not in res.lines[:at]:
        return "the refusal is not inside the challenge load"
    return None


def opaques_line(res, lib, f, rest):
    """Indices of the lines `opaques <lib> <file>: <rest>` whose file is f."""
    pat = re.compile(r"^opaques %s (.+): %s" % (re.escape(lib), rest))
    return [(i, m) for i, m in ((i, pat.match(l)) for i, l in enumerate(res.lines))
            if m and same_file(m.group(1), f, res.rdir)]


def scanning_reason(res, lib, f, at):
    if not [i for i, _ in opaques_line(res, lib, f, r"scanning at intern by pid \d+ main$") if i < at]:
        return "no 'scanning at intern' line for %s's table before the refusal" % lib
    if opaques_line(res, lib, f, r"scanned at intern "):
        return "a 'scanned at intern' line for %s's refused table" % lib
    return None


class Stock:
    """The inventory's "Refuse" for a row that keeps a stock refusal text (T2 rows 1-3, intern's own texts): the
    validated route's `Corrupted file "<f>"` (text None) or the Dep route's `<f>: <text>. Try to rebuild it.`, f
    the file of the row's library; the `intern` line is not read (decision D12)."""

    def __init__(self, lib, text, side="answer"):
        self.lib, self.text, self.side = lib, text, side

    def __call__(self, res, refs):
        f = lib_file(res, self.lib, self.side)
        if self.text is None:
            pat, what = re.compile(r'^Fatal Error: User error: Corrupted file "(.*)"$'), "Corrupted file"
        else:
            pat = re.compile(r"^Fatal Error: User error: (.*): %s\. Try to rebuild it\.$" % re.escape(self.text))
            what = self.text
        hits = [i for i, m in ((i, pat.match(l)) for i, l in enumerate(res.lines))
                if m and same_file(m.group(1), f, res.rdir)]
        if not hits:
            return "not refused with stock's text '%s' for %s" % (what, self.lib)
        r = first(status_reason(res, 1), forbidden_reason(res, FORBIDDEN))
        if r:
            return r
        if res.verdict is not None:
            return "a -compare verdict file was written"
        if self.side == "answer" and res.marks:
            return "the check of %s began before the refusal" % self.lib
        if self.side == "challenge":
            return bracket_reason(res, hits[0])
        return None


def normalized(res):
    subst = []
    for path, token in ((res.rdir, "@RUN@"), (res.tree, "@TREE@"), (res.chal, "@CHAL@")):
        if path:
            subst += [(os.path.realpath(path), token), (path, token)]
    subst.sort(key=lambda pt: -len(pt[0]))
    out = []
    for l in res.lines:
        if DEBUG.match(l):
            continue
        for path, token in subst:
            l = l.replace(path, token)
        out.append(re.sub(r"Worker process \d+", "Worker process PID", l))
    return out


def verdict_pairs(v):
    return sorted((t.get("name"), t.get("verdict")) for t in v.get("theorems", []))


def accept_reason(res, ref, refs):
    """exit 0, no Fatal Error, Anomaly, Stack overflow, Statement report stopped, Worker process or Out of memory
    line, a readable verdict file on a -compare run; with a reference run (the same command on the file without
    the edit), its output and verdict."""
    r = first(status_reason(res, 0),
              forbidden_reason(res, [("Fatal Error", re.compile(r"^Fatal Error"))] + FORBIDDEN))
    if r:
        return r
    if res.spec.cmp and not isinstance(res.verdict, dict):
        return "no readable -compare verdict file"
    if ref is not None:
        rr = refs.get(ref.key())
        if rr is None or rr.status != 0:
            return "the run on the file without the edit failed"
        if normalized(res) != normalized(rr):
            return "the output differs from the output on the file without the edit"
        if res.spec.cmp and (not isinstance(rr.verdict, dict)
                             or verdict_pairs(res.verdict) != verdict_pairs(rr.verdict)):
            return "the verdict differs from the verdict on the file without the edit"
    return None


class Accept:
    def __init__(self, ref=None):
        self.ref = ref

    def __call__(self, res, refs):
        return accept_reason(res, self.ref, refs)


class Parsed:
    """B1: accept; `opaques T.X <X.vo>: parsed at intern by pid <p> main` and no `scanned` line for X."""

    def __call__(self, res, refs):
        f = lib_file(res, "T.X", "answer")
        return first(accept_reason(res, None, refs),
                     None if opaques_line(res, "T.X", f, r"parsed at intern by pid \d+ main$")
                     else "no 'parsed at intern' line for T.X's table",
                     "a 'scanned' line for T.X's table" if opaques_line(res, "T.X", f, r"scanned ") else None)


class Hashed:
    """B2, B3: accept; `scanned at intern by pid <main> main, range <r>` for X's file and a `read by pid <p>
    worker, range <r>, digest ok` line for it, p not the main process."""

    def __call__(self, res, refs):
        r = accept_reason(res, None, refs)
        if r:
            return r
        f = lib_file(res, "T.X", "answer")
        scanned = opaques_line(res, "T.X", f, r"scanned at intern by pid (\d+) main, range (\d+\+\d+)$")
        if not scanned:
            return "no 'scanned at intern' line for T.X's table"
        if int(scanned[0][1].group(2)) != res.main_pid:
            return "the 'scanned at intern' line of T.X's table is not the main process's"
        rng = scanned[0][1].group(3)
        if not [m for _, m in opaques_line(res, "T.X", f, r"read by pid (\d+) worker, range (\d+\+\d+), digest ok$")
                if int(m.group(2)) != res.main_pid and m.group(3) == rng]:
            return "no 'read by pid <p> worker' line for T.X's table at its scanned range"
        return None


class ChalUnused:
    """B4: accept with the honest verdict; the challenge's X.vo has a `scanned at intern` line between the
    `challenge load` lines and no `read by` line."""

    def __call__(self, res, refs):
        r = accept_reason(res, None, refs)
        if r:
            return r
        if verdict_pairs(res.verdict) != [("T.X.q", "pass")]:
            return "not the honest verdict"
        f = lib_file(res, "T.X", "challenge")
        if "challenge load begin" not in res.lines or "challenge load end" not in res.lines:
            return "no 'challenge load begin' and 'challenge load end' lines"
        b, e = res.lines.index("challenge load begin"), res.lines.index("challenge load end")
        if not [i for i, _ in opaques_line(res, "T.X", f, r"scanned at intern ") if b < i < e]:
            return "no 'scanned at intern' line for the challenge's table inside the challenge load"
        if opaques_line(res, "T.X", f, r"read by "):
            return "a 'read by' line for the challenge's table"
        return None


class Deep:
    """M5: accept; the `scan T.X <X.vo> summary` line of the intern counts at least 1,000,000 objects."""

    def __call__(self, res, refs):
        r = accept_reason(res, None, refs)
        if r:
            return r
        f = lib_file(res, "T.X", "answer")
        objs = [int(m.group("objects")) for m in map(SCAN.match, res.lines)
                if m and m.group("lib") == "T.X" and m.group("seg") == "summary"
                and same_file(m.group("file"), f, res.rdir)]
        if not objs:
            return "no scan line for T.X's summary"
        if max(objs) < 1000000:
            return "the scan line of T.X's summary counts fewer than 1000000 objects"
        return None


SCAN = re.compile(r"^scan (?P<lib>\S+) (?P<file>.+) (?P<seg>summary|library|opaques) mode=\S+ validated=\S+ "
                  r"grammar=\S+ by=main at=intern bytes=(?P<bytes>\d+) objects=(?P<objects>\d+) edges=(?P<edges>\d+) "
                  r"lookups=(?P<lookups>\d+)$")


class ValidationFailed:
    """M4-schema-rec: the base's refusal, `Fatal Error: Failure: Validation failed: ...` and its exit 129."""

    def __call__(self, res, refs):
        if not any(l.startswith("Fatal Error: Failure: Validation failed: ") for l in res.lines):
            return "not refused with the base's Validation failed text"
        return status_reason(res, 129)


CHANGED = re.compile(r'^Fatal Error: User error: Corrupted file "[^"]*": library T\.Swap, segment opaques: its opaque '
                     r'proofs changed while it was being checked\. Try to rebuild it\.$')


class WindowRefuse:
    """T1a, T2a, T2b-*: the window reached as the row says, then exit 1 with T3's changed-table text for T.Swap,
    opaques, and no Anomaly or Stack overflow line. T2a (worker): also `Worker process PID exited with code 1`.
    T2b-sr (report): no `Statement report stopped` and no `END STATEMENT REPORT` line. On -compare, no verdict
    file."""

    def __init__(self, worker=False, report=False):
        self.worker, self.report = worker, report

    def __call__(self, res, refs):
        if res.window:
            return res.window
        if not any(CHANGED.match(l) for l in res.lines):
            return "not refused with the changed-table diagnostic for T.Swap, segment opaques"
        r = first(status_reason(res, 1), forbidden_reason(res, FORBIDDEN[:2]))
        if r:
            return r
        if self.worker and not any(re.search(r"Worker process \d+ exited with code 1(?!\d)", l) for l in res.lines):
            return "no 'Worker process PID exited with code 1' line"
        if self.report and (forbidden_reason(res, FORBIDDEN[2:3]) or "END STATEMENT REPORT" in res.lines):
            return "the statement report was completed or stopped with a warning"
        if res.spec.cmp and res.verdict is not None:
            return "a -compare verdict file was written"
        return None


class WindowAccept:
    """T1b: the window reached at each point, then the output of the untouched run."""

    def __init__(self, ref):
        self.ref = ref

    def __call__(self, res, refs):
        return res.window or accept_reason(res, self.ref, refs)


def library_value_length(vo):
    """The length of the marshalled value of vo's library segment: its marshal header (20 bytes small, 32 big)
    plus the data length that header declares; None when the segment or its header cannot be read."""
    try:
        pos, _ = vobytes.segment_range(vo, "library")
        with open(vo, "rb") as f:
            f.seek(pos)
            h = vobytes.header_fields(f.read(32))
    except (OSError, vobytes.ForgeError, struct.error):
        return None
    return h["hlen"] + h["data_len"] if "hlen" in h else None


def c6_linear(results):
    """C6-linear (the architect's rule, dispatch://BET-2469/comment/4116c4dc-ab3f-4767-b98e-001b7c8b820f): at each
    of N, 2N and 4N the `bytes` of the `scan T.C6_<n> ... library` line equals the library value's own length,
    read from that run's .vo (the segment grows faster than 2.25 times once shared offsets need CODE_SHARED32);
    each of objects, edges and lookups grows by at most 2.25 times from N to 2N and from 2N to 4N; and
    lookups <= edges."""
    counts = []
    for n, label in zip(C6_SIZES, ("N", "2N", "4N")):
        rs = results.get("C6-" + label)
        if not rs or rs[0] is None:
            return "not run"
        lib = "T.C6_%d" % n
        lines = [m for m in map(SCAN.match, rs[0].lines) if m and m.group("lib") == lib and m.group("seg") == "library"]
        if len(lines) != 1:
            return "not one scan line for %s's library segment" % lib
        c = {k: int(lines[0].group(k)) for k in ("bytes", "objects", "edges", "lookups")}
        length = library_value_length(lib_file(rs[0], lib, "answer"))
        if length is None:
            return "the library value's length of %s cannot be read" % lib
        if c["bytes"] != length:
            return "bytes is not the library value's length for %s" % lib
        counts.append(c)
    for k in ("objects", "edges", "lookups"):
        for (a, la), (b, lb) in (((counts[0], "N"), (counts[1], "2N")), ((counts[1], "2N"), (counts[2], "4N"))):
            if 4 * b[k] > 9 * a[k]:
                return "%s grows by more than 2.25 times from %s to %s" % (k, la, lb)
    for c, label in zip(counts, ("N", "2N", "4N")):
        if c["lookups"] > c["edges"]:
            return "lookups exceed edges at %s" % label
    return None


# ------------------------------------------------------------------------------------------------ DIFF-corpus

def diff_corpus(E, T):
    """DIFF-corpus: diff.ml, compiled against the build's rocq-runtime.checklib, over every .vo of the trees."""
    d = os.path.join(E.work, "diff")
    os.makedirs(d)
    shutil.copyfile(os.path.join(HERE, "diff.ml"), os.path.join(d, "diff.ml"))
    if shutil.which("ocamlfind") is None:
        return "ocamlfind is not available"
    comp = "ocamlopt" if E.step(["ocamlfind", "ocamlopt", "-version"])[0] == 0 else "ocamlc"
    rc, out = E.step(["ocamlfind", comp, "-thread", "-w", "-a", "-package", "rocq-runtime.checklib", "-linkpkg",
                      "diff.ml", "-o", "diff.exe"], cwd=d)
    if rc != 0:
        if re.search(r"Unbound module \S*MarshalScan", out):
            return "the build has no module MarshalScan (Coq_checklib.MarshalScan)"
        return "the differential program does not compile against the build"
    # the honest trees first, so that a forged tree's copy of an honest file is read under its honest label
    honest_trees = ("honest", "lazyu", "c6", "swapj", "chaldep")
    seen, inputs = set(), []
    for name in [t for t in honest_trees if t in T.dirs] + sorted(set(T.dirs) - set(honest_trees)):
        for f in sorted(os.listdir(T.dirs[name])):
            p = os.path.join(T.dirs[name], f)
            if f.endswith(".vo") and os.path.isfile(p):
                h = sha256(p)
                if h not in seen:
                    seen.add(h)
                    inputs.append(("%s/%s" % (name, f), p))
    with open(os.path.join(d, "list"), "w") as f:
        f.write("".join("%s\t%s\n" % i for i in inputs))
    rc, out = E.step(["./diff.exe", "list"], cwd=d, limit=600)
    if rc == 124:
        return "the differential program did not end within its limit"
    if rc != 0:
        return "the differential program did not complete"
    rows = {}
    for l in out.splitlines():
        parts = l.split("\t")
        if len(parts) >= 3 and parts[0] in ("accepted", "refused", "mismatch"):
            rows.setdefault((parts[1], parts[2]), []).append(parts[0])
    want = {(label, s) for label, _ in inputs for s in ("summary", "library", "opaques")}
    if set(rows) != want or any(len(v) != 1 for v in rows.values()):
        return "the differential program did not report every segment once"
    if any(v == ["mismatch"] for v in rows.values()):
        return "a decode differs from the other decode or from the scanner's counts"
    if rows.get(("lazyu-poke/Dep.vo", "opaques")) != ["refused"]:
        return "lazyopaque (u)'s damaged table was not refused"
    honest = [k for k in rows if k[0].split("/")[0] in honest_trees]
    if not honest or any(rows[k] != ["accepted"] for k in honest):
        return "an honest segment was refused"
    return None


# ------------------------------------------------------------------------------------------------ main

def read_inventory(path):
    """[(id, paths, condition)] of misc/rocqchk_cyclic.sh's list."""
    out = []
    with open(path) as f:
        for line in f:
            parts = line.rstrip("\n").split("\t")
            if parts and parts[0]:
                out.append((parts[0], parts[1], parts[2] if len(parts) > 2 else ""))
    return out


def in_this_run(entry, limit):
    """An id marked tag-above-limit (U1-tag-244, U1-tag-245) is held only where its tag is above the runtime's
    limit (OCaml 5); where the limit could not be read it is held, and fails as not run."""
    iid, _, cond = entry
    if cond != "tag-above-limit":
        return True
    return limit is None or int(iid.rsplit("-", 1)[1]) > limit


def judge_all(specs, results, refs, diff_reason):
    """{id: reason or None}; an id with a missing run is "not run"."""
    by_id = {}
    for s in specs:
        by_id.setdefault(s.id, []).append(s)
    out = {}
    for iid, ss in by_id.items():
        if any(results.get(s.name) is None for s in ss):
            out[iid] = "not run"
            continue
        reasons = []
        for s in ss:
            try:
                reasons.append(s.judge(results[s.name], refs))
            except Exception:
                traceback.print_exc(file=sys.stderr)
                reasons.append("the judge could not read the run")
        bad = [r for r in reasons if r]
        if not bad:
            out[iid] = None
        elif iid.startswith("U"):
            accepted = isinstance(ss[0].judge, Accept)
            out[iid] = "not accepted on every placement" if accepted else \
                "not refused with the loader's diagnostic on every placement"
        else:
            out[iid] = bad[0]
    c6 = {k: [results.get(s.name) for s in v] for k, v in by_id.items() if k.startswith("C6-")}
    out["C6-linear"] = c6_linear(c6)
    out["DIFF-corpus"] = diff_reason
    return out


def details(specs, results, refs, verdicts):
    """On stderr, for each failed id: one line per run (its outcome and its judge's reason), then the command and
    the last lines of output of its first failed run."""
    shown = set()
    for s in specs:
        if verdicts.get(s.id) is None:
            continue
        res = results.get(s.name)
        if res is None:
            sys.stderr.write("--- %s: not run (trees %s)\n" % (s.name, ", ".join(s.trees())))
            continue
        reason = s.judge(res, refs)
        sys.stderr.write("--- %s: status %s, window %s, marks %d, verdict file %s: %s\n"
                         % (s.name, res.status, res.window, len(res.marks),
                            "yes" if res.verdict is not None else "no", reason or "ok"))
        if reason and s.id not in shown:
            shown.add(s.id)
            sys.stderr.write("    $ %s\n" % " ".join(res.argv))
            for l in res.lines[-15:]:
                sys.stderr.write("    | %s\n" % l)


def main(work, inventory_path):
    inventory = read_inventory(inventory_path)
    E = Env(work)
    if not (SAFE_PATH.match(work) and E.bin and E.coqc):
        sys.stderr.write("rocqchk_cyclic: $BIN, $coqc or the work directory %s is unusable\n" % work)
        return not_run(inventory, None)
    T = Trees(E)
    build_fixtures(E, T)
    limit = tag_limit(E, T)
    build_trees(E, T, limit)
    specs = case_table(limit)
    R = Runner(E, T)
    refs_specs = {}
    for s in specs:
        ref = getattr(s.judge, "ref", None)
        if ref is not None and ref.key() not in refs_specs:
            ref.name = "ref-%d" % (len(refs_specs) + 1)
            refs_specs[ref.key()] = ref
    todo = [s for s in specs if R.runnable(s)] + [r for r in refs_specs.values() if R.runnable(r)]
    results, refs = {}, {}
    with concurrent.futures.ThreadPoolExecutor(max_workers=min(4, os.cpu_count() or 1)) as pool:
        futs = {pool.submit(R.run, s): s for s in todo}
        diff_fut = pool.submit(diff_corpus, E, T)
        for fut in concurrent.futures.as_completed(list(futs)):
            s = futs[fut]
            try:
                res = fut.result()
            except Exception:
                traceback.print_exc(file=sys.stderr)
                continue
            if s.id is None:
                refs[s.key()] = res
            else:
                results[s.name] = res
        try:
            diff_reason = diff_fut.result()
        except Exception:
            traceback.print_exc(file=sys.stderr)
            diff_reason = "not run"
    verdicts = judge_all(specs, results, refs, diff_reason)
    held = [e for e in inventory if in_this_run(e, limit)]
    known = {e[0] for e in held}
    for iid in sorted(set(verdicts) - known):
        sys.stderr.write("rocqchk_cyclic: the case table has %s, which the inventory does not hold\n" % iid)
    failed = False
    for iid, paths, _ in held:
        reason = verdicts.get(iid, "not run")
        if reason is None:
            print("ok %s" % iid)
        else:
            failed = True
            print("FAIL %s (path %s): %s" % (iid, paths, reason))
    sys.stdout.flush()
    if os.environ.get("ROCQCHK_CYCLIC_DETAILS"):
        details(specs, results, refs, verdicts)
        for name, why in sorted(T.failed.items()):
            sys.stderr.write("--- tree %s missing: %s\n" % (name, why))
    return 1 if failed else 0


def not_run(inventory, limit):
    """Every id of the inventory as not run: what the run prints when it could not get as far as its cases."""
    for iid, paths, cond in inventory:
        if in_this_run((iid, paths, cond), limit):
            print("FAIL %s (path %s): not run" % (iid, paths))
    return 1


if __name__ == "__main__":
    try:
        code = main(sys.argv[1], sys.argv[2])
    except Exception:
        traceback.print_exc(file=sys.stderr)
        code = not_run(read_inventory(sys.argv[2]), None)
    sys.exit(code)
