#!/usr/bin/env python3
"""BET-2483: byte edits of a .vo file's header and table of segments (lib/objFile.ml's layout, every integer
big-endian: int32 magic, int32 version, int64 position of the table; the segments, each its data then its 16-byte
MD5; the table: int32 count, then per entry int32 name length, the name, int64 position, int64 length, 16-byte MD5).

  vot.py table FILE                         print the table: index, name, position, length, MD5 ok
  vot.py rename FILE OLD NEW                rename an entry in place (NEW has OLD's length)
  vot.py position FILE SEG N                the entry SEG's position := N (signed; "end+K" is the file size + K)
  vot.py namelen FILE I N                   entry I's (from 0) name length := N (unsigned 32 bits, 0x... allowed)
  vot.py namelen-left FILE I D              entry I's name length := the bytes left after that length field + D
  vot.py count FILE N                       the count := N (unsigned 32 bits)
  vot.py sumpos FILE N                      the table's position := N (signed; "end+K" allowed)
  vot.py sumpos-entry FILE I K              the table's position := entry I's offset + K (inside that entry)
  vot.py cut FILE SEG FIELD                 the file cut one byte into the entry SEG's FIELD (pos, len or digest);
                                            SEG must be the last entry
  vot.py truncate FILE N                    keep the first N bytes
  vot.py headsim FILE                       print what the head's ObjFile.open_in does with the file (plan D4, D11)
  vot.py magic FILE N / version FILE N      the header's magic number or version := N (unsigned 32 bits)
  vot.py point FILE SEG OTHER               the entry SEG := OTHER's position, length and MD5 (in place)
  vot.py wrongtype FILE SEG OTHER           the segment SEG's data := OTHER's data, the file rewritten with fresh
                                            MD5s (test-suite/misc/rocqchk_lazyopaque.sh's `vo wrongtype`)

Each edit prints one `verified ...` line: the edit read back from the written file.
"""
import hashlib
import struct
import sys

MAGIC = 0x436F7121


def rd(p):
    with open(p, "rb") as f:
        return f.read()


def wr(p, b):
    with open(p, "wb") as f:
        f.write(b)


def num(s, size=None):
    if s.startswith("end+") or s.startswith("end-"):
        return (size or 0) + int(s[3:])
    return int(s, 0)


def table(b):
    """[(index, name, pos, len, md5, entry offset)] of the table, and the table's position."""
    (sp,) = struct.unpack_from(">q", b, 8)
    (n,) = struct.unpack_from(">I", b, sp)
    off, out = sp + 4, []
    for i in range(n):
        (nl,) = struct.unpack_from(">I", b, off)
        name = bytes(b[off + 4:off + 4 + nl]).decode("latin-1")
        pos, ln = struct.unpack_from(">qq", b, off + 4 + nl)
        h = bytes(b[off + 4 + nl + 16:off + 4 + nl + 32])
        out.append((i, name, pos, ln, h, off))
        off += 4 + nl + 32
    return out, sp


def entry(b, name):
    for e in table(b)[0]:
        if e[1] == name:
            return e
    raise SystemExit("no segment " + name)


def segments(b):
    """{name: data} of an intact file, each checked against its MD5."""
    out = {}
    for _, name, pos, ln, h, _ in table(b)[0]:
        data = b[pos:pos + ln]
        if hashlib.md5(data).digest() != h:
            raise SystemExit(name + ": bad segment MD5")
        out[name] = data
    return out


def write_segments(p, ver, segs):
    """test-suite/misc/vo_segments.py's write: the segments in name order, fresh MD5s and table."""
    out = bytearray(struct.pack(">II", MAGIC, ver)) + struct.pack(">Q", 0)
    summ = []
    for name in sorted(segs):
        data = segs[name]
        pos = len(out)
        out += data
        h = hashlib.md5(data).digest()
        out += h
        summ.append((name, pos, len(data), h))
    sp = len(out)
    out += struct.pack(">I", len(summ))
    for name, pos, ln, h in summ:
        nb = name.encode()
        out += struct.pack(">I", len(nb)) + nb + struct.pack(">QQ", pos, ln) + h
    struct.pack_into(">Q", out, 8, sp)
    wr(p, bytes(out))


def headsim(b):
    """What the head's ObjFile.open_in (plan decisions D4 and D11, table T1) does with the bytes b, as one line:
    the reads of lib/objFile.ml in order, with the name-length rule checked before each name (signed int32 < 0:
    Negative; more than the bytes left: Past_end, the base's premature-end text). The version is not checked."""
    size = len(b)

    def i32(o):
        return struct.unpack_from(">i", b, o)[0]
    if size < 8:
        return "premature end of file (header)"
    if struct.unpack_from(">I", b, 0)[0] != MAGIC:
        return "bad magic number"
    if size < 16:
        return "premature end of file (table position)"
    (sp,) = struct.unpack_from(">q", b, 8)
    if sp < 0:
        return "table position %d: a seek before the start of the file" % sp
    if sp + 4 > size:
        return "premature end of file (count)"
    n, off, k = i32(sp), sp + 4, 0
    while n != 0:
        if off + 4 > size:
            return "premature end of file (entry %d's name length)" % k
        nlen = i32(off)
        off += 4
        if nlen < 0:
            return "Negative: entry %d declares a name of %d bytes" % (k, nlen)
        if nlen > size - off:
            return "Past_end: entry %d's name of %d bytes, %d bytes left: premature end of file" % (k, nlen, size - off)
        off += nlen
        if off + 32 > size:
            return "premature end of file (entry %d's position, length or digest)" % k
        off += 32
        k += 1
        n = ((n - 1 + 2 ** 31) % 2 ** 32) - 2 ** 31
    return "ok: %d entries" % k


def main(argv):
    if len(argv) < 3:
        raise SystemExit(__doc__)
    cmd, p = argv[1], argv[2]
    b = bytearray(rd(p))
    if cmd == "table":
        es, sp = table(b)
        print("file %s: %d bytes, table at %d, %d entries" % (p, len(b), sp, len(es)))
        for i, name, pos, ln, h, off in es:
            ok = hashlib.md5(bytes(b[pos:pos + ln])).digest() == h if 0 <= pos and pos + ln <= len(b) else False
            print("%d\t%s\tpos=%d\tlen=%d\tmd5=%s\tentry_at=%d" % (i, name, pos, ln, "ok" if ok else "bad", off))
        return
    if cmd == "headsim":
        print("headsim %s: %s" % (p, headsim(bytes(b))))
        return
    if cmd == "rename":
        old, new = argv[3], argv[4]
        if len(old) != len(new):
            raise SystemExit("rename keeps the name's length")
        _, _, _, _, _, off = entry(b, old)
        b[off + 4:off + 4 + len(old)] = new.encode()
        wr(p, bytes(b))
        entry(rd(p), new)
        print("verified rename: %s: entry %s is now %s" % (p, old, new))
    elif cmd == "position":
        seg, v = argv[3], num(argv[4], len(b))
        _, name, _, _, _, off = entry(b, seg)
        struct.pack_into(">q", b, off + 4 + len(name), v)
        wr(p, bytes(b))
        print("verified position: %s: entry %s position %d" % (p, seg, entry(rd(p), seg)[2]))
    elif cmd in ("namelen", "namelen-left"):
        i = int(argv[3])
        es, _ = table(b)
        off = es[i][5]
        v = num(argv[4]) & 0xFFFFFFFF if cmd == "namelen" else (len(b) - (off + 4)) + int(argv[4])
        struct.pack_into(">I", b, off, v & 0xFFFFFFFF)
        wr(p, bytes(b))
        (got,) = struct.unpack_from(">I", rd(p), off)
        print("verified %s: %s: entry %d's name length 0x%08X (%d bytes left after the length field)"
              % (cmd, p, i, got, len(b) - (off + 4)))
    elif cmd == "count":
        _, sp = table(b)
        struct.pack_into(">I", b, sp, num(argv[3]) & 0xFFFFFFFF)
        wr(p, bytes(b))
        print("verified count: %s: count 0x%08X" % (p, struct.unpack_from(">I", rd(p), sp)[0]))
    elif cmd in ("sumpos", "sumpos-entry"):
        v = num(argv[3], len(b)) if cmd == "sumpos" else table(b)[0][int(argv[3])][5] + int(argv[4])
        struct.pack_into(">q", b, 8, v)
        wr(p, bytes(b))
        print("verified sumpos: %s: table position %d (file %d bytes)" % (p, struct.unpack_from(">q", rd(p), 8)[0], len(b)))
    elif cmd == "cut":
        seg, field = argv[3], argv[4]
        es, _ = table(b)
        i, name, _, _, _, off = entry(b, seg)
        if i != len(es) - 1:
            raise SystemExit("cut: %s is not the last entry" % seg)
        at = off + 4 + len(name) + {"pos": 0, "len": 8, "digest": 16}[field] + 1
        wr(p, bytes(b[:at]))
        print("verified cut: %s: %d bytes, one byte into entry %s's %s" % (p, len(rd(p)), seg, field))
    elif cmd == "truncate":
        n = int(argv[3])
        wr(p, bytes(b[:n]))
        print("verified truncate: %s: %d bytes" % (p, len(rd(p))))
    elif cmd in ("magic", "version"):
        struct.pack_into(">I", b, 0 if cmd == "magic" else 4, num(argv[3]) & 0xFFFFFFFF)
        wr(p, bytes(b))
        print("verified %s: %s: magic 0x%08X version 0x%08X" % ((cmd, p) + struct.unpack_from(">II", rd(p), 0)))
    elif cmd == "point":
        seg, other = argv[3], argv[4]
        _, _, opos, oln, oh, _ = entry(b, other)
        _, name, _, _, _, off = entry(b, seg)
        struct.pack_into(">qq", b, off + 4 + len(name), opos, oln)
        b[off + 4 + len(name) + 16:off + 4 + len(name) + 32] = oh
        wr(p, bytes(b))
        e = entry(rd(p), seg)
        print("verified point: %s: entry %s := %s's position %d, length %d" % (p, seg, other, e[2], e[3]))
    elif cmd == "wrongtype":
        seg, other = argv[3], argv[4]
        (ver,) = struct.unpack_from(">I", b, 4)
        segs = segments(bytes(b))
        segs[seg] = segs[other]
        write_segments(p, ver, segs)
        print("verified wrongtype: %s: segment %s holds %s's data (%d bytes)" % (p, seg, other, len(segments(rd(p))[seg])))
    else:
        raise SystemExit("unknown command " + cmd)


if __name__ == "__main__":
    main(sys.argv)
