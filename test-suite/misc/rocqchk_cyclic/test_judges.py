#!/usr/bin/env python3
"""The unit test of judges.c6_linear_rule, the arithmetic of C6-linear's rule (BET-2469; the plan's table T6, its
C6-linear row, and the architect's rule dispatch://BET-2469/comment/4116c4dc-ab3f-4767-b98e-001b7c8b820f): one test
for each boundary row, and the order of the checks, which decides the reason when two checks fail. It is pure: it
starts no process and reads no file. misc/rocqchk_cyclic.sh runs it before run.py, and fails when it fails:

  python3 -B misc/rocqchk_cyclic/test_judges.py     (from test-suite/)
  python3 -B -m unittest test_judges                (from test-suite/misc/rocqchk_cyclic/)

The reasons below are the judge's texts, written out again rather than taken from judges.py."""
import os
import sys
import unittest

sys.dont_write_bytecode = True  # no __pycache__ in the source tree
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cases import C6_RUNS  # noqa: E402
from judges import c6_linear, c6_linear_rule  # noqa: E402

LABELS = [label for label, _ in C6_RUNS]  # N, 2N, 4N
LIBS = ["T.C6_%d" % n for _, n in C6_RUNS]
KEYS = ("objects", "edges", "lookups")

# Counters that pass every check: each counter grows 2 times at each step, lookups stay below edges, and each run's
# bytes equal its library value's length.
LENGTHS = (61234, 122468, 244936)
BASE = {"objects": (400, 800, 1600), "edges": (4000, 8000, 16000), "lookups": (40, 80, 160)}
# The value of a counter at the run a step starts from: N for step 0 (N to 2N), 2N for step 1 (2N to 4N).
FROM = (400, 800)


def counts(**over):
    """The counters of the three runs: BASE and bytes = LENGTHS, each counter named in `over` set to its three
    values."""
    vals = dict(BASE, bytes=LENGTHS)
    vals.update(over)
    return [{k: vals[k][i] for k in ("bytes",) + KEYS} for i in range(3)]


def grown(step, b):
    """The three values of a counter that goes from FROM[step] to b at `step` and grows 2 times at the other step."""
    return (FROM[0], b, 2 * b) if step == 0 else (FROM[0], FROM[1], b)


def rule(cs, lengths=LENGTHS, unread=None):
    return c6_linear_rule(C6_RUNS, cs, list(lengths), unread)


def t_growth(k, step):
    return "%s grows by more than 2.25 times from %s to %s" % (k, LABELS[step], LABELS[step + 1])


def t_bytes(i):
    return "bytes is not the library value's length for %s" % LIBS[i]


def t_lookups(i):
    return "lookups exceed edges at %s" % LABELS[i]


class C6LinearRule(unittest.TestCase):

    def test_runs(self):
        self.assertEqual(C6_RUNS, (("N", 2000), ("2N", 4000), ("4N", 8000)))

    def test_passing_counters(self):
        self.assertIsNone(rule(counts()))

    # each of objects, edges and lookups, at each step, at the ratio num / den, plus `extra`
    def growth(self, num, den, extra, fails):
        for k in KEYS:
            for step in (0, 1):
                with self.subTest(counter=k, step="%s to %s" % (LABELS[step], LABELS[step + 1])):
                    self.assertEqual(FROM[step] * num % den, 0)
                    b = FROM[step] * num // den + extra
                    self.assertEqual(rule(counts(**{k: grown(step, b)})), t_growth(k, step) if fails else None)

    def test_growth_2_24_ok(self):
        self.growth(56, 25, 0, False)

    def test_growth_2_25_ok(self):
        self.growth(9, 4, 0, False)

    def test_growth_just_above_2_25_fails(self):
        self.growth(9, 4, 1, True)

    def test_growth_2_26_fails(self):
        self.growth(113, 50, 0, True)

    def test_lookups_equal_edges_ok(self):
        self.assertIsNone(rule(counts(lookups=BASE["edges"])))

    def test_lookups_edges_plus_one_fails(self):
        for i in range(3):
            with self.subTest(run=LABELS[i]):
                lookups = list(BASE["edges"])
                lookups[i] += 1
                self.assertEqual(rule(counts(lookups=lookups)), t_lookups(i))

    def test_bytes_equal_length_ok(self):
        self.assertIsNone(rule(counts(bytes=LENGTHS), LENGTHS))

    def bytes_off(self, d):
        for i in range(3):
            with self.subTest(run=LABELS[i]):
                b = list(LENGTHS)
                b[i] += d
                self.assertEqual(rule(counts(bytes=b), LENGTHS), t_bytes(i))

    def test_bytes_length_plus_one_fails(self):
        self.bytes_off(1)

    def test_bytes_length_minus_one_fails(self):
        self.bytes_off(-1)

    # The order of the checks: bytes, in run order; the reason a run could not be read; growth, objects then edges
    # then lookups, each N to 2N then 2N to 4N; lookups <= edges, in run order.

    def test_order_bytes_before_growth_and_lookups(self):
        cs = counts(bytes=(LENGTHS[0], LENGTHS[1], LENGTHS[2] + 1), objects=grown(0, 901), lookups=(4001, 8000, 16000))
        self.assertEqual(rule(cs), t_bytes(2))

    def test_order_bytes_in_run_order(self):
        self.assertEqual(rule(counts(bytes=(LENGTHS[0] - 1, LENGTHS[1], LENGTHS[2] + 1))), t_bytes(0))

    def test_order_growth_counter_before_step(self):
        self.assertEqual(rule(counts(objects=grown(1, 1801), edges=(4000, 9001, 18002))), t_growth("objects", 1))
        self.assertEqual(rule(counts(edges=(4000, 8000, 18001), lookups=grown(0, 901))), t_growth("edges", 1))

    def test_order_growth_steps_in_order(self):
        self.assertEqual(rule(counts(objects=(400, 1000, 2500))), t_growth("objects", 0))

    def test_order_growth_before_lookups(self):
        self.assertEqual(rule(counts(objects=grown(0, 901), lookups=(4001, 8000, 16000))), t_growth("objects", 0))

    def test_order_lookups_in_run_order(self):
        self.assertEqual(rule(counts(lookups=(4000, 8001, 16001))), t_lookups(1))

    def test_order_read_bytes_before_unread(self):
        cs = counts(bytes=(LENGTHS[0], LENGTHS[1] + 1, LENGTHS[2]))
        self.assertEqual(rule(cs[:2], LENGTHS[:2], "not run"), t_bytes(1))
        self.assertEqual(rule(cs[:1], LENGTHS[:1], "not run"), "not run")

    def test_order_unread_before_growth_and_lookups(self):
        cs = counts(objects=grown(0, 901), lookups=(4001, 8000, 16000))
        self.assertEqual(rule(cs[:2], LENGTHS[:2], "not run"), "not run")
        self.assertEqual(rule([], [], "not run"), "not run")

    def test_c6_linear_passes_its_reading_reason(self):
        self.assertEqual(c6_linear({}, C6_RUNS), "not run")


if __name__ == "__main__":
    unittest.main()
