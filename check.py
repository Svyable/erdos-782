"""Finite controls for the Erdős #782 quantitative bridges.

Positive controls: signed subset sums always give at least d+1 distinct sums
(the card_sums invariant), and exact-threshold quasi-progression gap
sequences always contain K starts with identical window shape.
Falsifier/boundary controls: a zero generator breaks the d+1 bound, and
one term below threshold need not repeat a gap.

These controls are independent checks, not proofs; the Lean modules are
the proof. Guards are explicit raises so they survive `python3 -O`.
"""
from itertools import product


def check(cond, msg):
    if not cond:
        raise AssertionError(msg)


nc = 0
for d in range(7):
    for bs in product((-3, -2, -1, 1, 2, 3), repeat=d):
        s = {0}
        for b in bs:
            s |= {x + b for x in s}
        check(len(s) >= d + 1, f"subset-sum bound failed for {bs}")
        for split in (d // 2, (d + 1) // 2):
            a = {0}
            c = {0}
            for b in bs[:split]:
                a |= {x + b for x in a}
            for b in bs[split:]:
                c |= {x + b for x in c}
            check({x + y for x in a for y in c} == s,
                  f"split-sum decomposition failed for {bs} at {split}")
        nc += 1
check(len({0, 1, -1}) == 3, "signed control")
check(len({0} | {0 + 0}) < 2, "zero-generator falsifier must break d+1")

nq = 0
for k, cap in [(2, 0), (2, 1), (2, 2), (3, 0), (3, 1), (4, 0)]:
    length = (cap + 1) ** (k - 1) * (k - 1) + k
    for w in product(range(cap + 1), repeat=length - 1):
        x = [0]
        for gap in w:
            x.append(x[-1] + 2 + gap)
        classes = {}
        for i in range(length - k + 1):
            classes.setdefault(w[i:i + k - 1], []).append(i)
        inds = next(v for v in classes.values() if len(v) >= k)
        offsets = {x[inds[0] + j] - x[inds[0]] for j in range(k)}
        check(len(offsets) == k and len({x[i] for i in inds}) >= k,
              f"rectangle shape failed k={k} cap={cap} w={w}")
        check(all(x[i] + j in x for i in inds for j in offsets),
              f"rectangle containment failed k={k} cap={cap} w={w}")
        nq += 1
for cap in range(5):
    w = tuple(range(cap + 1))
    check(len(set(w)) == len(w), "below-threshold control: no repeated gap")
print(f"{nc} signed vectors, {nq} exact-threshold gap sequences; "
      "zero and below-threshold controls passed")
