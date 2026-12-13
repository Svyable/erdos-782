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

# --- Adapter sharpness controls (2026-12-13) ---
# card_sums equality: equal positive generators attain exactly d+1 sums,
# so the cube split cannot be improved from subset-sum cardinality alone.
for d in range(8):
    s = {0}
    for _ in range(d):
        s |= {x + 1 for x in s}
    check(len(s) == d + 1, f"card_sums equality failed d={d}")
# Pigeonhole equality: Eulerian circuit in the de Bruijn graph with
# each length-(K2-1) gap word used exactly K1-1 times gives a gap
# sequence with (K1-1)*(C+1)^(K2-1) windows and no K1 identical
# windows -- one window below the adapter threshold.  Hence the
# quasi-progression bound is sharp given gap data alone.
def eulerian_gap_sequence(q, k1, k2):
    # vertices: words of length k2-2 (empty word if k2=2... k2>=2 here);
    # edges: words of length k2-1, each with multiplicity k1-1.
    from collections import defaultdict
    adj = defaultdict(list)
    def words(n):
        if n == 0:
            yield ()
        else:
            for w in words(n - 1):
                for c in range(q):
                    yield w + (c,)
    for w in words(k2 - 1):
        for _ in range(k1 - 1):
            adj[w[:-1] if k2 > 2 else ()].append(w)
    # Hierholzer
    stack_v = [() if k2 == 2 else (0,) * (k2 - 2)]
    stack_e = []
    circuit = []
    while stack_v:
        v = stack_v[-1]
        if adj[v]:
            w = adj[v].pop()
            stack_v.append(w[1:] if k2 > 2 else ())
            stack_e.append(w)
        else:
            stack_v.pop()
            if stack_e:
                circuit.append(stack_e.pop())
    circuit.reverse()
    check(len(circuit) == (k1 - 1) * q ** (k2 - 1),
          f"eulerian edge count q={q} k1={k1} k2={k2}")
    # gap sequence: first edge word, then last symbol of each next edge
    gaps = list(circuit[0]) + [w[-1] for w in circuit[1:]]
    windows = [tuple(gaps[i:i + k2 - 1]) for i in range(len(gaps) - k2 + 2)]
    from collections import Counter
    cnt = Counter(windows)
    check(len(windows) == (k1 - 1) * q ** (k2 - 1)
          and max(cnt.values()) == k1 - 1,
          f"pigeonhole sharpness q={q} k1={k1} k2={k2}")
    return len(gaps)
sharp_cases = [(2, 3, 3), (3, 3, 3), (2, 4, 4), (2, 2, 5), (4, 3, 2)]
for q, k1, k2 in sharp_cases:
    eulerian_gap_sequence(q, k1, k2)
# Rectangle lower bound: 2x2 square rectangle exists, so any valid
# square-rectangle side K satisfies K >= 3.
A, B = {0, 16}, {0, 9}
check(all(int((a + b) ** 0.5) ** 2 == a + b for a in A for b in B),
      "2x2 rectangle")
# Asymmetric rectangles are unbounded on one side (2 x 16): D with
# many representations as a difference of squares.  This is why the
# donor obstruction must be square (both sides large), and why the
# asymmetric adapters do not by themselves give numeric ceilings.
D = 3 * 5 * 7 * 11 * 13
pairs = []
for u in range(1, int(D ** 0.5) + 1):
    if D % u == 0:
        v = D // u
        if (u + v) % 2 == 0:
            pairs.append(((v - u) // 2, (v + u) // 2))
check(len(pairs) >= 8, f"2xN rectangle pairs {len(pairs)}")
print(f"adapter sharpness: card_sums equality d<=7, eulerian pigeonhole "
      f"equality {sharp_cases}, 2x2 rectangle (K>=3), "
      f"2x{len(pairs)} asymmetric rectangle")
