# How many square edges can a direction carry?

Fix any direction h in a signed d-dimensional Hilbert cube of integer squares.
Delete that direction. Each distinct sum on the remaining face supplies a parallel
edge from a square x to x+h. Count this same set of edges twice.

* **From below.** If S is a partial face and T contains S and its translate by a
  new direction, every point of S is one or two steps behind a point of T ∖ S.
  Otherwise there are four squares in arithmetic progression. Each new point
  accounts for at most two old ones. Starting at 1, iterate g ↦ ⌈3g/2⌉ for d−1 steps.
* **From above.** Write x = u² and x+h = v². Sort |v−u| and |v+u| into p ≤ q.
  They have the same parity and pq = |h|. The identity p²+q² = 4x+2h
  recovers x even for negative h. Hence different starts require different pairs.

Thus every direction supports at least g(d−1) such pairs. The Lean declaration
is Erdos782Bridge.generator_bound in Edges.lean. It assumes neither distinct
subset sums nor a conjectural bound on square rectangles. Repeated and negative
directions are allowed. This is a necessary condition, not a construction.

The criterion is tight for dimension two. Take base 1 and directions 24, 24,
giving 1, 25, 25, 49. For 24 the only admissible pairs
are (2,12) and (4,6), and g(1) = 2.

The two-sided rectangle transfer is separate. If a 100 by 100 square rectangle
is excluded, 22 directions are impossible, since g(11) = 140. This is an
illustration, not a numerical claim about the rectangle threshold.

## Credit and scope

The growth method follows Dietmann and Elsholtz, [Hilbert cubes in progression-free sets](https://www.math.tugraz.at/discrete/publications/projects/files/elsholtz3.pdf).
The four-square descent is adapted from [Tomasz Hoogendijk's Codex experiment](https://github.com/TomaszHoogendijk/lean-proofs/blob/835c0a2dea6609f31c04786944cc1d1eb7732245/erdos-782/Erdos782.lean)
under Apache-2.0, following van der Poorten. We omit the FC wrapper and prove
the signed transport. Peilin Liu's JSP642 supplies the separate qualitative
resolution. The development is AI-assisted and makes no priority claim.

## Formal Conjectures corollary

Dietmann.lean derives the exact Dietmann–Elsholtz quantifiers from the
uniform square-grid theorem in JSP642. In fact every envelope tending to
infinity eventually dominates every signed square-cube dimension.
This argument gives no numerical threshold. The parallel-edge theorem
above is independent of JSP642.
