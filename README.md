# Erdős #782 — quantitative square-rectangle bridges

Territory repo for Erdős problem #782, extracted 2026-12-13 from
[Svyable/unsolved-math-lab PR #169](https://github.com/Svyable/unsolved-math-lab/pull/169)
(head `9f6305f3284e084dcdc5844e3d3648d1889b6846`) because the lane is
self-contained: exact Formal Conjectures statements, its own Lean replay
workflow, and quantitative next steps that do not belong in the general lab.

## Exact target

Formal Conjectures `ErdosProblems/782.lean` asks, in two parts:

1. **Quasi-progressions.** Is there a fixed `C > 0` such that the squares
   contain a quasi-progression of every length `k` (steps in `[d, d+C]`)?
2. **Hilbert cubes.** Does every dimension `d` admit a Hilbert cube
   `a + {subset sums of nonzero generators b₁,…,b_d}` contained in the squares?

Both qualitative answers are already **no** in prior art: Peilin Liu's
JSP642 (`SquareGrid.integer_bound`, via OpenAI's uniform-forms theorem)
proves both exact FC negations. **No priority claim for those answers.**
Label: classical/conditional bridge with a candidate quantitative
strengthening; novelty of the quantitative forms is unaudited.

## What this repo proves

Given a side length `K` at which no `K×K` integer square-sum rectangle
exists (no `A, B` with `|A|, |B| ≥ K` and every `a + b` a square):

- **Cube ceiling.** A Hilbert cube with nonzero signed generators is
  impossible in every dimension `d ≥ 2(K−1)`. Each generator creates a new
  extreme subset sum when inserted (`card_sums`: at least `d+1` distinct
  subset sums, no positivity or distinctness assumption); splitting the
  directions into two groups of `K−1` gives two sets of at least `K`
  partial sums whose pairwise sums are all squares — a forbidden rectangle.
- **Quasi-progression ceiling.** A square quasi-progression at gap spread
  `C` is impossible at length `(K−1)(C+1)^(K−1) + K`. Colour starts by
  their `K−1` successive excess gaps; pigeonhole gives `K` starts with
  identical window shapes, hence a `K×K` rectangle.

`VerifyBridge782.lean` composes these adapters with the donor's
`SquareGrid.integer_bound` to recover the exact FC negations
(`no_square_qp_782`, `no_square_cube_782`) on the donor's definitions.

**Residual, exactly:** `K` is not computed, so these are quantitative
adapters, not numerically explicit bounds on the maximum dimension or
length. The square-rectangle bound itself is imported from the donor, not
re-proved here.

## Next flip

1. Extract an explicit `K` from the uniform-forms / `SquareGrid` argument,
   turning `2(K−1)` and `(K−1)(C+1)^(K−1)+K` into numeric ceilings.
2. Sharpen the adapters (the cube split wastes the diagonal; the
   quasi-progression colouring ignores gap correlations).
3. Independent replay of the donor closure at the pinned commit, then a
   Palomar-packaging decision (Sven's click; nothing submitted).

## Replay

CI (`.github/workflows/lean-replay.yml`) replays the full closure:
checks out the Apache-2.0 donor `peilinliu66-dev/jsp-000737-lean` at
`b9d5d0840dff05ca21088735f99836291af8c8a6` (Lean v4.34.1, Mathlib
`d13f23b723b8a846827a245b89c10fc7d3f11612`), builds `JSP642`, then compiles
`Erdos782Bridge.lean`, `VerifyBridge782.lean`, and the donor's
`Verify782.lean` with `-DwarningAsError=true`, auditing that all nine
`#print axioms` reports list only `propext`, `Classical.choice`,
`Quot.sound`. Zero `sorry`.

The standalone adapter also passed Lean 4.33.1 / Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474` with warnings fatal before
extraction (PR #169 record).

Finite controls: `python3 check.py` and `python3 -O check.py` cover
55,987 signed vectors, 1,116 exact-threshold gap sequences, and
zero-generator / below-threshold falsifier controls. Controls are
independent checks, not proofs.

## Provenance and credit

- Definitions follow Formal Conjectures #782 (© 2026 The Formal
  Conjectures Authors, Apache-2.0).
- Qualitative resolution and `SquareGrid.integer_bound`: Peilin Liu,
  JSP642, donor pin above (Apache-2.0).
- Generated-set/closed-invariant framing inspired by
  [Dao42](https://github.com/yuj1r0/dao42) (Tuomo Kiiskinen and Claude,
  pin `745cc46d48b08a2cacc2753bbeac0c94983cbe9e`); no Dao42 code included.
- Quantitative adapters: Svyable, via unsolved-math-lab PR #169.
  Extraction changes only layout, this README, and `check.py` guard style
  (explicit raises so controls survive `python3 -O`); the Lean sources are
  byte-identical to PR #169 head.

License: Apache-2.0.
