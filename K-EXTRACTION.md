# Erdős #782 — explicit-K extraction ledger

Label: **classical/conditional**. The qualitative answers (both exact
Formal Conjectures negations) are Peilin Liu's, via OpenAI's
uniform-forms theorem (`SquareGrid.integer_bound`, donor pin
`b9d5d0840dff05ca21088735f99836291af8c8a6`). This file traces exactly
where a numeric rectangle side `K` would come from, what is already
explicit, and the single uncontrolled constant where numerics stop.
No numeric `K` is claimed.

## What an explicit K would give

From the Lean adapters in `Erdos782Bridge.lean` (including the
asymmetric forms and ceiling corollaries added 2026-12-13), a valid
square-rectangle side `K ≥ 2` (no `A, B` with `|A|, |B| ≥ K` and all
`a + b` squares) yields:

- Hilbert cube dimension ceiling: `d + 3 ≤ 2K` (`cube_dim_ceiling`);
- quasi-progression length ceiling at gap spread `C`:
  `length < (C+1)^(K-1) * (K-1) + K` (`qp_length_ceiling`);
- asymmetric forms: no cube in dimension `(K1-1)+(K2-1)` and no
  quasi-progression of length `(C+1)^(K2-1)*(K1-1)+K2` from a
  `K1 × K2` rectangle obstruction.

Conditional illustrations only (`K ≥ 3` is forced by the explicit
`2 × 2` rectangle `A = {0,16}`, `B = {0,9}`; see `check.py`):

| K | cube dim ≤ | QP length < (C=1) | QP length < (C=2) |
|---|-----------|-------------------|-------------------|
| 3 | 3 | 11 | 21 |
| 4 | 5 | 28 | 85 |
| 5 | 7 | 81 | 329 |
| 10 | 17 | 4618 | 177157 |

The adapters are sharp for the information they use, so they are not
the bottleneck: equal generators attain `card_sums = d + 1`, and an
Eulerian circuit in the de Bruijn graph attains the pigeonhole bound
for gap sequences (both controls in `check.py`, normal and `-O`).
Asymmetric rectangles alone cannot give numerics: `2 × 14` square
rectangles exist (`check.py`), and `2 × N` for arbitrary `N` by
choosing the row difference with many representations as a
difference of squares. The obstruction must be square.

## Exact formula for K in the donor argument

Reading the donor closure at the pinned commit (text audit;
`SquareGrid.lean`, `SquareGrid/{Avoid,Height,Frames,Local}.lean`,
`OAI/.../LinearForms/{UniformBound,JetCount/Degree}.lean`):

1. `SquareGrid.rational_bound` takes `K = max 2 K₀` where `K₀` comes
   from `avoid_rectangle`, i.e. Schwartz–Zippel (`grid_avoid` /
   `product_avoid`): for a nonzero polynomial `Q` in the
   `Param = I ⊕ I` variables (`|Param| = 8`),
   `K₀ = 1 + Σᵢ degreeOfᵢ Q`.
2. `Q = bind₁ (form ∘ idx base) P_total * ∏_{p : Cell} form p`,
   where `Cell = Fin 4 × Fin 4` (16 linear forms, total degree 16)
   and `P_total = P * ∏_{q : logHeight₁ q ≤ B} (X_(inl 1) - q X_(inl 0))`
   (`SquareGrid.obstruction`, Northcott finiteness).
3. Hence, with `D = totalDegree P` and
   `N_B = #{q ∈ ℚ : logHeight₁ q ≤ B}`:
   `totalDegree Q ≤ D + N_B + 16` (pullback by linear forms does not
   raise total degree; each Northcott factor is linear), and
   `Σᵢ degreeOfᵢ Q ≤ 8 * totalDegree Q`, so

   ```
   K ≤ 1 + 8 * (D + N_B + 16).
   ```

   This degree bookkeeping is a text-level derivation from the donor
   definitions, not yet a Lean theorem in this repo; formalizing it
   against the donor closure is a concrete next step (it needs
   `MvPolynomial.degreeOf` / `totalDegree` bind₁ bounds).
4. `P` is homogeneous of degree
   `D = exceptionalDegree (card Coord) (card Frame) E` with
   `Coord = Fin 4 ⊕ Fin 3` (card 7), `Frame = Bool × Fin 4 × (Fin 4 → Fin 4)`
   (card `2 * 4 * 256 = 2048`), and `E = 1411200` chosen so the
   linear-forms factor is `7 + 100*49*16/E = 7 + 1/18`, against the
   selection gain `(4/9)*16 = 64/9`; the margin `64/9 - (7+1/18) = 1/18`
   gives `B = 18 * C * cost 1 ℚ` in `SquareGrid.bounded`, where `C`
   is the uniform-forms constant at `u = 1` and `cost 1 ℚ = 1`
   (finrank 1, discriminant of ℚ is 1), so `B = 18C`.

## The degree D is explicit (closed form, tower-sized)

`exceptionalDegree n b E = (rise n)^[number n b E] (unitScale n E (number n b E))`
with `rise n a = 2(n+1) * jump^[n] a`, `jump a = a(a+1)`. At
`n = 7`, `b = 2048`, `E = 1411200` (exact arithmetic):

- `coarse 7 = (2*3^5)^7 * 2 + 1 = 12808075545343924993`;
- `tests = 2048 * (7 * 1411201^7 + 1)`, a 48-digit integer;
- `dilation = 1411201 * (7 * 14112002) + 1 = 139404099340815`;
- `Q = tests * dilation^7`, a 147-digit integer;
- `number = slots = 3^(20 + 4*(10E)*((2Q+1)*coarse 7))`, where the
  exponent is a 174-digit integer (`log10 number ≈ 1.13e173`);
- `D = (rise 7)^[number] (unitScale 7 E number)` — iteration of a
  degree-128-ish polynomial `number` times. Explicit as a closed
  form; not evaluable, and the donor source says so
  ("This grows extremely fast; not intended for actual evaluation").

Tradeoff note: any `E > 705600` makes the factor `< 64/9`; smaller
`E` shrinks `D` but blows up the margin multiplier in
`B = C / (1/9 - 78400/E)`. Optimizing `E` is meaningless until `C`
is bounded.

## The exact wall: the constant C

`N_B` is the only non-explicit input. `B = 18C`, and `C` is obtained
existentially from `UniformFormsBound`. The interface
(`UniformBound.lean`) states explicitly: "`Effective` here refers
just to an upper bound for the degree… **No control on the height of
the equation or on the constant in the Diophantine bound.**" Inside
`uniformFormsBound_of_listObstruction`, `C = (card α)(card γ) C' =
112 C'`, where `C'` is chosen by `eventually_all` over a finite set
of probe plans together with a threshold
`|C₀| * (164 + u⁻¹)` (`= 165|C₀|` at `u = 1`), and `C₀` comes from
the finite-obstruction `scales` construction. None of these steps
currently carries a numeric bound at the specific parameters
`(α, β, γ) = (Coord, Frame, Cell)`, `E = 1411200`, `u = 1`, field ℚ.

**Exact missing lemma (any one suffices for a numeric K):**

- an explicit `C₀` bounding the uniform-forms constant at
  `(Coord, Frame, Cell, idx, base, matrix, E = 1411200, u = 1, ℚ)`; or
- an explicit `B₀` with `projectiveHeight x ≤ B₀` for all square
  rectangles off the exceptional hypersurface; or
- an explicit `N₀ ≥ N_B = #{q ∈ ℚ : logHeight₁ q ≤ 18C}`.

Given any of these, `K ≤ 1 + 8*(D + N_B + 16)` with `D` above turns
`cube_dim_ceiling` / `qp_length_ceiling` into numeric (tower-sized)
ceilings. Heuristically `N_B` grows like a constant times `e^(2B)`
(rationals of height `≤ e^B`), so even a modest explicit `C` makes
`N_B`, not `D`, the dominant term unless `C` is very small.

## Next flips, in order

1. Lean-formalize the degree bookkeeping `K ≤ 1 + 8*(D + N_B + 16)`
   against the donor closure (statement-level; `N_B` as a named
   cardinal), so the conditional numeric ceiling is machine-checked.
2. Bound `C` at the specific parameters by tracing
   `scales` / probe-plan finiteness / threshold with constants kept,
   or find a direct height bound for square rectangles bypassing the
   general uniform-forms constant.
3. Only then: numeric `K`, numeric ceilings, Palomar-packaging
   decision (Sven's click; nothing submitted).
