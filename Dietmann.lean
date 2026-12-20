import JSP642
import Erdos782Bridge
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-!
The FC statement is from FormalConjectures/ErdosProblems/782.lean, Apache-2.0.
This proof uses Peilin Liu's stronger square-rectangle theorem. It does
not reproduce the effective estimates of Dietmann and Elsholtz.
-/
open Filter
namespace Erdos782

/-- Any real envelope tending to infinity eventually bounds the dimension
of every signed cube in the squares, with no restriction on its height. -/
theorem eventual_dimension {g : ℕ → ℝ} (hg : Tendsto g atTop atTop) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (d : ℕ) (a : ℤ) (b : Fin d → ℤ),
      (∀ i, b i ≠ 0) → hilbertCube a b ⊆ {x : ℤ | IsSquare x} → (d : ℝ) ≤ g N := by
  obtain ⟨K,hK,grid⟩ := SquareGrid.integer_bound
  let B := (K-1)+(K-1)
  obtain ⟨N₀,hN⟩ := eventually_atTop.1 (hg.eventually (eventually_ge_atTop (B : ℝ)))
  refine ⟨N₀, ?_⟩
  intro N hn d a b hb hs
  have hd : d < B := lt_of_not_ge fun h =>
    Erdos782Bridge.no_cube_of_no_rectangle K (by omega) grid h a b hb hs
  exact le_trans (by exact_mod_cast hd.le : (d : ℝ) ≤ (B : ℝ)) (hN N hn)

theorem erdos_782.variants.dietmann_elsholtz :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (d : ℕ) (a₀ : ℤ) (b : Fin d → ℤ),
      0 ≤ a₀ → Function.Injective b → (∀ i, 0 < b i) →
      hilbertCube a₀ b ⊆ {n : ℤ | IsSquare n ∧ 1 ≤ n ∧ n ≤ N} →
        (d : ℝ) ≤ 7 * Real.log (Real.log N) := by
  have hg : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨N₀,hN⟩ := eventual_dimension hg
  refine ⟨N₀, ?_⟩
  intro N hn d a b _ _ hb hs
  have bound : (d : ℝ) ≤ Real.log (Real.log (N : ℝ)) :=
    hN N hn d a b (fun i => (hb i).ne') (fun _ hx => (hs hx).1)
  linarith [Nat.cast_nonneg (α := ℝ) d]

end Erdos782
#print axioms Erdos782.eventual_dimension
#print axioms Erdos782.erdos_782.variants.dietmann_elsholtz
