import JSP642
import Erdos782Bridge

/-- Composed result on the donor's exact Formal Conjectures-compatible definition. -/
theorem no_square_qp_782 : ¬ (∃ C : ℕ, 0 < C ∧ ∀ k : ℕ,
    Erdos782.ContainsQuasiProgression {n : ℕ | IsSquare n} C k) :=
  Erdos782Bridge.not_erdos_782_i_of_squareGrid SquareGrid.integer_bound

theorem no_square_cube_782 : ¬ (∀ d : ℕ, ∃ (a : ℤ) (b : Fin d → ℤ),
    (∀ i, b i ≠ 0) ∧ Erdos782.hilbertCube a b ⊆ {n : ℤ | IsSquare n}) :=
  Erdos782Bridge.not_erdos_782_ii_of_squareGrid SquareGrid.integer_bound

#print axioms no_square_qp_782
#print axioms no_square_cube_782
