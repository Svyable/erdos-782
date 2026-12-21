import Erdos782Bridge
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith

/-!
# One greedy sequence for all small lower gaps

Write C = w + 2. The sequence of roots starts at zero (allowed by FC).
Its next square is the first one at distance at least w + 1.
The exact test for k + 2 terms only examines root k.
-/
namespace Erdos782Bridge

def SmallGap (C k : ℕ) : Prop :=
  ∃ (x : ℕ → ℕ) (d : ℕ), 0 < d ∧ d ≤ C ∧ (∀ i < k, IsSquare (x i)) ∧
    ∀ i, i + 1 < k → x i + d ≤ x (i + 1) ∧ x (i + 1) ≤ x i + d + C

def greedyRoot (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => Nat.sqrt (greedyRoot w i ^ 2 + w) + 1

private lemma greedyStep (w x : ℕ) (hx : x ≤ w + 1) :
    x ^ 2 + (w + 1) ≤ (Nat.sqrt (x ^ 2 + w) + 1) ^ 2 ∧
    (Nat.sqrt (x ^ 2 + w) + 1) ^ 2 ≤ x ^ 2 + (w + 1) + (w + 2) := by
  constructor
  · rw [← Nat.add_assoc]
    exact Nat.lt_succ_sqrt' (x ^ 2 + w)
  let t := Nat.sqrt (x ^ 2 + w)
  change (t + 1) ^ 2 ≤ _
  have ht : t ^ 2 ≤ x ^ 2 + w := Nat.sqrt_le' _
  by_cases h : t ≤ x
  · nlinarith [Nat.pow_le_pow_left h 2]
  · have htx : x + 1 ≤ t := by omega
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le htx
    rw [hu] at ht ⊢
    nlinarith [Nat.zero_le (x * u), Nat.zero_le (u ^ 2)]

/-- Translating roots up by r increases every square gap by at least 2r.
The greedy path therefore stays below the translated competitor. -/
private lemma compareRoots (w d r k : ℕ) (x : ℕ → ℕ) (hd : 0 < d)
    (hr : w + 1 ≤ d + 2 * r)
    (hl : ∀ i < k, x i ^ 2 + d ≤ x (i + 1) ^ 2) :
    ∀ i ≤ k, greedyRoot w i ≤ x i + r := by
  intro i
  induction i with
  | zero => intro _; exact Nat.zero_le _
  | succ i ih =>
    intro hi
    have h := hl i (by omega)
    have inc : x i + 1 ≤ x (i + 1) := by
      by_contra! he
      have hh := Nat.pow_le_pow_left (show x (i + 1) ≤ x i by omega) 2
      omega
    rw [greedyRoot]
    apply Nat.sqrt_lt'.2
    nlinarith [Nat.pow_le_pow_left (ih (by omega)) 2, Nat.mul_le_mul_left r inc]

theorem smallGap_iff (w k : ℕ) :
    SmallGap (w + 2) (k + 2) ↔ greedyRoot w k ≤ w + 1 := by
  constructor
  · rintro ⟨a,d,hd,hC,hs,hg⟩
    let x := fun i => Nat.sqrt (a i)
    have sq (i : ℕ) (hi : i < k + 2) : x i ^ 2 = a i := by
      obtain ⟨z,hz⟩ := hs i hi
      simp only [x, hz, Nat.sqrt_eq, pow_two]
    have hl (i : ℕ) (hi : i < k + 1) : x i ^ 2 + d ≤ x (i + 1) ^ 2 := by
      rw [sq i (by omega), sq (i+1) (by omega)]
      exact (hg i (by omega)).1
    have hu : x (k+1) ^ 2 ≤ x k ^ 2 + d + (w + 2) := by
      rw [sq k (by omega), sq (k+1) (by omega)]
      exact (hg k (by omega)).2
    have inc : x k + 1 ≤ x (k+1) := by
      by_contra! he
      have hh := Nat.pow_le_pow_left (show x (k+1) ≤ x k by omega) 2
      have h := hl k (by omega)
      omega
    have bound : 2 * x k + 1 ≤ d + (w + 2) := by
      nlinarith [Nat.pow_le_pow_left inc 2]
    let r := (w + 2 - d) / 2
    have cmp := compareRoots w d r (k+1) x hd (by unfold r; omega) hl k (by omega)
    unfold r at cmp
    omega
  · intro hk
    have mono : Monotone (greedyRoot w) := by
      apply monotone_nat_of_le_succ
      intro i
      rw [show greedyRoot w (i+1) = Nat.sqrt (greedyRoot w i ^ 2 + w) + 1 from rfl]
      exact le_trans (Nat.le_sqrt'.2 (Nat.le_add_right _ _)) (Nat.le_succ _)
    refine ⟨fun i => greedyRoot w i ^ 2, w + 1, by omega, by omega,
      fun i _ => ⟨greedyRoot w i, pow_two _⟩, ?_⟩
    intro i hi
    rw [show greedyRoot w (i+1) = Nat.sqrt (greedyRoot w i ^ 2 + w) + 1 from rfl]
    exact greedyStep w _ ((mono (show i ≤ k by omega)).trans hk)

/-- Failure of the test forces every FC witness into the large-gap regime. -/
theorem largeGap_of_failure (w k : ℕ) (hf : w + 1 < greedyRoot w k)
    (hp : ContainsQuasiProgression {n : ℕ | IsSquare n} (w+2) (k+2)) :
    ∃ (x : ℕ → ℕ) (d : ℕ), w + 2 < d ∧ (∀ i < k+2, IsSquare (x i)) ∧
      ∀ i, i + 1 < k+2 → x i + d ≤ x (i+1) ∧ x (i+1) ≤ x i + d + (w+2) := by
  obtain ⟨x,d,hd,hs,hg⟩ := hp
  refine ⟨x,d,?_,hs,hg⟩
  exact lt_of_not_ge fun h => (not_le_of_gt hf) ((smallGap_iff w k).mp ⟨x,d,hd,h,hs,hg⟩)

-- The restriction matters. At C = 2 the gaps 9, 7, 9 beat the small-gap maximum.
example : ¬ SmallGap 2 4 := by
  exact fun h => (by decide : ¬ greedyRoot 0 2 ≤ 1) ((smallGap_iff 0 2).mp h)

example : ContainsQuasiProgression {n : ℕ | IsSquare n} 2 4 := by
  let r : ℕ → ℕ := fun i => if i = 0 then 0 else i + 2
  refine ⟨fun i => r i * r i, 7, by decide, fun i _ => ⟨r i, rfl⟩, ?_⟩
  intro i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl | rfl | rfl <;> simp [r]

end Erdos782Bridge

#print axioms Erdos782Bridge.smallGap_iff
#print axioms Erdos782Bridge.largeGap_of_failure
