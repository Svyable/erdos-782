import Erdos782Bridge
import FourSquares782

/-!
# Rounded growth for signed cubes and a rectangle transfer

The progression-free growth argument is due to Dietmann and Elsholtz,
*Hilbert cubes in progression-free sets* and *Hilbert cubes in arithmetic sets*.
We count the new endpoints directly and retain the rounding at every step.
The square specialization uses a replayed descent and handles either sign.
-/

open Finset
namespace Erdos782Bridge

def FreeFour (P : ℤ → Prop) : Prop :=
  ∀ x h : ℤ, h ≠ 0 → P x → P (x+h) → P (x+h+h) → P (x+h+h+h) → False

/-- Every old point lies one or two steps behind a new endpoint. -/
theorem endpoint_growth {P : ℤ → Prop} (hf : FreeFour P)
    (S T : Finset ℤ) (h : ℤ) (hn : h ≠ 0) (sub : S ⊆ T)
    (step : ∀ x ∈ S, x+h ∈ T) (good : ∀ x ∈ T, P x) :
    3 * S.card ≤ 2 * T.card := by
  let E := T \ S
  have cover : S ⊆ E.image (fun x => x-h) ∪ E.image (fun x => x-h-h) := by
    intro x hx
    by_cases hy : x+h ∈ S
    · have hz : x+h+h ∉ S := fun hz =>
        hf x h hn (good _ (sub hx)) (good _ (sub hy)) (good _ (sub hz)) (good _ (step _ hz))
      exact mem_union_right _ (mem_image.mpr ⟨x+h+h, mem_sdiff.mpr ⟨step _ hy,hz⟩, by omega⟩)
    · exact mem_union_left _ (mem_image.mpr ⟨x+h, mem_sdiff.mpr ⟨step _ hx,hy⟩, by omega⟩)
  have bound : S.card ≤ E.card + E.card :=
    (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
  have he : E.card = T.card - S.card := card_sdiff_of_subset sub
  have := card_le_card sub
  omega

/-- The successive lower bounds are 1, 2, 3, 5, 8, 12, 18, 27, 41, ... -/
def growth : ℕ → ℕ
  | 0 => 1
  | n+1 => (3 * growth n + 1) / 2

theorem growth_exp (n : ℕ) : 3^n ≤ 2^n * growth n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ, pow_succ, Nat.mul_assoc]
    refine (Nat.mul_le_mul_right 3 ih).trans ?_
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    rw [growth]
    omega

theorem card_sums_freeFour {ι : Type*} [DecidableEq ι] {P : ℤ → Prop}
    (hf : FreeFour P) (b : ι → ℤ) (s : Finset ι) (hn : ∀ i, b i ≠ 0)
    (good : ∀ x ∈ sums b s, P x) : growth s.card ≤ (sums b s).card := by
  induction s using Finset.induction_on with
  | empty => simp [sums, growth]
  | @insert a s ha ih =>
    have sub : sums b s ⊆ sums b (insert a s) := by
      intro x hx
      obtain ⟨t,ht,rfl⟩ := mem_sums.mp hx
      exact mem_sums.mpr ⟨t, fun _ hi => mem_insert_of_mem (ht hi), rfl⟩
    have step (x : ℤ) (hx : x ∈ sums b s) : x + b a ∈ sums b (insert a s) := by
      obtain ⟨t,ht,rfl⟩ := mem_sums.mp hx
      refine mem_sums.mpr ⟨insert a t, insert_subset_insert a ht, ?_⟩
      rw [sum_insert (fun h => ha (ht h)), add_comm]
    have := endpoint_growth hf _ _ _ (hn a) sub step good
    have old := ih (fun x hx => good x (sub hx))
    rw [card_insert_of_notMem ha, growth]
    omega

/-- Independent side lengths allow asymmetric rectangle obstructions. -/
theorem no_cube_freeFour {P : ℤ → Prop} (hf : FreeFour P)
    {K J m n d : ℕ} (hK : K ≤ growth m) (hJ : J ≤ growth n)
    (hgrid : ∀ A B : Finset ℤ, K ≤ A.card → J ≤ B.card →
      (∀ x ∈ A, ∀ y ∈ B, P (x+y)) → False)
    (hd : m+n ≤ d) (a : ℤ) (b : Fin d → ℤ) (hn : ∀ i, b i ≠ 0)
    (hs : hilbertCube a b ⊆ {x | P x}) : False := by
  have shifted : FreeFour (fun x => P (a+x)) := by
    intro x h hn' h0 h1 h2 h3
    apply hf (a+x) h hn' h0
    · simpa only [add_assoc] using h1
    · simpa only [add_assoc] using h2
    · simpa only [add_assoc] using h3
  have lower (s : Finset (Fin d)) : growth s.card ≤ (sums b s).card := by
    apply card_sums_freeFour shifted b s hn
    intro x hx
    obtain ⟨t,_,rfl⟩ := mem_sums.mp hx
    exact hs ⟨t,rfl⟩
  let l : Fin m ↪ Fin d :=
    ⟨fun i => ⟨i.val, by omega⟩, fun _ _ h => Fin.ext (congrArg (fun i : Fin d => i.val) h)⟩
  let r : Fin n ↪ Fin d :=
    ⟨fun i => ⟨m + i.val, by omega⟩, fun i j h => by
      apply Fin.ext
      have hh : m + i.val = m + j.val := congrArg (fun i : Fin d => i.val) h
      omega⟩
  let L := univ.map l
  let R := univ.map r
  have hL : L.card = m := by simp [L]
  have hR : R.card = n := by simp [R]
  have hdis : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro i hi hj
    obtain ⟨s, _, rfl⟩ := mem_map.mp hi
    obtain ⟨t, _, ht⟩ := mem_map.mp hj
    have he : m + t.val = s.val := congrArg (fun i : Fin d => i.val) ht
    omega
  let e : ℤ ↪ ℤ := ⟨fun z => a + z, fun x y h => by
    change a + x = a + y at h
    omega⟩
  apply hgrid ((sums b L).map e) (sums b R)
  · rw [card_map]
    exact hK.trans (hL ▸ lower L : growth m ≤ (sums b L).card)
  · exact hJ.trans (hR ▸ lower R : growth n ≤ (sums b R).card)
  intro x hx y hy
  obtain ⟨z, hz, rfl⟩ := mem_map.mp hx
  obtain ⟨u, hu, rfl⟩ := mem_sums.mp hz
  obtain ⟨v, hv, rfl⟩ := mem_sums.mp hy
  apply hs
  refine ⟨u ∪ v, ?_⟩
  have hd : Disjoint u v := disjoint_of_subset_left hu (disjoint_of_subset_right hv hdis)
  change a + (∑ i ∈ u, b i) + (∑ i ∈ v, b i) = a + ∑ i ∈ u ∪ v, b i
  rw [sum_union hd, add_assoc]


/-- At side 100 the old threshold was 198. Eleven directions force 140
points and ten force 93, so 22 directions suffice. -/
theorem square_example
    (hgrid : ∀ A B : Finset ℤ, 100 ≤ A.card → 100 ≤ B.card →
      (∀ x ∈ A, ∀ y ∈ B, IsSquare (x+y)) → False)
    {d : ℕ} (hd : 22 ≤ d) (a : ℤ) (b : Fin d → ℤ) (hn : ∀ i, b i ≠ 0)
    (hs : hilbertCube a b ⊆ {x : ℤ | IsSquare x}) : False :=
  no_cube_freeFour (P := fun x : ℤ => IsSquare x) FourSquares782.signed (m := 11) (n := 11) (by decide) (by decide) hgrid hd a b hn hs

end Erdos782Bridge

#print axioms Erdos782Bridge.endpoint_growth
#print axioms Erdos782Bridge.growth_exp
#print axioms Erdos782Bridge.card_sums_freeFour
#print axioms Erdos782Bridge.no_cube_freeFour
#print axioms Erdos782Bridge.square_example
