/-
The definitions of quasi-progression and Hilbert cube follow Formal Conjectures
(ErdosProblems/782.lean), copyright 2026 The Formal Conjectures Authors,
licensed under the Apache License, Version 2.0:
https://www.apache.org/licenses/LICENSE-2.0
-/
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Int.Units

/-!
# A generated-subset-sum bridge for Erdős 782(ii)

The invariant method is inspired by Dao42 (Tuomo Kiiskinen and Claude,
745cc46d48b08a2cacc2753bbeac0c94983cbe9e). No Dao42 code is imported.
Every nonzero generator creates a new extreme subset sum. No assumption of
positive generators or distinct subset sums is used.

Prior art: Peilin Liu's JSP642 / Verify782 (b9d5d0840dff05ca21088735f99836291af8c8a6)
already proves both qualitative FC answers from SquareGrid.integer_bound.
This module isolates quantitative adapters from that input. It does not prove
the square-rectangle bound. Definitions follow Formal Conjectures #782.
-/

open Finset
namespace Erdos782Bridge

def sums {ι : Type*} (b : ι → ℤ) (s : Finset ι) : Finset ℤ :=
  s.powerset.image fun t => ∑ i ∈ t, b i

lemma mem_sums {ι : Type*} {b : ι → ℤ} {s : Finset ι} {z : ℤ} :
    z ∈ sums b s ↔ ∃ t ⊆ s, (∑ i ∈ t, b i) = z := by
  simp [sums]

theorem card_sums {ι : Type*} [DecidableEq ι] (b : ι → ℤ) (s : Finset ι)
    (hn : ∀ i, b i ≠ 0) : s.card + 1 ≤ (sums b s).card := by
  induction s using Finset.induction_on with
  | empty => simp [sums]
  | @insert a s ha ih =>
    have hsub : sums b s ⊆ sums b (insert a s) := by
      intro z hz
      obtain ⟨t, ht, rfl⟩ := mem_sums.mp hz
      exact mem_sums.mpr ⟨t, fun i hi => mem_insert_of_mem (ht hi), rfl⟩
    have hne : (sums b s).Nonempty :=
      ⟨0, mem_sums.mpr ⟨∅, empty_subset _, by simp⟩⟩
    have extend (z : ℤ) (hz : z ∈ sums b s) : b a + z ∈ sums b (insert a s) := by
      obtain ⟨t, ht, hts⟩ := mem_sums.mp hz
      refine mem_sums.mpr ⟨insert a t, ?_, ?_⟩
      · intro i hi
        rcases mem_insert.mp hi with rfl | hi
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (ht hi)
      · rw [sum_insert (fun h => ha (ht h)), hts]
    have hex : ∃ z ∈ sums b (insert a s), z ∉ sums b s := by
      by_cases hp : 0 < b a
      · let z := (sums b s).max' hne
        refine ⟨b a + z, extend z (max'_mem _ _), fun h => ?_⟩
        have he := le_max' _ _ h
        change b a + z ≤ z at he
        omega
      · let z := (sums b s).min' hne
        refine ⟨b a + z, extend z (min'_mem _ _), fun h => ?_⟩
        have he := min'_le _ _ h
        change z ≤ b a + z at he
        have := hn a
        omega
    obtain ⟨z, hz, hz'⟩ := hex
    have hlarge : insert z (sums b s) ⊆ sums b (insert a s) := by
      intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · exact hz
      · exact hsub hi
    have hc := card_le_card hlarge
    rw [card_insert_of_notMem hz'] at hc
    rw [card_insert_of_notMem ha]
    omega

/-- The exact FC Hilbert cube predicate, stated independently. -/
def hilbertCube {d : ℕ} (a : ℤ) (b : Fin d → ℤ) : Set ℤ :=
  {x | ∃ ε : Finset (Fin d), x = a + ∑ i ∈ ε, b i}

/-- An additive square obstruction bounds the dimension of signed Hilbert cubes. -/
theorem no_cube_of_no_rectangle (K : ℕ) (hK : 0 < K)
    (hgrid : ∀ A B : Finset ℤ, K ≤ A.card → K ≤ B.card →
      (∀ a ∈ A, ∀ b ∈ B, IsSquare (a + b)) → False)
    {d : ℕ} (hd : (K - 1) + (K - 1) ≤ d)
    (a : ℤ) (b : Fin d → ℤ) (hn : ∀ i, b i ≠ 0)
    (hs : hilbertCube a b ⊆ {n : ℤ | IsSquare n}) : False := by
  let D := K - 1
  change D + D ≤ d at hd
  let l : Fin D ↪ Fin d :=
    ⟨fun i => ⟨i.val, by omega⟩, fun _ _ h => Fin.ext (congrArg (fun i : Fin d => i.val) h)⟩
  let r : Fin D ↪ Fin d :=
    ⟨fun i => ⟨D + i.val, by omega⟩, fun i j h => by
      apply Fin.ext
      have hh : D + i.val = D + j.val := congrArg (fun i : Fin d => i.val) h
      omega⟩
  let L := univ.map l
  let R := univ.map r
  have hL : L.card = D := by simp [L]
  have hR : R.card = D := by simp [R]
  have hdis : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro i hi hj
    obtain ⟨s, _, rfl⟩ := mem_map.mp hi
    obtain ⟨t, _, ht⟩ := mem_map.mp hj
    have he : D + t.val = s.val := congrArg (fun i : Fin d => i.val) ht
    omega
  let e : ℤ ↪ ℤ := ⟨fun z => a + z, fun x y h => by
    change a + x = a + y at h
    omega⟩
  apply hgrid ((sums b L).map e) (sums b R)
  · rw [card_map]
    have := card_sums b L hn
    dsimp [D] at *
    omega
  · have := card_sums b R hn
    dsimp [D] at *
    omega
  intro x hx y hy
  obtain ⟨z, hz, rfl⟩ := mem_map.mp hx
  obtain ⟨u, hu, rfl⟩ := mem_sums.mp hz
  obtain ⟨v, hv, rfl⟩ := mem_sums.mp hy
  apply hs
  refine ⟨u ∪ v, ?_⟩
  have hd : Disjoint u v := disjoint_of_subset_left hu (disjoint_of_subset_right hv hdis)
  change a + (∑ i ∈ u, b i) + (∑ i ∈ v, b i) = a + ∑ i ∈ u ∪ v, b i
  rw [sum_union hd, add_assoc]

theorem not_erdos_782_ii_of_squareGrid
    (hgrid : ∃ K : ℕ, 2 ≤ K ∧ ∀ A B : Finset ℤ, K ≤ A.card → K ≤ B.card →
      (∀ a ∈ A, ∀ b ∈ B, IsSquare (a + b)) → False) :
    ¬ ∀ d : ℕ, ∃ (a : ℤ) (b : Fin d → ℤ),
      (∀ i, b i ≠ 0) ∧ hilbertCube a b ⊆ {n : ℤ | IsSquare n} := by
  obtain ⟨K, hKpos, hK⟩ := hgrid
  intro hall
  obtain ⟨a, b, hn, hs⟩ := hall ((K - 1) + (K - 1))
  exact no_cube_of_no_rectangle K (by omega) hK le_rfl a b hn hs

end Erdos782Bridge

#print axioms Erdos782Bridge.card_sums
#print axioms Erdos782Bridge.no_cube_of_no_rectangle
#print axioms Erdos782Bridge.not_erdos_782_ii_of_squareGrid

namespace Erdos782Bridge

def ContainsQuasiProgression (S : Set ℕ) (C k : ℕ) : Prop :=
  ∃ (x : ℕ → ℕ) (d : ℕ), 0 < d ∧ (∀ i < k, x i ∈ S) ∧
    ∀ i, i + 1 < k → x i + d ≤ x (i + 1) ∧ x (i + 1) ≤ x i + d + C

theorem no_qp_of_no_rectangle (K C : ℕ) (hK : 2 ≤ K)
    (hrect : ∀ A B : Finset ℤ, K ≤ A.card → K ≤ B.card →
      (∀ a ∈ A, ∀ b ∈ B, IsSquare (a + b)) → False) :
    ¬ ContainsQuasiProgression {n : ℕ | IsSquare n} C
      ((C + 1) ^ (K - 1) * (K - 1) + K) := by
  classical
  let P := Fin (K - 1) → Fin (C + 1)
  let m := Fintype.card P * (K - 1) + 1
  have hm : m + (K - 1) = (C + 1) ^ (K - 1) * (K - 1) + K := by
    simp only [m, P, Fintype.card_fun, Fintype.card_fin]
    omega
  rw [← hm]
  rintro ⟨x, d, hd, hsq, hstep⟩
  have hb (i j : ℕ) (hij : i + j < m + (K - 1)) :
      x i + j * d ≤ x (i + j) ∧ x (i + j) ≤ x i + j * d + j * C := by
    induction j with
    | zero => simp
    | succ j ih =>
      obtain ⟨hl, hu⟩ := ih (by omega)
      obtain ⟨hl', hu'⟩ := hstep (i + j) (by omega)
      simp only [Nat.succ_mul, ← Nat.add_assoc]
      omega
  have hincr (i j : ℕ) (hij : i < j) (hj : j < m + (K - 1)) : x i < x j := by
    have he : i + (j - i) = j := by omega
    have hh := (hb i (j - i) (by rw [he]; exact hj)).1
    rw [he] at hh
    have hp : 0 < (j - i) * d := Nat.mul_pos (by omega) hd
    omega
  let pat (i : Fin m) : P := fun j =>
    ⟨(x (i.val + j.val + 1) - (x (i.val + j.val) + d)) % (C + 1),
      Nat.mod_lt _ (by omega)⟩
  have step (i : Fin m) (j : Fin (K - 1)) :
      x (i.val + j.val + 1) = x (i.val + j.val) + d + (pat i j).val := by
    have hh := hstep (i.val + j.val) (by omega)
    dsimp [pat]
    rw [Nat.mod_eq_of_lt (by omega : x (i.val + j.val + 1) - (x (i.val + j.val) + d) < C + 1)]
    omega
  obtain ⟨p, hp⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (f := pat) (n := K - 1) (by
    rw [Fintype.card_fin]
    exact Nat.lt_succ_self _)
  let I := (univ : Finset (Fin m)).filter (fun i => pat i = p)
  have hc : K ≤ I.card := by
    have hp' : K - 1 < I.card := by simpa [I] using hp
    omega
  have hi : Function.Injective (fun i : Fin m => (x i.val : ℤ)) := by
    intro i j h
    apply Fin.ext
    have he : x i.val = x j.val := by exact_mod_cast (show (x i.val : ℤ) = x j.val from h)
    by_contra hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · have hh := hincr i.val j.val hij (by omega)
      omega
    · have hh := hincr j.val i.val hji (by omega)
      omega
  obtain ⟨i₀, hi₀⟩ : I.Nonempty := card_pos.mp (by omega)
  have hp₀ : pat i₀ = p := (mem_filter.mp hi₀).2
  let offset (j : Fin K) : ℕ := x (i₀.val + j.val) - x i₀.val
  have decomp' (i : Fin m) (he : pat i = p) (j : ℕ) (hj : j < K) :
      x i.val + (x (i₀.val + j) - x i₀.val) = x (i.val + j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hh := ih (by omega)
      let k : Fin (K - 1) := ⟨j, by omega⟩
      have hs := step i k
      have ht := step i₀ k
      rw [he] at hs
      rw [hp₀] at ht
      dsimp [k] at hs ht
      have hlow := (hb i₀.val j (by omega)).1
      simp only [← Nat.add_assoc]
      omega
  have decomp (i : Fin m) (he : pat i = p) (j : Fin K) :
      x i.val + offset j = x (i.val + j.val) := decomp' i he j.val j.isLt
  have hj : Function.Injective (fun j : Fin K => (offset j : ℤ)) := by
    intro j t h
    apply Fin.ext
    have he : offset j = offset t := by exact_mod_cast (show (offset j : ℤ) = offset t from h)
    have hdj := decomp i₀ hp₀ j
    have hdt := decomp i₀ hp₀ t
    by_contra hne
    rcases lt_or_gt_of_ne hne with hjt | htj
    · have hh := hincr (i₀.val+j.val) (i₀.val+t.val) (by omega) (by omega)
      omega
    · have hh := hincr (i₀.val+t.val) (i₀.val+j.val) (by omega) (by omega)
      omega
  apply hrect (I.image (fun i => (x i.val : ℤ))) (univ.image (fun j : Fin K => (offset j : ℤ)))
  · rwa [card_image_of_injective _ hi]
  · rw [card_image_of_injective _ hj, card_univ, Fintype.card_fin]
  intro u hu v hv
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
  obtain ⟨j, _, rfl⟩ := mem_image.mp hv
  have hh := decomp i (mem_filter.mp hi).2 j
  obtain ⟨z, hz⟩ := hsq (i.val + j.val) (by omega)
  refine ⟨(z : ℤ), ?_⟩
  exact_mod_cast (hh.trans hz)

theorem not_erdos_782_i_of_squareGrid
    (hgrid : ∃ K : ℕ, 2 ≤ K ∧ ∀ A B : Finset ℤ, K ≤ A.card → K ≤ B.card →
      (∀ a ∈ A, ∀ b ∈ B, IsSquare (a + b)) → False) :
    ¬ ∃ C : ℕ, 0 < C ∧ ∀ k : ℕ, ContainsQuasiProgression {n : ℕ | IsSquare n} C k := by
  obtain ⟨K, hK, hrect⟩ := hgrid
  rintro ⟨C, _, h⟩
  exact no_qp_of_no_rectangle K C hK hrect (h _)

end Erdos782Bridge

#print axioms Erdos782Bridge.no_qp_of_no_rectangle
#print axioms Erdos782Bridge.not_erdos_782_i_of_squareGrid

namespace Erdos782Bridge

/-!
## Asymmetric adapters and explicit ceilings

The donor supplies a square `K × K` rectangle obstruction, but the
adapters only use a `K1 × K2` rectangle: `K1 - 1` cube directions on
one side and `K2 - 1` on the other, resp. `K1` quasi-progression
starts sharing a window of `K2 - 1` excess gaps.  Both bounds are
sharp for the information used: equal generators attain
`card_sums = d + 1`, and an Eulerian circuit in the de Bruijn graph
attains the pigeonhole bound for gap sequences (see `check.py`).
Hence no adapter sharpening can substitute for an explicit `K`;
see `K-EXTRACTION.md` for the exact formula and the uncontrolled
constant where numerics stop.
-/

/-- Asymmetric cube ceiling: no `K1 × K2` square rectangle implies
no signed Hilbert cube in dimension `(K1-1) + (K2-1)` or above. -/
theorem no_cube_of_no_rectangle_asym (K1 K2 : ℕ)
    (hgrid : ∀ A B : Finset ℤ, K1 ≤ A.card → K2 ≤ B.card →
      (∀ a ∈ A, ∀ b ∈ B, IsSquare (a + b)) → False)
    {d : ℕ} (hd : (K1 - 1) + (K2 - 1) ≤ d)
    (a : ℤ) (b : Fin d → ℤ) (hn : ∀ i, b i ≠ 0)
    (hs : hilbertCube a b ⊆ {n : ℤ | IsSquare n}) : False := by
  by_cases hK1 : K1 = 0
  · exact hgrid ∅ ∅ (by simp [hK1]) (Nat.zero_le _) (fun x hx => absurd hx (by simp))
  by_cases hK2 : K2 = 0
  · exact hgrid ∅ ∅ (Nat.zero_le _) (by simp [hK2]) (fun x hx => absurd hx (by simp))
  let D1 := K1 - 1
  let D2 := K2 - 1
  change D1 + D2 ≤ d at hd
  let l : Fin D1 ↪ Fin d :=
    ⟨fun i => ⟨i.val, by omega⟩, fun _ _ h => Fin.ext (congrArg (fun i : Fin d => i.val) h)⟩
  let r : Fin D2 ↪ Fin d :=
    ⟨fun i => ⟨D1 + i.val, by omega⟩, fun i j h => by
      apply Fin.ext
      have hh : D1 + i.val = D1 + j.val := congrArg (fun i : Fin d => i.val) h
      omega⟩
  let L := univ.map l
  let R := univ.map r
  have hL : L.card = D1 := by simp [L]
  have hR : R.card = D2 := by simp [R]
  have hdis : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro i hi hj
    obtain ⟨s, _, rfl⟩ := mem_map.mp hi
    obtain ⟨t, _, ht⟩ := mem_map.mp hj
    have he : D1 + t.val = s.val := congrArg (fun i : Fin d => i.val) ht
    omega
  let e : ℤ ↪ ℤ := ⟨fun z => a + z, fun x y h => by
    change a + x = a + y at h
    omega⟩
  apply hgrid ((sums b L).map e) (sums b R)
  · rw [card_map]
    have := card_sums b L hn
    dsimp [D1] at *
    omega
  · have := card_sums b R hn
    dsimp [D2] at *
    omega
  intro x hx y hy
  obtain ⟨z, hz, rfl⟩ := mem_map.mp hx
  obtain ⟨u, hu, rfl⟩ := mem_sums.mp hz
  obtain ⟨v, hv, rfl⟩ := mem_sums.mp hy
  apply hs
  refine ⟨u ∪ v, ?_⟩
  have hd : Disjoint u v := disjoint_of_subset_left hu (disjoint_of_subset_right hv hdis)
  change a + (∑ i ∈ u, b i) + (∑ i ∈ v, b i) = a + ∑ i ∈ u ∪ v, b i
  rw [sum_union hd, add_assoc]

/-- Dimension ceiling in explicit form: a signed Hilbert cube in
the squares has `d + 3 ≤ 2K` whenever no `K × K` square rectangle
exists (`K ≥ 2`). -/
theorem cube_dim_ceiling (K : ℕ) (hK : 2 ≤ K)
    (hgrid : ∀ A B : Finset ℤ, K ≤ A.card → K ≤ B.card →
      (∀ a ∈ A, ∀ b ∈ B, IsSquare (a + b)) → False)
    {d : ℕ} (a : ℤ) (b : Fin d → ℤ) (hn : ∀ i, b i ≠ 0)
    (hs : hilbertCube a b ⊆ {n : ℤ | IsSquare n}) : d + 3 ≤ 2 * K := by
  by_contra h
  push_neg at h
  exact no_cube_of_no_rectangle K (by omega) hgrid (by omega) a b hn hs

/-- Quasi-progressions are monotone in length. -/
theorem containsQuasiProgression_mono {C k k' : ℕ} (h : k' ≤ k)
    (hk : ContainsQuasiProgression {n : ℕ | IsSquare n} C k) :
    ContainsQuasiProgression {n : ℕ | IsSquare n} C k' := by
  obtain ⟨x, d, hd, hsq, hstep⟩ := hk
  exact ⟨x, d, hd, fun i hi => hsq i (lt_of_lt_of_le hi h),
    fun i hi => hstep i (lt_of_lt_of_le hi h)⟩

/-- Asymmetric quasi-progression ceiling: no `K1 × K2` square
rectangle implies no square quasi-progression at gap spread `C`
of length `(C+1)^(K2-1) * (K1-1) + K2`. -/
theorem no_qp_of_no_rectangle_asym (K1 K2 C : ℕ) (hK1 : 1 ≤ K1) (hK2 : 1 ≤ K2)
    (hrect : ∀ A B : Finset ℤ, K1 ≤ A.card → K2 ≤ B.card →
      (∀ a ∈ A, ∀ b ∈ B, IsSquare (a + b)) → False) :
    ¬ ContainsQuasiProgression {n : ℕ | IsSquare n} C
      ((C + 1) ^ (K2 - 1) * (K1 - 1) + K2) := by
  classical
  let P := Fin (K2 - 1) → Fin (C + 1)
  let m := Fintype.card P * (K1 - 1) + 1
  have hm : m + (K2 - 1) = (C + 1) ^ (K2 - 1) * (K1 - 1) + K2 := by
    simp only [m, P, Fintype.card_fun, Fintype.card_fin]
    omega
  rw [← hm]
  rintro ⟨x, d, hd, hsq, hstep⟩
  have hb (i j : ℕ) (hij : i + j < m + (K2 - 1)) :
      x i + j * d ≤ x (i + j) ∧ x (i + j) ≤ x i + j * d + j * C := by
    induction j with
    | zero => simp
    | succ j ih =>
      obtain ⟨hl, hu⟩ := ih (by omega)
      obtain ⟨hl', hu'⟩ := hstep (i + j) (by omega)
      simp only [Nat.succ_mul, ← Nat.add_assoc]
      omega
  have hincr (i j : ℕ) (hij : i < j) (hj : j < m + (K2 - 1)) : x i < x j := by
    have he : i + (j - i) = j := by omega
    have hh := (hb i (j - i) (by rw [he]; exact hj)).1
    rw [he] at hh
    have hp : 0 < (j - i) * d := Nat.mul_pos (by omega) hd
    omega
  let pat (i : Fin m) : P := fun j =>
    ⟨(x (i.val + j.val + 1) - (x (i.val + j.val) + d)) % (C + 1),
      Nat.mod_lt _ (by omega)⟩
  have step (i : Fin m) (j : Fin (K2 - 1)) :
      x (i.val + j.val + 1) = x (i.val + j.val) + d + (pat i j).val := by
    have hh := hstep (i.val + j.val) (by omega)
    dsimp [pat]
    rw [Nat.mod_eq_of_lt (by omega : x (i.val + j.val + 1) - (x (i.val + j.val) + d) < C + 1)]
    omega
  obtain ⟨p, hp⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (f := pat) (n := K1 - 1) (by
    rw [Fintype.card_fin]
    exact Nat.lt_succ_self _)
  let I := (univ : Finset (Fin m)).filter (fun i => pat i = p)
  have hc : K1 ≤ I.card := by
    have hp' : K1 - 1 < I.card := by simpa [I] using hp
    omega
  have hi : Function.Injective (fun i : Fin m => (x i.val : ℤ)) := by
    intro i j h
    apply Fin.ext
    have he : x i.val = x j.val := by exact_mod_cast (show (x i.val : ℤ) = x j.val from h)
    by_contra hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · have hh := hincr i.val j.val hij (by omega)
      omega
    · have hh := hincr j.val i.val hji (by omega)
      omega
  obtain ⟨i₀, hi₀⟩ : I.Nonempty := card_pos.mp (by omega)
  have hp₀ : pat i₀ = p := (mem_filter.mp hi₀).2
  let offset (j : Fin K2) : ℕ := x (i₀.val + j.val) - x i₀.val
  have decomp' (i : Fin m) (he : pat i = p) (j : ℕ) (hj : j < K2) :
      x i.val + (x (i₀.val + j) - x i₀.val) = x (i.val + j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hh := ih (by omega)
      let k : Fin (K2 - 1) := ⟨j, by omega⟩
      have hs := step i k
      have ht := step i₀ k
      rw [he] at hs
      rw [hp₀] at ht
      dsimp [k] at hs ht
      have hlow := (hb i₀.val j (by omega)).1
      simp only [← Nat.add_assoc]
      omega
  have decomp (i : Fin m) (he : pat i = p) (j : Fin K2) :
      x i.val + offset j = x (i.val + j.val) := decomp' i he j.val j.isLt
  have hj : Function.Injective (fun j : Fin K2 => (offset j : ℤ)) := by
    intro j t h
    apply Fin.ext
    have he : offset j = offset t := by exact_mod_cast (show (offset j : ℤ) = offset t from h)
    have hdj := decomp i₀ hp₀ j
    have hdt := decomp i₀ hp₀ t
    by_contra hne
    rcases lt_or_gt_of_ne hne with hjt | htj
    · have hh := hincr (i₀.val+j.val) (i₀.val+t.val) (by omega) (by omega)
      omega
    · have hh := hincr (i₀.val+t.val) (i₀.val+j.val) (by omega) (by omega)
      omega
  apply hrect (I.image (fun i => (x i.val : ℤ))) (univ.image (fun j : Fin K2 => (offset j : ℤ)))
  · rwa [card_image_of_injective _ hi]
  · rw [card_image_of_injective _ hj, card_univ, Fintype.card_fin]
  intro u hu v hv
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
  obtain ⟨j, _, rfl⟩ := mem_image.mp hv
  have hh := decomp i (mem_filter.mp hi).2 j
  obtain ⟨z, hz⟩ := hsq (i.val + j.val) (by omega)
  refine ⟨(z : ℤ), ?_⟩
  exact_mod_cast (hh.trans hz)


/-- Length ceiling in explicit form: a square quasi-progression at
gap spread `C` has length `< (C+1)^(K-1) * (K-1) + K` whenever no
`K × K` square rectangle exists (`K ≥ 2`). -/
theorem qp_length_ceiling (K C k : ℕ) (hK : 2 ≤ K)
    (hrect : ∀ A B : Finset ℤ, K ≤ A.card → K ≤ B.card →
      (∀ a ∈ A, ∀ b ∈ B, IsSquare (a + b)) → False)
    (hk : ContainsQuasiProgression {n : ℕ | IsSquare n} C k) :
    k < (C + 1) ^ (K - 1) * (K - 1) + K := by
  by_contra h
  push_neg at h
  exact no_qp_of_no_rectangle K C hK hrect
    (containsQuasiProgression_mono h hk)

end Erdos782Bridge

#print axioms Erdos782Bridge.no_cube_of_no_rectangle_asym
#print axioms Erdos782Bridge.cube_dim_ceiling
#print axioms Erdos782Bridge.containsQuasiProgression_mono
#print axioms Erdos782Bridge.no_qp_of_no_rectangle_asym
#print axioms Erdos782Bridge.qp_length_ceiling
