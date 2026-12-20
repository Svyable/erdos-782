import Growth
import Mathlib.NumberTheory.Divisors

/-! Every direction must support the entire opposite face.
A signed difference of squares determines a factor pair, and that pair
recovers the starting square even when the direction is negative. -/

open Finset
namespace Erdos782Bridge

/-- Unordered positive factor pairs of equal parity. -/
def edgePairs (h : ℤ) : Finset (ℕ × ℕ) :=
  h.natAbs.divisorsAntidiagonal.filter fun p => p.1 ≤ p.2 ∧ p.1 % 2 = p.2 % 2

private lemma absSq (z : ℤ) : (z.natAbs : ℤ)^2 = z^2 := by
  by_cases hz : 0 ≤ z
  · rw [show (z.natAbs : ℤ) = z by omega]
  · rw [show (z.natAbs : ℤ) = -z by omega, neg_sq]

/-- The map from a starting square to its factor pair is injective
because four times the start equals the sum of the squared factors minus twice h. -/
theorem parallel_edges (S : Finset ℤ) (a h : ℤ) (hn : h ≠ 0)
    (hs : ∀ x ∈ S, IsSquare (a+x) ∧ IsSquare (a+x+h)) :
    S.card ≤ (edgePairs h).card := by
  let decode (p : ℕ × ℕ) : ℤ := (p.1 : ℤ)^2 + (p.2 : ℤ)^2
  let encode : ℤ ↪ ℤ := ⟨fun x => 4*(a+x)+2*h, by
    intro x y e
    change 4*(a+x)+2*h = 4*(a+y)+2*h at e
    omega⟩
  have sub : S.map encode ⊆ (edgePairs h).image decode := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hz
    obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := hs x hx
    have prod : (v-u).natAbs * (v+u).natAbs = h.natAbs := by
      rw [← Int.natAbs_mul, show (v-u)*(v+u) = h by nlinarith only [hu,hv]]
    have val : ((v-u).natAbs : ℤ)^2 + ((v+u).natAbs : ℤ)^2 = encode x := by
      rw [absSq, absSq]
      change (v-u)^2 + (v+u)^2 = 4*(a+x)+2*h
      nlinarith only [hu,hv]
    have nz : h.natAbs ≠ 0 := by omega
    have parity : (v-u).natAbs % 2 = (v+u).natAbs % 2 := by omega
    rcases le_total (v-u).natAbs (v+u).natAbs with hl | hl
    · exact mem_image.mpr ⟨((v-u).natAbs,(v+u).natAbs),
        mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨prod,nz⟩,hl,parity⟩,val⟩
    · exact mem_image.mpr ⟨((v+u).natAbs,(v-u).natAbs),
        mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr
          ⟨(Nat.mul_comm _ _).trans prod,nz⟩,hl,parity.symm⟩,(add_comm _ _).trans val⟩
  have bound := (card_le_card sub).trans card_image_le
  rwa [card_map] at bound

/-- Every individual nonzero generator must have exponentially many
admissible factor pairs. No uniform rectangle bound is needed. -/
theorem generator_bound {d : ℕ} (a : ℤ) (b : Fin d → ℤ) (hn : ∀ i, b i ≠ 0)
    (hs : hilbertCube a b ⊆ {x : ℤ | IsSquare x}) (i : Fin d) :
    growth (d-1) ≤ (edgePairs (b i)).card := by
  let s := univ.erase i
  have face (x : ℤ) (hx : x ∈ sums b s) : IsSquare (a+x) ∧ IsSquare (a+x+b i) := by
    obtain ⟨t,ht,rfl⟩ := mem_sums.mp hx
    refine ⟨hs ⟨t,rfl⟩, hs ⟨insert i t, ?_⟩⟩
    rw [sum_insert (fun hi => (mem_erase.mp (ht hi)).1 rfl)]
    omega
  have hf : FreeFour (fun x => IsSquare (a+x)) := by
    intro x h nh h0 h1 h2 h3
    apply FourSquares782.signed (a+x) h nh h0
    · simpa only [add_assoc] using h1
    · simpa only [add_assoc] using h2
    · simpa only [add_assoc] using h3
  have low := card_sums_freeFour hf b s hn (fun x hx => (face x hx).1)
  rw [show s.card = d-1 by simp [s]] at low
  exact low.trans (parallel_edges _ a (b i) (hn i) face)

end Erdos782Bridge
#print axioms Erdos782Bridge.parallel_edges
#print axioms Erdos782Bridge.generator_bound
