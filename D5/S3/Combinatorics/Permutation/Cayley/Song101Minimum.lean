/- GID: D5/S3/Combinatorics/Permutation/Cayley/Song101Minimum
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Permutation/Cayley/Song101Minimum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The exact-block recurrence for 1121 from minimum insertion and multiset pointings. -/

module

public import D5.S3.Combinatorics.Permutation.Cayley.Song1015
import Mathlib.Data.Sym.NatCard
import Mathlib.Algebra.BigOperators.Fin

/-!
# Exact-rank counts from the minimum-insertion equivalence for 1121
-/

namespace D5.S3.Combinatorics.Permutation.Cayley.Song101Minimum

open MaximumAvoidanceRefutation Song1015 Finset
open scoped BigOperators
set_option autoImplicit false

@[expose] public def pattern1121 : CayleyWord 4 := ⟨2, peakPattern 2 1, by decide⟩

@[expose] public noncomputable def count1121 (n k : ℕ) : ℕ := Nat.card (Avoider 2 1 n k)

private instance (n k : ℕ) : Finite (Avoider 2 1 n k) := by
  unfold Avoider
  infer_instance

private noncomputable def keptSize {n k : ℕ} (w : Avoider 2 1 (n+1) (k+1)) : Fin (n+1) :=
  ⟨(n+1)-(minimumPositions w.val.val).card, by
    obtain ⟨i, hi⟩ := w.val.prop 0
    have hpos := card_pos.mpr ⟨i, (mem_minimumPositions _ _).mpr hi⟩
    omega⟩

private noncomputable def minimumFiberAt {n k : ℕ} (p : Fin (n+1)) :
    {w : Avoider 2 1 (n+1) (k+1) // keptSize w = p} ≃
      Avoider 2 1 p.val k ×
        (Σ j : Fin (min ((n+1)-p.val) 2 + 1), Pointing (Fin p.val) j.val) := by
  have hp := p.isLt
  have hs : 0 < (n+1)-p.val := by omega
  refine (Equiv.subtypeEquivRight fun w => ?_).trans
    (fiberEquiv (m := 2) (l := 1) (s := (n+1)-p.val) (by decide) hs (by omega))
  have hm := card_le_univ (minimumPositions w.val.val)
  rw [Fintype.card_fin] at hm
  change keptSize w = p ↔ (minimumPositions w.val.val).card = (n+1)-p.val
  rw [Fin.ext_iff]
  change (n+1)-(minimumPositions w.val.val).card = p.val ↔ _
  omega

private instance (p j : ℕ) : Finite (Pointing (Fin p) j) := by
  change Finite (Sym (Fin p) j)
  infer_instance

private theorem card_pointing (p j : ℕ) :
    Nat.card (Pointing (Fin p) j) = (p+j-1).choose j := by
  change Nat.card (Sym (Fin p) j) = _
  rw [Sym.natCard_sym_eq_choose, Nat.card_fin]

private theorem card_pointings (p s : ℕ) (hs : 0 < s) :
    Nat.card (Σ j : Fin (min s 2 + 1), Pointing (Fin p) j.val) =
      (p+1) + (if 2 ≤ s then (p+1).choose 2 else 0) := by
  classical
  rw [Nat.card_sigma]
  simp only [card_pointing]
  by_cases h : 2 ≤ s
  · rw [min_eq_right h, ite_eq_left h]
    simp [Fin.sum_univ_succ, Nat.add_left_comm]
    omega
  · have hs' : s = 1 := by omega
    subst s
    simp [Fin.sum_univ_succ, Nat.add_comm]

private theorem length_sum (n k : ℕ) :
    count1121 (n+1) (k+1) =
      (∑ p ∈ range (n+1), (p+1) * count1121 p k) +
      ∑ p ∈ range n, (p+1).choose 2 * count1121 p k := by
  classical
  let e := (Equiv.sigmaFiberEquiv (@keptSize n k)).symm.trans
    (Equiv.sigmaCongrRight fun p => minimumFiberAt (k := k) p)
  have H := Nat.card_congr e
  let (p : Fin (n+1)) : Finite (Σ j : Fin (min ((n+1)-p.val) 2 + 1), Pointing (Fin p.val) j.val) := by
    let (j : Fin (min ((n+1)-p.val) 2 + 1)) : Fintype (Pointing (Fin p.val) j.val) :=
      Fintype.ofFinite _
    exact Finite.of_fintype _
  rw [Nat.card_sigma] at H
  simp only [Nat.card_prod] at H
  change count1121 _ _ = _ at H
  have h (p : Fin (n+1)) := card_pointings p.val (n+1-p.val) (by have := p.isLt; omega)
  simp_rw [h] at H
  rw [H]
  change (∑ p : Fin (n+1), (fun j : ℕ => count1121 j k *
    (j+1 + if 2 ≤ n+1-j then (j+1).choose 2 else 0)) p.val) = _
  rw [Fin.sum_univ_eq_sum_range (fun j => count1121 j k *
    (j+1 + if 2 ≤ n+1-j then (j+1).choose 2 else 0)) (n+1)]
  have he : (∑ p ∈ range (n+1), count1121 p k *
      (p+1 + if 2 ≤ n+1-p then (p+1).choose 2 else 0)) =
      (∑ p ∈ range (n+1), (p+1) * count1121 p k) +
        (∑ p ∈ range (n+1), if p < n then (p+1).choose 2 * count1121 p k else 0) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    by_cases hp : p < n
    · rw [ite_eq_left hp, ite_eq_left (by omega : 2 ≤ n+1-p)]
      rw [Nat.mul_add, mul_comm (count1121 p k) (p+1), mul_comm (count1121 p k)]
    · rw [ite_eq_right hp, ite_eq_right (by omega : ¬ 2 ≤ n+1-p)]
      simp [mul_comm]
  rw [he, sum_range_succ (fun p => if p < n then (p+1).choose 2 * count1121 p k else 0) n]
  simp only [lt_irrefl, ite_false, add_zero]
  congr 1
  apply sum_congr rfl
  intro p hp
  rw [ite_eq_left (mem_range.mp hp)]

/-- The three-term recurrence with exact maximum `k+1`, at every length at least two. -/
public theorem count1121_recurrence (n k : ℕ) :
    count1121 (n+2) (k+1) =
      count1121 (n+1) (k+1) + (n+2) * count1121 (n+1) k +
        (n+1).choose 2 * count1121 n k := by
  rw [length_sum (n+1) k, length_sum n k]
  rw [sum_range_succ (fun p => (p+1) * count1121 p k) (n+1),
    sum_range_succ (fun p => (p+1).choose 2 * count1121 p k) n]
  change _ + (n+2) * count1121 (n+1) k + _ = _
  omega

public theorem count1121_eq_native (n k : ℕ) :
    count1121 n k = rankAvoiderCount n k pattern1121 := by
  classical
  unfold count1121 rankAvoiderCount
  rw [← Fintype.card_coe (rankAvoiders n k pattern1121), ← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  refine
    { toFun := fun w => ⟨w.val.val, ?_⟩
      invFun := fun w => ⟨⟨w.val, ?_⟩, ?_⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  · exact mem_filter.mpr ⟨mem_univ _, w.val.prop, w.prop⟩
  · exact (mem_filter.mp w.prop).2.1
  · exact (mem_filter.mp w.prop).2.2

end D5.S3.Combinatorics.Permutation.Cayley.Song101Minimum
