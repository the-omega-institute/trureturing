/- GID: D5/S3/Combinatorics/Graph/FullSpark/BinaryMinimumRank
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/FullSpark/BinaryMinimumRank
   mirror-E: none(waiver:proof-only)
   anchors: []
   utility: none
   digest: Exact attained rank of binary full-spark graph matrices. -/

module

public import D5.S3.Combinatorics.Graph.FullSpark.MinimumRank
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases

/-! Binary full-spark matrices have only the endpoint ranks and the ranks
one away from an endpoint. The corank-one case is governed by the graph Laplacian. -/

@[expose] public section

open Finset Matrix
open scoped BigOperators Matrix

namespace D5.FullSpark

variable {V : Type*} [Fintype V]

private theorem binary_eq_one {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact (hx rfl).elim
  · rfl

private theorem selected_independent_iff (A : Matrix V V (ZMod 2)) (S : Finset V) :
    LinearIndependent (ZMod 2) (fun j : S => A.col j) ↔
      ∀ x : S → ZMod 2, (A.submatrix id (Subtype.val : S → V)) *ᵥ x = 0 → x = 0 := by
  rw [← Matrix.ker_mulVecLin_eq_bot_iff, LinearMap.ker_eq_bot, Matrix.coe_mulVecLin]
  exact Matrix.mulVec_injective_iff.symm

private theorem independent_of_card_le {A : Matrix V V (ZMod 2)} (hA : IsFullSpark (ZMod 2) A)
    (S : Finset V) (hS : S.card ≤ A.rank) :
    LinearIndependent (ZMod 2) (fun j : S => A.col j) := by
  obtain ⟨T, hST, _, hT⟩ := exists_subsuperset_card_eq (subset_univ S) hS
    (by simpa using A.rank_le_card_width)
  exact (hA T hT).comp (fun j : S => (⟨j, hST j.property⟩ : T))
    (fun i j h => Subtype.ext (congrArg Subtype.val h))

private theorem mulVec_eq_selected (A : Matrix V V (ZMod 2)) (S : Finset V)
    (x : V → ZMod 2) (hx : ∀ j ∉ S, x j = 0) :
    A *ᵥ x = (A.submatrix id (Subtype.val : S → V)) *ᵥ (fun j : S => x j) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
  rw [← Finset.sum_subtype S (fun _ => Iff.rfl)]
  exact (sum_subset (subset_univ S) fun j _ hj => by rw [hx j hj, mul_zero]).symm

private theorem eq_zero_of_supported_kernel {A : Matrix V V (ZMod 2)}
    (hA : IsFullSpark (ZMod 2) A) (S : Finset V) (hS : S.card ≤ A.rank)
    {x : V → ZMod 2} (hx : A *ᵥ x = 0) (hs : ∀ j ∉ S, x j = 0) : x = 0 := by
  rw [mulVec_eq_selected A S x hs] at hx
  have hz := (selected_independent_iff A S).mp (independent_of_card_le hA S hS) _ hx
  funext j
  by_cases hj : j ∈ S
  · exact congrFun hz ⟨j, hj⟩
  · exact hs j hj

private theorem exists_supported_kernel (A : Matrix V V (ZMod 2)) (S : Finset V)
    (hS : A.rank < S.card) :
    ∃ x : V → ZMod 2, A *ᵥ x = 0 ∧ x ≠ 0 ∧ ∀ j ∉ S, x j = 0 := by
  classical
  let B := A.submatrix id (Subtype.val : S → V)
  have hB : B.rank ≤ A.rank := A.rank_submatrix_le _ _
  have hn : ¬ ∀ y, B *ᵥ y = 0 → y = 0 := by
    intro h
    have hd := B.mulVecLin.finrank_range_add_finrank_ker
    rw [Matrix.ker_mulVecLin_eq_bot_iff.mpr h, finrank_bot, add_zero,
      Module.finrank_pi, Fintype.card_coe] at hd
    change B.rank = S.card at hd
    omega
  push Not at hn
  obtain ⟨y, hy, hy0⟩ := hn
  let x (j : V) : ZMod 2 := if hj : j ∈ S then y ⟨j, hj⟩ else 0
  have hs : ∀ j ∉ S, x j = 0 := fun j hj => dif_neg hj
  have hrestrict : (fun j : S => x j) = y := funext fun j => dif_pos j.property
  refine ⟨x, by rwa [mulVec_eq_selected A S x hs, hrestrict], ?_, hs⟩
  intro h
  apply hy0
  rw [← hrestrict, h]
  rfl

private theorem indicator_kernel_of_card_succ {A : Matrix V V (ZMod 2)}
    (hA : IsFullSpark (ZMod 2) A) (S : Finset V) (hS : S.card = A.rank + 1) :
    A *ᵥ (fun j => if j ∈ S then 1 else 0) = 0 := by
  classical
  obtain ⟨x, hx, hn, hs⟩ := exists_supported_kernel A S (by omega)
  convert hx using 1
  funext j
  by_cases hj : j ∈ S
  · rw [if_pos hj]
    symm
    apply binary_eq_one
    intro hz
    have hcard : (S.erase j).card ≤ A.rank := by rw [card_erase_of_mem hj, hS]; omega
    apply hn (eq_zero_of_supported_kernel hA (S.erase j) hcard hx ?_)
    intro i hi
    by_cases he : i = j
    · simpa [he] using hz
    · exact hs i (fun hm => hi (mem_erase.mpr ⟨he, hm⟩))
  · rw [if_neg hj, hs j hj]

private theorem rank_not_interior {A : Matrix V V (ZMod 2)} (hA : IsFullSpark (ZMod 2) A)
    (hr : 2 ≤ A.rank) : Fintype.card V < A.rank + 2 := by
  classical
  by_contra! hn
  obtain ⟨S, _, hS⟩ := exists_subset_card_eq (s := (univ : Finset V))
    (n := A.rank + 2) (by simpa using hn)
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (show 1 < S.card by omega)
  let x (j : V) : ZMod 2 := if j ∈ S.erase a then 1 else 0
  let y (j : V) : ZMod 2 := if j ∈ S.erase b then 1 else 0
  have hx : A *ᵥ x = 0 := indicator_kernel_of_card_succ hA _ (by rw [card_erase_of_mem ha, hS]; omega)
  have hy : A *ᵥ y = 0 := indicator_kernel_of_card_succ hA _ (by rw [card_erase_of_mem hb, hS]; omega)
  have hzero : A *ᵥ (x + y) = 0 := by rw [Matrix.mulVec_add, hx, hy, add_zero]
  have hcard : ({a, b} : Finset V).card ≤ A.rank := by simpa [hab] using hr
  have hxy := eq_zero_of_supported_kernel hA {a, b} hcard hzero (fun j hj => by
    have hja : j ≠ a := fun h => hj (by simp [h])
    have hjb : j ≠ b := fun h => hj (by simp [h])
    by_cases hm : j ∈ S
    · simpa [x, y, hja, hjb, hm] using (show (1 : ZMod 2) + 1 = 0 by decide)
    · simp [x, y, hm])
  have h := congrFun hxy a
  simp [x, y, ha, hab] at h

private theorem rank_nullity (A : Matrix V V (ZMod 2)) :
    A.rank + Module.finrank (ZMod 2) A.mulVecLin.ker = Fintype.card V := by
  simpa only [Matrix.rank, Module.finrank_pi] using A.mulVecLin.finrank_range_add_finrank_ker

private theorem corank_one_full_spark {A : Matrix V V (ZMod 2)}
    (hcard : 0 < Fintype.card V) (hr : A.rank = Fintype.card V - 1)
    (hone : A *ᵥ 1 = 0) : IsFullSpark (ZMod 2) A := by
  classical
  have hk : Module.finrank (ZMod 2) A.mulVecLin.ker = 1 := by
    have h := rank_nullity A
    omega
  let one : A.mulVecLin.ker := ⟨1, LinearMap.mem_ker.mpr hone⟩
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp hcard
  have hone0 : one ≠ 0 := by
    intro h
    have hv := congrArg (fun z : A.mulVecLin.ker => z.val v) h
    exact one_ne_zero hv
  intro S hS
  apply (selected_independent_iff A S).mpr
  intro y hy
  let x (j : V) : ZMod 2 := if hj : j ∈ S then y ⟨j, hj⟩ else 0
  have hs : ∀ j ∉ S, x j = 0 := fun j hj => dif_neg hj
  have hrestrict : (fun j : S => x j) = y := funext fun j => dif_pos j.property
  have hx : A *ᵥ x = 0 := by rwa [mulVec_eq_selected A S x hs, hrestrict]
  let xker : A.mulVecLin.ker := ⟨x, LinearMap.mem_ker.mpr hx⟩
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' one hone0).mp hk xker
  have hproper : S ⊂ (univ : Finset V) :=
    ssubset_of_subset_of_ssubset (subset_univ S) (by
      intro he
      have hh := card_le_card he
      rw [card_univ, hS, hr] at hh
      omega)
  obtain ⟨j, _, hj⟩ := exists_of_ssubset hproper
  have hc' (i : V) : c = x i := by
    simpa [one, xker] using congrArg (fun z : A.mulVecLin.ker => z.val i) hc
  have hz : c = 0 := (hc' j).trans (hs j hj)
  rw [← hrestrict]
  funext i
  exact (hc' i).symm.trans hz

variable (G : SimpleGraph V)

private theorem zero_mem_feasible_iff : 0 ∈ feasibleRanks G (ZMod 2) ↔ G = ⊥ := by
  constructor
  · rintro ⟨A, hA, _, hr⟩
    rw [SimpleGraph.eq_bot_iff_forall_not_adj]
    have hzero := Submodule.finrank_eq_zero.mp (A.rank_eq_finrank_span_cols.symm.trans hr)
    intro i j hadj
    have hm : A.col j ∈ Submodule.span (ZMod 2) (Set.range A.col) :=
      Submodule.subset_span ⟨j, rfl⟩
    rw [hzero, Submodule.mem_bot] at hm
    exact ((hA i j hadj.ne).mpr hadj) (congrFun hm i)
  · intro hg
    refine ⟨0, ?_, ?_, Matrix.rank_zero⟩
    · intro i j _
      simp [hg]
    · intro S hS
      rw [Matrix.rank_zero, card_eq_zero] at hS
      subst S
      exact linearIndependent_empty_type

private theorem laplacian_has_pattern [DecidableEq V] [DecidableRel G.Adj] :
    HasGraphPattern G (ZMod 2) (G.lapMatrix (ZMod 2)) := by
  intro i j hij
  simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.diagonal_apply, hij,
    SimpleGraph.adjMatrix_apply]

/-- A positive-order graph admits a binary full-spark matrix of corank one
exactly when its binary Laplacian has corank one. -/
theorem binary_corank_one_feasible_iff [DecidableEq V] [DecidableRel G.Adj]
    (hcard : 0 < Fintype.card V) :
    Fintype.card V - 1 ∈ feasibleRanks G (ZMod 2) ↔
      (G.lapMatrix (ZMod 2)).rank = Fintype.card V - 1 := by
  classical
  constructor
  · rintro ⟨A, hA, hfull, hr⟩
    have hS : (univ : Finset V).card = A.rank + 1 := by rw [card_univ, hr]; omega
    have hone : A *ᵥ 1 = 0 := by
      simpa using indicator_kernel_of_card_succ hfull univ hS
    have hoff (i j : V) (hij : i ≠ j) : A i j = G.lapMatrix (ZMod 2) i j := by
      have h := (hA i j hij).trans ((laplacian_has_pattern G i j hij).symm)
      by_cases hz : A i j = 0
      · exact hz.trans (not_ne_iff.mp (fun hn => (h.mpr hn) hz)).symm
      · exact (binary_eq_one hz).trans (binary_eq_one (h.mp hz)).symm
    have heq : A = G.lapMatrix (ZMod 2) := by
      ext i j
      by_cases hij : i = j
      · subst j
        have hsum : ∑ k, A i k = ∑ k, G.lapMatrix (ZMod 2) i k := by
          have hleft := congrFun hone i
          have hright := congrFun (G.lapMatrix_mulVec_one_eq_zero (ZMod 2)) i
          simpa [Matrix.mulVec, dotProduct] using hleft.trans hright.symm
        rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add _ _ (mem_univ i)] at hsum
        have hoffsum : ∑ k ∈ univ.erase i, A i k =
            ∑ k ∈ univ.erase i, G.lapMatrix (ZMod 2) i k :=
          sum_congr rfl fun k hk => hoff i k (ne_of_mem_erase hk).symm
        rw [hoffsum] at hsum
        exact add_left_cancel hsum
      · exact hoff i j hij
    rwa [← heq]
  · intro hr
    exact ⟨G.lapMatrix (ZMod 2), laplacian_has_pattern G,
      corank_one_full_spark hcard hr (G.lapMatrix_mulVec_one_eq_zero (ZMod 2)), hr⟩

end D5.FullSpark
