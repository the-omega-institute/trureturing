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
public import Mathlib.Algebra.Field.ZMod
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
    (fun i j h => by
      apply Subtype.ext
      simpa using congrArg Subtype.val h)

private theorem mulVec_eq_selected (A : Matrix V V (ZMod 2)) (S : Finset V)
    (x : V → ZMod 2) (hx : ∀ j ∉ S, x j = 0) :
    A *ᵥ x = (A.submatrix id (Subtype.val : S → V)) *ᵥ (fun j : S => x j) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
  calc
    (∑ j, A i j * x j) = ∑ j ∈ S, A i j * x j := by
      symm
      exact sum_subset (subset_univ S) (fun j _ hj => by rw [hx j hj, mul_zero])
    _ = ∑ j : S, A i j * x j := Finset.sum_subtype S (fun _ => Iff.rfl) _
    _ = ∑ j : S, (A.submatrix id (Subtype.val : S → V)) i j * x j := by rfl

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

private theorem indicator_kernel_of_card_succ [DecidableEq V] {A : Matrix V V (ZMod 2)}
    (hA : IsFullSpark (ZMod 2) A) (S : Finset V) (hS : S.card = A.rank + 1) :
    A *ᵥ (fun j => if j ∈ S then 1 else 0) = 0 := by
  classical
  obtain ⟨x, hx, hn, hs⟩ := exists_supported_kernel A S (by omega)
  have hxeq : (fun j => if j ∈ S then 1 else 0) = x := by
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
  simpa [hxeq] using hx

private theorem rank_not_interior [DecidableEq V] {A : Matrix V V (ZMod 2)}
    (hA : IsFullSpark (ZMod 2) A)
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

private theorem corank_one_full_spark [DecidableEq V] {A : Matrix V V (ZMod 2)}
    (hcard : 0 < Fintype.card V) (hr : A.rank = Fintype.card V - 1)
    (hone : A *ᵥ 1 = 0) : IsFullSpark (ZMod 2) A := by
  classical
  have hk : Module.finrank (ZMod 2) A.mulVecLin.ker = 1 := by
    have h := rank_nullity A
    omega
  let one : A.mulVecLin.ker := ⟨1, LinearMap.mem_ker.mpr hone⟩
  let v : V := Classical.choice (Fintype.card_pos_iff.mp hcard)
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
  have hproper : S ⊂ (univ : Finset V) := Finset.ssubset_iff_subset_ne.mpr
    ⟨subset_univ _, by
      intro he
      have hh : S.card = Fintype.card V := by simpa [he]
      rw [hS, hr] at hh
      omega⟩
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

private theorem det_updateRow_single_fin {n : ℕ} (B : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)) :
    (B.updateRow 0 (Pi.single 0 1)).det = (B.submatrix Fin.succ Fin.succ).det := by
  have hminor (j : Fin (n + 1)) :
      (B.updateRow 0 (Pi.single 0 1)).submatrix Fin.succ j.succAbove =
        B.submatrix Fin.succ j.succAbove := by
    ext i k
    simp [Matrix.updateRow_apply]
  rw [Matrix.det_succ_row_zero]
  simp_rw [hminor]
  simp [Matrix.updateRow_apply, Pi.single_apply]

private theorem exists_diagonal_fin (n : ℕ) (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    ∃ d : Fin n → ZMod 2, (M + Matrix.diagonal d).det ≠ 0 := by
  induction n with
  | zero =>
      refine ⟨fun i => Fin.elim0 i, ?_⟩
      simpa using (Matrix.det_isEmpty (A := M + Matrix.diagonal (fun i => Fin.elim0 i)))
  | succ n ih =>
      let M' := M.submatrix Fin.succ Fin.succ
      obtain ⟨d, hd⟩ := ih M'
      let d' : Fin (n + 1) → ZMod 2 := Fin.cons 0 d
      let B := M + Matrix.diagonal d'
      let C := B.updateRow 0 (Pi.single 0 1)
      have hC : C.det ≠ 0 := by
        rw [det_updateRow_single_fin, show B.submatrix Fin.succ Fin.succ =
          M' + Matrix.diagonal d by
          ext i j
          by_cases hij : i = j
          · subst j
            simp [B, M', d', Matrix.submatrix]
          · simp [B, M', d', hij]]
        exact hd
      by_cases hB : B.det ≠ 0
      · refine ⟨d', ?_⟩
        exact hB
      · let d0 : Fin (n + 1) → ZMod 2 := Fin.cons 1 d
        refine ⟨d0, ?_⟩
        have hdet : (B.updateRow 0 (B 0 + Pi.single 0 1)).det = B.det + C.det := by
          dsimp [C]
          rw [Matrix.det_updateRow_add]
          simp [Matrix.updateRow_eq_self]
        have hB0 : B.det = 0 := not_ne_iff.mp hB
        have hnon : (B.updateRow 0 (B 0 + Pi.single 0 1)).det ≠ 0 := by
          rw [hdet, hB0, zero_add]
          exact hC
        have heq : B.updateRow 0 (B 0 + Pi.single 0 1) = M + Matrix.diagonal d0 := by
          ext i j
          simp only [Matrix.updateRow_apply]
          by_cases hi : i = 0
          · subst i
            simp only [if_pos rfl]
            dsimp [B]
            by_cases hj : j = 0
            · subst j
              simp [B, d', d0]
            · rw [Matrix.diagonal_apply_ne d' (Ne.symm hj),
                Matrix.diagonal_apply_ne d0 (Ne.symm hj)]
              simp [Pi.single_apply, hj]
          · by_cases hij : i = j
            · simp only [if_neg hi]
              dsimp [B]
              subst j
              obtain ⟨k, rfl⟩ := Fin.eq_succ_of_ne_zero hi
              simp [d', d0]
            · simp only [if_neg hi]
              dsimp [B]
              rw [Matrix.diagonal_apply_ne d' hij, Matrix.diagonal_apply_ne d0 hij]
        rw [← heq]
        exact hnon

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
      change A *ᵥ (fun _ : V => (1 : ZMod 2)) = 0
      simpa only [mem_univ, if_true] using indicator_kernel_of_card_succ hfull univ hS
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

private theorem full_rank_mem_feasible : Fintype.card V ∈ feasibleRanks G (ZMod 2) := by
  classical
  let e := (Fintype.equivFin V).symm
  let M := G.adjMatrix (ZMod 2)
  obtain ⟨d, hd⟩ := exists_diagonal_fin (Fintype.card V) (M.submatrix e e)
  let A := M + Matrix.diagonal (d ∘ e.symm)
  have hsub : A.submatrix e e = M.submatrix e e + Matrix.diagonal d := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [A, Matrix.submatrix_apply, Function.comp_def]
    · simp [A, Matrix.submatrix_apply, Matrix.diagonal_apply_ne, hij, e.injective.ne hij]
  have hdet : A.det ≠ 0 := by
    rw [← Matrix.det_submatrix_equiv_self e, hsub]
    exact hd
  refine ⟨A, ?_, ?_, Matrix.rank_of_det_ne_zero hdet⟩
  · intro i j hij
    simp [A, M, Matrix.diagonal_apply_ne _ hij, SimpleGraph.adjMatrix_apply]
  · intro S _
    have hunit : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hdet)
    exact (Matrix.linearIndependent_cols_of_isUnit hunit).comp Subtype.val Subtype.val_injective

private theorem rank_one_graph_complete (h : 1 ∈ feasibleRanks G (ZMod 2)) : G = ⊤ := by
  classical
  obtain ⟨A, hA, hfull, hr⟩ := h
  have hcol (v : V) : A.col v ≠ 0 := by
    have h := independent_of_card_le hfull {v} (by simp [hr])
    exact h.ne_zero ⟨v, mem_singleton_self v⟩
  let W := Submodule.span (ZMod 2) (Set.range A.col)
  let c (v : V) : W := ⟨A.col v, Submodule.subset_span ⟨v, rfl⟩⟩
  have hdim : Module.finrank (ZMod 2) W = 1 := A.rank_eq_finrank_span_cols.symm.trans hr
  have hcommon (i j : V) : A.col i = A.col j := by
    have hc : c i ≠ 0 := fun he => hcol i (congrArg Subtype.val he)
    obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' (c i) hc).mp hdim (c j)
    have ha' : a • A.col i = A.col j := congrArg Subtype.val ha
    have ha0 : a ≠ 0 := fun h => hcol j (by simpa [h] using ha'.symm)
    simpa [binary_eq_one ha0] using ha'
  apply SimpleGraph.eq_top_iff_forall_ne_adj.mpr
  intro i j hij
  apply (hA i j hij).mp
  intro hz
  apply hcol i
  funext k
  have hik : A i k = 0 := (congrFun (hcommon k j) i).trans hz
  change A k i = 0
  by_cases hki : k = i
  · simpa only [hki] using hik
  · by_contra hk
    exact ((hA i k (Ne.symm hki)).mpr (G.adj_symm ((hA k i hki).mp hk))) hik

private theorem rank_one_mem_feasible (hcard : 0 < Fintype.card V) (hG : G = ⊤) :
    1 ∈ feasibleRanks G (ZMod 2) := by
  classical
  let u : V → ZMod 2 := 1
  let A := Matrix.vecMulVec u u
  have hentry (i j : V) : A i j = 1 := by simp [A, u, Matrix.vecMulVec]
  have hcol (j : V) : A.col j ≠ 0 := by
    let i : V := Classical.choice (Fintype.card_pos_iff.mp hcard)
    intro h
    exact one_ne_zero ((hentry i j).symm.trans (congrFun h i))
  have hpos : 0 < A.rank := by
    by_contra! hz
    have he := Submodule.finrank_eq_zero.mp
      (A.rank_eq_finrank_span_cols.symm.trans (Nat.eq_zero_of_le_zero hz))
    let j : V := Classical.choice (Fintype.card_pos_iff.mp hcard)
    have hm : A.col j ∈ Submodule.span (ZMod 2) (Set.range A.col) :=
      Submodule.subset_span ⟨j, rfl⟩
    rw [he, Submodule.mem_bot] at hm
    exact hcol j hm
  have hr := le_antisymm (Matrix.rank_vecMulVec_le u u) (Nat.succ_le_of_lt hpos)
  refine ⟨A, ?_, ?_, hr⟩
  · intro i j hij
    simp [hG, hentry, hij]
  · intro S hS
    have hsize : Fintype.card S = 1 := by rw [Fintype.card_coe, hS, hr]
    let : Unique S := Classical.choice (Fintype.card_eq_one_iff_nonempty_unique.mp hsize)
    exact linearIndependent_unique_iff.mpr (hcol (default : S))

variable [DecidableEq V] [DecidableRel G.Adj]

/-- The binary formula assigns zero to edgeless graphs, one to the remaining
complete graphs, and otherwise selects between corank one and full rank. -/
noncomputable def binaryMinimumRankFormula : ℕ := by
  classical
  exact if G = ⊥ then 0 else if G = ⊤ then 1 else
    if (G.lapMatrix (ZMod 2)).rank = Fintype.card V - 1 then Fintype.card V - 1
    else Fintype.card V

/-- The binary full-spark minimum rank is given by the four-case formula.
Every value of the formula is attained, including zero on an empty vertex type. -/
theorem binary_minimum_rank_eq :
    minimumRank G (ZMod 2) = binaryMinimumRankFormula G ∧
      IsLeast (feasibleRanks G (ZMod 2)) (binaryMinimumRankFormula G) := by
  classical
  have hleast : IsLeast (feasibleRanks G (ZMod 2)) (binaryMinimumRankFormula G) := by
    unfold binaryMinimumRankFormula
    by_cases hbot : G = ⊥
    · simp only [if_pos hbot]
      exact ⟨(zero_mem_feasible_iff G).mpr hbot, fun _ _ => Nat.zero_le _⟩
    have hcard : 0 < Fintype.card V := by
      obtain ⟨v, _, _⟩ := SimpleGraph.ne_bot_iff_exists_adj.mp hbot
      exact Fintype.card_pos_iff.mpr ⟨v⟩
    have hzero : 0 ∉ feasibleRanks G (ZMod 2) := fun h => hbot ((zero_mem_feasible_iff G).mp h)
    simp only [if_neg hbot]
    by_cases htop : G = ⊤
    · simp only [if_pos htop]
      refine ⟨rank_one_mem_feasible G hcard htop, ?_⟩
      intro r hr
      exact Nat.one_le_iff_ne_zero.mpr (fun he => hzero (he ▸ hr))
    simp only [if_neg htop]
    have hlarge (r : ℕ) (hr : r ∈ feasibleRanks G (ZMod 2)) :
        Fintype.card V - 1 ≤ r := by
      have hr0 : r ≠ 0 := fun he => hzero (he ▸ hr)
      have hr1 : r ≠ 1 := fun he => htop (rank_one_graph_complete G (he ▸ hr))
      obtain ⟨A, _, hfull, hA⟩ := hr
      have hn := rank_not_interior hfull (by omega)
      omega
    have hc := binary_corank_one_feasible_iff G hcard
    split_ifs with hlap
    · exact ⟨hc.mpr hlap, hlarge⟩
    · refine ⟨full_rank_mem_feasible G, ?_⟩
      intro r hr
      have hle := hlarge r hr
      have hne : r ≠ Fintype.card V - 1 := fun he => hlap (hc.mp (he ▸ hr))
      omega
  exact ⟨hleast.csInf_eq, hleast⟩

end D5.FullSpark
