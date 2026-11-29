/- GID: D5/S3/Combinatorics/Partitions/KPlancherel/RectangleProduct
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Partitions/KPlancherel/RectangleProduct
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Rectangle insertion and multiplication of raising polynomials and coefficients. -/

import D5.S3.Combinatorics.Partitions.KPlancherel.PieriStraightening

/-! Rectangle insertion and multiplication of raising polynomials and coefficients. -/

set_option autoImplicit false

open scoped BigOperators

namespace D5.S3.Combinatorics.Partitions.KPlancherelComplement

variable {k : ℕ}

open Omega.SquarefreeValues
open Omega.RaisingOperatorDeterminant

variable (σ : Type*) [Fintype σ] [DecidableEq σ]

private def rectangleRowsEquiv (A B : List ℕ) (t w : ℕ) :
    (Fin A.length ⊕ Fin t) ⊕ Fin B.length ≃ Fin (A ++ List.replicate t w ++ B).length :=
  (Equiv.sumCongr (Equiv.sumCongr (Equiv.refl _) (finCongr (List.length_replicate).symm))
      (Equiv.refl _)).trans
    ((Equiv.sumCongr (appendRowEquiv A (List.replicate t w)) (Equiv.refl _)).trans
      (appendRowEquiv (A ++ List.replicate t w) B))

private def outsideRect {A B : List ℕ} {t : ℕ} :
    ExteriorRows A B → (Fin A.length ⊕ Fin t) ⊕ Fin B.length :=
  Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr

private def insideRect {A B : List ℕ} {t : ℕ} :
    Fin t → (Fin A.length ⊕ Fin t) ⊕ Fin B.length :=
  Sum.inl ∘ Sum.inr

private def rectangleShift (A B : List ℕ) (t w : ℕ) :
    (Fin (A ++ List.replicate t w ++ B).length → ℤ) →+
      (ExteriorRows A B → ℤ) × (Fin t → ℤ) where
  toFun δ :=
    (fun u => δ (rectangleRowsEquiv A B t w (outsideRect u)),
      fun a => δ (rectangleRowsEquiv A B t w (insideRect a)))
  map_zero' := rfl
  map_add' _ _ := rfl

private abbrev TopVertex (A B : List ℕ) (u : Fin A.length) : ExteriorRows A B → ℤ :=
  Pi.single (.inl u) 1

private abbrev BottomVertex (A B : List ℕ) (b : Fin B.length) : ExteriorRows A B → ℤ :=
  Pi.single (.inr b) 1

open Omega.RaisingOperatorDeterminant in
private def rectangleVertex (A B : List ℕ) (t : ℕ) :
    (Fin A.length ⊕ Fin t) ⊕ Fin B.length → (ExteriorRows A B → ℤ) × (Fin t → ℤ) :=
  Sum.elim (Sum.elim (fun u => exteriorInsert _ t (TopVertex A B u))
    (fun a => (0, Pi.single a 1))) (fun b => exteriorInsert _ t (BottomVertex A B b))

private theorem rectangleShift_single (A B : List ℕ) (t w : ℕ)
    (u : (Fin A.length ⊕ Fin t) ⊕ Fin B.length) :
    rectangleShift A B t w (Pi.single (rectangleRowsEquiv A B t w u) 1) =
      rectangleVertex A B t u := by
  classical
  have he (x y : (Fin A.length ⊕ Fin t) ⊕ Fin B.length) :
      rectangleRowsEquiv A B t w x = rectangleRowsEquiv A B t w y ↔ x = y :=
    (rectangleRowsEquiv A B t w).injective.eq_iff
  cases u with
  | inl u =>
    cases u with
    | inl u =>
      apply Prod.ext
      · funext v
        cases v <;> simp [rectangleShift, rectangleVertex, exteriorInsert, outsideRect,
          Pi.single_apply, he]
      · funext a
        simp [rectangleShift, rectangleVertex, exteriorInsert, insideRect, Pi.single_apply, he]
    | inr a =>
      apply Prod.ext
      · funext u
        cases u <;> simp [rectangleShift, rectangleVertex, exteriorInsert, outsideRect,
          Pi.single_apply, he]
      · funext b
        simp [rectangleShift, rectangleVertex, insideRect, Pi.single_apply, he]
  | inr b =>
    apply Prod.ext
    · funext u
      cases u <;> simp [rectangleShift, rectangleVertex, exteriorInsert, outsideRect,
        Pi.single_apply, he]
    · funext a
      simp [rectangleShift, rectangleVertex, exteriorInsert, insideRect, Pi.single_apply, he]

private noncomputable def outsideEval (A B : List ℕ) (δ : ExteriorRows A B → ℤ) : MvPolynomial σ ℚ :=
  ∏ a : ExteriorRows A B, completeAt σ ((appendedWidth A B a : ℤ) + δ a)

private theorem rectangleEval_eq (A B : List ℕ) (w t : ℕ)
    (δ : Fin (A ++ List.replicate t w ++ B).length → ℤ) :
    jointEval (outsideEval σ A B) (completeAt σ) w (rectangleShift A B t w δ) =
      ∏ a : Fin (A ++ List.replicate t w ++ B).length,
        completeAt σ (((A ++ List.replicate t w ++ B).get a : ℤ) + δ a) := by
  rw [← (rectangleRowsEquiv A B t w).prod_comp]
  let C := List.replicate t w
  have top (u : Fin A.length) :
      rectangleRowsEquiv A B t w (.inl (.inl u)) = leftRow (A ++ C) B (leftRow A C u) := rfl
  have middle (a : Fin t) :
      rectangleRowsEquiv A B t w (.inl (.inr a)) =
        leftRow (A ++ C) B (rightRow A C ((finCongr List.length_replicate.symm) a)) := rfl
  have bottom (b : Fin B.length) :
      rectangleRowsEquiv A B t w (.inr b) = rightRow (A ++ C) B b := rfl
  simp only [jointEval, outsideEval, Fintype.prod_sum_type, rectangleShift,
    AddMonoidHom.coe_mk, ZeroHom.coe_mk, outsideRect, insideRect, Function.comp_apply,
    appendedWidth, Sum.elim_inl, Sum.elim_inr, top, middle, bottom, C,
    get_leftRow, get_rightRow, get_rectRow]
  ac_rfl


private def bottomShift (A B : List ℕ) (j : ℕ) : Option (ExteriorRows A B → ℤ) :=
  if hj : j < B.length then some (-BottomVertex A B ⟨j, hj⟩) else none

private noncomputable def outsideInternalProduct (k : ℕ) (A B : List ℕ) :
    AddMonoidAlgebra (MvPolynomial σ ℚ) (ExteriorRows A B → ℤ) :=
  rootFactors (rowEdge k A) (TopVertex A B) *
    rootFactors (rowEdge k B) (BottomVertex A B)

private theorem prod_two_ranges_swap {M : Type*} [CommMonoid M]
    (u v : ℕ) (F : ℕ → M) :
    (∏ i : Fin u, if i.val < v then F i.val else 1) =
      ∏ i ∈ Finset.range v, if i < u then F i else 1 := by
  rw [Fin.prod_univ_eq_prod_range (fun j => if j < v then F j else 1)]
  simp_rw [← Finset.prod_filter]
  congr 1
  ext i
  simp [and_comm]

omit [Fintype σ] [DecidableEq σ] in
private theorem oldRectangleProducts (k w t : ℕ) (A B : List ℕ)
    (hA : ∀ p ∈ A, w ≤ p) (ht : w + t = k + 1) :
    rootFactors (R := MvPolynomial σ ℚ)
        (fun a b => rowEdge k (A ++ B) (appendRowEquiv A B a) (appendRowEquiv A B b))
        (fun a => Pi.single a 1) =
      outsideInternalProduct σ k A B *
        ∏ a : Fin t, ∏ u ∈ incomingRows k A a.val,
          (1 - exponentMonomial (TopVertex A B u) * optionalMonomial (bottomShift A B a.val)) := by
  classical
  have hc (u : Fin A.length) (b : Fin B.length) :
      rowEdge k (A ++ B) (appendRowEquiv A B (.inl u)) (appendRowEquiv A B (.inr b)) ↔
        (b.val : ℤ) < crossThreshold k A u := by
    change
      rowEdge k (A ++ B) (leftRow A B u) (rightRow A B b) ↔
        (b.val : ℤ) < crossThreshold k A u
    simpa only [rowEdge, raisingPairs, Finset.mem_filter, Finset.mem_univ, true_and]
      using raisingPairs_append_cross k A B u b
  have ha (u v : Fin A.length) :
      rowEdge k (A ++ B) (appendRowEquiv A B (.inl u)) (appendRowEquiv A B (.inl v)) ↔
        rowEdge k A u v := by
    change rowEdge k (A ++ B) (leftRow A B u) (leftRow A B v) ↔ rowEdge k A u v
    simp only [rowEdge, get_leftRow]
    simp only [Fin.lt_def, leftRow]
  have hb (u v : Fin B.length) :
      rowEdge k (A ++ B) (appendRowEquiv A B (.inr u)) (appendRowEquiv A B (.inr v)) ↔
        rowEdge k B u v := by
    change rowEdge k (A ++ B) (rightRow A B u) (rightRow A B v) ↔ rowEdge k B u v
    simp only [rowEdge, get_rightRow]
    simp only [Fin.lt_def, rightRow]
    omega
  have hn (u : Fin B.length) (v : Fin A.length) :
      ¬rowEdge k (A ++ B) (appendRowEquiv A B (.inr u)) (appendRowEquiv A B (.inl v)) := by
    change ¬rowEdge k (A ++ B) (rightRow A B u) (leftRow A B v)
    have hv := v.isLt
    simp only [rowEdge, Fin.lt_def, rightRow, leftRow]
    omega
  have hx :
      (∏ u : Fin A.length, ∏ b : Fin B.length,
        if (b.val : ℤ) < crossThreshold k A u then
          (1 - exponentMonomial (R := MvPolynomial σ ℚ)
            (TopVertex A B u - BottomVertex A B b)) else 1) =
        ∏ a : Fin t, ∏ u ∈ incomingRows k A a.val,
          (1 - exponentMonomial (TopVertex A B u) * optionalMonomial (bottomShift A B a.val)) := by
    simp only [incomingRows, Finset.prod_filter]
    conv_rhs => rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun u _ => ?_
    let F (a : ℕ) : AddMonoidAlgebra (MvPolynomial σ ℚ) (ExteriorRows A B → ℤ) :=
      if (a : ℤ) < crossThreshold k A u then
        1 - exponentMonomial (TopVertex A B u) * optionalMonomial (bottomShift A B a) else 1
    have hcap := crossThreshold_le_height k w t hA ht u
    have hleft :
        (∏ b : Fin B.length, if (b.val : ℤ) < crossThreshold k A u then
          (1 - exponentMonomial (R := MvPolynomial σ ℚ)
            (TopVertex A B u - BottomVertex A B b)) else 1) =
          ∏ b : Fin B.length, if b.val < t then F b.val else 1 := by
      refine Finset.prod_congr rfl fun b _ => ?_
      by_cases h₁ : b.val < t
      · simp [F, bottomShift, b.isLt, h₁, optionalMonomial, exponentMonomial,
          AddMonoidAlgebra.single_mul_single, sub_eq_add_neg]
      · have h₂ : ¬(b.val : ℤ) < crossThreshold k A u := by omega
        simp [h₁, h₂]
    rw [hleft, prod_two_ranges_swap]
    rw [Fin.prod_univ_eq_prod_range F]
    refine Finset.prod_congr rfl fun a _ => ?_
    by_cases h₁ : a < B.length
    · simp [F, h₁]
    · simp [F, h₁, bottomShift, optionalMonomial]
  simp only [rootFactors, Fintype.prod_sum_type,
    ha, hb, hc, hn, ite_false, Finset.prod_const_one, Finset.prod_mul_distrib]
  change _ = outsideInternalProduct σ k A B * _
  rw [← hx]
  unfold outsideInternalProduct rootFactors
  ac_rfl


omit [Fintype σ] [DecidableEq σ] in
private theorem newRectangleProducts (k w t : ℕ) (A B : List ℕ)
    (hA : ∀ p ∈ A, w ≤ p) (ht : w + t = k + 1) :
    let l := A ++ List.replicate t w ++ B
    let d := rectangleRowsEquiv A B t w
    rootFactors (R := MvPolynomial σ ℚ) (fun a b => rowEdge k l (d a) (d b))
        (rectangleVertex A B t) =
      AddMonoidAlgebra.mapDomainRingHom (MvPolynomial σ ℚ)
        (exteriorInsert (ExteriorRows A B → ℤ) t) (outsideInternalProduct σ k A B) *
        (jointCrossProduct (fun a : Fin t => incomingRows k A a.val)
          (TopVertex A B) (bottomShift A B) * blockRootProduct (MvPolynomial σ ℚ) _ t) := by
  classical
  let C := List.replicate t w
  let L := A ++ C ++ B
  let d := rectangleRowsEquiv A B t w
  let v := rectangleVertex A B t
  let top (u : Fin A.length) : Fin L.length := leftRow (A ++ C) B (leftRow A C u)
  let middle (a : Fin t) : Fin L.length :=
    leftRow (A ++ C) B (rightRow A C ((finCongr List.length_replicate.symm) a))
  let bottom (b : Fin B.length) : Fin L.length := rightRow (A ++ C) B b
  change rootFactors (fun a b => rowEdge k L (d a) (d b)) v = _
  have hAA (u u' : Fin A.length) :
      rowEdge k L (d (.inl (.inl u))) (d (.inl (.inl u'))) ↔ rowEdge k A u u' := by
    change rowEdge k L (top u) (top u') ↔ rowEdge k A u u'
    simp only [L, top, rowEdge, get_leftRow]
    simp only [Fin.lt_def, leftRow]
  have hBB (b b' : Fin B.length) :
      rowEdge k L (d (.inr b)) (d (.inr b')) ↔ rowEdge k B b b' := by
    change rowEdge k L (bottom b) (bottom b') ↔ rowEdge k B b b'
    simp only [L, bottom, rowEdge, get_rightRow]
    simp only [Fin.lt_def, rightRow]
    omega
  have hAM (u : Fin A.length) (a : Fin t) :
      rowEdge k L (d (.inl (.inl u))) (d (.inl (.inr a))) ↔
        (a.val : ℤ) < crossThreshold k A u := by
    change rowEdge k L (top u) (middle a) ↔ (a.val : ℤ) < crossThreshold k A u
    simpa only [L, C, top, middle, rowEdge, raisingPairs, Finset.mem_filter,
      Finset.mem_univ, true_and, finCongr_apply_coe]
      using (raisingPairs_rectangle_edges k w t A B ht hA).1 u
        ((finCongr (List.length_replicate).symm) a)
  have hMB (a : Fin t) (b : Fin B.length) :
      rowEdge k L (d (.inl (.inr a))) (d (.inr b)) ↔ b.val < a.val := by
    change rowEdge k L (middle a) (bottom b) ↔ b.val < a.val
    simpa only [L, C, middle, bottom, rowEdge, raisingPairs, Finset.mem_filter,
      Finset.mem_univ, true_and, finCongr_apply_coe]
      using (raisingPairs_rectangle_edges k w t A B ht hA).2.1
        ((finCongr (List.length_replicate).symm) a) b
  have hMM (a a' : Fin t) :
      rowEdge k L (d (.inl (.inr a))) (d (.inl (.inr a'))) ↔ a < a' := by
    change rowEdge k L (middle a) (middle a') ↔ a < a'
    simpa only [L, C, middle, rowEdge, raisingPairs, Finset.mem_filter,
      Finset.mem_univ, true_and, Fin.lt_def, finCongr_apply_coe]
      using (raisingPairs_rectangle_edges k w t A B ht hA).2.2.2
        ((finCongr (List.length_replicate).symm) a)
        ((finCongr (List.length_replicate).symm) a')
  have hAB (u : Fin A.length) (b : Fin B.length) :
      ¬rowEdge k L (d (.inl (.inl u))) (d (.inr b)) := by
    change ¬rowEdge k L (top u) (bottom b)
    simpa only [L, C, top, bottom, rowEdge, raisingPairs, Finset.mem_filter,
      Finset.mem_univ, true_and]
      using (raisingPairs_rectangle_edges k w t A B ht hA).2.2.1 u b
  have hMA (a : Fin t) (u : Fin A.length) :
      ¬rowEdge k L (d (.inl (.inr a))) (d (.inl (.inl u))) := by
    have hu := u.isLt
    change ¬rowEdge k L (middle a) (top u)
    simp only [L, middle, top, rowEdge, Fin.lt_def, leftRow, rightRow, finCongr_apply_coe]
    omega
  have hBA (b : Fin B.length) (u : Fin A.length) :
      ¬rowEdge k L (d (.inr b)) (d (.inl (.inl u))) := by
    have hu := u.isLt
    change ¬rowEdge k L (bottom b) (top u)
    simp only [L, C, bottom, top, rowEdge, Fin.lt_def, leftRow, rightRow,
      List.length_append, List.length_replicate]
    omega
  have hBM (b : Fin B.length) (a : Fin t) :
      ¬rowEdge k L (d (.inr b)) (d (.inl (.inr a))) := by
    have ha := a.isLt
    change ¬rowEdge k L (bottom b) (middle a)
    simp only [L, C, bottom, middle, rowEdge, Fin.lt_def, leftRow, rightRow,
      finCongr_apply_coe, List.length_append, List.length_replicate]
    omega
  have hExt (e : ExteriorRows A B → ℤ) :
      AddMonoidAlgebra.mapDomainRingHom (MvPolynomial σ ℚ)
          (exteriorInsert (ExteriorRows A B → ℤ) t) (exponentMonomial e) =
        exponentMonomial (exteriorInsert (ExteriorRows A B → ℤ) t e) := by
    change AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single _ 1) = _
    rw [AddMonoidAlgebra.mapDomain_single]
    rfl
  have hMapped (p : Prop) [Decidable p] (e : ExteriorRows A B → ℤ) :
      AddMonoidAlgebra.mapDomainRingHom (MvPolynomial σ ℚ)
          (exteriorInsert (ExteriorRows A B → ℤ) t)
          (if p then 1 - exponentMonomial e else 1) =
        (if p then 1 - exponentMonomial (exteriorInsert (ExteriorRows A B → ℤ) t e) else 1) := by
    by_cases hp : p
    · simp only [ite_eq_left hp, map_sub, map_one, hExt]
    · simp only [ite_eq_right hp, map_one]
  have hCrossIn (a : Fin t) (u : Fin A.length) :
      v (.inl (.inl u)) - v (.inl (.inr a)) = (TopVertex A B u, -Pi.single a 1) := by
    change (TopVertex A B u, 0) - (0, Pi.single a 1) = _
    simp [Prod.mk_sub_mk]
  have hCrossOut (a : Fin t) (b : Fin B.length) :
      v (.inl (.inr a)) - v (.inr b) = (-BottomVertex A B b, Pi.single a 1) := by
    change (0, Pi.single a 1) - (BottomVertex A B b, 0) = _
    simp [Prod.mk_sub_mk]
  have hBlock (a a' : Fin t) :
      v (.inl (.inr a)) - v (.inl (.inr a')) = (0, Pi.single a 1 - Pi.single a' 1) := by
    change (0, Pi.single a 1) - (0, Pi.single a' 1) = _
    simp [Prod.mk_sub_mk]
  have hTop (u u' : Fin A.length) :
      v (.inl (.inl u)) - v (.inl (.inl u')) =
        exteriorInsert _ t (TopVertex A B u - TopVertex A B u') :=
    (map_sub (exteriorInsert (ExteriorRows A B → ℤ) t) _ _).symm
  have hBottom (b b' : Fin B.length) :
      v (.inr b) - v (.inr b') =
        exteriorInsert _ t (BottomVertex A B b - BottomVertex A B b') :=
    (map_sub (exteriorInsert (ExteriorRows A B → ℤ) t) _ _).symm
  have hOutgoing (a : Fin t) :
      (∏ b : Fin B.length, if b.val < a.val then
        (1 - exponentMonomial (R := MvPolynomial σ ℚ) (-BottomVertex A B b, Pi.single a 1))
        else 1) = ∏ j ∈ Finset.range a.val,
          (1 - optionalMonomial ((bottomShift A B j).map
            fun e => (e, (Pi.single a 1 : Fin t → ℤ)))) := by
    let F (j : ℕ) : AddMonoidAlgebra (MvPolynomial σ ℚ)
        ((ExteriorRows A B → ℤ) × (Fin t → ℤ)) :=
      1 - optionalMonomial ((bottomShift A B j).map fun e => (e, Pi.single a 1))
    have hm (b : Fin B.length) :
        (1 - exponentMonomial (R := MvPolynomial σ ℚ) (-BottomVertex A B b, Pi.single a 1)) =
          F b.val := by simp [F, bottomShift, b.isLt, optionalMonomial]
    simp_rw [hm]
    rw [prod_two_ranges_swap]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : j < B.length <;> simp [F, hj, bottomShift, optionalMonomial]
  simp only [rootFactors, Fintype.prod_sum_type, hAA, hBB, hAM, hMB, hMM, hAB, hMA, hBA, hBM,
    ite_false, Finset.prod_const_one, mul_one, one_mul, Finset.prod_mul_distrib,
    hCrossIn, hCrossOut, hBlock, hTop, hBottom]
  unfold outsideInternalProduct rootFactors jointCrossProduct blockRootProduct
  simp only [map_mul, map_prod, hMapped, incomingRows, Finset.prod_filter,
    upperPairs, Fintype.prod_prod_type, Finset.prod_mul_distrib]
  simp_rw [← hOutgoing]
  have hc :
      (∏ u : Fin A.length, ∏ a : Fin t, if (a.val : ℤ) < crossThreshold k A u then
        1 - exponentMonomial (R := MvPolynomial σ ℚ) (TopVertex A B u, -(Pi.single a 1 : Fin t → ℤ)) else 1) =
      ∏ a : Fin t, ∏ u : Fin A.length, if (a.val : ℤ) < crossThreshold k A u then
        1 - exponentMonomial (R := MvPolynomial σ ℚ) (TopVertex A B u, -(Pi.single a 1 : Fin t → ℤ)) else 1 :=
    Finset.prod_comm
  rw [hc]
  let e := exteriorInsert (ExteriorRows A B → ℤ) t
  let R := MvPolynomial σ ℚ
  generalize (∏ u : Fin A.length, ∏ u' : Fin A.length, if rowEdge k A u u' then
    (1 - exponentMonomial (R := R) (e (TopVertex A B u - TopVertex A B u'))) else 1) = P
  generalize (∏ b : Fin B.length, ∏ b' : Fin B.length, if rowEdge k B b b' then
    (1 - exponentMonomial (R := R) (e (BottomVertex A B b - BottomVertex A B b'))) else 1) = Q
  generalize (∏ a : Fin t, ∏ u : Fin A.length, if (a.val : ℤ) < crossThreshold k A u then
    (1 - exponentMonomial (R := R) (TopVertex A B u, -(Pi.single a 1 : Fin t → ℤ))) else 1) = X
  generalize (∏ a : Fin t, ∏ b : Fin B.length, if b.val < a.val then
    (1 - exponentMonomial (R := R) (-BottomVertex A B b, (Pi.single a 1 : Fin t → ℤ))) else 1) = Y
  generalize (∏ a : Fin t, ∏ a' : Fin t, if a < a' then
    (1 - exponentMonomial (R := R) ((0 : ExteriorRows A B → ℤ),
      (Pi.single a 1 - Pi.single a' 1 : Fin t → ℤ))) else 1) = Z
  ac_rfl


private theorem raisingPolynomialRows_insert_rectangle (k w t : ℕ) (A B : List ℕ)
    (hA : ∀ p ∈ A, w ≤ p) (hSorted : A.SortedGE) (ht : w + t = k + 1) :
    raisingPolynomialRows σ k (A ++ List.replicate t w ++ B) =
      raisingPolynomialRows σ k (A ++ B) *
        (Matrix.of fun a b : Fin t => completeAt σ ((w : ℤ) + b.val - a.val)).det := by
  classical
  let F : (Fin (A ++ B).length → ℤ) →+ (ExteriorRows A B → ℤ) :=
    { toFun := fun δ a => δ (appendRowEquiv A B a)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hBasis (a : ExteriorRows A B) : F (Pi.single (appendRowEquiv A B a) 1) = Pi.single a 1 := by
    funext b
    have h := (appendRowEquiv A B).injective.eq_iff (a := b) (b := a)
    simp only [F, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.single_apply, h]
  have hOldEval (δ : Fin (A ++ B).length → ℤ) :
      outsideEval σ A B (F δ) =
        ∏ a : Fin (A ++ B).length, completeAt σ (((A ++ B).get a : ℤ) + δ a) := by
    rw [← (appendRowEquiv A B).prod_comp]
    apply Finset.prod_congr rfl
    intro a _
    cases a with
    | inl a =>
      change completeAt σ ((A.get a : ℤ) + δ (leftRow A B a)) =
        completeAt σ (((A ++ B).get (leftRow A B a) : ℤ) + δ (leftRow A B a))
      rw [get_leftRow]
    | inr b =>
      change completeAt σ ((B.get b : ℤ) + δ (rightRow A B b)) =
        completeAt σ (((A ++ B).get (rightRow A B b) : ℤ) + δ (rightRow A B b))
      rw [get_rightRow]
  have hOld := raisingPolynomialRows_eq_exteriorEval σ k (A ++ B) (appendRowEquiv A B)
    F (fun a => Pi.single a 1) (outsideEval σ A B) hBasis hOldEval
  have hNew := raisingPolynomialRows_eq_exteriorEval σ k (A ++ List.replicate t w ++ B)
    (rectangleRowsEquiv A B t w) (rectangleShift A B t w) (rectangleVertex A B t)
    (jointEval (outsideEval σ A B) (completeAt σ) w)
    (rectangleShift_single A B t w) (rectangleEval_eq σ A B w t)
  rw [hNew]
  have hGraph := newRectangleProducts σ k w t A B hA ht
  change rootFactors _ _ = _ at hGraph
  rw [hGraph, eval_exterior_mul_jointRectangle _
    (TopVertex A B) (bottomShift A B) (card_incomingRows_lt k w t hSorted hA ht)]
  rw [← oldRectangleProducts σ k w t A B hA ht, ← hOld]

theorem sourcePolynomial_add_rectangle (m : Multiplicities k) (i : Fin k) :
    sourcePolynomial σ (fun j => m j + rectangle i j) =
      sourcePolynomial σ m * rectangleSchur σ i := by
  let w := i.val + 1
  let t := k - i.val
  let A := (rows m).filter fun p => decide (w ≤ p)
  let B := (rows m).filter fun p => decide (p < w)
  have hA (p : ℕ) (hp : p ∈ A) : w ≤ p := of_decide_eq_true (List.mem_filter.mp hp).2
  have ht : w + t = k + 1 := by
    have := i.isLt
    dsimp [w, t]
    omega
  have hSorted : A.SortedGE := List.Pairwise.sortedGE ((rows_sortedGE m).pairwise.filter _)
  have ho : rows m = A ++ B := rows_split_at_width m w
  have hn : rows (fun j => m j + rectangle i j) = A ++ List.replicate t w ++ B :=
    rows_add_rectangle_split m i
  unfold sourcePolynomial rectangleSchur
  rw [ho, hn, raisingPolynomialRows_insert_rectangle σ k w t A B hA hSorted ht]
  have hDet :
      (Matrix.of fun a b : Fin t => completeAt σ ((w : ℤ) + b.val - a.val)).det =
        (Matrix.of fun a b : Fin t => completeAt σ ((i.val : ℤ) + 1 + a.val - b.val)).det := by
    rw [← Matrix.det_transpose (Matrix.of fun a b : Fin t =>
      completeAt σ ((w : ℤ) + b.val - a.val))]
    congr 1
  rw [hDet]


theorem sourcePolynomial_hasValue (m : Multiplicities k) :
    HasValue (sourcePolynomial σ m) (degree m) (sourceCoefficient m) := by
  classical
  intro S
  unfold sourcePolynomial raisingPolynomialRows sourceCoefficient
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
  rw [Finset.mul_sum]
  have hsum : (if S.card = degree m then
      ∑ U ∈ (raisingPairs k (rows m)).powerset, (degree m).factorial *
        ((-1 : ℚ) ^ U.card * ∏ a, reciprocalFactorial (shiftedRow U a)) else 0) =
      ∑ U ∈ (raisingPairs k (rows m)).powerset, if S.card = degree m then
        (degree m).factorial * ((-1 : ℚ) ^ U.card * ∏ a, reciprocalFactorial (shiftedRow U a))
        else 0 := by split <;> simp_all
  simp only [shiftedRow] at hsum
  rw [hsum]
  refine Finset.sum_congr rfl fun U _ => ?_
  let z := shiftedRow (l := rows m) U
  have hprod := HasValue.prod Finset.univ (fun a => completeAt σ (z a)) (fun a => (z a).toNat)
    (fun a => reciprocalFactorial (z a)) (fun a => completeAt_hasValue σ (z a))
  change ((-1 : ℚ) ^ U.card) * (∏ a, completeAt σ (z a)).coeff (squarefree S) =
    if S.card = degree m then (degree m).factorial * ((-1 : ℚ) ^ U.card * ∏ a, reciprocalFactorial (z a))
      else 0
  rw [hprod S]
  by_cases h : ∀ a, 0 ≤ z a
  · have hdegree : (∑ a, (z a).toNat) = degree m := by
      apply Int.ofNat_inj.mp
      rw [Nat.cast_sum]
      simp only [Int.toNat_of_nonneg (h _)]
      rw [sum_shiftedRow, rows_sum]
    simp only [hdegree]
    split <;> simp [mul_left_comm]
  · push Not at h
    obtain ⟨a, ha⟩ := h
    have he : (∏ a, reciprocalFactorial (z a)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ a)
        (by simp [Omega.RaisingOperatorDeterminant.reciprocalFactorial, ha])
    simp [he]

private theorem degree_add_rectangle (m : Multiplicities k) (i : Fin k) :
    degree (fun j => m j + rectangle i j) = degree m + degree (rectangle i) := by
  simp only [degree, Nat.mul_add, Finset.sum_add_distrib]

theorem rectangleProduct_of_polynomial (m : Multiplicities k) (i : Fin k)
    (h : let σ := Fin (degree m + degree (rectangle i))
         sourcePolynomial σ (fun j => m j + rectangle i j) =
           sourcePolynomial σ m * sourcePolynomial σ (rectangle i)) :
    sourceCoefficient (fun j => m j + rectangle i j) =
      sourceCoefficient m * sourceCoefficient (rectangle i) := by
  let n := degree m + degree (rectangle i)
  let S : Finset (Fin n) := Finset.univ
  have hS : S.card = n := by simp [S]
  have left := sourcePolynomial_hasValue (Fin n) (fun j => m j + rectangle i j) S
  have right := ((sourcePolynomial_hasValue (Fin n) m).mul
    (sourcePolynomial_hasValue (Fin n) (rectangle i))) S
  change sourcePolynomial (Fin n) _ = _ at h
  rw [h, right, degree_add_rectangle, hS, ite_eq_left rfl, ite_eq_left rfl] at left
  have hn : ((n.factorial : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  exact mul_left_cancel₀ hn left.symm

end D5.S3.Combinatorics.Partitions.KPlancherelComplement
