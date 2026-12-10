/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATHallPaddedRectangles
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATHallPaddedRectangles
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A boundary rectangle in the doubled matrix consists of the surviving original vertices and exactly one more auxiliary vertex than the number deleted. A blocked auxiliary vertex kills its product; all free auxiliary vertices contribute units. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATHallSieveInterpolation

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATHallPaddedRectangles
set_option autoImplicit false

open Finset Equiv Polynomial KleinOctantSATBalancedCellPacking KleinOctantSATHallRectangles
open KleinOctantSATHallEdgeSieve
variable {n : ℕ}

abbrev Mask (n : ℕ) := Finset (Vert n)
def number : Vert n ≃ Fin (n+n) := finSumFinEquiv
def rows (D U : Mask n) := Dᶜ.toLeft.disjSum U.toLeft
def cols (D U : Mask n) := Dᶜ.toRight.disjSum U.toRight

def pack : Mask n × Mask n ≃ Rect (n+n) where
  toFun p := ((number.finsetCongr (rows p.1 p.2)),number.finsetCongr (cols p.1 p.2))
  invFun r :=
    let a := number.finsetCongr.symm r.1
    let b := number.finsetCongr.symm r.2
    ((a.toLeft.disjSum b.toLeft)ᶜ,a.toRight.disjSum b.toRight)
  left_inv := by
    rintro ⟨D,U⟩
    simp only [symm_apply_apply,rows,cols,toLeft_disjSum,toRight_disjSum,toLeft_disjSum_toRight,compl_compl]
  right_inv := by rintro ⟨S,T⟩; simp [rows,cols,toLeft_disjSum_toRight]

theorem boundary (D U : Mask n) : Boundary (pack (D,U)) ↔ U.card=D.card+1 := by
  change (number.finsetCongr (rows D U)).card+(number.finsetCongr (cols D U)).card=n+n+1 ↔ _
  simp only [finsetCongr_apply,card_map,rows,cols,card_disjSum]
  have old := @card_toLeft_add_card_toRight _ _ Dᶜ
  have new := @card_toLeft_add_card_toRight _ _ U
  have bound := D.card_le_univ
  simp [card_compl,Vert] at old bound
  omega

def core (A : Board n) (z : ℚ) : Vert n → Vert n → ℚ
  | .inl i,.inl j => 1+A i j*z
  | _,_ => 1

def allowedRow (F : Mask n) : Vert n → Prop
  | .inl _ => True
  | .inr i => Sum.inl i∈F

def allowedCol (F : Mask n) : Vert n → Prop
  | .inl _ => True
  | .inr j => Sum.inr j∈F

open scoped Classical in
noncomputable def entry (A : Board n) (z : ℚ) (F : Mask n) (p : Cell (n+n)) : ℚ :=
  let i := number.symm p.1
  let j := number.symm p.2
  if allowedRow F i ∧ allowedCol F j then 1-core A z i j else 1

private theorem block (A : Board n) (z : ℚ) (D U : Mask n) :
    (∏ i ∈ rows D U,∏ j ∈ cols D U,core A z i j)=(maskProduct A D).eval z := by
  have kept : survives D=Dᶜ.toLeft ×ˢ Dᶜ.toRight := by ext ⟨i,j⟩; simp [survives]
  simp [rows,cols,prod_disjSum,core,maskProduct,eval_prod,kept,Finset.prod_product]

theorem factor (A : Board n) (z : ℚ) (F D U : Mask n) (b : Boundary (pack (D,U))) :
    (∏ p ∈ KleinOctantSATHallThreshold.cells (pack (D,U)),(1-entry A z F p)) =
      if U⊆F then (maskProduct A D).eval z else 0 := by
  classical
  change (∏ p ∈ (number.finsetCongr (rows D U)) ×ˢ (number.finsetCongr (cols D U)),_) = _
  simp only [finsetCongr_apply,Finset.prod_product,Finset.prod_map]
  let w (i j : Vert n) := if allowedRow F i ∧ allowedCol F j then core A z i j else 0
  change (∏ i ∈ rows D U,∏ j ∈ cols D U,(1-entry A z F (number i,number j)))=_
  have single (i j : Vert n) : 1-entry A z F (number i,number j)=w i j := by
    by_cases h : allowedRow F i ∧ allowedCol F j <;> simp [entry,w,h]
  simp_rw [single]
  by_cases sub : U⊆F
  · rw [ite_eq_left sub,←block A z D U]
    apply prod_congr rfl
    intro i hi
    apply prod_congr rfl
    intro j hj
    apply ite_eq_left
    constructor
    · cases i with
      | inl i => trivial
      | inr i => exact sub (by simpa [rows] using hi)
    · cases j with
      | inl j => trivial
      | inr j => exact sub (by simpa [cols] using hj)
  · rw [ite_eq_right sub]
    have size : (rows D U).card+(cols D U).card=n+n+1 := by
      simpa [Boundary,pack,finsetCongr_apply] using b
    have rle := (rows D U).card_le_univ
    have cle := (cols D U).card_le_univ
    simp at rle cle
    obtain ⟨v,hv,out⟩ := not_subset.mp sub
    cases v with
    | inl i =>
      obtain ⟨j,hj⟩ := card_pos.mp (show 0<(cols D U).card by omega)
      apply prod_eq_zero (show Sum.inr i∈rows D U by simpa [rows] using hv)
      exact prod_eq_zero hj (by simp [w,allowedRow,out])
    | inr j =>
      obtain ⟨i,hi⟩ := card_pos.mp (show 0<(rows D U).card by omega)
      apply prod_eq_zero hi
      exact prod_eq_zero (show Sum.inr j∈cols D U by simpa [cols] using hv) (by simp [w,allowedCol,out])


end D5.S3.Geometry.AngularReadouts.KleinOctantSATHallPaddedRectangles
