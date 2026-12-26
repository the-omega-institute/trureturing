import D5.S3.Combinatorics.Polycubes.FiveRowEqualityEndpoint
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! The exceptional face reads its original-grid threshold. -/

namespace Reg.D5.S3.Combinatorics.Polycubes.FiveRowEqualityEndpoint

open Finset
open _root_.D5.S3.Combinatorics.Polycubes.FiveRowEqualityEndpoint
open _root_.D5.S3.Combinatorics.Polycubes.FiveRowEqualityCorner (bias rowPattern)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev gapSignature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℤ) (fun _ => ℝ)

private def actualGrid : Realization gapSignature :=
  realize gapSignature (fun _ _ n => (n : ℝ)) (fun e => nomatch e)

private def shiftedGrid : Realization gapSignature :=
  realize gapSignature (fun _ _ n => (n : ℝ) + 1) (fun e => nomatch e)

private abbrev gapArena : Arena where
  signature := gapSignature
  Law T := ∀ {ι : Type*} [Fintype ι] {m : ℕ}
    (axes : Fin 4 ⊕ Fin m ≃ ι) (l u : ι → ℤ) (vertex : ι → ℝ) (t : ℝ)
    (a : Fin 5 → ι → ℤ) (c : Fin 5 → ℤ) (columns : Fin m → Fin 5 → Bool)
    (grid originalOffset : ℤ)
    (_ : ∀ i, (l i : ℝ) ≤ vertex i ∧ vertex i ≤ (u i : ℝ))
    (_ : ∀ i, (⌊vertex (axes (Sum.inl i))⌋ : ℝ) < vertex (axes (Sum.inl i)))
    (_ : ∀ i, ¬ (⌊vertex (axes (Sum.inr i))⌋ : ℝ) < vertex (axes (Sum.inr i)))
    (_ : ∀ i, vertex (axes (Sum.inr i)) = (l (axes (Sum.inr i)) : ℝ) ∨
      vertex (axes (Sum.inr i)) = (u (axes (Sum.inr i)) : ℝ))
    (_ : ∀ i, l (axes (Sum.inr i)) < u (axes (Sum.inr i)))
    (_ : ∀ i, nearestDistance (vertex (axes (Sum.inl i))) = fractionalPoint i)
    (_ : ∀ j i, a j (axes (Sum.inl i)) *
      boxDirection (l (axes (Sum.inl i))) (vertex (axes (Sum.inl i))) = basisCoeff j i)
    (_ : ∀ j i, a j (axes (Sum.inr i)) *
      boxDirection (l (axes (Sum.inr i))) (vertex (axes (Sum.inr i))) = column (columns i) j)
    (_ : ∀ j, (c j : ℝ) + ∑ i, (a j i : ℝ) * vertex i = t)
    (_ : ∀ w : ι → ℝ, (∀ i, (l i : ℝ) ≤ w i ∧ w i ≤ (u i : ℝ)) →
      ∃ j, (c j : ℝ) + ∑ i, (a j i : ℝ) * w i ≤ t)
    (_ : ∀ p : ℤ, p ≤ grid ↔ ∃ w : ι → ℤ, (∀ i, l i ≤ w i ∧ w i ≤ u i) ∧
      ∀ j, p ≤ originalOffset + 2 * (c j + ∑ i, a j i * w i)),
    (originalOffset : ℝ) + 2 * t - T.readout () () grid = 7 / 3

private def plainAxes : Fin 4 ⊕ Fin 0 ≃ Fin 4 where
  toFun := Sum.elim id Fin.elim0
  invFun := Sum.inl
  left_inv x := by cases x with | inl i => rfl | inr i => exact i.elim0
  right_inv _ := rfl

private def rowAtCorner (j : Fin 5) (b : Fin 4 → Bool) : ℤ :=
  bias j + ∑ i, basisCoeff j i * (if b i then 1 else 0)

private theorem corner_has_low_row : ∀ b : Fin 4 → Bool, ∃ j, rowAtCorner j b ≤ -1 := by
  decide

private theorem vertexBox (i : Fin 4) :
    (0 : ℝ) ≤ fractionalPoint i ∧ fractionalPoint i ≤ 1 := by
  fin_cases i <;> norm_num [fractionalPoint]

private theorem grid_exact (s : ℤ) :
    s ≤ -2 ↔ ∃ w : Fin 4 → ℤ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) ∧
      ∀ j : Fin 5, s ≤ 0 + 2 * (bias j + ∑ i, basisCoeff j i * w i) := by
  constructor
  · intro hs
    refine ⟨fun _ => 0, by simp, fun j => ?_⟩
    have hb : -1 ≤ bias j := by fin_cases j <;> decide
    simp only [mul_zero, sum_const_zero, add_zero]
    omega
  · rintro ⟨w, hw, hrow⟩
    let b (i : Fin 4) := decide (w i = 1)
    have hp (i : Fin 4) : (if b i then 1 else 0) = w i := by
      have hi := hw i
      by_cases hi' : w i = 1 <;> simp [b, hi'] <;> omega
    obtain ⟨j, hj⟩ := corner_has_low_row b
    simp only [rowAtCorner, hp] at hj
    have hs := hrow j
    omega

private theorem shifted_grid_rejected : ¬ gapArena.Law shiftedGrid := by
  intro h
  let axes : Fin 4 ⊕ Fin 0 ≃ ULift (Fin 4) := plainAxes.trans Equiv.ulift.symm
  let a (j : Fin 5) (i : ULift (Fin 4)) := basisCoeff j i.down
  have hw : ∀ i : ULift (Fin 4),
      ((0 : ℤ) : ℝ) ≤ fractionalPoint i.down ∧ fractionalPoint i.down ≤ ((1 : ℤ) : ℝ) := by
    intro i
    simpa only [Int.cast_zero, Int.cast_one] using vertexBox i.down
  have hFrac : ∀ i : Fin 4, (⌊fractionalPoint (axes (Sum.inl i)).down⌋ : ℝ) <
      fractionalPoint (axes (Sum.inl i)).down := by
    intro i
    change (⌊fractionalPoint i⌋ : ℝ) < fractionalPoint i
    fin_cases i <;> norm_num [fractionalPoint]
  have hPart : ∀ i : Fin 4, nearestDistance (fractionalPoint (axes (Sum.inl i)).down) =
      fractionalPoint i := by
    intro i
    change nearestDistance (fractionalPoint i) = fractionalPoint i
    fin_cases i <;> norm_num [fractionalPoint, nearestDistance, Int.fract]
  have hRows : ∀ j i, a j (axes (Sum.inl i)) *
      boxDirection 0 (fractionalPoint (axes (Sum.inl i)).down) = basisCoeff j i := by
    intro j i
    change basisCoeff j i * boxDirection 0 (fractionalPoint i) = basisCoeff j i
    have hd : boxDirection 0 (fractionalPoint i) = 1 := by
      have hf : (⌊fractionalPoint i⌋ : ℝ) < fractionalPoint i := hFrac i
      rw [boxDirection, if_pos hf]
      fin_cases i <;> norm_num [fractionalPoint, directionToFraction, nearUpper, Int.fract]
    simp [hd]
  have hTight (j : Fin 5) : (bias j : ℝ) +
      ∑ i : ULift (Fin 4), (a j i : ℝ) * fractionalPoint i.down = 1 / 6 := by
    rw [← Equiv.sum_comp Equiv.ulift.symm]
    fin_cases j <;>
      norm_num [a, Fin.sum_univ_four, basisCoeff, rowPattern, fractionalPoint, bias]
  have hOpt (w : ULift (Fin 4) → ℝ) :
      ∃ j, (bias j : ℝ) + ∑ i, (a j i : ℝ) * w i ≤ (1 : ℝ) / 6 := by
    by_contra! hrows
    have h0 := hrows 0
    have h1 := hrows 1
    have h2 := hrows 2
    have h3 := hrows 3
    have h4 := hrows 4
    rw [← Equiv.sum_comp Equiv.ulift.symm] at h0 h1 h2 h3 h4
    simp only [Equiv.ulift_symm_apply, a, Fin.sum_univ_four] at h0 h1 h2 h3 h4
    norm_num [basisCoeff, rowPattern, bias] at h0 h1 h2 h3 h4
    linarith only [h0, h1, h2, h3, h4]
  have hGrid (s : ℤ) : s ≤ -2 ↔ ∃ w : ULift (Fin 4) → ℤ,
      (∀ i, 0 ≤ w i ∧ w i ≤ 1) ∧ ∀ j, s ≤ 0 + 2 * (bias j + ∑ i, a j i * w i) := by
    rw [grid_exact]
    constructor
    · rintro ⟨w, hw', hrow⟩
      refine ⟨fun i => w i.down, fun i => hw' i.down, fun j => ?_⟩
      rw [← Equiv.sum_comp Equiv.ulift.symm]
      exact hrow j
    · rintro ⟨w, hw', hrow⟩
      refine ⟨fun i => w (ULift.up i), fun i => hw' (ULift.up i), fun j => ?_⟩
      have hh := hrow j
      rw [← Equiv.sum_comp Equiv.ulift.symm] at hh
      exact hh
  have absurd := h axes (fun _ => 0) (fun _ => 1) (fun i => fractionalPoint i.down) (1 / 6)
    a bias (fun i => i.elim0) (-2) 0 hw hFrac (fun i => i.elim0) (fun i => i.elim0)
    (fun i => i.elim0) hPart hRows (fun _ i => i.elim0) hTight (fun w _ => hOpt w) hGrid
  norm_num [shiftedGrid, gapSignature, realize] at absurd

def gapFamily : Registration gapArena (type_of% @recognized_face_has_sharp_gap) where
  actual := actualGrid
  bridge := Iff.rfl
  variation := ⟨@recognized_face_has_sharp_gap, shiftedGrid, shifted_grid_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ shifted_grid_rejected
  dependence := fun _ => ⟨(), 0, 1, by simp [actualGrid, gapSignature, realize]⟩

def gapRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@recognized_face_has_sharp_gap) (Realization gapSignature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Polycubes.FiveRowEqualityEndpoint.recognized_face_has_sharp_gap.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.FiveRowEqualityEndpoint.gapFamily
  realizationSource := none
  generated := false
  arena := .source ⟨gapArena⟩
  objectArena := .source ⟨gapArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source gapArena ⟨gapFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize gapSignature (fun _ _ n => (n : ℝ)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.FiveRowEqualityEndpoint
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Polycubes.FiveRowEqualityEndpoint
