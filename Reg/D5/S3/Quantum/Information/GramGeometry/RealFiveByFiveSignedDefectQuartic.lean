import D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveSignedDefectQuartic
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Typed registration of the selected four-plane Gram determinant. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix LeanInformationAudit
open scoped BigOperators Matrix
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveSignedDefectQuartic
  (selectedGramDefect signedMomentSlack pointwise_defect_quartic)

namespace Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveSignedDefectQuartic

noncomputable section

private abbrev M5 := Matrix (Fin 5) (Fin 5) ℝ
private abbrev Frame := Matrix (Fin 5) (Fin 4) ℝ
private abbrev Vec := Fin 4 → ℝ
private abbrev Coordinates := Σ _ : M5, Σ _ : M5, Σ _ : M5, Frame

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Coordinates (fun _ => Vec) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ p z => selectedGramDefect p.1 p.2.1 p.2.2.1 p.2.2.2 z)
    (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ (P H K : M5) (_ : Pᵀ = P) (_ : Hᵀ = H) (_ : Kᵀ = -K)
    (_ : ∀ x y : Fin 5 → ℝ,
      (x ⬝ᵥ (P *ᵥ y)) ^ 2 + (x ⬝ᵥ ((H + K) *ᵥ y)) ^ 2 ≤
        (x ⬝ᵥ x) * (y ⬝ᵥ y))
    (V : Frame) (_ : Vᵀ * V = 1) (z : Vec),
    let d := r.readout () ⟨P, H, K, V⟩ z
    0 ≤ d ∧ d ≤ 5 * signedMomentSlack P H K (V * Vᵀ) *
      ((V *ᵥ z) ⬝ᵥ (V *ᵥ z)) ^ 2 / 12

private def coordinateFrame : Frame :=
  !![1, 0, 0, 0;
     0, 1, 0, 0;
     0, 0, 1, 0;
     0, 0, 0, 1;
     0, 0, 0, 0]

private theorem coordinateFrame_iso : coordinateFrameᵀ * coordinateFrame = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [coordinateFrame, Matrix.mul_apply, Fin.sum_univ_five, Matrix.one_apply]

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hcap (x y : Fin 5 → ℝ) :
      (x ⬝ᵥ ((0 : M5) *ᵥ y)) ^ 2 + (x ⬝ᵥ (((0 : M5) + 0) *ᵥ y)) ^ 2 ≤
        (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
    simp only [add_zero, Matrix.zero_mulVec, dotProduct_zero, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))
      (Finset.sum_nonneg fun i _ => mul_self_nonneg (y i))
  have hz := (h 0 0 0 (by simp) (by simp) (by simp) hcap
    coordinateFrame coordinateFrame_iso 0).1
  norm_num [rejected, realize] at hz

private theorem state_dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨⟨0, 0, 0, coordinateFrame⟩, 0, ![1, 0, 0, 0], ?_⟩
  change selectedGramDefect 0 0 0 coordinateFrame 0 ≠
    selectedGramDefect 0 0 0 coordinateFrame ![1, 0, 0, 0]
  have haxis : coordinateFrame *ᵥ (![1, 0, 0, 0] : Vec) = ![1, 0, 0, 0, 0] := by
    ext i
    fin_cases i <;> norm_num [coordinateFrame, mulVec, dotProduct, Fin.sum_univ_four]
  simp only [selectedGramDefect, mulVec_zero, smul_zero, add_zero, zero_mulVec, dotProduct_zero,
    sub_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, haxis]
  norm_num [dotProduct, Fin.sum_univ_five]

private def source : Registration arena (type_of% @pointwise_defect_quartic) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@pointwise_defect_quartic, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := state_dependence

/-- The readout selects the determinant in the sole conclusion let. -/
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@pointwise_defect_quartic) (Realization signature) Unit Unit where
  unitName := .str ``pointwise_defect_quartic "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ p z => selectedGramDefect p.1 p.2.1 p.2.2.1 p.2.2.2 z) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveSignedDefectQuartic
    definition := none
    coordinates := #[0, 1, 2, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "value"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveSignedDefectQuartic
