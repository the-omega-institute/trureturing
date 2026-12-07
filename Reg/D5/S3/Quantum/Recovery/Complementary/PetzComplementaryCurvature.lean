import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Recovery.Complementary.PetzComplementaryCurvature
import Reg.Support.SingleDependentReadout

/-! Source-bound readout of the scalar BKM curvature bound. -/

namespace Reg.D5.S3.Quantum.Recovery.Complementary.PetzComplementaryCurvature

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Recovery.Complementary.PetzComplementaryCurvature
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)

noncomputable section

private abbrev scalarSignature : Signature :=
  signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

private def actual : Realization scalarSignature :=
  realize scalarSignature (fun _ _ x y => x ≤ y) (fun e => nomatch e)

private def rejected : Realization scalarSignature :=
  realize scalarSignature (fun _ _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := scalarSignature
  Law R := ∀ {a b : ℝ}, 0 < a → 0 < b →
    R.readout () () (bkmCoeff a b) (rldCoeff a b / 3 + 2 * sldCoeff a b / 3)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact h (a := 1) (b := 1) zero_lt_one zero_lt_one

private theorem dependence : ObservationalDependence scalarSignature actual := by
  intro role
  refine ⟨(), 0, 1, ?_⟩
  intro h
  have h₀ : (0 : ℝ) ≤ 0 := le_rfl
  have h₁ : (1 : ℝ) ≤ 0 := Eq.mp (congrFun h 0) h₀
  exact (not_le_of_gt zero_lt_one) h₁

def family : Registration arena (type_of% @bkm_le_rld_third_add_sld) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@bkm_le_rld_third_add_sld, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@bkm_le_rld_third_add_sld) (Realization scalarSignature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Recovery.Complementary.PetzComplementaryCurvature.bkm_le_rld_third_add_sld.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Recovery.Complementary.PetzComplementaryCurvature.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scalarSignature (fun _ _ x y => x ≤ y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.Complementary.PetzComplementaryCurvature
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Recovery.Complementary.PetzComplementaryCurvature
