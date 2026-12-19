import D5.S3.Weil.ZetaTail.InverseOrdinateSurvivalKernel
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Observe the sector time at the threshold coordinate in the survival kernel. -/

namespace Reg.D5.S3.Weil.ZetaTail.InverseOrdinateSurvivalKernel

open _root_.D5.S3.Weil.ZetaTail.InverseOrdinateSurvivalKernel
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _ : ℝ, Σ _ : ℝ, ℝ)
    (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ p y => sectorTime p.1 p.2.1 p.2.2 y) (fun e => nomatch e)

private def zeroSectorTime : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law O := ∀ {A a B G x y : ℝ},
    0 < a → 1 ≤ G → 0 ≤ x → x ≤ A → 0 ≤ y →
    |G^2 * max (1 - O.readout () ⟨a, B, G⟩ y / sectorTime a B G x) 0 -
      B^2 / 2 * max (x^2 - y^2) 0| ≤ B^4 * A^4 / (2 * G^2)

private theorem zeroSectorTime_rejected : ¬ arena.Law zeroSectorTime := by
  intro h
  have hbad := h (A := 1) (a := 1) (B := 0) (G := 1) (x := 1) (y := 1)
    zero_lt_one le_rfl zero_le_one le_rfl zero_le_one
  change |(1 : ℝ)^2 * max (1 - 0 / sectorTime 1 0 1 1) 0 -
    0^2 / 2 * max (1^2 - 1^2) 0| ≤ 0^4 * 1^4 / (2 * 1^2) at hbad
  norm_num at hbad

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨⟨1, 1, 1⟩, 0, 1, ?_⟩
  change sectorTime 1 1 1 0 ≠ sectorTime 1 1 1 1
  intro heq
  have hs : (Real.sqrt 2)^2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  norm_num [sectorTime] at heq
  rw [← heq] at hs
  norm_num at hs

def sourceRegistration :
    Registration arena (type_of% (@scaled_survivalKernel_sub_quadratic_bound)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@scaled_survivalKernel_sub_quadratic_bound, zeroSectorTime,
    zeroSectorTime_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual zeroSectorTime zeroSectorTime_rejected
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@scaled_survivalKernel_sub_quadratic_bound) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Weil.ZetaTail.InverseOrdinateSurvivalKernel.scaled_survivalKernel_sub_quadratic_bound.audit
  realizationName := `Reg.D5.S3.Weil.ZetaTail.InverseOrdinateSurvivalKernel.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature (fun _ p y => sectorTime p.1 p.2.1 p.2.2 y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.ZetaTail.InverseOrdinateSurvivalKernel
    definition := none
    coordinates := #[1, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "fn", "arg", "arg", "fn", "arg", "arg", "fn", "arg", "arg", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Weil.ZetaTail.InverseOrdinateSurvivalKernel
