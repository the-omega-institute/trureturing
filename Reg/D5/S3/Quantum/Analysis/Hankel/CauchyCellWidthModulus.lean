import D5.S3.Quantum.Analysis.Hankel.CauchyCellWidthModulus
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

namespace Reg.D5.S3.Quantum.Analysis.Hankel.CauchyCellWidthModulus

open LeanInformationAudit MeasureTheory Set
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Analysis.Hankel.CauchyCell

noncomputable section

private abbrev signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {a B : ℝ}, 0 < a → a < B →
    ∃ p ∈ Icc a B ×ˢ Icc a B,
      let m := phaseTriangleGap p.1 p.2
      IsMinOn (fun z : ℝ × ℝ => phaseTriangleGap z.1 z.2) (Icc a B ×ˢ Icc a B) p ∧ 0 < m ∧
        (∀ x ∈ Icc a B, ∀ y ∈ Icc a B, x < y →
          m / B * (y - x) ≤ profile x - profile y ∧
            profile x - profile y ≤ 4 * Real.exp (-1) / R.readout () () a * (y - x)) ∧
        AbsolutelyContinuousOnInterval profile a B ∧
        ∀ᵐ x ∂volume.restrict (Ioo a B),
          m / B ≤ -deriv profile x ∧ -deriv profile x ≤ 4 * Real.exp (-1) / R.readout () () a

private def actual : Realization signature :=
  realize signature (fun _ _ b => b) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have h12 : (1 : ℝ) < 2 := by norm_num
  obtain ⟨p, hp, hmin, hm, hsec, hac, hderiv⟩ := h (a := 1) (B := 2) one_pos h12
  have upper := (hsec 1 ⟨le_rfl,h12.le⟩ 2 ⟨h12.le,le_rfl⟩ h12).2
  change profile 1 - profile 2 ≤ 4 * Real.exp (-1) / 0 * (2 - 1) at upper
  rw [div_zero, zero_mul] at upper
  have strict := profile_strictAntiOn (show (1 : ℝ) ∈ Ioi 0 by norm_num)
    (show (2 : ℝ) ∈ Ioi 0 by norm_num) h12
  linarith

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  exact ⟨(), 1, 2, by change (1 : ℝ) ≠ 2; norm_num⟩

def source : Registration arena (type_of% (@profile_quantitative)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨profile_quantitative, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@profile_quantitative) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Analysis.Hankel.CauchyCell.profile_quantitative.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.Hankel.CauchyCellWidthModulus.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.Hankel.CauchyCellWidthModulus
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "arg", "body", "arg", "arg",
        "fn", "arg", "body", "body", "body", "body", "body", "arg", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }, {
      path := #["body", "body", "body", "body", "arg", "body", "arg", "body", "arg", "arg",
        "arg", "arg", "fn", "arg", "body", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Analysis.Hankel.CauchyCellWidthModulus
