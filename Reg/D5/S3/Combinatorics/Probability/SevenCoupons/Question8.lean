import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Combinatorics.Probability.SevenCoupons.Question8

/-! Registration of the ordered success probability in the upper-bound clause. -/

namespace Reg.D5.S3.Combinatorics.Probability.SevenCoupons.Question8

open _root_.D5.S3.ConceptDynamics.InformationEscape
open LeanInformationAudit ZderzhikovSupport

abbrev signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => Triple → ℝ) (fun _ => ℝ)

noncomputable def actual : DependentFamily.Realization signature :=
  DependentFamily.realize signature (fun _ _ => probability) (fun e => nomatch e)

private noncomputable def inflated : DependentFamily.Realization signature :=
  DependentFamily.realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private def law (R : DependentFamily.Realization signature) : Prop :=
  ∃ x ∈ stdSimplex ℝ Triple, probability x = 1 / 3 ∧
    ∀ y ∈ stdSimplex ℝ Triple, R.readout () () y ≤ probability x

def arena : DependentFamily.Arena where
  signature := signature
  Law := law

abbrev sourceScope := type_of% (@seven_coupon_three_draw_maximum)

private theorem inflated_fails : ¬ law inflated := by
  rintro ⟨x, hx, hprob, hbound⟩
  have h := hbound x hx
  change (1 : ℝ) ≤ probability x at h
  rw [hprob] at h
  norm_num at h

set_option maxHeartbeats 1000000 in
noncomputable def family : DependentFamily.Registration arena sourceScope where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨seven_coupon_three_draw_maximum, inflated, inflated_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity law actual inflated inflated_fails
  dependence := by
    intro i
    cases i
    obtain ⟨x, _, hx, _⟩ := seven_coupon_three_draw_maximum
    refine ⟨(), x, (fun _ => 0), ?_⟩
    change probability x ≠ probability 0
    rw [hx]
    norm_num [probability, Pi.zero_apply]

noncomputable def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@seven_coupon_three_draw_maximum) (DependentFamily.Realization signature) Unit Unit where
  unitName := `ZderzhikovSupport.seven_coupon_three_draw_maximum.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Probability.SevenCoupons.Question8.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (DependentFamily.realize signature (fun _ _ => probability) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Probability.SevenCoupons.Question8
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "body", "arg", "arg", "body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

namespace Equality

private def equalityLaw (R : DependentFamily.Realization signature) : Prop :=
  ∀ {x : Triple → ℝ}, x ∈ stdSimplex ℝ Triple →
    (R.readout () () x = 1 / 3 ↔ ∃ A, StarLaw x A)

def arena : DependentFamily.Arena where
  signature := signature
  Law := equalityLaw

abbrev sourceScope := type_of% (@seven_coupon_probability_eq_third_iff_starLaw)

private theorem inflated_fails : ¬ equalityLaw inflated := by
  intro h
  obtain ⟨x, hx, hv, _⟩ := seven_coupon_three_draw_maximum
  have hstar := (seven_coupon_probability_eq_third_iff_starLaw hx).mp hv
  have hv' := (h hx).mpr hstar
  change (1 : ℝ) = 1 / 3 at hv'
  norm_num at hv'

noncomputable def family : DependentFamily.Registration arena sourceScope where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨fun hx => seven_coupon_probability_eq_third_iff_starLaw hx, inflated, inflated_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity equalityLaw actual inflated inflated_fails
  dependence := by
    intro i
    cases i
    obtain ⟨x, _, hx, _⟩ := seven_coupon_three_draw_maximum
    refine ⟨(), x, (fun _ => 0), ?_⟩
    change probability x ≠ probability 0
    rw [hx]
    norm_num [probability, Pi.zero_apply]

noncomputable def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@seven_coupon_probability_eq_third_iff_starLaw) (DependentFamily.Realization signature) Unit Unit where
  unitName := `ZderzhikovSupport.seven_coupon_probability_eq_third_iff_starLaw.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Probability.SevenCoupons.Question8.Equality.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (DependentFamily.realize signature (fun _ _ => probability) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Probability.SevenCoupons.Question8
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Equality

end Reg.D5.S3.Combinatorics.Probability.SevenCoupons.Question8
