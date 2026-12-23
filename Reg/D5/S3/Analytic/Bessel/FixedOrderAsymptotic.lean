import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.Bessel.FixedOrderAsymptotic
import Reg.Support.SingleDependentReadout

open Filter Real LeanInformationAudit
open scoped Topology
open _root_.D5.S3.Analytic.Bessel.FixedOrderAsymptotic
open _root_.D5.S3.Analytic.GammaGammaNBU.Result (besselK)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

namespace Reg.D5.S3.Analytic.Bessel.FixedOrderAsymptotic

noncomputable section

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℝ (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ ν z => √z * exp z * besselK ν z) (fun e => nomatch e)

def zeroProfile : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ ν : ℝ, Tendsto (fun z : ℝ => R.readout () ν z) atTop (𝓝 (√(π / 2)))

private theorem leading_pos : 0 < √(π / 2) := sqrt_pos.2 (half_pos pi_pos)

private theorem zeroProfile_fails : ¬ arena.Law zeroProfile := by
  intro h
  have hz : Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (𝓝 (√(π / 2))) := h 0
  exact leading_pos.ne' ((tendsto_nhds_unique tendsto_const_nhds hz).symm)

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  have hn : ∃ z : ℝ, √z * exp z * besselK 0 z ≠ 0 := by
    by_contra! hall
    have hl : Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (𝓝 (√(π / 2))) :=
      (fixed_order_besselK_leading 0).congr hall
    exact leading_pos.ne' ((tendsto_nhds_unique tendsto_const_nhds hl).symm)
  obtain ⟨z, hz⟩ := hn
  refine ⟨0, z, 0, ?_⟩
  change √z * exp z * besselK 0 z ≠ √0 * exp 0 * besselK 0 0
  simpa using hz

def family : Registration arena (type_of% @fixed_order_besselK_leading) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨fixed_order_besselK_leading, zeroProfile, zeroProfile_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual zeroProfile zeroProfile_fails
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@fixed_order_besselK_leading) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.Bessel.FixedOrderAsymptotic.fixed_order_besselK_leading.audit
  realizationName := `Reg.D5.S3.Analytic.Bessel.FixedOrderAsymptotic.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ ν z => √z * exp z * besselK ν z) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Bessel.FixedOrderAsymptotic
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "fn", "fn", "arg", "body"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Analytic.Bessel.FixedOrderAsymptotic
