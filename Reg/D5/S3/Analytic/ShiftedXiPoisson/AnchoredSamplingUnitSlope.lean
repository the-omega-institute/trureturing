import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUnitSlope
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Dependence of the endpoint slope on the normalized cost profile. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUnitSlope

open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUnitSlope
  (unit_gap_coefficient_left_derivative)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingEndpointQuotient (quadraticGapQuotient)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness (normalizedCost)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Set

open Filter
open scoped Topology

private abbrev slopeSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → ℝ)

private def slopeActual : Realization slopeSignature :=
  realize slopeSignature (fun _ _ => normalizedCost) (fun e => nomatch e)

private def slopeZero : Realization slopeSignature :=
  realize slopeSignature (fun _ _ _ _ => 0) (fun e => nomatch e)

private def slopeArena : Arena where
  signature := slopeSignature
  Law R :=
    let profile := R.readout () ()
    ∀ a b : ℝ → ℝ,
      (∀ t ∈ Ioc (0 : ℝ) 1, a t ∈ Ioo 0 1 ∧ IsMinOn (profile t) (Ioo 0 1) (a t)) →
      (∀ t ∈ Ioc (0 : ℝ) 1, b t ∈ Ioo 0 1 ∧
        IsMinOn (quadraticGapQuotient (profile t) (a t)) (Ioo 0 1) (b t)) →
      let k (t : ℝ) := quadraticGapQuotient (profile t) (a t) (b t)
      ∃ L ∈ Ioo (-42 : ℝ) (-41),
        Tendsto (fun t => (k t - k 1) / (t - 1)) (𝓝[Iio 1] 1) (𝓝 L) ∧
        ∀ᶠ t in 𝓝[Iio 1] 1, k 1 < k t

private theorem slopeZero_rejected : ¬ slopeArena.Law slopeZero := by
  intro law
  let a (_ : ℝ) : ℝ := 1 / 2
  let b (_ : ℝ) : ℝ := 1 / 4
  have ha : ∀ t ∈ Ioc (0 : ℝ) 1, a t ∈ Ioo 0 1 ∧
      IsMinOn (fun _ : ℝ => (0 : ℝ)) (Ioo 0 1) (a t) := by
    intro t _
    refine ⟨by norm_num [a], ?_⟩
    intro x _
    change (0 : ℝ) ≤ 0
    exact le_rfl
  have hb : ∀ t ∈ Ioc (0 : ℝ) 1, b t ∈ Ioo 0 1 ∧
      IsMinOn (quadraticGapQuotient (fun _ : ℝ => (0 : ℝ)) (a t))
        (Ioo 0 1) (b t) := by
    intro t _
    refine ⟨by norm_num [b], ?_⟩
    intro x _
    change quadraticGapQuotient (fun _ : ℝ => (0 : ℝ)) (a t) (b t) ≤
      quadraticGapQuotient (fun _ : ℝ => (0 : ℝ)) (a t) x
    simp [quadraticGapQuotient]
  obtain ⟨L, hL, _, hgt⟩ := law a b ha hb
  have hfalse : ∀ᶠ t in 𝓝[Iio 1] (1 : ℝ), False := by
    filter_upwards [hgt] with t ht
    change quadraticGapQuotient (fun _ : ℝ => (0 : ℝ)) (a 1) (b 1) <
      quadraticGapQuotient (fun _ : ℝ => (0 : ℝ)) (a t) (b t) at ht
    simp [quadraticGapQuotient, a, b] at ht
  exact (inferInstance : NeBot (𝓝[Iio 1] (1 : ℝ))).ne (by simpa using hfalse)

private theorem slopeDependence : ObservationalDependence slopeSignature slopeActual := by
  intro i
  have hi : i = () := Subsingleton.elim _ _
  subst i
  refine ⟨(),0, 1, ?_⟩
  intro he
  have h := congrFun he (3 / 4)
  change normalizedCost 0 (3 / 4) = normalizedCost 1 (3 / 4) at h
  unfold normalizedCost at h
  norm_num [show (1 : ℝ) - 1 * (3 / 4) = (1 / 2)^2 by norm_num] at h

def slopeFamily : Registration slopeArena (type_of% @unit_gap_coefficient_left_derivative) where
  actual := slopeActual
  bridge := Iff.rfl
  variation := ⟨unit_gap_coefficient_left_derivative, slopeZero, slopeZero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity slopeArena.Law
    slopeActual slopeZero slopeZero_rejected
  dependence := slopeDependence

set_option linter.style.longLine false in
def slopeAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@unit_gap_coefficient_left_derivative) (Realization slopeSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUnitSlope.unit_gap_coefficient_left_derivative.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUnitSlope.slopeFamily
  realizationSource := none
  generated := false
  arena := .source ⟨slopeArena⟩
  objectArena := .source ⟨slopeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source slopeArena ⟨slopeFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize slopeSignature slopeActual.readout slopeActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUnitSlope
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUnitSlope
