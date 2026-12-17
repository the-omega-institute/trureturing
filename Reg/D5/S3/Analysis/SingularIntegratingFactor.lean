import D5.S3.Analysis.SingularIntegratingFactor
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Set MeasureTheory
open scoped Topology

namespace Reg.D5.S3.Analysis.SingularIntegratingFactor

open _root_.D5.S3.Analysis.SingularIntegratingFactor
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Branch (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ p x => flux p x) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    ∀ p : Branch,
      let observe := R.readout () p
      p.a < p.b → 0 ≤ p.source → Measurable p.weight →
      (∀ x ∈ Ioo p.a p.b, 0 < p.weight x) → MonotoneOn p.weight (Ioo p.a p.b) →
      (∀ x ∈ Ioo p.a p.b, HasDerivAt p.weight (p.rate x * p.weight x) x) →
      (∀ x ∈ Ioo p.a p.b, 0 ≤ p.rate x) → Tendsto p.weight (𝓝[<] p.b) atTop →
      ContinuousOn observe (Icc p.a p.b) ∧ observe p.a = 0 ∧ observe p.b = 0 ∧
      (∀ x ∈ Ioo p.a p.b, 0 ≤ observe x ∧ observe x ≤ p.source * (x - p.a)) ∧
      (∀ x ∈ Ioo p.a p.b, HasDerivAt observe (p.source - p.rate x * observe x) x) ∧
      IntegrableOn (fun x => p.rate x * observe x) (Ioo p.a p.b) ∧
      (∫ x in Ioo p.a p.b, p.rate x * observe x) = p.source * (p.b - p.a)

private abbrev sample : Branch where
  a := 0
  b := 1
  source := 1
  weight := fun x => (1 - x)⁻¹
  rate := fun x => (1 - x)⁻¹

private theorem sample_measurable : Measurable sample.weight :=
  (measurable_const.sub measurable_id).inv

private theorem sample_pos (x : ℝ) (hx : x ∈ Ioo sample.a sample.b) : 0 < sample.weight x :=
  inv_pos.mpr (sub_pos.mpr hx.2)

private theorem sample_monotone : MonotoneOn sample.weight (Ioo sample.a sample.b) := by
  intro x hx y hy hxy
  exact inv_anti₀ (show 0 < (1 : ℝ) - y from sub_pos.mpr hy.2) (sub_le_sub_left hxy 1)

private theorem sample_derivative (x : ℝ) (hx : x ∈ Ioo sample.a sample.b) :
    HasDerivAt sample.weight (sample.rate x * sample.weight x) x := by
  have h := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).inv (sub_pos.mpr hx.2).ne'
  change HasDerivAt (fun y : ℝ => (1 - y)⁻¹) (-(0 - 1 : ℝ) / (1 - x)^2) x at h
  change HasDerivAt (fun y : ℝ => (1 - y)⁻¹) ((1 - x)⁻¹ * (1 - x)⁻¹) x
  convert h using 1
  simp [div_eq_mul_inv, pow_two]

private theorem sample_diverges : Tendsto sample.weight (𝓝[<] sample.b) atTop := by
  have h : Tendsto (fun x : ℝ => 1 - x) (𝓝[<] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun x : ℝ => 1 - x) := continuous_const.sub continuous_id
      have hlim : Tendsto (fun x : ℝ => 1 - x) (𝓝[<] (1 : ℝ)) (𝓝 ((1 : ℝ) - 1)) :=
        hc.continuousAt.continuousWithinAt
      simpa only [sub_self] using hlim
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact sub_pos.mpr (show x < 1 from hx)
  exact tendsto_inv_nhdsGT_zero.comp h

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have hmass := (h sample (by norm_num [sample]) (by simp) sample_measurable sample_pos
    sample_monotone sample_derivative (fun x hx => (sample_pos x hx).le) sample_diverges).2.2.2.2.2.2
  change (∫ x in Ioo (0 : ℝ) 1, (1 - x)⁻¹ * (0 : ℝ)) = 1 * (1 - 0) at hmass
  norm_num at hmass

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  have hmass := (branch_flux_mass sample (by norm_num [sample]) (by simp)
    sample_measurable sample_pos sample_monotone sample_derivative
    (fun x hx => (sample_pos x hx).le) sample_diverges).2.2.2.2.2.2
  have h0 : flux sample 0 = 0 := by simp [flux]
  obtain ⟨x, hx⟩ : ∃ x, flux sample x ≠ 0 := by
    by_contra h
    push Not at h
    simp [h, sample] at hmass
  refine ⟨sample, 0, x, ?_⟩
  change flux sample 0 ≠ flux sample x
  rw [h0]
  exact Ne.symm hx

def source : Registration arena (type_of% @branch_flux_mass) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@branch_flux_mass, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@branch_flux_mass) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analysis.SingularIntegratingFactor.branch_flux_mass.__information_unit
  realizationName := `Reg.D5.S3.Analysis.SingularIntegratingFactor.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p x => flux p x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.SingularIntegratingFactor
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Analysis.SingularIntegratingFactor
