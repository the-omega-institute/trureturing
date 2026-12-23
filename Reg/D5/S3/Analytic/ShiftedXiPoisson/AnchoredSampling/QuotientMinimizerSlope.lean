import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.QuotientMinimizerSlope
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source readout for the right-hand slope of the quotient-minimizing ratio. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.QuotientMinimizerSlope

open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.QuotientMinimizerSlope
  (quotient_minimizer_right_slope)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingEndpointQuotient (quadraticGapQuotient)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness (normalizedCost)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Set

open Filter
open scoped Topology

private abbrev endpointSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → ℝ)

private def endpointActual : Realization endpointSignature :=
  realize endpointSignature (fun _ _ => normalizedCost) (fun e => nomatch e)

private def endpointZero : Realization endpointSignature :=
  realize endpointSignature (fun _ _ _ _ => 0) (fun e => nomatch e)

private def endpointArena : Arena where
  signature := endpointSignature
  Law R :=
    let profile := R.readout () ()
    ∀ a b : ℝ → ℝ,
      (∀ t ∈ Ioc (0 : ℝ) 1, a t ∈ Ioo 0 1 ∧
        IsMinOn (profile t) (Ioo 0 1) (a t)) →
      (∀ t ∈ Ioc (0 : ℝ) 1, b t ∈ Ioo 0 1 ∧
        IsMinOn (quadraticGapQuotient (profile t) (a t)) (Ioo 0 1) (b t)) →
      Tendsto (fun t => (b t - 1 / Real.sqrt 3) / t)
        (𝓝[Ioc 0 1] 0) (𝓝 ((2 * Real.sqrt 3 - 3) / 81))

private theorem endpointZero_rejected : ¬ endpointArena.Law endpointZero := by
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
  have : (𝓝[Ioc (0 : ℝ) 1] 0).NeBot := by
    rw [nhdsWithin_Ioc_eq_nhdsGT (by norm_num : (0 : ℝ) < 1)]
    infer_instance
  let l := 𝓝[Ioc (0 : ℝ) 1] 0
  let d : ℝ := 1 / 4 - 1 / Real.sqrt 3
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hs₂ : Real.sqrt 3 < 2 := (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  have hb₀ : (1 / 2 : ℝ) < 1 / Real.sqrt 3 := (lt_div_iff₀ hs).2 (by linarith)
  have hneg : d < 0 := by dsimp only [d]; linarith
  have ht : Tendsto (fun t : ℝ => t) l (𝓝 0) := nhdsWithin_le_nhds
  have hrate : Tendsto (fun t : ℝ => d / t) l (𝓝 ((2 * Real.sqrt 3 - 3) / 81)) :=
    law a b ha hb
  have hp := ht.mul hrate
  simp only [zero_mul] at hp
  have hc : Tendsto (fun _ : ℝ => d) l (𝓝 0) := by
    apply hp.congr'
    filter_upwards [show ∀ᶠ t in l, t ∈ Ioc (0 : ℝ) 1 from self_mem_nhdsWithin] with t ht'
    field_simp [ht'.1.ne']
  have h := tendsto_nhds_unique hc
    (show Tendsto (fun _ : ℝ => d) l (𝓝 d) from tendsto_const_nhds)
  linarith

private theorem endpointDependence : ObservationalDependence endpointSignature endpointActual := by
  intro i
  have hi : i = () := Subsingleton.elim _ _
  subst i
  refine ⟨(),0, 1, ?_⟩
  intro he
  have h := congrFun he (3 / 4)
  change normalizedCost 0 (3 / 4) = normalizedCost 1 (3 / 4) at h
  unfold normalizedCost at h
  norm_num [show (1 : ℝ) - 1 * (3 / 4) = (1 / 2)^2 by norm_num] at h

def endpointFamily : Registration endpointArena (type_of% @quotient_minimizer_right_slope) where
  actual := endpointActual
  bridge := Iff.rfl
  variation := ⟨quotient_minimizer_right_slope, endpointZero, endpointZero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity endpointArena.Law
    endpointActual endpointZero endpointZero_rejected
  dependence := endpointDependence

set_option linter.style.longLine false in
def endpointAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@quotient_minimizer_right_slope) (Realization endpointSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.QuotientMinimizerSlope.quotient_minimizer_right_slope.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.QuotientMinimizerSlope.endpointFamily
  realizationSource := none
  generated := false
  arena := .source ⟨endpointArena⟩
  objectArena := .source ⟨endpointArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source endpointArena ⟨endpointFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize endpointSignature endpointActual.readout endpointActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.QuotientMinimizerSlope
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

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.QuotientMinimizerSlope
