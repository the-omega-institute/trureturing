import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.ZeroScaleAnalytic
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source readout for the analytic extension of the optimizers and the attained gap coefficient. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.ZeroScaleAnalytic

open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.ZeroScaleAnalytic
  (optimizer_analytic_at_zero)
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
      ∃ A B K : ℝ → ℝ,
        AnalyticAt ℝ A 0 ∧ AnalyticAt ℝ B 0 ∧ AnalyticAt ℝ K 0 ∧
        A 0 = 2 / 3 ∧ B 0 = 1 / Real.sqrt 3 ∧ K 0 = 81 / 2 + 27 * Real.sqrt 3 ∧
        ∀ᶠ t in 𝓝[Ioc 0 1] 0,
          (A t ∈ Ioo 0 1 ∧ B t ∈ Ioo 0 1 ∧
            IsMinOn (quadraticGapQuotient (profile t) (A t)) (Ioo 0 1) (B t)) ∧
          (∀ a b : ℝ, a ∈ Ioo 0 1 → b ∈ Ioo 0 1 →
            IsMinOn (quadraticGapQuotient (profile t) a) (Ioo 0 1) b →
            A t = a ∧ B t = b) ∧
          K t = quadraticGapQuotient (profile t) (A t) (B t)

private theorem endpointZero_rejected : ¬ endpointArena.Law endpointZero := by
  intro law
  obtain ⟨A, B, K, _, _, _, _, _, _, he⟩ := law
  have : (𝓝[Ioc (0 : ℝ) 1] 0).NeBot := by
    rw [nhdsWithin_Ioc_eq_nhdsGT (by norm_num : (0 : ℝ) < 1)]
    infer_instance
  obtain ⟨t, _, hunique, _⟩ := he.exists
  have hmin (x y : ℝ) :
      IsMinOn (quadraticGapQuotient (fun _ : ℝ => (0 : ℝ)) x) (Ioo 0 1) y := by
    intro r _
    change quadraticGapQuotient (fun _ : ℝ => (0 : ℝ)) x y ≤
      quadraticGapQuotient (fun _ : ℝ => (0 : ℝ)) x r
    simp [quadraticGapQuotient]
  have h₁ := (hunique (1 / 2) (1 / 4) (by norm_num) (by norm_num) (hmin _ _)).1
  have h₂ := (hunique (1 / 4) (1 / 2) (by norm_num) (by norm_num) (hmin _ _)).1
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

def endpointFamily : Registration endpointArena (type_of% @optimizer_analytic_at_zero) where
  actual := endpointActual
  bridge := Iff.rfl
  variation := ⟨optimizer_analytic_at_zero, endpointZero, endpointZero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity endpointArena.Law
    endpointActual endpointZero endpointZero_rejected
  dependence := endpointDependence

set_option linter.style.longLine false in
def endpointAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@optimizer_analytic_at_zero) (Realization endpointSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.ZeroScaleAnalytic.optimizer_analytic_at_zero.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.ZeroScaleAnalytic.endpointFamily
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
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.ZeroScaleAnalytic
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

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.ZeroScaleAnalytic
