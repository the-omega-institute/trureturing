import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.PositiveScaleAnalytic
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source readout for the analytic extension of the optimizers and gap at positive scales. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.PositiveScaleAnalytic

open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.PositiveScaleAnalytic
  (optimizer_analytic_at_positive)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingEndpointQuotient (quadraticGapQuotient)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness (normalizedCost)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Set

open Filter
open scoped Topology

private abbrev scaleSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → ℝ)

private def scaleActual : Realization scaleSignature :=
  realize scaleSignature (fun _ _ => normalizedCost) (fun e => nomatch e)

private def scaleZero : Realization scaleSignature :=
  realize scaleSignature (fun _ _ _ _ => 0) (fun e => nomatch e)

private def scaleArena : Arena where
  signature := scaleSignature
  Law R :=
      let profile := R.readout () ()
      ∀ t₀ ∈ Ioc (0 : ℝ) 1,
        ∃ (U : Set ℝ) (A B K : ℝ → ℝ), IsOpen U ∧ t₀ ∈ U ∧
          AnalyticOnNhd ℝ A U ∧ AnalyticOnNhd ℝ B U ∧ AnalyticOnNhd ℝ K U ∧
          ∀ t ∈ U ∩ Ioc (0 : ℝ) 1,
            (A t ∈ Ioo 0 1 ∧ B t ∈ Ioo 0 1 ∧
              IsMinOn (profile t) (Ioo 0 1) (A t) ∧
              IsMinOn (quadraticGapQuotient (profile t) (A t)) (Ioo 0 1) (B t)) ∧
            (∀ a b : ℝ, a ∈ Ioo 0 1 → b ∈ Ioo 0 1 →
              IsMinOn (profile t) (Ioo 0 1) a →
              IsMinOn (quadraticGapQuotient (profile t) a) (Ioo 0 1) b →
              A t = a ∧ B t = b) ∧
            K t = quadraticGapQuotient (profile t) (A t) (B t)

private theorem scaleZero_rejected : ¬ scaleArena.Law scaleZero := by
  intro law
  have ht : (1 : ℝ) ∈ Ioc 0 1 := by norm_num
  obtain ⟨U, A, B, K, _, hU, _, _, _, hresult⟩ := law 1 ht
  have hunique := (hresult 1 ⟨hU, ht⟩).2.1
  have hcost (x : ℝ) : IsMinOn (fun _ : ℝ => (0 : ℝ)) (Ioo 0 1) x := by
    intro r _
    exact (le_rfl : (0 : ℝ) ≤ 0)
  have hgap (x y : ℝ) :
      IsMinOn (quadraticGapQuotient (fun _ : ℝ => (0 : ℝ)) x) (Ioo 0 1) y := by
    intro r _
    change quadraticGapQuotient (fun _ : ℝ => (0 : ℝ)) x y ≤
      quadraticGapQuotient (fun _ : ℝ => (0 : ℝ)) x r
    simp [quadraticGapQuotient]
  have h₁ := (hunique (1 / 2) (1 / 4) (by norm_num) (by norm_num) (hcost _) (hgap _ _)).1
  have h₂ := (hunique (1 / 4) (1 / 2) (by norm_num) (by norm_num) (hcost _) (hgap _ _)).1
  linarith

private theorem scaleDependence : ObservationalDependence scaleSignature scaleActual := by
  intro i
  have hi : i = () := Subsingleton.elim _ _
  subst i
  refine ⟨(),0, 1, ?_⟩
  intro he
  have h := congrFun he (3 / 4)
  change normalizedCost 0 (3 / 4) = normalizedCost 1 (3 / 4) at h
  unfold normalizedCost at h
  norm_num [show (1 : ℝ) - 1 * (3 / 4) = (1 / 2)^2 by norm_num] at h

def scaleFamily : Registration scaleArena (type_of% @optimizer_analytic_at_positive) where
  actual := scaleActual
  bridge := Iff.rfl
  variation := ⟨optimizer_analytic_at_positive, scaleZero, scaleZero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity scaleArena.Law
    scaleActual scaleZero scaleZero_rejected
  dependence := scaleDependence

set_option linter.style.longLine false in
def scaleAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@optimizer_analytic_at_positive) (Realization scaleSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.PositiveScaleAnalytic.optimizer_analytic_at_positive.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.PositiveScaleAnalytic.scaleFamily
  realizationSource := none
  generated := false
  arena := .source ⟨scaleArena⟩
  objectArena := .source ⟨scaleArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source scaleArena ⟨scaleFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scaleSignature scaleActual.readout scaleActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.PositiveScaleAnalytic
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

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.PositiveScaleAnalytic
