import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.NegativeGapCurvature
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source readout for the strict second scale derivative of the attained gap coefficient. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.NegativeGapCurvature

open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.NegativeGapCurvature
  (attained_gap_deriv2_neg)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingEndpointQuotient (quadraticGapQuotient)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness (normalizedCost)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Set Filter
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
    ∀ {a b : ℝ → ℝ} {t : ℝ}, t ∈ Ioo 0 1 →
      (∀ᶠ u in 𝓝 t,
        (a u ∈ Ioo 0 1 ∧ IsMinOn (profile u) (Ioo 0 1) (a u)) ∧
        (b u ∈ Ioo 0 1 ∧ IsMinOn (quadraticGapQuotient (profile u) (a u)) (Ioo 0 1) (b u))) →
      deriv (deriv (fun u => quadraticGapQuotient (profile u) (a u) (b u))) t ≤ -(1 / 10^9 : ℝ)

private theorem scaleZero_rejected : ¬ scaleArena.Law scaleZero := by
  intro law
  let a : ℝ → ℝ := fun _ => 1 / 2
  let b : ℝ → ℝ := fun _ => 1 / 4
  have ha : ∀ t : ℝ, a t ∈ Ioo 0 1 ∧
      IsMinOn (fun _ : ℝ => (0 : ℝ)) (Ioo 0 1) (a t) := by
    intro t
    refine ⟨by norm_num [a], ?_⟩
    intro r _
    exact (le_rfl : (0 : ℝ) ≤ 0)
  have hzero (x y : ℝ) :
      quadraticGapQuotient (fun _ : ℝ => (0 : ℝ)) x y = 0 := by
    simp [quadraticGapQuotient]
  have hb : ∀ t : ℝ, b t ∈ Ioo 0 1 ∧
      IsMinOn (quadraticGapQuotient (fun _ : ℝ => (0 : ℝ)) (a t)) (Ioo 0 1) (b t) := by
    intro t
    refine ⟨by norm_num [b], ?_⟩
    intro r _
    change quadraticGapQuotient (fun _ : ℝ => (0 : ℝ)) (a t) (b t) ≤
      quadraticGapQuotient (fun _ : ℝ => (0 : ℝ)) (a t) r
    simp only [hzero, le_refl]
  have h := law (a := a) (b := b) (t := 1 / 2) (by norm_num)
    (Eventually.of_forall fun u => ⟨ha u, hb u⟩)
  change deriv (deriv (fun u => quadraticGapQuotient (fun _ : ℝ => (0 : ℝ)) (a u) (b u))) (1 / 2) ≤ -(1 / 10^9 : ℝ) at h
  simp only [hzero, deriv_const'] at h
  norm_num at h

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

def scaleFamily : Registration scaleArena (type_of% @attained_gap_deriv2_neg) where
  actual := scaleActual
  bridge := Iff.rfl
  variation := ⟨attained_gap_deriv2_neg, scaleZero, scaleZero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity scaleArena.Law
    scaleActual scaleZero scaleZero_rejected
  dependence := scaleDependence

set_option linter.style.longLine false in
def scaleAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@attained_gap_deriv2_neg) (Realization scaleSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.NegativeGapCurvature.attained_gap_deriv2_neg.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.NegativeGapCurvature.scaleFamily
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
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.NegativeGapCurvature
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

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.NegativeGapCurvature
