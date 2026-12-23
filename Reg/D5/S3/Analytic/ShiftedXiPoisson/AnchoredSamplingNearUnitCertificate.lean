import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingNearUnitCertificate
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source readout for the normalized cost near unit scale. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingNearUnitCertificate

open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingNearUnitCertificate
  (near_unit_gap_certificate)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness (normalizedCost)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Set

open Filter
open scoped Topology

private abbrev certificateSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → ℝ)

private def certificateActual : Realization certificateSignature :=
  realize certificateSignature (fun _ _ => normalizedCost) (fun e => nomatch e)

private def certificateZero : Realization certificateSignature :=
  realize certificateSignature (fun _ _ _ _ => 0) (fun e => nomatch e)


private def certificateArena : Arena where
  signature := certificateSignature
  Law R :=
    let profile := R.readout () ()
    ∀ t ∈ Icc (0.9999 : ℝ) 1,
      (deriv (profile t) 0.70469 ≤ -0.000045 ∧ 0.00123 ≤ deriv (profile t) 0.70471) ∧
      (∀ a ∈ Icc (0.70469 : ℝ) 0.70471,
        0.00054 ≤ deriv (profile t) 0.5875 * (0.5875 - a) -
          2 * (profile t 0.5875 - profile t a) ∧
        deriv (profile t) 0.592 * (0.592 - a) -
          2 * (profile t 0.592 - profile t a) ≤ -0.00016) ∧
      ∀ a ∈ Icc (0.70469 : ℝ) 0.70471, ∀ b ∈ Icc (0.5875 : ℝ) 0.592,
        147.28 ≤ deriv (deriv (profile t)) a ∧
        (deriv (fun u => profile u b) t - deriv (fun u => profile u a) t) /
            (a - b)^2 +
          2 * (profile t b - profile t a) *
            deriv (fun u => deriv (profile u) a) t /
            ((a - b)^3 * deriv (deriv (profile t)) a) ≤ -3.85

private theorem certificateZero_rejected : ¬ certificateArena.Law certificateZero := by
  intro law
  have h := (law 1 (by norm_num)).1.1
  change deriv (fun _ : ℝ => (0 : ℝ)) 0.70469 ≤ -0.000045 at h
  simp at h
  norm_num at h

private theorem certificateDependence : ObservationalDependence certificateSignature certificateActual := by
  intro i
  have hi : i = () := Subsingleton.elim _ _
  subst i
  refine ⟨(),0, 1, ?_⟩
  intro he
  have h := congrFun he (3 / 4)
  change normalizedCost 0 (3 / 4) = normalizedCost 1 (3 / 4) at h
  unfold normalizedCost at h
  norm_num [show (1 : ℝ) - 1 * (3 / 4) = (1 / 2)^2 by norm_num] at h

def certificateFamily : Registration certificateArena (type_of% @near_unit_gap_certificate) where
  actual := certificateActual
  bridge := Iff.rfl
  variation := ⟨near_unit_gap_certificate, certificateZero, certificateZero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity certificateArena.Law
    certificateActual certificateZero certificateZero_rejected
  dependence := certificateDependence

set_option linter.style.longLine false in
def certificateAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@near_unit_gap_certificate) (Realization certificateSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingNearUnitCertificate.near_unit_gap_certificate.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingNearUnitCertificate.certificateFamily
  realizationSource := none
  generated := false
  arena := .source ⟨certificateArena⟩
  objectArena := .source ⟨certificateArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source certificateArena ⟨certificateFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize certificateSignature certificateActual.readout certificateActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingNearUnitCertificate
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

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingNearUnitCertificate
