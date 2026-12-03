import D5.S3.Analytic.ShiftedXiPoisson.AnchoredOptimalSampling
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The leading inverse matrix is the readout for the optimal-design law. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredOptimalSampling

open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredOptimalSampling
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingStability
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredMultiplicitySamples (moment)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Set Real
open scoped Matrix.Norms.Operator

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ
    (fun n => Fin (n + 1) → ℝ) (fun n => Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ)

private def actual : Realization signature :=
  realize signature (fun _ n z => limitingMatrix (n := n) z) (fun e => nomatch e)

private def zeroMatrixReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def minimum (n : ℕ) : ℝ :=
  ((n+2).choose ((n+2)/2) : ℝ) / moment (n+2) *
    (2^(n+1) * (1 - cos ((n+1 : ℕ) * π / (n+2 : ℕ)))^(n+2))

private def arena : Arena where
  signature := signature
  Law R := ∀ (n : ℕ) {z : Fin (n + 1) → ℝ},
    Function.Injective z → (∀ i, z i ∈ Ioc (0 : ℝ) 1) →
    let least := minimum n
    (∀ i, optimalDepth n i ∈ Ioc (0 : ℝ) 1) ∧
    Function.Injective (optimalDepth n) ∧
    least ≤ ‖R.readout () n z‖ ∧
    (‖limitingMatrix z‖ = least ↔ Set.range z = Set.range (optimalDepth n))

private theorem admissible_single (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) 1) :
    Function.Injective (fun _ : Fin 1 => x) ∧
    (∀ _ : Fin 1, x ∈ Ioc (0 : ℝ) 1) :=
  ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => hx⟩

private theorem optimal_data :
    (∀ i, optimalDepth 0 i ∈ Ioc (0 : ℝ) 1) ∧
    Function.Injective (optimalDepth 0) := by
  have hu := admissible_single 1 (by norm_num)
  have h := optimal_inverse_amplification 0 hu.1 hu.2
  exact ⟨h.1, h.2.1⟩

private theorem rejected_law : ¬ arena.Law zeroMatrixReadout := by
  intro sourceLaw
  have hvalue := (optimal_inverse_amplification 0 optimal_data.2 optimal_data.1).2.2.2.mpr rfl
  have hp := (inverse_norm_tendsto optimal_data.1 optimal_data.2).1
  have hz := (sourceLaw 0 optimal_data.2 optimal_data.1).2.2.1
  change minimum 0 ≤ ‖(0 : Matrix (Fin 2) (Fin 2) ℝ)‖ at hz
  have he : ‖limitingMatrix (optimalDepth 0)‖ = minimum 0 := hvalue
  rw [he] at hp
  exact hp.not_ge (by simpa using hz)

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  let v := optimalDepth 0
  have hv := optimal_data.1 0
  let u : Fin 1 → ℝ := fun _ => v 0 / 2
  have hu := admissible_single (v 0 / 2) ⟨by linarith [hv.1], by linarith [hv.2]⟩
  refine ⟨0, u, v, ?_⟩
  intro hm
  have he := congrArg norm hm
  change ‖limitingMatrix u‖ = ‖limitingMatrix v‖ at he
  have hvNorm : ‖limitingMatrix v‖ = minimum 0 :=
    (optimal_inverse_amplification 0 optimal_data.2 optimal_data.1).2.2.2.mpr rfl
  rw [hvNorm] at he
  have hrange : Set.range u = Set.range v :=
    (optimal_inverse_amplification 0 hu.1 hu.2).2.2.2.mp he
  have hmem : v 0 / 2 ∈ Set.range v := by
    rw [← hrange]
    exact ⟨0, rfl⟩
  obtain ⟨i, hi⟩ := hmem
  have hi0 : i = 0 := Fin.ext (by omega)
  subst i
  exact (ne_of_gt (by linarith [hv.1])) hi

def family : Registration arena (type_of% @optimal_inverse_amplification) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@optimal_inverse_amplification, zeroMatrixReadout, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual zeroMatrixReadout rejected_law
  dependence := dependence

set_option linter.style.longLine false in
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@optimal_inverse_amplification) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Analytic.ShiftedXiPoisson.AnchoredOptimalSampling.optimal_inverse_amplification.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredOptimalSampling.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredOptimalSampling
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "arg", "fn", "arg", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredOptimalSampling
