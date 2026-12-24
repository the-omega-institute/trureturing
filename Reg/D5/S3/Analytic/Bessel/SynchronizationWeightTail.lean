import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.Bessel.SynchronizationWeightTail
import Reg.Support.SingleDependentReadout

open MeasureTheory Real Set LeanInformationAudit
open _root_.D5.S3.Analytic.Bessel.SynchronizationWeightTail
open _root_.D5.S3.Analytic.GammaGammaNBU.Result (besselK)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

open _root_.D5.S3.Analytic.GauntBesselTail.Result (bessel_kernel_integrable)

namespace Reg.D5.S3.Analytic.Bessel.SynchronizationWeightTail

noncomputable section

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℝ (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ B R => (2 * B / π) * besselK 1 (B * R)) (fun e => nomatch e)

def shifted : Realization signature :=
  realize signature (fun _ B R => (2 * B / π) * besselK 1 (B * R) + 1) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law V := ∀ {B R : ℝ}, 0 < B → 0 < R →
    IntegrableOn (synchronizationWeight B) (Ioi R) ∧
      (∫ t in Ioi R, synchronizationWeight B t) = V.readout () B R

private theorem shifted_fails : ¬ arena.Law shifted := by
  intro h
  have h1 := (h (B := 1) (R := 1) zero_lt_one zero_lt_one).2
  have h2 := (synchronizationWeight_tail (B := 1) (R := 1) zero_lt_one zero_lt_one).2
  change (∫ t in Ioi (1 : ℝ), synchronizationWeight 1 t) =
    (2 * 1 / π) * besselK 1 (1 * 1) + 1 at h1
  linarith

private theorem bessel_one_strict : besselK 1 2 < besselK 1 1 := by
  let f (r v : ℝ) := exp (-r * cosh v) * cosh v
  have hf : ∀ v : ℝ, f 2 v < f 1 v := by
    intro v
    have hv := cosh_pos v
    apply mul_lt_mul_of_pos_right _ hv
    apply exp_lt_exp.mpr
    nlinarith
  have h1 : IntegrableOn (f 1) (Ioi 0) := by
    simpa only [f, one_mul] using bessel_kernel_integrable 1 1 zero_lt_one
  have h2 : IntegrableOn (f 2) (Ioi 0) := by
    simpa only [f, one_mul] using bessel_kernel_integrable 1 2 (by norm_num)
  have hp : 0 < ∫ v in Ioi 0, f 1 v - f 2 v := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun v => (sub_pos.mpr (hf v)).le) (h1.sub h2)).mpr
    have hs : Function.support (fun v => f 1 v - f 2 v) ∩ Ioi 0 = Ioi 0 := by
      ext v
      simp [(sub_pos.mpr (hf v)).ne']
    rw [hs]
    simp [Real.volume_Ioi]
  rw [integral_sub h1 h2] at hp
  simpa [besselK, f] using (sub_pos.mp hp)

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨1, 2, 1, ?_⟩
  change (2 * 1 / π) * besselK 1 (1 * 2) ≠ (2 * 1 / π) * besselK 1 (1 * 1)
  simp only [mul_one, one_mul]
  exact ne_of_lt (mul_lt_mul_of_pos_left bessel_one_strict (div_pos (by norm_num) pi_pos))

def family : Registration arena (type_of% @synchronizationWeight_tail) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@synchronizationWeight_tail, shifted, shifted_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual shifted shifted_fails
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@synchronizationWeight_tail) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.Bessel.SynchronizationWeightTail.synchronizationWeight_tail.audit
  realizationName := `Reg.D5.S3.Analytic.Bessel.SynchronizationWeightTail.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ B R => (2 * B / π) * besselK 1 (B * R))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Bessel.SynchronizationWeightTail
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Analytic.Bessel.SynchronizationWeightTail
