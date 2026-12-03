import D5.S3.Analytic.ShiftedXiPoisson.ZeroDeficitTail
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The tail law reads the ratio of the combined width to the weighting width. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.ZeroDeficitTail

open _root_.D5.S3.Analytic.ShiftedXiPoisson.SingleZeroDeficit (deficit)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.ZeroDeficitTail (poisson_deficit_tail)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit MeasureTheory ProbabilityTheory Set
open scoped NNReal

private abbrev tailSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature NNReal (fun _ => NNReal) (fun _ => ℝ)

private def tailActual : Realization tailSignature :=
  realize tailSignature (fun _ a h => 1 + (h : ℝ) / a) (fun e => nomatch e)

private def tailRejected : Realization tailSignature :=
  realize tailSignature (fun _ _ _ => -1) (fun e => nomatch e)

private def tailArena : Arena where
  signature := tailSignature
  Law R := ∀ {a h : ℝ≥0}, 0 < a → 0 < h →
    ∀ (γ : ℕ → ℝ) (m : ℕ → ℕ) (r : ℕ → ℝ), (∀ i, r i ∈ Icc (0 : ℝ) 1) →
    Summable (fun i => (m i : ℝ) * cauchyPDFReal 0 a (γ i)) → ∀ (F : Finset ℕ),
      let factor (i : ℕ) (t : ℝ) := 1 - deficit (m i) (r i) ((t - γ i) / h)
      let gap t := (∏ i ∈ F, factor i t) - ∏' i, factor i t
      Integrable gap (cauchyMeasure 0 a) ∧
        0 ≤ (h : ℝ)⁻¹ * (∫ t, gap t ∂cauchyMeasure 0 a) ∧
        (h : ℝ)⁻¹ * (∫ t, gap t ∂cauchyMeasure 0 a) ≤
          Real.pi * R.readout () a h *
            ∑' i : ↑(F : Set ℕ)ᶜ, (m i : ℝ) * r i * cauchyPDFReal 0 a (γ i)

private theorem tail_rejected_law : ¬ tailArena.Law tailRejected := by
  intro hlaw
  let m (i : ℕ) : ℕ := if i = 0 then 1 else 0
  let F : Finset ℕ := ∅
  have hone : 0 < (1 : ℝ≥0) := zero_lt_one
  have hs : Summable (fun i => (m i : ℝ) * cauchyPDFReal 0 1 0) :=
    summable_of_ne_finset_zero (s := {0}) (fun i hi => by
      have hne : i ≠ 0 := by simpa using hi
      simp [m, hne])
  have hresult := hlaw hone hone (fun _ => 0) m (fun _ => 1) (fun _ => by simp) hs F
  have hsumpos : 0 < ∑' i : ↑(F : Set ℕ)ᶜ, (m i : ℝ) * cauchyPDFReal 0 1 0 := by
    let i₀ : ↑(F : Set ℕ)ᶜ := ⟨0, by simp [F]⟩
    have hterm : 0 < (m (i₀ : ℕ) : ℝ) * cauchyPDFReal 0 1 0 := by
      simpa only [i₀, m, ite_eq_left rfl, Nat.cast_one, one_mul] using
        cauchyPDF_pos 0 hone.ne' 0
    exact hterm.trans_le ((hs.subtype _).le_tsum i₀ (fun i _ =>
      mul_nonneg (Nat.cast_nonneg _) (cauchyPDF_pos 0 hone.ne' _).le))
  have hupper := hresult.2.1.trans hresult.2.2
  change 0 ≤ Real.pi * (-1) *
    ∑' i : ↑(F : Set ℕ)ᶜ, (m i : ℝ) * 1 * cauchyPDFReal 0 1 0 at hupper
  simp only [mul_one] at hupper
  exact (mul_neg_of_neg_of_pos (by linarith [Real.pi_pos]) hsumpos).not_ge hupper

private theorem tail_dependence : ObservationalDependence tailSignature tailActual := by
  intro role
  cases role
  refine ⟨1, 0, 1, ?_⟩
  change (1 : ℝ) + (0 : ℝ≥0) / (1 : ℝ≥0) ≠ 1 + (1 : ℝ≥0) / (1 : ℝ≥0)
  norm_num

def tailFamily : Registration tailArena (type_of% @poisson_deficit_tail) where
  actual := tailActual
  bridge := Iff.rfl
  variation := ⟨@poisson_deficit_tail, tailRejected, tail_rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    tailArena.Law tailActual tailRejected tail_rejected_law
  dependence := tail_dependence

def tailAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@poisson_deficit_tail) (Realization tailSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.ZeroDeficitTail.poisson_deficit_tail.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.ZeroDeficitTail.tailFamily
  realizationSource := none
  generated := false
  arena := .source ⟨tailArena⟩
  objectArena := .source ⟨tailArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source tailArena ⟨tailFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize tailSignature (fun _ a h => 1 + (h : ℝ) / a) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.ZeroDeficitTail
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "arg", "arg", "arg", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.ZeroDeficitTail
