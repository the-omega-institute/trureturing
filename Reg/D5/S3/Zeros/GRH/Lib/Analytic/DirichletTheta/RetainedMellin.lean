import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Zeros.GRH.Lib.Analytic.DirichletTheta.RetainedMellin
import Reg.Support.SingleDependentReadout

/-! Source-bound audit of the power decay in the retained theta Mellin truncation bound. -/

namespace Reg.D5.S3.Zeros.GRH.Lib.Analytic.DirichletTheta.RetainedMellin

open MeasureTheory Set LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

set_option autoImplicit false

noncomputable section

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℝ (fun _ => ℕ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ p N => (N : ℝ) ^ (1 - p)) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R :=
    ∀ (j : Fin 2) (c : ℕ → ℂ) (_hc : ∀ n, ‖c n‖ ≤ 1)
      (s : ℂ) {T p : ℝ} (_hT : 0 < T) (_hp : 1 < p) (_hsp : s.re < p),
      let A (n : ℕ) : ℂ := c n * (n : ℂ) ^ (-s) * (∫ u in Ioi ((n : ℝ) / T),
        (u : ℂ) ^ (s - 1) * (gaussianMonomial j u : ℂ))
      let I : ℂ := ∫ t in Ioi T⁻¹, (t : ℂ) ^ (s - 1) • gaussianTheta j c t
      HasSum (fun n : ℕ+ ↦ A n) I ∧
        ∀ N : ℕ, 1 ≤ N → ‖I - ∑ n ∈ Finset.Ioc 0 N, A n‖ ≤
          3 * p ^ p * T ^ (p - s.re) * R.readout () p N / ((p - s.re) * (p - 1))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hbound :=
    (h 0 (fun _ => 0) (by simp) 1 (T := 1) (p := 2)
      (by norm_num) (by norm_num) (by norm_num)).2 1 (by decide)
  have hnegative :
      3 * (2 : ℝ) ^ (2 : ℝ) * (1 : ℝ) ^ (2 - (1 : ℂ).re) * (-1) /
        ((2 - (1 : ℂ).re) * (2 - 1)) < 0 := by
    rw [Complex.one_re]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (by norm_num))
      (by norm_num)
  exact (not_lt_of_ge (le_trans (norm_nonneg _) hbound)) hnegative

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨2, 1, 2, ?_⟩
  change ((1 : ℕ) : ℝ) ^ (1 - (2 : ℝ)) ≠ ((2 : ℕ) : ℝ) ^ (1 - (2 : ℝ))
  exact ne_of_gt (Real.rpow_lt_rpow_of_neg (by norm_num) (by norm_num) (by norm_num))

def source_registration :
    Registration arena
      (type_of% @_root_.hasSum_retained_mellin_gaussianTheta_and_tail_bound) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨_root_.hasSum_retained_mellin_gaussianTheta_and_tail_bound, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@_root_.hasSum_retained_mellin_gaussianTheta_and_tail_bound) (Realization signature)
      Unit Unit where
  unitName := `hasSum_retained_mellin_gaussianTheta_and_tail_bound.__information_unit
  realizationName :=
    `Reg.D5.S3.Zeros.GRH.Lib.Analytic.DirichletTheta.RetainedMellin.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p N => (N : ℝ) ^ (1 - p)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Zeros.GRH.Lib.Analytic.DirichletTheta.RetainedMellin
    definition := none
    coordinates := #[5]
    readouts := #[{
      -- Pass nine outer binders and the lets A and I, then take the right conjunct.
      -- Pass N and its lower bound, then select the final factor in the numerator.
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "arg", "body", "body", "arg", "fn", "arg", "arg"]
      stateBinder := 11
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms _root_.hasSum_retained_mellin_gaussianTheta_and_tail_bound
#print axioms source_registration
#print axioms registration

end
end Reg.D5.S3.Zeros.GRH.Lib.Analytic.DirichletTheta.RetainedMellin
