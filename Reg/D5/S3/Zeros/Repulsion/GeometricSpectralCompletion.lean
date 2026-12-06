import D5.S3.Zeros.Repulsion.GeometricSpectralCompletion
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The native cutoff bound varies with the cutoff, and a zero bound is impossible. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
namespace Reg.D5.S3.Zeros.Repulsion.GeometricSpectralCompletion

open _root_.D5.S3.Zeros.Repulsion.GeometricSpectralCompletion
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev Inputs := ℝ × ℝ × ℝ × ℕ

private abbrev signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Inputs (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ p K => 2 * (p.2.2.2+1 : ℝ) / (K+1/4))
    (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (r H b : ℝ) (N : ℕ) (_hr : 0 < r) (_hH : 0 ≤ H)
    (_hN : 3 ≤ N) (_hodd : Odd N) (_hstart : r / N < 1 / (H+1/4)),
    ∃ s : ℕ → ℝ,
      (∀ n, H < s n ∧ s n ≠ b) ∧ StrictMono s ∧
      (∀ X : ℝ, {n | s n ≤ X}.Finite) ∧
      HasSum (fun n => 1 / (s n+1/4)) r ∧
      ∀ K : ℝ, 0 < K →
        Summable (fun n => if K < s n then 2 / (s n+1/4) else 0) ∧
        (∑' n, if K < s n then 2 / (s n+1/4) else 0) <
          R.readout () (r, H, b, N) K

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨s, hs, _, _, _, ht⟩ :=
    h 1 0 0 3 (by norm_num) le_rfl (by omega) (by decide) (by norm_num)
  have hn (n : ℕ) : 0 ≤ (if (1 : ℝ) < s n then 2/(s n+1/4) else 0) := by
    split_ifs
    · have hp := (hs n).1
      positivity
    · exact le_rfl
  have hnonneg : 0 ≤ ∑' n : ℕ, if (1 : ℝ) < s n then 2/(s n+1/4) else 0 :=
    tsum_nonneg hn
  have hlt := (ht 1 (by norm_num)).2
  change (∑' n, if (1 : ℝ) < s n then 2/(s n+1/4) else 0) < 0 at hlt
  exact (not_lt_of_ge hnonneg) hlt

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨(1, 0, 0, 3), 1, 2, ?_⟩
  norm_num [actual, realize]

def family : Registration arena (type_of% @exists_completion) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_completion, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_completion) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Zeros.Repulsion.GeometricSpectralCompletion.exists_completion.__information_unit
  realizationName := `Reg.D5.S3.Zeros.Repulsion.GeometricSpectralCompletion.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ p K => 2 * (p.2.2.2+1 : ℝ) / (K+1/4)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Zeros.Repulsion.GeometricSpectralCompletion
    definition := none
    coordinates := #[0, 1, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "arg", "arg", "arg", "body", "body", "arg", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family
#print axioms audit

end Reg.D5.S3.Zeros.Repulsion.GeometricSpectralCompletion
