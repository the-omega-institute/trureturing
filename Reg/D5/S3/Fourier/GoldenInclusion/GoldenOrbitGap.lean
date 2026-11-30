import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Fourier.GoldenInclusion.GoldenOrbitGap
import Reg.Support.SingleDependentReadout

/-! The block bound observes the return set as a function of the window width. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set
open scoped goldenRatio
open _root_.D5.S3.Fourier.GoldenInclusion
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

namespace Reg.D5.S3.Fourier.GoldenInclusion.GoldenOrbitGap

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature
    ℝ (fun _ => ℝ) (fun _ => Set ℤ)

def actual : Realization signature :=
  realize signature (fun _ a w => goldenReturns a w) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => (∅ : Set ℤ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (j : ℕ) (a w : ℝ),
    φ ^ (-(j : ℤ)) < w → w < φ ^ (1 - (j : ℤ)) →
      (∀ n : ℤ, ∃ k ∈ R.readout () a w,
        n ≤ k ∧ k < n + (Nat.fib (j + 2) : ℤ)) ∧
      ∃ n ∈ goldenReturns a w,
        n + (Nat.fib (j + 2) : ℤ) ∈ goldenReturns a w ∧
          ∀ k : ℤ, n < k → k < n + (Nat.fib (j + 2) : ℤ) →
            k ∉ goldenReturns a w

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  have hlo : φ ^ (-(0 : ℤ)) < (3 / 2 : ℝ) := by norm_num
  have hsqrt : (2 : ℝ) < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hhi : (3 / 2 : ℝ) < φ ^ (1 - (0 : ℤ)) := by
    rw [sub_zero, zpow_one]
    dsimp [Real.goldenRatio]
    linarith
  obtain ⟨_, hn, _⟩ := (h 0 0 (3 / 2) hlo hhi).1 0
  exact hn

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨0, 0, 1, ?_⟩
  intro heq
  change goldenReturns 0 0 = goldenReturns 0 1 at heq
  have hmem : (1 : ℤ) ∈ goldenReturns 0 1 := by
    refine ⟨1, ?_⟩
    simp only [Int.cast_one, one_mul, sub_zero]
    exact ⟨by linarith [Real.one_lt_goldenRatio], by linarith [Real.goldenRatio_lt_two]⟩
  have hnot : (1 : ℤ) ∉ goldenReturns 0 0 := by
    rintro ⟨m, hm⟩
    change (1 : ℤ) * (φ : ℝ) - (m : ℝ) - 0 ∈ Icc 0 0 at hm
    simp only [Int.cast_one, one_mul, sub_zero] at hm
    have hzero : φ = (m : ℝ) := by linarith [hm.1, hm.2]
    exact (Real.goldenRatio_irrational.ne_rational m 1) (by simp [hzero])
  rw [← heq] at hmem
  exact hnot hmem

def family : Registration arena (type_of% @golden_window_gap) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@golden_window_gap, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@golden_window_gap) (Realization signature) Unit Unit where
  unitName := `D5.S3.Fourier.GoldenInclusion.golden_window_gap.__information_unit
  realizationName := `Reg.D5.S3.Fourier.GoldenInclusion.GoldenOrbitGap.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ a w => goldenReturns a w) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Fourier.GoldenInclusion.GoldenOrbitGap
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "body", "arg", "body",
        "fn", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Fourier.GoldenInclusion.GoldenOrbitGap
