import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.PowerSeries.SavchenkoConjectureOne
import Mathlib.Analysis.SpecificLimits.Basic
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

open _root_.D5.S3.Analytic.PowerSeries.SavchenkoConjectureOne
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped BigOperators

noncomputable section

namespace Reg.D5.S3.Analytic.PowerSeries.SavchenkoConjectureOne

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (ℕ → ℝ) (fun _ => ℕ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ f n => theta f n) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

/-- Vary the root displacement readout throughout the original series. -/
abbrev arena : Arena where
  signature := signature
  Law R := ∀ {f : ℕ → ℝ}, (∀ k, 0 ≤ f k) → f 0 = 0 →
    Summable f → (∑' k, f k) ≤ 1 → ∀ (hsupp : HasUnboundedSupport f) {α : ℝ}, 0 ≤ α →
    let m := firstPositive f hsupp
    Summable (fun j : ℕ => ((j + m : ℕ) : ℝ) ^ α * R.readout () f (j + m)) ↔
      (∑' k, f (k + 1)) = 1 ∧
        Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (α + 1) * f (k + 1))

private def subprobability : ℕ → ℝ
  | 0 => 0
  | n + 1 => (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n

private theorem subprobability_nonneg (n : ℕ) : 0 ≤ subprobability n := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact mul_nonneg (by norm_num) (pow_nonneg (by norm_num) n)

private theorem subprobability_support : HasUnboundedSupport subprobability := by
  intro n
  exact ⟨n + 1, Nat.lt_succ_self _, mul_pos (by norm_num) (pow_pos (by norm_num) _)⟩

private theorem subprobability_summable : Summable subprobability := by
  apply (summable_nat_add_iff 1).mp
  exact (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left _

private theorem shifted_mass : (∑' n, subprobability (n + 1)) = 1 / 2 := by
  change (∑' n : ℕ, (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n) = 1 / 2
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have hmass : (∑' n, subprobability n) ≤ 1 := by
    have heq : (∑' n, subprobability n) = ∑' n, subprobability (n + 1) := by
      simpa only [Finset.sum_range_one, show subprobability 0 = 0 from rfl, zero_add]
        using (subprobability_summable.sum_add_tsum_nat_add 1).symm
    rw [heq, shifted_mass]
    norm_num
  have h := law subprobability_nonneg rfl subprobability_summable hmass
    subprobability_support (α := 0) le_rfl
  have hu := (h.mp (by simp [rejected, realize])).1
  norm_num [shifted_mass] at hu

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  let f := subprobability
  refine ⟨f, 0, 1, ?_⟩
  change theta f 0 ≠ theta f 1
  have hzero : theta f 0 = 0 := by
    unfold theta
    rw [dite_eq_right]
    rintro ⟨t, _, ht⟩
    change (∑ k ∈ Finset.range 1, f k * (1 + t) ^ k) = 1 at ht
    norm_num [f, subprobability, Finset.sum_range_one] at ht
  have hone : 0 < theta f 1 := by
    unfold theta
    have hex : ∃ t : ℝ, 0 < t ∧ (∑ k ∈ Finset.range 2, f k * (1 + t) ^ k) = 1 := by
      refine ⟨3, by norm_num, ?_⟩
      norm_num [f, subprobability, Finset.sum_range_succ]
    split
    · rename_i existsRoot
      exact (Classical.choose_spec existsRoot).1
    · rename_i noRoot
      exact (noRoot hex).elim
  exact hzero ▸ hone.ne

def family : Registration arena (type_of% @conjecture_one) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@conjecture_one, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@conjecture_one) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Analytic.PowerSeries.SavchenkoConjectureOne.conjecture_one_unit
  realizationName := `Reg.D5.S3.Analytic.PowerSeries.SavchenkoConjectureOne.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ f n => theta f n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.PowerSeries.SavchenkoConjectureOne
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "fn", "arg", "body", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.PowerSeries.SavchenkoConjectureOne
