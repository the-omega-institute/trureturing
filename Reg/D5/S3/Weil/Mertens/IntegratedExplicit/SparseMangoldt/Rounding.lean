import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Weil.Mertens.IntegratedExplicit.SparseMangoldt.Rounding
import Reg.Support.SingleDependentReadout

/-! Source audits of the rounding displacement and the centered series value. -/

set_option autoImplicit false

noncomputable section

namespace Reg.D5.S3.Weil.Mertens.IntegratedExplicit.SparseMangoldt.Rounding

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Weil.Mertens.IntegratedExplicit.SparseMangoldtSamples
open _root_.D5.S3.Weil.Mertens.IntegratedExplicit.SparseMangoldt.Rounding
open LeanInformationAudit

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

namespace Rounding

def actual : Realization signature :=
  realize signature (fun _ _ x => |x|) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ (j : ℕ) (i : Fin (j + 1)),
    2 ^ j ≤ rounded j i ∧ rounded j i ≤ 2 * 2 ^ j ∧
    R.readout () () ((rounded j i : ℝ) - label j i) ≤ 1 / 2

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hbad := (h 0 0).2.2
  change (1 : ℝ) ≤ 1 / 2 at hbad
  norm_num at hbad

def family : Registration arena (type_of% rounded_interval_error) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨rounded_interval_error, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨(), (0 : ℝ), (1 : ℝ), ?_⟩
    change |(0 : ℝ)| ≠ |1|
    norm_num

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    rounded_interval_error (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Weil.Mertens.IntegratedExplicit.SparseMangoldt.Rounding.rounded_interval_error.audit
  realizationName :=
    `Reg.D5.S3.Weil.Mertens.IntegratedExplicit.SparseMangoldt.Rounding.Rounding.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => |x|) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.Mertens.IntegratedExplicit.SparseMangoldt.Rounding
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Rounding

namespace Truncation

def actual : Realization signature :=
  realize signature (fun _ _ x => centered x) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => sample 0 0 - 1) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ (j : ℕ) (i : Fin (j + 1)),
    let gap := R.readout () () (rounded j i : ℝ) - sample j i
    0 ≤ gap ∧ gap ≤ 72 * (2 : ℝ) ^ j * (j + 1) * Real.exp (-((j : ℝ) + 1) ^ 2 / 2) ∧
      gap ≤ 72 * ((j : ℝ) + 1)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hbad := (h 0 0).1
  change 0 ≤ (sample 0 0 - 1) - sample 0 0 at hbad
  linarith

private theorem centered_dependence : centered (1 / 8) ≠ centered (1 / 16) := by
  have hlow : -(1 / 16 : ℝ) ≤ centered (1 / 16) := by
    unfold centered
    have h : 0 ≤ ∑' n : ℕ, ArithmeticFunction.vonMangoldt n * Real.exp (-(n : ℝ) / (1 / 16)) :=
      tsum_nonneg (fun _ => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.exp_pos _).le)
    linarith
  let q := Real.exp (-7)
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq : q ≤ 1 / 128 := by
    have he : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have h7 : (128 : ℝ) ≤ Real.exp 7 := by
      calc
        (128 : ℝ) = 2 ^ (7 : ℕ) := by norm_num
        _ ≤ (Real.exp 1) ^ (7 : ℕ) := pow_le_pow_left₀ (by norm_num) he _
        _ = _ := by rw [← Real.exp_nat_mul]; norm_num
    dsimp [q]
    rw [Real.exp_neg]
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h7
  have hgeom := hasSum_geometric_of_lt_one hq0 (show q < 1 by linarith)
  let f (n : ℕ) := ArithmeticFunction.vonMangoldt n * Real.exp (-(n : ℝ) / (1 / 8))
  have hterm (n : ℕ) : f n ≤ q ^ n := by
    have hΛ : ArithmeticFunction.vonMangoldt n ≤ Real.exp (n : ℝ) :=
      ArithmeticFunction.vonMangoldt_le_log.trans
        ((Real.log_le_self (Nat.cast_nonneg n)).trans (by linarith [Real.add_one_le_exp (n : ℝ)]))
    calc
      _ ≤ Real.exp (n : ℝ) * Real.exp (-(n : ℝ) / (1 / 8)) :=
        mul_le_mul_of_nonneg_right hΛ (Real.exp_pos _).le
      _ = q ^ n := by
        rw [← Real.exp_add, ← Real.exp_nat_mul]
        congr 1
        ring
  have hs : Summable f := hgeom.summable.of_nonneg_of_le
    (fun _ => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.exp_pos _).le) hterm
  have htotal : (∑' n, f n) ≤ 1 / 127 := by
    rw [← hs.sum_add_tsum_nat_add 1]
    simp only [Finset.sum_range_one, f, ArithmeticFunction.map_zero, zero_mul, zero_add]
    change (∑' n, f (n + 1)) ≤ _
    calc
      _ ≤ ∑' n, q ^ (n + 1) := ((summable_nat_add_iff 1).2 hs).tsum_le_tsum
        (fun n => hterm (n + 1)) ((summable_nat_add_iff 1).2 hgeom.summable)
      _ = (1 - q)⁻¹ * q := by simp_rw [pow_succ, tsum_mul_right, hgeom.tsum_eq]
      _ ≤ _ := by
        rw [mul_comm, ← div_eq_mul_inv, div_le_iff₀ (show 0 < 1 - q by linarith)]
        linarith
  have hhigh : centered (1 / 8) < -(1 / 16 : ℝ) := by
    change (∑' n, f n) - 1 / 8 < _
    linarith
  exact (hhigh.trans_le hlow).ne

def family : Registration arena (type_of% truncation_gap) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨truncation_gap, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro i
    exact ⟨(), (1 / 8 : ℝ), (1 / 16 : ℝ), centered_dependence⟩

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    truncation_gap (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Weil.Mertens.IntegratedExplicit.SparseMangoldt.Rounding.truncation_gap.audit
  realizationName :=
    `Reg.D5.S3.Weil.Mertens.IntegratedExplicit.SparseMangoldt.Rounding.Truncation.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => centered x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.Mertens.IntegratedExplicit.SparseMangoldt.Rounding
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "value", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Truncation

end Reg.D5.S3.Weil.Mertens.IntegratedExplicit.SparseMangoldt.Rounding
