import D5.S3.Analytic.Asymptotics.PrimeDigits.ExplicitFormulaLimit
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

open Set Filter LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Hyman
open scoped Topology

namespace Reg.D5.S3.Analytic.Asymptotics.PrimeDigits.ExplicitFormulaLimit

noncomputable section

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ × ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ p => primeLeading p.1 p.2) (fun e => nomatch e)

def zeroCount : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R :=
    let count := R.readout () ()
    ∀ {d : ℕ}, 1 ≤ d → d ≤ 9 →
    Tendsto (fun k : ℕ => (k : ℝ) *
      (count (d, (10 : ℝ)^k) / (Nat.primeCounting ⌊(10 : ℝ)^k⌋₊ : ℝ) - 1 / 9))
      atTop (𝓝 (-centeredLogCoefficient d / Real.log 10))

private theorem zero_rejected : ¬ arena.Law zeroCount := by
  intro h
  have ht := h (d := 1) (by decide) (by decide)
  have he : ∀ k : ℕ, (k : ℝ) *
      (zeroCount.readout () () (1, (10 : ℝ)^k) /
        (Nat.primeCounting ⌊(10 : ℝ)^k⌋₊ : ℝ) - 1 / 9) = (k : ℝ) * (- (1 / 9)) := by
    intro k
    simp [zeroCount, realize]
  simp_rw [he] at ht
  have hbot : Tendsto (fun k : ℕ => (k : ℝ) * (- (1 / 9))) atTop atBot :=
    tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg (by norm_num)
  exact (not_tendsto_atBot_of_tendsto_nhds ht) hbot

private theorem count_depends : primeLeading 2 1 ≠ primeLeading 2 2 := by
  have hx : (2 : ℝ) ∈ digitSet 2 := mem_iUnion.mpr ⟨0, by norm_num [cell]⟩
  have h2 : Nat.Prime 2 := Nat.prime_two
  simp [primeLeading, Nat.count_succ, hx, h2]

def evidence : Registration arena (type_of% @primeLeading_complete_decade_limit) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨primeLeading_complete_decade_limit, zeroCount, zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual zeroCount zero_rejected
  dependence := by
    intro role
    cases role
    change ∃ (_ : Unit) (x y : ℕ × ℝ), primeLeading x.1 x.2 ≠ primeLeading y.1 y.2
    exact ⟨(), (2, 1), (2, 2), count_depends⟩

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@primeLeading_complete_decade_limit) (Realization signature) Unit Unit where
  unitName :=
    `Hyman.primeLeading_complete_decade_limit.__information_unit
  realizationName := `Reg.D5.S3.Analytic.Asymptotics.PrimeDigits.ExplicitFormulaLimit.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ p => primeLeading p.1 p.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Asymptotics.PrimeDigits.ExplicitFormulaLimit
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


end
end Reg.D5.S3.Analytic.Asymptotics.PrimeDigits.ExplicitFormulaLimit
