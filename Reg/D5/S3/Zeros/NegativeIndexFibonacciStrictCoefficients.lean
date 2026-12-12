import D5.S3.Zeros.NegativeIndexFibonacciStrictCoefficients
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source-bound registrations for the pointwise and summed strict coefficient bounds. -/

namespace Reg.D5.S3.Zeros.NegativeIndexFibonacciStrictCoefficients

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Zeros.NegativeIndexFibonacciStrictCoefficients (A B b m L
  A_add_B_mul_m_le sum_L_le)
open scoped BigOperators

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

private theorem L_three_one_one : L 3 1 1 = (5 : ℝ) / 12 := by
  change ((Nat.factorial 1 : ℝ) * ((1 : ℕ) : ℝ) ^ (3 * 1 : ℕ) /
    (Nat.factorial (1 + 3 * 1) : ℝ)) * (1 + ((3 * 1 : ℕ) : ℝ) ^ 2 / ((1 : ℕ) : ℝ)) = _
  norm_num

namespace Pointwise

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature
    (Σ _ : ℕ, Σ _ : ℕ, ℕ) (fun _ => ℕ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ p i =>
    A p.1 p.2.1 p.2.2 i + B p.1 p.2.1 p.2.2 i * m p.1 p.2.1 p.2.2 i)
    (fun e => nomatch e)

def constantOne : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {k q r i : ℕ} (_hk : 3 ≤ k) (_hr : 1 ≤ r) (_hrk : r < k)
    (_hi : 1 ≤ i) (_hactive : r + (k + 1) * i ≤ q), R.readout () ⟨k, q, r⟩ i ≤ L k r i

private theorem constant_one_rejected : ¬ arena.Law constantOne := by
  intro h
  have hbad := h (k := 3) (q := 5) (r := 1) (i := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  change (1 : ℝ) ≤ L 3 1 1 at hbad
  rw [L_three_one_one] at hbad
  norm_num at hbad

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨⟨3, 5, 1⟩, 0, 1, ?_⟩
  change A 3 5 1 0 + B 3 5 1 0 * m 3 5 1 0 ≠ A 3 5 1 1 + B 3 5 1 1 * m 3 5 1 1
  have hzero : A 3 5 1 0 + B 3 5 1 0 * m 3 5 1 0 = 1 := by
    norm_num [A, B, b, m, Nat.choose]
  have hone : A 3 5 1 1 + B 3 5 1 1 * m 3 5 1 1 = (17 : ℝ) / 256 := by
    norm_num [A, B, b, m, Nat.choose]
  rw [hzero, hone]
  norm_num

def source_registration : Registration arena (type_of% @A_add_B_mul_m_le) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@A_add_B_mul_m_le, constantOne, constant_one_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual constantOne constant_one_rejected
  dependence := dependence

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@A_add_B_mul_m_le) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Zeros.NegativeIndexFibonacciStrictCoefficients.Pointwise.unit
  realizationName := ``source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p i =>
    A p.1 p.2.1 p.2.2 i + B p.1 p.2.1 p.2.2 i * m p.1 p.2.1 p.2.2 i)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Zeros.NegativeIndexFibonacciStrictCoefficients
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      -- The left operand of ≤ follows four data binders and five guards.
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Pointwise

namespace Summed

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature
    (Σ _ : ℕ, ℕ) (fun _ => Finset ℕ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ kr s => ∑ i ∈ s, L kr.1 kr.2 i) (fun e => nomatch e)

def constantOne : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {k r : ℕ} (_hk : 3 ≤ k) (_hr₀ : 1 ≤ r) (_hr : r < k) (s : Finset ℕ)
    (_hs : ∀ i ∈ s, 1 ≤ i), R.readout () ⟨k, r⟩ s ≤ 77 / 95

private theorem constant_one_rejected : ¬ arena.Law constantOne := by
  intro h
  have hbad := h (k := 3) (r := 1) (by decide) (by decide) (by decide) ∅ (by simp)
  change (1 : ℝ) ≤ 77 / 95 at hbad
  norm_num at hbad

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨⟨3, 1⟩, ∅, {1}, ?_⟩
  change (∑ i ∈ (∅ : Finset ℕ), L 3 1 i) ≠ ∑ i ∈ ({1} : Finset ℕ), L 3 1 i
  simp only [Finset.sum_empty, Finset.sum_singleton, L_three_one_one]
  norm_num

def source_registration : Registration arena (type_of% @sum_L_le) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sum_L_le, constantOne, constant_one_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual constantOne constant_one_rejected
  dependence := dependence

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@sum_L_le) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Zeros.NegativeIndexFibonacciStrictCoefficients.Summed.unit
  realizationName := ``source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ kr s => ∑ i ∈ s, L kr.1 kr.2 i)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Zeros.NegativeIndexFibonacciStrictCoefficients
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      -- The left operand of ≤ is the whole sum, with s after the first three guards.
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Summed

end
end Reg.D5.S3.Zeros.NegativeIndexFibonacciStrictCoefficients
