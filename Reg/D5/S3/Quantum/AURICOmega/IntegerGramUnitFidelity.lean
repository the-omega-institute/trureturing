import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic.Linarith
import D5.S3.Quantum.AURICOmega.IntegerGramUnitFidelity

/-!
Audit the scaled gap and the minimum reading in the bounded integer Gram tests.
The interventions raise the cap in the scaled readout and shift both readings down in
the minimum readout. Zero adjustment recovers the original law in both cases.
-/

namespace Reg.D5.S3.Quantum.AURICOmega.IntegerGramUnitFidelity

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.IntegerGramUnitFidelity
  (exists_integer_gram_gap_iff integer_gram_nonneg_iff)
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℤ (fun _ => ℚ) (fun _ => ℚ)

private def actual : Realization signature :=
  realize signature (fun _ B d => 2 * (B : ℚ) * d) (fun e => nomatch e)

private def raisedCap (extra : ℕ) : Realization signature :=
  realize signature (fun _ B d => 2 * ((B + (extra : ℤ) : ℤ) : ℚ) * d)
    (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (B : ℤ) (_hB : 0 < B) (d : ℚ),
    (∃ a b : ℚ, 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1 ∧ |a - b| = d ∧
      ∀ p q r : ℤ, |p| ≤ B → |q| ≤ B → |r| ≤ B →
        0 ≤ ((p : ℚ) + (q : ℚ)) ^ 2 + (r : ℚ) ^ 2 +
          2 * (r : ℚ) * ((p : ℚ) * a + (q : ℚ) * b)) ↔
    0 ≤ d ∧ R.readout () B d ≤ 1

private theorem actual_law : arena.Law actual :=
  @exists_integer_gram_gap_iff

private theorem raised_cap_law_iff (extra : ℕ) : arena.Law (raisedCap extra) ↔ extra = 0 := by
  constructor
  · intro h
    have hB : (0 : ℤ) < 1 := by norm_num
    have attainable := (exists_integer_gram_gap_iff 1 hB (1 / 2)).mpr (by norm_num)
    have bound := ((h 1 hB (1 / 2)).mp attainable).2
    change (2 : ℚ) * ((1 + (extra : ℤ) : ℤ) : ℚ) * (1 / 2) ≤ 1 at bound
    push_cast at bound
    have hExtra : (extra : ℚ) ≤ 0 := by linarith only [bound]
    exact Nat.eq_zero_of_le_zero (by exact_mod_cast hExtra)
  · rintro rfl B hB d
    simpa only [raisedCap, realize, Nat.cast_zero, add_zero] using
      exists_integer_gram_gap_iff B hB d

private theorem raised_cap_rejected : ¬ arena.Law (raisedCap 1) :=
  fun h => Nat.one_ne_zero ((raised_cap_law_iff 1).mp h)

def family : Registration arena (type_of% @exists_integer_gram_gap_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨actual_law, ⟨raisedCap 1, raised_cap_rejected⟩⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.Law actual (raisedCap 1)
      raised_cap_rejected
  dependence := fun _ => ⟨1, 0, 1, by
    change (2 : ℚ) * (1 : ℤ) * 0 ≠ 2 * (1 : ℤ) * 1
    norm_num⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_integer_gram_gap_iff) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.IntegerGramUnitFidelity.unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.IntegerGramUnitFidelity.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ B d => 2 * (B : ℚ) * d) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.IntegerGramUnitFidelity
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev minimumSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℚ (fun _ => ℚ) (fun _ => ℚ)

private def minimumActual : Realization minimumSignature :=
  realize minimumSignature (fun _ a b => min a b) (fun e => nomatch e)

-- Translating both readings by the same amount preserves their gap.
private def shiftedMinimum (shift : ℚ) : Realization minimumSignature :=
  realize minimumSignature (fun _ a b => min a b - shift) (fun e => nomatch e)

private abbrev minimumArena : Arena where
  signature := minimumSignature
  Law R := ∀ (B : ℤ) (_hB : 0 < B) (a b : ℚ),
    (∀ p q r : ℤ, |p| ≤ B → |q| ≤ B → |r| ≤ B →
      0 ≤ ((p : ℚ) + (q : ℚ)) ^ 2 + (r : ℚ) ^ 2 +
        2 * (r : ℚ) * ((p : ℚ) * a + (q : ℚ) * b)) ↔
    2 * (B : ℚ) * |a - b| ≤ 1 ∧ (B : ℚ) * |a - b| ≤ 1 - R.readout () a b ∧
      (B : ℚ) * |a - b| ≤ 1 + max a b

private theorem minimum_actual_law : minimumArena.Law minimumActual :=
  @integer_gram_nonneg_iff

private theorem shifted_minimum_law_iff {shift : ℚ} (hs : 0 ≤ shift) :
    minimumArena.Law (shiftedMinimum shift) ↔ shift = 0 := by
  constructor
  · intro h
    by_contra! hne
    have hpos : 0 < shift := lt_of_le_of_ne hs (Ne.symm hne)
    have hB : (0 : ℤ) < 1 := by norm_num
    -- Equal readings just above one pass the modified upper facet only.
    have hprobe := (h 1 hB (1 + shift) (1 + shift)).mpr (by
      change (2 : ℚ) * 1 * |1 + shift - (1 + shift)| ≤ 1 ∧
        (1 : ℚ) * |1 + shift - (1 + shift)| ≤ 1 - (min (1 + shift) (1 + shift) - shift) ∧
        (1 : ℚ) * |1 + shift - (1 + shift)| ≤ 1 + max (1 + shift) (1 + shift)
      simp only [sub_self, abs_zero, mul_zero, min_self, max_self]
      exact ⟨by norm_num, by linarith only, by linarith only [hs]⟩)
    have bound := ((integer_gram_nonneg_iff 1 hB (1 + shift) (1 + shift)).mp hprobe).2.1
    simp only [sub_self, abs_zero, mul_zero, min_self] at bound
    linarith only [hpos, bound]
  · rintro rfl B hB a b
    simpa only [shiftedMinimum, realize, sub_zero] using integer_gram_nonneg_iff B hB a b

private theorem shifted_minimum_rejected : ¬ minimumArena.Law (shiftedMinimum (1 / 4)) :=
  fun h => (by norm_num : (1 / 4 : ℚ) ≠ 0) ((shifted_minimum_law_iff (by norm_num)).mp h)

def minimumFamily : Registration minimumArena (type_of% @integer_gram_nonneg_iff) where
  actual := minimumActual
  bridge := Iff.rfl
  variation := ⟨minimum_actual_law, ⟨shiftedMinimum (1 / 4), shifted_minimum_rejected⟩⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity minimumArena.Law
    minimumActual (shiftedMinimum (1 / 4)) shifted_minimum_rejected
  dependence := fun _ => ⟨1, 0, 1, by
    change min (1 : ℚ) 0 ≠ min 1 1
    rw [min_eq_right zero_le_one, min_self]
    norm_num⟩

def minimumAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@integer_gram_nonneg_iff) (Realization minimumSignature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.IntegerGramUnitFidelity.minimumUnit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.IntegerGramUnitFidelity.minimumFamily
  realizationSource := none
  generated := false
  arena := .source ⟨minimumArena⟩
  objectArena := .source ⟨minimumArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source minimumArena ⟨minimumFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize minimumSignature (fun _ a b => min a b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.IntegerGramUnitFidelity
    definition := none
    coordinates := #[2]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg", "fn", "arg", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.AURICOmega.IntegerGramUnitFidelity
