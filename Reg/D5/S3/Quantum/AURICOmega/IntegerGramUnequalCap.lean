import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic.NormNum
import D5.S3.Quantum.AURICOmega.IntegerGramUnequalCap

/-!
Audit the directional cap in the middle inequality of the unequal-cap Gram test.
The offset is one in the original test. Setting it to zero replaces the directional cap
by the symmetric cap already used in the first inequality.
-/

namespace Reg.D5.S3.Quantum.AURICOmega.IntegerGramUnequalCap

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.IntegerGramUnequalCap
  (integer_gram_unequal_cap_nonneg_iff)
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℤ (fun _ => ℤ) (fun _ => ℤ)

private def capReadout (k : ℤ) : Realization signature :=
  realize signature (fun _ P Q => min P (Q + k)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (P Q : ℤ) (_hP : 0 ≤ P) (_hQ : 0 ≤ Q) (_hPQ : 1 ≤ P + Q)
      {x y : ℚ} (_hyx : y ≤ x),
    (∀ p q r : ℤ, |p| ≤ P → |q| ≤ Q →
      0 ≤ ((p : ℚ) + (q : ℚ)) ^ 2 + (r : ℚ) ^ 2 +
        2 * (r : ℚ) * ((p : ℚ) * x + (q : ℚ) * y)) ↔
    2 * (↑(min P Q) : ℚ) * (x - y) ≤ 1 ∧
      (↑(R.readout () P Q) : ℚ) * (x - y) ≤ 1 - y ∧
      (↑(min Q (P + 1)) : ℚ) * (x - y) ≤ 1 + x

private theorem no_op_accepted : arena.Law (capReadout (1 + 0)) := by
  rw [add_zero]
  exact @integer_gram_unequal_cap_nonneg_iff

private theorem zero_offset_rejected : ¬ arena.Law (capReadout 0) := by
  intro law
  have h := law 2 1 (by norm_num) (by norm_num) (by norm_num)
    (x := 3 / 4) (y := 1 / 4) (by norm_num)
  have hbounds := h.mpr (by norm_num [capReadout, realize, min_def])
  have hvalue :
      ((-2 : ℚ) + 1) ^ 2 + 1 ^ 2 + 2 * 1 * ((-2 : ℚ) * (3 / 4) + 1 * (1 / 4)) =
        -1 / 2 := by norm_num
  have hnonneg := hbounds (-2) 1 1 (by norm_num) (by norm_num)
  have hnegative : ¬ (0 : ℚ) ≤ -1 / 2 := by norm_num
  exact hnegative (by
    simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_one, hvalue] using hnonneg)

def family : Registration arena (type_of% @integer_gram_unequal_cap_nonneg_iff) where
  actual := capReadout 1
  bridge := Iff.rfl
  variation := ⟨by simpa only [add_zero] using no_op_accepted,
    ⟨capReadout 0, zero_offset_rejected⟩⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law (capReadout 1) (capReadout 0) zero_offset_rejected
  dependence := fun _ => ⟨2, 0, 1, by
    change min (2 : ℤ) (0 + 1) ≠ min 2 (1 + 1)
    norm_num [min_def]⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@integer_gram_unequal_cap_nonneg_iff) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.IntegerGramUnequalCap.unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.IntegerGramUnequalCap.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ P Q => min P (Q + 1)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.IntegerGramUnequalCap
    definition := none
    coordinates := #[0]
    readouts := #[{
      -- Inside the integer cast in the left operand of the middle inequality's product.
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "fn", "arg", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.AURICOmega.IntegerGramUnequalCap
