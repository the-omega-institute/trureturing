import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Ring.ULift
import Mathlib.Algebra.Order.Ring.InjSurj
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

universe u

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℤ (fun _ => ℤ) (fun _ => ℤ)

private def capReadout (k : ℤ) : Realization signature :=
  realize signature (fun _ P Q => min P (Q + k)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law ρ := ∀ {R : Type u} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
      (P Q : ℤ) (_hP : 0 ≤ P) (_hQ : 0 ≤ Q) (_hPQ : 1 ≤ P + Q)
      {x y : R} (_hyx : y ≤ x),
    (∀ p q r : ℤ, |p| ≤ P → |q| ≤ Q →
      0 ≤ ((p : R) + (q : R)) ^ 2 + (r : R) ^ 2 +
        2 * (r : R) * ((p : R) * x + (q : R) * y)) ↔
    2 * (↑(min P Q) : R) * (x - y) ≤ 1 ∧
      (↑(ρ.readout () P Q) : R) * (x - y) ≤ 1 - y ∧
      (↑(min Q (P + 1)) : R) * (x - y) ≤ 1 + x

private theorem no_op_accepted : arena.{u}.Law (capReadout (1 + 0)) := by
  rw [add_zero]
  exact @integer_gram_unequal_cap_nonneg_iff.{u}

private theorem zero_offset_rejected : ¬ arena.{u}.Law (capReadout 0) := by
  intro law
  let : LinearOrder (ULift.{u} ℚ) := LinearOrder.lift' ULift.down ULift.down_injective
  let : IsStrictOrderedRing (ULift.{u} ℚ) :=
    Function.Injective.isStrictOrderedRing ULift.down rfl rfl
      (fun _ _ => rfl) (fun _ _ => rfl) Iff.rfl Iff.rfl
  have h := law (R := ULift.{u} ℚ) 2 1 (by norm_num) (by norm_num) (by norm_num)
    (x := ULift.up (3 / 4)) (y := ULift.up (1 / 4))
    (by change (1 / 4 : ℚ) ≤ 3 / 4; norm_num)
  have hbounds := h.mpr (by
    change 2 * (↑(min (2 : ℤ) 1) : ℚ) * (3 / 4 - 1 / 4) ≤ 1 ∧
      (↑(min (2 : ℤ) (1 + 0)) : ℚ) * (3 / 4 - 1 / 4) ≤ 1 - 1 / 4 ∧
      (↑(min (1 : ℤ) (2 + 1)) : ℚ) * (3 / 4 - 1 / 4) ≤ 1 + 3 / 4
    norm_num [min_def])
  have hnonneg := hbounds (-2) 1 1 (by norm_num) (by norm_num)
  change (0 : ℚ) ≤ ((-2 : ℚ) + 1) ^ 2 + 1 ^ 2 +
    2 * 1 * ((-2 : ℚ) * (3 / 4) + 1 * (1 / 4)) at hnonneg
  norm_num at hnonneg

def family : Registration arena.{u} (type_of% @integer_gram_unequal_cap_nonneg_iff.{u}) where
  actual := capReadout 1
  bridge := Iff.rfl
  variation := ⟨no_op_accepted.{u},
    ⟨capReadout 0, zero_offset_rejected.{u}⟩⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.{u}.Law (capReadout 1) (capReadout 0) zero_offset_rejected.{u}
  dependence := fun _ => ⟨2, 0, 1, by
    change min (2 : ℤ) (0 + 1) ≠ min 2 (1 + 1)
    norm_num [min_def]⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@integer_gram_unequal_cap_nonneg_iff.{u}) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.IntegerGramUnequalCap.unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.IntegerGramUnequalCap.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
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
    coordinates := #[4]
    readouts := #[{
      -- Inside the integer cast in the left operand of the middle inequality's product.
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body",
        "arg", "arg", "fn", "arg", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.AURICOmega.IntegerGramUnequalCap
