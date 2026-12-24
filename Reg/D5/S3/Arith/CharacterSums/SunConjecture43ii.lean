import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Arith.CharacterSums.SunConjecture43ii
import Reg.Support.DependentFamily

/-! The perimeter and area residues of integer right triangles. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Arith.CharacterSums.SunConjecture43ii

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

abbrev signature : Signature where
  Params := ℕ
  State _ := ℕ
  Role := Bool
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := ZMod p
  Anchor := Empty
  finiteAnchor := inferInstance

/-- Each role casts its exact natural-number operand at the given modulus. -/
def actual : Realization signature :=
  realize signature (fun _ p n => (n : ZMod p)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (p : ℕ) (_hp : p.Prime) (_hp31 : 31 < p),
    ∃ a b c : ℕ,
      0 < a ∧ a < b ∧ b < c ∧ c < p ∧ c ≤ 41 ∧
      a ^ 2 + b ^ 2 = c ^ 2 ∧ 2 * (a * b / 2) = a * b ∧
      (R.readout false p (a + b + c) ≠ 0 ∧ IsSquare (R.readout false p (a + b + c))) ∧
      (R.readout true p (a * b / 2) ≠ 0 ∧ IsSquare (R.readout true p (a * b / 2)))

/-- Geometric candidates retain all side bounds and the exact-area identity. -/
private structure TriangleAt37 where
  a : ℕ
  b : ℕ
  c : ℕ
  admissible : 0 < a ∧ a < b ∧ b < c ∧ c < 37 ∧ c ≤ 41 ∧
    a ^ 2 + b ^ 2 = c ^ 2 ∧ 2 * (a * b / 2) = a * b

private def TriangleAt37.operand (t : TriangleAt37) (role : Bool) : ℕ :=
  if role then t.a * t.b / 2 else t.a + t.b + t.c

private def firstAt37 : TriangleAt37 := ⟨6, 8, 10, by decide⟩

private def secondAt37 : TriangleAt37 := ⟨5, 12, 13, by decide⟩

/-- At 37, replace the selected reading by that of the first triangle. -/
def rejected (role : Bool) : Realization signature :=
  realize signature (fun i p n =>
    if i = role ∧ p = 37 then (firstAt37.operand i : ZMod p) else actual.readout i p n)
    (fun e => nomatch e)

private theorem rejected_negative (role : Bool) : ¬ arena.Law (rejected role) := by
  intro h
  obtain ⟨a, b, c, -, -, -, -, -, -, -, hperimeter, harea⟩ := h 37 (by decide) (by decide)
  have hn : ¬ IsSquare (24 : ZMod 37) := by
    rw [isSquare_iff_exists_mul_self]
    decide
  cases role
  · apply hn
    simpa [rejected, realize, firstAt37, TriangleAt37.operand] using hperimeter.2
  · apply hn
    simpa [rejected, realize, firstAt37, TriangleAt37.operand] using harea.2

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨37, firstAt37.operand role, secondAt37.operand role, ?_⟩
  cases role <;> decide

def realization : Registration arena
    (type_of% (@_root_.SunConjecture43ii.exists_pythagorean_triangle)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.SunConjecture43ii.exists_pythagorean_triangle,
    rejected false, rejected_negative false⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected i, ?_, rfl, rejected_negative i⟩
      intro j hj
      funext p n
      simp [rejected, realize, hj]
    · intro e
      exact nomatch e
  dependence := actual_dependence

def exists_pythagorean_triangle_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@_root_.SunConjecture43ii.exists_pythagorean_triangle)
      (Realization signature) Unit Unit where
  unitName := `SunConjecture43ii.exists_pythagorean_triangle.__information_unit
  realizationName := `Reg.D5.S3.Arith.CharacterSums.SunConjecture43ii.realization
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨realization⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p n => (n : ZMod p)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.CharacterSums.SunConjecture43ii
    definition := none
    coordinates := #[0]
    readouts := #[
      { path := #["body", "body", "body", "arg", "body", "arg", "body", "arg", "body", "arg",
          "arg", "arg", "arg", "arg", "arg", "arg", "fn", "arg", "fn", "arg", "fn", "arg"],
        stateBinder := 0, functionOperand := false,
        stateOperand := some #["arg"], booleanPredicate := false },
      { path := #["body", "body", "body", "arg", "body", "arg", "body", "arg", "body", "arg",
          "arg", "arg", "arg", "arg", "arg", "arg", "arg", "fn", "arg", "fn", "arg"],
        stateBinder := 0, functionOperand := false,
        stateOperand := some #["arg"], booleanPredicate := false }
    ] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Arith.CharacterSums.SunConjecture43ii
