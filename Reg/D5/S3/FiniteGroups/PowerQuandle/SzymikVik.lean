import LeanInformationAuditInterface.Contract.Registration
import D5.S3.FiniteGroups.PowerQuandle.SzymikVik
import Reg.Support.DependentFamily

/-! The two order constraints read the same cardinality function on the two carriers. -/

namespace Reg.D5.S3.FiniteGroups.PowerQuandle.SzymikVik

open _root_.D5.S3.FiniteGroups.PowerQuandle.SzymikVik
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false
noncomputable section

abbrev signature : Signature where
  Params := Unit
  State _ := Type
  Role := Bool
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature :=
  realize signature (fun _ _ G => Nat.card G) (fun e => nomatch e)

private def withoutRole (omitted : Bool) : Realization signature :=
  realize signature (fun role _ G => if role = omitted then 0 else Nat.card G)
    (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R :=
    ∃ (G H : Type) (_ : Group G) (_ : Group H) (_ : Finite G) (_ : Finite H),
      R.readout false () G = 6561 ∧ R.readout true () H = 6561 ∧ ¬ Nonempty (G ≃* H) ∧
        ∃ f : G ≃ H, f 1 = 1 ∧
          (∀ x y : G, f (x * y * x⁻¹) = f x * f y * (f x)⁻¹) ∧
          (∀ (x : G) (n : ℤ), f (x ^ n) = f x ^ n)

private theorem omitted_role_fails (omitted : Bool) : ¬ arena.Law (withoutRole omitted) := by
  have impossible : (0 : ℕ) ≠ 6561 := by decide
  rintro ⟨G, H, _, _, _, _, hG, hH, _⟩
  cases omitted
  · exact impossible (by simpa [withoutRole, realize] using hG)
  · exact impossible (by simpa [withoutRole, realize] using hH)

def cardinalityEvidence : Registration arena (type_of% (@question_3_4)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨question_3_4, withoutRole false, omitted_role_fails false⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨withoutRole i, ?_, rfl, omitted_role_fails i⟩
      intro j hj
      funext p G
      simp [actual, withoutRole, realize, hj]
    · intro e
      exact nomatch e
  dependence := by
    intro _
    exact ⟨(), Empty, Unit, by change Nat.card Empty ≠ Nat.card Unit; simp⟩

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@question_3_4) (Realization signature) (Type 1) Unit where
  unitName := `D5.S3.FiniteGroups.PowerQuandle.SzymikVik.question_3_4.__information_unit
  realizationName := `Reg.D5.S3.FiniteGroups.PowerQuandle.SzymikVik.cardinalityEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨cardinalityEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ G => Nat.card G) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.FiniteGroups.PowerQuandle.SzymikVik
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "body", "arg", "body", "arg", "body", "arg", "body", "arg", "body",
        "arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }, {
      path := #["arg", "body", "arg", "body", "arg", "body", "arg", "body", "arg", "body",
        "arg", "body", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.FiniteGroups.PowerQuandle.SzymikVik
