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
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature :=
  realize signature (fun _ _ G => Nat.card G) (fun e => nomatch e)

private def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R :=
    ∃ (G H : Type) (_ : Group G) (_ : Group H) (_ : Finite G) (_ : Finite H),
      R.readout () () G = 6561 ∧ R.readout () () H = 6561 ∧ ¬ Nonempty (G ≃* H) ∧
        ∃ f : G ≃ H, f 1 = 1 ∧
          (∀ x y : G, f (x * y * x⁻¹) = f x * f y * (f x)⁻¹) ∧
          (∀ (x : G) (n : ℤ), f (x ^ n) = f x ^ n)

private theorem zero_fails : ¬ arena.Law zeroReadout := by
  rintro ⟨_, _, _, _, _, _, h, _⟩
  exact (by decide : (0 : ℕ) ≠ 6561) h

def cardinalityEvidence : Registration arena (type_of% (@question_3_4)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨question_3_4, zeroReadout, zero_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨zeroReadout, ?_, rfl, zero_fails⟩
      intro j hj
      exact (hj (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := by
    rintro ⟨⟩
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
