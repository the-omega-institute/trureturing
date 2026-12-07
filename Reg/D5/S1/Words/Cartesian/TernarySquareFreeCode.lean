import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S1.Words.Cartesian.TernarySquareFreeCode

/-! Source registrations for the ternary code and ordered Cartesian-tree observations. -/

namespace Reg.D5.S1.Words.Cartesian.TernarySquareFreeCode

open _root_.D5.S1.Words.Cartesian.TernarySquareFreeCode
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev comparisonSignature (X Y : Type) : Signature where
  Params := Unit
  State := fun _ => X
  Role := Bool
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ _ => Y
  Anchor := Empty
  finiteAnchor := inferInstance

private def replaceRole {X Y : Type} (actual : Realization (comparisonSignature X Y))
    (role : Bool) (replacement : X → Y) : Realization (comparisonSignature X Y) :=
  realize (comparisonSignature X Y)
    (fun i p x => if i = role then replacement x else actual.readout i p x) actual.anchor

private theorem comparisonSensitivity {X Y : Type}
    (law : Realization (comparisonSignature X Y) → Prop)
    (actual : Realization (comparisonSignature X Y)) (replacement : Bool → X → Y)
    (fails : ∀ i, ¬ law (replaceRole actual i (replacement i))) :
    Sensitivity ⟨comparisonSignature X Y, law⟩ actual := by
  constructor
  · intro i
    refine ⟨replaceRole actual i (replacement i), ?_, rfl, fails i⟩
    intro j hj
    funext p x
    simp [replaceRole, realize, hj]
  · intro anchor
    exact nomatch anchor

private abbrev CodeReadout := comparisonSignature Letter (Fin 6 → Letter)

private def codeActual : Realization CodeReadout :=
  realize CodeReadout (fun _ _ a => code a) (fun e => nomatch e)

private def codeReplacement (i : Bool) : Letter → Fin 6 → Letter :=
  fun _ => if i then code 0 else code 1

private abbrev codeArena : Arena where
  signature := CodeReadout
  Law R := ∀ a b : Letter, R.readout false () a = R.readout true () b → a = b

private theorem codeReplacementFails (i : Bool) :
    ¬ codeArena.Law (replaceRole codeActual i (codeReplacement i)) := by
  intro h
  apply (by decide : (0 : Letter) ≠ 1)
  apply h 0 1
  cases i <;> rfl

def codeFamily : Registration codeArena (type_of% (@code_injective)) where
  actual := codeActual
  bridge := Iff.rfl
  variation :=
    ⟨code_injective, replaceRole codeActual false (codeReplacement false),
      codeReplacementFails false⟩
  sensitivity := comparisonSensitivity codeArena.Law codeActual codeReplacement codeReplacementFails
  dependence := by
    intro _
    exact ⟨(), 0, 1, fun equal => (by decide : (0 : Letter) ≠ 1) (code_injective 0 1 equal)⟩

def codeAudit : Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@code_injective) (Realization CodeReadout) Unit True where
  unitName := `D5.S1.Words.Cartesian.TernarySquareFreeCode.code_injective.__information_unit
  realizationName := `Reg.D5.S1.Words.Cartesian.TernarySquareFreeCode.codeFamily
  realizationSource := none
  generated := false
  arena := .source ⟨codeArena⟩
  objectArena := .source ⟨codeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source codeArena ⟨codeFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize CodeReadout (fun _ _ a => code a) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Words.Cartesian.TernarySquareFreeCode
    definition := none
    coordinates := #[]
    readouts := #[
      { path := #["body", "body", "domain", "fn", "arg"], stateBinder := 0
        stateOperand := some #["arg"], functionOperand := false, booleanPredicate := false },
      { path := #["body", "body", "domain", "arg"], stateBinder := 0
        stateOperand := some #["arg"], functionOperand := false, booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev TreeReadout := comparisonSignature Word (Nat → Nat → Shape)

private def treeActual : Realization TreeReadout :=
  realize TreeReadout (fun _ _ x => cartesian x) (fun e => nomatch e)

/-- Shift the selected observation onto the interval observed by the other role. -/
private def treeReplacement (i : Bool) (x : Word) (start length : Nat) : Shape :=
  cartesian x (if i then start - length else start + length) length

private theorem treeReplacementCoincides (role : Bool) (x : Word) (i h : Nat) :
    (replaceRole treeActual role (treeReplacement role)).readout false () x i h =
      (replaceRole treeActual role (treeReplacement role)).readout true () x (i + h) h := by
  cases role
  · rfl
  · simp [replaceRole, realize, treeActual, treeReplacement]

private theorem treeDependence : ObservationalDependence TreeReadout treeActual := by
  intro _
  let x : Word := fun _ => 0
  let y : Word := fun n => if n = 0 then 1 else 0
  have separated : cartesian x 0 2 ≠ cartesian y 0 2 := by decide +kernel
  exact ⟨(), x, y, fun same => separated (congrFun (congrFun same 0) 2)⟩

private abbrev universalArena : Arena where
  signature := TreeReadout
  Law R := ∀ s : Word, Squarefree s → ∀ i h : Nat, 3 ≤ h →
    R.readout false () (encode s) i h ≠ R.readout true () (encode s) (i + h) h

private theorem universalReplacementFails (i : Bool) :
    ¬ universalArena.Law (replaceRole treeActual i (treeReplacement i)) := by
  intro h
  exact h squarefreeSource.val squarefreeSource.property 0 3 (by decide)
    (treeReplacementCoincides i _ 0 3)

def universalFamily : Registration universalArena (type_of% (@universal_width_six)) where
  actual := treeActual
  bridge := Iff.rfl
  variation := ⟨universal_width_six, replaceRole treeActual false (treeReplacement false),
    universalReplacementFails false⟩
  sensitivity :=
    comparisonSensitivity universalArena.Law treeActual treeReplacement universalReplacementFails
  dependence := treeDependence

def universalAudit : Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@universal_width_six) (Realization TreeReadout) Unit True where
  unitName := `D5.S1.Words.Cartesian.TernarySquareFreeCode.universal_width_six.__information_unit
  realizationName := `Reg.D5.S1.Words.Cartesian.TernarySquareFreeCode.universalFamily
  realizationSource := none
  generated := false
  arena := .source ⟨universalArena⟩
  objectArena := .source ⟨universalArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source universalArena ⟨universalFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize TreeReadout (fun _ _ x => cartesian x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Words.Cartesian.TernarySquareFreeCode
    definition := none
    coordinates := #[]
    readouts := #[
      { path := #["body", "body", "body", "body", "body", "fn", "arg", "fn", "fn"]
        stateBinder := 0, stateOperand := some #["arg"], functionOperand := false
        booleanPredicate := false },
      { path := #["body", "body", "body", "body", "body", "arg", "fn", "fn"]
        stateBinder := 0, stateOperand := some #["arg"], functionOperand := false
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev witnessArena : Arena where
  signature := TreeReadout
  Law R := ∃ x : Word, ∀ i h : Nat, 3 ≤ h →
    R.readout false () x i h ≠ R.readout true () x (i + h) h

private theorem witnessReplacementFails (i : Bool) :
    ¬ witnessArena.Law (replaceRole treeActual i (treeReplacement i)) := by
  rintro ⟨x, h⟩
  exact h 0 3 (by decide) (treeReplacementCoincides i x 0 3)

def witnessFamily : Registration witnessArena (type_of% (@shibata_ternary_witness)) where
  actual := treeActual
  bridge := Iff.rfl
  variation := ⟨shibata_ternary_witness, replaceRole treeActual false (treeReplacement false),
    witnessReplacementFails false⟩
  sensitivity :=
    comparisonSensitivity witnessArena.Law treeActual treeReplacement witnessReplacementFails
  dependence := treeDependence

def witnessAudit : Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@shibata_ternary_witness) (Realization TreeReadout) Unit True where
  unitName := `D5.S1.Words.Cartesian.TernarySquareFreeCode.shibata_ternary_witness.__information_unit
  realizationName := `Reg.D5.S1.Words.Cartesian.TernarySquareFreeCode.witnessFamily
  realizationSource := none
  generated := false
  arena := .source ⟨witnessArena⟩
  objectArena := .source ⟨witnessArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source witnessArena ⟨witnessFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize TreeReadout (fun _ _ x => cartesian x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Words.Cartesian.TernarySquareFreeCode
    definition := none
    coordinates := #[]
    readouts := #[
      { path := #["arg", "body", "body", "body", "body", "fn", "arg", "fn", "fn"]
        stateBinder := 0, stateOperand := some #["arg"], functionOperand := false
        booleanPredicate := false },
      { path := #["arg", "body", "body", "body", "body", "arg", "fn", "fn"]
        stateBinder := 0, stateOperand := some #["arg"], functionOperand := false
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S1.Words.Cartesian.TernarySquareFreeCode
