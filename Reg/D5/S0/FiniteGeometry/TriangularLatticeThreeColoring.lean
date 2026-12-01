import D5.S0.FiniteGeometry.TriangularLatticeThreeColoring
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

/-! Source-bound audit of the first color observation in the nine-row obstruction. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S0.FiniteGeometry.TriangularLatticeThreeColoring

open _root_.D5.S0.FiniteGeometry.TriangularLatticeThreeColoring
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

abbrev signature : Signature where
  Params := Point → Fin 3
  State _ := Point
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Fin 3
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ color p => color p) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

/-- The readout observes the left color in the first color equality.
All other operands and the original quantifiers stay in the law. -/
abbrev arena : Arena where
  signature := signature
  Law R := ∀ color : Point → Fin 3,
    ∃ p q r : Point,
      p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
      R.readout () color p = color q ∧ color p = color r ∧
      dist (embed p) (embed q) = dist (embed p) (embed r) ∧
      dist (embed p) (embed q) = dist (embed q) (embed r)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨_, _, _, _, _, _, hcolor, _, _, _⟩ := h (fun _ => 0)
  exact (by decide : (1 : Fin 3) ≠ 0) hcolor

def family : Registration arena (type_of% (@result)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j hj
      exact (hj (Subsingleton.elim _ _)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro _
    refine ⟨fun p => if p.val.1 = 0 then 0 else 1,
      ⟨(0, 0), by decide⟩, ⟨(1, 0), by decide⟩, ?_⟩
    change (0 : Fin 3) ≠ 1
    decide

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0} (@result)
    (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.TriangularLatticeThreeColoring.result.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.TriangularLatticeThreeColoring.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ color p => color p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.TriangularLatticeThreeColoring
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "arg", "body", "arg", "body", "arg", "body",
        "arg", "arg", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S0.FiniteGeometry.TriangularLatticeThreeColoring
