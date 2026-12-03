import D5.S0.FiniteGeometry.TriangularLatticeTwelveColoring
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

/-! Audit of the color readout in the palette-size characterization. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S0.FiniteGeometry.TriangularLatticeTwelveColoring

open _root_.D5.S0.FiniteGeometry.TriangularLatticeTwelveColoring
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

abbrev signature : Signature where
  Params := Σ k : ℕ, Point → Fin k
  State _ := Point
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Fin p.1
  Anchor := Empty
  finiteAnchor := inferInstance

private def origin : Point := ⟨(0, 0), by decide⟩

def actual : Realization signature :=
  realize signature (fun _ p x => p.2 x) (fun e => nomatch e)

def constantAtOrigin : Realization signature :=
  realize signature (fun _ p _ => p.2 origin) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := IsLeast {k : ℕ | ∃ c : Point → Fin k,
    Proper (fun x => R.readout () ⟨k, c⟩ x)} 4

private theorem constantAtOrigin_fails : ¬ arena.Law constantAtOrigin := by
  rintro ⟨⟨color, proper⟩, _⟩
  have one_color : Proper (fun _ => (0 : Fin 1)) := by
    intro p q r hpq hpr hqr hd₁ hd₂ _
    exact proper p q r hpq hpr hqr hd₁ hd₂ ⟨rfl, rfl⟩
  exact (by decide : ¬ 4 ≤ 1) (result.2 ⟨_, one_color⟩)

def family : Registration arena (type_of% (@result)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result, constantAtOrigin, constantAtOrigin_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨constantAtOrigin, ?_, rfl, constantAtOrigin_fails⟩
      intro j hj
      exact (hj (Subsingleton.elim _ _)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro _
    refine ⟨⟨2, fun p => if p.val.1 = 0 then 0 else 1⟩, origin, ⟨(1, 0), by decide⟩, ?_⟩
    change (0 : Fin 2) ≠ 1
    decide

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0} (@result)
    (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.TriangularLatticeTwelveColoring.result.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.TriangularLatticeTwelveColoring.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p x => p.2 x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.TriangularLatticeTwelveColoring
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["fn", "arg", "arg", "body", "arg", "body", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S0.FiniteGeometry.TriangularLatticeTwelveColoring
