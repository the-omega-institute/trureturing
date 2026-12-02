import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Quantum.Dynamics.CafaroSchneelochTriangleRefutation

set_option autoImplicit false

noncomputable section

namespace Reg.D5.S3.Quantum.Dynamics.CafaroSchneelochTriangleRefutation

open _root_.D5.S3.ConceptDynamics.InformationEscape
open _root_.D5.S3.Quantum.Dynamics.CafaroSchneelochTriangleRefutation

abbrev figuresSignature : DependentFamily.Signature where
  Params := Unit
  State := fun _ => Fin 3
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ _ => ℝ × ℝ × ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actualFigures : DependentFamily.Realization figuresSignature :=
  DependentFamily.realize figuresSignature (fun _ _ i => segmentFigures i) (fun e => nomatch e)

def erasedFigures : DependentFamily.Realization figuresSignature :=
  DependentFamily.realize figuresSignature (fun _ _ _ => (0, 0, 0)) (fun e => nomatch e)

abbrev figuresArena : DependentFamily.Arena where
  signature := figuresSignature
  Law := fun R => ∀ i : Fin 3, R.readout () () i = expectedFigures i

private theorem erasedFails : ¬ figuresArena.Law erasedFigures := by
  intro bad
  have eq := congrArg Prod.fst (bad 0)
  change (0 : ℝ) = 59 / 280 at eq
  norm_num at eq

def figuresFamily : DependentFamily.Registration figuresArena
    (∀ i : Fin 3, segmentFigures i = expectedFigures i) where
  actual := actualFigures
  bridge := Iff.rfl
  variation := ⟨exactFigures, erasedFigures, erasedFails⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨erasedFigures, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, erasedFails⟩
    · intro e
      exact nomatch e
  dependence := by
    intro i
    cases i
    refine ⟨(), 0, 1, ?_⟩
    intro equal
    change segmentFigures 0 = segmentFigures 1 at equal
    rw [exactFigures, exactFigures] at equal
    have rows := congrArg Prod.fst equal
    change (59 : ℝ) / 280 = 59 / 1120 at rows
    norm_num at rows

def figuresRegistration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@exactFigures) (DependentFamily.Realization figuresSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Dynamics.CafaroSchneelochTriangleRefutation.exactFigures.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Dynamics.CafaroSchneelochTriangleRefutation.figuresFamily
  realizationSource := none
  generated := false
  arena := .source ⟨figuresArena⟩
  objectArena := .source ⟨figuresArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source figuresArena ⟨figuresFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (DependentFamily.realize figuresSignature (fun _ _ i => segmentFigures i)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.CafaroSchneelochTriangleRefutation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.Dynamics.CafaroSchneelochTriangleRefutation
