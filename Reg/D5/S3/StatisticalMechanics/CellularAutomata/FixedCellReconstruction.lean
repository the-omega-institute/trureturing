import D5.S3.StatisticalMechanics.CellularAutomata.FixedCellReconstruction
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.StatisticalMechanics.CellularAutomata.FixedCellReconstruction

open _root_.FixedCellReconstruction
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private def zeroCell : Cell := (0, 0, 0)

private def differentCell : Cell := (1, 0, 0)

private theorem cells_distinct : zeroCell ≠ differentCell := by
  intro equality
  exact (by decide : (0 : Frame) ≠ 1) (congrArg past equality)

namespace CellReadout

private abbrev Parameters := Σ _phase : Control ≃ Control, Σ _field : Frame, Control

private abbrev signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Parameters (fun _ => Cell) (fun _ => Cell)

private def actual : Realization signature :=
  realize signature (fun _ p => cellStep p.1 p.2.1 p.2.2) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => zeroCell) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (phase : Control ≃ Control) (e : Frame) (δ : Control) (h : Cell),
    let forward := R.readout () ⟨phase, e, δ⟩
    cellUndo phase e δ (forward h) = h ∧ forward (cellUndo phase e δ h) = h

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have first := (law (Equiv.refl _) 0 0 zeroCell).1
  have second := (law (Equiv.refl _) 0 0 differentCell).1
  exact cells_distinct (first.symm.trans second)

def family : Registration arena (type_of% cell_roundtrip) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨cell_roundtrip, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity _ actual erased erased_fails
  dependence := by
    intro role
    cases role
    refine ⟨⟨Equiv.refl _, 0, 0⟩, zeroCell, differentCell, ?_⟩
    intro same
    have first := (cell_roundtrip (Equiv.refl _) 0 0 zeroCell).1
    have second := (cell_roundtrip (Equiv.refl _) 0 0 differentCell).1
    exact cells_distinct (first.symm.trans ((congrArg (cellUndo (Equiv.refl _) 0 0) same).trans second))

noncomputable def audit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      cell_roundtrip (Realization signature) Unit Unit where
  unitName := `FixedCellReconstruction.cell_roundtrip.__information_unit
  realizationName := `Reg.D5.S3.StatisticalMechanics.CellularAutomata.FixedCellReconstruction.CellReadout.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p => cellStep p.1 p.2.1 p.2.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.CellularAutomata.FixedCellReconstruction
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CellReadout


namespace ChildReadout

private abbrev Parameters := Σ _phase : Control ≃ Control, Frame

private abbrev signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Parameters
    (fun _ => Cell × Cell) (fun _ => Cell × Cell)

private def actual : Realization signature :=
  realize signature (fun _ p => childStep p.1 p.2) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => (zeroCell, zeroCell)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (phase : Control ≃ Control) (e : Frame) (h : Cell × Cell),
    let forward := R.readout () ⟨phase, e⟩
    childUndo phase e (forward h) = h ∧ forward (childUndo phase e h) = h

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have first := (law (Equiv.refl _) 0 (zeroCell, zeroCell)).1
  have second := (law (Equiv.refl _) 0 (differentCell, zeroCell)).1
  exact cells_distinct (congrArg Prod.fst (first.symm.trans second))

def family : Registration arena (type_of% child_roundtrip) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨child_roundtrip, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity _ actual erased erased_fails
  dependence := by
    intro role
    cases role
    refine ⟨⟨Equiv.refl _, 0⟩, (zeroCell, zeroCell), (differentCell, zeroCell), ?_⟩
    intro same
    have first := (child_roundtrip (Equiv.refl _) 0 (zeroCell, zeroCell)).1
    have second := (child_roundtrip (Equiv.refl _) 0 (differentCell, zeroCell)).1
    have equality := first.symm.trans ((congrArg (childUndo (Equiv.refl _) 0) same).trans second)
    exact cells_distinct (congrArg Prod.fst equality)

noncomputable def audit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      child_roundtrip (Realization signature) Unit Unit where
  unitName := `FixedCellReconstruction.child_roundtrip.__information_unit
  realizationName := `Reg.D5.S3.StatisticalMechanics.CellularAutomata.FixedCellReconstruction.ChildReadout.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p => childStep p.1 p.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.CellularAutomata.FixedCellReconstruction
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ChildReadout

namespace WorldReadout

private abbrev Parameters :=
  Σ ι : Type, Σ _phase : Control ≃ Control, Σ _mix : (ι → Frame) → ι → Frame, ι → Control

private abbrev signature : Signature where
  Params := Parameters
  State p := World p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := World p.1
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature :=
  realize signature
    (fun _ p => worldStep p.2.1 p.2.2.1 p.2.2.2) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ _ => zeroCell) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {ι : Type} (phase : Control ≃ Control)
    (mix : (ι → Frame) → ι → Frame) (δ : ι → Control) (w : World ι),
    let forward := R.readout () ⟨ι, phase, mix, δ⟩
    worldUndo phase mix δ (forward w) = w ∧ forward (worldUndo phase mix δ w) = w

private def zeroWorld : World Unit := fun _ => zeroCell

private def differentWorld : World Unit := fun _ => differentCell

private def mixer : (Unit → Frame) → Unit → Frame := fun _ _ => 0

private def rewrite : Unit → Control := fun _ => 0

private theorem worlds_distinct : zeroWorld ≠ differentWorld := by
  intro equality
  exact cells_distinct (congrFun equality ())

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have first := (law (Equiv.refl _) mixer rewrite zeroWorld).1
  have second := (law (Equiv.refl _) mixer rewrite differentWorld).1
  exact worlds_distinct (first.symm.trans second)

def family : Registration arena (type_of% @world_roundtrip) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@world_roundtrip, erased, erased_fails⟩
  sensitivity := by
    constructor
    · intro role
      exact ⟨erased, fun other distinct => (distinct (Subsingleton.elim other role)).elim,
        rfl, erased_fails⟩
    · intro anchor
      exact nomatch anchor
  dependence := by
    intro role
    cases role
    refine ⟨⟨Unit, Equiv.refl _, mixer, rewrite⟩, zeroWorld, differentWorld, ?_⟩
    intro same
    have first := (world_roundtrip (Equiv.refl _) mixer rewrite zeroWorld).1
    have second := (world_roundtrip (Equiv.refl _) mixer rewrite differentWorld).1
    exact worlds_distinct
      (first.symm.trans ((congrArg (worldUndo (Equiv.refl _) mixer rewrite) same).trans second))

noncomputable def audit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@world_roundtrip) (Realization signature) Unit Unit where
  unitName := `FixedCellReconstruction.world_roundtrip.__information_unit
  realizationName := `Reg.D5.S3.StatisticalMechanics.CellularAutomata.FixedCellReconstruction.WorldReadout.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ p => worldStep p.2.1 p.2.2.1 p.2.2.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.CellularAutomata.FixedCellReconstruction
    definition := none
    coordinates := #[0, 1, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end WorldReadout

end Reg.D5.S3.StatisticalMechanics.CellularAutomata.FixedCellReconstruction
