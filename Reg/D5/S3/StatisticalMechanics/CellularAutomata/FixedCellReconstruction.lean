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


namespace RewritePermission

private abbrev Parameters := Σ _phase : Control ≃ Control, Frame

private abbrev signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Parameters (fun _ => Control)
    (fun _ => Cell → Cell)

private def actual : Realization signature :=
  realize signature (fun _ p => cellStep p.1 p.2) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ _ => zeroCell) (fun e => nomatch e)

private theorem dependence_witness : ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨⟨Equiv.refl _, 0⟩, 0, 1, fun h => ?_⟩
  have same := congrArg (fun f : Cell → Cell => control (f zeroCell)) h
  exact (by decide : (0 : Control) ≠ 1) same

private abbrev exactArena : Arena where
  signature := signature
  Law R := ∀ (phase : Control ≃ Control) (e : Frame) (h s : Cell),
    let forward := R.readout () ⟨phase, e⟩
    (∃ δ : Control, forward δ h = s) ↔
      past s = current h ∧ current s = current (forward 0 h)

private theorem exact_erased_fails : ¬ exactArena.Law erased := by
  intro law
  let s : Cell := (0, 0, 1)
  obtain ⟨_, hs⟩ := (law (Equiv.refl _) 0 zeroCell s).2 ⟨rfl, rfl⟩
  exact (by decide : (0 : Control) ≠ 1) (congrArg control hs)

def exactFamily : Registration exactArena (type_of% permission_exact) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨permission_exact, erased, exact_erased_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity _ actual erased exact_erased_fails
  dependence := dependence_witness

private theorem constant_range_card {X Y : Type} (x : X) (v : Y) :
    Nat.card {y : Y // ∃ _ : X, v = y} = 1 := by
  let : Unique {y : Y // ∃ _ : X, v = y} :=
    { default := ⟨v, ⟨x, rfl⟩⟩
      uniq y := Subtype.ext y.property.choose_spec.symm }
  exact Nat.card_unique

private abbrev countArena : Arena where
  signature := signature
  Law R := ∀ (phase : Control ≃ Control) (e : Frame) (h : Cell),
    let forward := R.readout () ⟨phase, e⟩
    Nat.card Cell = 4096 ∧ Nat.card {s : Cell // past s = current h} = 512 ∧
      Nat.card {s : Cell // ∃ δ : Control, forward δ h = s} = 64 ∧
      Nat.card {s : Cell // current s = current h} = 512

private theorem count_erased_fails : ¬ countArena.Law erased := by
  intro law
  have hc := (law (Equiv.refl _) 0 zeroCell).2.2.1
  exact (by decide : (1 : Nat) ≠ 64) ((constant_range_card (0 : Control) zeroCell).symm.trans hc)

def countFamily : Registration countArena (type_of% permission_counts) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨permission_counts, erased, count_erased_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity _ actual erased count_erased_fails
  dependence := dependence_witness

private abbrev WorldParameters :=
  Σ K : Nat, Σ _phase : Control ≃ Control, (Fin K → Frame) → Fin K → Frame

private abbrev worldSignature :=
  _root_.Reg.Support.SingleDependentReadout.signature WorldParameters
    (fun p => Fin p.1 → Control) (fun p => World (Fin p.1) → World (Fin p.1))

private def actualWorld : Realization worldSignature :=
  realize worldSignature (fun _ p => worldStep p.2.1 p.2.2) (fun e => nomatch e)

private def erasedWorld : Realization worldSignature :=
  realize worldSignature (fun _ _ _ _ _ => zeroCell) (fun e => nomatch e)

private abbrev worldArena : Arena where
  signature := worldSignature
  Law R := ∀ (K : Nat) (phase : Control ≃ Control)
    (mix : (Fin K → Frame) → Fin K → Frame) (h : World (Fin K)),
    let forward := R.readout () ⟨K, phase, mix⟩
    Nat.card {s : World (Fin K) // ∃ δ : Fin K → Control, forward δ h = s} =
      64 ^ K

private theorem world_erased_fails : ¬ worldArena.Law erasedWorld := by
  intro law
  have hc := law 1 (Equiv.refl _) (fun _ _ => 0) (fun _ => zeroCell)
  exact (by decide : (1 : Nat) ≠ 64 ^ 1)
    ((constant_range_card (fun _ : Fin 1 => (0 : Control)) (fun _ : Fin 1 => zeroCell)).symm.trans hc)

def independentFamily : Registration worldArena (type_of% independent_permission_counts) where
  actual := actualWorld
  bridge := Iff.rfl
  variation := ⟨independent_permission_counts, erasedWorld, world_erased_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity _ actualWorld erasedWorld world_erased_fails
  dependence := by
    intro role
    cases role
    refine ⟨⟨1, Equiv.refl _, fun _ _ => 0⟩, (fun _ => 0), (fun _ => 1), fun h => ?_⟩
    have same := congrArg (fun f : World (Fin 1) → World (Fin 1) =>
      control (f (fun _ => zeroCell) 0)) h
    exact (by decide : (0 : Control) ≠ 1) same

private abbrev targetSignature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Control ≃ Control) (fun _ => Frame)
    (fun _ => Control → Cell → Cell)

private def actualTarget : Realization targetSignature :=
  realize targetSignature (fun _ p => cellStep p) (fun e => nomatch e)

private def erasedTarget : Realization targetSignature :=
  realize targetSignature (fun _ _ _ _ _ => zeroCell) (fun e => nomatch e)

open scoped BigOperators

private abbrev targetArena : Arena where
  signature := targetSignature
  Law R := ∀ (phase : Control ≃ Control) (first second : Frame) (h : Cell) (q : Frame),
    let step := R.readout () phase
    let n := current (step first 0 h)
    let f := current h ^^^ (q ^^^ second)
    Nat.card {δ : Control // current (step second 0 (step first δ h)) = q} =
      ∏ axis : Fin 3,
        (1 + (if n.getLsbD ((axis.val + 1) % 3) = f.getLsbD axis.val then 1 else 0) +
          (if !(n.getLsbD ((axis.val + 1) % 3) && n.getLsbD ((axis.val + 2) % 3)) =
            f.getLsbD axis.val then 1 else 0))

private theorem target_erased_fails : ¬ targetArena.Law erasedTarget := by
  intro law
  have hc := law (Equiv.refl _) 0 0 zeroCell 1
  change Nat.card {δ : Control // (0 : Frame) = 1} = _ at hc
  let : IsEmpty {δ : Control // (0 : Frame) = 1} :=
    ⟨fun x => (by decide : (0 : Frame) ≠ 1) x.property⟩
  have hz : Nat.card {δ : Control // (0 : Frame) = 1} = 0 := Nat.card_of_isEmpty
  rw [hz] at hc
  exact (by decide +kernel : ¬ ((0 : Nat) = ∏ a : Fin 3,
    (1 + (if false = (1 : Frame).getLsbD a.val then 1 else 0) +
      (if true = (1 : Frame).getLsbD a.val then 1 else 0)))) hc

def targetFamily : Registration targetArena (type_of% nextTarget_fiber_card) where
  actual := actualTarget
  bridge := Iff.rfl
  variation := ⟨nextTarget_fiber_card, erasedTarget, target_erased_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity _ actualTarget erasedTarget target_erased_fails
  dependence := by
    intro role
    cases role
    refine ⟨Equiv.refl _, 0, 1, fun h => ?_⟩
    have same := congrArg (fun f : Control → Cell → Cell => current (f 0 zeroCell)) h
    exact (by decide : (0 : Frame) ≠ 1) same

noncomputable def exactAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      permission_exact (Realization signature) Unit Unit where
  unitName := `FixedCellReconstruction.permission_exact.__information_unit
  realizationName := `Reg.D5.S3.StatisticalMechanics.CellularAutomata.FixedCellReconstruction.RewritePermission.exactFamily
  realizationSource := none
  generated := false
  arena := .source ⟨exactArena⟩
  objectArena := .source ⟨exactArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source exactArena ⟨exactFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.CellularAutomata.FixedCellReconstruction
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

noncomputable def countAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      permission_counts (Realization signature) Unit Unit where
  unitName := `FixedCellReconstruction.permission_counts.__information_unit
  realizationName := `Reg.D5.S3.StatisticalMechanics.CellularAutomata.FixedCellReconstruction.RewritePermission.countFamily
  realizationSource := none
  generated := false
  arena := .source ⟨countArena⟩
  objectArena := .source ⟨countArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source countArena ⟨countFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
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

noncomputable def independentAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      independent_permission_counts (Realization worldSignature) Unit Unit where
  unitName := `FixedCellReconstruction.independent_permission_counts.__information_unit
  realizationName := `Reg.D5.S3.StatisticalMechanics.CellularAutomata.FixedCellReconstruction.RewritePermission.independentFamily
  realizationSource := none
  generated := false
  arena := .source ⟨worldArena⟩
  objectArena := .source ⟨worldArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source worldArena ⟨independentFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize worldSignature actualWorld.readout actualWorld.anchor)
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

noncomputable def targetAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      nextTarget_fiber_card (Realization targetSignature) Unit Unit where
  unitName := `FixedCellReconstruction.nextTarget_fiber_card.__information_unit
  realizationName := `Reg.D5.S3.StatisticalMechanics.CellularAutomata.FixedCellReconstruction.RewritePermission.targetFamily
  realizationSource := none
  generated := false
  arena := .source ⟨targetArena⟩
  objectArena := .source ⟨targetArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source targetArena ⟨targetFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize targetSignature actualTarget.readout actualTarget.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.CellularAutomata.FixedCellReconstruction
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RewritePermission

end Reg.D5.S3.StatisticalMechanics.CellularAutomata.FixedCellReconstruction

namespace Reg.D5.S3.StatisticalMechanics.CellularAutomata.FixedCellReconstruction.IntentCompilation

open _root_.FixedCellReconstruction
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev Params := Σ _phase : Control ≃ Control, Σ _first : Frame, Σ _second : Frame, Cell

private abbrev signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Params (fun _ => Frame)
    (fun _ => Option Control)

private def actual : Realization signature :=
  realize signature (fun _ p => compileIntent p.1 p.2.1 p.2.2.1 p.2.2.2)
    (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => none) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (phase : Control ≃ Control) (first second : Frame) (h : Cell) (q : Frame),
    ∃ δ : Control, R.readout () ⟨phase, first, second, h⟩ q = some δ ∧
      current (cellStep phase second 0 (cellStep phase first δ h)) = q ∧
      ∀ v : Control, current (cellStep phase second 0 (cellStep phase first v h)) = q →
        δ.cpop.toNat ≤ v.cpop.toNat ∧
          (δ.cpop.toNat = v.cpop.toNat → δ.toNat ≤ v.toNat)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  obtain ⟨δ, contradiction, _⟩ := h (Equiv.refl Control) 0 0 (0, 0, 0) 0
  cases contradiction

def family : Registration arena (type_of% compileIntent_spec) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨compileIntent_spec, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity _ actual erased erased_fails
  dependence := by
    intro role
    cases role
    let phase := Equiv.refl Control
    let h : Cell := (0, 0, 0)
    refine ⟨⟨phase, 0, 0, h⟩, 0, 1, ?_⟩
    intro equality
    change compileIntent phase 0 0 h 0 = compileIntent phase 0 0 h 1 at equality
    obtain ⟨δ₀, h₀, reach₀, _⟩ := compileIntent_spec phase 0 0 h 0
    obtain ⟨δ₁, h₁, reach₁, _⟩ := compileIntent_spec phase 0 0 h 1
    have commandEqual := Option.some.inj (h₀.symm.trans (equality.trans h₁))
    subst δ₁
    exact (by decide : (0 : Frame) ≠ 1) (reach₀.symm.trans reach₁)

noncomputable def audit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      compileIntent_spec (Realization signature) Unit Unit where
  unitName := `FixedCellReconstruction.compileIntent_spec.__information_unit
  realizationName :=
    `Reg.D5.S3.StatisticalMechanics.CellularAutomata.FixedCellReconstruction.IntentCompilation.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p => compileIntent p.1 p.2.1 p.2.2.1 p.2.2.2)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.CellularAutomata.FixedCellReconstruction
    definition := none
    coordinates := #[0, 1, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "body", "fn", "arg", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.StatisticalMechanics.CellularAutomata.FixedCellReconstruction.IntentCompilation
