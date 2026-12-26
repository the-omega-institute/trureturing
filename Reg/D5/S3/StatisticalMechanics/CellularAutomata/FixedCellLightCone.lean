import D5.S3.StatisticalMechanics.CellularAutomata.FixedCellLightCone
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

namespace Reg.D5.S3.StatisticalMechanics.CellularAutomata.FixedCellLightCone

open _root_.FixedCellReconstruction
open _root_.FixedCellLightCone (initial_rewrite_light_cone)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Function LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

private abbrev Parameters :=
  Σ Site : Type, Σ _ : Control ≃ Control, Σ _ : (Site → Frame) → Site → Frame, World Site

private abbrev firstStepSignature : Signature where
  Params := Parameters
  State p := p.1 → Control
  Role := Bool
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := World p.1
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization firstStepSignature :=
  realize firstStepSignature (fun _ p δ => worldStep p.2.1 p.2.2.1 δ p.2.2.2) (fun e => nomatch e)

private def changedPast (role : Bool) : Realization firstStepSignature :=
  realize firstStepSignature (fun r p δ i =>
    let cell := actual.readout r p δ i
    if r = role then (past cell ^^^ 1, current cell, control cell) else cell) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := firstStepSignature
  Law R := ∀ {Site : Type} (phase : Control ≃ Control) (mix : (Site → Frame) → Site → Frame)
    (reads : Site → Site → Prop),
    (∀ i (a b : Site → Frame), (∀ j, reads i j → a j = b j) → mix a i = mix b i) →
    ∀ (initial : World Site) (δ δ' shared : Site → Control),
    let first := R.readout false ⟨Site, phase, mix, initial⟩ δ
    let first' := R.readout true ⟨Site, phase, mix, initial⟩ δ'
    let changed : Set Site := {i | δ i ≠ δ' i}
    let expand (s : Set Site) : Set Site := {i | i ∈ s ∨ ∃ j, reads i j ∧ j ∈ s}
    (∀ i, past (first i) = past (first' i) ∧ current (first i) = current (first' i)) ∧
      ∀ (rest : List (Site → Control)) (i : Site), i ∉ (expand^[rest.length]) changed →
        rest.foldl (fun state rewrite => worldStep phase mix rewrite state)
            (worldStep phase mix shared first) i =
          rest.foldl (fun state rewrite => worldStep phase mix rewrite state)
            (worldStep phase mix shared first') i

private theorem changedPast_fails (role : Bool) : ¬ arena.Law (changedPast role) := by
  intro law
  have archive := ((law (Site := Unit) (Equiv.refl Control) (fun _ _ => 0) (fun _ _ => False)
    (fun _ _ _ _ => rfl) (fun _ => (0, 0, 0)) (fun _ => 0) (fun _ => 0) (fun _ => 0)).1 ()).1
  cases role with
  | false => exact (by decide : (1 : Frame) ≠ 0) archive
  | true => exact (by decide : (0 : Frame) ≠ 1) archive

private theorem actual_dependence : ObservationalDependence firstStepSignature actual := by
  intro role
  refine ⟨⟨Unit, Equiv.refl Control, (fun _ _ => 0), (fun _ => (0, 0, 0))⟩,
    (fun _ => 0), (fun _ => 1), ?_⟩
  intro h
  exact (by decide : (0 : Control) ≠ 1) (congrArg (fun w : World Unit => control (w ())) h)

def family : Registration arena (type_of% @initial_rewrite_light_cone) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@initial_rewrite_light_cone, changedPast false, changedPast_fails false⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨changedPast role, ?_, rfl, changedPast_fails role⟩
      intro other different
      funext p δ i
      simp [changedPast, realize, different]
    · intro e
      exact nomatch e
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@initial_rewrite_light_cone) (Realization firstStepSignature) Unit Unit where
  unitName := `FixedCellLightCone.initial_rewrite_light_cone.__information_unit
  realizationName := `Reg.D5.S3.StatisticalMechanics.CellularAutomata.FixedCellLightCone.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize firstStepSignature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.CellularAutomata.FixedCellLightCone
    definition := none
    coordinates := #[0, 1, 2, 5]
    readouts := #[
      -- The compiled Fintype Bool lists the second run's role true first.
      { path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "value"]
        stateBinder := 0
        functionOperand := false
        stateOperand := some #["fn", "arg"]
        booleanPredicate := false },
      { path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "value"]
        stateBinder := 0
        functionOperand := false
        stateOperand := some #["fn", "arg"]
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false },
    { name := `relaxedAutoImplicit, value := .bool false }]

end Reg.D5.S3.StatisticalMechanics.CellularAutomata.FixedCellLightCone
