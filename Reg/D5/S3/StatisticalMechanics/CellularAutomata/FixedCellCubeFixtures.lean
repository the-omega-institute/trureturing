import D5.S3.StatisticalMechanics.CellularAutomata.FixedCellCubeFixtures
import Batteries.Tactic.OpenPrivate
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.StatisticalMechanics.CellularAutomata.FixedCellCubeFixtures

open _root_.FixedCellReconstruction
open _root_.FixedCellCubeFixtures
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

open private phase mix fieldHistory visibleHistory replaceArchive from
  D5.S3.StatisticalMechanics.CellularAutomata.FixedCellCubeFixtures

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

private abbrev History := Nat → Frame
private abbrev Scenario := Cell × (Nat → Control)

private abbrev causalSignature : Signature :=
  signature Unit (fun _ => Scenario) (fun _ => History)

private def causalActual : Realization causalSignature :=
  realize causalSignature (fun _ _ s => visibleHistory s) (fun e => nomatch e)

private def causalErased : Realization causalSignature :=
  realize causalSignature (fun _ _ _ _ => 0) (fun e => nomatch e)

private abbrev causalArena : Arena where
  signature := causalSignature
  Law R := ∃ decodeField : History → History,
    fieldHistory = decodeField ∘ (R.readout () ()) ∧
    ∀ f g t, (∀ s < t, f s = g s) → decodeField f t = decodeField g t

private abbrev quietScenario : Scenario := ((0, 0, 42), fun _ => 0)
private abbrev visibleScenario : Scenario := ((0, 1, 42), fun _ => 0)

private theorem causal_erasure_rejected : ¬ causalArena.Law causalErased := by
  intro bad
  obtain ⟨recover, h, _⟩ := bad
  have hEqual : fieldHistory quietScenario = fieldHistory visibleScenario :=
    (congrFun h quietScenario).trans (congrFun h visibleScenario).symm
  have hTick := congrFun hEqual 1
  change (0 : Frame) = 4 at hTick
  exact (by decide : (0 : Frame) ≠ 4) hTick

private theorem causal_dependence : ObservationalDependence causalSignature causalActual := by
  intro role
  refine ⟨(), quietScenario, visibleScenario, ?_⟩
  intro h
  have hTick := congrFun h 0
  change (0 : Frame) = 1 at hTick
  exact (by decide : (0 : Frame) ≠ 1) hTick

def causalFamily : Registration causalArena (type_of% @known_neighbors_causal) where
  actual := causalActual
  bridge := Iff.rfl
  variation := ⟨@known_neighbors_causal, causalErased, causal_erasure_rejected⟩
  sensitivity := sensitivity causalArena.Law causalActual causalErased causal_erasure_rejected
  dependence := causal_dependence

def causalAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@known_neighbors_causal) (Realization causalSignature) Unit Unit where
  unitName := `FixedCellCubeFixtures.known_neighbors_causal.audit
  realizationName := `Reg.D5.S3.StatisticalMechanics.CellularAutomata.FixedCellCubeFixtures.causalFamily
  realizationSource := none
  generated := false
  arena := .source ⟨causalArena⟩
  objectArena := .source ⟨causalArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source causalArena ⟨causalFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize causalSignature causalActual.readout causalActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.CellularAutomata.FixedCellCubeFixtures
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "body", "fn", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false },
    { name := `relaxedAutoImplicit, value := .bool false }]

private abbrev Cube := World (Fin 8)

private abbrev nextSignature : Signature :=
  signature Unit (fun _ => Cell) (fun _ => Frame)

private def nextActual : Realization nextSignature :=
  realize nextSignature (fun _ _ h => current h) (fun e => nomatch e)

private def nextErased : Realization nextSignature :=
  realize nextSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev nonrecoveryArena : Arena where
  signature := nextSignature
  Law R := ∀ (w : Cube) (archive : Frame) (first second : Fin 8 → Control),
    archive ≠ past (w 1) →
    let w' := replaceArchive w archive
    (∀ i, current (w' i) = current (w i)) ∧
      w' 0 = w 0 ∧
      worldStep phase mix first w' 0 = worldStep phase mix first w 0 ∧
      R.readout () () (worldStep phase mix second (worldStep phase mix first w') 0) ≠
        current (worldStep phase mix second (worldStep phase mix first w) 0)

private theorem next_erasure_rejected : ¬ nonrecoveryArena.Law nextErased := by
  intro bad
  have h := bad (fun _ => (0, 0, 42)) 1 (fun _ => 0) (fun _ => 0) (by decide)
  exact h.2.2.2 rfl

private theorem next_dependence : ObservationalDependence nextSignature nextActual := by
  intro role
  refine ⟨(), (0, 0, 0), (0, 1, 0), ?_⟩
  change (0 : Frame) ≠ 1
  decide

def nonrecoveryFamily : Registration nonrecoveryArena (type_of% @unknown_neighbor_nonrecovery) where
  actual := nextActual
  bridge := Iff.rfl
  variation := ⟨@unknown_neighbor_nonrecovery, nextErased, next_erasure_rejected⟩
  sensitivity := sensitivity nonrecoveryArena.Law nextActual nextErased next_erasure_rejected
  dependence := next_dependence

def nonrecoveryAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@unknown_neighbor_nonrecovery) (Realization nextSignature) Unit Unit where
  unitName := `FixedCellCubeFixtures.unknown_neighbor_nonrecovery.audit
  realizationName :=
    `Reg.D5.S3.StatisticalMechanics.CellularAutomata.FixedCellCubeFixtures.nonrecoveryFamily
  realizationSource := none
  generated := false
  arena := .source ⟨nonrecoveryArena⟩
  objectArena := .source ⟨nonrecoveryArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source nonrecoveryArena ⟨nonrecoveryFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize nextSignature nextActual.readout nextActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.CellularAutomata.FixedCellCubeFixtures
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body",
        "arg", "arg", "arg", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false },
    { name := `relaxedAutoImplicit, value := .bool false }]

end
end Reg.D5.S3.StatisticalMechanics.CellularAutomata.FixedCellCubeFixtures
