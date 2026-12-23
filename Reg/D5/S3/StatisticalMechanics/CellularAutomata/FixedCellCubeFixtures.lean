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

open private decode phase target fieldHistory visibleHistory quiet unknownNeighbor run zeroSchedule
  fieldAtOne twoFrames nextAfterTwo from D5.S3.StatisticalMechanics.CellularAutomata.FixedCellCubeFixtures

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

private abbrev h64Signature : Signature :=
  signature Unit (fun _ => Control) (fun _ => Frame)

private def h64Actual : Realization h64Signature :=
  realize h64Signature (fun _ _ δ => target (decode 64) δ) (fun e => nomatch e)

private def h64Erased : Realization h64Signature :=
  realize h64Signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev h64Arena : Arena where
  signature := h64Signature
  Law R :=
    Nat.card {δ : Control // R.readout () () δ = 7} = 12 ∧
    compileIntent phase 0 0 (decode 64) 7 = some 0 ∧
    target (decode 64) 0 = 7 ∧ target (decode 64) 42 = 4

private theorem h64_erasure_rejected : ¬ h64Arena.Law h64Erased := by
  intro bad
  have h := bad.1
  change Nat.card {δ : Control // (0 : Frame) = 7} = 12 at h
  let : IsEmpty {δ : Control // (0 : Frame) = 7} :=
    ⟨fun v => (by decide : (0 : Frame) ≠ 7) v.property⟩
  rw [Nat.card_of_isEmpty] at h
  exact (by decide : (0 : Nat) ≠ 12) h

private theorem h64_dependence : ObservationalDependence h64Signature h64Actual := by
  intro role
  refine ⟨(), 0, 42, ?_⟩
  change target (decode 64) 0 ≠ target (decode 64) 42
  decide +kernel

def h64Family : Registration h64Arena (type_of% @h64_target_seven) where
  actual := h64Actual
  bridge := Iff.rfl
  variation := ⟨@h64_target_seven, h64Erased, h64_erasure_rejected⟩
  sensitivity := sensitivity h64Arena.Law h64Actual h64Erased h64_erasure_rejected
  dependence := h64_dependence

def h64Audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@h64_target_seven) (Realization h64Signature) Unit Unit where
  unitName := `FixedCellCubeFixtures.h64_target_seven.audit
  realizationName := `Reg.D5.S3.StatisticalMechanics.CellularAutomata.FixedCellCubeFixtures.h64Family
  realizationSource := none
  generated := false
  arena := .source ⟨h64Arena⟩
  objectArena := .source ⟨h64Arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source h64Arena ⟨h64Family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize h64Signature h64Actual.readout h64Actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.CellularAutomata.FixedCellCubeFixtures
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "fn", "arg", "arg", "arg", "body", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false },
    { name := `relaxedAutoImplicit, value := .bool false }]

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
  signature Unit (fun _ => Cube) (fun _ => Frame)

private def nextActual : Realization nextSignature :=
  realize nextSignature (fun _ _ w => nextAfterTwo w) (fun e => nomatch e)

private def nextErased : Realization nextSignature :=
  realize nextSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev nonrecoveryArena : Arena where
  signature := nextSignature
  Law R :=
    (∀ i, current (quiet i) = current (unknownNeighbor i)) ∧
    quiet 0 = unknownNeighbor 0 ∧
    run zeroSchedule quiet 1 0 = run zeroSchedule unknownNeighbor 1 0 ∧
    twoFrames quiet = (0, 0) ∧ twoFrames unknownNeighbor = (0, 0) ∧
    fieldAtOne quiet = 0 ∧ fieldAtOne unknownNeighbor = 2 ∧
    nextAfterTwo quiet = 0 ∧ nextAfterTwo unknownNeighbor = 2 ∧
    ¬∃ predict : Frame × Frame → Frame, R.readout () () = predict ∘ twoFrames

private theorem next_erasure_rejected : ¬ nonrecoveryArena.Law nextErased := by
  intro bad
  exact bad.2.2.2.2.2.2.2.2.2 ⟨fun _ => 0, rfl⟩

private theorem next_dependence : ObservationalDependence nextSignature nextActual := by
  intro role
  refine ⟨(), quiet, unknownNeighbor, ?_⟩
  change nextAfterTwo quiet ≠ nextAfterTwo unknownNeighbor
  decide +kernel

def nonrecoveryFamily : Registration nonrecoveryArena (type_of% @unknown_neighbor_nonrecovery) where
  actual := nextActual
  bridge := Iff.rfl
  variation := ⟨@unknown_neighbor_nonrecovery, nextErased, next_erasure_rejected⟩
  sensitivity := sensitivity nonrecoveryArena.Law nextActual nextErased next_erasure_rejected
  dependence := next_dependence

def nonrecoveryAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@unknown_neighbor_nonrecovery) (Realization nextSignature) Unit Unit where
  unitName := `FixedCellCubeFixtures.unknown_neighbor_nonrecovery.audit
  realizationName := `Reg.D5.S3.StatisticalMechanics.CellularAutomata.FixedCellCubeFixtures.nonrecoveryFamily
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
      path := #["arg", "arg", "arg", "arg", "arg", "arg", "arg", "arg", "arg", "arg", "arg", "body", "fn", "arg"]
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
