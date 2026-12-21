import D5.S3.Combinatorics.Polycubes.Formula42Address
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Combinatorics.Polycubes.Formula42Address

open _root_.Formula42Address
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

namespace Address

private abbrev signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => Formula42Address.Address) (fun _ => Fin 42)

private def actual : Realization signature :=
  realize signature (fun _ _ => encodeAddress) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (i : Fin 42) (x : Formula42Address.Address),
    let encode := R.readout () ()
    encode (decodeAddress i) = i ∧ decodeAddress (encode x) = x ∧
    Fintype.card Cell = 16 ∧ Fintype.card Gate = 16 ∧
    Fintype.card Brick = 8 ∧ Fintype.card Bool = 2 ∧ Fintype.card Address = 42

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  exact (by decide : (0 : Fin 42) ≠ 1) (h 1 (.inl ((false, false, false), false))).1

def family : Registration arena (type_of% address_round_trips) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨address_round_trips, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity _ actual erased erased_fails
  dependence := by
    intro role
    cases role
    exact ⟨(), .inl ((false, false, false), false),
      .inl ((true, false, false), false), by decide⟩

noncomputable def audit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      address_round_trips (Realization signature) Unit Unit where
  unitName := `Formula42Address.address_round_trips.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.Formula42Address.Address.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ => encodeAddress) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.Formula42Address
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Address

namespace Gate

private abbrev signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => Cell) (fun _ => Formula42Address.Gate)

private def actual : Realization signature :=
  realize signature (fun _ _ => cellToGate) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => fun _ => false) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (c : Cell) (g : Formula42Address.Gate),
    let toGate := R.readout () ()
    gateToCell (toGate c) = c ∧ toGate (gateToCell g) = g ∧
    toGate ((true, true, true), false) = (fun a => !(a.1 && a.2)) ∧
    toGate ((false, true, true), false) = (fun a => xor a.1 a.2) ∧
    (∀ d : Nat, 2 ^ d * 2 = 2 ^ (2 ^ 2 : Nat) ↔ d = 3)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have fail := (h ((true, false, false), false) (fun _ => false)).1
  have head := congrArg (fun c : Cell => c.1.1) fail
  exact Bool.noConfusion head

def family : Registration arena (type_of% gate_round_trips) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨gate_round_trips, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity _ actual erased erased_fails
  dependence := by
    intro role
    cases role
    refine ⟨(), ((false, false, false), false), ((true, false, false), false), ?_⟩
    intro h
    exact Bool.noConfusion (congrFun h (false, false))

noncomputable def audit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      gate_round_trips (Realization signature) Unit Unit where
  unitName := `Formula42Address.gate_round_trips.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.Formula42Address.Gate.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ => cellToGate) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.Formula42Address
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Gate

namespace Slab

private def mask (first count : Nat) : BitVec 64 :=
  (BitVec.ofNat 64 (2 ^ count - 1)) <<< first

private abbrev signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => Fin 42) (fun _ => Fin 42)

private def actual : Realization signature :=
  realize signature (fun _ _ => slabAddress) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    let place := R.readout () ()
    (∀ i : Fin 42, place (place i) = i ∧
      (i.val < 16 → 16 ≤ (place i).val ∧ (place i).val < 32) ∧
      (16 ≤ i.val → i.val < 32 → (place i).val < 16) ∧
      (32 ≤ i.val → place i = i)) ∧
    let logic := mask 0 16
    let cell := mask 16 16
    let brick := mask 32 8
    let lead := mask 40 2
    let occupied := logic ||| cell ||| brick ||| lead
    let pin := (1 : BitVec 64) <<< (ChairTile64Window.position 0).val
    let body := ~~~ChairTile64Window.windowMask
    let collar := ChairTile64Window.windowMask &&& ~~~pin
    let upperBody := body &&& ~~~occupied
    (∀ x y z : Fin 4,
      let i := voxelIndex x y z
      (logic.getLsbD i = true ↔ z.val = 0) ∧
      (cell.getLsbD i = true ↔ z.val = 1) ∧
      (brick.getLsbD i = true ↔ z.val = 2 ∧ y.val < 2) ∧
      (lead.getLsbD i = true ↔ z.val = 2 ∧ y.val = 2 ∧ x.val < 2) ∧
      (pin.getLsbD i = true ↔ x.val = 2 ∧ y.val = 2 ∧ z.val = 2)) ∧
    (∀ i : Fin 64, (occupied.getLsbD i.val = true ↔ i.val < 42)) ∧
    pin ||| collar = ChairTile64Window.windowMask ∧
    body = 0x33FF33FFFFFFFFFF ∧ collar = 0xCC00C80000000000 ∧
    upperBody = 0x33FF300000000000 ∧
    logic = 0x000000000000FFFF ∧ cell = 0x00000000FFFF0000 ∧
    brick = 0x000000FF00000000 ∧ lead = 0x0000030000000000 ∧
    logic.cpop = 16 ∧ cell.cpop = 16 ∧ brick.cpop = 8 ∧ lead.cpop = 2 ∧
    (logic &&& cell) = 0 ∧ (logic &&& brick) = 0 ∧ (logic &&& lead) = 0 ∧
    (cell &&& brick) = 0 ∧ (cell &&& lead) = 0 ∧ (brick &&& lead) = 0 ∧
    cell.getLsbD 21 = true ∧ occupied = 0x000003FFFFFFFFFF ∧ occupied.cpop = 42 ∧
    (occupied &&& body) = occupied ∧ occupied + 1 = pin ∧
    (~~~occupied) = 0xFFFFFC0000000000 ∧ (~~~occupied).cpop = 22 ∧
    (~~~occupied) = (pin ||| collar ||| upperBody) ∧
    (pin &&& collar) = 0 ∧ (pin &&& upperBody) = 0 ∧ (collar &&& upperBody) = 0 ∧
    pin.cpop = 1 ∧ collar.cpop = 7 ∧ upperBody.cpop = 14 ∧
    Fintype.card Cell + Fintype.card Bool = 18 ∧
    Fintype.card Gate + Fintype.card Brick = 24 ∧
    18 = 2 * (3 ^ 2 : Nat) ∧ 24 = 3 * (2 ^ 3 : Nat) ∧ 42 = 18 + 24 ∧
    21 = 9 + 12 ∧ (~~~(42 : BitVec 6)) = 21

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  exact (by decide : (0 : Fin 42) ≠ 1) ((h.1 1).1)

def family : Registration arena (type_of% prefix_staircase) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨prefix_staircase, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity _ actual erased erased_fails
  dependence := by
    intro role
    cases role
    exact ⟨(), 0, 1, by decide⟩

noncomputable def audit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      prefix_staircase (Realization signature) Unit Unit where
  unitName := `Formula42Address.prefix_staircase.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.Formula42Address.Slab.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ => slabAddress) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.Formula42Address
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Slab

end Reg.D5.S3.Combinatorics.Polycubes.Formula42Address
