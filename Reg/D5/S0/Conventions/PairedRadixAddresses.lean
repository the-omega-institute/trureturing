import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S0.Conventions.PairedRadixAddresses

/-! Source-bound readouts for block sizes, addresses and the coefficient projection. -/

namespace Reg.D5.S0.Conventions.PairedRadixAddresses

open _root_.PairedRadixAddresses
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

abbrev signature := _root_.Reg.Support.SingleDependentReadout.signature Bool
  (fun _ => Bool) (fun _ => Nat)

def actual : Realization signature :=
  realize signature (fun _ a b => (block a b).card) (fun e => nomatch e)

def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R :=
    let size := fun a b : Bool => R.readout () a b
    (∀ p : Word 4 × Word 4, ∃! flags : Bool × Bool, p ∈ block flags.1 flags.2) ∧
    (∀ a b : Bool, size a b = (if a then 8 else 56) * (if b then 8 else 56))

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have bad := h.2 true true
  change (0 : Nat) = 64 at bad
  omega

set_option maxRecDepth 1024 in
def family : Registration arena (type_of% block_partition) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨block_partition, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity _ actual erased erased_fails
  dependence := by
    intro _
    refine ⟨true, false, true, ?_⟩
    intro h
    have offDiagonal : (block true false).card = 448 := block_partition.2 true false
    have diagonal : (block true true).card = 64 := block_partition.2 true true
    change (block true false).card = (block true true).card at h
    rw [offDiagonal, diagonal] at h
    omega

set_option maxRecDepth 1024 in
noncomputable def audit :
    Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      block_partition (Realization signature) Unit Unit where
  unitName := `PairedRadixAddresses.block_partition.__information_unit
  realizationName := `Reg.D5.S0.Conventions.PairedRadixAddresses.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ a b => (block a b).card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Conventions.PairedRadixAddresses
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["value", "body", "body"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

namespace Address

abbrev signature := _root_.Reg.Support.SingleDependentReadout.signature Nat
  (fun b => Word b × Word b) (fun _ => Nat)

def actual : Realization signature :=
  realize signature (fun _ b p => (flat b p).val) (fun e => nomatch e)

def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R :=
    let blockAddress := fun (b : Nat) (p : Word b × Word b) => R.readout () b p
    ∀ (b : Nat) (i o : Word b),
    blockAddress b (i,o) =
      i.1.val + b * i.2.1.val + b^2 * i.2.2.val +
        b^3 * (o.1.val + b * o.2.1.val + b^2 * o.2.2.val) ∧
    (interleaved b (i,o)).val =
      (i.1.val + b * o.1.val) + b^2 * (i.2.1.val + b * o.2.1.val) +
        b^4 * (i.2.2.val + b * o.2.2.val) ∧
    (flat b (i,o) = interleaved b (i,o) ↔
      i.2.1 = i.2.2 ∧ i.2.2 = o.1 ∧ o.1 = o.2.1)

set_option maxRecDepth 1024 in
private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have bad := (h 4 (1,0,0) (0,0,0)).1
  change (0 : Nat) = 1 at bad
  omega

set_option maxRecDepth 1024 in
def family : Registration arena (type_of% address_formulas) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨address_formulas, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity _ actual erased erased_fails
  dependence := by
    intro _
    refine ⟨4, ((0,0,0),(0,0,0)), ((1,0,0),(0,0,0)), ?_⟩
    intro h
    change (0 : Nat) = 1 at h
    omega

set_option maxRecDepth 1024 in
noncomputable def audit :
    Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      address_formulas (Realization signature) Unit Unit where
  unitName := `PairedRadixAddresses.address_formulas.__information_unit
  realizationName := `Reg.D5.S0.Conventions.PairedRadixAddresses.Address.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ b p => (flat b p).val) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Conventions.PairedRadixAddresses
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["value", "body", "body"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Address

namespace Adjacency

abbrev signature := _root_.Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => Nat) (fun _ => Nat)

def actual : Realization signature :=
  realize signature (fun _ _ w => w &&& (w >>> 1)) (fun e => nomatch e)

def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R :=
    let mask := fun w : Nat => R.readout () () w
    ∀ i o : Word 4, i.1.val + o.1.val = 3 → i.2.1.val + o.2.1.val = 3 → ∀ tail : Nat,
    let w := (interleaved 4 (i,o)).val + 4096 * tail
    mask w ≠ 0

set_option maxRecDepth 1024 in
private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have bad := h (1,1,0) (2,2,0) (by decide) (by decide) 0
  exact bad rfl

set_option maxRecDepth 1024 in
def family : Registration arena (type_of% interleaved_has_adjacent_ones) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨interleaved_has_adjacent_ones, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity _ actual erased erased_fails
  dependence := by
    intro _
    refine ⟨(), 0, 3, ?_⟩
    intro h
    change (0 : Nat) = 1 at h
    omega

set_option maxRecDepth 1024 in
noncomputable def audit :
    Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      interleaved_has_adjacent_ones (Realization signature) Unit Unit where
  unitName := `PairedRadixAddresses.interleaved_has_adjacent_ones.__information_unit
  realizationName := `Reg.D5.S0.Conventions.PairedRadixAddresses.Adjacency.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ w => w &&& (w >>> 1)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Conventions.PairedRadixAddresses
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["value", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Adjacency

namespace Support

abbrev signature := _root_.Reg.Support.SingleDependentReadout.signature (Word 4)
  (fun _ => Word 4) (fun _ => Nat)

def actual : Realization signature :=
  realize signature (fun _ i o => dephase (A := Nat) (fun w => if i = w then 1 else 0) o) (fun e => nomatch e)

def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R :=
    let coefficient := fun (i o : Word 4) => R.readout () i o
    support.card = 8 ∧ support ⊆ block true true ∧
    ∀ i o : Word 4, coefficient i o = if (i,o) ∈ support then 1 else 0

set_option maxRecDepth 1024 in
private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have bad := h.2.2 (0,0,0) (0,0,0)
  have same := dephase_support.2.2 (0,0,0) (0,0,0)
  change 0 = _ at bad
  change 1 = _ at same
  exact (by decide : (0 : Nat) ≠ 1) (bad.trans same.symm)

set_option maxRecDepth 1024 in
def family : Registration arena (type_of% dephase_support) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨dephase_support, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity _ actual erased erased_fails
  dependence := by
    intro _
    refine ⟨(0,0,0), (0,0,0), (1,0,0), ?_⟩
    intro h
    change (1 : Nat) = 0 at h
    omega

set_option maxRecDepth 1024 in
noncomputable def audit :
    Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      dephase_support (Realization signature) Unit Unit where
  unitName := `PairedRadixAddresses.dephase_support.__information_unit
  realizationName := `Reg.D5.S0.Conventions.PairedRadixAddresses.Support.family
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
    (fun _ i o => dephase (A := Nat) (fun w => if i = w then 1 else 0) o) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Conventions.PairedRadixAddresses
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["value", "body", "body"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Support

namespace Projection

abbrev Parameters := (A : Type) × Zero A

abbrev signature : Signature where
  Params := Parameters
  State p := Word 4 → p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Word 4 → p.1
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ p => @dephase p.1 p.2) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ m => m) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {A : Type} [z : Zero A],
    let project := R.readout () ⟨A,z⟩
    ∀ (a : A), a ≠ 0 →
    (∀ m : Word 4 → A, project (project m) = project m) ∧
    ¬ ∃ recover : (Word 4 → A) → Word 4 → A, ∀ m, recover (project m) = m

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  exact (@h Nat inferInstance 1 (by decide)).2 ⟨id, fun _ => rfl⟩

def family : Registration arena (type_of% @dephase_projection) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@dephase_projection, rejected, rejected_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_fails⟩
      intro j h
      exact (h (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro _
    refine ⟨⟨Nat,inferInstance⟩, (fun _ => 0), (fun _ => 1), ?_⟩
    intro h
    have hzero := congrFun h (0,0,0)
    change (0 : Nat) = 1 at hzero
    omega

noncomputable def audit :
    Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@dephase_projection) (Realization signature) Unit Unit where
  unitName := `PairedRadixAddresses.dephase_projection.__information_unit
  realizationName := `Reg.D5.S0.Conventions.PairedRadixAddresses.Projection.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p => @dephase p.1 p.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Conventions.PairedRadixAddresses
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Projection

end Reg.D5.S0.Conventions.PairedRadixAddresses
