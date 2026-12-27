import D5.S3.ObserverMemory.CellNetworks.Symmetries
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! The action of relabellings on the controls of a network. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.ObserverMemory.CellNetworks.Symmetries

open Equiv
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.D5.S3.ObserverMemory.CellNetworks.Symmetries

universe u v

/-- One cell with `d` axes and no neighbours. -/
private noncomputable def isolated (d : ℕ) : Network d PUnit.{u + 1} where
  graph := ⊥
  locallyFinite _ := (Set.toFinite _).fintype
  label _ _ := 1

private theorem swap_ne_rotation : ∀ a : ZMod 3, swap (0 : ZMod 3) 1 ≠ rotation a := by
  decide +kernel

namespace MemSymmetriesIff

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ d : ℕ, Σ V : Type u, Relabelling d V)
    (fun p => p.2.1 → Word p.1)
    (fun p => p.2.1 → Word p.1)

private noncomputable def actual : Realization signature.{u} :=
  realize signature (fun _ p a => p.2.2.words a)
    (fun e => nomatch e)

/-- All relabelled controls are declared to be zero. -/
private noncomputable def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => fun _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law F := ∀ {d : ℕ} {V : Type u} (N : Network d V) (g : Relabelling d V),
    (g ∈ N.symmetries ↔ (∀ i, ∃ a, g.axes i = rotation a) ∧
      (∀ i j, N.graph.Adj (g.cells i) (g.cells j) ↔ N.graph.Adj i j) ∧
      ∀ i j, N.graph.Adj i j →
        g.axes i * N.label i j * (g.axes j)⁻¹ = N.label (g.cells i) (g.cells j)) ∧
    ∀ c c' : V → Word d, (∀ W, g.world (N.step c W) = N.step c' (g.world W)) ↔
      c' = F.readout () ⟨d, V, g⟩ c ∧ g ∈ N.symmetries

private theorem rejected_fails : ¬ arena.{u}.Law rejected := by
  intro law
  let c : PUnit.{u + 1} → Word 1 := fun _ _ => (1, 0)
  have h := (mem_symmetries_iff (isolated.{u} 1) 1).2 c c
  have h' := ((law (isolated.{u} 1) 1).2 c c).1 (h.2 ⟨rfl, one_mem _⟩)
  have h0 : ((1, 0) : Digit) = 0 := congrFun (congrFun h'.1 PUnit.unit) 0
  exact absurd h0 (by decide)

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨⟨1, PUnit, 1⟩, fun _ _ => 0, fun _ _ => (1, 0), fun h => ?_⟩
  have h0 : (0 : Digit) = (1, 0) := congrFun (congrFun h PUnit.unit) 0
  exact absurd h0 (by decide)

noncomputable def source : Registration arena.{u} (type_of% @mem_symmetries_iff.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@mem_symmetries_iff.{u}, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mem_symmetries_iff.{u})
    (Realization signature.{u}) Unit Unit where
  unitName := .str ``mem_symmetries_iff "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature (fun _ p a => p.2.2.words a)
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ObserverMemory.CellNetworks.Symmetries
    definition := none
    coordinates := #[0, 1, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "body", "arg", "fn", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end MemSymmetriesIff

namespace TransportMemSymmetriesIff

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ _ : ℕ, Σ V : Type u, Σ V' : Type v, V ≃ V')
    (fun p => Relabelling p.1 p.2.1)
    (fun p => Relabelling p.1 p.2.2.1)

private noncomputable def actual : Realization signature.{u, v} :=
  realize signature (fun _ p a => transport p.2.2.2 a)
    (fun e => nomatch e)

/-- All relabellings are declared to be carried to the identity. -/
private noncomputable def rejected : Realization signature.{u, v} :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u, v}
  Law F := ∀ {d : ℕ} {V : Type u} {V' : Type v} (N : Network d V) (N' : Network d V') (φ : V ≃ V')
    (_ : ∀ i j, N'.graph.Adj (φ i) (φ j) ↔ N.graph.Adj i j)
    (_ : ∀ i j, N.graph.Adj i j → N'.label (φ i) (φ j) = N.label i j) (g : Relabelling d V),
    F.readout () ⟨d, V, V', φ⟩ g ∈ N'.symmetries ↔ g ∈ N.symmetries

private theorem rejected_fails : ¬ arena.{u, v}.Law rejected := by
  intro law
  have h := (law (isolated.{u} 3) (isolated.{v} 3) Equiv.punitEquivPUnit (fun _ _ => Iff.rfl)
    (fun _ _ _ => rfl) ⟨1, fun _ => swap 0 1⟩).1 (one_mem _)
  obtain ⟨a, ha⟩ := ((mem_symmetries_iff _ _).1.1 h).1 PUnit.unit
  exact swap_ne_rotation a ha

private theorem dependence : ObservationalDependence signature.{u, v} actual := by
  intro _
  refine ⟨⟨3, PUnit, PUnit, Equiv.punitEquivPUnit⟩, 1, ⟨1, fun _ => rotation 1⟩, fun h => ?_⟩
  have h1 := (transport Equiv.punitEquivPUnit).injective h
  have h0 : (0 : ZMod 3) = 0 + 1 :=
    congrArg (fun g : Relabelling 3 PUnit.{u + 1} => g.axes PUnit.unit 0) h1
  exact absurd h0 (by decide)

noncomputable def source : Registration arena.{u, v}
    (type_of% @transport_mem_symmetries_iff.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@transport_mem_symmetries_iff.{u, v}, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@transport_mem_symmetries_iff.{u, v})
    (Realization signature.{u, v}) Unit Unit where
  unitName := .str ``transport_mem_symmetries_iff "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨source.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature (fun _ p a => transport p.2.2.2 a)
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ObserverMemory.CellNetworks.Symmetries
    definition := none
    coordinates := #[0, 1, 2, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "fn",
        "arg", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end TransportMemSymmetriesIff

end Reg.D5.S3.ObserverMemory.CellNetworks.Symmetries
