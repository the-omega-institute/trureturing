import D5.S3.ObserverMemory.CellNetworks.HiddenRotations
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Products of signs along an edge, and staggered rotations. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.ObserverMemory.CellNetworks.HiddenRotations

open Equiv
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.D5.S3.ObserverMemory.CellNetworks.Symmetries
open _root_.D5.S3.ObserverMemory.CellNetworks.HiddenRotations

universe u

/-- One cell with `d` axes and no neighbours. -/
private noncomputable def isolated (d : ℕ) : Network d PUnit.{u + 1} where
  graph := ⊥
  locallyFinite _ := (Set.toFinite _).fintype
  label _ _ := 1

/-- Two neighbouring cells that read each other through a transposition. -/
private noncomputable def crossed : Network 3 (ULift.{u} Bool) where
  graph := ⊤
  locallyFinite _ := (Set.toFinite _).fintype
  label _ _ := swap 0 1

private theorem isolated_connected : (isolated.{u} 3).graph.Connected :=
  SimpleGraph.Connected.mk fun x y => by rw [Subsingleton.elim x y]

namespace BalancedIff

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ V : Type u, Σ _ : V → ℤˣ, V)
    (fun p => p.1)
    (fun _ => ℤˣ)

private noncomputable def actual : Realization signature.{u} :=
  realize signature (fun _ p a => p.2.1 p.2.2 * p.2.1 a)
    (fun e => nomatch e)

/-- All products of signs are declared to be one. -/
private noncomputable def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law F := ∀ {V : Type u} (N : Network 3 V),
    Balanced N ↔ ∃ θ : V → ℤˣ, ∀ i j, N.graph.Adj i j →
      F.readout () ⟨V, θ, i⟩ j = Perm.sign (N.label i j)

private theorem rejected_fails : ¬ arena.{u}.Law rejected := by
  intro law
  have h1 : Balanced crossed.{u} := (balanced_iff _).2
    ⟨fun b => if b.down then -1 else 1, fun i j hij => by
      have key : ∀ a b : Bool, a ≠ b → ((if a then -1 else 1 : ℤˣ) * if b then -1 else 1) =
          Perm.sign (swap (0 : ZMod 3) 1) := by decide
      exact key i.down j.down fun h => hij (ULift.down_injective h)⟩
  obtain ⟨θ, hθ⟩ := (law _).1 h1
  have h2 : (1 : ℤˣ) = Perm.sign (swap (0 : ZMod 3) 1) :=
    hθ ⟨false⟩ ⟨true⟩ fun h => Bool.false_ne_true (congrArg ULift.down h)
  exact absurd h2 (by decide)

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨⟨ULift.{u} Bool, fun b => if b.down then -1 else 1, ⟨false⟩⟩, ⟨false⟩, ⟨true⟩, ?_⟩
  exact (by decide : ((if false then -1 else 1 : ℤˣ) * if false then -1 else 1) ≠
    (if false then -1 else 1) * if true then -1 else 1)

noncomputable def source : Registration arena.{u} (type_of% @balanced_iff.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@balanced_iff.{u}, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@balanced_iff.{u})
    (Realization signature.{u}) Unit Unit where
  unitName := .str ``balanced_iff "__information_unit"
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
    (realize signature (fun _ p a => p.2.1 p.2.2 * p.2.1 a)
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ObserverMemory.CellNetworks.HiddenRotations
    definition := none
    coordinates := #[0, 2, 3]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end BalancedIff

namespace ExistsHiddenSymmetryIff

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ V : Type u, V → ℤˣ)
    (fun _ => ZMod 3)
    (fun p => Relabelling 3 p.1)

private noncomputable def actual : Realization signature.{u} :=
  realize signature (fun _ p a => staggered p.2 a)
    (fun e => nomatch e)

/-- All staggered rotations are declared to be the identity. -/
private noncomputable def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law F := ∀ {V : Type u} (N : Network 3 V) (_ : N.graph.Connected),
    ((∃ g ∈ N.symmetries, g.cells = 1 ∧ g ≠ 1) ↔ Balanced N) ∧
    ∀ θ : V → ℤˣ, (∀ i j, N.graph.Adj i j → θ i * θ j = Perm.sign (N.label i j)) →
      ∃ e : Multiplicative (ZMod 3) ≃* hiddenSymmetries N,
        ∀ a, (e (Multiplicative.ofAdd a) : Relabelling 3 V) = F.readout () ⟨V, θ⟩ a

private theorem rejected_fails : ¬ arena.{u}.Law rejected := by
  intro law
  obtain ⟨e, he⟩ := (law (isolated.{u} 3) isolated_connected).2 1 fun _ _ h => h.elim
  have h := e.injective (Subtype.ext ((he 1).trans (he 0).symm))
  exact absurd (Multiplicative.ofAdd.injective h) (by decide)

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨⟨PUnit, 1⟩, 0, 1, fun h => ?_⟩
  have h0 : (0 : ZMod 3) + (1 : ℤˣ) • (0 : ZMod 3) = 0 + (1 : ℤˣ) • (1 : ZMod 3) :=
    congrArg (fun g : Relabelling 3 PUnit.{u + 1} => g.axes PUnit.unit 0) h
  exact absurd h0 (by decide)

noncomputable def source : Registration arena.{u} (type_of% @exists_hidden_symmetry_iff.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_hidden_symmetry_iff.{u}, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_hidden_symmetry_iff.{u})
    (Realization signature.{u}) Unit Unit where
  unitName := .str ``exists_hidden_symmetry_iff "__information_unit"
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
    (realize signature (fun _ p a => staggered p.2 a)
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ObserverMemory.CellNetworks.HiddenRotations
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "arg", "body", "body", "arg", "body", "body", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ExistsHiddenSymmetryIff

namespace UniformRotationMemSymmetriesIff

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Type u)
    (fun _ => ZMod 3)
    (fun p => Relabelling 3 p)

private noncomputable def actual : Realization signature.{u} :=
  realize signature (fun _ _ a => ⟨1, fun _ => rotation a⟩)
    (fun e => nomatch e)

/-- All rotations of the axes are declared to be the identity. -/
private noncomputable def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law F := ∀ {V : Type u} (N : Network 3 V) {b : ZMod 3} (_ : b ≠ 0),
    F.readout () V b ∈ N.symmetries ↔ ∀ i j, N.graph.Adj i j → Perm.sign (N.label i j) = 1

private theorem rejected_fails : ¬ arena.{u}.Law rejected := by
  intro law
  have h : Perm.sign (swap (0 : ZMod 3) 1) = 1 :=
    (law crossed.{u} (b := 1) (by decide)).1 (one_mem _) ⟨false⟩ ⟨true⟩ fun h =>
      Bool.false_ne_true (congrArg ULift.down h)
  exact absurd h (by decide)

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨PUnit, 0, 1, fun h => ?_⟩
  have h0 : (0 : ZMod 3) + 0 = 0 + 1 :=
    congrArg (fun g : Relabelling 3 PUnit.{u + 1} => g.axes PUnit.unit 0) h
  exact absurd h0 (by decide)

noncomputable def source : Registration arena.{u}
    (type_of% @uniform_rotation_mem_symmetries_iff.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@uniform_rotation_mem_symmetries_iff.{u}, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@uniform_rotation_mem_symmetries_iff.{u})
    (Realization signature.{u}) Unit Unit where
  unitName := .str ``uniform_rotation_mem_symmetries_iff "__information_unit"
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
    (realize signature (fun _ _ a => ⟨1, fun _ => rotation a⟩)
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ObserverMemory.CellNetworks.HiddenRotations
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end UniformRotationMemSymmetriesIff

end Reg.D5.S3.ObserverMemory.CellNetworks.HiddenRotations
