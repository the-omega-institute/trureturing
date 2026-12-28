import D5.S3.Algebra.Heap.OrderedCoarseGraining
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observation of the group in the products along a glued boundary. The rejected realization
replaces every product by the unit in one occurrence of the group. -/

compile_only_with_mathlib

namespace Reg.D5.S3.Algebra.Heap.OrderedCoarseGraining

open _root_.D5.S3.Algebra.Heap.OrderedCoarseGraining
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega.SimplicialCoboundary (Gluings VertexChain)

noncomputable section

universe v u

private abbrev Bit : Type u := ULift.{u} Bool

/-- The two-element group. -/
private def bitGroup : Omega.GroupOps Bit.{u} (@Omega.Eq Bit.{u}) :=
  ⟨fun _ => ⟨false⟩, fun a b => ⟨a.down.xor b.down⟩, id⟩

private theorem bit_laws : bitGroup.{u}.Laws := by
  refine ⟨⟨fun _ => rfl, fun _ _ h => h.symm, fun _ _ _ h g => h.trans g⟩, ?_, ?_, ?_, ?_⟩
  · rintro a b c d ⟨⟩ ⟨⟩; rfl
  · rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; cases a <;> cases b <;> cases c <;> rfl
  · rintro ⟨a⟩; cases a <;> rfl
  · rintro ⟨a⟩; cases a <;> rfl

private theorem bit_ne : ¬ (⟨false⟩ : Bit.{u}) = ⟨true⟩ := fun h =>
  Bool.noConfusion (congrArg ULift.down h)

private abbrev Params := Σ A : Type u, A → A → Prop

private abbrev sig : Signature :=
  signature Params.{u} (fun p => Omega.GroupOps p.1 p.2) (fun p => Omega.GroupOps p.1 p.2)

private def actual : Realization sig.{u} :=
  realize sig (fun _ _ s => s) (fun e => nomatch e)

/-- Every product is replaced by the unit. -/
private def rejected : Realization sig.{u} :=
  realize sig (fun _ _ G => ⟨G.oneAt, fun _ _ => G.one, G.inv⟩) (fun e => nomatch e)

private theorem dependence : ObservationalDependence sig.{u} actual := by
  intro _
  exact ⟨⟨Bit, @Omega.Eq Bit⟩, bitGroup, ⟨fun _ => ⟨true⟩, fun a _ => a, id⟩, fun h =>
    bit_ne (congrArg Omega.GroupOps.one h)⟩

/-- The path with one vertex. -/
private abbrev still : VertexChain PUnit.{v} PUnit.unit PUnit.unit := .nil PUnit.unit

/-- The path with one edge. -/
private abbrev edge : VertexChain PUnit.{v} PUnit.unit PUnit.unit := .cons PUnit.unit still

namespace ReplaceMiddleFactor

private abbrev arena : Arena where
  signature := sig.{u}
  Law R := ∀ {A : Type u} {relation : A → A → Prop} (G : Omega.GroupOps A relation) (_ : G.Laws)
      (P B C D : A),
      G.eqv ((R.readout () ⟨A, relation⟩ G).mul (G.mul D C) P)
        (G.mul (G.mul (G.mul D B) P) (G.mul (G.mul (G.mul (G.inv P) (G.inv B)) C) P))

private theorem rejected_law : ¬ arena.Law rejected.{u} := fun h =>
  bit_ne (h bitGroup bit_laws ⟨false⟩ ⟨false⟩ ⟨false⟩ ⟨true⟩)

def source : Registration arena.{u} (type_of% @replace_middle_factor.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@replace_middle_factor, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@replace_middle_factor.{u}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``replace_middle_factor "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ s => s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.Heap.OrderedCoarseGraining
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg",
        "fn", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ReplaceMiddleFactor

namespace HolonomyAfterGluing

private abbrev arena : Arena where
  signature := sig.{u}
  Law R := ∀ {V : Sort v} {A : Type u} {relation : A → A → Prop}
      (G : Omega.GroupOps A relation) (_ : G.Laws) (U : V → V → A) {first last : V}
      {source target : VertexChain V first last} (steps : Gluings V first last source target),
      G.eqv (target.holonomy (R.readout () ⟨A, relation⟩ G) U)
        (G.mul (source.holonomy G U) (steps.cells G U))

private theorem rejected_law : ¬ arena.{v, u}.Law rejected.{u} := fun h =>
  bit_ne (h bitGroup bit_laws (fun _ _ => ⟨true⟩)
    (Gluings.glue still.{v} still edge still (.done _)))

def source : Registration arena.{v, u} (type_of% @holonomy_after_gluing.{v, u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@holonomy_after_gluing, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@holonomy_after_gluing.{v, u}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``holonomy_after_gluing "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ s => s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.Heap.OrderedCoarseGraining
    definition := none
    coordinates := #[1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "fn", "arg", "fn", "fn", "fn", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end HolonomyAfterGluing

namespace AnchoredCellEqLoop

private abbrev arena : Arena where
  signature := sig.{u}
  Law R := ∀ {V : Sort v} {A : Type u} {relation : A → A → Prop}
      (G : Omega.GroupOps A relation) (_ : G.Laws) (U : V → V → A)
      (_ : ∀ x y, G.eqv (U y x) (G.inv (U x y))) {first a b : V}
      (before : VertexChain V first a) (shared replacement : VertexChain V a b),
      G.eqv ((R.readout () ⟨A, relation⟩ G).anchoredCell (before.holonomy G U)
          (shared.holonomy G U) (replacement.holonomy G U))
        ((before.append (replacement.append (shared.reverse.append before.reverse))).holonomy
          G U)

private theorem rejected_law : ¬ arena.{v, u}.Law rejected.{u} := fun h =>
  bit_ne (h bitGroup bit_laws (fun _ _ => ⟨true⟩) (fun _ _ => rfl) still.{v} still edge)

def source : Registration arena.{v, u} (type_of% @anchored_cell_eq_loop.{v, u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@anchored_cell_eq_loop, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@anchored_cell_eq_loop.{v, u}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``anchored_cell_eq_loop "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ s => s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.Heap.OrderedCoarseGraining
    definition := none
    coordinates := #[1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "fn", "arg", "fn", "fn", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end AnchoredCellEqLoop

end

end Reg.D5.S3.Algebra.Heap.OrderedCoarseGraining
