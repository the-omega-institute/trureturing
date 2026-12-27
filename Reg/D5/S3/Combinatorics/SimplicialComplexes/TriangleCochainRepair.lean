import D5.S3.Combinatorics.SimplicialComplexes.TriangleCochainRepair
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Reg.Support.FiniteRings.TwoElementRing
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observations of the coboundary of a function on ordered triples and of the number of triples
that an edge function read off at a vertex fails to reproduce. -/

compile_only_with_mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.SimplicialComplexes.TriangleCochainRepair

open _root_.D5.S3.Combinatorics.SimplicialComplexes.TriangleCochainRepair
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega.FiniteCount
open Omega.SimplicialCoboundary

noncomputable section

universe u v

private abbrev Bit : Type v := ULift.{v} Bool

/-- The bits with exclusive or. -/
private abbrev bits : Omega.AddCommGroup Bit.{v} :=
  ⟨fun _ => ⟨false⟩, fun a b => ⟨Bool.xor a.down b.down⟩, fun a => a⟩

private theorem bits_laws : bits.{v}.Laws := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; cases a <;> cases b <;> cases c <;> rfl
  · rintro ⟨a⟩ ⟨b⟩; cases a <;> cases b <;> rfl
  · rintro ⟨a⟩; cases a <;> rfl
  · rintro ⟨a⟩; cases a <;> rfl

private theorem zero_ne_one : ¬ (⟨false⟩ : Bit.{v}) = ⟨true⟩ := fun h =>
  Bool.noConfusion (congrArg ULift.down h)

/-- The function on triples of bits that returns the last bit. -/
private abbrev last : C2 Bit.{u} Bit.{v} := fun _ _ k => ⟨k.down⟩

namespace AlternatingCoboundary

set_option linter.checkUnivs false in
private abbrev sig : Signature :=
  signature (Σ V : Type u, Σ A : Type v, Σ _ : Omega.AddCommGroup A, Σ _ : C2 V A, Σ _ : V,
    Σ _ : V, V) (fun p => p.1) (fun p => p.2.1)

private def actual : Realization sig.{u, v} :=
  realize sig (fun _ p k =>
    d2 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2 k) (fun e => nomatch e)

/-- Every coboundary is zero. -/
private def rejected : Realization sig.{u, v} :=
  realize sig (fun _ p _ => p.2.2.1.zero) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{u, v}
  Law R := ∀ {V : Type u} {A : Type v} {G : Omega.AddCommGroup A} (_ : G.Laws),
    (∀ (e : C1 V A) (i j k : V), d1 G e i j k = G.add (G.sub (e j k) (e i k)) (e i j)) ∧
      ∀ (F : C2 V A) (r i j k : V), R.readout () ⟨V, A, G, F, r, i, j⟩ k =
        G.sub (G.add (G.sub (F i j k) (F r j k)) (F r i k)) (F r i j)

private theorem rejected_law : ¬ arena.{u, v}.Law rejected := fun h =>
  zero_ne_one.{v} ((h bits_laws).2 last ⟨false⟩ ⟨false⟩ ⟨false⟩ ⟨true⟩)

private theorem dependence : ObservationalDependence sig.{u, v} actual :=
  fun _ => ⟨⟨Bit, Bit, bits, last, ⟨false⟩, ⟨false⟩, ⟨false⟩⟩, ⟨false⟩, ⟨true⟩, zero_ne_one.{v}⟩

def source : Registration arena.{u, v} (type_of% @alternating_signs.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@alternating_signs.{u, v}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.{u, v}.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@alternating_signs.{u, v}) (Realization sig.{u, v}) Unit Unit where
  unitName := .str ``alternating_signs "audit"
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
  readout := some (realize sig.{u, v} (fun _ p k =>
    d2 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2 k)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SimplicialComplexes.TriangleCochainRepair
    definition := none
    coordinates := #[0, 1, 2, 4, 5, 6, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "body", "body", "body", "body",
        "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end AlternatingCoboundary

namespace Counts

set_option linter.checkUnivs false in
private abbrev sig : Signature :=
  signature (Σ V : Type u, Σ A : Type v, Σ _ : Omega.AddCommGroup A, C2 V A) (fun p => C1 p.1 p.2.1)
    (fun _ => Nat → Prop)

private def actual : Realization sig.{u, v} :=
  realize sig (fun _ p e => HasCount Eq (FaceError p.2.2.1 p.2.2.2 e)) (fun e => nomatch e)

/-- No number counts the triples. -/
private def rejected : Realization sig.{u, v} :=
  realize sig (fun _ _ _ _ => False) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{u, v}
  Law R := ∀ {V : Type u} {A : Type v} {G : Omega.AddCommGroup A} (_ : G.Laws) {n : Nat}
      (_ : HasNumbering (@Eq V) n) (_ : ∀ a : A, a = G.zero ∨ ¬ a = G.zero) (F : C2 V A),
    (∃ errors : V → Nat, ∀ r, HasCount Eq (FaceError G F (H2 r F)) (errors r)) ∧
      (∀ e : C1 V A, Exists (R.readout () ⟨V, A, G, F⟩ e)) ∧
      Exists (HasCount Eq (TetraDefect G F))

private theorem rejected_law : ¬ arena.{u, v}.Law rejected := fun h =>
  let ⟨_, impossible⟩ := (h bits_laws (V := PUnit) (n := 1)
    Reg.Support.FiniteRings.TwoElementRing.point_numbering
    (fun a => Classical.em (a = bits.zero)) (fun _ _ _ => ⟨false⟩)).2.1 (fun _ _ => ⟨false⟩)
  impossible

private theorem dependence : ObservationalDependence sig.{u, v} actual :=
  fun _ => ⟨⟨PUnit, Bit, bits, fun _ _ _ => ⟨false⟩⟩, fun _ _ => ⟨false⟩, fun _ _ => ⟨true⟩,
    fun h =>
      have none : HasCount Eq (FaceError bits.{v} (fun _ _ _ => ⟨false⟩) fun _ _ => ⟨true⟩) 0 :=
        (congrFun h 0).mp (hasCount_zero fun _ different => different rfl)
      hasCount_zero_iff.1 none (⟨⟩, ⟨⟩, ⟨⟩) zero_ne_one⟩

def source : Registration arena.{u, v} (type_of% @counts_exist.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@counts_exist.{u, v}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.{u, v}.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@counts_exist.{u, v}) (Realization sig.{u, v}) Unit Unit where
  unitName := .str ``counts_exist "audit"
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
  readout := some (realize sig.{u, v} (fun _ p e => HasCount Eq (FaceError p.2.2.1 p.2.2.2 e))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SimplicialComplexes.TriangleCochainRepair
    definition := none
    coordinates := #[0, 1, 2, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg", "fn", "arg",
        "body", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Counts

end

end Reg.D5.S3.Combinatorics.SimplicialComplexes.TriangleCochainRepair
