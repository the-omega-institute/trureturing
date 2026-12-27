import D5.S3.Combinatorics.Graph.CartesianProduct.CycleLineAutomorphisms
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Sets of differing coordinates, and images of points under permutations. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.CartesianProduct.CycleLineAutomorphisms

open Equiv
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.D5.S3.Combinatorics.Graph.CartesianProduct.CycleLineAutomorphisms

universe u

namespace ReachableIff

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ ι : Type u, Σ L : ι → ℕ, Torus L)
    (fun p => Torus p.2.1)
    (fun p => Set p.1)

private noncomputable def actual : Realization signature.{u} :=
  realize signature (fun _ p a => {e | p.2.2 e ≠ a e})
    (fun e => nomatch e)

/-- Any two points are declared to differ in all coordinates. -/
private noncomputable def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => Set.univ) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law F := ∀ {ι : Type u} [DecidableEq ι] {L : ι → ℕ} (x y : Torus L),
    (torusGraph L).Reachable x y ↔ (F.readout () ⟨ι, L, x⟩ y).Finite

private theorem rejected_fails : ¬ arena.{u}.Law rejected := by
  intro law
  have h := (law (ι := ULift.{u} ℕ) (L := fun _ => 2) 0 0).1 (SimpleGraph.Reachable.refl _)
  exact Set.infinite_univ h

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨⟨PUnit, fun _ => 2, 0⟩, 0, 1, fun h => ?_⟩
  have h1 : ((0 : ZMod 2) ≠ 0) = ((0 : ZMod 2) ≠ 1) :=
    congrArg (fun s : Set PUnit.{u + 1} => PUnit.unit ∈ s) h
  exact absurd h1.symm (by decide)

noncomputable def source : Registration arena.{u} (type_of% @reachable_iff.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@reachable_iff.{u}, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@reachable_iff.{u})
    (Realization signature.{u}) Unit Unit where
  unitName := .str ``reachable_iff "__information_unit"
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
    (realize signature (fun _ p a => {e | p.2.2 e ≠ a e})
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.CartesianProduct.CycleLineAutomorphisms
    definition := none
    coordinates := #[0, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ReachableIff

namespace EqAffineIff

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ ι : Type u, Σ _ : DecidableEq ι, Σ L : ι → ℕ, Σ _ : Perm ι, Σ _ : ι → ℤˣ,
      Σ _ : Torus L → Torus L, Torus L)
    (fun p => p.1)
    (fun p => Torus p.2.2.1)

private noncomputable def actual : Realization signature.{u} :=
  realize signature (fun _ p a => p.2.2.2.2.2.1 p.2.2.2.2.2.2 +
    p.2.2.2.2.1 a • @unit p.1 p.2.1 p.2.2.1 (p.2.2.2.1 a))
    (fun e => nomatch e)

/-- Every step is declared to end at the origin. -/
private noncomputable def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law F := ∀ {ι : Type u} [i : DecidableEq ι] {L : ι → ℕ} [Finite ι] (P : Perm ι)
    (hP : ∀ e, L (P e) = L e) (ε : ι → ℤˣ) (a : Torus L) (f : Torus L → Torus L),
    f = affine P hP ε a ↔
      f 0 = a ∧ ∀ x e, f (x + unit L e) = F.readout () ⟨ι, i, L, P, ε, f, x⟩ e

private theorem rejected_fails : ¬ arena.{u}.Law rejected := by
  intro law
  obtain ⟨h1, h2⟩ := (law (ι := PUnit) (L := fun _ => 2) 1 (fun _ => rfl) 1 1 _).1 rfl
  have h3 := h2 (-unit _ PUnit.unit) PUnit.unit
  rw [neg_add_cancel, h1] at h3
  exact absurd (congrFun h3 PUnit.unit : (1 : ZMod 2) = 0) (by decide)

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨⟨ULift.{u} Bool, inferInstance, fun _ => 2, 1, 1, id, 0⟩, ⟨false⟩, ⟨true⟩, fun h => ?_⟩
  have h1 : (0 : ZMod 2) + (1 : ℤˣ) • unit (fun _ : ULift.{u} Bool => 2) ⟨false⟩ ⟨false⟩ =
      0 + (1 : ℤˣ) • unit (fun _ : ULift.{u} Bool => 2) ⟨true⟩ ⟨false⟩ := congrFun h ⟨false⟩
  simp [unit] at h1

noncomputable def source : Registration arena.{u} (type_of% @eq_affine_iff.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@eq_affine_iff.{u}, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@eq_affine_iff.{u})
    (Realization signature.{u}) Unit Unit where
  unitName := .str ``eq_affine_iff "__information_unit"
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
    (realize signature (fun _ p a => p.2.2.2.2.2.1 p.2.2.2.2.2.2 +
    p.2.2.2.2.1 a • @unit p.1 p.2.1 p.2.2.1 (p.2.2.2.1 a))
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.CartesianProduct.CycleLineAutomorphisms
    definition := none
    coordinates := #[0, 2, 4, 6, 8, 9]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "arg",
        "arg", "body", "body", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end EqAffineIff

namespace AffineEqAffineIff

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ ι : Type u, Perm ι)
    (fun p => p.1)
    (fun p => p.1)

private noncomputable def actual : Realization signature.{u} :=
  realize signature (fun _ p a => p.2 a)
    (fun e => nomatch e)

/-- Every direction is declared to be kept. -/
private noncomputable def rejected : Realization signature.{u} :=
  realize signature (fun _ _ a => a) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law F := ∀ {ι : Type u} {L : ι → ℕ} {P P' : Perm ι} (hP : ∀ e, L (P e) = L e)
    (hP' : ∀ e, L (P' e) = L e) (ε ε' : ι → ℤˣ) (a a' : Torus L),
    affine P hP ε a = affine P' hP' ε' a' ↔
      a = a' ∧ ∀ e, L e ≠ 1 → F.readout () ⟨ι, P⟩ e = P' e ∧ (L e ≠ 2 → ε e = ε' e)

private theorem rejected_fails : ¬ arena.{u}.Law rejected := by
  intro law
  let P : Perm (ULift.{u} Bool) := swap ⟨false⟩ ⟨true⟩
  have hP : ∀ e, (fun _ : ULift.{u} Bool => 2) (P e) = (fun _ => 2) e := fun _ => rfl
  have h : (⟨false⟩ : ULift.{u} Bool) = P ⟨false⟩ :=
    (((law hP hP 1 1 (0 : Torus fun _ : ULift.{u} Bool => 2) 0).1 rfl).2 ⟨false⟩
      (by decide : 2 ≠ 1)).1
  rw [swap_apply_left] at h
  exact Bool.false_ne_true (congrArg ULift.down h)

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  exact ⟨⟨ULift.{u} Bool, 1⟩, ⟨false⟩, ⟨true⟩, fun h => Bool.false_ne_true (congrArg ULift.down h)⟩

noncomputable def source : Registration arena.{u} (type_of% @affine_eq_affine_iff.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@affine_eq_affine_iff.{u}, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@affine_eq_affine_iff.{u})
    (Realization signature.{u}) Unit Unit where
  unitName := .str ``affine_eq_affine_iff "__information_unit"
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
    (realize signature (fun _ p a => p.2 a)
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.CartesianProduct.CycleLineAutomorphisms
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end AffineEqAffineIff

namespace AutomorphismIff

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ ι : Type u, Σ L : ι → ℕ, Perm (Torus L))
    (fun p => Torus p.2.1)
    (fun p => Torus p.2.1)

private noncomputable def actual : Realization signature.{u} :=
  realize signature (fun _ p a => p.2.2 a)
    (fun e => nomatch e)

/-- Every point is declared to be sent to the origin. -/
private noncomputable def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law F := ∀ {ι : Type u} [DecidableEq ι] {L : ι → ℕ} [Finite ι]
    (_ : ∀ e f, e ≠ f → L e = 4 → L f ≠ 2 ∧ L f ≠ 4) (σ : Perm (Torus L)),
    (∀ x y, (torusGraph L).Adj (σ x) (F.readout () ⟨ι, L, σ⟩ y) ↔ (torusGraph L).Adj x y) ↔
      ∃ (P : Perm ι) (hP : ∀ e, L (P e) = L e) (ε : ι → ℤˣ) (a : Torus L),
        σ = affine P hP ε a

private theorem rejected_fails : ¬ arena.{u}.Law rejected := by
  intro law
  have h := (law (ι := PUnit) (L := fun _ => 2) (fun _ _ h => absurd rfl h) 1).2
    ⟨1, fun _ => rfl, 1, 0,
      Equiv.coe_inj.1 ((eq_affine_iff _ _ _ _ _).2 ⟨rfl, fun x e => by simp⟩)⟩
  let v : Torus fun _ : PUnit.{u + 1} => 2 := unit _ PUnit.unit
  have h1 : (torusGraph fun _ : PUnit.{u + 1} => 2).Adj v 0 := by
    rw [torusGraph, SimpleGraph.addCayley_adj']
    refine ⟨fun h0 => ?_, v, ⟨PUnit.unit, rfl⟩, Or.inr (zero_add v).symm⟩
    exact absurd (congrFun h0 PUnit.unit : (1 : ZMod 2) = 0) (by decide)
  exact (torusGraph _).loopless.irrefl v ((h v v).1 h1)

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨⟨PUnit, fun _ => 2, 1⟩, 0, 1, fun h => ?_⟩
  have h0 : (0 : ZMod 2) = 1 := congrFun h PUnit.unit
  exact absurd h0 (by decide)

noncomputable def source : Registration arena.{u} (type_of% @automorphism_iff.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@automorphism_iff.{u}, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@automorphism_iff.{u})
    (Realization signature.{u}) Unit Unit where
  unitName := .str ``automorphism_iff "__information_unit"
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
    (realize signature (fun _ p a => p.2.2 a)
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.CartesianProduct.CycleLineAutomorphisms
    definition := none
    coordinates := #[0, 2, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "body", "body", "fn",
        "arg", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end AutomorphismIff

end Reg.D5.S3.Combinatorics.Graph.CartesianProduct.CycleLineAutomorphisms
