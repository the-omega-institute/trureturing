import D5.S3.ObserverMemory.CellNetworks.DirectionCouplings
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Couplings of directions, and rotations that depend on the cell through one sign. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.ObserverMemory.CellNetworks.DirectionCouplings

open Equiv
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.D5.S3.ObserverMemory.CellNetworks.Symmetries
open _root_.D5.S3.ObserverMemory.CellNetworks.HiddenRotations
open _root_.D5.S3.ObserverMemory.CellNetworks.DirectionCouplings
open _root_.D5.S3.Combinatorics.Graph.CartesianProduct.CycleLineAutomorphisms

universe u

namespace LabelStep

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ ι : Type u, ι → Perm (ZMod 3))
    (fun p => p.1)
    (fun _ => Perm (ZMod 3))

private noncomputable def actual : Realization signature.{u} :=
  realize signature (fun _ p a => p.2 a)
    (fun e => nomatch e)

/-- All couplings are declared to be trivial. -/
private noncomputable def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law F := ∀ {ι : Type u} [DecidableEq ι] {L : ι → ℕ} [Finite ι] (s : ι → Perm (ZMod 3))
    (x : Torus L) {e : ι} (_ : L e ≠ 1),
    (directionNetwork L s).label x (x + unit L e) = F.readout () ⟨ι, s⟩ e ∧
      (directionNetwork L s).label (x + unit L e) x = s e

private theorem rejected_fails : ¬ arena.{u}.Law rejected := by
  intro law
  let L : PUnit.{u + 1} → ℕ := fun _ => 2
  have h1 := (law (L := L) (fun _ => swap 0 1) 0 (e := PUnit.unit) (by decide : 2 ≠ 1)).1
  have h2 := (label_step (L := L) (fun _ => swap 0 1) 0 (e := PUnit.unit) (by decide : 2 ≠ 1)).1
  have h3 : swap (0 : ZMod 3) 1 = 1 := h2.symm.trans h1
  exact absurd h3 (by decide)

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨⟨ULift.{u} Bool, fun b => if b.down then swap 0 1 else 1⟩, ⟨false⟩, ⟨true⟩, ?_⟩
  exact (by decide : (1 : Perm (ZMod 3)) ≠ swap 0 1)

noncomputable def source : Registration arena.{u} (type_of% @label_step.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@label_step.{u}, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@label_step.{u})
    (Realization signature.{u}) Unit Unit where
  unitName := .str ``label_step "__information_unit"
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
    owner := `D5.S3.ObserverMemory.CellNetworks.DirectionCouplings
    definition := none
    coordinates := #[0, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg",
        "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end LabelStep

namespace MemHiddenSymmetriesIff

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ ι : Type u, Σ _ : ι → ℕ, Σ _ : Fintype ι, ι → Perm (ZMod 3))
    (fun _ => ZMod 3)
    (fun p => Relabelling 3 (Torus p.2.1))

private noncomputable def actual : Realization signature.{u} :=
  realize signature (fun _ p a => staggered (@directionSign p.1 p.2.1 p.2.2.1 p.2.2.2) a)
    (fun e => nomatch e)

/-- All staggered rotations are declared to be the identity. -/
private noncomputable def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law F := ∀ {ι : Type u} [DecidableEq ι] {L : ι → ℕ} [i : Fintype ι] (_ : ∀ e, L e ≠ 1)
    (s : ι → Perm (ZMod 3)) (g : Relabelling 3 (Torus L)),
    g ∈ hiddenSymmetries (directionNetwork L s) ↔ ∃ a : ZMod 3,
      g = F.readout () ⟨ι, L, i, s⟩ a ∧ (a = 0 ∨ ∀ e, Perm.sign (s e) = -1 → Even (L e))

private theorem rejected_fails : ¬ arena.{u}.Law rejected := by
  intro law
  have hL : ∀ e : PUnit.{u + 1}, (fun _ : PUnit.{u + 1} => 2) e ≠ 1 := fun _ =>
    (by decide : 2 ≠ 1)
  obtain ⟨a, h, -⟩ := (law hL 1 _).1 ((mem_hiddenSymmetries_iff hL 1 _).2
    ⟨1, rfl, Or.inr fun _ _ => (by decide : Even 2)⟩)
  have h0 : (0 : ZMod 3) + directionSign (1 : PUnit.{u + 1} → Perm (ZMod 3))
      (0 : Torus fun _ => 2) • (1 : ZMod 3) = 0 := congrArg (fun g => g.axes 0 0) h
  simp [directionSign] at h0

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨⟨PUnit, fun _ => 2, inferInstance, 1⟩, 0, 1, fun h => ?_⟩
  have h0 : (0 : ZMod 3) + directionSign (1 : PUnit.{u + 1} → Perm (ZMod 3))
      (0 : Torus fun _ => 2) • (0 : ZMod 3) = 0 + directionSign (1 : PUnit.{u + 1} → Perm (ZMod 3))
      (0 : Torus fun _ => 2) • (1 : ZMod 3) := congrArg (fun g => g.axes 0 0) h
  simp [directionSign] at h0

noncomputable def source : Registration arena.{u} (type_of% @mem_hiddenSymmetries_iff.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@mem_hiddenSymmetries_iff.{u}, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mem_hiddenSymmetries_iff.{u})
    (Realization signature.{u}) Unit Unit where
  unitName := .str ``mem_hiddenSymmetries_iff "__information_unit"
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
    (realize signature (fun _ p a => staggered (@directionSign p.1 p.2.1 p.2.2.1 p.2.2.2) a)
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ObserverMemory.CellNetworks.DirectionCouplings
    definition := none
    coordinates := #[0, 2, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "arg", "body",
        "fn", "arg", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end MemHiddenSymmetriesIff

namespace MemSymmetriesIffAffine

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ ι : Type u, Σ _ : ι → ℕ, Σ _ : Fintype ι, Σ _ : ι → Perm (ZMod 3), Σ _ : ZMod 3, ZMod 3)
    (fun p => Torus p.2.1)
    (fun _ => Perm (ZMod 3))

private noncomputable def actual : Realization signature.{u} :=
  realize signature (fun _ p a =>
    rotation (2 * p.2.2.2.2.1 + @directionSign p.1 p.2.1 p.2.2.1 p.2.2.2.1 a • p.2.2.2.2.2))
    (fun e => nomatch e)

/-- The axes of all cells are declared to stay in place. -/
private noncomputable def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law F := ∀ {ι : Type u} [DecidableEq ι] {L : ι → ℕ} [i : Fintype ι] (_ : ∀ e, L e ≠ 1)
    (_ : ∀ e f, e ≠ f → L e = 4 → L f ≠ 2 ∧ L f ≠ 4) (s : ι → Perm (ZMod 3))
    (g : Relabelling 3 (Torus L)),
    g ∈ (directionNetwork L s).symmetries ↔
      ∃ (P : Perm ι) (δ : ZMod 3) (hP : IsCompatible L s P δ) (ε : ι → ℤˣ) (a : Torus L)
        (b : ZMod 3), (b = 0 ∨ ∀ e, Perm.sign (s e) = -1 → Even (L e)) ∧
        g.cells = affine P hP.length ε a ∧
        ∀ x, g.axes x = F.readout () ⟨ι, L, i, s, δ, b⟩ x

private theorem rejected_fails : ¬ arena.{u}.Law rejected := by
  intro law
  have hL : ∀ e : PUnit.{u + 1}, (fun _ : PUnit.{u + 1} => 2) e ≠ 1 := fun _ =>
    (by decide : 2 ≠ 1)
  have h1 := (mem_hiddenSymmetries_iff hL 1 (staggered (directionSign 1) 1)).2
    ⟨1, rfl, Or.inr fun _ _ => (by decide : Even 2)⟩
  obtain ⟨_, _, _, _, _, _, _, _, h⟩ := (law hL (fun _ _ h => absurd rfl h) 1 _).1 h1.1
  have h0 : (0 : ZMod 3) + directionSign (1 : PUnit.{u + 1} → Perm (ZMod 3))
      (0 : Torus fun _ => 2) • (1 : ZMod 3) = 0 := DFunLike.congr_fun (h 0) 0
  simp [directionSign] at h0

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨⟨PUnit, fun _ => 2, inferInstance, fun _ => swap 0 1, 0, 1⟩, 0, 1, fun h => ?_⟩
  have h0 : (0 : ZMod 3) + (2 * 0 + directionSign (fun _ : PUnit.{u + 1} => swap (0 : ZMod 3) 1)
      (0 : Torus fun _ => 2) • (1 : ZMod 3)) = 0 + (2 * 0 +
        directionSign (fun _ : PUnit.{u + 1} => swap (0 : ZMod 3) 1)
          (1 : Torus fun _ => 2) • (1 : ZMod 3)) := DFunLike.congr_fun h 0
  simp only [directionSign, Finset.univ_unique, Finset.prod_singleton] at h0
  exact absurd h0 (by decide +kernel)

noncomputable def source : Registration arena.{u} (type_of% @mem_symmetries_iff_affine.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@mem_symmetries_iff_affine.{u}, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mem_symmetries_iff_affine.{u})
    (Realization signature.{u}) Unit Unit where
  unitName := .str ``mem_symmetries_iff_affine "__information_unit"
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
    (realize signature (fun _ p a =>
    rotation (2 * p.2.2.2.2.1 + @directionSign p.1 p.2.1 p.2.2.1 p.2.2.2.1 a • p.2.2.2.2.2))
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ObserverMemory.CellNetworks.DirectionCouplings
    definition := none
    coordinates := #[0, 2, 6, 9, 13]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg", "arg",
        "body", "arg", "body", "arg", "body", "arg", "body", "arg", "body", "arg", "body", "arg",
        "arg", "body", "arg"]
      stateBinder := 14
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end MemSymmetriesIffAffine

end Reg.D5.S3.ObserverMemory.CellNetworks.DirectionCouplings
