import Batteries.Tactic.OpenPrivate
import D5.S3.Combinatorics.SpectralGraph.VisibleDimension.IrreducibleLength
import Mathlib.RingTheory.SimpleModule.Rank
import Reg.D5.S3.Combinatorics.SpectralGraph.VisibleDimension.SpectralDecomposition
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observation of the number of irreducible summands and of visible dimensions. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.SpectralGraph.VisibleDimension.IrreducibleLength

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open Module
open _root_.D5.S3.Combinatorics.SpectralGraph.VisibleDimension.SpectralDecomposition
open _root_.D5.S3.Combinatorics.SpectralGraph.VisibleDimension.IrreducibleLength
open _root_.Reg.D5.S3.Combinatorics.SpectralGraph.VisibleDimension.SpectralDecomposition
open private isIrreducible_iff_isAtom from
  D5.S3.Combinatorics.SpectralGraph.VisibleDimension.IrreducibleLength

universe u v w

/-- A representation on a line has no subrepresentations except zero and itself. -/
theorem eq_bot_or_eq_top_of_line {k : Type v} {E : Type w} {G : Type u} [Field k] [Group G]
    [AddCommGroup E] [Module k E] {ρ : Representation k G E} (h : finrank k E = 1)
    (U : Subrepresentation ρ) : U = ⊥ ∨ U = ⊤ := by
  have h1 : IsSimpleModule k E := isSimpleModule_iff_finrank_eq_one.2 h
  have := h1.toIsSimpleOrder
  exact (eq_bot_or_eq_top U.toSubmodule).imp (fun h => Subrepresentation.toSubmodule_injective h)
    fun h => Subrepresentation.toSubmodule_injective h

/-- A representation on a line is irreducible. -/
theorem top_irreducible {k : Type v} {E : Type w} {G : Type u} [Field k] [Group G]
    [AddCommGroup E] [Module k E] (ρ : Representation k G E) (h : finrank k E = 1) :
    (⊤ : Subrepresentation ρ).toRepresentation.IsIrreducible := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := k) (by omega)
  rw [isIrreducible_iff_isAtom]
  exact ⟨fun h => bot_ne_top (α := Submodule k E) (congrArg Subrepresentation.toSubmodule h).symm,
    fun U hU => (eq_bot_or_eq_top_of_line h U).resolve_right hU.ne⟩

/-- A space is the direct sum of one copy of itself. -/
theorem top_internal {k : Type v} {E : Type w} [Field k] [AddCommGroup E] [Module k E] :
    DirectSum.IsInternal fun _ : PUnit.{u + 1} => (⊤ : Submodule k E) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨fun i => ?_, by simp⟩
  rw [show (⨆ (j : PUnit.{u + 1}) (_ : j ≠ i), (⊤ : Submodule k E)) = ⊥ from
    iSup₂_eq_bot.2 fun j hj => (hj (Subsingleton.elim _ _)).elim]
  exact disjoint_bot_right

namespace IrreducibleDecomposition

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Unit)
    (fun _ => Type w) (fun _ => ℕ)

private noncomputable def actual : Realization signature.{w} :=
  realize signature (fun _ _ ι => Nat.card ι) (fun e => nomatch e)

/-- The number of irreducible summands is replaced by zero. -/
private def rejected : Realization signature.{w} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{w}
  Law R := ∀ {G : Type u} [Group G] {Y : Type v} [Fintype Y] [MulAction G Y],
    (∃ U : Fin (irrLength G Y) → Subrepresentation (permRep G Y),
      DirectSum.IsInternal (fun i => (U i).toSubmodule) ∧
      ∀ i, (U i).toRepresentation.IsIrreducible) ∧
    ∀ {ι : Type w} [DecidableEq ι] (U : ι → Subrepresentation (permRep G Y)),
      DirectSum.IsInternal (fun i => (U i).toSubmodule) →
      (∀ i, (U i).toRepresentation.IsIrreducible) →
        Finite ι ∧ R.readout () () ι = irrLength G Y

private theorem rejected_fails : ¬ arena.{u, v, w}.Law rejected := by
  intro law
  have h0 : finrank ℝ (EuclideanSpace ℝ PUnit.{v + 1}) = 1 := by simp
  have h := (law (G := PUnit.{u + 1}) (Y := PUnit.{v + 1})).2 (ι := PUnit.{w + 1})
    (fun _ => ⊤) top_internal fun _ => top_irreducible _ h0
  have h' := (irreducible_decomposition (G := PUnit.{u + 1}) (Y := PUnit.{v + 1})).2
    (ι := PUnit.{w + 1}) (fun _ => ⊤) top_internal fun _ => top_irreducible _ h0
  have h2 : 0 = Nat.card PUnit.{w + 1} := h.2.trans h'.2.symm
  rw [Nat.card_unique] at h2
  exact zero_ne_one h2

private theorem dependence : ObservationalDependence signature.{w} actual := by
  intro _
  refine ⟨(), PEmpty.{w + 1}, PUnit.{w + 1}, ?_⟩
  change Nat.card PEmpty.{w + 1} ≠ Nat.card PUnit.{w + 1}
  rw [Nat.card_of_isEmpty, Nat.card_unique]
  exact zero_ne_one

noncomputable def source :
    Registration arena.{u, v, w} (type_of% @irreducible_decomposition.{u, v, w}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@irreducible_decomposition.{u, v, w}, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@irreducible_decomposition.{u, v, w})
    (Realization signature.{w}) Unit Unit where
  unitName := .str ``irreducible_decomposition "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v, w}⟩
  objectArena := .source ⟨arena.{u, v, w}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v, w} ⟨source.{u, v, w}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature (fun _ _ ι => Nat.card ι) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SpectralGraph.VisibleDimension.IrreducibleLength
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "body", "body", "body", "body",
        "body", "arg", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end IrreducibleDecomposition

namespace RangeVisibleDim

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ Y : Type v, Σ _ : Fintype Y, Σ _ : DecidableEq Y, Y)
    (fun p => Matrix p.1 p.1 ℝ) (fun _ => ℕ)

private noncomputable def actual : Realization signature.{v} :=
  realize signature (fun _ ⟨_, _, _, y⟩ K => visibleDim K y) (fun e => nomatch e)

/-- Every visible dimension is replaced by zero. -/
private def rejected : Realization signature.{v} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{v}
  Law R := ∀ {G : Type u} [Group G] {Y : Type v} [fY : Fintype Y] [MulAction G Y]
    [dY : DecidableEq Y] [MulAction.IsPretransitive G Y] (y : Y),
    {v | ∃ K : Matrix Y Y ℝ, K.IsSymm ∧ (∀ (g : G) (x y : Y), K (g • x) (g • y) = K x y) ∧
      R.readout () ⟨Y, fY, dY, y⟩ K = v} = Set.Icc 1 (irrLength G Y)

private theorem rejected_fails : ¬ arena.{u, v}.Law rejected := by
  intro law
  have h := (Set.ext_iff.1 (law (G := PUnit.{u + 1}) PUnit.unit.{v + 1}) 0).1
    ⟨0, Matrix.isSymm_zero, fun _ _ _ => rfl, rfl⟩
  exact absurd h.1 (by decide)

private theorem dependence : ObservationalDependence signature.{v} actual := by
  intro _
  refine ⟨⟨ULift.{v} Bool, inferInstance, inferInstance, ⟨false⟩⟩,
    (0 : Matrix (ULift.{v} Bool) (ULift.{v} Bool) ℝ),
    (Matrix.single ⟨true⟩ ⟨false⟩ 1 : Matrix (ULift.{v} Bool) (ULift.{v} Bool) ℝ), ?_⟩
  change visibleDim 0 _ ≠ visibleDim _ _
  have h1 : visibleDim (0 : Matrix (ULift.{v} Bool) (ULift.{v} Bool) ℝ) ⟨false⟩ ≤ 1 :=
    visibleDim_le_one (Matrix.zero_mulVec _)
  have h2 := (visibleDim_single (a := (⟨false⟩ : ULift.{v} Bool)) (b := ⟨true⟩) (by simp)).2
  exact fun h => absurd (h2.trans (h.symm.le.trans h1)) (by decide)

noncomputable def source : Registration arena.{u, v} (type_of% @range_visibleDim.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@range_visibleDim.{u, v}, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@range_visibleDim.{u, v})
    (Realization signature.{v}) Unit Unit where
  unitName := .str ``range_visibleDim "__information_unit"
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
    (realize signature (fun _ ⟨_, _, _, y⟩ K => visibleDim K y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SpectralGraph.VisibleDimension.IrreducibleLength
    definition := none
    coordinates := #[2, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg",
        "arg", "body", "arg", "body", "arg", "arg", "fn", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RangeVisibleDim

namespace VisibleDimLeCardOrbits

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ Y : Type v, Σ _ : Fintype Y, Σ _ : DecidableEq Y, Matrix Y Y ℝ)
    (fun p => p.1) (fun _ => ℕ)

private noncomputable def actual : Realization signature.{v} :=
  realize signature (fun _ ⟨_, _, _, K⟩ y => visibleDim K y) (fun e => nomatch e)

/-- Every visible dimension is replaced by two. -/
private def rejected : Realization signature.{v} :=
  realize signature (fun _ _ _ => 2) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{v}
  Law R := ∀ {G : Type u} [Group G] {Y : Type v} [fY : Fintype Y] [MulAction G Y]
    [dY : DecidableEq Y] {K : Matrix Y Y ℝ}
    (_ : ∀ (g : G) (x y : Y), K (g • x) (g • y) = K x y) (y : Y),
    R.readout () ⟨Y, fY, dY, K⟩ y ≤
      Nat.card (MulAction.orbitRel.Quotient (MulAction.stabilizer G y) Y)

private theorem rejected_fails : ¬ arena.{u, v}.Law rejected := by
  intro law
  have h := law (G := PUnit.{u + 1}) (K := 0) (fun _ _ _ => rfl) PUnit.unit.{v + 1}
  have h1 : Subsingleton (MulAction.orbitRel.Quotient
      (MulAction.stabilizer PUnit.{u + 1} PUnit.unit.{v + 1}) PUnit.{v + 1}) :=
    ⟨fun a b => Quotient.inductionOn₂ a b fun _ _ => rfl⟩
  have h2 := Finite.card_le_one_iff_subsingleton.2 h1
  exact absurd (le_trans h h2) (by decide : ¬ 2 ≤ 1)

private theorem dependence : ObservationalDependence signature.{v} actual := by
  intro _
  refine ⟨⟨ULift.{v} Bool, inferInstance, inferInstance, Matrix.single ⟨true⟩ ⟨false⟩ 1⟩,
    (⟨true⟩ : ULift.{v} Bool), (⟨false⟩ : ULift.{v} Bool), ?_⟩
  change visibleDim _ _ ≠ visibleDim _ _
  have h2 := visibleDim_single (a := (⟨false⟩ : ULift.{v} Bool)) (b := ⟨true⟩) (by simp)
  exact fun h => absurd (h2.2.trans (h.symm.le.trans h2.1)) (by decide)

noncomputable def source :
    Registration arena.{u, v} (type_of% @visibleDim_le_card_orbits.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@visibleDim_le_card_orbits.{u, v}, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@visibleDim_le_card_orbits.{u, v})
    (Realization signature.{v}) Unit Unit where
  unitName := .str ``visibleDim_le_card_orbits "__information_unit"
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
    (realize signature (fun _ ⟨_, _, _, K⟩ y => visibleDim K y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SpectralGraph.VisibleDimension.IrreducibleLength
    definition := none
    coordinates := #[2, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "fn",
        "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end VisibleDimLeCardOrbits

end Reg.D5.S3.Combinatorics.SpectralGraph.VisibleDimension.IrreducibleLength
