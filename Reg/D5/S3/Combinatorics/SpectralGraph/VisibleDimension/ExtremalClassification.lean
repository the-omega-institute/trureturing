import D5.S3.Combinatorics.SpectralGraph.VisibleDimension.ExtremalClassification
import Reg.D5.S3.Combinatorics.SpectralGraph.VisibleDimension.SpectralDecomposition
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observation of the visible dimension in the classification of extremal matrices. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.SpectralGraph.VisibleDimension.ExtremalClassification

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open Module
open _root_.D5.S3.Combinatorics.SpectralGraph.VisibleDimension.SpectralDecomposition
open _root_.D5.S3.Combinatorics.SpectralGraph.VisibleDimension.ExtremalActions
open _root_.D5.S3.Combinatorics.SpectralGraph.VisibleDimension.ExtremalClassification
open _root_.Reg.D5.S3.Combinatorics.SpectralGraph.VisibleDimension.SpectralDecomposition

universe u

/-- The group of type A over a group of order five is not the group of all permutations of five
points. -/
theorem not_all_mem_typeA {A : Type u} [AddCommGroup A] [Fintype A] (hA : Fintype.card A = 5)
    (e : ULift.{u} (Fin 5) ≃ A × (Fin 0 → ZMod 2)) (h : ∀ σ, e.permCongr σ ∈ typeA A 0) :
    False := by
  have h1 : Nat.card (typeA A 0) ≤ 10 := by
    have h2 := (card_typeA_typeB A).2
    rw [Nat.card_eq_fintype_card (α := A), hA] at h2
    by_cases h3 : ∀ a : A, -a = a
    · rw [h2.1 0 h3]
      decide
    · rw [h2.2 0 (not_forall.1 h3)]
      decide
  have h4 : Nat.card (Equiv.Perm (ULift.{u} (Fin 5))) = 120 := by
    rw [Nat.card_perm, Nat.card_ulift, Nat.card_eq_fintype_card, Fintype.card_fin]
    rfl
  have h5 := Nat.card_le_card_of_injective
    (fun σ : Equiv.Perm (ULift.{u} (Fin 5)) => (⟨e.permCongr σ, h σ⟩ : typeA A 0))
    fun σ τ hστ => e.permCongr.injective (congrArg Subtype.val hστ)
  omega

/-- All permutations preserve the zero matrix. -/
theorem mem_autGroup_zero {X : Type u} (σ : Equiv.Perm X) :
    σ ∈ autGroup (0 : Matrix X X ℝ) := fun _ _ => rfl

namespace ExtremalClassificationReadout

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ X : Type u, Σ _ : Fintype X, Σ _ : DecidableEq X, Matrix X X ℝ)
    (fun p => p.1) (fun _ => ℕ)

private noncomputable def actual : Realization signature.{u} :=
  realize signature (fun _ ⟨_, _, _, K⟩ x => visibleDim K x) (fun e => nomatch e)

/-- Every visible dimension is replaced by three. -/
private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 3) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {X : Type u} [fX : Fintype X] [dX : DecidableEq X] {K : Matrix X X ℝ}
    (_ : K.IsSymm) [MulAction.IsPretransitive (autGroup K) X] {r m : ℕ} (_ : Odd m)
    (_ : Fintype.card X = 2 ^ r * m) {x : X}
    (_ : 2 * R.readout () ⟨X, fX, dX, K⟩ x = 2 ^ r * (m + 1)),
    ∃ (A : Type u) (_ : AddCommGroup A) (_ : Fintype A), Fintype.card A = m ∧
      (PermIso (autGroup K) (typeA A r) ∨ ∃ s, r = s + 1 ∧ PermIso (autGroup K) (typeB A s))

private theorem rejected_fails : ¬ arena.{u}.Law rejected := by
  intro law
  have h0 : MulAction.IsPretransitive (autGroup (0 : Matrix (ULift.{u} (Fin 5)) _ ℝ))
      (ULift.{u} (Fin 5)) :=
    ⟨fun x y => ⟨⟨Equiv.swap x y, mem_autGroup_zero _⟩, Equiv.swap_apply_left x y⟩⟩
  obtain ⟨A, _, _, hA, h | ⟨s, hs, -⟩⟩ := law (X := ULift.{u} (Fin 5)) (K := 0)
    Matrix.isSymm_zero (r := 0) (m := 5) (by decide) (by simp) (x := ⟨0⟩) rfl
  · obtain ⟨e, he⟩ := h
    exact not_all_mem_typeA hA e fun σ => (he σ).1 (mem_autGroup_zero σ)
  · exact absurd hs (by omega)

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨⟨ULift.{u} Bool, inferInstance, inferInstance, Matrix.single ⟨true⟩ ⟨false⟩ 1⟩,
    (⟨true⟩ : ULift.{u} Bool), (⟨false⟩ : ULift.{u} Bool), ?_⟩
  change visibleDim _ _ ≠ visibleDim _ _
  have h2 := visibleDim_single (a := (⟨false⟩ : ULift.{u} Bool)) (b := ⟨true⟩) (by simp)
  exact fun h => absurd (h2.2.trans (h.symm.le.trans h2.1)) (by decide)

noncomputable def source : Registration arena.{u} (type_of% @extremal_classification.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@extremal_classification.{u}, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@extremal_classification.{u})
    (Realization signature.{u}) Unit Unit where
  unitName := .str ``extremal_classification "__information_unit"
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
    (realize signature (fun _ ⟨_, _, _, K⟩ x => visibleDim K x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SpectralGraph.VisibleDimension.ExtremalClassification
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "domain", "fn", "arg", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ExtremalClassificationReadout

end Reg.D5.S3.Combinatorics.SpectralGraph.VisibleDimension.ExtremalClassification
