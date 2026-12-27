import D5.S3.Combinatorics.SpectralGraph.VisibleDimension.ExtremalRealization
import Reg.D5.S3.Combinatorics.SpectralGraph.VisibleDimension.ExtremalClassification
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observation of automorphism groups and visible dimensions of extremal matrices. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.SpectralGraph.VisibleDimension.ExtremalRealization

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open Module
open _root_.D5.S3.Combinatorics.SpectralGraph.VisibleDimension.SpectralDecomposition
open _root_.D5.S3.Combinatorics.SpectralGraph.VisibleDimension.ExtremalActions
open _root_.D5.S3.Combinatorics.SpectralGraph.VisibleDimension.ExtremalRealization
open _root_.Reg.D5.S3.Combinatorics.SpectralGraph.VisibleDimension.ExtremalClassification
open _root_.Reg.D5.S3.Combinatorics.SpectralGraph.VisibleDimension.SpectralDecomposition

universe u

namespace ExistsExtremal

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ _ : Type u, ℕ)
    (fun p => Matrix (p.1 × (Fin p.2 → ZMod 2)) (p.1 × (Fin p.2 → ZMod 2)) ℝ)
    (fun p => Subgroup (Equiv.Perm (p.1 × (Fin p.2 → ZMod 2))))

private noncomputable def actual : Realization signature.{u} :=
  realize signature (fun _ ⟨_, _⟩ K => autGroup K) (fun e => nomatch e)

/-- Every automorphism group is replaced by the trivial group. -/
private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => ⊥) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {A : Type u} [AddCommGroup A] [Fintype A] [DecidableEq A] (_ : Odd (Fintype.card A)),
    (∀ r, ∃ K : Matrix (A × (Fin r → ZMod 2)) (A × (Fin r → ZMod 2)) ℝ, K.IsSymm ∧
      R.readout () ⟨A, r⟩ K = typeA A r ∧
        ∀ x, 2 * visibleDim K x = 2 ^ r * (Fintype.card A + 1)) ∧
    ∀ s, ∃ K : Matrix (A × (Fin (s + 1) → ZMod 2)) (A × (Fin (s + 1) → ZMod 2)) ℝ, K.IsSymm ∧
      autGroup K = typeB A s ∧ ∀ x, 2 * visibleDim K x = 2 ^ (s + 1) * (Fintype.card A + 1)

private theorem rejected_fails : ¬ arena.{u}.Law rejected := by
  intro law
  obtain ⟨_, _, h, _⟩ := (law (A := PUnit.{u + 1}) (by simp)).1 1
  have h1 : (⊥ : Subgroup (Equiv.Perm (PUnit.{u + 1} × (Fin 1 → ZMod 2)))) = typeA _ 1 := h
  have h2 := (card_typeA_typeB PUnit.{u + 1}).2.1 1 fun _ => rfl
  rw [← h1, Subgroup.card_bot, Nat.card_unique] at h2
  exact absurd h2 (by decide)

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨⟨PUnit.{u + 1}, 1⟩, (0 : Matrix (PUnit.{u + 1} × (Fin 1 → ZMod 2)) _ ℝ),
    (Matrix.single (PUnit.unit, 0) (PUnit.unit, 0) 1 :
      Matrix (PUnit.{u + 1} × (Fin 1 → ZMod 2)) _ ℝ), fun h => ?_⟩
  have h1 : Equiv.swap (PUnit.unit, 0) (PUnit.unit, 1) ∈
      autGroup (0 : Matrix (PUnit.{u + 1} × (Fin 1 → ZMod 2)) _ ℝ) := mem_autGroup_zero _
  have h2 : Equiv.swap (PUnit.unit, 0) (PUnit.unit, 1) ∈
      autGroup (Matrix.single (PUnit.unit, 0) (PUnit.unit, 0) 1 :
        Matrix (PUnit.{u + 1} × (Fin 1 → ZMod 2)) _ ℝ) := by
    rw [← show autGroup (0 : Matrix (PUnit.{u + 1} × (Fin 1 → ZMod 2)) _ ℝ) = autGroup _ from h]
    exact h1
  have h3 := h2 (PUnit.unit, 0) (PUnit.unit, 0)
  rw [Equiv.swap_apply_left, Matrix.single_apply_same, Matrix.single_apply_of_ne] at h3
  · exact zero_ne_one h3
  · exact fun h4 => absurd (congrFun (congrArg Prod.snd h4.1) 0) (by decide)

noncomputable def source : Registration arena.{u} (type_of% @exists_extremal.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_extremal.{u}, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_extremal.{u})
    (Realization signature.{u}) Unit Unit where
  unitName := .str ``exists_extremal "__information_unit"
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
    (realize signature (fun _ ⟨_, _⟩ K => autGroup K) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SpectralGraph.VisibleDimension.ExtremalRealization
    definition := none
    coordinates := #[0, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "body", "arg", "body",
        "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ExistsExtremal

namespace AdmitsExtremalIff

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
  Law R := ∀ {X : Type u} [fX : Fintype X] [dX : DecidableEq X] (G : Subgroup (Equiv.Perm X))
    [MulAction.IsPretransitive G X] {r m : ℕ} (_ : Odd m) (_ : Fintype.card X = 2 ^ r * m),
    (∃ K : Matrix X X ℝ, K.IsSymm ∧ G ≤ autGroup K ∧
        ∀ x, 2 * R.readout () ⟨X, fX, dX, K⟩ x = 2 ^ r * (m + 1)) ↔
      ∃ (A : Type u) (_ : AddCommGroup A) (_ : Fintype A), Fintype.card A = m ∧
        ((∃ e : X ≃ A × (Fin r → ZMod 2), ∀ σ ∈ G, e.permCongr σ ∈ typeA A r) ∨
          ∃ s, r = s + 1 ∧
            ∃ e : X ≃ A × (Fin (s + 1) → ZMod 2), ∀ σ ∈ G, e.permCongr σ ∈ typeB A s)

private theorem rejected_fails : ¬ arena.{u}.Law rejected := by
  intro law
  have h0 : MulAction.IsPretransitive (⊤ : Subgroup (Equiv.Perm (ULift.{u} (Fin 5))))
      (ULift.{u} (Fin 5)) :=
    ⟨fun x y => ⟨⟨Equiv.swap x y, Subgroup.mem_top _⟩, Equiv.swap_apply_left x y⟩⟩
  obtain ⟨A, _, _, hA, ⟨e, he⟩ | ⟨s, hs, -⟩⟩ := (law (X := ULift.{u} (Fin 5)) ⊤ (r := 0) (m := 5)
    (by decide) (by simp)).1
      ⟨0, Matrix.isSymm_zero, fun σ _ => mem_autGroup_zero σ, fun _ => rfl⟩
  · exact not_all_mem_typeA hA e fun σ => he σ (Subgroup.mem_top _)
  · exact absurd hs (by omega)

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨⟨ULift.{u} Bool, inferInstance, inferInstance, Matrix.single ⟨true⟩ ⟨false⟩ 1⟩,
    (⟨true⟩ : ULift.{u} Bool), (⟨false⟩ : ULift.{u} Bool), ?_⟩
  change visibleDim _ _ ≠ visibleDim _ _
  have h2 := visibleDim_single (a := (⟨false⟩ : ULift.{u} Bool)) (b := ⟨true⟩) (by simp)
  exact fun h => absurd (h2.2.trans (h.symm.le.trans h2.1)) (by decide)

noncomputable def source : Registration arena.{u} (type_of% @admits_extremal_iff.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@admits_extremal_iff.{u}, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@admits_extremal_iff.{u})
    (Realization signature.{u}) Unit Unit where
  unitName := .str ``admits_extremal_iff "__information_unit"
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
    owner := `D5.S3.Combinatorics.SpectralGraph.VisibleDimension.ExtremalRealization
    definition := none
    coordinates := #[0, 9]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "fn",
        "arg", "arg", "body", "arg", "arg", "body", "fn", "arg", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end AdmitsExtremalIff

end Reg.D5.S3.Combinatorics.SpectralGraph.VisibleDimension.ExtremalRealization
