import D5.S3.Combinatorics.SpectralGraph.VisibleDimension.FullVisibility
import Reg.D5.S3.Combinatorics.SpectralGraph.VisibleDimension.SpectralDecomposition
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observation of the spectrum and of the visible dimension in the theorems on full visibility. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.SpectralGraph.VisibleDimension.FullVisibility

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open Module
open _root_.D5.S3.Combinatorics.SpectralGraph.VisibleDimension.SpectralDecomposition
open _root_.D5.S3.Combinatorics.SpectralGraph.VisibleDimension.TranslationMatrices
open _root_.D5.S3.Combinatorics.SpectralGraph.VisibleDimension.FullVisibility
open _root_.Reg.D5.S3.Combinatorics.SpectralGraph.VisibleDimension.SpectralDecomposition

universe u v

namespace FullVisibilityTfae

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ X : Type u, Σ _ : Fintype X, DecidableEq X)
    (fun p => Matrix p.1 p.1 ℝ) (fun _ => Set ℝ)

private noncomputable def actual : Realization signature.{u} :=
  realize signature (fun _ ⟨_, _, _⟩ K => spectrum ℝ K) (fun e => nomatch e)

/-- Every spectrum is replaced by the set of all real numbers. -/
private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => Set.univ) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {X : Type u} [fX : Fintype X] [dX : DecidableEq X] {G : Type v} [Group G]
    [MulAction G X] [MulAction.IsPretransitive G X] {K : Matrix X X ℝ} (_ : K.IsSymm)
    (_ : ∀ (g : G) (x y : X), K (g • x) (g • y) = K x y) (x : X),
    [visibleDim K x = Fintype.card X,
      ∀ μ ∈ R.readout () ⟨X, fX, dX⟩ K, mult K μ = 1,
      ∃ (r : ℕ) (e : X ≃ (Fin r → ZMod 2)) (w : (Fin r → ZMod 2) → ℝ),
        Fintype.card X = 2 ^ r ∧ (∀ x y, K x y = w (e x + e y)) ∧
        Function.Injective (walsh w)].TFAE

private theorem rejected_fails : ¬ arena.{u, v}.Law rejected := by
  intro law
  have h := (law (X := PUnit.{u + 1}) (G := PUnit.{v + 1}) (K := 0) Matrix.isSymm_zero
    (fun _ _ _ => rfl) PUnit.unit).out 1 2
  have h1 := h.1 (by rw [visibleDim_point, Fintype.card_punit]) 1 (Set.mem_univ _)
  exact zero_ne_one (mult_point_one.symm.trans h1)

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨⟨PUnit.{u + 1}, inferInstance, inferInstance⟩,
    (0 : Matrix PUnit.{u + 1} PUnit.{u + 1} ℝ), (1 : Matrix PUnit.{u + 1} PUnit.{u + 1} ℝ), ?_⟩
  change spectrum ℝ 0 ≠ spectrum ℝ 1
  rw [spectrum.zero_eq, spectrum.one_eq]
  simp

noncomputable def source : Registration arena.{u, v} (type_of% @fullVisibility_tfae.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@fullVisibility_tfae.{u, v}, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@fullVisibility_tfae.{u, v})
    (Realization signature.{u}) Unit Unit where
  unitName := .str ``fullVisibility_tfae "__information_unit"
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
    (realize signature (fun _ ⟨_, _, _⟩ K => spectrum ℝ K) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SpectralGraph.VisibleDimension.FullVisibility
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "arg", "arg", "fn", "arg", "body", "domain", "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FullVisibilityTfae

namespace FullVisibilityGroup

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ X : Type u, Σ _ : Fintype X, Σ _ : DecidableEq X, Matrix X X ℝ)
    (fun p => p.1) (fun _ => ℕ)

private noncomputable def actual : Realization signature.{u} :=
  realize signature (fun _ ⟨_, _, _, K⟩ x => visibleDim K x) (fun e => nomatch e)

/-- Every visible dimension is replaced by the number of vertices. -/
private def rejected : Realization signature.{u} :=
  realize signature (fun _ ⟨X, _, _, _⟩ _ => Fintype.card X) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {X : Type u} [fX : Fintype X] [dX : DecidableEq X] {G : Type v} [Group G]
    [MulAction G X] [MulAction.IsPretransitive G X] {K : Matrix X X ℝ} (_ : K.IsSymm)
    (_ : ∀ (g : G) (x y : X), K (g • x) (g • y) = K x y) {x₀ : X}
    (_ : R.readout () ⟨X, fX, dX, K⟩ x₀ = Fintype.card X),
    ∃ (r : ℕ) (e : X ≃ (Fin r → ZMod 2)) (w : (Fin r → ZMod 2) → ℝ),
      Fintype.card X = 2 ^ r ∧ (∀ x y, K x y = w (e x + e y)) ∧ Function.Injective (walsh w) ∧
      (∀ σ, σ ∈ autGroup K ↔ ∃ t, ∀ x, e (σ x) = t + e x) ∧
      ∀ σ ∈ autGroup K, ∃ g : G, ∀ x, g • x = σ x

private theorem rejected_fails : ¬ arena.{u, v}.Law rejected := by
  intro law
  have h0 : MulAction.IsPretransitive (Equiv.Perm (ULift.{v} (Fin 3))) (ULift.{v} (Fin 3)) :=
    ⟨fun x y => ⟨Equiv.swap x y, Equiv.swap_apply_left x y⟩⟩
  let act : MulAction (Equiv.Perm (ULift.{v} (Fin 3))) (ULift.{u} (Fin 3)) :=
    { smul := fun g x => ⟨(g ⟨x.down⟩).down⟩
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  have h1 : MulAction.IsPretransitive (Equiv.Perm (ULift.{v} (Fin 3))) (ULift.{u} (Fin 3)) := by
    refine ⟨fun x y => ⟨Equiv.swap ⟨x.down⟩ ⟨y.down⟩, ?_⟩⟩
    exact congrArg (fun z : ULift.{v} (Fin 3) => (⟨z.down⟩ : ULift.{u} (Fin 3)))
      (Equiv.swap_apply_left (⟨x.down⟩ : ULift.{v} (Fin 3)) ⟨y.down⟩)
  obtain ⟨r, -, -, h, -⟩ := law (X := ULift.{u} (Fin 3))
    (G := Equiv.Perm (ULift.{v} (Fin 3))) (K := 0) Matrix.isSymm_zero (fun _ _ _ => rfl)
    (x₀ := ⟨0⟩) rfl
  rw [Fintype.card_ulift, Fintype.card_fin] at h
  rcases r with _ | r
  · exact absurd h (by decide)
  · rw [pow_succ] at h
    omega

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨⟨ULift.{u} Bool, inferInstance, inferInstance, Matrix.single ⟨true⟩ ⟨false⟩ 1⟩,
    (⟨true⟩ : ULift.{u} Bool), (⟨false⟩ : ULift.{u} Bool), ?_⟩
  change visibleDim _ _ ≠ visibleDim _ _
  have h2 := visibleDim_single (a := (⟨false⟩ : ULift.{u} Bool)) (b := ⟨true⟩) (by simp)
  exact fun h => absurd (h2.2.trans (h.symm.le.trans h2.1)) (by decide)

noncomputable def source : Registration arena.{u, v} (type_of% @fullVisibility_group.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@fullVisibility_group.{u, v}, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@fullVisibility_group.{u, v})
    (Realization signature.{u}) Unit Unit where
  unitName := .str ``fullVisibility_group "__information_unit"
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
    (realize signature (fun _ ⟨_, _, _, K⟩ x => visibleDim K x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SpectralGraph.VisibleDimension.FullVisibility
    definition := none
    coordinates := #[0, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "domain", "fn", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FullVisibilityGroup

end Reg.D5.S3.Combinatorics.SpectralGraph.VisibleDimension.FullVisibility
