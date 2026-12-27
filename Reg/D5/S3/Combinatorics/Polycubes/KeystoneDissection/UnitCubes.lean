import D5.S3.Combinatorics.Polycubes.KeystoneDissection.UnitCubes
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Registrations for unit cubes in arbitrary position: the lattice cube is observed. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Combinatorics.Polycubes.KeystoneDissection.UnitCubes

open Set
open scoped Pointwise
open _root_.D5.S3.Combinatorics.Polycubes.KeystoneDissection
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

/-- The only cube of dimension zero is the whole space. -/
theorem point_cube : ∀ C ∈ ({univ} : Set (Set (EuclideanSpace ℝ (Fin 0)))),
    ∃ φ : EuclideanSpace ℝ (Fin 0) ≃ᵢ EuclideanSpace ℝ (Fin 0),
      C = φ '' {p | ∀ i, 0 ≤ p i ∧ p i ≤ 1} := by
  rintro _ rfl
  refine ⟨IsometryEquiv.refl _, ?_⟩
  rw [show {p : EuclideanSpace ℝ (Fin 0) | ∀ i, 0 ≤ p i ∧ p i ≤ 1} = univ from
    eq_univ_of_forall fun _ i => i.elim0]
  exact (image_univ_of_surjective (IsometryEquiv.surjective _)).symm

theorem cubes_differ : {p : EuclideanSpace ℝ (Fin 1) | ∀ i, (((0 : Fin 1 → ℤ) i : ℤ) : ℝ) ≤ p i ∧
      p i ≤ (((0 : Fin 1 → ℤ) i : ℤ) : ℝ) + 1} ≠
    {p | ∀ i, (((2 : Fin 1 → ℤ) i : ℤ) : ℝ) ≤ p i ∧ p i ≤ (((2 : Fin 1 → ℤ) i : ℤ) : ℝ) + 1} := by
  intro h
  have h1 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ {p : EuclideanSpace ℝ (Fin 1) | ∀ i,
      (((0 : Fin 1 → ℤ) i : ℤ) : ℝ) ≤ p i ∧ p i ≤ (((0 : Fin 1 → ℤ) i : ℤ) : ℝ) + 1} :=
    fun i => by simp
  rw [h] at h1
  have h2 := (h1 0).1
  norm_num at h2

namespace ExistsEqIntCube

private abbrev sig : Signature :=
  signature ℕ (fun d => Fin d → ℤ) (fun d => Set (EuclideanSpace ℝ (Fin d)))

private def actual : Realization sig :=
  realize sig
    (fun _ d x => {p : EuclideanSpace ℝ (Fin d) | ∀ i, (x i : ℝ) ≤ p i ∧ p i ≤ (x i : ℝ) + 1})
    (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law r := ∀ {d : ℕ} {𝒞 : Set (Set (EuclideanSpace ℝ (Fin d)))}
    (_ : ∀ C ∈ 𝒞, ∃ φ : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d),
      C = φ '' {p | ∀ i, 0 ≤ p i ∧ p i ≤ 1})
    (_ : 𝒞.Pairwise fun S T => Disjoint (interior S) (interior T))
    (_ : ∀ p v : EuclideanSpace ℝ (Fin d), v ≠ 0 → ∃ s : ℝ, p + s • v ∉ ⋃₀ 𝒞)
    (_ : ∀ p ∈ frontier (⋃₀ 𝒞), ∃ i, ∃ z : ℤ, p i = z),
    ∀ C ∈ 𝒞, ∃ x : Fin d → ℤ, C = r.readout () d x

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  obtain ⟨_, h⟩ := law point_cube (pairwise_singleton _ _)
    (fun _ v hv => absurd (Subsingleton.elim v 0) hv)
    (fun p hp => by rw [sUnion_singleton, frontier_univ] at hp; exact hp.elim) univ rfl
  exact empty_ne_univ h.symm

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  exact ⟨1, 0, 2, cubes_differ⟩

def source : Registration arena (type_of% @exists_eq_int_cube) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_eq_int_cube, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_eq_int_cube) (Realization sig) Unit Unit where
  unitName := .str ``exists_eq_int_cube "__information_unit"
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
  readout := some (realize sig
    (fun _ d x => {p : EuclideanSpace ℝ (Fin d) | ∀ i, (x i : ℝ) ≤ p i ∧ p i ≤ (x i : ℝ) + 1})
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.KeystoneDissection.UnitCubes
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg", "body",
        "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ExistsEqIntCube

namespace BoxFilledByCubes

private abbrev sig : Signature :=
  signature ℕ (fun d => Fin d → ℤ) (fun d => Set (EuclideanSpace ℝ (Fin d)))

private def actual : Realization sig :=
  realize sig
    (fun _ d x => {p : EuclideanSpace ℝ (Fin d) | ∀ i, (x i : ℝ) ≤ p i ∧ p i ≤ (x i : ℝ) + 1})
    (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law r := ∀ {d : ℕ} {𝒞 : Set (Set (EuclideanSpace ℝ (Fin d)))}
    (_ : ∀ C ∈ 𝒞, ∃ φ : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d),
      C = φ '' {p | ∀ i, 0 ≤ p i ∧ p i ≤ 1})
    (_ : 𝒞.Pairwise fun S T => Disjoint (interior S) (interior T)) {n : Fin d → ℝ}
    (_ : ∀ i, 0 < n i) (_ : ⋃₀ 𝒞 = {p | ∀ i, 0 ≤ p i ∧ p i ≤ n i}),
    (∀ i, ∃ z : ℤ, n i = z) ∧ ∀ C ∈ 𝒞, ∃ x : Fin d → ℤ, C = r.readout () d x

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  obtain ⟨_, h⟩ := (law (n := 0) point_cube (pairwise_singleton _ _) (fun i => i.elim0) (by
    rw [sUnion_singleton]
    exact (eq_univ_of_forall fun _ i => i.elim0).symm)).2 univ rfl
  exact empty_ne_univ h.symm

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  exact ⟨1, 0, 2, cubes_differ⟩

def source : Registration arena (type_of% @box_filled_by_cubes) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@box_filled_by_cubes, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@box_filled_by_cubes) (Realization sig) Unit Unit where
  unitName := .str ``box_filled_by_cubes "__information_unit"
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
  readout := some (realize sig
    (fun _ d x => {p : EuclideanSpace ℝ (Fin d) | ∀ i, (x i : ℝ) ≤ p i ∧ p i ≤ (x i : ℝ) + 1})
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.KeystoneDissection.UnitCubes
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "body", "body",
        "arg", "body", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end BoxFilledByCubes

end Reg.D5.S3.Combinatorics.Polycubes.KeystoneDissection.UnitCubes
