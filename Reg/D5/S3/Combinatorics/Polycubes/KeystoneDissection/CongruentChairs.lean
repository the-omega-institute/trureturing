import D5.S3.Combinatorics.Polycubes.KeystoneDissection.CongruentChairs
import LeanInformationAuditInterface.Contract.Registration
import Reg.D5.S3.Combinatorics.Polycubes.KeystoneDissection.UnitChairs
import Reg.Support.UniverseSingleReadout

/-! Registrations for congruent pieces: closed regions of sets of cells are observed. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Combinatorics.Polycubes.KeystoneDissection.CongruentChairs

open Set
open scoped Pointwise
open _root_.D5.S3.Combinatorics.Polycubes.KeystoneDissection
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open _root_.Reg.D5.S3.Combinatorics.Polycubes.KeystoneDissection.UnitChairs
  (one_mem_block isTiling_notched isTiling_empty)

/-- In dimension one a point lies in `solid X` if and only if it lies in an interval `[x, x + 1]`
with `x ∈ X`. -/
theorem mem_solid {X : Set (Cell 1)} {p : EuclideanSpace ℝ (Fin 1)} :
    p ∈ solid X ↔ ∃ x ∈ X, (x 0 : ℝ) ≤ p 0 ∧ p 0 ≤ x 0 + 1 := by
  constructor
  · intro h
    obtain ⟨x, hx, hp⟩ := mem_iUnion₂.1 h
    exact ⟨x, hx, hp 0⟩
  · rintro ⟨x, hx, hp⟩
    refine mem_iUnion₂.2 ⟨x, hx, fun i => ?_⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact hp

theorem solid_univ_zero : solid (univ : Set (Cell 0)) = univ :=
  eq_univ_of_forall fun _ => mem_iUnion₂.2 ⟨0, mem_univ _, fun i => i.elim0⟩

namespace ExistsEqSolid

private abbrev sig : Signature :=
  signature ℕ (fun d => Set (Cell d)) (fun d => Set (EuclideanSpace ℝ (Fin d)))

private def actual : Realization sig :=
  realize sig (fun _ _ P => solid P) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law r := ∀ {d : ℕ} {X : Set (Cell d)}
    (_ : ∀ p v : EuclideanSpace ℝ (Fin d), v ≠ 0 → ∃ s : ℝ, p + s • v ∉ solid X)
    {𝒟 : Set (Set (EuclideanSpace ℝ (Fin d)))} (_ : IsDissection 𝒟 (solid X))
    (_ : ∀ T ∈ 𝒟, ∃ (φ : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d))
      (P : Set (Cell d)), T = φ '' solid P),
    ∀ T ∈ 𝒟, ∃ P : Set (Cell d), T = r.readout () d P

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  obtain ⟨_, h⟩ := law (d := 0) (X := univ) (fun _ v hv => absurd (Subsingleton.elim v 0) hv)
    (𝒟 := {univ}) ⟨pairwise_singleton _ _, by rw [sUnion_singleton, solid_univ_zero]⟩ (by
      rintro _ rfl
      refine ⟨IsometryEquiv.refl _, univ, ?_⟩
      rw [solid_univ_zero]
      exact (image_univ_of_surjective (IsometryEquiv.surjective _)).symm) univ rfl
  exact empty_ne_univ h.symm

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨0, ∅, univ, fun h => ?_⟩
  have h : solid (∅ : Set (Cell 0)) = solid univ := h
  rw [solid_univ_zero, solid, biUnion_empty] at h
  exact empty_ne_univ h

def source : Registration arena (type_of% @exists_eq_solid_of_isDissection) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_eq_solid_of_isDissection, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_eq_solid_of_isDissection) (Realization sig) Unit Unit where
  unitName := .str ``exists_eq_solid_of_isDissection "__information_unit"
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
  readout := some (realize sig (fun _ _ P => solid P) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.KeystoneDissection.CongruentChairs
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

end ExistsEqSolid

namespace ExistsNotMemSolidOfHalfBounded

private abbrev sig : Signature :=
  signature ℕ (fun d => Set (Cell d)) (fun d => Set (EuclideanSpace ℝ (Fin d)))

private def actual : Realization sig :=
  realize sig (fun _ _ X => solid X) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => univ) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law r := ∀ {d : ℕ} {X : Set (Cell d)}
    (_ : ∀ i, BddBelow ((fun z : Cell d => z i) '' X) ∨ BddAbove ((fun z : Cell d => z i) '' X))
    (p v : EuclideanSpace ℝ (Fin d)) (_ : v ≠ 0), ∃ s : ℝ, p + s • v ∉ r.readout () d X

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  obtain ⟨_, h⟩ := law (d := 1) (X := ∅) (fun _ => Or.inl (by
    rw [image_empty]; exact bddBelow_empty)) 0 (EuclideanSpace.single 0 1) (by simp)
  exact h (mem_univ _)

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨0, ∅, univ, fun h => ?_⟩
  have h : solid (∅ : Set (Cell 0)) = solid univ := h
  rw [solid_univ_zero, solid, biUnion_empty] at h
  exact empty_ne_univ h

def source : Registration arena (type_of% @exists_notMem_solid_of_halfBounded) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_notMem_solid_of_halfBounded, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_notMem_solid_of_halfBounded) (Realization sig) Unit Unit where
  unitName := .str ``exists_notMem_solid_of_halfBounded "__information_unit"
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
  readout := some (realize sig (fun _ _ X => solid X) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.KeystoneDissection.CongruentChairs
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "body", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ExistsNotMemSolidOfHalfBounded

namespace BijOnImageSolid

private abbrev sig : Signature :=
  signature ℕ (fun d => Set (Set (Cell d)))
    (fun d => Set (Set (EuclideanSpace ℝ (Fin d))))

private def actual : Realization sig :=
  realize sig (fun _ _ τ => image solid τ) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law r := ∀ {d : ℕ} {X : Set (Cell d)}
    (_ : ∀ p v : EuclideanSpace ℝ (Fin d), v ≠ 0 → ∃ s : ℝ, p + s • v ∉ solid X),
    BijOn (r.readout () d) {τ | IsTiling τ X} {𝒟 | IsChairDissection 𝒟 (solid X)}

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have h0 : notched (1 : Cell 0) = ∅ := eq_empty_of_forall_notMem fun x hx =>
    hx.2 (Subsingleton.elim x 1)
  have h1 : IsTiling {(∅ : Set (Cell 0))} ∅ := h0 ▸ isTiling_notched (one_mem_block 0)
  have h2 : (∅ : Set (Set (Cell 0))) = {∅} := (law (d := 0) (X := ∅)
    (fun _ v hv => absurd (Subsingleton.elim v 0) hv)).injOn isTiling_empty h1 rfl
  exact (singleton_ne_empty _) h2.symm

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨0, ∅, {∅}, fun h => ?_⟩
  have h : solid '' (∅ : Set (Set (Cell 0))) = solid '' {∅} := h
  rw [image_empty, image_singleton] at h
  exact (singleton_ne_empty _) h.symm

def source : Registration arena (type_of% @bijOn_image_solid) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@bijOn_image_solid, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@bijOn_image_solid) (Realization sig) Unit Unit where
  unitName := .str ``bijOn_image_solid "__information_unit"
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
  readout := some (realize sig (fun _ _ τ => image solid τ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.KeystoneDissection.CongruentChairs
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "fn", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end BijOnImageSolid

end Reg.D5.S3.Combinatorics.Polycubes.KeystoneDissection.CongruentChairs
