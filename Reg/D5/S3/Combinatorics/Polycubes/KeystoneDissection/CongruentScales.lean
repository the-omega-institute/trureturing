import D5.S3.Combinatorics.Polycubes.KeystoneDissection.CongruentScales
import LeanInformationAuditInterface.Contract.Registration
import Reg.D5.S3.Combinatorics.Polycubes.KeystoneDissection.CongruentChairs
import Reg.D5.S3.Combinatorics.Polycubes.KeystoneDissection.UnitChairs
import Reg.Support.UniverseSingleReadout

/-! Registrations for dissections into congruent chairs of one or several scales. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Combinatorics.Polycubes.KeystoneDissection.CongruentScales

open Set
open scoped Pointwise
open _root_.D5.S3.Combinatorics.Polycubes.KeystoneDissection
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open _root_.Reg.D5.S3.Combinatorics.Polycubes.KeystoneDissection.UnitChairs
  (one_mem_block mem_double zero_mem_notched)
open _root_.Reg.D5.S3.Combinatorics.Polycubes.KeystoneDissection.CongruentChairs
  (mem_solid)

namespace IsDissectionScaledChairsIff

private abbrev sig : Signature :=
  signature (Σ _ : ℕ, Σ _ : ℕ, ℕ) (fun p => Cell p.1)
    (fun p => Set (Set (EuclideanSpace ℝ (Fin p.1))))

private def actual : Realization sig :=
  realize sig
    (fun _ p o =>
    solid '' (double^[p.2.1] '' (dissect^[p.2.2 - p.2.1] {notched o})))
    (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law r := ∀ {d : ℕ} (_ : 0 < d) {j k : ℕ} (_ : j ≤ k)
    (_ : d ≠ 2 ∨ k ≤ j + 1) {o : Cell d} (_ : o ∈ block d)
    {𝒟 : Set (Set (EuclideanSpace ℝ (Fin d)))},
    (IsDissection 𝒟 (solid (double^[k] (notched o))) ∧
      ∀ T ∈ 𝒟, ∃ φ : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d),
        T = φ '' ((2 ^ j : ℝ) • solid (notched (1 : Cell d)))) ↔
      𝒟 = r.readout () ⟨d, j, k⟩ o

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have h := (isDissection_scaledChairs_iff (d := 1) one_pos (le_refl 0) (Or.inl (by decide))
    (one_mem_block 1)).2 rfl
  have h1 := (law (d := 1) one_pos (le_refl 0) (Or.inl (by decide)) (one_mem_block 1)).1 h
  exact ((singleton_nonempty (notched (1 : Cell 1))).image _ |>.image _).ne_empty h1

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨⟨1, 0, 0⟩, 0, 1, fun h => ?_⟩
  have h : solid '' (double^[0] '' ({notched 0} : Set (Set (Cell 1)))) =
    solid '' (double^[0] '' {notched 1}) := h
  simp only [image_singleton, singleton_eq_singleton_iff, Function.iterate_zero, id] at h
  have h1 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ solid (notched (1 : Cell 1)) :=
    mem_solid.2 ⟨0, zero_mem_notched, by simp⟩
  rw [← h] at h1
  obtain ⟨x, hx, h2, -⟩ := mem_solid.1 h1
  have h3 : x 0 = 0 := by
    have h4 := hx.1 0
    have h5 : ((x 0 : ℤ) : ℝ) ≤ 0 := h2
    have h6 : x 0 ≤ 0 := by exact_mod_cast h5
    omega
  exact hx.2 (funext fun i => by rw [Subsingleton.elim i 0, h3]; rfl)

def source : Registration arena (type_of% @isDissection_scaledChairs_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@isDissection_scaledChairs_iff, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@isDissection_scaledChairs_iff) (Realization sig) Unit Unit where
  unitName := .str ``isDissection_scaledChairs_iff "__information_unit"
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
    (fun _ p o =>
    solid '' (double^[p.2.1] '' (dissect^[p.2.2 - p.2.1] {notched o})))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.KeystoneDissection.CongruentScales
    definition := none
    coordinates := #[0, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "arg",
        "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end IsDissectionScaledChairsIff

namespace IsHierarchicalChairDissectionIff

private abbrev sig : Signature :=
  signature (Σ d : ℕ, Σ _ : ℕ, Cell d) (fun _ => ℕ)
    (fun p => Set (Set (EuclideanSpace ℝ (Fin p.1))))

private def actual : Realization sig :=
  realize sig
    (fun _ p j =>
    solid '' (double^[j] '' (dissect^[p.2.1 - j] {notched p.2.2})))
    (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law r := ∀ {d : ℕ} (_ : 0 < d) (k : ℕ) {o : Cell d} (_ : o ∈ block d)
    {𝒯 : ℕ → Set (Set (EuclideanSpace ℝ (Fin d)))},
    IsHierarchicalChairDissection k o 𝒯 ↔ ∀ j ≤ k, 𝒯 j = r.readout () ⟨d, k, o⟩ j

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have h := (isHierarchicalChairDissection_iff (d := 1) one_pos 0 (one_mem_block 1)
    (𝒯 := fun j => solid '' (double^[j] '' (dissect^[0 - j] {notched 1})))).2 fun _ _ => rfl
  have h1 := (law one_pos 0 (one_mem_block 1)).1 h 0 le_rfl
  have h2 := h.top
  rw [h1] at h2
  exact (singleton_ne_empty _).symm h2

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨⟨1, 0, 1⟩, 0, 1, fun h => ?_⟩
  have h : solid '' (double^[0] '' ({notched 1} : Set (Set (Cell 1)))) =
    solid '' (double^[1] '' {notched 1}) := h
  simp only [image_singleton, singleton_eq_singleton_iff, Function.iterate_zero, id,
    Function.iterate_one] at h
  have h1 : (EuclideanSpace.single 0 2 : EuclideanSpace ℝ (Fin 1)) ∈
      solid (double (notched (1 : Cell 1))) := by
    refine mem_solid.2 ⟨1, mem_double.2 ?_, ?_⟩
    · convert zero_mem_notched using 1
      exact funext fun _ => by norm_num
    · norm_num
  rw [← h] at h1
  obtain ⟨x, hx, -, h2⟩ := mem_solid.1 h1
  have h3 := hx.1 0
  have h4 : x 0 ≠ 1 := fun h => hx.2 (funext fun i => by rw [Subsingleton.elim i 0, h]; rfl)
  have h5 : x 0 = 0 := h3.resolve_right h4
  rw [h5] at h2
  norm_num at h2

def source : Registration arena (type_of% @isHierarchicalChairDissection_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@isHierarchicalChairDissection_iff, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@isHierarchicalChairDissection_iff) (Realization sig) Unit Unit where
  unitName := .str ``isHierarchicalChairDissection_iff "__information_unit"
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
    (fun _ p j =>
    solid '' (double^[j] '' (dissect^[p.2.1 - j] {notched p.2.2})))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.KeystoneDissection.CongruentScales
    definition := none
    coordinates := #[0, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "body", "body", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end IsHierarchicalChairDissectionIff

namespace NotIsChairDissectionImageBox

private abbrev sig : Signature :=
  signature ℕ (fun d => Fin d → ℝ) (fun d => Set (EuclideanSpace ℝ (Fin d)))

private def actual : Realization sig :=
  realize sig (fun _ _ n => {q | ∀ i, 0 ≤ q i ∧ q i ≤ n i}) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => solid (notched 1)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law r := ∀ {d : ℕ} (_ : 3 ≤ d) {n : Fin d → ℝ} (_ : ∀ i, 0 < n i)
    (ψ : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d))
    {𝒟 : Set (Set (EuclideanSpace ℝ (Fin d)))},
    ¬ IsChairDissection 𝒟 (ψ '' r.readout () d n)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  refine law (d := 3) le_rfl (n := 1) (fun _ => one_pos) (IsometryEquiv.refl _)
    (𝒟 := {solid (notched 1)}) ⟨⟨pairwise_singleton _ _, ?_⟩, ?_⟩
  · exact (sUnion_singleton _).trans (image_id _).symm
  · rintro _ rfl
    exact ⟨IsometryEquiv.refl _, (image_id _).symm⟩

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨1, 0, 1, fun h => ?_⟩
  have h : {q : EuclideanSpace ℝ (Fin 1) | ∀ i, 0 ≤ q i ∧ q i ≤ (0 : Fin 1 → ℝ) i} =
    {q | ∀ i, 0 ≤ q i ∧ q i ≤ (1 : Fin 1 → ℝ) i} := h
  have h1 : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) ∈
      {q : EuclideanSpace ℝ (Fin 1) | ∀ i, 0 ≤ q i ∧ q i ≤ (1 : Fin 1 → ℝ) i} := by
    intro i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    norm_num
  rw [← h] at h1
  have h2 := (h1 0).2
  norm_num at h2

def source : Registration arena (type_of% @not_isChairDissection_image_box) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@not_isChairDissection_image_box, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@not_isChairDissection_image_box) (Realization sig) Unit Unit where
  unitName := .str ``not_isChairDissection_image_box "__information_unit"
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
    (fun _ _ n => {q | ∀ i, 0 ≤ q i ∧ q i ≤ n i})
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.KeystoneDissection.CongruentScales
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end NotIsChairDissectionImageBox

end Reg.D5.S3.Combinatorics.Polycubes.KeystoneDissection.CongruentScales
