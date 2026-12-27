import D5.S3.Combinatorics.Polycubes.KeystoneDissection.PlaneTilings
import LeanInformationAuditInterface.Contract.Registration
import Reg.D5.S3.Combinatorics.Polycubes.KeystoneDissection.UnitChairs
import Reg.Support.UniverseSingleReadout

/-! Registrations for the plane: the number of tilings, the scaled chair and the cube without one
cell are observed. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Combinatorics.Polycubes.KeystoneDissection.PlaneTilings

open Set
open scoped Pointwise
open _root_.D5.S3.Combinatorics.Polycubes.KeystoneDissection
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open _root_.Reg.D5.S3.Combinatorics.Polycubes.KeystoneDissection.UnitChairs
  (one_mem_block zero_mem_notched zero_notMem_notched
  notched_nonempty isTiling_empty)

/-- In the plane the empty region has exactly one tiling. -/
theorem existsUnique_isTiling_empty : ∃! τ, IsTiling τ (∅ : Set (Cell 2)) := by
  refine ⟨∅, isTiling_empty, fun τ h => ?_⟩
  refine eq_empty_of_forall_notMem fun T hT => ?_
  obtain ⟨w, o, ho, rfl⟩ := h.chair T hT
  obtain ⟨x, hx⟩ := (notched_nonempty two_pos ho).vadd_set (a := w)
  have hc : ⋃₀ τ = ∅ := h.cover
  have h1 : x ∈ (∅ : Set (Cell 2)) := hc ▸ ⟨_, hT, hx⟩
  exact h1

namespace NcardTilingsPlane

private abbrev sig : Signature :=
  signature (Cell 2) (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization sig :=
  realize sig
    (fun _ o k => {τ | IsTiling τ (double^[k] (notched o))}.ncard)
    (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law r := ∀ {o : Cell 2} (_ : o ∈ block 2),
    (∀ k ≤ 1, {τ | IsTiling τ (double^[k] (notched o))}.ncard = 1) ∧
      {τ | IsTiling τ (double^[2] (notched o))}.ncard = 409 ∧
      ∀ k, 2 ≤ k → 409 ^ 4 ^ (k - 2) ≤ r.readout () o k

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have h : 409 ^ 4 ^ (2 - 2) ≤ 0 := (law (one_mem_block 2)).2.2 2 le_rfl
  norm_num at h

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨1, 0, 2, fun h => ?_⟩
  have h0 := (ncard_tilings_plane (one_mem_block 2)).1 0 (Nat.zero_le _)
  have h2 := (ncard_tilings_plane (one_mem_block 2)).2.1
  have h : {τ | IsTiling τ (double^[0] (notched (1 : Cell 2)))}.ncard =
    {τ | IsTiling τ (double^[2] (notched (1 : Cell 2)))}.ncard := h
  rw [h0, h2] at h
  exact absurd h (by decide)

def source : Registration arena (type_of% @ncard_tilings_plane) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@ncard_tilings_plane, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@ncard_tilings_plane) (Realization sig) Unit Unit where
  unitName := .str ``ncard_tilings_plane "__information_unit"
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
    (fun _ o k => {τ | IsTiling τ (double^[k] (notched o))}.ncard)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.KeystoneDissection.PlaneTilings
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "body", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end NcardTilingsPlane

namespace ExistsUniqueIsTilingIff

private abbrev sig : Signature :=
  signature (Σ _ : ℕ, ℕ) (fun p => Cell p.1) (fun p => Set (Cell p.1))

private def actual : Realization sig :=
  realize sig (fun _ p o => double^[p.2] (notched o)) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law r := ∀ {d : ℕ} (_ : 0 < d) (k : ℕ) {o : Cell d} (_ : o ∈ block d),
    (∃! τ, IsTiling τ (r.readout () ⟨d, k⟩ o)) ↔ d ≠ 2 ∨ k ≤ 1

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  exact absurd ((law (d := 2) two_pos 2 (one_mem_block 2)).1 existsUnique_isTiling_empty)
    (by decide)

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨⟨1, 0⟩, 0, 1, fun h => ?_⟩
  have h : notched (0 : Cell 1) = notched 1 := h
  exact zero_notMem_notched (h ▸ zero_mem_notched)

def source : Registration arena (type_of% @existsUnique_isTiling_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@existsUnique_isTiling_iff, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@existsUnique_isTiling_iff) (Realization sig) Unit Unit where
  unitName := .str ``existsUnique_isTiling_iff "__information_unit"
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
  readout := some (realize sig (fun _ p o => double^[p.2] (notched o)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.KeystoneDissection.PlaneTilings
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "arg", "body", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ExistsUniqueIsTilingIff

namespace ExistsUniqueIsTilingCubeDiffSingletonIff

private abbrev sig : Signature :=
  signature (Σ _ : ℕ, ℕ) (fun p => Cell p.1) (fun p => Set (Cell p.1))

private def actual : Realization sig :=
  realize sig
    (fun _ p y => {x : Cell p.1 | ∀ i, 0 ≤ x i ∧ x i < 2 ^ p.2} \ {y})
    (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law r := ∀ {d : ℕ} (_ : 0 < d) (k : ℕ) {y : Cell d} (_ : ∀ i, 0 ≤ y i ∧ y i < 2 ^ k),
    (∃! τ, IsTiling τ (r.readout () ⟨d, k⟩ y)) ↔ d ≠ 2 ∨ k ≤ 2

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  exact absurd ((law (d := 2) two_pos 3 (y := 0) fun _ => ⟨le_rfl, by simp⟩).1
    existsUnique_isTiling_empty) (by decide)

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨⟨1, 1⟩, 0, 1, fun h => ?_⟩
  have h : {x : Cell 1 | ∀ i, 0 ≤ x i ∧ x i < 2 ^ 1} \ {0} =
    {x : Cell 1 | ∀ i, 0 ≤ x i ∧ x i < 2 ^ 1} \ {1} := h
  have h1 : (0 : Cell 1) ∈ {x : Cell 1 | ∀ i, 0 ≤ x i ∧ x i < 2 ^ 1} \ {1} :=
    ⟨fun _ => ⟨le_rfl, by simp⟩, fun h => zero_ne_one (congrFun h 0)⟩
  rw [← h] at h1
  exact h1.2 rfl

def source : Registration arena (type_of% @existsUnique_isTiling_cube_diff_singleton_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@existsUnique_isTiling_cube_diff_singleton_iff, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@existsUnique_isTiling_cube_diff_singleton_iff) (Realization sig) Unit Unit where
  unitName := .str ``existsUnique_isTiling_cube_diff_singleton_iff "__information_unit"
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
    (fun _ p y => {x : Cell p.1 | ∀ i, 0 ≤ x i ∧ x i < 2 ^ p.2} \ {y})
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.KeystoneDissection.PlaneTilings
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "arg", "body", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ExistsUniqueIsTilingCubeDiffSingletonIff

end Reg.D5.S3.Combinatorics.Polycubes.KeystoneDissection.PlaneTilings
