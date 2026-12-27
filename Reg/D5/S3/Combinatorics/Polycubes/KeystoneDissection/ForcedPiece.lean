import D5.S3.Combinatorics.Polycubes.KeystoneDissection.ForcedPiece
import LeanInformationAuditInterface.Contract.Registration
import Reg.D5.S3.Combinatorics.Polycubes.KeystoneDissection.UnitChairs
import Reg.Support.UniverseSingleReadout

/-! Registration for the forced piece: the block that receives a chair is observed. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Combinatorics.Polycubes.KeystoneDissection.ForcedPiece

open Set
open scoped Pointwise
open _root_.D5.S3.Combinatorics.Polycubes.KeystoneDissection
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open _root_.Reg.D5.S3.Combinatorics.Polycubes.KeystoneDissection.UnitChairs
  (one_mem_block zero_mem_block mem_double
  notched_nonempty)

namespace ExistsPieceSubsetEvenBlock

private abbrev sig : Signature :=
  signature ℕ (fun d => Cell d) (fun d => Set (Cell d))

private def actual : Realization sig :=
  realize sig (fun _ d z => ((2 : ℤ) • z) +ᵥ block d) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law r := ∀ {d : ℕ} (_ : 3 ≤ d) {τ : Set (Set (Cell d))}
    (_ : ∀ T ∈ τ, IsChair T) (_ : τ.PairwiseDisjoint id) {z : Cell d} (s : Fin d → Bool)
    (_ : ((2 : ℤ) • z) +ᵥ block d ⊆ ⋃₀ τ)
    (_ : ∀ z' : Cell d, z' ≠ z → (∀ i, z' i = z i ∨ z' i = if s i then z i + 1 else z i - 1) →
      {x ∈ ((2 : ℤ) • z') +ᵥ block d |
        ∃ T ∈ τ, x ∈ T ∧ ¬ T ⊆ ((2 : ℤ) • z') +ᵥ block d}.Subsingleton),
    ∃ T ∈ τ, T ⊆ r.readout () d z

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have ho := one_mem_block 3
  have hτ := ((isTiling_double_vadd_notched_iff (by decide) (0 : Cell 3) ho).1).2 rfl
  have hcell : ∀ x : Cell 3, x ∈ double ((0 : Cell 3) +ᵥ notched 1) → ∀ i, 0 ≤ x i := by
    intro x hx i
    rw [zero_vadd, mem_double] at hx
    have h1 := hx.1 i
    dsimp only at h1
    omega
  have hz : ∀ (z x : Cell 3), x ∈ ((2 : ℤ) • z) +ᵥ block 3 →
      ∀ i, x i = 2 * z i ∨ x i = 2 * z i + 1 := by
    rintro z _ ⟨y, hy, rfl⟩ i
    have h1 : ((2 : ℤ) • z +ᵥ y) i = 2 * z i + y i := rfl
    have h2 := hy i
    dsimp only
    rw [h1]
    omega
  obtain ⟨T, hT, hsub⟩ := law le_rfl hτ.chair hτ.disjoint (z := 0) (fun _ => false) (by
    rw [hτ.cover]
    intro x hx
    rw [zero_vadd, mem_double]
    have h1 := hz 0 x hx
    have h2 : (fun i => x i / 2) = (0 : Cell 3) := by
      funext i
      have := h1 i
      simp only [Pi.zero_apply] at this ⊢
      omega
    rw [h2]
    exact ⟨zero_mem_block 3, fun h => zero_ne_one (congrFun h 0)⟩) (by
    rintro z' hne hz' x ⟨hx, T, hT, hxT, -⟩
    exfalso
    apply hne
    funext i
    have h1 := hcell x (hτ.cover ▸ ⟨T, hT, hxT⟩) i
    have h2 := hz z' x hx i
    have h3 := hz' i
    simp only [Pi.zero_apply, Bool.false_eq_true, ite_false] at h3 ⊢
    omega)
  obtain ⟨w, o, hoo, rfl⟩ := hτ.chair T hT
  obtain ⟨x, hx⟩ := (notched_nonempty (by decide) hoo).vadd_set (a := w)
  exact hsub hx

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨1, 0, 1, fun h => ?_⟩
  have h : ((2 : ℤ) • (0 : Cell 1)) +ᵥ block 1 = ((2 : ℤ) • (1 : Cell 1)) +ᵥ block 1 := h
  have h1 : (0 : Cell 1) ∈ ((2 : ℤ) • (0 : Cell 1)) +ᵥ block 1 :=
    ⟨0, zero_mem_block 1, by rw [smul_zero]; exact zero_vadd _ _⟩
  rw [h] at h1
  obtain ⟨y, hy, he⟩ := h1
  have h2 : (2 : ℤ) * 1 + y 0 = 0 := congrFun he 0
  have h3 := hy 0
  omega

def source : Registration arena (type_of% @exists_piece_subset_evenBlock) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_piece_subset_evenBlock, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_piece_subset_evenBlock) (Realization sig) Unit Unit where
  unitName := .str ``exists_piece_subset_evenBlock "__information_unit"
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
  readout := some (realize sig (fun _ d z => ((2 : ℤ) • z) +ᵥ block d) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.KeystoneDissection.ForcedPiece
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "arg",
        "body", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ExistsPieceSubsetEvenBlock

end Reg.D5.S3.Combinatorics.Polycubes.KeystoneDissection.ForcedPiece
