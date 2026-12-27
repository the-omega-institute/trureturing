import D5.S3.ConceptDynamics.Coding.NestedTowers.ScaleLaw
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observations of the distance from a set of voxels and of the set of ones of a tile. -/

namespace Reg.D5.S3.ConceptDynamics.Coding.NestedTowers.ScaleLaw

open _root_.D5.S3.ConceptDynamics.Coding.NestedTowers.TowerCoordinates
open _root_.D5.S3.ConceptDynamics.Coding.NestedTowers.UniversalReadouts
open _root_.D5.S3.ConceptDynamics.Coding.NestedTowers.ScaleLaw
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Set

-- The library cited by the registered module makes classical decidability a global instance.
-- This module uses the computing instances.
attribute [local instance 1] Classical.decEq Classical.propDecidable

noncomputable section

/-- The distance from the full box to any voxel is zero. -/
private theorem distTo_univ_le {d : ℕ} (u : Fin d → Fin 4) : distTo univ u ≤ 0 :=
  (iInf₂_le u (mem_univ _)).trans (by simp [boxDist])

/-! ### The distance from a set of voxels -/

private abbrev distSignature :=
  signature ℕ (fun d => Set (Fin d → Fin 4)) (fun d => (Fin d → Fin 4) → ℕ∞)

private def distActual : Realization distSignature :=
  realize distSignature (fun _ _ S => distTo S) (fun e => nomatch e)

private def distErased : Realization distSignature :=
  realize distSignature (fun _ _ _ _ => ⊤) (fun e => nomatch e)

private abbrev distArena : Arena where
  signature := distSignature
  Law R := ∀ {d : ℕ},
    (∀ S S' : Set (Fin d → Fin 4),
      (∀ (t : ℕ) (J : Fin d → Fin 2),
          windowVoxel J ∈ expand^[t] S ↔ oct J ⊆ expand^[2 * t] S') ↔
        ∀ J, R.readout () d S (windowVoxel J) = ceilHalf (⨆ u ∈ oct J, distTo S' u)) ∧
    ∀ (W : Set (Fin d → Fin 2)) (t : ℕ) (J : Fin d → Fin 2),
      windowVoxel J ∈ expand^[t] (windowVoxel '' W) ↔
        oct J ⊆ expand^[2 * t] (⋃ J' ∈ W, oct J')

private theorem distErased_rejected : ¬ distArena.Law distErased := by
  intro h
  have hE : expand (univ : Set (Fin 0 → Fin 4)) = univ :=
    eq_univ_of_forall fun u => ⟨u, mem_univ _, by simp [boxDist]⟩
  have hL : ∀ (t : ℕ) (J : Fin 0 → Fin 2), windowVoxel J ∈ expand^[t] (univ : Set (Fin 0 → Fin 4)) ↔
      oct J ⊆ expand^[2 * t] univ := fun t J => by
    simp [Function.iterate_fixed hE]
  have h1 := ((h (d := 0)).1 univ univ).1 hL fun _ => 0
  have h2 := ((scale_law_iff (d := 0)).1 univ univ).1 hL fun _ => 0
  have h3 : distTo (univ : Set (Fin 0 → Fin 4)) (windowVoxel fun _ => 0) = ⊤ := h2.trans h1.symm
  have h4 := distTo_univ_le (windowVoxel fun _ : Fin 0 => (0 : Fin 2))
  rw [h3] at h4
  simp at h4

private theorem distDependence : ObservationalDependence distSignature distActual := by
  rintro ⟨⟩
  refine ⟨0, univ, ∅, fun h => ?_⟩
  have h' : distTo (univ : Set (Fin 0 → Fin 4)) (fun _ => 0) = distTo ∅ (fun _ => 0) :=
    congrFun h fun _ => 0
  have h0 : distTo (∅ : Set (Fin 0 → Fin 4)) (fun _ => 0) = ⊤ := by simp [distTo]
  have h1 := distTo_univ_le (fun _ : Fin 0 => (0 : Fin 4))
  rw [h', h0] at h1
  simp at h1

def distSource : Registration distArena (type_of% @scale_law_iff) where
  actual := distActual
  bridge := Iff.rfl
  variation := ⟨@scale_law_iff, distErased, distErased_rejected⟩
  sensitivity := sensitivity distArena.Law distActual distErased distErased_rejected
  dependence := distDependence

def distAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@scale_law_iff) (Realization distSignature) Unit Unit where
  unitName := .str ``scale_law_iff "audit"
  realizationName := ``distSource
  realizationSource := none
  generated := false
  arena := .source ⟨distArena⟩
  objectArena := .source ⟨distArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source distArena ⟨distSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize distSignature (fun _ _ S => distTo S) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Coding.NestedTowers.ScaleLaw
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "fn", "arg", "body", "body", "arg", "body", "fn", "arg", "fn"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! ### The set of ones of a tile -/

private abbrev onesSignature := signature ℕ
  (fun d => (Fin d → Fin 2) → (Fin d → Fin 2) → Bool) (fun d => Set (Fin d → Fin 4))

private def onesActual : Realization onesSignature :=
  realize onesSignature (fun _ _ t => ones t) (fun e => nomatch e)

private def onesErased : Realization onesSignature :=
  realize onesSignature (fun _ _ _ => univ) (fun e => nomatch e)

private abbrev onesArena : Arena where
  signature := onesSignature
  Law R := ∀ {d : ℕ}, 1 ≤ d →
    (∃ w : ℤ → (Fin d → Fin 2) → (Fin d → Fin 2) → Bool,
      IsTower (fun _ => 1) (allEq true) w ∧ ∃ (k : ℤ) (t : ℕ) (J : Fin d → Fin 2),
        ¬ (windowVoxel J ∈ expand^[t] (ones (w k)) ↔
          oct J ⊆ expand^[2 * t] (ones (w (k - 1))))) ∧
    IsTower (fun _ => 1) (allEq true)
        (fun _ _ _ => false : ℤ → (Fin d → Fin 2) → (Fin d → Fin 2) → Bool) ∧
      ∀ w : ℤ → (Fin d → Fin 2) → (Fin d → Fin 2) → Bool,
        (∀ k : ℤ, ∃ W : Set (Fin d → Fin 2),
            ones (w (k - 1)) = ⋃ J ∈ W, oct J ∧ R.readout () d (w k) = windowVoxel '' W) ↔
          w = fun _ _ _ => false

private theorem onesErased_rejected : ¬ onesArena.Law onesErased := by
  intro h
  obtain ⟨W, h1, h2⟩ := ((h (d := 1) le_rfl).2.2 fun _ _ _ => false).2 rfl 0
  have h1' : ones (fun _ _ => false : (Fin 1 → Fin 2) → (Fin 1 → Fin 2) → Bool) =
      ⋃ J ∈ W, oct J := h1
  have hmem : windowVoxel (fun _ : Fin 1 => (0 : Fin 2)) ∈ windowVoxel '' W := by
    rw [← h2]
    exact mem_univ _
  obtain ⟨J, hJ, -⟩ := hmem
  have hv : voxel J (fun _ => 0) ∈
      ones (fun _ _ => false : (Fin 1 → Fin 2) → (Fin 1 → Fin 2) → Bool) := by
    rw [h1']
    exact mem_biUnion hJ ⟨_, rfl⟩
  obtain ⟨_, _, hf, -⟩ := hv
  exact Bool.false_ne_true hf

private theorem onesDependence : ObservationalDependence onesSignature onesActual := by
  rintro ⟨⟩
  refine ⟨1, fun _ _ => true, fun _ _ => false, fun h => ?_⟩
  have hm : voxel (fun _ => 0) (fun _ => 0) ∈
      ones (fun _ _ => true : (Fin 1 → Fin 2) → (Fin 1 → Fin 2) → Bool) := ⟨_, _, rfl, rfl⟩
  have h' : ones (fun _ _ => true : (Fin 1 → Fin 2) → (Fin 1 → Fin 2) → Bool) =
      ones fun _ _ => false := h
  rw [h'] at hm
  obtain ⟨_, _, hf, -⟩ := hm
  exact Bool.false_ne_true hf

def onesSource : Registration onesArena (type_of% @scale_law_along_towers) where
  actual := onesActual
  bridge := Iff.rfl
  variation := ⟨@scale_law_along_towers, onesErased, onesErased_rejected⟩
  sensitivity := sensitivity onesArena.Law onesActual onesErased onesErased_rejected
  dependence := onesDependence

def onesAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@scale_law_along_towers) (Realization onesSignature) Unit Unit where
  unitName := .str ``scale_law_along_towers "audit"
  realizationName := ``onesSource
  realizationSource := none
  generated := false
  arena := .source ⟨onesArena⟩
  objectArena := .source ⟨onesArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source onesArena ⟨onesSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize onesSignature (fun _ _ t => ones t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Coding.NestedTowers.ScaleLaw
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "body", "fn", "arg", "body", "arg", "body", "arg", "fn",
        "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.ConceptDynamics.Coding.NestedTowers.ScaleLaw
