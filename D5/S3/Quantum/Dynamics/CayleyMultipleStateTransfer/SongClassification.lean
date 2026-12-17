/- GID: D5/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/SongClassification
   generality: I
   mirror-B: D5/B/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/SongClassification
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Exactly five normalized transfer grids occur in the oriented Cayley branch. -/

import D5.S3.Quantum.Dynamics.CayleyMultipleStateTransfer.SongSmall
import D5.S3.Quantum.Dynamics.CayleyMultipleStateTransfer.SongSix

/-!
The connected oriented Cayley branch of Song Question 4.
https://arxiv.org/html/2610.08333v1#Thmquestion4
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SongQuestion4

open D5.S3.Quantum.Dynamics.CayleyMultipleStateTransfer
open D5.S3.Quantum.Dynamics.CayleyMultipleStateTransfer.Product
open Matrix
open scoped Matrix.Norms.Operator

universe u v

private theorem realizes_ulift {G : Type v} [Group G] [Fintype G] [DecidableEq G]
    {S : Set G} {x : G} {T : ℝ} {Λ : Set TimeCircle} (h : Realizes S x T Λ) :
    Realizes (ULift.down ⁻¹' S : Set (ULift.{u} G)) (ULift.up x) T Λ := by
  let e : G ≃ ULift.{u} G := Equiv.ulift.symm
  let S' : Set (ULift.{u} G) := ULift.down ⁻¹' S
  let F := Matrix.reindexAlgEquiv ℝ ℝ e
  have hcont : Continuous F :=
    continuous_matrix fun i j => continuous_apply_apply (e.symm i) (e.symm j)
  have hA : F (skewAdj S) = skewAdj S' := by
    ext i j
    rfl
  have hW (t : ℝ) : F (walk S t) = walk S' t := by
    unfold walk
    calc
      F (NormedSpace.exp (t • skewAdj S)) =
          NormedSpace.exp (F (t • skewAdj S)) :=
        NormedSpace.map_exp F.toRingHom hcont _
      _ = _ := by rw [map_smul, hA]
  have hR (g : G) : F (rowShift g) = rowShift (ULift.up g) := by
    ext i j
    change (if i.down * g = j.down then (1 : ℝ) else 0) =
      if i * ULift.up g = j then 1 else 0
    have heq : i.down * g = j.down ↔ i * ULift.up g = j :=
      (ULift.ext_iff).symm
    by_cases h : i.down * g = j.down
    · simp [h, heq.mp h]
    · simp [h, show ¬ i * ULift.up g = j from fun hj => h (heq.mpr hj)]
  have htransfer (t : ℝ) (a b : G) :
      SongTransfers S' t (ULift.up a) (ULift.up b) ↔ SongTransfers S t a b := by
    rw [songTransfers_iff_walk_eq, songTransfers_iff_walk_eq]
    change walk S' t = rowShift (ULift.up (b⁻¹ * a)) ↔ _
    rw [← hW, ← hR, F.injective.eq_iff]
  have hsupp (θ : ℝ) (hθ : θ ∈ eigenvalueSupport S x) :
      θ ∈ eigenvalueSupport S' (ULift.up x) := by
    obtain ⟨w, hw, hx⟩ := hθ
    refine ⟨w ∘ e.symm, ?_, hx⟩
    change (hermitianAdj S).submatrix e.symm e.symm *ᵥ (w ∘ e.symm) =
      (θ : ℂ) • (w ∘ e.symm)
    rw [Matrix.submatrix_mulVec_equiv]
    have hcomp : (w ∘ e.symm) ∘ e = w := by funext a; simp
    change (hermitianAdj S *ᵥ ((w ∘ e.symm) ∘ e)) ∘ e.symm =
      (θ : ℂ) • (w ∘ e.symm)
    rw [hcomp, hw]
    rfl
  obtain ⟨⟨hO, hC⟩, ⟨a, ha, b, hb, hab⟩, hT, hΛ⟩ := h
  have hO' : Oriented S' := fun g hg => hO g.down hg
  let f : underlyingGraph S hO →g underlyingGraph S' hO' :=
    ⟨e, fun hxy => hxy⟩
  refine ⟨⟨hO', hC.map f e.surjective⟩, ⟨a, hsupp a ha, b, hsupp b hb, hab⟩, ?_, ?_⟩
  · change IsLeast {t : ℝ | 0 < t ∧ SongTransfers S' t (ULift.up x) (ULift.up x)} T
    simpa only [htransfer] using hT
  · change Λ = {r | ∃ t : ℝ, (∃ y, SongTransfers S' t (ULift.up x) y) ∧
        ((t / T : ℝ) : TimeCircle) = r}
    rw [hΛ]
    have he (t : ℝ) : (∃ y, SongTransfers S t x y) ↔
        (∃ y, SongTransfers S' t (ULift.up x) y) := by
      constructor
      · rintro ⟨y, hy⟩
        exact ⟨ULift.up y, (htransfer t x y).mpr hy⟩
      · rintro ⟨⟨y⟩, hy⟩
        exact ⟨y, (htransfer t x y).mp hy⟩
    simp only [he]

/-- Realizability on a finite group with its actual signed Cayley adjacency. -/
def CayleyRealizable (Λ : Set TimeCircle) : Prop :=
  ∃ (G : Type u) (group : Group G) (finite : Fintype G) (decEq : DecidableEq G)
    (S : Set G) (v : G) (T : ℝ), @Realizes G group finite decEq S v T Λ

/-- A realization of each candidate grid suffices for the connected oriented Cayley classification. -/
private theorem question4_classification_of_grid_realizations
    (witness : ∀ h ∈ ({1, 2, 3, 4, 6} : Set ℕ), CayleyRealizable.{u} (grid h : Set TimeCircle))
    (Λ : Set TimeCircle) :
    (Question4Input Λ ∧ CayleyRealizable.{u} Λ) ↔
      ∃ h ∈ ({1, 2, 3, 4, 6} : Set ℕ), Λ = (grid h : Set TimeCircle) := by
  constructor
  · rintro ⟨hinput, ⟨G, group, finite, decEq, S, v, T, hreal⟩⟩
    exact question4_necessity hreal hinput
  · rintro ⟨h, hh, rfl⟩
    exact ⟨grid_question4Input hh, witness h hh⟩

noncomputable local instance : DecidableEq Quaternion.Q := Classical.decEq _
noncomputable local instance : Fintype Quaternion.Q := @Fintype.ofFinite _ Quaternion.q_finite
local instance : DecidableEq Witness.D := (inferInstance : DecidableEq Abelian.D)
local instance : Fintype Witness.D := (inferInstance : Fintype Abelian.D)

private theorem grid_realizable (h : ℕ) (hh : h ∈ ({1, 2, 3, 4, 6} : Set ℕ)) :
    CayleyRealizable.{u} (grid h : Set TimeCircle) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, _, _, _, _, _, _, realizes_ulift SongSmall.realizes_one.realizes⟩
  · exact ⟨_, _, _, _, _, _, _, realizes_ulift SongSmall.realizes_two.realizes⟩
  · exact ⟨_, _, _, _, _, _, _, realizes_ulift SongSmall.realizes_three.realizes⟩
  · exact ⟨_, _, _, _, _, _, _, realizes_ulift SongSmall.realizes_four.realizes⟩
  · exact ⟨_, _, _, _, _, _, _, realizes_ulift (SongSix.connected_oriented_cayley_six_grid 1)⟩

/-- Song Question 4 for connected oriented Cayley graphs on arbitrary finite groups. -/
theorem question4_cayley_classification (Λ : Set TimeCircle) :
    (Question4Input Λ ∧ CayleyRealizable.{u} Λ) ↔
      ∃ h ∈ ({1, 2, 3, 4, 6} : Set ℕ), Λ = (grid h : Set TimeCircle) :=
  question4_classification_of_grid_realizations grid_realizable Λ

end SongQuestion4
