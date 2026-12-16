/- GID: D5/S3/Combinatorics/SquareTilings/SquareHypergraph
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:symbolic-square-tiling-proof)
   anchors: []
   utility: none
   digest: Develop square hypergraph for the enumeration of square tilings of the binary cube. -/

import D5.S3.Combinatorics.SquareTilings.SquareDegrees
import D5.S3.Combinatorics.SquareTilings.StageProcess

/-! Develop square hypergraph for the enumeration of square tilings of the binary cube. -/

namespace GKW

namespace GKWSquareStage

noncomputable instance squareSubtypeFintype (d : ℕ) :
    Fintype {B : Set (GKWPoint 2 d) // gkwCube B 2} :=
  Fintype.ofFinite _

noncomputable def squareIndex (d : ℕ) :=
  (Fintype.equivFin {B : Set (GKWPoint 2 d) // gkwCube B 2}).symm

noncomputable def squareVertices (d : ℕ)
    (i : Fin (Fintype.card {B : Set (GKWPoint 2 d) // gkwCube B 2})) :
    Finset (GKWPoint 2 d) :=
  (Set.toFinite (squareIndex d i).val).toFinset

theorem squareVertices_size (d : ℕ) (i : Fin (Fintype.card {B : Set (GKWPoint 2 d) // gkwCube B 2})) :
    (squareVertices d i).card = 4 := by
  change ((Set.toFinite (squareIndex d i).val).toFinset).card = 4
  rw [← Set.ncard_eq_toFinset_card]
  exact gkw_cube_square_ncard (squareIndex d i).property

private theorem squareIndices_card (d : ℕ) (P : Set (GKWPoint 2 d) → Prop)
    [DecidablePred P] :
    (Finset.univ.filter fun i => P (squareIndex d i).val).card =
      {B | gkwCube B 2 ∧ P B}.ncard := by
  classical
  let f := fun i => (squareIndex d i).val
  have hf : Function.Injective f := fun _ _ h => (squareIndex d).injective (Subtype.ext h)
  have hImage : f '' ↑(Finset.univ.filter fun i => P (squareIndex d i).val) =
      {B | gkwCube B 2 ∧ P B} := by
    ext B
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨(squareIndex d i).property, (Finset.mem_filter.mp hi).2⟩
    · rintro ⟨hCube, hP⟩
      let i := (squareIndex d).symm ⟨B, hCube⟩
      have hi : f i = B := by simp [f, i]
      have hPi : P (squareIndex d i).val := by
        change P (f i)
        rw [hi]
        exact hP
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPi⟩, hi⟩
  rw [← hImage, Set.ncard_image_of_injective _ hf, Set.ncard_coe_finset]

theorem squareVertices_degree (d : ℕ) (v : GKWPoint 2 d) :
    (star (squareVertices d) v).card = d.choose 2 := by
  classical
  have hSet : star (squareVertices d) v = Finset.univ.filter (fun i => v ∈ (squareIndex d i).val) := by
    ext i
    simp [star, squareVertices]
  rw [hSet]
  exact (squareIndices_card d (fun B => v ∈ B)).trans (gkw_square_degree v)

theorem squareVertices_codegree (d : ℕ) (v u : GKWPoint 2 d) (h : u ≠ v) :
    ((star (squareVertices d) v).filter (fun edge => u ∈ squareVertices d edge)).card ≤ d - 1 := by
  classical
  have hSet : (star (squareVertices d) v).filter (fun edge => u ∈ squareVertices d edge) =
      Finset.univ.filter (fun i => v ∈ (squareIndex d i).val ∧ u ∈ (squareIndex d i).val) := by
    ext i
    simp [star, squareVertices]
  rw [hSet]
  exact (squareIndices_card d (fun B => v ∈ B ∧ u ∈ B)).trans_le (gkw_square_codegree_le h.symm)

theorem squareVertices_injective (d : ℕ) : Function.Injective (squareVertices d) := by
  intro i j h
  apply (squareIndex d).injective
  apply Subtype.ext
  have hSet := congrArg (fun B : Finset (GKWPoint 2 d) => (B : Set (GKWPoint 2 d))) h
  simpa [squareVertices] using hSet

end GKWSquareStage

end GKW
