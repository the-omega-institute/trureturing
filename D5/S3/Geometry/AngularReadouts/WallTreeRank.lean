/- GID: D5/S3/Geometry/AngularReadouts/WallTreeRank
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/WallTreeRank
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A four-cell pivot contraction and the surface Euler count determine the exact number of feedback walls. -/
import D5.S3.Geometry.AngularReadouts.WallTreeEncoding

namespace D5.S3.Geometry.AngularReadouts.WallTreeRank
open WallTreeContraction WallTreeEncoding
open scoped BigOperators
set_option autoImplicit false

variable {R : Type}

@[instance_reducible] noncomputable def wallFinite :
    (t : WallTreeContraction.Tree R) → Fintype (Wall t)
  | .node d _ c => by
    letI : ∀ i, Fintype (Wall (c i)) := fun i => wallFinite (c i)
    exact inferInstanceAs (Fintype (Fin d ⊕ Σ i, Wall (c i)))

/-- Every non-root block accounts for one tree wall. -/
theorem tree_count (t : WallTreeContraction.Tree R) :
    @Fintype.card _ (wallFinite t) + 1 = blockCount t := by
  induction t with
  | node d w c ih =>
    classical
    let _ : ∀ i, Fintype (Wall (c i)) := fun i => wallFinite (c i)
    change Fintype.card (Fin d ⊕ Σ i, Wall (c i)) + 1 = 1 + ∑ i, blockCount (c i)
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma]
    simp_rw [← ih]
    rw [Finset.sum_add_distrib]
    simp
    omega

/-- The face and wall bijections identify all the units lost to the pivot stars.
    Boundary vertices and edges have already cancelled in the supplied surface
    Euler identity. The block count identifies the actual contraction tree. -/
theorem feedback_count {Face Single Pivot Shared : Type}
    [Fintype Face] [Fintype Single] [Fintype Pivot] [Fintype Shared]
    (t : WallTreeContraction.Tree R) {q exceptional disks : ℕ}
    (faces : Face ≃ Single ⊕ (Pivot × Fin 4))
    (walls : Shared ≃ ((Fin q ⊕ Wall t) ⊕ (Pivot × Fin 4)))
    (blocks : blockCount t = Fintype.card Single + Fintype.card Pivot)
    (euler : Fintype.card Shared + 2 =
      Fintype.card Face + Fintype.card Pivot + exceptional + disks) :
    q + 1 = exceptional + disks := by
  classical
  let _ := wallFinite t
  have f := Fintype.card_congr faces
  have w := Fintype.card_congr walls
  have h := tree_count t
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at f w
  omega

end D5.S3.Geometry.AngularReadouts.WallTreeRank
