/- GID: D5/S3/Geometry/PlanarTriangulation/MeshBasics
   generality: G
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Finite paths in the undirected relation give the explicit sequence of meshes and flips. -/

import D5.S3.Geometry.PlanarTriangulation.Definitions
import Mathlib.Analysis.Convex.Combination
import Mathlib.Logic.Relation

namespace D5.S3.Geometry.PlanarTriangulation

open Set

abbrev Mesh (P : Set Point) := {T : Set (Set Point) // FullMesh P T}

def Flip {P : Set Point} (A B : Mesh P) : Prop :=
  DiagonalFlip P A.val B.val ∨ DiagonalFlip P B.val A.val

/-- A path in the symmetric flip relation gives the finite sequence
    used in the admitted statement, with all intermediate meshes. -/
theorem finite_flip_path {P : Set Point} {A B : Mesh P}
    (h : Relation.ReflTransGen Flip A B) :
    ∃ (m : ℕ) (F : ℕ → Set (Set Point)),
      F 0 = A.val ∧ F m = B.val ∧ (∀ i ≤ m, FullMesh P (F i)) ∧
      (∀ i < m, DiagonalFlip P (F i) (F (i + 1)) ∨ DiagonalFlip P (F (i + 1)) (F i)) := by
  classical
  induction h with
  | refl => exact ⟨0,fun _ => A.val,rfl,rfl,fun _ _ => A.property,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | @tail B C hprev hstep ih =>
    obtain ⟨m,F,h0,hm,hv,hf⟩ := ih
    let G (i : ℕ) := if i ≤ m then F i else C.val
    refine ⟨m+1,G,by simpa [G] using h0,by simp [G],?_,?_⟩
    · intro i hi
      by_cases h : i ≤ m
      · simpa [G,h] using hv i h
      · simpa [G,h] using C.property
    · intro i hi
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hl | rfl
      · simpa only [G, ite_eq_left hl.le, ite_eq_left (Nat.succ_le_of_lt hl)] using hf i hl
      · simpa [G,hm,Flip] using hstep

end D5.S3.Geometry.PlanarTriangulation
