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

theorem affineIndependent_small {ι : Type*} (p : ι → Point)
    (S : Finset ι) (hp : InjOn p (S : Set ι))
    (hgp : GeneralPosition (p '' (S : Set ι))) (hS : S.card ≤ 3) :
    AffineIndependent ℝ (fun i : S => p i) := by
  classical
  by_cases h₃ : S.card = 3
  · have hsize : (p '' (S : Set ι)).ncard = 3 := by
      simpa [hp.ncard_image] using h₃
    exact (affineIndepOn_iff_image (k := ℝ) hp).mpr (hgp _ Subset.rfl hsize)
  by_cases h₂ : S.card = 2
  · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp h₂
    have hpair : (({i, j} : Finset ι) : Set ι) = {i, j} := by
      ext x
      simp
    change AffineIndepOn ℝ p (({i, j} : Finset ι) : Set ι)
    rw [hpair]
    exact (affineIndepOn_pair_iff ℝ hij).mpr
      (fun he => hij (hp (by simp) (by simp) he))
  · let _ : Subsingleton S := Finset.card_le_one_iff_subsingleton_coe.mp (by omega)
    exact affineIndependent_of_subsingleton ℝ _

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
