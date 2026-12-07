/- GID: D5/S3/Geometry/AngularReadouts/ConcentricCutWidth
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ConcentricCutWidth
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: At every boundary in a frame program the product of the local profile ranks bounds the required width from below. -/
import D5.S3.Geometry.AngularReadouts.ConcentricCutRank
import D5.S3.Geometry.AngularReadouts.OrderedSlotProgram

namespace D5.S3.Geometry.AngularReadouts.ConcentricCutWidth
open ConcentricSlotWindows ConcentricCutRank ReachableSlotProfiles OrderedSlotProgram FreeSlotPolynomial MvPolynomial
set_option autoImplicit false

theorem lower {k d : ℕ} (cs : Fin k → Fin 3) (m : Mask k) (p : Program (Fin (Length k)) d)
    (l r : List (Fin (Length k))) (reads : order p=l++r)
    (before : ∀ i ∈ l, m i=true) (after : ∀ i ∈ r, ¬m i=true)
    (src dst : Fin d) (computes : run p src dst=unrestricted (Length k) (windows cs)) :
    (∏ j, (localTable (cs j) (Count m true j) (Count m false j)).rank) ≤ d := by
  obtain ⟨u,v,rfl,hu,hv⟩ := OrderedSlotProgram.split p l r reads
  obtain ⟨a,rfl⟩ := restrictFrames (Subtype.val : Side m true → _) u (fun i hi =>
    ⟨⟨i,before i (hu ▸ hi)⟩,rfl⟩)
  obtain ⟨b,rfl⟩ := restrictFrames (Subtype.val : Side m false → _) v (fun i hi =>
    ⟨⟨i,after i (hv ▸ hi)⟩,rfl⟩)
  let sel {I : Type} (s : I → Name) (v : I × Name) : ℚ := if v.2=s v.1 then 1 else 0
  let A : Matrix (Side m true → Name) (Fin d) ℚ :=
    Matrix.of fun x i => eval (sel x) (run a src i)
  let B : Matrix (Fin d) (Side m false → Name) ℚ :=
    Matrix.of fun i y => eval (sel y) (run b i dst)
  have eq : flatten cs m=A*B := by
    apply Matrix.ext
    intro x y
    have left : SingleWindowFactors.select (join m x y) ∘ (Prod.map (Subtype.val : Side m true → _) id)=sel x := by
      funext z
      change (if z.2=join m x y z.1.val then (1:ℚ) else 0)=_
      rw [join_left]
    have right : SingleWindowFactors.select (join m x y) ∘ (Prod.map (Subtype.val : Side m false → _) id)=sel y := by
      funext z
      change (if z.2=join m x y z.1.val then (1:ℚ) else 0)=_
      rw [join_right]
    simp only [flatten,Matrix.of_apply,←computes,append,relabel_run,Matrix.mul_apply,RingHom.mapMatrix_apply,
      Matrix.map_apply,map_sum,map_mul,A,B]
    apply Finset.sum_congr rfl
    intro i _
    change eval _ (rename _ _) * eval _ (rename _ _) = _
    rw [eval_rename,eval_rename,left,right]
  rw [←ConcentricCutRank.rank,eq]
  exact (Matrix.rank_mul_le_left A B).trans (by simpa using A.rank_le_card_width)

end D5.S3.Geometry.AngularReadouts.ConcentricCutWidth
