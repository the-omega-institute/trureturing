/- GID: D5/S3/Geometry/LineAllEvenTenPoint/LiftSweepDeficit
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional]
   utility: kind=none
   digest: Supporting geometry or exact sweep identities for the ten-point exclusion (Lift Sweep Deficit). -/
import D5.S3.Geometry.LineAllEvenTenPoint.RealSweep
import D5.S3.Geometry.LineAllEvenTenPoint.WeightedSixPointSweep

namespace LineAllEven42059.Sweep.RealSweep

noncomputable section
open scoped Classical

/-- Summing one less than the size of each nonempty block gives the
total number of labels minus the number of distinct scores. Mapping each
point to its fiber label preserves the block sizes. -/
theorem lineDeficit_of_blocks {α : Type*} [LinearOrder α] (labels : List α) (f : α → ℝ)
    (index : α → ℕ) (hn : labels.Nodup) :
    lineDeficit ((blocks labels f).map (List.map index)) =
      labels.length - (values labels f).card := by
  have hsum (bs : List (List α)) (h : ∀ b ∈ bs, b ≠ []) :
      (bs.map (fun b => b.length - 1)).sum + bs.length = bs.flatten.length := by
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      have hb : 0 < b.length := List.length_pos_iff.mpr (h b (by simp))
      have ht := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
      simp only [List.map_cons, List.sum_cons, List.length_cons, List.flatten_cons,
        List.length_append]
      omega
  have h := hsum (blocks labels f) fun b hb => blocks_nonempty hb
  have hlen := (blocks_flatten_perm hn f).length_eq
  have hcard : (blocks labels f).length = (values labels f).card := by
    simp [blocks]
  unfold lineDeficit
  rw [List.map_map]
  have he : (fun b : List ℕ => b.length - 1) ∘ List.map index =
      fun b : List α => b.length - 1 := by
    funext b
    exact congrArg (· - 1) (List.length_map (f := index) (as := b))
  rw [he]
  omega

end
end LineAllEven42059.Sweep.RealSweep

#print axioms LineAllEven42059.Sweep.RealSweep.lineDeficit_of_blocks
