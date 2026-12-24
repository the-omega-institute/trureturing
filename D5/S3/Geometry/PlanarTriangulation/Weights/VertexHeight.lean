/- GID: D5/S3/Geometry/PlanarTriangulation/Weights/VertexHeight
   generality: G
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Internal vertex height lemmas for the planar triangulation proof. -/

import D5.S3.Geometry.PlanarTriangulation.Weights.ConditionalMesh

namespace D5.S3.Geometry.PlanarTriangulation

open Finset Set

def squareHeight (p : Point) : ℝ := (p 0)^2 + (p 1)^2

def squaredSeparation (a b : Point) : ℝ := (a 0 - b 0)^2 + (a 1 - b 1)^2

theorem squaredSeparation_pos {a b : Point} (h : a ≠ b) : 0 < squaredSeparation a b := by
  have hne : a 0 ≠ b 0 ∨ a 1 ≠ b 1 := by
    by_contra! he
    apply h
    funext i
    fin_cases i
    · exact he.1
    · exact he.2
  unfold squaredSeparation
  rcases hne with he | he
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr he)) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr he))

theorem exposed_near_square_height {ι : Type*} [Fintype ι]
    (p : ι → Point) (hp : Function.Injective p) :
    ∃ e : ℝ, 0 < e ∧ ∀ h : ι → ℝ, (∀ j, |h j - squareHeight (p j)| < e) →
      ∀ i w, represents p (p i) w → h i ≤ ∑ j, w j * h j := by
  classical
  let vals := (univ : Finset (ι × ι)).filter (fun ij => ij.1 ≠ ij.2) |>.image
    (fun ij => squaredSeparation (p ij.1) (p ij.2))
  let d := (insert 1 vals).min' (by simp)
  have hd : 0 < d := by
    have hm := (insert 1 vals).min'_mem (by simp)
    rcases mem_insert.mp hm with he | he
    · change d = 1 at he
      rw [he]
      exact zero_lt_one
    · obtain ⟨⟨i,j⟩,hij,he⟩ := mem_image.mp he
      change squaredSeparation (p i) (p j) = d at he
      rw [← he]
      exact squaredSeparation_pos (fun eq => (mem_filter.mp hij).2 (hp eq))
  refine ⟨d/3,by positivity,?_⟩
  intro h hh i w hw
  have hbound (j : ι) :
      h i + 2 * (p i 0) * (p j 0 - p i 0) + 2 * (p i 1) * (p j 1 - p i 1) ≤ h j := by
    by_cases he : j = i
    · subst j
      ring_nf
      rfl
    · have hdist : d ≤ squaredSeparation (p j) (p i) := by
        apply min'_le _ _
        apply Finset.mem_insert_of_mem
        exact mem_image.mpr ⟨(j,i),mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩
      have hi := (abs_lt.mp (hh i)).2
      have hj := (abs_lt.mp (hh j)).1
      unfold squareHeight at hi hj
      unfold squaredSeparation at hdist
      nlinarith only [hd,hdist,hi,hj]
  have hsum := sum_le_sum (s := (univ : Finset ι))
    (fun j _ => mul_le_mul_of_nonneg_left (hbound j) (hw.1 j))
  have hwc (a : Fin 2) : (∑ j, w j * p j a) = p i a := by
    have he := congrFun hw.2.2 a
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using he
  have hcalc : (∑ j, w j *
        (h i + 2 * (p i 0) * (p j 0 - p i 0) + 2 * (p i 1) * (p j 1 - p i 1))) = h i := by
    calc
      _ = (∑ j, w j * h i) + (2 * p i 0) * ((∑ j, w j * p j 0) - (∑ j, w j) * p i 0) +
          (2 * p i 1) * ((∑ j, w j * p j 1) - (∑ j, w j) * p i 1) := by
        simp only [mul_sub, mul_sum, sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
        apply sum_congr rfl
        intro j _
        ring
      _ = _ := by rw [← sum_mul,hw.2.1,hwc 0,hwc 1]; ring
  exact hcalc ▸ hsum

end D5.S3.Geometry.PlanarTriangulation
