/- GID: D5/S3/Geometry/ProjectionRange/TwoVectorWidth
   generality: G
   mirror-B: D5/B/S3/Geometry/ProjectionRange/TwoVectorWidth
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The Gram area divided by the longer diagonal is the least visible error of two vectors. -/
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
namespace D5.S3.Geometry.ProjectionRange.TwoVectorWidth

open Submodule
open scoped InnerProductSpace RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private abbrev project (n : E) := (ℝ ∙ n)ᗮ.starProjection

/-- The larger of the two visible errors when the line through `n` is discarded. -/
def visibleError (u v n : E) : ℝ := max ‖project n u‖ ‖project n v‖

/-- A longer diagonal of the centrally symmetric pair. -/
def longestDiagonal (u v : E) : E := if ‖u-v‖ ≤ ‖u+v‖ then u+v else u-v

private def area (u v : E) := Real.sqrt (‖u‖^2 * ‖v‖^2 - ⟪u,v⟫_ℝ^2)

private theorem altitude (n u : E) :
    (‖n‖ * ‖project n u‖)^2 = ‖n‖^2 * ‖u‖^2 - ⟪n,u⟫_ℝ^2 := by
  have h := congrArg (fun z : E => ⟪z,u⟫_ℝ) (smul_starProjection_singleton ℝ (v:=n) u)
  simp only [real_inner_smul_left] at h
  have p : ⟪(ℝ ∙ n).starProjection u,u⟫_ℝ = ‖(ℝ ∙ n).starProjection u‖^2 :=
    (ℝ ∙ n).re_inner_starProjection_eq_normSq u
  change ‖n‖^2 * ⟪(ℝ ∙ n).starProjection u,u⟫_ℝ = ⟪n,u⟫_ℝ * ⟪n,u⟫_ℝ at h
  rw [p] at h
  have py := (ℝ ∙ n).norm_sq_eq_add_norm_sq_starProjection u
  rw [py]
  change _ = ‖n‖^2 * (_ + ‖project n u‖^2) - _
  nlinarith only [h]

private theorem edge_altitude (u v : E) : ‖u-v‖ * ‖project (u-v) u‖ = area u v := by
  have h := altitude (u-v) u
  rw [norm_sub_sq_real (u) (v),inner_sub_left,real_inner_self_eq_norm_sq] at h
  simp only [real_inner_comm v u] at h
  have sq : (‖u-v‖ * ‖project (u-v) u‖)^2 = ‖u‖^2 * ‖v‖^2 - ⟪u,v⟫_ℝ^2 := by
    rw [real_inner_comm v u]
    nlinarith only [h]
  rw [area,←sq,Real.sqrt_sq (by positivity)]

private theorem edge_same (u v : E) : project (u-v) u = project (u-v) v := by
  apply sub_eq_zero.mp
  rw [←map_sub]
  exact starProjection_orthogonalComplement_singleton_eq_zero _

private theorem project_mix (u v : E) (a b : ℝ) :
    |a+b| * area u v ≤ ‖u-v‖ * ‖a • u+b • v‖ := by
  have eq : project (u-v) (a • u+b • v) = (a+b) • project (u-v) u := by
    rw [map_add,map_smul,map_smul,←edge_same u v,add_smul]
  rw [←edge_altitude,mul_left_comm,←Real.norm_eq_abs,←norm_smul,←eq]
  exact mul_le_mul_of_nonneg_left ((ℝ ∙ (u-v))ᗮ.norm_starProjection_apply_le _) (norm_nonneg _)

private theorem area_neg (u v : E) : area u (-v) = area u v := by simp [area]

private theorem signed_mix (u v : E) (a b : ℝ) :
    (|a|+|b|)*area u v ≤ max ‖u+v‖ ‖u-v‖ * ‖a • u+b • v‖ := by
  let L := max ‖u+v‖ ‖u-v‖
  have minus : |a+b| * area u v ≤ L * ‖a • u+b • v‖ :=
    (project_mix u v a b).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))
  have plus : |a-b| * area u v ≤ L * ‖a • u+b • v‖ := by
    have h := project_mix u (-v) a (-b)
    rw [area_neg,sub_neg_eq_add,neg_smul,smul_neg,neg_neg,←sub_eq_add_neg] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _))
  rcases le_total 0 a with ha|ha <;> rcases le_total 0 b with hb|hb
  · rw [abs_of_nonneg ha,abs_of_nonneg hb]
    rwa [abs_of_nonneg (add_nonneg ha hb)] at minus
  · rw [abs_of_nonneg ha,abs_of_nonpos hb]
    rwa [abs_of_nonneg (sub_nonneg.mpr (hb.trans ha))] at plus
  · rw [abs_of_nonpos ha,abs_of_nonneg hb]
    rw [abs_of_nonpos (sub_nonpos.mpr (ha.trans hb))] at plus
    convert plus using 2
    ring
  · rw [abs_of_nonpos ha,abs_of_nonpos hb]
    rw [abs_of_nonpos (add_nonpos ha hb)] at minus
    convert minus using 2
    ring

private theorem mix_bound (u v n : E) (a b : ℝ) (hpos : 0 < |a|+|b|)
    (horth : a*⟪n,u⟫_ℝ + b*⟪n,v⟫_ℝ=0) :
    area u v ≤ max ‖u+v‖ ‖u-v‖ * visibleError u v n := by
  let w := a • u + b • v
  have hw : project n w=w := starProjection_eq_self_iff.mpr <|
    mem_orthogonal_singleton_iff_inner_right.mpr (by simpa [w,inner_add_right,real_inner_smul_right] using horth)
  have upper : ‖w‖ ≤ (|a|+|b|)*visibleError u v n := by
    calc
      ‖w‖ = ‖a • project n u+b • project n v‖ := by rw [←hw]; simp only [w,map_add,map_smul]
      _ ≤ ‖a • project n u‖ + ‖b • project n v‖ := norm_add_le ..
      _ ≤ _ := by
        rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left ..) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (le_max_right ..) (abs_nonneg _))
  apply le_of_mul_le_mul_left _ hpos
  calc
    _ ≤ max ‖u+v‖ ‖u-v‖ * ‖w‖ := signed_mix u v a b
    _ ≤ _ := mul_le_mul_of_nonneg_left upper (le_trans (norm_nonneg _) (le_max_left ..))
    _ = _ := by ring

private theorem lower (u v n : E) : area u v ≤ max ‖u+v‖ ‖u-v‖ * visibleError u v n := by
  by_cases hu : ⟪n,u⟫_ℝ=0
  · exact mix_bound u v n 1 0 (by norm_num) (by simp [hu])
  · exact mix_bound u v n ⟪n,v⟫_ℝ (-⟪n,u⟫_ℝ) (by
      have := abs_pos.mpr hu
      rw [abs_neg]
      linarith [abs_nonneg ⟪n,v⟫_ℝ]) (by ring)

omit [InnerProductSpace ℝ E] in
private theorem diag_norm (u v : E) : ‖longestDiagonal u v‖ = max ‖u+v‖ ‖u-v‖ := by
  unfold longestDiagonal
  split_ifs with h
  · rw [max_eq_left h]
  · rw [max_eq_right (le_of_not_ge h)]

private theorem diag_altitude (u v : E) :
    ‖longestDiagonal u v‖ * visibleError u v (longestDiagonal u v) = area u v := by
  unfold longestDiagonal
  split_ifs with h
  · have eq := edge_same u (-v)
    rw [sub_neg_eq_add,map_neg] at eq
    have alt := edge_altitude u (-v)
    rw [area_neg,sub_neg_eq_add] at alt
    rw [visibleError,eq,norm_neg,max_self,←norm_neg (project (u+v) v),←eq]
    exact alt
  · rw [visibleError,←edge_same u v,max_self]
    exact edge_altitude u v

/-- For a pair of vectors the least possible maximum visible discrepancy is attained
by discarding their longer diagonal. The formula includes the zero-dimensional case. -/
theorem two_vector_width (u v : E) :
    let width := Real.sqrt (‖u‖^2*‖v‖^2-⟪u,v⟫_ℝ^2) / max ‖u+v‖ ‖u-v‖
    visibleError u v (longestDiagonal u v) = width ∧
      IsLeast (Set.range (visibleError u v)) width := by
  change visibleError u v (longestDiagonal u v) = area u v / _ ∧ IsLeast _ _
  by_cases h : max ‖u+v‖ ‖u-v‖ = 0
  · have hz (x : E) (hx : ‖x‖ ≤ max ‖u+v‖ ‖u-v‖) : x=0 :=
      norm_eq_zero.mp (le_antisymm (h ▸ hx) (norm_nonneg _))
    have ha := hz _ (le_max_left ..)
    have hs := hz _ (le_max_right ..)
    have he := sub_eq_zero.mp hs
    subst v
    have hd : (2:ℝ) • u = 0 := by rwa [two_smul]
    have hu : u=0 := (smul_eq_zero.mp hd).resolve_left (by norm_num)
    subst u
    simp [visibleError,longestDiagonal,area,IsLeast,lowerBounds]
  · have pos : 0 < max ‖u+v‖ ‖u-v‖ := lt_of_le_of_ne
      (le_trans (norm_nonneg _) (le_max_left ..)) (Ne.symm h)
    have hit := diag_altitude u v
    rw [diag_norm,mul_comm] at hit
    have hw := (eq_div_iff h).mpr hit
    refine ⟨hw,⟨⟨longestDiagonal u v,hw⟩,?_⟩⟩
    rintro _ ⟨n,rfl⟩
    exact (div_le_iff₀ pos).mpr (by rw [mul_comm (visibleError u v n)]; exact lower u v n)

end D5.S3.Geometry.ProjectionRange.TwoVectorWidth
