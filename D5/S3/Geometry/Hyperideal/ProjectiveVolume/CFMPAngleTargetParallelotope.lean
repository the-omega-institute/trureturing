/- GID: D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPAngleTargetParallelotope
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPAngleTargetParallelotope
   mirror-E: none(waiver:hyperideal-length-space-localization)
   anchors: []
   utility: none
   digest: Target-box range and inverse stability via rowwise operator bounds and contracting Newton map. -/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Set Metric
open scoped BigOperators
namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPAngleTargetParallelotope

variable {ι : Type*} [Fintype ι]
noncomputable def newtonMap (F : (ι → ℝ) → (ι → ℝ))
    (Y : (ι → ℝ) →L[ℝ] (ι → ℝ)) (y x : ι → ℝ) :=
  x - Y (F x - y)

omit [Fintype ι] in
lemma shifted_difference (F : (ι → ℝ) → (ι → ℝ))
    (Y : (ι → ℝ) →L[ℝ] (ι → ℝ)) (a b x z : ι → ℝ) :
    newtonMap F Y a x - newtonMap F Y a z = newtonMap F Y b x - newtonMap F Y b z := by
  simp only [newtonMap, map_sub]
  abel

/-- A literal matrix row is bounded as an operator by the sum of absolute entries. -/
theorem row_norm_bound (L : (ι → ℝ) →L[ℝ] ℝ) (a : ι → ℝ)
    (ha : ∀ v, L v = ∑ i, a i * v i) :
    ‖L‖ ≤ ∑ i, |a i| := by
  apply L.opNorm_le_bound (Finset.sum_nonneg (fun i _ => abs_nonneg (a i)))
  intro v
  rw [ha, Real.norm_eq_abs, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  simpa [Real.norm_eq_abs] using (norm_le_pi_norm v i)

/-- Support inequality for a box of independent original target coordinates. -/
theorem target_box_row_bound (a b y : ι → ℝ) (h : ∀ i, |y i| ≤ b i) :
    |∑ i, a i * y i| ≤ ∑ i, |a i| * b i := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

/-- Every coordinate of the preconditioned Newton residual may have its own
contraction budget. The target body is the resulting linear parallelotope. -/
theorem target_range_parallelotope (F : (ι → ℝ) → (ι → ℝ))
    (Y : (ι → ℝ) →L[ℝ] (ι → ℝ)) (hY : Function.Injective Y)
    (c y : ι → ℝ) (r : ℝ) (hr : 0 ≤ r) (Q : NNReal) (hQ : Q < 1)
    (q : ι → ℝ) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ Q)
    (D : ι → (ι → ℝ) → ((ι → ℝ) →L[ℝ] ℝ))
    (hD : ∀ i x, x ∈ closedBall c r →
      HasFDerivAt (fun z => newtonMap F Y y z i) (D i x) x ∧ ‖D i x‖ ≤ q i)
    (hbudget : ∀ i, ‖(Y (F c - y)) i‖ + q i * r ≤ r) :
    ∃! x, x ∈ closedBall c r ∧ F x = y := by
  let U := closedBall c r
  let T := newtonMap F Y y
  have hmem : c ∈ U := mem_closedBall_self hr
  have hrow (i : ι) (x z : ι → ℝ) (hx : x ∈ U) (hz : z ∈ U) :
      ‖T x i - T z i‖ ≤ q i * ‖x-z‖ := by
    exact (convex_closedBall c r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun w hw => ((hD i w hw).1).hasFDerivWithinAt)
      (fun w hw => (hD i w hw).2) hz hx
  have hL : LipschitzOnWith Q T U := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx z hz
    rw [dist_eq_norm, dist_eq_norm]
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg Q.coe_nonneg (norm_nonneg _))).2
    intro i
    change ‖T x i - T z i‖ ≤ (Q : ℝ) * ‖x-z‖
    exact (hrow i x z hx hz).trans (mul_le_mul_of_nonneg_right (hq i).2 (norm_nonneg _))
  have hmaps : MapsTo T U U := by
    intro x hx
    change dist (T x) c ≤ r
    rw [dist_eq_norm]
    apply (pi_norm_le_iff_of_nonneg hr).2
    intro i
    change ‖T x i - c i‖ ≤ r
    have hxc : ‖x-c‖ ≤ r := by simpa [U, dist_eq_norm] using hx
    have h1 := (hrow i x c hx hmem).trans (mul_le_mul_of_nonneg_left hxc (hq i).1)
    have h2 : ‖T c i - c i‖ = ‖(Y (F c - y)) i‖ := by
      change ‖c i - (Y (F c-y)) i - c i‖ = _
      rw [show c i - (Y (F c-y)) i - c i = -(Y (F c-y)) i by abel, norm_neg]
    calc
      ‖T x i - c i‖ = ‖(T x i - T c i) + (T c i - c i)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖T x i - T c i‖ + ‖T c i - c i‖ := norm_add_le _ _
      _ ≤ r := by rw [h2]; linarith only [h1,hbudget i]
  have hcon : ContractingWith Q (hmaps.restrict T U U) := by
    refine ⟨hQ,LipschitzWith.of_dist_le_mul ?_⟩
    intro x z
    exact hL.dist_le_mul x x.property z z.property
  obtain ⟨x,hx,hfix,_,_⟩ :=
    hcon.exists_fixedPoint' isClosed_closedBall.isComplete hmaps hmem (edist_ne_top _ _)
  have hxy : F x = y := by
    apply sub_eq_zero.mp
    apply hY
    rw [map_zero]
    exact sub_eq_self.mp hfix.eq
  refine ⟨x, ⟨hx,hxy⟩, ?_⟩
  intro z hz
  have htz : T z = z := by simp [T,newtonMap,hz.2]
  have hdist := hL.dist_le_mul z hz.1 x hx
  rw [htz, hfix.eq] at hdist
  have hq' : (Q : ℝ) < 1 := by exact_mod_cast hQ
  have he : dist z x = 0 := by nlinarith [show 0 ≤ dist z x from dist_nonneg]
  exact dist_eq_zero.mp he

/-- Inverse stability depends on the transformed target difference, not on its
Euclidean norm. Hence the sharper anisotropic sign budgets are preserved. -/
theorem inverse_stability (F : (ι → ℝ) → (ι → ℝ))
    (Y : (ι → ℝ) →L[ℝ] (ι → ℝ)) (a x z : ι → ℝ) (Q : ℝ)
    (_hQ : Q < 1)
    (h : ‖newtonMap F Y a x - newtonMap F Y a z‖ ≤ Q * ‖x-z‖) :
    (1-Q) * ‖x-z‖ ≤ ‖Y (F x - F z)‖ := by
  have e : x - z =
      (newtonMap F Y a x - newtonMap F Y a z) + Y (F x - F z) := by
    simp only [newtonMap, map_sub]
    abel
  have j : ‖x-z‖ ≤ ‖newtonMap F Y a x - newtonMap F Y a z‖ + ‖Y (F x-F z)‖ := by
    conv_lhs => rw [e]
    apply norm_add_le
  linarith only [h,j]

#print axioms row_norm_bound
#print axioms target_box_row_bound
#print axioms target_range_parallelotope
#print axioms inverse_stability
end D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPAngleTargetParallelotope
