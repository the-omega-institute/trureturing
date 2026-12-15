import Mathlib.Analysis.InnerProductSpace.Basic
import NativeFourAxis
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

namespace NativeFourAxis
open Real Set

def band (z : ℝ) : Prop := 255 ≤ 512*z ∧ 512*z ≤ 257

theorem ordered_arc (a b : ℝ) (ha : band a) (hb : band b) (hab : a < b) :
    ∃ z m : ℝ, band z ∧ m ≤ 0 ∧ m^2*(1-z^2) = 1 ∧
      arccos b - arccos a = m*(b-a) := by
  unfold band at *
  have hd : ∀ z ∈ Ioo a b, HasDerivAt arccos (-(1 / √(1-z^2))) z := by
    intro z hz
    obtain ⟨hl,hu⟩ := hz
    exact hasDerivAt_arccos (by linarith) (by linarith)
  obtain ⟨z, ⟨hl,hu⟩, eq⟩ := exists_hasDerivAt_eq_slope arccos
    (fun z => -(1 / √(1-z^2))) hab continuous_arccos.continuousOn hd
  have hp : 0 < 1-z^2 := by
    have h : 0 < (1-z)*(1+z) := mul_pos (by linarith) (by linarith)
    nlinarith
  refine ⟨z, -(1 / √(1-z^2)), ⟨by linarith, by linarith⟩,
    neg_nonpos.mpr (by positivity), ?_, ?_⟩
  · rw [neg_sq, div_pow, sq_sqrt hp.le, one_pow, div_mul_cancel₀ _ hp.ne']
  · exact ((eq_div_iff (sub_ne_zero.mpr hab.ne')).mp eq).symm

theorem arc_secant (a b : ℝ) (ha : band a) (hb : band b) :
    ∃ z m : ℝ, band z ∧ m ≤ 0 ∧ m^2*(1-z^2) = 1 ∧
      arccos b - arccos a = m*(b-a) := by
  rcases lt_trichotomy a b with h | h | h
  · exact ordered_arc a b ha hb h
  · subst b
    obtain ⟨z,m,hz,hm,he,_⟩ := ordered_arc (255/512) (257/512)
      (by unfold band; norm_num) (by unfold band; norm_num) (by norm_num)
    exact ⟨z,m,hz,hm,he,by simp⟩
  · obtain ⟨z,m,hz,hm,he,eq⟩ := ordered_arc b a hb ha h
    exact ⟨z,m,hz,hm,he,by linarith⟩

theorem arc_error (a b L Q t D : ℝ) (ha : band a) (hb : band b)
    (ht : 0 ≤ t) (ht' : 1024^2*t ≤ 1)
    (hl : -(2*D) ≤ L ∧ L ≤ 2*D)
    (hq : -(2*D) ≤ 1024*Q ∧ 1024*Q ≤ 2*D)
    (hg : (1+t)*(b-a) = L+Q) :
    |1024*(arccos b - arccos a - (-(2 / √3))*L)| ≤ 10*D := by
  obtain ⟨z,m,hz,hm,he,eq⟩ := arc_secant a b ha hb
  have hc : 3 * (-(2 / √3))^2 = 4 := by
    rw [neg_sq, div_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    norm_num
  rw [eq,abs_le]
  simpa only [neg_mul] using edge_from_mean_value (b-a) L Q t m (-(2 / √3)) D z
    ht ht' hl hq hg hz he hc hm (by exact neg_nonpos.mpr (by positivity))

section Geometry
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open scoped RealInnerProductSpace

theorem quadratic_diff (T : E →ₗᵢ[ℝ] E) (X Y : E)
    (hx : ‖X‖ ≤ 1/1024) (hy : ‖Y‖ ≤ 1/1024) :
    |1024*(⟪X,T X⟫ - ⟪Y,T Y⟫)| ≤ 2*‖X-Y‖ := by
  have h1 := abs_real_inner_le_norm (X-Y) (T X)
  have h2 := abs_real_inner_le_norm Y (T (X-Y))
  rw [T.norm_map] at h1 h2
  have he : ⟪X,T X⟫ - ⟪Y,T Y⟫ = ⟪X-Y,T X⟫ + ⟪Y,T (X-Y)⟫ := by
    rw [map_sub, inner_sub_left, inner_sub_right]
    ring
  rw [he, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1024)]
  have h3 := mul_le_mul_of_nonneg_left hx (norm_nonneg (X-Y))
  have h4 := mul_le_mul_of_nonneg_right hy (norm_nonneg (X-Y))
  linarith [abs_add_le ⟪X-Y,T X⟫ ⟪Y,T (X-Y)⟫]

noncomputable def overlap (T : E →ₗᵢ[ℝ] E) (e X : E) : ℝ :=
  ⟪e+X,T (e+X)⟫ / (1+‖X‖^2)

theorem overlap_band (T : E →ₗᵢ[ℝ] E) (e X : E) (he : ‖e‖ = 1)
    (h0 : ⟪e,T e⟫ = 1/2) (ho : ⟪X,e⟫ = 0) (hx : ‖X‖ ≤ 1/1024) :
    band (overlap T e X) := by
  have hp : ‖T e - (1/2 : ℝ) • e‖ ≤ 7/8 := by
    have eq : ‖T e - (1/2 : ℝ) • e‖^2 = 3/4 := by
      rw [norm_sub_sq_real, T.norm_map, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0:ℝ) < 1/2), he, inner_smul_right,
        real_inner_comm e (T e), h0]
      norm_num
    nlinarith
  have h1 := abs_real_inner_le_norm X (T e - (1/2 : ℝ) • e)
  rw [inner_sub_right, inner_smul_right, ho, mul_zero, sub_zero] at h1
  have h2 := abs_real_inner_le_norm e (T X)
  have h3 := abs_real_inner_le_norm X (T X)
  rw [T.norm_map, he] at h2
  rw [T.norm_map] at h3
  have h4 := mul_le_mul_of_nonneg_left hp (norm_nonneg X)
  have h5 := mul_le_mul hx hx (norm_nonneg X) (by norm_num)
  rw [abs_le] at h1 h2 h3
  unfold band overlap
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, h0, ← mul_div_assoc]
  have hd : 0 < 1+‖X‖^2 := by positivity
  rw [le_div_iff₀ hd, div_le_iff₀ hd]
  constructor <;> nlinarith

theorem isometry_arc (T : E →ₗᵢ[ℝ] E) (e X Y : E) (he : ‖e‖ = 1)
    (h0 : ⟪e,T e⟫ = 1/2) (ho : ⟪X,e⟫ = 0) (hp : ⟪Y,e⟫ = 0)
    (hx : ‖X‖ ≤ 1/1024) (hy : ‖Y‖ = ‖X‖) :
    |1024*(arccos (overlap T e X) - arccos (overlap T e Y) -
      (-(2 / √3))*(⟪e,T (X-Y)⟫ + ⟪X-Y,T e⟫))| ≤ 10*‖X-Y‖ := by
  have hb : ‖Y‖ ≤ 1/1024 := hy.le.trans hx
  apply arc_error _ _ _ (⟪X,T X⟫ - ⟪Y,T Y⟫) (‖X‖^2) _
    (overlap_band T e Y he h0 hp hb) (overlap_band T e X he h0 ho hx)
  · positivity
  · nlinarith [mul_le_mul hx hx (norm_nonneg X) (by norm_num)]
  · have h1 := abs_real_inner_le_norm e (T (X-Y))
    have h2 := abs_real_inner_le_norm (X-Y) (T e)
    rw [T.norm_map, he, abs_le] at h1 h2
    constructor <;> linarith
  · exact abs_le.mp (quadratic_diff T X Y hx hb)
  · unfold overlap
    rw [hy, ← sub_div, mul_div_cancel₀ _ (by positivity)]
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
    ring

noncomputable def pathTotal (T : Fin 3 → Fin 7 → E →ₗᵢ[ℝ] E)
    (e X : E) (innerPart : ℝ) (j : Fin 3) : ℝ :=
  innerPart + seven (fun i => arccos (overlap (T j i) e X))

noncomputable def edgeLinear (T : E →ₗᵢ[ℝ] E) (e Z : E) : ℝ :=
  ⟪e,T Z⟫ + ⟪Z,T e⟫

theorem joint_isometry (T : Fin 3 → Fin 7 → E →ₗᵢ[ℝ] E)
    (e X Y : E) (he : ‖e‖ = 1) (h0 : ∀ j i, ⟪e,T j i e⟫ = 1/2)
    (ho : ⟪X,e⟫ = 0) (hp : ⟪Y,e⟫ = 0)
    (hx : ‖X‖ ≤ 1/1024) (hy : ‖Y‖ = ‖X‖)
    (x y z r s δ k u v p q : ℝ)
    (hd : 0 ≤ δ) (hk : 0 ≤ x^3+k^3) (hc : y^2+z^2 = r^2+s^2)
    (hn : (y-r)^2+(z-s)^2 ≤ u^2+v^2) (hD : ‖X-Y‖^2 = u^2+v^2)
    (g0 : seven (fun i => edgeLinear (T 0 i) e (X-Y)) = u-2*v)
    (g1 : seven (fun i => edgeLinear (T 1 i) e (X-Y)) = -2*u-v)
    (g2 : seven (fun i => edgeLinear (T 2 i) e (X-Y)) = 2*u+3*v)
    (ha : compatible (pathTotal T e X p) (pathTotal T e Y q) δ)
    (hv : compatible (volumes x y z) (fun i => -volumes x r s i) (x^3+k^3)) :
    25*(y^2+z^2) ≤ 18*δ^2+50*k^2 := by
  let c : ℝ := -(2 / √3)
  let L := fun j => c * seven (fun i => edgeLinear (T j i) e (X-Y))
  let err := fun j i => arccos (overlap (T j i) e X) -
    arccos (overlap (T j i) e Y) - c * edgeLinear (T j i) e (X-Y)
  have hs : 3*c^2 = 4 := by
    unfold c
    rw [neg_sq, div_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    norm_num
  refine joint_from_edges _ _ L err x y z r s δ k u v c ‖X-Y‖ (p-q)
    hd hk hc hn hs hD ?_ (congrArg (c * ·) g0) (congrArg (c * ·) g1)
    (congrArg (c * ·) g2) ?_ ha hv
  · intro j
    dsimp only [pathTotal, L, err, seven]
    ring
  · intro j i
    simpa only [err, c, edgeLinear, neg_mul] using
      abs_le.mp (isometry_arc (T j i) e X Y he (h0 j i) ho hp hx hy)

end Geometry

#print axioms joint_isometry

#print axioms quadratic_diff
#print axioms overlap_band
#print axioms isometry_arc

#print axioms arc_secant
#print axioms arc_error
#print axioms ordered_arc
end NativeFourAxis
