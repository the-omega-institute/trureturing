/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/PureAnchorCurvatureLimit
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/PureAnchorCurvatureLimit
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas]
   utility: none
   digest: The pure anchor small-cap curvature has its sharp minimum at the extended depth corner. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedCappedLimit

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedCappedLimit
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedOuterResidual (neg_log_sub_square_convex)

noncomputable section

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.PureAnchorCurvatureLimit

private def anchorLeading (α c : ℝ) (z : ℝ × ℝ) : ℝ :=
  α * (((1 - c * z.2) ^ 2 + 3) / (2 * z.1 ^ 2 * z.2 * (2 - c * z.1 - c * z.2)))

private theorem anchorLeading_floor {α c : ℝ} (hα : 0 ≤ α) (hc : c ∈ Icc 0 1)
    {z : ℝ × ℝ} (hz : z ∈ openUnitTriangle) :
    3 * α / (4 * z.1 ^ 2 * z.2) ≤ anchorLeading α c z := by
  have hU := hz.1
  have hV := hz.1.trans hz.2.1
  have hcu := (mul_le_of_le_one_left hU.le hc.2).trans_lt (hz.2.1.trans hz.2.2)
  have hcv := (mul_le_of_le_one_left hV.le hc.2).trans_lt hz.2.2
  have hs : 0 < 2 - c * z.1 - c * z.2 := by linarith
  have hsUpper : 2 - c * z.1 - c * z.2 ≤ 2 := by
    linarith only [mul_nonneg hc.1 hU.le, mul_nonneg hc.1 hV.le]
  rw [mul_comm 3 α, mul_div_assoc]
  unfold anchorLeading
  apply mul_le_mul_of_nonneg_left _ hα
  refine div_le_div₀ (by positivity) (by linarith [sq_nonneg (1 - c * z.2)]) (by positivity) ?_
  calc
    _ ≤ 2 * z.1 ^ 2 * z.2 * 2 := by gcongr
    _ = _ := by ring

private theorem anchorLeading_log_floor {α c : ℝ} (hα : 0 < α) (hc : c ∈ Icc 0 1) :
    ConvexOn ℝ openUnitTriangle
      (fun z => Real.log (anchorLeading α c z) - 1 / 2 * euclideanSquare z) := by
  let u : (ℝ × ℝ) →ᵃ[ℝ] ℝ := AffineMap.fst
  let v : (ℝ × ℝ) →ᵃ[ℝ] ℝ := AffineMap.snd
  let const (k : ℝ) : (ℝ × ℝ) →ᵃ[ℝ] ℝ := AffineMap.const ℝ _ k
  have hu (z : ℝ × ℝ) (hz : z ∈ openUnitTriangle) : u z ∈ Ioc (0 : ℝ) 1 :=
    ⟨hz.1, (hz.2.1.trans hz.2.2).le⟩
  have hv (z : ℝ × ℝ) (hz : z ∈ openUnitTriangle) : v z ∈ Ioc (0 : ℝ) 1 :=
    ⟨hz.1.trans hz.2.1, hz.2.2.le⟩
  have hright (z : ℝ × ℝ) (hz : z ∈ openUnitTriangle) : 0 < (const 2 - c • u - c • v) z := by
    change 0 < 2 - c * z.1 - c * z.2
    have hcu := (mul_le_of_le_one_left hz.1.le hc.2).trans_lt (hz.2.1.trans hz.2.2)
    have hcv := (mul_le_of_le_one_left (hz.1.trans hz.2.1).le hc.2).trans_lt hz.2.2
    linarith
  have hcu := ConvexOn.smul (show (0 : ℝ) ≤ 2 by norm_num)
    ((neg_log_sub_square_convex.comp_affineMap u).subset hu convex_openUnitTriangle)
  have hcv := (neg_log_sub_square_convex.comp_affineMap v).subset hv convex_openUnitTriangle
  have hq : ConvexOn ℝ (univ : Set ℝ) (fun t => t ^ 2) := Even.convexOn_pow (by decide)
  have hsq := ConvexOn.smul (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    ((hq.comp_affineMap u).subset (fun _ _ => mem_univ _) convex_openUnitTriangle)
  have hn := log_quad_affine_convex convex_openUnitTriangle (const 1 - c • v) (fun z hz => by
    change 1 - c * z.2 ∈ Icc (0 : ℝ) 1
    exact ⟨sub_nonneg.mpr (mul_le_of_le_one_left (hv z hz).1.le hc.2 |>.trans (hv z hz).2),
      sub_le_self _ (mul_nonneg hc.1 (hv z hz).1.le)⟩)
  have hr := neglog_affine_convex convex_openUnitTriangle (const 2 - c • u - c • v) hright
  refine ((((hcu.add hcv).add hsq).add hn).add hr).add_const (Real.log α - Real.log 2) |>.congr ?_
  intro z hz
  have hU := hz.1
  have hV := hz.1.trans hz.2.1
  have hs : 0 < 2 - c * z.1 - c * z.2 := hright z hz
  have hN : 0 < (1 - c * z.2) ^ 2 + 3 := by positivity
  change 2 * (-Real.log z.1 - z.1 ^ 2 / 2) +
      (-Real.log z.2 - z.2 ^ 2 / 2) + 1 / 2 * z.1 ^ 2 + Real.log ((1 - c * z.2) ^ 2 + 3) +
      (-Real.log (2 - c * z.1 - c * z.2)) + (Real.log α - Real.log 2) =
        Real.log (anchorLeading α c z) - 1 / 2 * (z.1 ^ 2 + z.2 ^ 2)
  unfold anchorLeading
  rw [Real.log_mul hα.ne' (div_pos hN (by positivity)).ne',
    Real.log_div hN.ne' (by positivity : 0 < 2 * z.1 ^ 2 * z.2 * (2 - c * z.1 - c * z.2)).ne',
    Real.log_mul (by positivity) hs.ne',
    Real.log_mul (by positivity) hV.ne', Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  ring

private theorem anchorLeading_hessian_floor {α c : ℝ} (hα : 0 < α) (hc : c ∈ Icc 0 1)
    {z : ℝ × ℝ} (hz : z ∈ openUnitTriangle) (d : ℝ × ℝ) :
    (3 * α / (4 * z.1 ^ 2 * z.2)) * euclideanSquare d ≤ lineHessian (anchorLeading α c) z d := by
  have hPos (w : ℝ × ℝ) (hw : w ∈ openUnitTriangle) : 0 < anchorLeading α c w := by
    have hU := hw.1
    have hV := hw.1.trans hw.2.1
    exact (by positivity : 0 < 3 * α / (4 * w.1 ^ 2 * w.2)).trans_le
      (anchorLeading_floor hα.le hc hw)
  have hSmooth : ContDiffOn ℝ 2 (anchorLeading α c) openUnitTriangle := by
    intro w hw
    have hU := hw.1
    have hV := hw.1.trans hw.2.1
    have hcu := (mul_le_of_le_one_left hU.le hc.2).trans_lt (hw.2.1.trans hw.2.2)
    have hcv := (mul_le_of_le_one_left hV.le hc.2).trans_lt hw.2.2
    have hs : 0 < 2 - c * w.1 - c * w.2 := by linarith
    apply ContDiffAt.contDiffWithinAt
    unfold anchorLeading
    fun_prop (disch := positivity)
  have h := lineHessian_exp_log_floor isOpen_openUnitTriangle hSmooth hPos
    (anchorLeading_log_floor hα hc) hz d
  have hd : 0 ≤ euclideanSquare d := by unfold euclideanSquare; positivity
  exact (mul_le_mul_of_nonneg_right (anchorLeading_floor hα.le hc hz) hd).trans
    (by simpa [mul_comm (euclideanSquare d)] using h)

private theorem log_add_sq_convex {c : ℝ} (hc : 0 < c) :
    ConvexOn ℝ (Icc 0 (Real.sqrt c)) (fun x => Real.log (c + x ^ 2)) := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc ..)
    (f' := fun x => 2 * x / (c + x ^ 2))
    (f'' := fun x => (2 * (c + x ^ 2) - (2 * x) * (2 * x)) / (c + x ^ 2) ^ 2)
    ?_ ?_ ?_ ?_
  · exact (continuousOn_const.add (continuous_pow 2).continuousOn).log
      (fun x _ => (add_pos_of_pos_of_nonneg hc (sq_nonneg x)).ne')
  · intro x _
    have hp : 0 < c + x ^ 2 := add_pos_of_pos_of_nonneg hc (sq_nonneg x)
    have hd : HasDerivAt (fun y : ℝ => c + y ^ 2) (2 * x) x := by
      simpa using ((hasDerivAt_id x).pow 2).const_add c
    exact (by simpa [div_eq_mul_inv, mul_comm] using hd.log hp.ne' :
      HasDerivAt (fun y : ℝ => Real.log (c + y ^ 2)) (2 * x / (c + x ^ 2)) x).hasDerivWithinAt
  · intro x _
    have hp : 0 < c + x ^ 2 := add_pos_of_pos_of_nonneg hc (sq_nonneg x)
    have hd : HasDerivAt (fun y : ℝ => c + y ^ 2) (2 * x) x := by
      simpa using ((hasDerivAt_id x).pow 2).const_add c
    change HasDerivWithinAt ((fun y : ℝ => 2 * y) / (fun y : ℝ => c + y ^ 2)) _ _ x
    simpa using (((hasDerivAt_id x).const_mul 2).div hd hp.ne').hasDerivWithinAt
  · intro x hx
    have hx' := interior_subset hx
    have hsq : x ^ 2 ≤ c := (Real.le_sqrt hx'.1 hc.le).mp hx'.2
    exact div_nonneg (by linarith) (sq_nonneg _)

private theorem log_add_sq_convex_comp {E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : Set E} {f : E → ℝ} {c : ℝ} (hc : 0 < c) (hf : ConvexOn ℝ s f)
    (hbound : ∀ x ∈ s, f x ∈ Icc 0 (Real.sqrt c)) :
    ConvexOn ℝ s (fun x => Real.log (c + f x ^ 2)) := by
  refine ⟨hf.1, fun x hx y hy θ η hθ hη hsum => ?_⟩
  have hmean := (convex_Icc (0 : ℝ) (Real.sqrt c)) (hbound x hx) (hbound y hy) hθ hη hsum
  have hpt := hbound _ (hf.1 hx hy hθ hη hsum)
  have hmonotone : MonotoneOn (fun a : ℝ => Real.log (c + a ^ 2)) (Icc 0 (Real.sqrt c)) := by
    intro a ha b _ hab
    exact Real.log_le_log (by positivity) (add_le_add_right (pow_le_pow_left₀ ha.1 hab 2) c)
  exact (hmonotone hpt hmean (hf.2 hx hy hθ hη hsum)).trans
    ((log_add_sq_convex hc).2 (hbound x hx) (hbound y hy) hθ hη hsum)

private def anchorDeviation (z : ℝ × ℝ) : WithLp 2 (ℝ × ℝ) :=
  WithLp.toLp 2 (Real.sqrt 3 / 2 * (4 / 3 - (z.1 + z.2)), (z.2 - z.1) / 2)

private theorem anchorDeviation_norm_sq (z : ℝ × ℝ) :
    ‖anchorDeviation z‖ ^ 2 = 3 / 4 * (4 / 3 - (z.1 + z.2)) ^ 2 + (z.2 - z.1) ^ 2 / 4 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖Real.sqrt 3 / 2 * (4 / 3 - (z.1 + z.2))‖ ^ 2 + ‖(z.2 - z.1) / 2‖ ^ 2 = _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow, div_pow, Real.sq_sqrt (by norm_num)]
  ring

private theorem log_anchor_numerator_convex :
    ConvexOn ℝ (depthTriangle 1) (fun z =>
      Real.log ((1 - z.1)^2 + (1 - z.1) * (1 - z.2) + (1 - z.2)^2 - (1 - z.1) - (1 - z.2) + 3)) := by
  have hn : ConvexOn ℝ (depthTriangle 1) (fun z => ‖anchorDeviation z‖) := by
    refine ⟨depthTriangle_convex 1, fun x _ y _ θ η hθ hη hsum => ?_⟩
    have ha : anchorDeviation (θ • x + η • y) = θ • anchorDeviation x + η • anchorDeviation y := by
      apply (WithLp.equiv 2 (ℝ × ℝ)).injective
      change (Real.sqrt 3 / 2 * (4 / 3 - (θ * x.1 + η * y.1 + (θ * x.2 + η * y.2))),
        (θ * x.2 + η * y.2 - (θ * x.1 + η * y.1)) / 2) =
        θ • (Real.sqrt 3 / 2 * (4 / 3 - (x.1 + x.2)), (x.2 - x.1) / 2) +
        η • (Real.sqrt 3 / 2 * (4 / 3 - (y.1 + y.2)), (y.2 - y.1) / 2)
      apply Prod.ext
      · change _ = θ * (Real.sqrt 3 / 2 * _) + η * (Real.sqrt 3 / 2 * _)
        rw [show η = 1 - θ by linarith]
        ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        ring
    change ‖anchorDeviation (θ • x + η • y)‖ ≤ θ * ‖anchorDeviation x‖ + η * ‖anchorDeviation y‖
    rw [ha]
    exact (norm_add_le _ _).trans_eq (by simp [norm_smul, Real.norm_of_nonneg hθ,
      Real.norm_of_nonneg hη])
  have hb (z : ℝ × ℝ) (hz : z ∈ depthTriangle 1) : ‖anchorDeviation z‖ ∈ Icc 0 (Real.sqrt (8 / 3)) := by
    change 0 < z.1 ∧ z.1 < z.2 ∧ z.2 ≤ 1 at hz
    refine ⟨norm_nonneg _, (Real.le_sqrt (norm_nonneg _) (by norm_num)).2 ?_⟩
    rw [anchorDeviation_norm_sq]
    have hsum : |4 / 3 - (z.1 + z.2)| ≤ (4 / 3 : ℝ) := abs_le.2 ⟨by linarith [hz.2.1, hz.2.2],
      by linarith [hz.1, hz.2.1]⟩
    have hgap : |z.2 - z.1| ≤ 1 := abs_le.2 ⟨by linarith [hz.2.1], by linarith [hz.1, hz.2.2]⟩
    have hs := pow_le_pow_left₀ (abs_nonneg _) hsum 2
    have hg := pow_le_pow_left₀ (abs_nonneg _) hgap 2
    rw [sq_abs] at hs hg
    linarith
  refine (log_add_sq_convex_comp (by norm_num) hn hb).congr fun z _ => ?_
  dsimp only
  rw [anchorDeviation_norm_sq]
  congr 1
  ring

private theorem convex_of_log {E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : Set E} {f : E → ℝ} (hf : ∀ x ∈ s, 0 < f x)
    (hc : ConvexOn ℝ s (fun x => Real.log (f x))) : ConvexOn ℝ s f := by
  refine ⟨hc.1, fun x hx y hy a b ha hb hab => ?_⟩
  rw [← Real.exp_log (hf _ (hc.1 hx hy ha hb hab)), ← Real.exp_log (hf x hx),
    ← Real.exp_log (hf y hy)]
  exact (Real.exp_monotone (hc.2 hx hy ha hb hab)).trans
    (convexOn_exp.2 (mem_univ _) (mem_univ _) ha hb hab)

private def anchorNumeratorAt (c : ℝ) (z : ℝ × ℝ) : ℝ :=
  let p := 1 - c * z.1
  let q := 1 - c * z.2
  p ^ 2 + p * q + q ^ 2 - p - q + 3

private theorem anchorNumeratorAt_pos (c : ℝ) (z : ℝ × ℝ) : 0 < anchorNumeratorAt c z := by
  let p := 1 - c * z.1
  let q := 1 - c * z.2
  change 0 < p ^ 2 + p * q + q ^ 2 - p - q + 3
  nlinarith only [sq_nonneg (p - q), sq_nonneg (p + q - 2 / 3)]

private theorem log_anchorNumeratorAt_convex {c : ℝ} (hc : c ∈ Set.Icc 0 1) :
    ConvexOn ℝ (depthTriangle 1) (fun z => Real.log (anchorNumeratorAt c z)) := by
  rcases eq_or_lt_of_le hc.1 with hZero | hPos
  · subst c
    convert convexOn_const (Real.log 4) (depthTriangle_convex 1) using 1
    funext z
    norm_num [anchorNumeratorAt]
  let scale : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) :=
    (c • (LinearMap.id : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ)).toAffineMap
  have hScale (z : ℝ × ℝ) (hz : z ∈ depthTriangle 1) : scale z ∈ depthTriangle 1 := by
    change 0 < c * z.1 ∧ c * z.1 < c * z.2 ∧ c * z.2 ≤ 1
    exact ⟨mul_pos hPos hz.1, mul_lt_mul_of_pos_left hz.2.1 hPos,
      (mul_le_of_le_one_right hPos.le hz.2.2).trans hc.2⟩
  exact (log_anchor_numerator_convex.comp_affineMap scale).subset hScale (depthTriangle_convex 1)

private def anchorTrailing (α c : ℝ) (z : ℝ × ℝ) : ℝ :=
  α * (anchorNumeratorAt c z / (2 * z.1 * z.2 ^ 2 * (2 - c * z.1 - c * z.2)))

private theorem anchorTrailing_convex {α c : ℝ} (hα : 0 < α) (hc : c ∈ Set.Icc 0 1) :
    ConvexOn ℝ (depthTriangle 1) (anchorTrailing α c) := by
  let u : (ℝ × ℝ) →ᵃ[ℝ] ℝ := AffineMap.fst
  let v : (ℝ × ℝ) →ᵃ[ℝ] ℝ := AffineMap.snd
  let edge := AffineMap.const ℝ (ℝ × ℝ) (2 : ℝ) - c • u - c • v
  have hu (z) (hz : z ∈ depthTriangle 1) : 0 < u z := hz.1
  have hv (z) (hz : z ∈ depthTriangle 1) : 0 < v z := hz.1.trans hz.2.1
  have hs (z) (hz : z ∈ depthTriangle 1) : 0 < edge z := by
    change 0 < 2 - c * z.1 - c * z.2
    have hcu := (mul_le_of_le_one_left hz.1.le hc.2).trans_lt (hz.2.1.trans_le hz.2.2)
    have hcv : c * z.2 ≤ 1 := (mul_le_of_le_one_left (hz.1.trans hz.2.1).le hc.2).trans hz.2.2
    linarith
  have hS := depthTriangle_convex 1
  apply convex_of_log
  · intro z hz
    have hU : 0 < z.1 := hu z hz
    have hV : 0 < z.2 := hv z hz
    have hEdge : 0 < 2 - c * z.1 - c * z.2 := hs z hz
    unfold anchorTrailing
    exact mul_pos hα (div_pos (anchorNumeratorAt_pos c z) (by positivity))
  have hLog := log_anchorNumeratorAt_convex hc
  have hU := neglog_affine_convex hS u hu
  have hV := ConvexOn.smul (show (0 : ℝ) ≤ 2 by norm_num) (neglog_affine_convex hS v hv)
  have hEdge := neglog_affine_convex hS edge hs
  refine (((hLog.add hU).add hV).add hEdge).add_const (Real.log α - Real.log 2) |>.congr ?_
  intro z hz
  have hA : 0 < z.1 := hu z hz
  have hB : 0 < z.2 := hv z hz
  have hE : 0 < 2 - c * z.1 - c * z.2 := hs z hz
  have hN := anchorNumeratorAt_pos c z
  change Real.log (anchorNumeratorAt c z) + (-Real.log z.1) +
      2 * (-Real.log z.2) + (-Real.log (2 - c * z.1 - c * z.2)) + (Real.log α - Real.log 2) =
    Real.log (anchorTrailing α c z)
  unfold anchorTrailing
  rw [Real.log_mul hα.ne' (div_pos hN (by positivity)).ne',
    Real.log_div hN.ne' (by positivity),
    Real.log_mul (by positivity) hE.ne',
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by norm_num) hA.ne', Real.log_pow]
  ring

private theorem pureAnchor_normalize (α c : ℝ) :
    normalizeCost α 0 0 c = anchorLeading α c + anchorTrailing α c := by
  funext z
  unfold normalizeCost anchorLeading anchorTrailing anchorNumeratorAt
  simp only [Pi.add_apply, zero_mul, add_zero, mul_add]

private theorem anchorCost_hessian_floor_open {α c : ℝ} (hα : 0 < α) (hc : c ∈ Icc 0 1)
    {z : ℝ × ℝ} (hz : z ∈ openUnitTriangle) (d : ℝ × ℝ) :
    (3 * α / (4 * z.1 ^ 2 * z.2)) * euclideanSquare d ≤
      lineHessian (normalizeCost α 0 0 c) z d := by
  have hSub : openUnitTriangle ⊆ depthTriangle 1 := fun _ hw => ⟨hw.1, hw.2.1, hw.2.2.le⟩
  have hU (w : ℝ × ℝ) (hw : w ∈ openUnitTriangle) : 0 < w.1 := hw.1
  have hV (w : ℝ × ℝ) (hw : w ∈ openUnitTriangle) : 0 < w.2 := hw.1.trans hw.2.1
  have hEdge (w : ℝ × ℝ) (hw : w ∈ openUnitTriangle) : 0 < 2 - c * w.1 - c * w.2 := by
    have hcu := (mul_le_of_le_one_left (hU _ hw).le hc.2).trans_lt (hw.2.1.trans hw.2.2)
    have hcv := (mul_le_of_le_one_left (hV _ hw).le hc.2).trans_lt hw.2.2
    linarith
  have hLeading (w : ℝ × ℝ) (hw : w ∈ openUnitTriangle) : ContDiffAt ℝ 2 (anchorLeading α c) w := by
    have h₁ := hU w hw
    have h₂ := hV w hw
    have h₃ := hEdge w hw
    unfold anchorLeading
    fun_prop (disch := positivity)
  have hTrailing (w : ℝ × ℝ) (hw : w ∈ openUnitTriangle) : ContDiffAt ℝ 2 (anchorTrailing α c) w := by
    have h₁ := hU w hw
    have h₂ := hV w hw
    have h₃ := hEdge w hw
    unfold anchorTrailing anchorNumeratorAt
    fun_prop (disch := positivity)
  have hTailConv := (anchorTrailing_convex hα hc).subset hSub convex_openUnitTriangle
  have hTailNonneg := lineHessian_nonneg_of_convexOn isOpen_openUnitTriangle hTailConv
    (fun w hw => (hTrailing w hw).contDiffWithinAt) hz d
  rw [pureAnchor_normalize]
  rw [show anchorLeading α c + anchorTrailing α c =
    (fun x => anchorLeading α c x + anchorTrailing α c x) by rfl,
    lineHessian_add (hLeading z hz) (hTrailing z hz)]
  exact (anchorLeading_hessian_floor hα hc hz d).trans (le_add_of_nonneg_right hTailNonneg)

private def anchorRayleigh (d : ℝ × ℝ) (x : ℝ) : ℝ :=
  (6 * x ^ 4 + 2 * x ^ 3) * d.1 ^ 2 +
  (4 * x ^ 3 + 4 * x ^ 2) * d.1 * d.2 +
  (2 * x ^ 2 + 6 * x) * d.2 ^ 2

private theorem anchorRayleigh_derivative (d : ℝ × ℝ) (x : ℝ) :
    HasDerivAt (anchorRayleigh d)
      ((24 * x ^ 3 + 6 * x ^ 2) * d.1 ^ 2 +
        (12 * x ^ 2 + 8 * x) * d.1 * d.2 + (4 * x + 6) * d.2 ^ 2) x := by
  have hpow (n : ℕ) := hasDerivAt_pow n x
  have h1 := (((hpow 4).const_mul 6).add ((hpow 3).const_mul 2)).mul_const (d.1 ^ 2)
  have h2 := ((((hpow 3).const_mul 4).add ((hpow 2).const_mul 4)).mul_const d.1).mul_const d.2
  have h3 := (((hpow 2).const_mul 2).add ((hasDerivAt_id x).const_mul 6)).mul_const (d.2 ^ 2)
  unfold anchorRayleigh
  convert (h1.add h2).add h3 using 1 <;> first | rfl | (norm_num; ring)

private theorem anchorRayleigh_strictMono {d : ℝ × ℝ} (hd : d.1 ^ 2 + d.2 ^ 2 = 1) :
    StrictMonoOn (anchorRayleigh d) (Ici 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 1)
    (fun x _ => (anchorRayleigh_derivative d x).continuousAt.continuousWithinAt)
  intro x hx
  rw [(anchorRayleigh_derivative d x).deriv]
  have hx₁ : 1 < x := by
    rw [interior_Ici] at hx
    exact mem_Ioi.mp hx
  have hx₀ : 0 < x := zero_lt_one.trans hx₁
  have hRewrite :
      (24 * x ^ 3 + 6 * x ^ 2) * d.1 ^ 2 +
        (12 * x ^ 2 + 8 * x) * d.1 * d.2 + (4 * x + 6) * d.2 ^ 2 =
      x * ((2 * d.2 + 3 * x * d.1) ^ 2 + 15 * (x * d.1) ^ 2) +
        ((2 / 3 : ℝ) * (3 * x * d.1 + 2 * d.2) ^ 2 + (10 / 3 : ℝ) * d.2 ^ 2) := by ring
  rw [hRewrite]
  by_cases h : d.1 = 0
  · have hd₂ : 0 < d.2 ^ 2 := by rw [h, zero_pow (by decide : 2 ≠ 0), zero_add] at hd; linarith
    exact add_pos_of_nonneg_of_pos (by positivity)
      (add_pos_of_nonneg_of_pos (by positivity) (mul_pos (by norm_num) hd₂))
  · have hMul : x * d.1 ≠ 0 := mul_ne_zero hx₀.ne' h
    have hCore : 0 < 15 * (x * d.1) ^ 2 :=
      mul_pos (by norm_num) (sq_pos_of_ne_zero hMul)
    exact add_pos_of_pos_of_nonneg
      (mul_pos hx₀ (add_pos_of_nonneg_of_pos (sq_nonneg _) hCore)) (by positivity)

private theorem anchor_edge_min_and_strict {x : ℝ} (hx : 1 ≤ x) {d : ℝ × ℝ}
    (hd : d.1 ^ 2 + d.2 ^ 2 = 1) :
    4 ≤ anchorRayleigh d x ∧ (1 < x → 4 < anchorRayleigh d x) := by
  have hAt : 4 ≤ anchorRayleigh d 1 := by
    unfold anchorRayleigh
    norm_num
    nlinarith only [hd, sq_nonneg (d.1 + d.2)]
  have hMono := anchorRayleigh_strictMono hd
  exact ⟨hAt.trans (hMono.monotoneOn (by simp) hx hx),
    fun h => hAt.trans_lt (hMono (by simp) hx h)⟩

private theorem anchor_edge_attained :
    ∃ d : ℝ × ℝ, d.1 ^ 2 + d.2 ^ 2 = 1 ∧ anchorRayleigh d 1 = 4 := by
  let r := Real.sqrt (2 : ℝ) / 2
  have hr : r ^ 2 = 1 / 2 := by
    dsimp [r]
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  refine ⟨(r, -r), ?_, ?_⟩
  · change r ^ 2 + (-r) ^ 2 = 1
    rw [neg_sq, hr]
    norm_num
  · unfold anchorRayleigh
    dsimp only
    norm_num
    nlinarith only [hr]

private theorem affine_inv_deriv (a x t : ℝ) (h : a + t * x ≠ 0) :
    HasDerivAt (fun t => (a + t * x)⁻¹) (-x * ((a + t * x)⁻¹) ^ 2) t := by
  have hA : HasDerivAt (fun t => a + t * x) x t := by
    simpa using ((hasDerivAt_id t).mul_const x).const_add a
  convert hA.inv h using 1
  simp [div_eq_mul_inv, inv_pow]

private theorem reciprocal_product_line_hessian {u g : ℝ} (hu : 0 < u) (hg : 0 < g) (x η : ℝ) :
    iteratedDeriv 2 (fun t : ℝ => ((u + t * x)⁻¹) ^ 2 * (g + t * η)⁻¹) 0 =
      6 * x ^ 2 / (u ^ 4 * g) + 4 * x * η / (u ^ 3 * g ^ 2) +
        2 * η ^ 2 / (u ^ 2 * g ^ 3) := by
  let f := fun t : ℝ => (u + t * x)⁻¹
  let h := fun t : ℝ => (g + t * η)⁻¹
  have hFirst : deriv (fun t => (f t) ^ 2 * h t) =ᶠ[𝓝 0]
      (fun t => - (2 * x) * (f t) ^ 3 * h t - η * (f t) ^ 2 * (h t) ^ 2) := by
    have hA : ∀ᶠ t : ℝ in 𝓝 0, u + t * x ≠ 0 :=
      (show ContinuousAt (fun t : ℝ => u + t * x) 0 by fun_prop).eventually_ne
        (by simpa using hu.ne')
    have hB : ∀ᶠ t : ℝ in 𝓝 0, g + t * η ≠ 0 :=
      (show ContinuousAt (fun t : ℝ => g + t * η) 0 by fun_prop).eventually_ne
        (by simpa using hg.ne')
    filter_upwards [hA,hB] with t hAt hBt
    have hf := affine_inv_deriv u x t hAt
    have hh := affine_inv_deriv g η t hBt
    have hEq := (hf.pow 2 |>.mul hh).deriv
    change deriv (fun t => (f t) ^ 2 * h t) t = _ at hEq
    rw [hEq]
    change 2 * (f t) ^ (2 - 1 : ℕ) * (-x * (f t) ^ 2) * h t +
      (f t) ^ 2 * (-η * (h t) ^ 2) =
        -(2 * x) * (f t) ^ 3 * h t - η * (f t) ^ 2 * (h t) ^ 2
    norm_num
    ring
  have hf := affine_inv_deriv u x 0 (by simpa using hu.ne')
  have hh := affine_inv_deriv g η 0 (by simpa using hg.ne')
  have hEq := (((hf.pow 3).const_mul (-(2 * x))).mul hh |>.sub
    ((((hf.pow 2).const_mul η)).mul (hh.pow 2))).deriv
  change deriv (fun t => -(2 * x) * (f t) ^ 3 * h t - η * (f t) ^ 2 * (h t) ^ 2) 0 = _ at hEq
  change iteratedDeriv 2 (fun t => (f t) ^ 2 * h t) 0 = _
  rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one, hFirst.deriv_eq, hEq]
  simp only [zero_mul, add_zero]
  norm_num
  field_simp [hu.ne', hg.ne']
  ring

private theorem anchorHessian_formula {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (d : ℝ × ℝ) :
    lineHessian (limitingCost 1 0 0) (u, v) d = (v ^ 5)⁻¹ * anchorRayleigh d (v / u) := by
  let f := fun t : ℝ => ((u + t * d.1)⁻¹) ^ 2 * (v + t * d.2)⁻¹
  let g := fun t : ℝ => ((v + t * d.2)⁻¹) ^ 2 * (u + t * d.1)⁻¹
  have hFunc : (fun t : ℝ => limitingCost 1 0 0 (t • d + (u, v))) = f + g := by
    funext t
    change limitingCost 1 0 0 (t * d.1 + u, t * d.2 + v) = f t + g t
    simp only [limitingCost, f, g, one_mul, zero_div, add_zero, one_div, mul_inv, inv_pow, add_comm (t * d.1), add_comm (t * d.2)]
    ring
  have h1 : u + (0 : ℝ) * d.1 ≠ 0 := by simpa using hu.ne'
  have h2 : v + (0 : ℝ) * d.2 ≠ 0 := by simpa using hv.ne'
  have hf : ContDiffAt ℝ 2 f 0 := by dsimp [f]; fun_prop
  have hg : ContDiffAt ℝ 2 g 0 := by dsimp [g]; fun_prop
  unfold lineHessian
  rw [hFunc, iteratedDeriv_add hf hg]
  change iteratedDeriv 2 f 0 + iteratedDeriv 2 g 0 = _
  rw [reciprocal_product_line_hessian hu hv d.1 d.2, reciprocal_product_line_hessian hv hu d.2 d.1]
  unfold anchorRayleigh
  field_simp [hu.ne', hv.ne']
  ring

private theorem anchor_limiting_hessian_min :
    (∃ d : ℝ × ℝ, d.1 ^ 2 + d.2 ^ 2 = 1 ∧ lineHessian (limitingCost 1 0 0) (1, 1) d = 4) ∧
    ∀ (z d : ℝ × ℝ), 0 < z.1 → z.1 ≤ z.2 → z.2 ≤ 1 → d.1 ^ 2 + d.2 ^ 2 = 1 →
      4 ≤ lineHessian (limitingCost 1 0 0) z d ∧
      (z ≠ (1, 1) → 4 < lineHessian (limitingCost 1 0 0) z d) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨d, hd, hVal⟩ := anchor_edge_attained
    exact ⟨d, hd, by rw [anchorHessian_formula zero_lt_one zero_lt_one]; simpa using hVal⟩
  · rintro ⟨u,v⟩ d hu huv hv₁ hd
    have hv := hu.trans_le huv
    have hRatio : 1 ≤ v / u := (one_le_div hu).mpr huv
    have hEdge := anchor_edge_min_and_strict hRatio hd
    have hNonneg : 0 ≤ anchorRayleigh d (v / u) := (by norm_num : (0 : ℝ) ≤ 4).trans hEdge.1
    have hScale : 1 ≤ (v ^ 5)⁻¹ := (one_le_inv₀ (pow_pos hv 5)).mpr (pow_le_one₀ hv.le hv₁)
    rw [anchorHessian_formula hu hv]
    have hLower := mul_le_mul_of_nonneg_right hScale hNonneg
    rw [one_mul] at hLower
    refine ⟨hEdge.1.trans hLower, fun hNe => ?_⟩
    rcases lt_or_eq_of_le huv with hlt | he
    · exact (hEdge.2 ((one_lt_div hu).mpr hlt)).trans_le hLower
    have hvStrict := hv₁.lt_of_ne (fun h => hNe (Prod.ext (he.trans h) h))
    have hScaleStrict : 1 < (v ^ 5)⁻¹ := (one_lt_inv₀ (pow_pos hv 5)).mpr
      (pow_lt_one₀ hv.le hvStrict (by decide))
    have hPos : 0 < anchorRayleigh d (v / u) := (by norm_num : (0 : ℝ) < 4).trans_le hEdge.1
    have hStrictComparison := mul_lt_mul_of_pos_right hScaleStrict hPos
    rw [one_mul] at hStrictComparison
    exact hEdge.1.trans_lt hStrictComparison

private def extendedAnchorTriangle : Set (ℝ × ℝ) :=
  {z | 0 < z.1 ∧ z.1 ≤ z.2 ∧ z.2 ≤ 1}

private def anchorDomain : Set (ℝ × (ℝ × ℝ)) :=
  {p | 0 < p.2.1 ∧ 0 < p.2.2 ∧ 0 < 2 - p.1 * p.2.1 - p.1 * p.2.2}

private theorem anchorDomain_open : IsOpen anchorDomain := by
  unfold anchorDomain
  exact (isOpen_lt continuous_const continuous_snd.fst).inter
    ((isOpen_lt continuous_const continuous_snd.snd).inter
      (isOpen_lt continuous_const (by fun_prop : Continuous (fun p : ℝ × (ℝ × ℝ) =>
        2 - p.1 * p.2.1 - p.1 * p.2.2))))

private theorem extendedTriangle_mem_anchorDomain {c : ℝ} (hc : c ∈ Icc 0 (1 / 2))
    {z : ℝ × ℝ} (hz : z ∈ extendedAnchorTriangle) : (c, z) ∈ anchorDomain := by
  have hv := hz.1.trans_le hz.2.1
  have hcap : c * z.2 ≤ c := mul_le_of_le_one_right hc.1 hz.2.2
  have hcu := mul_le_mul_of_nonneg_left hz.2.1 hc.1
  exact ⟨hz.1,hv,by linarith [hc.2]⟩

private theorem normalizedAnchor_smoothOn (α : ℝ) :
    ContDiffOn ℝ 2 (fun p : ℝ × (ℝ × ℝ) => normalizeCost α 0 0 p.1 p.2) anchorDomain := by
  rintro ⟨c,z⟩ hz
  obtain ⟨hu, hv, hs⟩ : 0 < z.1 ∧ 0 < z.2 ∧ 0 < 2 - c * z.1 - c * z.2 := hz
  apply ContDiffAt.contDiffWithinAt
  simp only [pureAnchor_normalize, Pi.add_apply, anchorLeading, anchorTrailing, anchorNumeratorAt]
  fun_prop (disch := positivity)

private theorem anchorHessian_continuousAt {α c : ℝ} {z d : ℝ × ℝ}
    (h : (c, z) ∈ anchorDomain) :
    ContinuousAt (fun p : ℝ × ((ℝ × ℝ) × (ℝ × ℝ)) =>
      lineHessian (normalizeCost α 0 0 p.1) p.2.1 p.2.2) (c, z, d) := by
  let f := fun p : ℝ × (ℝ × ℝ) => normalizeCost α 0 0 p.1 p.2
  let shuffle := fun p : ℝ × ((ℝ × ℝ) × (ℝ × ℝ)) => ((p.1, p.2.1), p.2.2)
  have hSmooth := normalizedAnchor_smoothOn α
  have hJoint := directionalHessian_continuousAt
    (p := ((c, z), d)) ((hSmooth (c, z) h).contDiffAt (anchorDomain_open.mem_nhds h))
  have hshuffle : Continuous shuffle := by dsimp [shuffle]; fun_prop
  refine (hJoint.comp (x := (c,z,d)) hshuffle.continuousAt).congr ?_
  have hEvent : ∀ᶠ p : ℝ × ((ℝ × ℝ) × (ℝ × ℝ)) in 𝓝 (c, z, d), (p.1, p.2.1) ∈ anchorDomain :=
    hshuffle.continuousAt.fst (anchorDomain_open.mem_nhds h)
  filter_upwards [hEvent] with p hp
  exact (by simpa [lineHessian, shuffle, f, Prod.smul_mk] using
    (line_second_eq_second_frechet anchorDomain_open hSmooth hp ((0 : ℝ), p.2.2)).symm)

private theorem le_on_extended_anchor_triangle {f g : (ℝ × ℝ) → ℝ} {z : ℝ × ℝ}
    (hz : z ∈ extendedAnchorTriangle) (hf : ContinuousAt f z) (hg : ContinuousAt g z)
    (h : ∀ y ∈ openUnitTriangle, f y ≤ g y) : f z ≤ g z := by
  let q : ℝ × ℝ := (1 / 3, 2 / 3)
  let line := fun t : ℝ => (1 - t) • z + t • q
  have hCont : Continuous line := by dsimp [line]; fun_prop
  have hLim : Tendsto line (𝓝[>] 0) (𝓝 z) := by
    simpa [line] using (hCont.continuousAt (x := (0 : ℝ))).mono_left nhdsWithin_le_nhds
  apply le_of_tendsto_of_tendsto (hf.tendsto.comp hLim) (hg.tendsto.comp hLim)
  have hlt : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)), hlt] with t ht ht₁
  apply h
  change 0 < (1 - t) * z.1 + t * (1 / 3) ∧
    (1 - t) * z.1 + t * (1 / 3) < (1 - t) * z.2 + t * (2 / 3) ∧
    (1 - t) * z.2 + t * (2 / 3) < 1
  have htPos : 0 < t := ht
  have hT := sub_pos.mpr ht₁
  refine ⟨add_pos_of_nonneg_of_pos (mul_nonneg hT.le hz.1.le) (by positivity), ?_, ?_⟩
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hz.2.1 hT.le)
      (mul_lt_mul_of_pos_left (by norm_num) ht)
  · linarith only [mul_le_mul_of_nonneg_left hz.2.2 hT.le, htPos]

private theorem anchorCost_hessian_floor_extended {α c : ℝ} (hα : 0 < α) (hc : c ∈ Icc 0 (1 / 2))
    {z : ℝ × ℝ} (hz : z ∈ extendedAnchorTriangle) (d : ℝ × ℝ) :
    (3 * α / (4 * z.1 ^ 2 * z.2)) * euclideanSquare d ≤ lineHessian (normalizeCost α 0 0 c) z d := by
  have hu := hz.1
  have hv := hu.trans_le hz.2.1
  have hFloor : ContinuousAt (fun z : ℝ × ℝ =>
      (3 * α / (4 * z.1 ^ 2 * z.2)) * euclideanSquare d) z := by
    fun_prop (disch := positivity)
  have hMap : ContinuousAt (fun y : ℝ × ℝ => (c, y, d)) z := by fun_prop
  have hHessian : ContinuousAt (fun y => lineHessian (normalizeCost α 0 0 c) y d) z := by
    change ContinuousAt ((fun p : ℝ × ((ℝ × ℝ) × (ℝ × ℝ)) =>
      lineHessian (normalizeCost α 0 0 p.1) p.2.1 p.2.2) ∘ (fun y : ℝ × ℝ => (c, y, d))) z
    exact (anchorHessian_continuousAt (α := α) (d := d)
      (extendedTriangle_mem_anchorDomain hc hz)).comp (x := z) hMap
  have hc' : c ∈ Icc 0 1 := ⟨hc.1,hc.2.trans (by norm_num)⟩
  exact le_on_extended_anchor_triangle hz hFloor hHessian
    (fun _ hy => anchorCost_hessian_floor_open hα hc' hy d)

private def unitDirections : Set (ℝ × ℝ) := {d | euclideanSquare d = 1}

private def extendedDirections : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
  {p | p.1 ∈ extendedAnchorTriangle ∧ p.2 ∈ unitDirections}

private def anchorCompactDirections (δ : ℝ) : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
  {p | δ ≤ p.1.1 ∧ p.1.1 ≤ p.1.2 ∧ p.1.2 ≤ 1 ∧ p.2 ∈ unitDirections}

private theorem anchorCompactDirections_subset {δ : ℝ} (hδ : 0 < δ) :
    anchorCompactDirections δ ⊆ extendedDirections := by
  rintro p ⟨hu, huv, hv, hd⟩
  exact ⟨⟨hδ.trans_le hu, huv, hv⟩, hd⟩

private theorem anchorCompactDirections_compact {δ : ℝ} (hδ : 0 < δ) :
    IsCompact (anchorCompactDirections δ) := by
  let X := (ℝ × ℝ) × (ℝ × ℝ)
  have hClosed : IsClosed (anchorCompactDirections δ) :=
    (isClosed_le continuous_const (by fun_prop : Continuous (fun p : X => p.1.1))).inter
      ((isClosed_le (by fun_prop : Continuous (fun p : X => p.1.1))
        (by fun_prop : Continuous (fun p : X => p.1.2))).inter
        ((isClosed_le (by fun_prop : Continuous (fun p : X => p.1.2)) continuous_const).inter
          (isClosed_eq (by fun_prop : Continuous (fun p : X => p.2.1 ^ 2 + p.2.2 ^ 2))
            continuous_const)))
  let box : Set X := (Icc 0 1 ×ˢ Icc 0 1) ×ˢ (Icc (-1) 1 ×ˢ Icc (-1) 1)
  have hBox : IsCompact box := (isCompact_Icc.prod isCompact_Icc).prod
    (isCompact_Icc.prod isCompact_Icc)
  apply hBox.of_isClosed_subset hClosed
  intro p hp
  obtain ⟨⟨hu, huv, hv⟩, hd⟩ := anchorCompactDirections_subset hδ hp
  change p.2.1 ^ 2 + p.2.2 ^ 2 = 1 at hd
  exact ⟨⟨⟨hu.le, huv.trans hv⟩, ⟨hu.le.trans huv, hv⟩⟩,
    ⟨abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg p.2.2]) zero_le_one,
      abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg p.2.1]) zero_le_one⟩⟩

private def anchorHessian (α c : ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  lineHessian (normalizeCost α 0 0 c) p.1 p.2

private theorem anchorHessian_joint {α : ℝ} :
    ContinuousOn (fun p : ℝ × ((ℝ × ℝ) × (ℝ × ℝ)) => anchorHessian α p.1 p.2)
      (Icc 0 (1 / 2) ×ˢ extendedDirections) := by
  intro p hp
  exact (anchorHessian_continuousAt
    (extendedTriangle_mem_anchorDomain hp.1 hp.2.1)).continuousWithinAt

private theorem anchorHessian_localization {α : ℝ} (hα : 0 < α) :
    ∃ δ > 0, (anchorCompactDirections δ).Nonempty ∧
      ∀ c ∈ Icc (0 : ℝ) (1 / 2),
        IsLeast (anchorHessian α c '' extendedDirections)
          (sInf (anchorHessian α c '' anchorCompactDirections δ)) := by
  let p₀ : (ℝ × ℝ) × (ℝ × ℝ) := ((1, 1), (1, 0))
  have hp₀ : p₀ ∈ anchorCompactDirections 1 := by
    change (1 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 ∧ (1 : ℝ)^2 + 0^2 = 1
    norm_num
  have hp₀E := anchorCompactDirections_subset zero_lt_one hp₀
  have hTrial : ContinuousOn (fun c => anchorHessian α c p₀) (Icc 0 (1 / 2)) := by
    intro c hc
    have hMap : ContinuousAt (fun r : ℝ => (r, p₀)) c := by fun_prop
    exact ((anchorHessian_continuousAt (α := α) (d := p₀.2)
      (extendedTriangle_mem_anchorDomain hc hp₀E.1)).comp (x := c) hMap).continuousWithinAt
  obtain ⟨c₀, hc₀, hUpper⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (show (0 : ℝ) ≤ 1 / 2 by norm_num)) hTrial
  let A := max 1 (anchorHessian α c₀ p₀)
  have hA : 0 < A := zero_lt_one.trans_le (le_max_left ..)
  let δ := min 1 (3 * α / (4 * A))
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  have hpδ : p₀ ∈ anchorCompactDirections δ :=
    ⟨(min_le_left ..).trans hp₀.1, hp₀.2⟩
  refine ⟨δ, hδ, ⟨p₀, hpδ⟩, ?_⟩
  intro c hc
  have hCont : ContinuousOn (anchorHessian α c) (anchorCompactDirections δ) := by
    intro p hp
    have hMap : ContinuousAt (fun q => (c, q)) p := by fun_prop
    exact ((anchorHessian_continuousAt (α := α) (d := p.2)
      (extendedTriangle_mem_anchorDomain hc
        (anchorCompactDirections_subset hδ hp).1)).comp (x := p) hMap).continuousWithinAt
  obtain ⟨p, hp, hVal, hMin⟩ := (anchorCompactDirections_compact hδ).exists_sInf_image_eq_and_le
    ⟨p₀, hpδ⟩ hCont
  rw [hVal]
  refine ⟨⟨p, anchorCompactDirections_subset hδ hp, rfl⟩, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  by_cases hqδ : δ ≤ q.1.1
  · exact hMin q ⟨hqδ, hq.1.2.1, hq.1.2.2, hq.2⟩
  have hBound : anchorHessian α c p ≤ A :=
    (hMin p₀ hpδ).trans ((hUpper hc).trans (le_max_right ..))
  have huPos : 0 < q.1.1 := hq.1.1
  have hvPos := huPos.trans_le hq.1.2.1
  have huCap := hq.1.2.1.trans hq.1.2.2
  have hprod : q.1.1 ^ 2 * q.1.2 ≤ δ := by
    calc
      _ ≤ q.1.1 ^ 2 := mul_le_of_le_one_right (sq_nonneg _) hq.1.2.2
      _ ≤ q.1.1 := by nlinarith [mul_nonneg hq.1.1.le (sub_nonneg.mpr huCap)]
      _ ≤ δ := le_of_not_ge hqδ
  have hFloor := anchorCost_hessian_floor_extended hα hc hq.1 q.2
  have hUnit : euclideanSquare q.2 = 1 := hq.2
  rw [hUnit, mul_one] at hFloor
  have hCut : A ≤ 3 * α / (4 * q.1.1 ^ 2 * q.1.2) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have hδA : δ * (4 * A) ≤ 3 * α := (le_div_iff₀ (show 0 < 4 * A by positivity)).mp
      (min_le_right 1 (3 * α / (4 * A)))
    calc
      A * (4 * q.1.1 ^ 2 * q.1.2) = (q.1.1 ^ 2 * q.1.2) * (4 * A) := by ring
      _ ≤ δ * (4 * A) := mul_le_mul_of_nonneg_right hprod (by positivity)
      _ ≤ 3 * α := hδA
  exact hBound.trans (hCut.trans hFloor)

private def optimalAnchorHessian (α c : ℝ) : ℝ :=
  sInf (anchorHessian α c '' extendedDirections)

private theorem optimalAnchorHessian_isLeast {α c : ℝ} (hα : 0 < α) (hc : c ∈ Icc 0 (1 / 2)) :
    IsLeast (anchorHessian α c '' extendedDirections) (optimalAnchorHessian α c) := by
  obtain ⟨_, _, _, h⟩ := anchorHessian_localization hα
  have hMin := h c hc
  rw [optimalAnchorHessian, hMin.csInf_eq]
  exact hMin

private theorem optimalAnchorHessian_tendsto {α : ℝ} (hα : 0 < α) :
    Tendsto (optimalAnchorHessian α) (𝓝[>] 0) (𝓝 (optimalAnchorHessian α 0)) := by
  obtain ⟨δ, hδ, _, hLoc⟩ := anchorHessian_localization hα
  have hCont : ContinuousOn
      (fun p : ℝ × ((ℝ × ℝ) × (ℝ × ℝ)) => anchorHessian α p.1 p.2)
      (Icc 0 (1 / 2) ×ˢ anchorCompactDirections δ) :=
    anchorHessian_joint.mono (prod_mono_right (anchorCompactDirections_subset hδ))
  have hLocEq (c : ℝ) (hc : c ∈ Icc 0 (1 / 2)) :
      optimalAnchorHessian α c = sInf (anchorHessian α c '' anchorCompactDirections δ) :=
    (hLoc c hc).csInf_eq
  have hNear : ∀ᶠ c : ℝ in 𝓝[>] 0, c ∈ Icc 0 (1 / 2) := by
    have hUpper : ∀ᶠ c : ℝ in 𝓝[>] 0, c ≤ 1 / 2 :=
      nhdsWithin_le_nhds (Iic_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)), hUpper] with c hc hc₁
    exact ⟨hc.le, hc₁⟩
  let clip := Set.projIcc (0 : ℝ) (1 / 2) (by norm_num)
  let hessian (c : ℝ) (p : anchorCompactDirections δ) := anchorHessian α (clip c) p
  have hFamily : Continuous (Function.uncurry hessian) := by
    let lift : (ℝ × anchorCompactDirections δ) → ℝ × ((ℝ × ℝ) × (ℝ × ℝ)) :=
      fun p => (clip p.1, p.2)
    have hLift : Continuous lift := by
      dsimp [lift, clip]
      fun_prop
    have hRange : ∀ p, lift p ∈ Icc 0 (1 / 2) ×ˢ anchorCompactDirections δ :=
      fun p => ⟨(clip p.1).property, p.2.property⟩
    change Continuous ((fun p : ℝ × ((ℝ × ℝ) × (ℝ × ℝ)) => anchorHessian α p.1 p.2) ∘ lift)
    exact hCont.comp_continuous hLift hRange
  let _ : CompactSpace (anchorCompactDirections δ) :=
    isCompact_iff_compactSpace.mp (anchorCompactDirections_compact hδ)
  have hMinimum := isCompact_univ.continuous_sInf (f := hessian) hFamily
  have hImage {c : ℝ} (hc : c ∈ Icc 0 (1 / 2)) :
      hessian c '' univ = anchorHessian α c '' anchorCompactDirections δ := by
    ext m
    constructor
    · rintro ⟨p, -, rfl⟩
      exact ⟨p, p.property, by simp [hessian, clip, projIcc_of_mem _ hc]⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p, hp⟩, mem_univ _, by simp [hessian, clip, projIcc_of_mem _ hc]⟩
  have hAgree {c : ℝ} (hc : c ∈ Icc 0 (1 / 2)) :
      sInf (hessian c '' univ) = optimalAnchorHessian α c := by
    rw [hImage hc, hLocEq c hc]
  rw [← hAgree ⟨le_rfl, by norm_num⟩]
  exact ((hMinimum.tendsto 0).mono_left nhdsWithin_le_nhds).congr'
    (hNear.mono fun _ hc => hAgree hc)

private theorem limitingAnchor_scale (α : ℝ) (z d : ℝ × ℝ) :
    lineHessian (limitingCost α 0 0) z d = α * lineHessian (limitingCost 1 0 0) z d := by
  have hCost (y : ℝ × ℝ) : limitingCost α 0 0 y = α * limitingCost 1 0 0 y := by
    simp [limitingCost]
  unfold lineHessian
  simp_rw [hCost]
  exact iteratedDeriv_const_mul_field α _

private theorem normalizeAnchor_zero (α : ℝ) : normalizeCost α 0 0 0 = limitingCost α 0 0 := by
  funext z
  norm_num only [normalizeCost, limitingCost, zero_mul, sub_zero, zero_div, add_zero,
    one_pow, one_mul]
  rw [show 2 * z.1 ^ 2 * z.2 * 2 = 4 * (z.1 ^ 2 * z.2) by ring,
      show 2 * z.1 * z.2 ^ 2 * 2 = 4 * (z.1 * z.2 ^ 2) by ring]
  have cancel (x : ℝ) : 4 / (4 * x) = 1 / x := by
    simpa only [mul_one] using (mul_div_mul_left (1 : ℝ) x (by norm_num : (4 : ℝ) ≠ 0))
  rw [cancel, cancel]

private theorem optimalAnchorHessian_zero {α : ℝ} (hα : 0 < α) :
    optimalAnchorHessian α 0 = 4 * α := by
  obtain ⟨hAttained, hLower⟩ := anchor_limiting_hessian_min
  obtain ⟨d, hd, hEq⟩ := hAttained
  have hCorner : ((1, 1), d) ∈ extendedDirections :=
    ⟨by norm_num [extendedAnchorTriangle], hd⟩
  have hMin : IsLeast (anchorHessian α 0 '' extendedDirections) (4 * α) := by
    refine ⟨⟨((1, 1), d), hCorner, ?_⟩, ?_⟩
    · simp [anchorHessian, normalizeAnchor_zero, limitingAnchor_scale, hEq, mul_comm]
    · rintro _ ⟨p, hp, rfl⟩
      rw [anchorHessian, normalizeAnchor_zero, limitingAnchor_scale, mul_comm 4 α]
      exact mul_le_mul_of_nonneg_left
        (hLower p.1 p.2 hp.1.1 hp.1.2.1 hp.1.2.2 hp.2).1 hα.le
  exact hMin.csInf_eq

private def optimalPhysicalModulus (α c : ℝ) : ℝ :=
  sSup {m | ConvexOn ℝ (depthTriangle c)
    (fun z => transformedCost α 0 0 z - m / 2 * euclideanSquare z)}

private theorem optimalPhysicalModulus_mul_pureAnchor {α c : ℝ}
    (hα : 0 < α) (hc : c ∈ Ioc 0 (1 / 2)) :
    c ^ 5 * optimalPhysicalModulus α c = optimalAnchorHessian α c := by
  let m := optimalAnchorHessian α c
  have hc' : c ∈ Icc 0 (1 / 2) := ⟨hc.1.le, hc.2⟩
  have hCap : c ∈ Ioc 0 1 := ⟨hc.1, hc.2.trans (by norm_num)⟩
  have hPow : 0 < c ^ 5 := pow_pos hc.1 _
  have hMin := optimalAnchorHessian_isLeast hα hc'
  have hm := normalized_convex_of_hessian_lower (α := α) (β := 0) (γ := 0)
    ⟨hCap.1.le, hCap.2⟩ (m := m) (by
      intro p hp
      exact hMin.2 ⟨p, ⟨⟨hp.1.1, hp.1.2.1.le, hp.1.2.2⟩, hp.2⟩, rfl⟩)
  have hNorm : c ^ 5 * (m / c ^ 5) = m := by field_simp [hc.1.ne']
  have hMax : IsGreatest {k | ConvexOn ℝ (depthTriangle c)
      (fun z => transformedCost α 0 0 z - k / 2 * euclideanSquare z)} (m / c ^ 5) := by
    constructor
    · apply (normalize_modulus_iff hCap).mpr
      rwa [hNorm]
    · intro k hk
      have hBound := hessian_lower_of_normalized_convex ⟨hCap.1.le, hCap.2⟩
        ((normalize_modulus_iff hCap).mp hk)
      obtain ⟨p, hp, hpEq⟩ := hMin.1
      have hp' : c ^ 5 * k ≤ anchorHessian α c p := by
        have hCont : ContinuousAt (fun z => lineHessian (normalizeCost α 0 0 c) z p.2) p.1 :=
          show ContinuousAt ((fun q : ℝ × ((ℝ × ℝ) × (ℝ × ℝ)) =>
            anchorHessian α q.1 q.2) ∘ (fun z : ℝ × ℝ => (c, z, p.2))) p.1 from
              (anchorHessian_continuousAt (α := α) (d := p.2)
                (extendedTriangle_mem_anchorDomain hc' hp.1)).comp (x := p.1) (by fun_prop)
        apply le_on_extended_anchor_triangle hp.1 continuousAt_const hCont
        intro z hz
        exact hBound (z, p.2) ⟨⟨hz.1, hz.2.1, hz.2.2.le⟩, hp.2⟩
      change anchorHessian α c p = m at hpEq
      rw [hpEq] at hp'
      exact (le_div_iff₀ hPow).mpr (by simpa [mul_comm] using hp')
  rw [optimalPhysicalModulus, hMax.csSup_eq]
  exact hNorm

/-- The sharp small-cap curvature coefficient when only the anchor weight is positive. -/
theorem pure_anchor_curvature_limit :
    let readCost := fun input : ℝ × (ℝ × ℝ) => transformedCost input.1 0 0 input.2
    ∀ {α : ℝ}, 0 < α →
    let L := 4 * α
    (Tendsto (fun c : ℝ => c ^ 5 * sSup {m | ConvexOn ℝ (depthTriangle c)
      (fun z => readCost (α, z) - m / 2 * (z.1 ^ 2 + z.2 ^ 2))}) (𝓝[>] 0) (𝓝 L)) ∧
    (∃ d : ℝ × ℝ, d.1 ^ 2 + d.2 ^ 2 = 1 ∧ lineHessian (limitingCost α 0 0) (1, 1) d = L) ∧
    (∀ (z d : ℝ × ℝ), 0 < z.1 → z.1 ≤ z.2 → z.2 ≤ 1 → d.1 ^ 2 + d.2 ^ 2 = 1 →
      L ≤ lineHessian (limitingCost α 0 0) z d) ∧
    ∀ (z d : ℝ × ℝ), 0 < z.1 → z.1 ≤ z.2 → z.2 ≤ 1 → d.1 ^ 2 + d.2 ^ 2 = 1 →
      z ≠ (1, 1) → L < lineHessian (limitingCost α 0 0) z d := by
  intro readCost α hα L
  obtain ⟨⟨d, hd, hEq⟩, hLower⟩ := anchor_limiting_hessian_min
  refine ⟨?_, ⟨d, hd, ?_⟩, ?_, ?_⟩
  · change Tendsto (fun c => c ^ 5 * optimalPhysicalModulus α c) (𝓝[>] 0) (𝓝 (4 * α))
    rw [← optimalAnchorHessian_zero hα]
    refine (optimalAnchorHessian_tendsto hα).congr' ?_
    have hUpper : ∀ᶠ c : ℝ in 𝓝[>] 0, c ≤ 1 / 2 :=
      nhdsWithin_le_nhds (Iic_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)), hUpper] with c hc hc₁
    exact (optimalPhysicalModulus_mul_pureAnchor hα ⟨hc, hc₁⟩).symm
  · simp [L, limitingAnchor_scale, hEq, mul_comm]
  · intro z d' hu huv hv hd'
    dsimp [L]
    rw [limitingAnchor_scale, mul_comm 4 α]
    exact mul_le_mul_of_nonneg_left (hLower z d' hu huv hv hd').1 hα.le
  · intro z d' hu huv hv hd' hz
    dsimp [L]
    rw [limitingAnchor_scale, mul_comm 4 α]
    exact mul_lt_mul_of_pos_left ((hLower z d' hu huv hv hd').2 hz) hα

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.PureAnchorCurvatureLimit
