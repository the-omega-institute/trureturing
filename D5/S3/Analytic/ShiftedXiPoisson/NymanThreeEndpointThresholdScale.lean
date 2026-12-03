/- GID: D5/S3/Analytic/ShiftedXiPoisson/NymanThreeEndpointThresholdScale
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/NymanThreeEndpointThresholdScale
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.MeasureTheory.Integral.DominatedConvergence]
   utility: none
   digest: Determine the derivative threshold scale for three upper depths approaching one. -/

import D5.S3.Analytic.ShiftedXiPoisson.NymanEarlyThresholdSign
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The positive resolvent integral retains the distances between the upper nodes
after scaling the spectral variable by the square root of their depth gaps. -/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

namespace D5.S3.Analytic.ShiftedXiPoisson.NymanThreeEndpointThresholdScale

open NymanPrescribedUpperBlock (residual residual_smooth residual_odd_bound)
open NymanEarlyThresholdSign
  (even_residual_derivative poleProduct poleFactor integralPart blockKernel blockWeight)

private theorem inverse_quadratic_eq (a : ℝ) (ha : 0 < a) (v : ℝ) :
    (v^2 + a^2)⁻¹ = (a⁻¹)^2 * (1 + (a⁻¹ * v)^2)⁻¹ := by
  have hsum : 0 < v^2 + a^2 := by positivity
  have hscaled : 0 < 1 + (a⁻¹ * v)^2 := by positivity
  field_simp [ha.ne', hsum.ne', hscaled.ne']
  ring

private theorem inverse_quadratic_integrable (a : ℝ) (ha : 0 < a) :
    Integrable (fun v : ℝ => (v^2 + a^2)⁻¹) := by
  simp_rw [inverse_quadratic_eq a ha]
  exact (integrable_inv_one_add_mul_sq (inv_pos.mpr ha).ne').const_mul _

private theorem inverse_quadratic_integral (a : ℝ) (ha : 0 < a) :
    (∫ v : ℝ in Ioi 0, (v^2 + a^2)⁻¹) = Real.pi / (2*a) := by
  simp_rw [inverse_quadratic_eq a ha]
  rw [integral_const_mul, integral_comp_mul_left_Ioi (fun x : ℝ => (1 + x^2)⁻¹) 0 (inv_pos.mpr ha)]
  simp only [mul_zero, inv_inv, smul_eq_mul, integral_Ioi_inv_one_add_sq,
    Real.arctan_zero, sub_zero]
  field_simp [ha.ne']

private theorem shape_integral (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    (∫ v : ℝ in Ioi 0, ((v^2+a^2)*(v^2+b^2))⁻¹) =
      Real.pi / (2*a*b*(a+b)) := by
  have hb := ha.trans hab
  have hab' : 0 < b^2-a^2 := by
    nlinarith [mul_pos (sub_pos.mpr hab) (show 0 < b+a by positivity)]
  have h (v : ℝ) : ((v^2+a^2)*(v^2+b^2))⁻¹ =
      (b^2-a^2)⁻¹ * ((v^2+a^2)⁻¹ - (v^2+b^2)⁻¹) := by
    have hs₁ : 0 < v^2+a^2 := by positivity
    have hs₂ : 0 < v^2+b^2 := by positivity
    field_simp [hab'.ne', hs₁.ne', hs₂.ne']
    ring
  simp_rw [h]
  rw [integral_const_mul,
    integral_sub (inverse_quadratic_integrable a ha).integrableOn
      (inverse_quadratic_integrable b hb).integrableOn,
    inverse_quadratic_integral a ha, inverse_quadratic_integral b hb]
  have hsum : 0 < a+b := by positivity
  field_simp [ha.ne', hb.ne', hsum.ne', hab'.ne']
  ring

private def scaledKernel (a b : ℝ) (k : ℕ) (p : ℝ × ℝ) (v : ℝ) : ℝ :=
  (v^2+a^2)⁻¹ * (v^2+b^2)⁻¹ * ((1+(p.1*v)^2)⁻¹)^2 *
    ((1+(p.1*v)^2-p.2)⁻¹)^(k+1)

private theorem three_node_rescaled_integral_tendsto (a b : ℝ) (ha : 0 < a) (hab : a < b) (k : ℕ)
    (x : ℝ) (hx : x < 1/2) :
    Tendsto (fun p => ∫ v in Ioi 0, scaledKernel a b k p v)
      (𝓝 ((0,x) : ℝ × ℝ)) (𝓝 (((1-x)⁻¹)^(k+1) * (Real.pi / (2*a*b*(a+b))))) := by
  have hb := ha.trans hab
  rw [← shape_integral a b ha hab, ← integral_const_mul]
  refine tendsto_integral_filter_of_dominated_convergence
    (F := scaledKernel a b k) (fun v : ℝ => ((b^2)⁻¹ * 2^(k+1)) * (v^2+a^2)⁻¹)
    ?_ ?_ ((inverse_quadratic_integrable a ha).const_mul _).integrableOn ?_
  · exact Eventually.of_forall fun p => (show Measurable (scaledKernel a b k p) by
      unfold scaledKernel
      fun_prop).aestronglyMeasurable
  · have hz : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,x), p.2 ∈ Iio (1/2 : ℝ) :=
      (continuous_snd.continuousAt (x := ((0,x) : ℝ × ℝ))).tendsto (Iio_mem_nhds hx)
    filter_upwards [hz] with p hp
    exact ae_of_all _ (fun v => by
      have hp' : p.2 < 1/2 := hp
      have hvpos : 0 < 1+(p.1*v)^2-p.2 := by linarith [sq_nonneg (p.1*v)]
      have hbnd : (v^2+b^2)⁻¹ ≤ (b^2)⁻¹ :=
        inv_anti₀ (by positivity) (by linarith [sq_nonneg v])
      have hfac : ((1+(p.1*v)^2)⁻¹)^2 ≤ 1 := by
        have hbase : (1+(p.1*v)^2)⁻¹ ≤ 1 := by
          simpa only [inv_one] using inv_anti₀ (by norm_num : (0 : ℝ) < 1)
            (by linarith [sq_nonneg (p.1*v)] : (1 : ℝ) ≤ 1+(p.1*v)^2)
        simpa only [one_pow] using pow_le_pow_left₀ (by positivity) hbase 2
      have hlast : ((1+(p.1*v)^2-p.2)⁻¹)^(k+1) ≤ 2^(k+1) := by
        have hbase : (1+(p.1*v)^2-p.2)⁻¹ ≤ 2 := by
          have hbound : (1/2 : ℝ) ≤ 1+(p.1*v)^2-p.2 := by
            linarith [sq_nonneg (p.1*v)]
          simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1/2) hbound
        exact pow_le_pow_left₀ (by positivity) hbase _
      unfold scaledKernel
      rw [Real.norm_of_nonneg (by positivity)]
      calc
        _ ≤ ((v^2+a^2)⁻¹ * (b^2)⁻¹ * 1) * 2^(k+1) := by gcongr
        _ = _ := by ring)
  · exact ae_of_all _ (fun v => by
      have h1 : ContinuousAt (fun p : ℝ × ℝ => 1+(p.1*v)^2) (0,x) := by fun_prop
      have h2 : ContinuousAt (fun p : ℝ × ℝ => 1+(p.1*v)^2-p.2) (0,x) := by fun_prop
      have hc : ContinuousAt (fun _ : ℝ × ℝ => (v^2+a^2)⁻¹ * (v^2+b^2)⁻¹) (0,x) :=
        continuousAt_const
      have hne : 1 + (0*v)^2 - x ≠ 0 := by simpa using (show 1-x ≠ 0 by linarith)
      have ht := ((hc.mul ((h1.inv₀ (by norm_num)).pow 2)).mul
        ((h2.inv₀ hne).pow (k+1))).tendsto
      change Tendsto (fun p => scaledKernel a b k p v) _ (𝓝 (scaledKernel a b k (0,x) v)) at ht
      simpa only [scaledKernel, zero_mul, mul_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
        add_zero, inv_one, one_pow, mul_one, mul_inv, mul_comm] using ht)

private def clusterSpectralKernel (a b : ℝ) (k : ℕ) (e z u : ℝ) : ℝ :=
  (u^2 / (1+u^2)^2) * (u^2)⁻¹ * (u^2+e^2*a^2)⁻¹ * (u^2+e^2*b^2)⁻¹ *
    ((1+u^2-z)⁻¹)^(k+1)

private theorem three_node_cluster_rescale (a b : ℝ) (k : ℕ) {e z : ℝ} (he : 0 < e) :
    e^3 * (∫ u in Ioi 0, clusterSpectralKernel a b k e z u) =
      ∫ v in Ioi 0, scaledKernel a b k (e,z) v := by
  have hc := integral_comp_mul_left_Ioi' (clusterSpectralKernel a b k e z) 0 he
  simp only [smul_eq_mul, mul_zero] at hc
  rw [← hc, ← mul_assoc, ← pow_succ, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro v hv
  have hv' : 0 < v := hv
  have heV : (e*v)^2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero he.ne' hv'.ne')
  dsimp [clusterSpectralKernel, scaledKernel]
  have hcancel : (e*v)^2 / (1+(e*v)^2)^2 * ((e*v)^2)⁻¹ =
      ((1+(e*v)^2)⁻¹)^2 := by
    rw [inv_pow, div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ heV, one_mul]
  rw [hcancel, show (e*v)^2+e^2*a^2 = e^2*(v^2+a^2) by ring,
    show (e*v)^2+e^2*b^2 = e^2*(v^2+b^2) by ring, mul_inv, mul_inv]
  have hfac : e^4*((e^2)⁻¹)^2 = 1 := by
    field_simp [he.ne']
  calc
    _ = e^4*((e^2)⁻¹)^2 * ((v^2+a^2)⁻¹ * (v^2+b^2)⁻¹ *
        ((1+(e*v)^2)⁻¹)^2 * ((1+(e*v)^2-z)⁻¹)^(k+1)) := by ring
    _ = _ := by rw [hfac, one_mul]

private def clusterDepth (a e : ℝ) : ℝ := 1-e^2*a^2

private def cluster (a b e : ℝ) : Finset ℝ := {1, clusterDepth a e, clusterDepth b e}

private theorem cluster_depth_order {a b e : ℝ} (ha : 0 < a) (hab : a < b) (he : 0 < e) :
    clusterDepth b e < clusterDepth a e ∧ clusterDepth a e < 1 := by
  have hb := ha.trans hab
  have hs : a^2 < b^2 := by
    nlinarith [mul_pos (sub_pos.mpr hab) (show 0 < b+a by positivity)]
  have hh := mul_lt_mul_of_pos_left hs (sq_pos_of_pos he)
  unfold clusterDepth
  exact ⟨by linarith, by linarith [mul_pos (sq_pos_of_pos he) (sq_pos_of_pos ha)]⟩

private theorem cluster_distinct {a b e : ℝ} (ha : 0 < a) (hab : a < b) (he : 0 < e) :
    (1 : ℝ) ∉ ({clusterDepth a e, clusterDepth b e} : Finset ℝ) ∧
    clusterDepth a e ∉ ({clusterDepth b e} : Finset ℝ) := by
  obtain ⟨hba, ha1⟩ := cluster_depth_order ha hab he
  exact ⟨by simp [ha1.ne', (hba.trans ha1).ne'], by simp [hba.ne']⟩

private theorem cluster_card {a b e : ℝ} (ha : 0 < a) (hab : a < b) (he : 0 < e) :
    (cluster a b e).card = 3 := by
  obtain ⟨h1, h2⟩ := cluster_distinct ha hab he
  rw [cluster, Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
    Finset.card_singleton]

private theorem cluster_kernel_eq {a b e : ℝ} (ha : 0 < a) (hab : a < b) (he : 0 < e)
    (k : ℕ) (z u : ℝ) :
    blockKernel (cluster a b e) k z u = clusterSpectralKernel a b k e z u := by
  obtain ⟨h1, h2⟩ := cluster_distinct ha hab he
  unfold blockKernel blockWeight cluster
  rw [Finset.prod_insert h1, Finset.prod_insert h2, Finset.prod_singleton]
  rw [show 1+u^2-1 = u^2 by ring]
  unfold clusterDepth clusterSpectralKernel
  rw [show 1+u^2-(1-e^2*a^2) = u^2+e^2*a^2 by ring,
    show 1+u^2-(1-e^2*b^2) = u^2+e^2*b^2 by ring]
  ring

private theorem cluster_integral_eq {a b e : ℝ} (ha : 0 < a) (hab : a < b) (he : 0 < e)
    (k : ℕ) (z : ℝ) :
    e^3 * integralPart (cluster a b e) k z =
      (4 / Real.pi) * ∫ v in Ioi 0, scaledKernel a b k (e,z) v := by
  unfold integralPart
  rw [mul_left_comm]
  simp_rw [cluster_kernel_eq ha hab he]
  rw [three_node_cluster_rescale _ _ _ he]

private def scaledPole (a b : ℝ) (k : ℕ) (p : ℝ × ℝ) : ℝ :=
  (clusterDepth a p.1)⁻¹ * (clusterDepth b p.1)⁻¹ *
    (4*((k : ℝ)+1) + (2 + 4*(clusterDepth a p.1)⁻¹ + 4*(clusterDepth b p.1)⁻¹)*p.2)

private theorem cluster_pole_eq {a b e : ℝ} (ha : 0 < a) (hab : a < b) (he : 0 < e)
    (k : ℕ) {z : ℝ} (hz : 0 < z) :
    z^(k+2) * (poleProduct (cluster a b e) k z * poleFactor (cluster a b e) k z) =
      scaledPole a b k (e,z) := by
  have hcross : z^(k+1) * (z⁻¹)^(k+1) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hz.ne', one_pow]
  obtain ⟨h1, h2⟩ := cluster_distinct ha hab he
  unfold poleProduct poleFactor cluster
  rw [Finset.prod_insert h1, Finset.prod_insert h2, Finset.prod_singleton,
    Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
  simp only [inv_one, one_mul]
  dsimp [scaledPole]
  rw [show k+2 = (k+1)+1 by omega, pow_succ]
  calc
    _ = z^(k+1) * (z⁻¹)^(k+1) *
      ((clusterDepth a e)⁻¹ * (clusterDepth b e)⁻¹ *
        (4*((k : ℝ)+1) * (z*z⁻¹) +
          (2 + 4*(clusterDepth a e)⁻¹ + 4*(clusterDepth b e)⁻¹)*z)) := by ring
    _ = _ := by rw [hcross, mul_inv_cancel₀ hz.ne', one_mul, mul_one]

private def scaledIntegral (a b : ℝ) (k : ℕ) (p : ℝ × ℝ) : ℝ :=
  (4 / Real.pi) * ∫ v in Ioi 0, scaledKernel a b k p v

private def derivative (a b : ℝ) (k : ℕ) (e z : ℝ) : ℝ :=
  iteratedDeriv k (residual (cluster a b e)) z

private theorem cluster_nodes {a b e z : ℝ} (ha : 0 < a) (hab : a < b)
    (he : 0 < e) (hz : z < clusterDepth b e) :
    ∀ u ∈ cluster a b e, z < u ∧ u ≤ 1 := by
  obtain ⟨hba, ha1⟩ := cluster_depth_order ha hab he
  intro u hu
  rcases Finset.mem_insert.mp hu with rfl | hu
  · exact ⟨hz.trans (hba.trans ha1), le_rfl⟩
  rcases Finset.mem_insert.mp hu with rfl | hu
  · exact ⟨hz.trans hba, ha1.le⟩
  rw [Finset.mem_singleton.mp hu]
  exact ⟨hz, (hba.trans ha1).le⟩

private theorem scaled_balance {a b e z : ℝ} (ha : 0 < a) (hab : a < b)
    (he : 0 < e) (k : ℕ) (hk : Odd k) (hz : z ∈ Ioo 0 (clusterDepth b e)) :
    e^3 * z^(k+2) * derivative a b k e z =
      (k.factorial : ℝ) * (e^3 * scaledPole a b k (e,z) -
        z^(k+2) * scaledIntegral a b k (e,z)) := by
  obtain ⟨hba, ha1⟩ := cluster_depth_order ha hab he
  have hEven : Even ((cluster a b e).card + k) := by
    rw [cluster_card ha hab he]
    obtain ⟨r, hr⟩ := hk
    exact ⟨r+2, by omega⟩
  unfold derivative
  rw [even_residual_derivative (cluster a b e) k ⟨hz.1, hz.2.trans (hba.trans ha1)⟩
    (cluster_nodes ha hab he hz.2) hEven]
  calc
    _ = (k.factorial : ℝ) *
      (e^3 * (z^(k+2) * (poleProduct (cluster a b e) k z * poleFactor (cluster a b e) k z)) -
        z^(k+2) * (e^3 * integralPart (cluster a b e) k z)) := by ring
    _ = _ := by rw [cluster_pole_eq ha hab he k hz.1, cluster_integral_eq ha hab he]; rfl

private theorem continuousAt_scaledPole (a b : ℝ) (k : ℕ) (x : ℝ) :
    ContinuousAt (scaledPole a b k) (0,x) := by
  unfold scaledPole clusterDepth
  fun_prop (disch := norm_num)

private theorem tendsto_scaledIntegral (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (k : ℕ) (x : ℝ) (hx : x < 1/2) :
    Tendsto (scaledIntegral a b k) (𝓝 (0,x))
      (𝓝 (((1-x)⁻¹)^(k+1) * (2/(a*b*(a+b))))) := by
  have h := (three_node_rescaled_integral_tendsto a b ha hab k x hx).const_mul (4/Real.pi)
  have hb := ha.trans hab
  have hs := add_pos ha hb
  have hEq : (4 / Real.pi) * (((1-x)⁻¹)^(k+1) * (Real.pi / (2*a*b*(a+b)))) =
      ((1-x)⁻¹)^(k+1) * (2/(a*b*(a+b))) := by
    field_simp [Real.pi_ne_zero, ha.ne', hb.ne', hs.ne']
    ring
  rw [hEq] at h
  exact h

private theorem tendsto_right : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

private theorem eventually_parameter : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e :=
  self_mem_nhdsWithin

private theorem continuousAt_clusterDepth (b : ℝ) : ContinuousAt (clusterDepth b) 0 := by
  unfold clusterDepth
  fun_prop

private theorem cluster_depth_tendsto (b : ℝ) :
    Tendsto (clusterDepth b) (𝓝[>] 0) (𝓝 1) := by
  simpa [clusterDepth] using (continuousAt_clusterDepth b).tendsto.mono_left nhdsWithin_le_nhds

private theorem continuousOn_derivative {a b e : ℝ} (ha : 0 < a) (hab : a < b)
    (he : 0 < e) (k : ℕ) :
    ContinuousOn (derivative a b k e) (Ioo 0 (clusterDepth b e)) := by
  obtain ⟨hba, ha1⟩ := cluster_depth_order ha hab he
  intro x hx
  have hR : ContDiffAt ℝ k (residual (cluster a b e)) x := residual_smooth
    (fun u hu => (cluster_nodes ha hab he hx.2 u hu).1) ⟨hx.1, hx.2.trans (hba.trans ha1)⟩ le_rfl
  unfold derivative
  rw [iteratedDeriv_eq_equiv_comp]
  exact ((ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) ℝ).symm.continuous.continuousAt.comp
    (hR.continuousAt_iteratedFDeriv le_rfl)).continuousWithinAt

private theorem strictAntiOn_derivative {a b e : ℝ} (ha : 0 < a) (hab : a < b)
    (he : 0 < e) (k : ℕ) (hk : Odd k) :
    StrictAntiOn (derivative a b k e) (Ioo 0 (clusterDepth b e)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo _ _) (continuousOn_derivative ha hab he k) ?_
  intro x hx
  have hx' := interior_subset hx
  obtain ⟨hba, ha1⟩ := cluster_depth_order ha hab he
  have hodd : Odd ((cluster a b e).card + (k+1)) := by
    rw [cluster_card ha hab he]
    obtain ⟨r, hr⟩ := hk
    exact ⟨r+2, by omega⟩
  unfold derivative
  rw [← iteratedDeriv_succ]
  have h := residual_odd_bound (a := x) ⟨hx'.1, hx'.2.trans (hba.trans ha1)⟩
    (cluster_nodes ha hab he hx'.2) ⟨hx'.1, le_rfl⟩ (k+1) hodd
  have hf : (0 : ℝ) < (k+1).factorial := by positivity
  linarith

private theorem eventually_negative {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (k : ℕ) (hk : Odd k) {x : ℝ} (hx : x ∈ Ioo 0 (1/2 : ℝ)) :
    ∀ᶠ e : ℝ in 𝓝[>] 0, x < clusterDepth b e ∧ derivative a b k e x < 0 := by
  have hpair := tendsto_right.prodMk_nhds (tendsto_const_nhds :
    Tendsto (fun _ : ℝ => x) (𝓝[>] 0) (𝓝 x))
  have hp := (continuousAt_scaledPole a b k x).tendsto.comp hpair
  have hi := (tendsto_scaledIntegral a b ha hab k x hx.2).comp hpair
  have hlim := ((tendsto_right.pow 3).mul hp).sub (hi.const_mul (x^(k+2)))
  have hx0 : 0 < x := hx.1
  have hx1 : x < 1 := hx.2.trans (by norm_num)
  have hgap := sub_pos.mpr hx1
  have hb := ha.trans hab
  have hsum := add_pos ha hb
  have hneg : (0 : ℝ)^3 * scaledPole a b k (0,x) -
      x^(k+2) * (((1-x)⁻¹)^(k+1) * (2/(a*b*(a+b)))) < 0 := by
    simp only [zero_pow (by norm_num : (3 : ℕ) ≠ 0), zero_mul, zero_sub, neg_lt_zero]
    positivity
  have hdepth := (cluster_depth_tendsto b).eventually (Ioi_mem_nhds hx1)
  filter_upwards [eventually_parameter, hdepth, hlim.eventually (Iio_mem_nhds hneg)] with e he hd hs
  refine ⟨hd, ?_⟩
  change _ - _ < 0 at hs
  have hbalance := scaled_balance ha hab he k hk ⟨hx.1, hd⟩
  by_contra! h
  have hs' := mul_neg_of_pos_of_neg (show (0 : ℝ) < k.factorial by positivity) hs
  have hn : 0 ≤ e^3 * x^(k+2) * derivative a b k e x :=
    mul_nonneg (mul_nonneg (pow_nonneg he.le _) (pow_nonneg hx0.le _)) h
  rw [hbalance] at hn
  exact (not_lt_of_ge hn) hs'

private theorem eventually_positive {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (k : ℕ) (hk : Odd k) :
    ∀ᶠ e : ℝ in 𝓝[>] 0, e^2 < clusterDepth b e ∧ 0 < derivative a b k e (e^2) := by
  have he2 : Tendsto (fun e : ℝ => e^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_right.pow 2
  have hpair := tendsto_right.prodMk_nhds he2
  have hp := (continuousAt_scaledPole a b k 0).tendsto.comp hpair
  have hi := (tendsto_scaledIntegral a b ha hab k 0 (by norm_num)).comp hpair
  have hlim := hp.sub ((tendsto_right.pow (2*k+1)).mul hi)
  have hpos : 0 < scaledPole a b k (0,0) -
    (0 : ℝ)^(2*k+1) * (((1-0)⁻¹)^(k+1) * (2/(a*b*(a+b)))) := by
    simp only [zero_pow (by omega : 2*k+1 ≠ 0), zero_mul, sub_zero]
    simp [scaledPole, clusterDepth]
    positivity
  have hdepth := he2.eventually_lt (cluster_depth_tendsto b) zero_lt_one
  filter_upwards [eventually_parameter, hdepth, hlim.eventually (Ioi_mem_nhds hpos)] with e he hd hs
  refine ⟨hd, ?_⟩
  have hb := scaled_balance ha hab he k hk ⟨sq_pos_of_pos he, hd⟩
  have hpow : (e^2)^(k+2) = e^3 * e^(2*k+1) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  have he3 : 0 < e^3 := pow_pos he _
  change 0 < scaledPole a b k (e,e^2) -
    e^(2*k+1) * scaledIntegral a b k (e,e^2) at hs
  have hb' : e^3 * (e^2)^(k+2) * derivative a b k e (e^2) =
      (k.factorial : ℝ) * (e^3 *
        (scaledPole a b k (e,e^2) - e^(2*k+1) * scaledIntegral a b k (e,e^2))) := by
    rw [hb, hpow]
    ring
  by_contra! h
  have hn : e^3 * (e^2)^(k+2) * derivative a b k e (e^2) ≤ 0 := by
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h
  rw [hb'] at hn
  exact (not_lt_of_ge hn) (mul_pos (by positivity) (mul_pos he3 hs))

/-- Three upper depths approaching one have one interior threshold at each odd order. -/
theorem eventually_unique_three_node_threshold (k : ℕ) :
    let D := fun a b e x : ℝ =>
      iteratedDeriv k (residual ({1, 1-e^2*a^2, 1-e^2*b^2} : Finset ℝ)) x
    ∀ (a b : ℝ), 0 < a → a < b → Odd k →
      ∀ᶠ e : ℝ in 𝓝[>] 0, ∃! z : ℝ, z ∈ Ioo 0 (1-e^2*b^2) ∧ D a b e z = 0 := by
  dsimp only
  intro a b ha hab hk
  let x : ℝ := 1/4
  have hx : x ∈ Ioo 0 (1/2 : ℝ) := by norm_num [x]
  have he2 : Tendsto (fun e : ℝ => e^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_right.pow 2
  have hlt := he2.eventually (Iio_mem_nhds hx.1)
  filter_upwards [eventually_parameter, hlt, eventually_positive ha hab k hk,
    eventually_negative ha hab k hk hx] with e he hex hpos hneg
  have hsub : Icc (e^2) x ⊆ Ioo 0 (clusterDepth b e) := fun _ hy =>
    ⟨(sq_pos_of_pos he).trans_le hy.1, hy.2.trans_lt hneg.1⟩
  have hex' : e^2 ≤ x := (show e^2 < x from hex).le
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hex'
    ((continuousOn_derivative ha hab he k).mono hsub)
    (show (0 : ℝ) ∈ Icc (derivative a b k e x) (derivative a b k e (e^2))
      from ⟨hneg.2.le, hpos.2.le⟩)
  refine ⟨z, ⟨hsub hz, hz0⟩, fun y hy => ?_⟩
  exact (strictAntiOn_derivative ha hab he k hk).injOn hy.1 (hsub hz) (hy.2.trans hz0.symm)

/-- The cubic scaling coefficient of every eligible three-node threshold family. -/
theorem three_node_threshold_scale (k : ℕ) :
    let D := fun a b e x : ℝ =>
      iteratedDeriv k (residual ({1, 1-e^2*a^2, 1-e^2*b^2} : Finset ℝ)) x
    ∀ (a b : ℝ), 0 < a → a < b → Odd k → ∀ (z : ℝ → ℝ),
      (∀ᶠ e : ℝ in 𝓝[>] 0, z e ∈ Ioo 0 (1-e^2*b^2) ∧ D a b e (z e) = 0) →
      Tendsto (fun e : ℝ => (z e)^(k+2)/e^3) (𝓝[>] 0)
        (𝓝 (2*((k : ℝ)+1)*a*b*(a+b))) := by
  dsimp only
  intro a b ha hab hk z hz
  have hz' : ∀ᶠ e : ℝ in 𝓝[>] 0,
      z e ∈ Ioo 0 (clusterDepth b e) ∧ derivative a b k e (z e) = 0 := hz
  have hz0 : Tendsto z (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_order.2
    refine ⟨fun x hx => hz'.mono (fun _ h => hx.trans h.1.1), fun x hx => ?_⟩
    let y := min (x/2) (1/4)
    have hy : y ∈ Ioo 0 (1/2 : ℝ) :=
      ⟨lt_min (half_pos hx) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
    have hyx : y < x := (min_le_left _ _).trans_lt (by linarith)
    filter_upwards [eventually_parameter, hz', eventually_negative ha hab k hk hy] with e he hr hneg
    apply lt_trans _ hyx
    by_contra! hle
    have h := (strictAntiOn_derivative ha hab he k hk).antitoneOn ⟨hy.1, hneg.1⟩ hr.1 hle
    rw [hr.2] at h
    exact (not_lt_of_ge h) hneg.2
  have hpair := tendsto_right.prodMk_nhds hz0
  have hP := (continuousAt_scaledPole a b k 0).tendsto.comp hpair
  have hI := (tendsto_scaledIntegral a b ha hab k 0 (by norm_num)).comp hpair
  have hb := ha.trans hab
  have hsum := add_pos ha hb
  have hP' : Tendsto (fun e => scaledPole a b k (e,z e)) (𝓝[>] 0)
      (𝓝 (4*((k : ℝ)+1))) := by
    simpa [scaledPole, clusterDepth, Function.comp_def] using hP
  have hI' : Tendsto (fun e => scaledIntegral a b k (e,z e)) (𝓝[>] 0)
      (𝓝 (2/(a*b*(a+b)))) := by simpa [Function.comp_def] using hI
  have hIpos : 0 < 2/(a*b*(a+b)) := by positivity
  have hlim := hP'.div hI' hIpos.ne'
  have ht : 4*((k : ℝ)+1) / (2/(a*b*(a+b))) = 2*((k : ℝ)+1)*a*b*(a+b) := by
    field_simp [ha.ne', hb.ne', hsum.ne']
    ring
  rw [ht] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_parameter, hz', hI'.eventually (Ioi_mem_nhds hIpos)] with e he hr hp
  have hp' : 0 < scaledIntegral a b k (e,z e) := hp
  have h := scaled_balance ha hab he k hk hr.1
  rw [hr.2, mul_zero] at h
  have hfac : (k.factorial : ℝ) ≠ 0 := by positivity
  have hbal := sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hfac)
  change scaledPole a b k (e,z e) / scaledIntegral a b k (e,z e) = (z e)^(k+2)/e^3
  rw [div_eq_div_iff hp'.ne' (pow_ne_zero _ he.ne'), mul_comm (scaledPole a b k (e,z e))]
  exact hbal

end D5.S3.Analytic.ShiftedXiPoisson.NymanThreeEndpointThresholdScale
