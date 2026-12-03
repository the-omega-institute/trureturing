/- GID: D5/S3/Analytic/ShiftedXiPoisson/NymanEndpointThresholdScale
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/NymanEndpointThresholdScale
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.Lagrange]
   utility: none
   digest: Determine the derivative threshold scale for two upper depths approaching one. -/

import D5.S3.Analytic.ShiftedXiPoisson.NymanOddGridAsymptotic
import D5.S3.Analytic.ShiftedXiPoisson.NymanPrescribedUpperBlock

/-! The endpoint pair's interpolant contributes a simple pole whose coefficient
diverges as the nodes coalesce. Separating the poles at zero yields a regularized
derivative with continuous coefficients. -/

set_option autoImplicit false

open Filter Polynomial Set
open scoped Topology

noncomputable section

namespace D5.S3.Analytic.ShiftedXiPoisson.NymanEndpointThresholdScale

open NymanPrescribedUpperBlock (residual_odd_bound residual_smooth)
open PositiveMultiplicitySamples (kernel kernel_formula contDiffAt_kernel iteratedDeriv_kernel term)
open NymanOddGridAsymptotic (term_zero_two)

private def depth (e : ℝ) : ℝ := 1 - e ^ 2

private def block (e : ℝ) : Finset ℝ := {1, depth e}

private def slopeNumerator (e : ℝ) : ℝ := (2 - e) / (1 - e) ^ 2

private theorem depth_lt_one {e : ℝ} (he : 0 < e) : depth e < 1 := by
  unfold depth
  linarith [sq_pos_of_pos he]

private theorem depth_pos {e : ℝ} (he : e ∈ Ioo (0 : ℝ) 1) : 0 < depth e := by
  unfold depth
  nlinarith [mul_pos (sub_pos.mpr he.2) (show 0 < 1 + e by linarith [he.1])]

private theorem kernel_at_depth {e : ℝ} (he : e ∈ Ioo (0 : ℝ) 1) :
    kernel (depth e) = ((1 - e) ^ 2)⁻¹ := by
  rw [kernel_formula ⟨depth_pos he, (depth_lt_one he.1).le⟩, depth,
    show 1 - (1 - e ^ 2) = e ^ 2 by ring, Real.sqrt_sq he.1.le]
  rw [show 1 - e ^ 2 = (1 - e) * (1 + e) by ring, mul_pow]
  have hne : 1 + e ≠ 0 := by linarith [he.1]
  field_simp [sub_ne_zero.mpr he.2.ne', hne]

private theorem interpolant_eval {e : ℝ} (he : e ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
    (Lagrange.interpolate (block e) id kernel).eval x =
      1 + (slopeNumerator e / e) * (1 - x) := by
  have hne : (1 : ℝ) ≠ depth e := (depth_lt_one he.1).ne'
  have hone : kernel 1 = 1 := by rw [kernel_formula (by norm_num)]; norm_num
  rw [block, Lagrange.interpolate_apply, Finset.sum_insert (Finset.notMem_singleton.mpr hne),
    Finset.sum_singleton, Lagrange.basis_pair_left hne, Lagrange.basis_pair_right hne]
  simp only [Lagrange.basisDivisor, id_eq, eval_add, eval_mul, eval_C, eval_sub, eval_X]
  rw [kernel_at_depth he, hone]
  unfold depth slopeNumerator
  rw [show (1 : ℝ) - (1 - e ^ 2) = e ^ 2 by ring,
    show 1 - e ^ 2 - 1 = -(e ^ 2) by ring, inv_neg]
  field_simp [he.1.ne', sub_ne_zero.mpr he.2.ne']
  ring

private def pole (b x : ℝ) : ℝ :=
  b⁻¹ * ((kernel x + term 0 2 x) + 4 * (1 + b⁻¹) * x⁻¹)

private def remainder (b x : ℝ) : ℝ :=
  let r := (1 - x)⁻¹
  let s := (b - x)⁻¹
  4 * b⁻¹ * (r + b⁻¹ * s + r * s) - 2 * (b⁻¹ * s + r * s) -
    ((term 0 2 x + 1) * r * s)

private theorem residual_eq {e x : ℝ} (he : e ∈ Ioo (0 : ℝ) 1)
    (hx : x ∈ Ioo 0 (depth e)) :
    NymanPrescribedUpperBlock.residual (block e) x = pole (depth e) x + remainder (depth e) x -
      (slopeNumerator e / e) * (depth e - x)⁻¹ := by
  have hb := depth_pos he
  have hxb := sub_pos.mpr hx.2
  have hx1 := sub_pos.mpr (hx.2.trans (depth_lt_one he.1))
  unfold NymanPrescribedUpperBlock.residual
  rw [interpolant_eval he, Lagrange.eval_nodal, block,
    Finset.prod_insert (Finset.notMem_singleton.mpr (depth_lt_one he.1).ne'),
    Finset.prod_singleton]
  simp only [id_eq]
  unfold pole remainder kernel
  rw [show x - 1 = -(1 - x) by ring, show x - depth e = -(depth e - x) by ring]
  field_simp [hb.ne', hxb.ne', hx1.ne', hx.1.ne', he.1.ne']
  ring

private theorem remainder_smooth (k : ℕ) {b x : ℝ} (hb : b ≠ 0) (hx : x < 1)
    (hbx : b ≠ x) :
    ContDiffAt ℝ k (Function.uncurry remainder) (b, x) := by
  have hfst : ContDiffAt ℝ k Prod.fst (b, x) := contDiffAt_fst
  have hsnd : ContDiffAt ℝ k Prod.snd (b, x) := contDiffAt_snd
  have hbInv := hfst.inv hb
  have hr := (contDiffAt_const.sub hsnd).inv (sub_ne_zero.mpr hx.ne')
  have hs := (hfst.sub hsnd).inv (sub_ne_zero.mpr hbx)
  have ht : ContDiffAt ℝ k (fun p : ℝ × ℝ => term 0 2 p.2) (b, x) := by
    simp only [term_zero_two]
    have hroot := (contDiffAt_const.sub hsnd).sqrt (sub_ne_zero.mpr hx.ne')
    exact ((contDiffAt_const.add hroot).inv (by positivity)).pow 2
  exact ((contDiffAt_const.mul hbInv).mul ((hr.add (hbInv.mul hs)).add (hr.mul hs))).sub
    (contDiffAt_const.mul ((hbInv.mul hs).add (hr.mul hs))) |>.sub
      (((ht.add contDiffAt_const).mul hr).mul hs)

private theorem continuousAt_slice_derivative (k : ℕ) {f : ℝ → ℝ → ℝ} {p : ℝ × ℝ}
    (hf : ContDiffAt ℝ k (Function.uncurry f) p) :
    ContinuousAt (fun q : ℝ × ℝ => iteratedDeriv k (f q.1) q.2) p := by
  induction k generalizing f with
  | zero =>
    simp only [iteratedDeriv_zero]
    exact hf.continuousAt
  | succ k ih =>
    have hf' : ContDiffAt ℝ ((k : WithTop ℕ∞) + 1)
        (fun q : (ℝ × ℝ) × ℝ => f q.1.1 q.2) (p, p.2) := by
      rw [← Nat.cast_succ]
      exact hf.comp (p, p.2) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
    have hd := ContDiffAt.fderiv_succ (f := fun (q : ℝ × ℝ) y => f q.1 y)
      (g := Prod.snd) hf' contDiffAt_snd
    have hg : ContDiffAt ℝ k (Function.uncurry (fun b => deriv (f b))) p :=
      hd.clm_apply contDiffAt_const
    simpa only [iteratedDeriv_succ'] using ih hg

private theorem iteratedDeriv_inv_real (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun y : ℝ => y⁻¹) x = (-1 : ℝ)^k * k.factorial * (x⁻¹)^(k+1) := by
  have h := (iteratedDerivWithin_one_div (𝕜 := ℝ) k isOpen_univ) (mem_univ x)
  simpa only [iteratedDerivWithin_univ, one_div, show (-1 - (k : ℤ)) = -((k+1 : ℕ) : ℤ) by
    push_cast; omega, zpow_neg, zpow_natCast, inv_pow] using h

private theorem iteratedDeriv_depth_inv (k : ℕ) (b x : ℝ) :
    iteratedDeriv k (fun y : ℝ => (b - y)⁻¹) x = (k.factorial : ℝ) * ((b - x)⁻¹)^(k+1) := by
  rw [iteratedDeriv_comp_const_sub k (fun y : ℝ => y⁻¹) b]
  simp only [iteratedDeriv_inv_real, smul_eq_mul, ← mul_assoc, ← pow_add, ← two_mul,
    (even_two_mul k).neg_one_pow, one_mul]

private theorem pole_smooth (k : ℕ) (b : ℝ) {x : ℝ} (hx : x ≠ 0) :
    ContDiffAt ℝ k (pole b) x := by
  have hI : ContDiffAt ℝ k (fun y : ℝ => y⁻¹) x := contDiffAt_id.inv hx
  have heq : pole b = fun y => b⁻¹ * (4 * (y⁻¹)^2 - 2 * y⁻¹ + 4 * (1 + b⁻¹) * y⁻¹) := by
    funext y
    simp only [pole, kernel, sub_add_cancel]
  rw [heq]
  exact contDiffAt_const.mul (((contDiffAt_const.mul (hI.pow 2)).sub
    (contDiffAt_const.mul hI)).add (contDiffAt_const.mul hI))

private def scaledPole (k : ℕ) (b x : ℝ) : ℝ :=
  b⁻¹ * (4 * ((k : ℝ) + 1) + (2 + 4 * b⁻¹) * x)

private theorem scaled_pole_eq {k : ℕ} (hk : Even k) (b : ℝ) {x : ℝ}
    (hx : x ∈ Ioo 0 1) :
    x^(k+2) * iteratedDeriv k (pole b) x = k.factorial * scaledPole k b x := by
  have hK := contDiffAt_kernel (n := k) hx
  have hI : ContDiffAt ℝ k (fun y : ℝ => y⁻¹) x := contDiffAt_id.inv hx.1.ne'
  have hBase : ContDiffAt ℝ k (fun y : ℝ => 4 * (y⁻¹)^2 - 2 * y⁻¹) x :=
    (contDiffAt_const.mul (hI.pow 2)).sub (contDiffAt_const.mul hI)
  have hT : ContDiffAt ℝ k (term 0 2) x := by
    convert hBase.sub hK using 1
    funext y
    simp only [kernel]
    ring
  unfold pole scaledPole
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_add (hK.add hT) (contDiffAt_const.mul hI),
    iteratedDeriv_fun_add hK hT, iteratedDeriv_const_mul_field, iteratedDeriv_kernel k hx,
    iteratedDeriv_inv_real, hk.neg_one_pow, one_mul, sub_add_cancel,
    show (-2-(k : ℤ)) = -((k+2 : ℕ) : ℤ) by push_cast; omega, zpow_neg, zpow_natCast,
    ← inv_pow]
  have hpow (j : ℕ) : x^j * (x^j)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hx.1.ne')
  have hnext : x^(k+2) * (x^(k+1))⁻¹ = x := by
    rw [pow_succ x (k+1), mul_right_comm, hpow, one_mul]
  linear_combination (b⁻¹ * k.factorial * (4 * ((k : ℝ) + 1) - 2*x)) * hpow (k+2) +
    (b⁻¹ * (4 * (1 + b⁻¹)) * k.factorial) * hnext

private def scaledRegular (k : ℕ) (e x : ℝ) : ℝ :=
  scaledPole k (depth e) x +
    x^(k+2) * iteratedDeriv k (remainder (depth e)) x / k.factorial

private def scaledSlope (k : ℕ) (e x : ℝ) : ℝ :=
  slopeNumerator e * ((depth e - x)⁻¹)^(k+1)

private theorem scaled_derivative_eq {k : ℕ} (hk : Even k) {e x : ℝ}
    (he : e ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo 0 (depth e)) :
    e * x^(k+2) * iteratedDeriv k (NymanPrescribedUpperBlock.residual (block e)) x =
      k.factorial * (e * scaledRegular k e x - x^(k+2) * scaledSlope k e x) := by
  have hx1 : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans (depth_lt_one he.1)⟩
  have heq : NymanPrescribedUpperBlock.residual (block e) =ᶠ[𝓝 x]
      fun y => pole (depth e) y + remainder (depth e) y -
        (slopeNumerator e / e) * (depth e - y)⁻¹ :=
    (show ∀ᶠ y in 𝓝 x, y ∈ Ioo 0 (depth e) from Ioo_mem_nhds hx.1 hx.2).mono
      fun _ hy => residual_eq he hy
  have hP := pole_smooth k (depth e) hx.1.ne'
  have hR : ContDiffAt ℝ k (remainder (depth e)) x :=
    (remainder_smooth k (depth_pos he).ne' hx1.2 hx.2.ne').comp x
      (contDiffAt_const.prodMk contDiffAt_id)
  have hS : ContDiffAt ℝ k (fun y : ℝ => (slopeNumerator e / e) * (depth e - y)⁻¹) x :=
    contDiffAt_const.mul ((contDiffAt_const.sub contDiffAt_id).inv (sub_ne_zero.mpr hx.2.ne'))
  have hfac : (k.factorial : ℝ) ≠ 0 := by positivity
  rw [heq.iteratedDeriv_eq k, iteratedDeriv_fun_sub (hP.add hR) hS,
    iteratedDeriv_fun_add hP hR, iteratedDeriv_const_mul_field, iteratedDeriv_depth_inv]
  rw [mul_sub, mul_add, mul_assoc e _ (iteratedDeriv k (pole (depth e)) x),
    scaled_pole_eq hk (depth e) hx1]
  unfold scaledRegular scaledSlope
  field_simp [he.1.ne', hfac]

private theorem continuous_depth : Continuous depth := by
  unfold depth
  fun_prop

private theorem continuousAt_scaledRegular (k : ℕ) {x : ℝ} (hx : x < 1) :
    ContinuousAt (fun p : ℝ × ℝ => scaledRegular k p.1 p.2) (0, x) := by
  have hb : depth 0 = 1 := by norm_num [depth]
  have hdepth : Continuous (fun p : ℝ × ℝ => depth p.1) := continuous_depth.comp continuous_fst
  have hR := continuousAt_slice_derivative k
    (remainder_smooth k (show depth 0 ≠ 0 by simp [hb]) hx (by rw [hb]; exact hx.ne'))
  have hR' : ContinuousAt (fun p : ℝ × ℝ => iteratedDeriv k (remainder (depth p.1)) p.2)
      (0, x) := hR.comp₂_of_eq hdepth.continuousAt continuous_snd.continuousAt rfl
  have hInv := (hdepth.continuousAt (x := (0, x))).inv₀ (show depth 0 ≠ 0 by simp [hb])
  unfold scaledRegular scaledPole
  exact (hInv.mul (continuousAt_const.add ((continuousAt_const.add
    (continuousAt_const.mul hInv)).mul continuous_snd.continuousAt))).add
      (((continuous_snd.continuousAt.pow _).mul hR').div_const _)

private theorem continuousAt_scaledSlope (k : ℕ) {x : ℝ} (hx : x < 1) :
    ContinuousAt (fun p : ℝ × ℝ => scaledSlope k p.1 p.2) (0, x) := by
  have hdepth : Continuous (fun p : ℝ × ℝ => depth p.1) := continuous_depth.comp continuous_fst
  unfold scaledSlope slopeNumerator
  refine ((continuousAt_const.sub continuous_fst.continuousAt).div
    ((continuousAt_const.sub continuous_fst.continuousAt).pow 2) (by norm_num)).mul ?_
  exact (((hdepth.continuousAt (x := (0, x))).sub continuous_snd.continuousAt).inv₀
    (show depth 0 - x ≠ 0 by simpa [depth] using sub_ne_zero.mpr hx.ne')).pow _

private theorem scaledRegular_at_zero (k : ℕ) :
    scaledRegular k 0 0 = 4 * ((k : ℝ) + 1) := by
  simp [scaledRegular, scaledPole, depth, zero_pow (by omega : k+2 ≠ 0)]

private theorem scaledSlope_pos (k : ℕ) {e x : ℝ} (he : e < 1) (hx : x < depth e) :
    0 < scaledSlope k e x := by
  unfold scaledSlope slopeNumerator
  have hnum : 0 < 2 - e := by linarith
  have hden := sub_pos.mpr he
  have hgap := sub_pos.mpr hx
  positivity

private abbrev derivative (k : ℕ) (e : ℝ) : ℝ → ℝ :=
  iteratedDeriv k (NymanPrescribedUpperBlock.residual (block e))

private theorem tendsto_right : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) :=
  nhdsWithin_le_nhds

private theorem depth_tendsto_right : Tendsto depth (𝓝[>] 0) (𝓝 1) := by
  have h : Tendsto depth (𝓝[>] 0) (𝓝 (depth 0)) :=
    continuous_depth.continuousAt.tendsto.comp tendsto_right
  rwa [show depth 0 = 1 by norm_num [depth]] at h

private theorem eventually_parameter : ∀ᶠ e in 𝓝[>] (0 : ℝ), e ∈ Ioo (0 : ℝ) 1 :=
  Ioo_mem_nhdsGT zero_lt_one

private theorem eventually_derivative_pos {k : ℕ} (hk : Even k) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < derivative k e e := by
  have hpair := tendsto_right.prodMk_nhds tendsto_right
  have hR := (continuousAt_scaledRegular k zero_lt_one).tendsto.comp hpair
  have hS := (continuousAt_scaledSlope k zero_lt_one).tendsto.comp hpair
  have hPow := (tendsto_right.pow (k+1)).mul hS
  rw [zero_pow (Nat.succ_ne_zero _), zero_mul] at hPow
  have hlim : 0 < scaledRegular k 0 0 := by rw [scaledRegular_at_zero]; positivity
  filter_upwards [eventually_parameter, tendsto_right.eventually_lt depth_tendsto_right zero_lt_one,
    hPow.eventually_lt hR hlim] with e he hedepth hsign
  have hp : 0 < e * e^(k+2) * derivative k e e := by
    rw [scaled_derivative_eq hk he ⟨he.1, hedepth⟩, pow_succ e (k+1)]
    have heq : e * scaledRegular k e e - e^(k+1) * e * scaledSlope k e e =
        e * (scaledRegular k e e - e^(k+1) * scaledSlope k e e) := by ring
    rw [heq]
    exact mul_pos (by positivity) (mul_pos he.1 (sub_pos.mpr hsign))
  exact pos_of_mul_pos_right hp (mul_nonneg he.1.le (pow_nonneg he.1.le _))

private theorem eventually_derivative_neg {k : ℕ} (hk : Even k) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), x < depth e ∧ derivative k e x < 0 := by
  have hpair := tendsto_right.prodMk_nhds (tendsto_const_nhds (x := x))
  have hR := tendsto_right.mul ((continuousAt_scaledRegular k hx.2).tendsto.comp hpair)
  have hS := (tendsto_const_nhds (x := x^(k+2))).mul
    ((continuousAt_scaledSlope k hx.2).tendsto.comp hpair)
  rw [zero_mul] at hR
  have hlim : 0 < x^(k+2) * scaledSlope k 0 x :=
    mul_pos (pow_pos hx.1 _) (scaledSlope_pos k zero_lt_one (by simpa [depth] using hx.2))
  filter_upwards [eventually_parameter, tendsto_const_nhds.eventually_lt depth_tendsto_right hx.2,
    hR.eventually_lt hS hlim] with e he hxe hsign
  refine ⟨hxe, ?_⟩
  have hp : e * x^(k+2) * derivative k e x < 0 := by
    rw [scaled_derivative_eq hk he ⟨hx.1, hxe⟩]
    exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hsign)
  exact neg_of_mul_neg_right hp (mul_nonneg he.1.le (pow_nonneg hx.1.le _))

private theorem block_nodes {e x : ℝ} (he : 0 < e) (hx : x < depth e) :
    ∀ b ∈ block e, x < b ∧ b ≤ 1 := by
  intro b hb
  rcases Finset.mem_insert.mp hb with rfl | hb
  · exact ⟨hx.trans (depth_lt_one he), le_rfl⟩
  · rw [Finset.mem_singleton.mp hb]
    exact ⟨hx, (depth_lt_one he).le⟩

private theorem continuousOn_derivative (k : ℕ) {e : ℝ} (he : 0 < e) :
    ContinuousOn (derivative k e) (Ioo 0 (depth e)) := by
  intro x hx
  have hR : ContDiffAt ℝ k (NymanPrescribedUpperBlock.residual (block e)) x :=
    residual_smooth (fun b hb => (block_nodes he hx.2 b hb).1)
      ⟨hx.1, hx.2.trans (depth_lt_one he)⟩ le_rfl
  unfold derivative
  rw [iteratedDeriv_eq_equiv_comp]
  exact ((ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) ℝ).symm.continuous.continuousAt.comp
    (hR.continuousAt_iteratedFDeriv le_rfl)).continuousWithinAt

private theorem strictAntiOn_derivative {k : ℕ} (hk : Even k) {e : ℝ} (he : 0 < e) :
    StrictAntiOn (derivative k e) (Ioo 0 (depth e)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo _ _) (continuousOn_derivative k he) ?_
  intro x hx
  have hx' := interior_subset hx
  have hcard : (block e).card = 2 := by
    rw [block, Finset.card_insert_of_notMem (Finset.notMem_singleton.mpr (depth_lt_one he).ne'),
      Finset.card_singleton]
  have hodd : Odd ((block e).card + (k+1)) := by
    rw [hcard]
    obtain ⟨m, hm⟩ := hk
    exact ⟨m+1, by omega⟩
  unfold derivative
  rw [← iteratedDeriv_succ]
  have h := residual_odd_bound (a := x) ⟨hx'.1, hx'.2.trans (depth_lt_one he)⟩
    (block_nodes he hx'.2) ⟨hx'.1, le_rfl⟩ (k+1) hodd
  have hf : (0 : ℝ) < (k+1).factorial := by positivity
  linarith

/-- For all sufficiently small positive endpoint gaps, the even derivative has a
unique zero below the two prescribed depths. -/
theorem eventually_unique_endpoint_threshold (k : ℕ) (hk : Even k) :
    let D := fun e x : ℝ =>
      iteratedDeriv k (NymanPrescribedUpperBlock.residual ({1, 1 - e ^ 2} : Finset ℝ)) x
    ∀ᶠ e : ℝ in 𝓝[>] 0, ∃! z : ℝ, z ∈ Ioo 0 (1 - e ^ 2) ∧ D e z = 0 := by
  dsimp only
  let x : ℝ := 1/2
  have hx : x ∈ Ioo 0 1 := by norm_num [x]
  have hlt : ∀ᶠ e in 𝓝[>] (0 : ℝ), e < x := tendsto_right.eventually (Iio_mem_nhds hx.1)
  filter_upwards [eventually_parameter, hlt, eventually_derivative_pos hk,
    eventually_derivative_neg hk hx] with e he hex hpos hneg
  have hsub : Icc e x ⊆ Ioo 0 (depth e) := fun _ hy =>
    ⟨he.1.trans_le hy.1, hy.2.trans_lt hneg.1⟩
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hex.le
    ((continuousOn_derivative k he.1).mono hsub) (show (0 : ℝ) ∈
      Icc (derivative k e x) (derivative k e e) from ⟨hneg.2.le, hpos.le⟩)
  refine ⟨z, ⟨hsub hz, hz0⟩, fun y hy => ?_⟩
  exact (strictAntiOn_derivative hk he.1).injOn hy.1 (hsub hz) (hy.2.trans hz0.symm)

/-- Every family of eligible endpoint thresholds has the same asymptotic scale. -/
theorem endpoint_threshold_scale (k : ℕ) (hk : Even k) (z : ℝ → ℝ) :
    let D := fun e x : ℝ =>
      iteratedDeriv k (NymanPrescribedUpperBlock.residual ({1, 1 - e ^ 2} : Finset ℝ)) x
    (∀ᶠ e : ℝ in 𝓝[>] 0, z e ∈ Ioo 0 (1 - e ^ 2) ∧ D e (z e) = 0) →
    Tendsto (fun e : ℝ => (z e) ^ (k + 2) / e) (𝓝[>] 0) (𝓝 (2 * ((k : ℝ) + 1))) := by
  dsimp only
  intro hz
  have hz' : ∀ᶠ e in 𝓝[>] (0 : ℝ), z e ∈ Ioo 0 (depth e) ∧ derivative k e (z e) = 0 := hz
  have hz0 : Tendsto z (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_order.2
    refine ⟨fun a ha => hz'.mono (fun _ h => ha.trans h.1.1), fun a ha => ?_⟩
    let x := min (a/2) (1/2)
    have hx : x ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_min (half_pos ha) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
    have hxa : x < a := (min_le_left _ _).trans_lt (by linarith)
    filter_upwards [eventually_parameter, hz', eventually_derivative_neg hk hx] with e he hr hneg
    apply lt_trans _ hxa
    by_contra! hle
    have h := (strictAntiOn_derivative hk he.1).antitoneOn ⟨hx.1, hneg.1⟩ hr.1 hle
    rw [hr.2] at h
    exact (not_lt_of_ge h) hneg.2
  have hpair := tendsto_right.prodMk_nhds hz0
  have hR := (continuousAt_scaledRegular k zero_lt_one).tendsto.comp hpair
  have hS := (continuousAt_scaledSlope k zero_lt_one).tendsto.comp hpair
  have hS0 : scaledSlope k 0 0 = 2 := by norm_num [scaledSlope, slopeNumerator, depth]
  have hlim := hR.div hS (by rw [hS0]; norm_num)
  rw [scaledRegular_at_zero, hS0, show 4 * ((k : ℝ) + 1) / 2 = 2 * ((k : ℝ) + 1) by ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_parameter, hz'] with e he hr
  have hSpos := scaledSlope_pos k he.2 hr.1.2
  have h := scaled_derivative_eq hk he hr.1
  change e * (z e)^(k+2) * derivative k e (z e) = _ at h
  rw [hr.2, mul_zero] at h
  have hfac : (k.factorial : ℝ) ≠ 0 := by positivity
  have hbal := (mul_eq_zero.mp h.symm).resolve_left hfac
  change scaledRegular k e (z e) / scaledSlope k e (z e) = (z e)^(k+2) / e
  rw [div_eq_div_iff hSpos.ne' he.1.ne', mul_comm (scaledRegular k e (z e))]
  exact sub_eq_zero.mp hbal

end D5.S3.Analytic.ShiftedXiPoisson.NymanEndpointThresholdScale
