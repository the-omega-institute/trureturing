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

end D5.S3.Analytic.ShiftedXiPoisson.NymanEndpointThresholdScale
