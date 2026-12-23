/- GID: D5/S3/Analytic/ShiftedXiPoisson/NymanCoalescence
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/NymanCoalescence
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.Lagrange]
   utility: none
   digest: Quantify coalescence and classify the limiting shapes of singular grids. -/

import D5.S3.Analytic.ShiftedXiPoisson.NymanPrescribedUpperBlock

/-! Uniform coalescence of singular interpolation grids below a fixed upper block. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Polynomial Filter
open scoped Topology

noncomputable section

namespace D5.S3.Analytic.ShiftedXiPoisson.NymanCoalescence

open D5.S3.Analytic.Interpolation.UniformCoefficientBudget (interpolate_coeff_mean)
open D5.S3.Analytic.ShiftedXiPoisson.PositiveMultiplicitySamples (kernel)
open D5.S3.Analytic.ShiftedXiPoisson.NymanPrescribedUpperBlock
  (residual coefficient_union_eq_residual residual_smooth residual_odd_bound)

private theorem interpolate_pair_coeff (U : Finset ℝ) (k : ℕ) (hU : U.card = k + 1)
    (A c : ℝ) :
    (Lagrange.interpolate U id (fun x => A * x ^ k + c * x ^ (k + 1))).coeff k =
      A + c * ∑ x ∈ U, x := by
  let q := Lagrange.nodal U id
  let p := C A * X ^ k + C c * X ^ (k + 1)
  let r := p - C c * q
  have hq : q.natDegree = k + 1 := Lagrange.natDegree_nodal.trans hU
  have hqtop : q.coeff (k + 1) = 1 := by
    rw [← hq, coeff_natDegree, (Lagrange.nodal_monic (s := U) (v := id)).leadingCoeff]
  have hp : p.natDegree ≤ k + 1 := by
    have h1 : (C A * X ^ k).natDegree ≤ k + 1 :=
      (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans (Nat.le_succ _))
    have h2 : (C c * X ^ (k + 1)).natDegree ≤ k + 1 :=
      (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _)
    exact (natDegree_add_le_of_le h1 h2).trans (max_self _).le
  have hqc : (C c * q).natDegree ≤ k + 1 := (natDegree_C_mul_le _ _).trans hq.le
  have hrtop : r.coeff (k + 1) = 0 := by
    simp [r, p, coeff_C_mul, coeff_X_pow, hqtop]
  have hr : r.natDegree ≤ k := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with he | hlt
    · exact he ▸ hrtop
    · rw [show r = p - C c * q from rfl, coeff_sub,
        coeff_eq_zero_of_natDegree_lt (hp.trans_lt hlt),
        coeff_eq_zero_of_natDegree_lt (hqc.trans_lt hlt), sub_zero]
  have heq : r = Lagrange.interpolate U id (fun x => A * x ^ k + c * x ^ (k + 1)) := by
    refine Lagrange.eq_interpolate_of_eval_eq (s := U) (v := id)
      (r := fun x => A * x ^ k + c * x ^ (k + 1)) (f := r) Function.injective_id.injOn ?_ ?_
    · rw [hU]
      exact (degree_le_of_natDegree_le hr).trans_lt (by exact_mod_cast Nat.lt_succ_self k)
    · intro x hx
      change (p - C c * q).eval x = _
      have hqx : q.eval x = 0 := Lagrange.eval_nodal_at_node (v := id) hx
      simp only [p, eval_sub, eval_add, eval_mul, eval_C, eval_pow, eval_X, hqx, mul_zero, sub_zero]
  have hqk : q.coeff k = -∑ x ∈ U, x := by
    have h := prod_X_sub_C_coeff_card_pred U id (by rw [hU]; omega)
    simpa [q, Lagrange.nodal_eq, hU] using h
  rw [← heq]
  simp [r, p, coeff_C_mul, coeff_X_pow, hqk]

private theorem pair_derivative (k : ℕ) (A c x : ℝ) :
    iteratedDeriv k (fun t => A * t ^ k + c * t ^ (k + 1)) x =
      (k.factorial : ℝ) * (A + c * ((k : ℝ) + 1) * x) := by
  have h : (k + 1).descFactorial k = (k + 1).factorial := by
    simpa using Nat.factorial_mul_descFactorial (n := k + 1) (k := k) (Nat.le_succ k)
  rw [iteratedDeriv_fun_add (by fun_prop) (by fun_prop)]
  simp only [iteratedDeriv_const_mul_field, iteratedDeriv_pow, Nat.descFactorial_self,
    Nat.sub_self, pow_zero, mul_one, h, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_succ, Nat.add_sub_cancel_left, pow_one]
  ring

/-- Subtract a polynomial whose normalized derivative has the desired affine part. -/
private theorem interpolate_affine_comparison (U : Finset ℝ) (k : ℕ)
    (hU : U.card = k + 1) (lo hi A c : ℝ) (f : ℝ → ℝ)
    (hnodes : ∀ x ∈ U, x ∈ Icc lo hi)
    (hsmooth : ∀ x ∈ Icc lo hi, ContDiffAt ℝ k f x) :
    ∃ x ∈ Icc lo hi,
      (Lagrange.interpolate U id f).coeff k - (A + c * ∑ u ∈ U, u) =
        iteratedDeriv k f x / (k.factorial : ℝ) - (A + c * ((k : ℝ) + 1) * x) := by
  let p : ℝ → ℝ := fun x => A * x ^ k + c * x ^ (k + 1)
  have hp : ContDiff ℝ k p := by dsimp [p]; fun_prop
  obtain ⟨x, hx, he⟩ := interpolate_coeff_mean U k hU lo hi (f - p) hnodes
    (fun x hx => (hsmooth x hx).sub hp.contDiffAt)
  rw [map_sub, coeff_sub, interpolate_pair_coeff U k hU A c,
    iteratedDeriv_sub (hsmooth x hx) hp.contDiffAt, pair_derivative] at he
  refine ⟨x, hx, ?_⟩
  have hfac : (0 : ℝ) < k.factorial := by positivity
  apply (mul_right_inj' hfac.ne').mp
  conv_rhs => rw [mul_sub, mul_div_cancel₀ _ hfac.ne']
  exact he

private theorem diff_normalized {f : ℝ → ℝ} {k m : ℕ} {x : ℝ}
    (hf : ContDiffAt ℝ m f x) (hk : k < m) (d : ℝ) :
    HasDerivAt (fun t => iteratedDeriv k f t / d) (iteratedDeriv (k + 1) f x / d) x := by
  have hd : DifferentiableAt ℝ (iteratedDeriv k f) x := by
    rw [iteratedDeriv_eq_equiv_comp]
    apply DifferentiableAt.comp x
    · exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) ℝ).symm.differentiableAt
    · exact hf.differentiableAt_iteratedFDeriv (by exact_mod_cast hk)
  simpa only [iteratedDeriv_succ] using hd.hasDerivAt.div_const d

private theorem cont_normalized {f : ℝ → ℝ} {k m : ℕ} {x : ℝ}
    (hf : ContDiffAt ℝ m f x) (hk : k ≤ m) (d : ℝ) :
    ContinuousAt (fun t => iteratedDeriv k f t / d) x := by
  have hd : ContinuousAt (iteratedDeriv k f) x := by
    rw [iteratedDeriv_eq_equiv_comp]
    exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) ℝ).symm.continuous.continuousAt.comp
      (hf.continuousAt_iteratedFDeriv (by exact_mod_cast hk))
  exact hd.div_const d

private theorem norm_bound_near {f : ℝ → ℝ} {z : ℝ} (hf : ContinuousAt f z) :
    ∃ ρ > 0, ∀ x ∈ Metric.ball z ρ, |f x| ≤ |f z| + 1 := by
  obtain ⟨ρ, hρ, h⟩ := Metric.continuousAt_iff.mp hf 1 zero_lt_one
  refine ⟨ρ, hρ, fun x hx => ?_⟩
  have hdist := h (Metric.mem_ball.mp hx)
  rw [Real.dist_eq] at hdist
  have ht := abs_sub_le (f x) (f z) 0
  simp only [sub_zero] at ht
  linarith

private theorem affine_error {F F' F'' : ℝ → ℝ} {z r M : ℝ}
    (hr : 0 ≤ r) (hM : 0 ≤ M)
    (hF : ∀ x ∈ Icc (z - r) (z + r), HasDerivAt F (F' x) x)
    (hF' : ∀ x ∈ Icc (z - r) (z + r), HasDerivAt F' (F'' x) x)
    (hF'' : ∀ x ∈ Icc (z - r) (z + r), |F'' x| ≤ M)
    {x : ℝ} (hx : x ∈ Icc (z - r) (z + r)) :
    |F x - (F z + F' z * (x - z))| ≤ M * r ^ 2 := by
  have hz : z ∈ Icc (z - r) (z + r) := ⟨by linarith, by linarith⟩
  have hdiff (y : ℝ) (hy : y ∈ Icc (z - r) (z + r)) : |F' y - F' z| ≤ M * r := by
    have hb := (convex_Icc (z - r) (z + r)).norm_image_sub_le_of_norm_deriv_le
      (fun t ht => (hF' t ht).differentiableAt)
      (fun t ht => by rw [(hF' t ht).deriv, Real.norm_eq_abs]; exact hF'' t ht) hz hy
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hb
    have ha : |y - z| ≤ r := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    exact hb.trans (mul_le_mul_of_nonneg_left ha hM)
  let E := F - fun t => F z + F' z * (t - z)
  have hE (t : ℝ) (ht : t ∈ Icc (z - r) (z + r)) :
      HasDerivAt E (F' t - F' z) t := by
    simpa [E] using (hF t ht).sub
      (((hasDerivAt_id t).sub_const z).const_mul (F' z) |>.const_add (F z))
  have hb := (convex_Icc (z - r) (z + r)).norm_image_sub_le_of_norm_deriv_le
    (fun t ht => (hE t ht).differentiableAt)
    (fun t ht => by rw [(hE t ht).deriv, Real.norm_eq_abs]; exact hdiff t ht) hz hx
  have ha : |x - z| ≤ r := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  calc
    _ = ‖E x - E z‖ := by simp [E, Pi.sub_apply, Real.norm_eq_abs]
    _ ≤ M * r * ‖x - z‖ := hb
    _ ≤ M * r ^ 2 := by
      rw [Real.norm_eq_abs, pow_two, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left ha (mul_nonneg hM hr)

private theorem sum_knots (T : Finset ℝ) {a z : ℝ} {k : ℕ}
    (hc : T.card = k) (ha : a ∉ T) :
    (∑ x ∈ insert a T, x) - ((k : ℝ) + 1) * z =
      ((k : ℝ) + 1) * (a - z) - ∑ t ∈ T, (a - t) := by
  rw [Finset.sum_insert ha, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hc]
  ring

private theorem coefficient_on_lower (B T : Finset ℝ) {a : ℝ} {k : ℕ}
    (hB : ∀ b ∈ B, a < b) (hc : T.card = k) (hT : ∀ t ∈ T, t < a) :
    (Lagrange.interpolate (B ∪ insert a T) id kernel).coeff (B.card + k) =
      (Lagrange.interpolate (insert a T) id (residual B)).coeff k := by
  have hdisj : Disjoint B (insert a T) := Finset.disjoint_left.mpr fun x hb hx => by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact (hB x hb).false
    · exact ((hB x hb).trans (hT x hx)).false
  have hcard : (insert a T).card = k + 1 := by
    rw [Finset.card_insert_of_notMem (fun hx => (hT a hx).false), hc]
  exact coefficient_union_eq_residual B _ hdisj k hcard kernel

private theorem global_lower_bound (U : Finset ℝ) (k : ℕ) (hU : U.card = k + 1)
    (lo a : ℝ) (f : ℝ → ℝ)
    (hnodes : ∀ x ∈ U, x ∈ Icc lo a)
    (hsmooth : ∀ x ∈ Icc lo a, ContDiffAt ℝ (k + 1) f x)
    (hslope : ∀ x ∈ Icc lo a,
      iteratedDeriv (k + 1) f x / (k.factorial : ℝ) ≤ -2 * ((k : ℝ) + 1)) :
    iteratedDeriv k f a / (k.factorial : ℝ) +
      2 * (∑ t ∈ U, (a - t)) ≤ (Lagrange.interpolate U id f).coeff k := by
  let C : ℝ → ℝ := fun x => iteratedDeriv k f x / (k.factorial : ℝ)
  let A := C a + 2 * ((k : ℝ) + 1) * a
  let g := C + fun x => 2 * ((k : ℝ) + 1) * x
  have hg (x : ℝ) (hx : x ∈ Icc lo a) :
      HasDerivAt g (iteratedDeriv (k + 1) f x / (k.factorial : ℝ) + 2 * ((k : ℝ) + 1)) x := by
    simpa [g, C] using (diff_normalized (hsmooth x hx) (Nat.lt_succ_self k)
      (k.factorial : ℝ)).add ((hasDerivAt_id x).const_mul (2 * ((k : ℝ) + 1)))
  have hm : AntitoneOn g (Icc lo a) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc lo a)
    · exact fun x hx => (hg x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hg x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hg x (interior_subset hx)).deriv]
      linarith only [hslope x (interior_subset hx)]
  obtain ⟨x, hx, heq⟩ := interpolate_affine_comparison U k hU lo a A (-2) f hnodes
    (fun x hx => (hsmooth x hx).of_le (by exact_mod_cast Nat.le_succ k))
  have hb := hm hx ⟨hx.1.trans hx.2, le_rfl⟩ hx.2
  change A ≤ g x at hb
  change _ = C x - (A + (-2) * ((k : ℝ) + 1) * x) at heq
  change C a + _ ≤ _
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hU, Nat.cast_succ]
  simp only [g, Pi.add_apply] at hb
  dsimp [A] at heq hb
  linarith

private theorem local_coefficient_bound {f : ℝ → ℝ} {k : ℕ} {z r M : ℝ}
    (hr : 0 ≤ r) (hM : 0 ≤ M)
    (hsmooth : ∀ x ∈ Icc (z - r) (z + r), ContDiffAt ℝ (k + 2) f x)
    (hsecond : ∀ x ∈ Icc (z - r) (z + r),
      |iteratedDeriv (k + 2) f x / (k.factorial : ℝ)| ≤ M)
    (U : Finset ℝ) (hU : U.card = k + 1) (hnodes : ∀ x ∈ U, x ∈ Icc (z - r) (z + r)) :
    let C := fun x => iteratedDeriv k f x / (k.factorial : ℝ)
    let c := (iteratedDeriv (k + 1) f z / (k.factorial : ℝ)) / ((k : ℝ) + 1)
    |(Lagrange.interpolate U id f).coeff k -
      (C z + c * ((∑ x ∈ U, x) - ((k : ℝ) + 1) * z))| ≤ M * r ^ 2 := by
  dsimp only
  let C := fun x => iteratedDeriv k f x / (k.factorial : ℝ)
  let C' := fun x => iteratedDeriv (k + 1) f x / (k.factorial : ℝ)
  let c := C' z / ((k : ℝ) + 1)
  let A := C z - c * ((k : ℝ) + 1) * z
  change |(Lagrange.interpolate U id f).coeff k -
    (C z + c * ((∑ x ∈ U, x) - ((k : ℝ) + 1) * z))| ≤ _
  obtain ⟨x, hx, heq⟩ := interpolate_affine_comparison U k hU _ _ A c f hnodes
    (fun x hx => (hsmooth x hx).of_le (by exact_mod_cast Nat.le_add_right k 2))
  have hc : c * ((k : ℝ) + 1) = C' z := by
    dsimp [c]
    exact div_mul_cancel₀ _ (by positivity)
  have he := affine_error hr hM
    (fun x hx => diff_normalized (hsmooth x hx) (by omega : k < k + 2) (k.factorial : ℝ))
    (fun x hx => diff_normalized (hsmooth x hx) (by omega : k + 1 < k + 2) (k.factorial : ℝ))
    hsecond hx
  change |C x - (C z + C' z * (x - z))| ≤ _ at he
  rw [show C z + c * ((∑ x ∈ U, x) - ((k : ℝ) + 1) * z) = A + c * ∑ x ∈ U, x by
    dsimp [A]; ring, heq]
  change |C x - (A + c * ((k : ℝ) + 1) * x)| ≤ _
  dsimp only [A]
  rw [hc]
  convert he using 2
  ring

private theorem local_data (B : Finset ℝ) (k : ℕ) {z : ℝ}
    (hz : z ∈ Ioo (0 : ℝ) 1) (hB : ∀ b ∈ B, z < b ∧ b ≤ 1) :
    ∃ ρ L M : ℝ, 0 < ρ ∧ 0 < L ∧ 0 < M ∧
      (∀ x ∈ Icc (z - ρ) (z + ρ), x ∈ Ioo (0 : ℝ) 1 ∧ ∀ b ∈ B, x < b ∧ b ≤ 1) ∧
      (∀ x ∈ Icc (z - ρ) (z + ρ),
        |iteratedDeriv (k + 1) (residual B) x / (k.factorial : ℝ)| ≤ L) ∧
      (∀ x ∈ Icc (z - ρ) (z + ρ),
        |iteratedDeriv (k + 2) (residual B) x / (k.factorial : ℝ)| ≤ M) := by
  let b := (insert 1 B).min' ⟨1, Finset.mem_insert_self _ _⟩
  have hb : z < b := by
    rcases Finset.mem_insert.mp (Finset.min'_mem (insert 1 B) _) with h | h
    · change b = 1 at h
      rw [h]
      exact hz.2
    · exact (hB b h).1
  have hb1 : b ≤ 1 := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  have hbB (u : ℝ) (hu : u ∈ B) : b ≤ u := Finset.min'_le _ _ (Finset.mem_insert_of_mem hu)
  have hs : ContDiffAt ℝ (k + 2) (residual B) z :=
    residual_smooth (fun b hb => (hB b hb).1) hz le_rfl
  obtain ⟨ρ₁, hρ₁, h₁⟩ := norm_bound_near
    (cont_normalized hs (Nat.le_succ (k + 1)) (k.factorial : ℝ))
  obtain ⟨ρ₂, hρ₂, h₂⟩ := norm_bound_near (cont_normalized hs le_rfl (k.factorial : ℝ))
  let ρ := min (min z (b - z)) (min ρ₁ ρ₂) / 2
  have hρ : 0 < ρ := half_pos (lt_min (lt_min hz.1 (sub_pos.mpr hb)) (lt_min hρ₁ hρ₂))
  have hρz : ρ < z := by
    have := (min_le_left (min z (b - z)) (min ρ₁ ρ₂)).trans (min_le_left z (b - z))
    dsimp [ρ]
    linarith only [this, hz.1]
  have hρb : ρ < b - z := by
    have := (min_le_left (min z (b - z)) (min ρ₁ ρ₂)).trans (min_le_right z (b - z))
    dsimp [ρ]
    linarith
  have hρ₁' : ρ < ρ₁ := by
    have := (min_le_right (min z (b - z)) (min ρ₁ ρ₂)).trans (min_le_left ρ₁ ρ₂)
    dsimp [ρ]
    linarith
  have hρ₂' : ρ < ρ₂ := by
    have := (min_le_right (min z (b - z)) (min ρ₁ ρ₂)).trans (min_le_right ρ₁ ρ₂)
    dsimp [ρ]
    linarith
  refine ⟨ρ, |iteratedDeriv (k + 1) (residual B) z / (k.factorial : ℝ)| + 1,
    |iteratedDeriv (k + 2) (residual B) z / (k.factorial : ℝ)| + 1,
    hρ, by positivity, by positivity, ?_, ?_, ?_⟩
  · intro x hx
    have hxb : x < b := by linarith [hx.2]
    exact ⟨⟨by linarith [hx.1], hxb.trans_le hb1⟩,
      fun u hu => ⟨hxb.trans_le (hbB u hu), (hB u hu).2⟩⟩
  · intro x hx
    apply h₁
    rw [Metric.mem_ball, Real.dist_eq]
    exact (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩).trans_lt hρ₁'
  · intro x hx
    apply h₂
    rw [Metric.mem_ball, Real.dist_eq]
    exact (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩).trans_lt hρ₂'

private theorem residual_slope (B : Finset ℝ) (k : ℕ) (he : Even (B.card + k))
    {a x : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hB : ∀ b ∈ B, a < b ∧ b ≤ 1)
    (hx : x ∈ Ioc (0 : ℝ) a) :
    iteratedDeriv (k + 1) (residual B) x / (k.factorial : ℝ) ≤ -2 * ((k : ℝ) + 1) := by
  have ho : Odd (B.card + (k + 1)) := by
    rw [← Nat.add_assoc]
    exact Nat.odd_add_one.mpr (Nat.not_odd_iff_even.mpr he)
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < k.factorial)).2
  have h := residual_odd_bound ha hB hx (k + 1) ho
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ] at h
  convert h using 1
  ring

private theorem residual_grid_expansion (B T : Finset ℝ) (k : ℕ) {a z r M : ℝ}
    (hr : 0 ≤ r) (hM : 0 ≤ M)
    (hdom : ∀ x ∈ Icc (z - r) (z + r), x ∈ Ioo (0 : ℝ) 1 ∧ ∀ b ∈ B, x < b ∧ b ≤ 1)
    (hsecond : ∀ x ∈ Icc (z - r) (z + r),
      |iteratedDeriv (k + 2) (residual B) x / (k.factorial : ℝ)| ≤ M)
    (hz : iteratedDeriv k (residual B) z = 0)
    (ha : a ∈ Icc (z - r) (z + r))
    (hc : T.card = k) (hT : ∀ t ∈ T, t < a ∧ t ∈ Icc (z - r) (z + r)) :
    let c := iteratedDeriv (k + 1) (residual B) z / (k.factorial : ℝ) / ((k : ℝ) + 1)
    |(Lagrange.interpolate (B ∪ insert a T) id kernel).coeff (B.card + k) -
      c * (((k : ℝ) + 1) * (a - z) - ∑ t ∈ T, (a - t))| ≤ M * r ^ 2 := by
  have hnot : a ∉ T := fun ht => (hT a ht).1.false
  have hcard : (insert a T).card = k + 1 := by rw [Finset.card_insert_of_notMem hnot, hc]
  have hn (x : ℝ) (hx : x ∈ insert a T) : x ∈ Icc (z - r) (z + r) := by
    rcases Finset.mem_insert.mp hx with rfl | ht
    · exact ha
    · exact (hT x ht).2
  have h := local_coefficient_bound hr hM
    (fun x hx => residual_smooth (fun b hb => ((hdom x hx).2 b hb).1) (hdom x hx).1 le_rfl)
    hsecond (insert a T) hcard hn
  dsimp only at h ⊢
  rw [hz, zero_div, zero_add, sum_knots T hc hnot] at h
  rw [coefficient_on_lower B T (fun b hb => ((hdom a ha).2 b hb).1) hc
    (fun t ht => (hT t ht).1)]
  exact h

private theorem singular_deficit_bound (B T : Finset ℝ) (k : ℕ) {a z L : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (hB : ∀ b ∈ B, a < b ∧ b ≤ 1)
    (he : Even (B.card + k)) (hz : iteratedDeriv k (residual B) z = 0) (hzpos : 0 < z) (hza : z < a)
    (hfirst : ∀ x ∈ Icc z a, |iteratedDeriv (k + 1) (residual B) x / (k.factorial : ℝ)| ≤ L)
    (hc : T.card = k) (hT : ∀ t ∈ T, t ∈ Ioo (0 : ℝ) a)
    (hzero : (Lagrange.interpolate (B ∪ insert a T) id kernel).coeff (B.card + k) = 0) :
    2 * (∑ t ∈ T, (a - t)) ≤ L * (a - z) := by
  let U := insert a T
  let lo := U.min' ⟨a, Finset.mem_insert_self _ _⟩
  have hnode (x : ℝ) (hx : x ∈ U) : x ∈ Ioc (0 : ℝ) a := by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨ha.1, le_rfl⟩
    · exact ⟨(hT x hx).1, (hT x hx).2.le⟩
  have hlo : 0 < lo := (hnode lo (Finset.min'_mem U _)).1
  have hnot : a ∉ T := fun ht => (hT a ht).2.false
  have hcard : U.card = k + 1 := by
    rw [show U = insert a T from rfl, Finset.card_insert_of_notMem hnot, hc]
  have hmain := global_lower_bound U k hcard lo a (residual B)
    (fun x hx => ⟨Finset.min'_le U x hx, (hnode x hx).2⟩)
    (fun x hx => residual_smooth (fun b hb => (hB b hb).1)
      ⟨hlo.trans_le hx.1, hx.2.trans_lt ha.2⟩ hx.2)
    (fun x hx => residual_slope B k he ha hB ⟨hlo.trans_le hx.1, hx.2⟩)
  rw [← coefficient_on_lower B T (fun b hb => (hB b hb).1) hc (fun t ht => (hT t ht).2),
    hzero] at hmain
  rw [show U = insert a T from rfl, Finset.sum_insert hnot, sub_self, zero_add] at hmain
  have hdiff (x : ℝ) (hx : x ∈ Icc z a) :
      HasDerivAt (fun t => iteratedDeriv k (residual B) t / (k.factorial : ℝ))
        (iteratedDeriv (k + 1) (residual B) x / (k.factorial : ℝ)) x := by
    have hx0 : 0 < x := hzpos.trans_le hx.1
    exact diff_normalized (residual_smooth (m := k + 1) (fun b hb => (hB b hb).1)
      ⟨hx0, hx.2.trans_lt ha.2⟩ hx.2) (Nat.lt_succ_self _) _
  have hb := (convex_Icc z a).norm_image_sub_le_of_norm_deriv_le
    (fun x hx => (hdiff x hx).differentiableAt)
    (fun x hx => by rw [(hdiff x hx).deriv, Real.norm_eq_abs]; exact hfirst x hx)
    ⟨le_rfl, hza.le⟩ ⟨hza.le, le_rfl⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hz, zero_div, sub_zero,
    abs_of_pos (sub_pos.mpr hza)] at hb
  linarith only [hmain, (abs_le.mp hb).1]

private theorem uniform_tangent (B : Finset ℝ) (k : ℕ) {z : ℝ}
    (hz : z ∈ Ioo (0 : ℝ) 1) (he : Even (B.card + k))
    (hB : ∀ b ∈ B, z < b ∧ b ≤ 1) (hzero : iteratedDeriv k (residual B) z = 0) :
    let D := fun a T => (Lagrange.interpolate (B ∪ insert a T) id kernel).coeff (B.card + k)
    ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧
      ∀ (a : ℝ) (T : Finset ℝ), a ∈ Ioo z 1 → (∀ b ∈ B, a < b) →
        T.card = k → (∀ t ∈ T, t ∈ Ioo (0 : ℝ) a) → D a T = 0 → a - z < δ →
        |(∑ t ∈ T, (a - t)) - ((k : ℝ) + 1) * (a - z)| ≤ K * (a - z) ^ 2 := by
  dsimp only
  obtain ⟨ρ, L, M, hρ, hL, hM, hdom, hfirst, hsecond⟩ := local_data B k hz hB
  let c := iteratedDeriv (k + 1) (residual B) z / (k.factorial : ℝ) / ((k : ℝ) + 1)
  have hc : c ≤ -2 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)).2
    exact residual_slope B k he hz hB ⟨hz.1, le_rfl⟩
  have hcpos : 0 < -c := by linarith
  let R := L + 1
  have hR : 0 < R := by dsimp [R]; positivity
  refine ⟨M * R ^ 2 / (-c), ρ / R, by positivity, div_pos hρ hR,
    fun a T ha haB hcard hT hD hδ => ?_⟩
  let h := a - z
  have hh : 0 < h := sub_pos.mpr ha.1
  have hrad : R * h ≤ ρ := by
    have hb := (lt_div_iff₀ hR).mp hδ
    linarith only [hb]
  have hwide : h ≤ R * h := by dsimp [R]; nlinarith only [mul_nonneg hL.le hh.le]
  have hsmall : Icc (z - R * h) (z + R * h) ⊆ Icc (z - ρ) (z + ρ) :=
    fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have haI : a ∈ Icc (z - R * h) (z + R * h) := ⟨by dsimp [h] at *; linarith, by linarith⟩
  have hsa : Icc z a ⊆ Icc (z - ρ) (z + ρ) :=
    fun x hx => ⟨by linarith [hx.1], hx.2.trans (hsmall haI).2⟩
  have hS := singular_deficit_bound B T k ⟨hz.1.trans ha.1, ha.2⟩
    (fun b hb => ⟨haB b hb, (hB b hb).2⟩) he hzero hz.1 ha.1
    (fun x hx => hfirst x (hsa hx)) hcard hT hD
  have htI (t : ℝ) (ht : t ∈ T) : t < a ∧ t ∈ Icc (z - R * h) (z + R * h) := by
    have htS : a - t ≤ ∑ u ∈ T, (a - u) :=
      Finset.single_le_sum (fun u hu => sub_nonneg.mpr (hT u hu).2.le) ht
    have htUpper := (hT t ht).2
    refine ⟨htUpper, ⟨?_, htUpper.le.trans haI.2⟩⟩
    dsimp [R]
    nlinarith only [hS, htS, hh, mul_nonneg hL.le hh.le, show h = a - z from rfl]
  have hE := residual_grid_expansion B T k (mul_nonneg hR.le hh.le) hM.le
    (fun x hx => hdom x (hsmall hx)) (fun x hx => hsecond x (hsmall hx)) hzero haI hcard htI
  change |_ - c * (((k : ℝ) + 1) * h - ∑ t ∈ T, (a - t))| ≤ _ at hE
  rw [hD, zero_sub, abs_neg, abs_mul, abs_of_neg (by linarith : c < 0), abs_sub_comm] at hE
  calc
    _ ≤ M * (R * h) ^ 2 / (-c) := (le_div_iff₀ hcpos).2 (by simpa only [mul_comm] using hE)
    _ = _ := by ring

private theorem indexed_coeff (F : ℝ → ℝ) {n : ℕ} (v : Fin (n + 1) → ℝ)
    (hv : Function.Injective v) :
    (Lagrange.interpolate (Finset.univ.image v) id F).coeff n =
      ∑ i : Fin (n + 1), F (v i) / ∏ j ∈ Finset.univ.erase i, (v i - v j) := by
  let p := Lagrange.interpolate (Finset.univ.image v) id F
  have hcard : (Finset.univ.image v).card = n + 1 := by
    rw [Finset.card_image_of_injective _ hv, Finset.card_univ, Fintype.card_fin]
  have hp : p.degree < (Finset.univ : Finset (Fin (n + 1))).card := by
    simpa only [Finset.card_univ, Fintype.card_fin, ← hcard] using
      Lagrange.degree_interpolate_lt F (s := Finset.univ.image v) Function.injective_id.injOn
  have he (i : Fin (n + 1)) : p.eval (v i) = F (v i) :=
    Lagrange.eval_interpolate_at_node F Function.injective_id.injOn
      (Finset.mem_image_of_mem v (by simp))
  simpa only [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, he] using
    Lagrange.coeff_eq_sum (s := Finset.univ) (v := v) hv.injOn hp

private theorem continuous_grid_coeff (B : Finset ℝ) (k : ℕ) {a l u : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (hB : ∀ b ∈ B, a < b)
    (t : ℝ → Fin k → ℝ) (hcont : ∀ i, Continuous (fun scale => t scale i))
    (ht : ∀ scale ∈ Icc l u, StrictMono (t scale) ∧ ∀ i, t scale i ∈ Ioo (0 : ℝ) a) :
    ContinuousOn (fun scale => (Lagrange.interpolate (B ∪ insert a (Finset.univ.image (t scale)))
      id kernel).coeff (B.card + k)) (Icc l u) := by
  let v : ℝ → Fin (k + 1) → ℝ := fun scale => Fin.cons a (t scale)
  have hcv (i : Fin (k + 1)) : Continuous (fun scale => v scale i) := by
    induction i using Fin.cases with
    | zero => exact continuous_const
    | succ i => exact hcont i
  have hiv (scale : ℝ) (hscale : scale ∈ Icc l u) : Function.Injective (v scale) :=
    Fin.cons_injective_of_injective (by rintro ⟨i, hi⟩; exact ((ht scale hscale).2 i).2.ne hi)
      (ht scale hscale).1.injective
  have hdom (scale : ℝ) (hscale : scale ∈ Icc l u) (i : Fin (k + 1)) :
      v scale i ∈ Ioc (0 : ℝ) a := by
    induction i using Fin.cases with
    | zero => exact ⟨ha.1, le_rfl⟩
    | succ i => exact ⟨((ht scale hscale).2 i).1, ((ht scale hscale).2 i).2.le⟩
  have himage (scale : ℝ) : Finset.univ.image (v scale) = insert a (Finset.univ.image (t scale)) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Fin.exists_fin_succ]
    simp [v, eq_comm]
  have hs (i : Fin (k + 1)) : ContinuousOn (fun scale => residual B (v scale i)) (Icc l u) := by
    intro scale hscale
    have h := hdom scale hscale i
    have hres := residual_smooth (m := 0) hB ⟨h.1, h.2.trans_lt ha.2⟩ h.2
    exact (hres.continuousAt.comp (f := fun s => v s i) (x := scale)
      (hcv i).continuousAt).continuousWithinAt
  have den (i : Fin (k + 1)) :
      Continuous (fun scale => ∏ j ∈ Finset.univ.erase i, (v scale i - v scale j)) :=
    continuous_finsetProd _ fun j _ => (hcv i).sub (hcv j)
  have hd (i : Fin (k + 1)) (scale : ℝ) (hscale : scale ∈ Icc l u) :
      (∏ j ∈ Finset.univ.erase i, (v scale i - v scale j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj =>
      sub_ne_zero.mpr ((hiv scale hscale).ne (Finset.ne_of_mem_erase hj).symm)
  refine (continuousOn_finsetSum Finset.univ
    fun i _ => (hs i).div (den i).continuousOn (hd i)).congr ?_
  intro scale hscale
  change _ = ∑ i, residual B (v scale i) /
    ∏ j ∈ Finset.univ.erase i, (v scale i - v scale j)
  rw [← indexed_coeff (residual B) (v scale) (hiv scale hscale), himage]
  apply coefficient_on_lower B _ hB
  · simp [Finset.card_image_of_injective _ (ht scale hscale).1.injective]
  · simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index]
    rintro x i rfl
    exact ((ht scale hscale).2 i).2

private theorem positive_ordered_shape {k : ℕ} (hk : 0 < k) :
    ∃ v : Fin k → ℝ, StrictAnti v ∧ (∀ i, 0 < v i) ∧ (∑ i, v i) = (k : ℝ) + 1 := by
  let w : Fin k → ℝ := fun i => (k : ℝ) - (i.val : ℝ)
  have hw (i : Fin k) : 0 < w i := sub_pos.mpr (by exact_mod_cast i.isLt)
  let W := ∑ i, w i
  have hW : 0 < W := by
    let i : Fin k := ⟨0, hk⟩
    exact (hw i).trans_le (Finset.single_le_sum (fun j _ => (hw j).le) (Finset.mem_univ i))
  let m := ((k : ℝ) + 1) / W
  have hm : 0 < m := div_pos (by positivity) hW
  refine ⟨fun i => m * w i, ?_, fun i => mul_pos hm (hw i), ?_⟩
  · intro i j hij
    apply mul_lt_mul_of_pos_left _ hm
    exact sub_lt_sub_left (by exact_mod_cast hij : (i.val : ℝ) < (j.val : ℝ)) _
  · rw [← Finset.mul_sum]
    exact div_mul_cancel₀ _ hW.ne'

private theorem blend_shape {k : ℕ} {y v : Fin k → ℝ}
    (hy : Antitone y) (hy0 : ∀ i, 0 ≤ y i) (hyS : (∑ i, y i) = (k : ℝ) + 1)
    (hv : StrictAnti v) (hv0 : ∀ i, 0 < v i) (hvS : (∑ i, v i) = (k : ℝ) + 1)
    {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) :
    let w := fun i => (1 - h) * y i + h * v i
    StrictAnti w ∧ (∀ i, 0 < w i) ∧ (∑ i, w i) = (k : ℝ) + 1 := by
  dsimp only
  have h1 := sub_pos.mpr hh.2
  refine ⟨fun i j hij => ?_, fun i => ?_, ?_⟩
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hy hij.le) h1.le)
      (mul_lt_mul_of_pos_left (hv hij) hh.1)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg h1.le (hy0 i)) (mul_pos hh.1 (hv0 i))
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hyS, hvS]
    ring

private theorem singular_on_ray (B : Finset ℝ) (k : ℕ) {z ρ M : ℝ}
    (hρ : 0 < ρ) (hM : 0 < M)
    (hdom : ∀ x ∈ Icc (z - ρ) (z + ρ), x ∈ Ioo (0 : ℝ) 1 ∧ ∀ b ∈ B, x < b ∧ b ≤ 1)
    (hsecond : ∀ x ∈ Icc (z - ρ) (z + ρ),
      |iteratedDeriv (k + 2) (residual B) x / (k.factorial : ℝ)| ≤ M)
    (hz : iteratedDeriv k (residual B) z = 0)
    (hc : iteratedDeriv (k + 1) (residual B) z / (k.factorial : ℝ) / ((k : ℝ) + 1) ≤ -2) :
    ∃ ε > 0, ∀ (h : ℝ), 0 < h → h < ε → ∀ (w : Fin k → ℝ),
      StrictAnti w → (∀ i, 0 < w i) → (∑ i, w i) = (k : ℝ) + 1 →
      ∃ scale ∈ Icc (1 / 2 : ℝ) (3 / 2),
        let a := z + h
        let t := fun i => a - scale * h * w i
        a ∈ Ioo z 1 ∧ (∀ b ∈ B, a < b) ∧ StrictMono t ∧ (∀ i, t i ∈ Ioo (0 : ℝ) a) ∧
          (Lagrange.interpolate (B ∪ insert a (Finset.univ.image t)) id kernel).coeff
            (B.card + k) = 0 := by
  let N := (k : ℝ) + 1
  let R := 1 + 2 * N
  let c := iteratedDeriv (k + 1) (residual B) z / (k.factorial : ℝ) / N
  have hN : 0 < N := by dsimp [N]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hcneg : 0 < -c := by change c ≤ -2 at hc; linarith
  let E := M * R ^ 2
  have hE : 0 < E := by dsimp [E]; positivity
  refine ⟨min (ρ / R) ((-c * N / 4) / E), lt_min (div_pos hρ hR) (by positivity), ?_⟩
  intro h hh hε w hw hw0 hwS
  have hrad : R * h ≤ ρ := by
    have hh' := (lt_div_iff₀ hR).mp (hε.trans_le (min_le_left _ _))
    linarith only [hh']
  have herror : E * h < -c * N / 4 := by
    have hh' := (lt_div_iff₀ hE).mp (hε.trans_le (min_le_right _ _))
    linarith only [hh']
  let a := z + h
  let t := fun (scale : ℝ) (i : Fin k) => a - scale * h * w i
  let T := fun scale => Finset.univ.image (t scale)
  let D := fun scale => (Lagrange.interpolate (B ∪ insert a (T scale)) id kernel).coeff (B.card + k)
  have hsubset : Icc (z - R * h) (z + R * h) ⊆ Icc (z - ρ) (z + ρ) :=
    fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hRN : h ≤ R * h := by dsimp [R]; nlinarith only [mul_pos hN hh]
  have haI : a ∈ Icc (z - R * h) (z + R * h) :=
    ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩
  have ha := hdom a (hsubset haI)
  have hwN (i : Fin k) : w i ≤ N := by
    rw [← show (∑ i, w i) = N from hwS]
    exact Finset.single_le_sum (fun j _ => (hw0 j).le) (Finset.mem_univ i)
  have hscalepos (scale : ℝ) (hscale : scale ∈ Icc (1 / 2 : ℝ) (3 / 2)) : 0 < scale :=
    (by norm_num : (0 : ℝ) < 1 / 2).trans_le hscale.1
  have hmono (scale : ℝ) (hscale : scale ∈ Icc (1 / 2 : ℝ) (3 / 2)) : StrictMono (t scale) := by
    intro i j hij
    exact sub_lt_sub_left (mul_lt_mul_of_pos_left (hw hij) (mul_pos (hscalepos scale hscale) hh)) a
  have htLt (scale : ℝ) (hscale : scale ∈ Icc (1 / 2 : ℝ) (3 / 2)) (i : Fin k) : t scale i < a :=
    sub_lt_self _ (mul_pos (mul_pos (hscalepos scale hscale) hh) (hw0 i))
  have htI (scale : ℝ) (hscale : scale ∈ Icc (1 / 2 : ℝ) (3 / 2)) (i : Fin k) :
      t scale i ∈ Icc (z - R * h) (z + R * h) := by
    refine ⟨?_, (htLt scale hscale i).le.trans haI.2⟩
    have h₁ : scale * h * w i ≤ scale * h * N :=
      mul_le_mul_of_nonneg_left (hwN i) (mul_nonneg (hscalepos scale hscale).le hh.le)
    have h₂ : scale * h * N ≤ 2 * h * N :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith [hscale.2]) hh.le) hN.le
    dsimp [t, a, R]
    nlinarith only [h₁, h₂, mul_pos hN hh, hh]
  have htfree (scale : ℝ) (hscale : scale ∈ Icc (1 / 2 : ℝ) (3 / 2)) (i : Fin k) :
      t scale i ∈ Ioo (0 : ℝ) a :=
    ⟨(hdom _ (hsubset (htI scale hscale i))).1.1, htLt scale hscale i⟩
  have happrox (scale : ℝ) (hscale : scale ∈ Icc (1 / 2 : ℝ) (3 / 2)) :
      |D scale - c * (N * h * (1 - scale))| ≤ E * h ^ 2 := by
    have hcard : (T scale).card = k := by
      simp [T, Finset.card_image_of_injective _ (hmono scale hscale).injective]
    have hdef : ∑ x ∈ T scale, (a - x) = scale * h * N := by
      rw [show T scale = Finset.univ.image (t scale) from rfl,
        Finset.sum_image (hmono scale hscale).injective.injOn]
      simp only [t, sub_sub_cancel]
      rw [← Finset.mul_sum, hwS]
    have hb := residual_grid_expansion B (T scale) k (mul_nonneg hR.le hh.le) hM.le
      (fun x hx => hdom x (hsubset hx)) (fun x hx => hsecond x (hsubset hx)) hz haI hcard
      (by
        intro x hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        exact ⟨htLt scale hscale i, htI scale hscale i⟩)
    dsimp only at hb
    rw [hdef, show a - z = h by dsimp [a]; ring] at hb
    change |D scale - c * (N * h - scale * h * N)| ≤ _ at hb
    rwa [show N * h - scale * h * N = N * h * (1 - scale) by ring,
      show M * (R * h) ^ 2 = E * h ^ 2 by dsimp [E]; ring] at hb
  have hcont : ContinuousOn D (Icc (1 / 2 : ℝ) (3 / 2)) :=
    continuous_grid_coeff B k ha.1 (fun b hb => (ha.2 b hb).1)
      t (fun i => by dsimp [t]; fun_prop)
      (fun scale hscale => ⟨hmono scale hscale, htfree scale hscale⟩)
  have hab : (1 / 2 : ℝ) ≤ 3 / 2 := by norm_num
  have herr := mul_lt_mul_of_pos_right herror hh
  have hl : D (1 / 2) < 0 := by
    have he := (abs_le.mp (happrox (1 / 2) (left_mem_Icc.mpr hab))).2
    nlinarith only [he, herr, mul_pos (mul_pos hcneg hN) hh]
  have hu : 0 < D (3 / 2) := by
    have he := (abs_le.mp (happrox (3 / 2) (right_mem_Icc.mpr hab))).1
    nlinarith only [he, herr, mul_pos (mul_pos hcneg hN) hh]
  have hzero : 0 ∈ Icc (D (1 / 2)) (D (3 / 2)) := ⟨hl.le, hu.le⟩
  obtain ⟨scale, hscale, hD⟩ := intermediate_value_Icc hab hcont hzero
  exact ⟨scale, hscale, ⟨lt_add_of_pos_right _ hh, ha.1.2⟩, fun b hb => (ha.2 b hb).1,
    hmono scale hscale, htfree scale hscale, hD⟩

private theorem normalized_rate {S h K N : ℝ} (hh : 0 < h)
    (hS : |S - N * h| ≤ K * h ^ 2) : |S / h - N| ≤ K * h := by
  have he : S / h - N = (S - N * h) / h := by field_simp
  rw [he, abs_div, abs_of_pos hh]
  apply (div_le_iff₀ hh).2
  calc
    _ ≤ K * h ^ 2 := hS
    _ = K * h * h := by ring

private theorem image_deficit_sum {k : ℕ} (t : Fin k → ℝ) (ht : StrictMono t) (a : ℝ) :
    (∑ x ∈ Finset.univ.image t, (a - x)) = ∑ i, (a - t i) :=
  Finset.sum_image ht.injective.injOn

/-- The quadratic tangent estimate is uniform over singular grids. Their decreasingly
sorted normalized deficits attain precisely the closed ordered simplex as sequential limits. -/
theorem singular_grid_coalescence (B : Finset ℝ) {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1)
    (hB : ∀ b ∈ B, z < b ∧ b ≤ 1) (k : ℕ) (hk : 0 < k) (he : Even (B.card + k)) :
    let data :=
      ((fun (a : ℝ) (j : ℕ) (T : Finset ℝ) =>
        (Lagrange.interpolate (B ∪ insert a T) id kernel).coeff (B.card + j)),
        (fun (j : ℕ) (x : ℝ) => iteratedDeriv j (residual B) x))
    data.2 k z = 0 →
    (∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧
      ∀ (a : ℝ) (T : Finset ℝ), a ∈ Ioo z 1 → (∀ b ∈ B, a < b) →
        T.card = k → (∀ t ∈ T, t ∈ Ioo (0 : ℝ) a) → data.1 a k T = 0 → a - z < δ →
        |(∑ t ∈ T, (a - t)) - ((k : ℝ) + 1) * (a - z)| ≤ K * (a - z) ^ 2) ∧
    (∀ y : Fin k → ℝ,
      (∃ (a : ℕ → ℝ) (t : ℕ → Fin k → ℝ), StrictAnti a ∧ Tendsto a atTop (𝓝 z) ∧
        (∀ n, a n ∈ Ioo z 1 ∧ (∀ b ∈ B, a n < b) ∧ StrictMono (t n) ∧
          (∀ i, t n i ∈ Ioo (0 : ℝ) (a n)) ∧ data.1 (a n) k (Finset.univ.image (t n)) = 0) ∧
        Tendsto (fun n i => (a n - t n i) / (a n - z)) atTop (𝓝 y)) ↔
      Antitone y ∧ (∀ i, 0 ≤ y i) ∧ (∑ i, y i) = (k : ℝ) + 1) := by
  dsimp only
  intro hzero
  obtain ⟨K, δ, hK, hδ, hrate⟩ := uniform_tangent B k hz he hB hzero
  refine ⟨⟨K, δ, hK, hδ, hrate⟩, fun y => ⟨?_, ?_⟩⟩
  · rintro ⟨a, t, _, halim, hgrid, hlim⟩
    have hy (i : Fin k) : Tendsto (fun n => (a n - t n i) / (a n - z)) atTop (𝓝 (y i)) :=
      tendsto_pi_nhds.mp hlim i
    have hgap : Tendsto (fun n => a n - z) atTop (𝓝 0) := by
      simpa only [sub_self] using halim.sub (tendsto_const_nhds (x := z))
    have hpos (n : ℕ) : 0 < a n - z := sub_pos.mpr (hgrid n).1.1
    refine ⟨fun i j hij => le_of_tendsto_of_tendsto' (hy j) (hy i) (fun n => ?_),
      fun i => ge_of_tendsto' (hy i) (fun n => div_nonneg (sub_nonneg.mpr
        ((hgrid n).2.2.2.1 i).2.le) (hpos n).le), ?_⟩
    · exact div_le_div_of_nonneg_right
        (sub_le_sub_left ((hgrid n).2.2.1.monotone hij) _) (hpos n).le
    · let s := fun n => ∑ i, (a n - t n i) / (a n - z)
      have hs : Tendsto s atTop (𝓝 (∑ i, y i)) := tendsto_finsetSum _ (fun i _ => hy i)
      have hsr : Tendsto s atTop (𝓝 ((k : ℝ) + 1)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        apply squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_
          (show Tendsto (fun n => K * (a n - z)) atTop (𝓝 0) by
            simpa only [mul_zero] using hgap.const_mul K)
        filter_upwards [(tendsto_order.1 hgap).2 δ hδ] with n hn
        obtain ⟨hna, hnB, hmono, hfree, hcoeff⟩ := hgrid n
        let T := Finset.univ.image (t n)
        have hc : T.card = k := by simp [T, Finset.card_image_of_injective _ hmono.injective]
        have ht (x : ℝ) (hx : x ∈ T) : x ∈ Ioo (0 : ℝ) (a n) := by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
          exact hfree i
        have h := normalized_rate (hpos n) (hrate (a n) T hna hnB hc ht hcoeff hn)
        rw [image_deficit_sum (t n) hmono, Finset.sum_div] at h
        simpa only [s, Real.norm_eq_abs] using h
      exact tendsto_nhds_unique hs hsr
  · rintro ⟨hy, hy0, hyS⟩
    obtain ⟨v, hv, hv0, hvS⟩ := positive_ordered_shape hk
    obtain ⟨ρ, _, M, hρ, _, hM, hdom, _, hsecond⟩ := local_data B k hz hB
    have hc : iteratedDeriv (k + 1) (residual B) z / (k.factorial : ℝ) / ((k : ℝ) + 1) ≤ -2 :=
      (div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)).2
        (residual_slope B k he hz hB ⟨hz.1, le_rfl⟩)
    obtain ⟨ε, hε, hray⟩ := singular_on_ray B k hρ hM hdom hsecond hzero hc
    let η := min (min ε δ) 1 / 2
    have hη : 0 < η := half_pos (lt_min (lt_min hε hδ) zero_lt_one)
    let h : ℕ → ℝ := fun n => η * (1 / ((n : ℝ) + 1))
    have hh (n : ℕ) : 0 < h n := by dsimp [h]; positivity
    have hhle (n : ℕ) : h n ≤ η := by
      have hb : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_iff₀ (by positivity)).2 (by simp)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hb hη.le
    have hηε : η < ε := calc
      η < min (min ε δ) 1 := half_lt_self (lt_min (lt_min hε hδ) zero_lt_one)
      _ ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
    have hηδ : η < δ := calc
      η < min (min ε δ) 1 := half_lt_self (lt_min (lt_min hε hδ) zero_lt_one)
      _ ≤ δ := (min_le_left _ _).trans (min_le_right _ _)
    have hη1 : η < 1 := calc
      η < min (min ε δ) 1 := half_lt_self (lt_min (lt_min hε hδ) zero_lt_one)
      _ ≤ 1 := min_le_right _ _
    have hlim : Tendsto h atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul η
    have hanti : StrictAnti h := by
      intro n m hnm
      apply mul_lt_mul_of_pos_left _ hη
      exact one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast Nat.succ_lt_succ hnm)
    let w : ℕ → Fin k → ℝ := fun n i => (1 - h n) * y i + h n * v i
    have hw (n : ℕ) : StrictAnti (w n) ∧ (∀ i, 0 < w n i) ∧ (∑ i, w n i) = (k : ℝ) + 1 :=
      blend_shape hy hy0 hyS hv hv0 hvS ⟨hh n, (hhle n).trans_lt hη1⟩
    have hsol (n : ℕ) := hray (h n) (hh n) ((hhle n).trans_lt hηε)
      (w n) (hw n).1 (hw n).2.1 (hw n).2.2
    choose scale hscale hsol using hsol
    let a : ℕ → ℝ := fun n => z + h n
    let t : ℕ → Fin k → ℝ := fun n i => a n - scale n * h n * w n i
    have halim : Tendsto a atTop (𝓝 z) := by
      simpa only [add_zero] using tendsto_const_nhds.add hlim
    have hgap (n : ℕ) : a n - z = h n := by dsimp [a]; ring
    have hnormalize (n : ℕ) (i : Fin k) : (a n - t n i) / (a n - z) = scale n * w n i := by
      rw [hgap]
      dsimp [t]
      field_simp [(hh n).ne']
      ring
    have hscalelim : Tendsto scale atTop (𝓝 1) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      apply squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_
        (show Tendsto (fun n => (K / ((k : ℝ) + 1)) * h n) atTop (𝓝 0) by
          simpa only [mul_zero] using hlim.const_mul (K / ((k : ℝ) + 1)))
      apply Eventually.of_forall
      intro n
      obtain ⟨hna, hnB, hmono, hfree, hcoeff⟩ := hsol n
      change StrictMono (t n) at hmono
      let T := Finset.univ.image (t n)
      have hc : T.card = k := by simp [T, Finset.card_image_of_injective _ hmono.injective]
      have ht (x : ℝ) (hx : x ∈ T) : x ∈ Ioo (0 : ℝ) (a n) := by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        exact hfree i
      have hr := hrate (a n) T hna hnB hc ht hcoeff (by rw [hgap]; exact (hhle n).trans_lt hηδ)
      have h := normalized_rate (sub_pos.mpr hna.1) hr
      rw [image_deficit_sum (t n) hmono, Finset.sum_div] at h
      have hsum : (∑ i, (a n - t n i) / (a n - z)) = scale n * ((k : ℝ) + 1) := by
        simp only [hnormalize, ← Finset.mul_sum, (hw n).2.2]
      rw [hsum, hgap] at h
      have hN : 0 < (k : ℝ) + 1 := by positivity
      rw [show scale n * ((k : ℝ) + 1) - ((k : ℝ) + 1) = (scale n - 1) * ((k : ℝ) + 1) by ring,
        abs_mul, abs_of_pos hN] at h
      rw [Real.norm_eq_abs, div_mul_eq_mul_div]
      exact (le_div_iff₀ hN).2 h
    refine ⟨a, t, fun n m hnm => add_lt_add_right (hanti hnm) z, halim, hsol, ?_⟩
    apply tendsto_pi_nhds.mpr
    intro i
    have hwlim : Tendsto (fun n => w n i) atTop (𝓝 (y i)) := by
      simpa only [w, sub_zero, one_mul, zero_mul, add_zero] using
        (((tendsto_const_nhds (x := (1 : ℝ))).sub hlim).mul (tendsto_const_nhds (x := y i))).add
          (hlim.mul (tendsto_const_nhds (x := v i)))
    simpa only [hnormalize, one_mul] using hscalelim.mul hwlim

end D5.S3.Analytic.ShiftedXiPoisson.NymanCoalescence
