/- GID: D5/S3/Quantum/Walks/VirenP8/DensitySpectrum
   generality: I
   mirror-B: none(waiver:included-in-viren-p8-explicit-density-blueprint)
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Cosine moments sufficient for uniform mixing of the physical eight-vertex path. -/

import D5.S3.Quantum.Walks.VirenP8.Physical
import D5.S3.Quantum.Dynamics.EnergyEigenstateStationarity
import D5.S3.QuantumBounds.ReferenceFrame.TopEigenspace
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Cosine moments sufficient for uniform mixing of the physical eight-vertex path. -/

set_option autoImplicit false

open Matrix NormedSpace MeasureTheory
open scoped Matrix BigOperators
open D5.S3.QuantumBounds.ReferenceFrame.TopEigenspace
open D5.S3.Quantum.Dynamics.EnergyEigenstateStationarity

namespace D5.S3.Quantum.Walks.VirenP8.ExplicitDensity

noncomputable section

private abbrev V := Fin 8
private def num (k : V) : ℤ := (k.val : ℤ) + 1
private def c (m : ℤ) (r : V) : ℝ :=
  Real.cos ((m : ℝ) * (num r : ℝ) * Real.pi / 9)

private theorem num_bounds (k : V) : 1 ≤ num k ∧ num k ≤ 8 := by
  unfold num
  omega

private theorem num_injective : Function.Injective num := by
  intro k l h
  apply Fin.ext
  simp only [num] at h
  omega

private theorem num_rev (k : V) : num k.rev = 9 - num k := by
  unfold num
  simp only [Fin.val_rev]
  omega

private theorem cosSum (m : ℤ) :
    (∑ r : V, c m r) = if 18 ∣ m then 8 else if 2 ∣ m then -1 else 0 := by
  by_cases hm : 18 ∣ m
  · rw [ite_eq_left hm]
    obtain ⟨n, hn⟩ := hm
    have h (r : V) : c m r = 1 := by
      rw [c, hn, show ((18 * n : ℤ) : ℝ) * (num r : ℝ) * Real.pi / 9 =
        ((n * num r : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring]
      exact Real.cos_int_mul_two_pi _
    simp [h]
  rw [ite_eq_right hm]
  let x : ℝ := (m : ℝ) * Real.pi / 9
  have hsin : Real.sin (x / 2) ≠ 0 := by
    intro hz
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hz
    have he : (m : ℝ) = (18 * n : ℤ) := by
      push_cast
      apply mul_right_cancel₀ Real.pi_ne_zero
      dsimp [x] at hn
      linear_combination -18 * hn
    exact hm ⟨n, by exact_mod_cast he⟩
  have hsum : Real.sin (x/2) * (∑ r : V, c m r) =
      Real.sin (8*x/2) * Real.cos (7*x/2+x) := by
    have h := Real.sin_mul_sum_cos 8 x x
    norm_num only [Nat.cast_ofNat] at h
    rw [← Fin.sum_univ_eq_sum_range] at h
    convert h using 2
    apply Finset.sum_congr rfl
    intro r _
    unfold c num x
    push_cast
    congr 1
    ring
  have hangle : 7*x/2+x = (m : ℝ)*Real.pi/2 := by dsimp [x]; ring
  have hangle' : 8*x/2 = (m : ℝ)*Real.pi/2-x/2 := by dsimp [x]; ring
  have hzero : Real.sin ((m : ℝ)*Real.pi/2) *
      Real.cos ((m : ℝ)*Real.pi/2) = 0 := by
    have h := Real.sin_two_mul ((m : ℝ)*Real.pi/2)
    rw [show 2*((m : ℝ)*Real.pi/2) = (m : ℝ)*Real.pi by ring,
      Real.sin_int_mul_pi] at h
    linarith
  have hsum' : (∑ r : V, c m r) = -Real.cos ((m : ℝ)*Real.pi/2)^2 := by
    apply mul_left_cancel₀ hsin
    rw [hsum, hangle, hangle', Real.sin_sub]
    linear_combination Real.cos (x/2) * hzero
  rw [hsum']
  by_cases he : 2 ∣ m
  · rw [ite_eq_left he]
    obtain ⟨n, hn⟩ := he
    rw [hn, show ((2 * n : ℤ) : ℝ)*Real.pi/2 = (n : ℝ)*Real.pi by push_cast; ring]
    nlinarith [Real.sin_sq_add_cos_sq ((n : ℝ)*Real.pi), Real.sin_int_mul_pi n]
  · rw [ite_eq_right he]
    have hn : m = 2 * (m / 2) + 1 := by omega
    rw [show (m : ℝ)*Real.pi/2 = Real.pi/2 + ((m/2 : ℤ) : ℝ)*Real.pi by
      have hc : (m : ℝ) = 2 * ((m/2 : ℤ) : ℝ) + 1 := by exact_mod_cast hn
      rw [hc]; ring, Real.cos_add_int_mul_pi, Real.cos_pi_div_two]
    simp

private def sine (r u : V) : ℝ := Real.sin ((num r : ℝ)*(num u : ℝ)*Real.pi/9)

private theorem sine_product_sum (u v : V) :
    (∑ r : V, sine r u * sine r v) = if u = v then 9/2 else 0 := by
  have h : (∑ r : V, sine r u * sine r v) =
      ((∑ r : V, c (num u-num v) r) - (∑ r : V, c (num u+num v) r))/2 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro r _
    unfold sine c
    push_cast
    rw [show ((num u : ℝ)-(num v : ℝ))*(num r : ℝ)*Real.pi/9 =
      (num r : ℝ)*(num u : ℝ)*Real.pi/9 - (num r : ℝ)*(num v : ℝ)*Real.pi/9 by ring,
      show ((num u : ℝ)+(num v : ℝ))*(num r : ℝ)*Real.pi/9 =
      (num r : ℝ)*(num u : ℝ)*Real.pi/9 + (num r : ℝ)*(num v : ℝ)*Real.pi/9 by ring,
      Real.cos_sub, Real.cos_add]
    ring
  rw [h, cosSum, cosSum]
  have hb := num_bounds u
  have hb' := num_bounds v
  have ha : ¬ 18 ∣ num u + num v := by omega
  rw [ite_eq_right ha]
  by_cases huv : u = v
  · subst v
    simp
    have : 2 ∣ num u + num u := by omega
    norm_num [this]
  · have hd : num u ≠ num v := fun h => huv (num_injective h)
    have hn : ¬ 18 ∣ num u - num v := by omega
    rw [ite_eq_right hn, ite_eq_right huv]
    have hp : 2 ∣ num u - num v ↔ 2 ∣ num u + num v := by omega
    by_cases he : 2 ∣ num u - num v
    · simp [he, hp.mp he]
    · have hf : ¬ 2 ∣ num u + num v := fun h => he (hp.mpr h)
      rw [ite_eq_right he, ite_eq_right hf]
      norm_num

private def projector (r u v : V) : ℝ := (2/9 : ℝ)*sine r u*sine r v

private theorem completeness (u v : V) :
    (∑ r : V, projector r u v) = if u = v then 1 else 0 := by
  unfold projector
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, sine_product_sum]
  split <;> norm_num

private def parity (r : V) : ℝ := (-1 : ℝ)^r.val

private theorem sine_rev (r u : V) : sine r u.rev = parity r * sine r u := by
  unfold sine
  rw [num_rev, Int.cast_sub, Int.cast_ofNat]
  rw [show (num r : ℝ)*(9-(num u : ℝ))*Real.pi/9 =
      ((r.val+1 : ℕ) : ℝ)*Real.pi - (num r : ℝ)*(num u : ℝ)*Real.pi/9 by
    unfold num
    push_cast
    ring, Real.sin_nat_mul_pi_sub]
  simp only [parity, pow_succ]
  ring

private theorem projector_rev (r u v : V) : projector r u v.rev = parity r * projector r u v := by
  unfold projector
  rw [sine_rev]
  ring

private theorem signed_completeness (u v : V) :
    (∑ r : V, parity r * projector r u v) = if u = v.rev then 1 else 0 := by
  simp_rw [← projector_rev]
  exact completeness u v.rev

private theorem cosSum_even (m : ℤ) :
    (∑ r : V, c (2*m) r) = if 9 ∣ m then 8 else -1 := by
  rw [cosSum]
  have h : 2 ∣ 2*m := by omega
  by_cases hm : 9 ∣ m
  · have hm' : 18 ∣ 2*m := by omega
    rw [ite_eq_left hm, ite_eq_left hm']
  · have hm' : ¬ 18 ∣ 2*m := by omega
    rw [ite_eq_right hm, ite_eq_right hm', ite_eq_left h]

private theorem double_angle (r u : V) :
    c (2*num u) r = 1 - 2 * (sine r u)^2 := by
  unfold c sine
  push_cast
  rw [show (2*(num u : ℝ))*(num r : ℝ)*Real.pi/9 =
      2*((num r : ℝ)*(num u : ℝ)*Real.pi/9) by ring, Real.cos_two_mul]
  nlinarith [Real.sin_sq_add_cos_sq ((num r : ℝ)*(num u : ℝ)*Real.pi/9)]

private theorem cos_product (r u v : V) :
    c (2*num u) r * c (2*num v) r =
      (c (2*(num u-num v)) r + c (2*(num u+num v)) r)/2 := by
  unfold c
  push_cast
  rw [show (2*((num u : ℝ)-(num v : ℝ)))*(num r : ℝ)*Real.pi/9 =
      (2*(num u : ℝ))*(num r : ℝ)*Real.pi/9 -
      (2*(num v : ℝ))*(num r : ℝ)*Real.pi/9 by ring,
    show (2*((num u : ℝ)+(num v : ℝ)))*(num r : ℝ)*Real.pi/9 =
      (2*(num u : ℝ))*(num r : ℝ)*Real.pi/9 +
      (2*(num v : ℝ))*(num r : ℝ)*Real.pi/9 by ring,
    Real.cos_sub, Real.cos_add]
  ring

private theorem diagonal_term (r u v : V) :
    81 * (projector r u v)^2 =
      1 - c (2*num u) r - c (2*num v) r +
        (c (2*(num u-num v)) r + c (2*(num u+num v)) r)/2 := by
  rw [← cos_product, double_angle, double_angle]
  unfold projector
  ring

/-- The diagonal projector sum of Lemma 2.4(c), with the full factor 1/18. -/
private theorem diagonal_sum (u v : V) :
    (∑ r : V, (projector r u v)^2) =
      (2 + (if u = v then 1 else 0) + (if u = v.rev then 1 else 0))/18 := by
  have h := Finset.sum_congr (rfl : (Finset.univ : Finset V) = Finset.univ)
    (fun r _ => diagonal_term r u v)
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_div, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat, mul_one] at h
  -- Express the four cosine sums through their frequency divisibility.
  rw [cosSum_even, cosSum_even, cosSum_even, cosSum_even] at h
  have hu := num_bounds u
  have hv := num_bounds v
  have hn : ¬ 9 ∣ num u := by omega
  have hn' : ¬ 9 ∣ num v := by omega
  rw [ite_eq_right hn, ite_eq_right hn'] at h
  have hd : 9 ∣ num u-num v ↔ u = v := by
    constructor
    · intro hp
      apply num_injective
      omega
    · rintro rfl
      simp
  have hr : 9 ∣ num u+num v ↔ u = v.rev := by
    constructor
    · intro hp
      apply num_injective
      rw [num_rev]
      omega
    · intro hp
      rw [hp, num_rev]
      have : 9 - num v + num v = 9 := by omega
      rw [this]
  by_cases huv : u = v <;> by_cases huv' : u = v.rev
  · rw [ite_eq_left (hd.mpr huv), ite_eq_left (hr.mpr huv')] at h
    rw [ite_eq_left huv, ite_eq_left huv']
    linarith
  · rw [ite_eq_left (hd.mpr huv), ite_eq_right (fun hh => huv' (hr.mp hh))] at h
    rw [ite_eq_left huv, ite_eq_right huv']
    linarith
  · rw [ite_eq_right (fun hh => huv (hd.mp hh)), ite_eq_left (hr.mpr huv')] at h
    rw [ite_eq_right huv, ite_eq_left huv']
    linarith
  · rw [ite_eq_right (fun hh => huv (hd.mp hh)), ite_eq_right (fun hh => huv' (hr.mp hh))] at h
    rw [ite_eq_right huv, ite_eq_right huv']
    linarith

private abbrev MC := Matrix V V ℂ

private def U (t : ℝ) : MC := NormedSpace.exp (((t : ℂ) * Complex.I) • Physical.adjacency)

/-- Eigenvalues of the path adjacency in the order of the Dirichlet sine modes. -/
def eigVal (r : Fin 8) : ℝ := 2 * Real.cos (((r.val : ℝ) + 1) * Real.pi / 9)
private def sineVec (r : V) : V → ℂ := fun j => (sine r j : ℂ)

private theorem sine_eq_mode (r u : V) : sine r u = sineMode 8 (r.val+1) u := by
  unfold sine sineMode modeAngle num
  push_cast
  congr 1
  norm_num
  ring

private theorem row (v : V → ℂ) : Physical.adjacency *ᵥ v =
    ![v 1, v 0+v 2, v 1+v 3, v 2+v 4, v 3+v 5, v 4+v 6, v 5+v 7, v 6] := by
  change (fun i j : V => if i.val + 1 = j.val ∨ j.val + 1 = i.val then (1 : ℂ) else 0) *ᵥ v = _
  ext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_succ]

private theorem eigen (r : V) : Physical.adjacency *ᵥ sineVec r = (eigVal r : ℂ) • sineVec r := by
  have hv : sineVec r = (fun j => (sineMode 8 (r.val+1) j : ℂ)) := by
    funext j
    exact congrArg (fun x : ℝ => (x : ℂ)) (sine_eq_mode r j)
  rw [hv, row]
  ext i
  have h := sine_mode_eigenvector 8 (r.val + 1) i
  unfold nearestNeighborAverage sineMode modeAngle at h
  fin_cases i <;> norm_num [eigVal, sineMode, modeAngle] at h ⊢
  all_goals
    have hc := congrArg (fun x : ℝ => (x : ℂ)) h
    push_cast at hc
    linear_combination 2 * hc

open scoped Matrix.Norms.L2Operator in
private theorem eigenExp (r : V) (s : ℂ) :
    exp (s • Physical.adjacency) *ᵥ sineVec r =
      Complex.exp (s * eigVal r) • sineVec r := by
  apply exp_mulVec_of_eigenvector
  rw [smul_mulVec, eigen, smul_smul]

private theorem cast_completeness (u v : V) :
    (∑ r : V, (projector r u v : ℂ)) = if u = v then 1 else 0 := by
  have h := congrArg (fun a : ℝ => (a : ℂ)) (completeness u v)
  push_cast at h
  by_cases huv : u = v <;> simpa [huv] using h

/-- Entrywise spectral expansion of the physical unitary, with projector normalization 2/9. -/
private theorem U_entry (t : ℝ) (u v : V) :
    U t u v = ∑ r : V, Complex.exp ((t : ℂ)*Complex.I*(eigVal r : ℂ)) *
      (projector r u v : ℂ) := by
  calc
    U t u v = ∑ j : V, U t u j * (if j = v then 1 else 0) := by simp
    _ = ∑ j : V, U t u j * ∑ r : V, (projector r j v : ℂ) := by
      simp_rw [cast_completeness]
    _ = ∑ r : V, ∑ j : V, U t u j * (projector r j v : ℂ) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r _
      have he := congrFun (eigenExp r ((t : ℂ)*Complex.I)) u
      change (U t *ᵥ sineVec r) u = _ at he
      simp only [Matrix.mulVec, dotProduct, sineVec, Pi.smul_apply, smul_eq_mul] at he
      unfold projector
      push_cast
      calc
        _ = ((∑ j : V, U t u j * (sine r j : ℂ)) * ((2/9 : ℂ) * (sine r v : ℂ))) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl (fun j _ => by ring)
        _ = _ := by rw [he]; ring

private theorem phase_entry (t : ℝ) (r u v : V) :
    Complex.exp ((t : ℂ)*Complex.I*(eigVal r : ℂ)) * (projector r u v : ℂ) =
      ((Real.cos (t*eigVal r) : ℂ) + (Real.sin (t*eigVal r) : ℂ)*Complex.I) *
        (projector r u v : ℂ) := by
  rw [show (t : ℂ)*Complex.I*(eigVal r : ℂ) = ((t*eigVal r : ℝ) : ℂ)*Complex.I by
    push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- Spectral expansion of the squared modulus for every ordered pair of modes. -/
private theorem mixing_expansion (t : ℝ) (u v : V) :
    Physical.mixingMatrix t u v = ∑ r : V, ∑ s : V,
      Real.cos ((eigVal r-eigVal s)*t) * (projector r u v * projector s u v) := by
  change Complex.normSq (U t u v) = _
  rw [Complex.normSq_apply, U_entry]
  have hre (r : V) : (Complex.exp ((t : ℂ)*Complex.I*(eigVal r : ℂ)) *
      (projector r u v : ℂ)).re = Real.cos (t*eigVal r)*projector r u v := by
    rw [phase_entry]
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, mul_zero, zero_mul, sub_zero, add_zero]
  have him (r : V) : (Complex.exp ((t : ℂ)*Complex.I*(eigVal r : ℂ)) *
      (projector r u v : ℂ)).im = Real.sin (t*eigVal r)*projector r u v := by
    rw [phase_entry]
    simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_im, mul_zero, zero_mul, zero_add, mul_one, add_zero]
  simp only [Complex.re_sum, Complex.im_sum, hre, him]
  simp only [Fintype.sum_mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro s _
  rw [show (eigVal r-eigVal s)*t = t*eigVal r - t*eigVal s by ring, Real.cos_sub]
  ring

/-- The target cosine moments of Proposition 2.5, including the eight diagonal modes. -/
def target (r s : V) : ℝ :=
  if r = s then 1 else if r.val % 2 = s.val % 2 then -(1 / 8 : ℝ) else 0

private theorem target_decomposition (r s : V) :
    target r s = (9/8 : ℝ)*(if r = s then 1 else 0) - (1+parity r*parity s)/16 := by
  fin_cases r <;> fin_cases s <;> norm_num [target, parity]

private theorem sum_target (u v : V) :
    (∑ r : V, ∑ s : V, target r s * (projector r u v * projector s u v)) = 1/8 := by
  let p : V → ℝ := fun r => projector r u v
  change (∑ r : V, ∑ s : V, target r s * (p r*p s)) = 1/8
  have hdiag : (∑ r : V, ∑ s : V, (if r = s then (1 : ℝ) else 0)*p r*p s) =
      ∑ r : V, (p r)^2 := by
    apply Finset.sum_congr rfl
    intro r _
    simp_rw [ite_mul, one_mul, zero_mul]
    simp [pow_two]
  calc
    _ = (∑ r : V, ∑ s : V,
        ((9/8 : ℝ)*((if r = s then 1 else 0)*p r*p s) -
          (p r*p s + (parity r*p r)*(parity s*p s))/16)) := by
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro s _
      rw [target_decomposition]
      ring
    _ = (9/8 : ℝ)*(∑ r : V, (p r)^2) -
        ((∑ r : V, p r)^2 + (∑ r : V, parity r*p r)^2)/16 := by
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div,
        Finset.sum_add_distrib, hdiag]
      simp only [← Finset.sum_mul, ← pow_two]
    _ = _ := by
      dsimp only [p]
      rw [diagonal_sum, completeness, signed_completeness]
      split_ifs <;> norm_num

/-- Each weighted cosine is integrable whenever the real weight is integrable. -/
private theorem integrable_weighted_cos {μ : Measure ℝ} {w : ℝ → ℝ}
    (hw : Integrable w μ) (r s : V) :
    Integrable (fun t => w t * Real.cos ((eigVal r-eigVal s)*t)) μ := by
  apply hw.mul_bdd (c := 1)
  · exact (Real.continuous_cos.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun t => by
      rw [Real.norm_eq_abs]
      exact Real.abs_cos_le_one _)

/-- The target moments force uniform mixing for every weighted entry. -/
theorem weighted_mixing_sufficient {μ : Measure ℝ} {w : ℝ → ℝ}
    (hw : Integrable w μ)
    (hm : ∀ r s : V, (∫ t, w t * Real.cos ((eigVal r-eigVal s)*t) ∂μ) = target r s)
    (u v : V) : (∫ t, w t * Physical.mixingMatrix t u v ∂μ) = 1/8 := by
  let F : V → V → ℝ → ℝ := fun r s t =>
    (w t * Real.cos ((eigVal r-eigVal s)*t)) * (projector r u v * projector s u v)
  have hi (r s : V) : Integrable (F r s) μ :=
    (integrable_weighted_cos hw r s).mul_const _
  have his (r : V) : Integrable (fun t => ∑ s : V, F r s t) μ :=
    integrable_finsetSum _ (fun s _ => hi r s)
  calc
    _ = ∫ t, ∑ r : V, ∑ s : V, F r s t ∂μ := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro t
      change w t * Physical.mixingMatrix t u v = ∑ r : V, ∑ s : V, F r s t
      rw [mixing_expansion, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      dsimp [F]
      ring
    _ = ∑ r : V, ∑ s : V, ∫ t, F r s t ∂μ := by
      rw [integral_finsetSum _ (fun r _ => his r)]
      apply Finset.sum_congr rfl
      intro r _
      exact integral_finsetSum _ (fun s _ => hi r s)
    _ = ∑ r : V, ∑ s : V, target r s * (projector r u v * projector s u v) := by
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro s _
      dsimp [F]
      rw [integral_mul_const, hm r s]
    _ = _ := sum_target u v

end

end D5.S3.Quantum.Walks.VirenP8.ExplicitDensity
