/- GID: D5/S3/Zeros/GRH/Lib/Analytic/QuadraticTwist/DualThetaRemainder
   generality: G
   mirror-B: D5/B/S3/Zeros/GRH/Lib/Analytic/QuadraticTwist/DualThetaRemainder
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Weighted second moment for the dual theta–Mellin remainder. -/

import D5.S3.Zeros.GRH.Lib.Analytic.QuadraticTwist.ZeroFreeTwist

/-! # Weighted second moments of dual theta tails -/

set_option autoImplicit false

open Finset MeasureTheory NumberTheorySymbols Real
open Set hiding Ioc

/-- The Jacobi second moment of the scalar dual integrals with weight `t ^ (-σ)`.
The constant is uniform in the coefficients, the cutoff, and `σ ≥ 1 / 2 + a`. -/
private theorem sum_sq_weighted_gaussianTheta_jacobiSym_le (j : Fin 2) {a : ℝ} (ha : 0 < a) :
    ∃ C > 0, ∀ {T σ : ℝ}, 0 < T → 1 / 2 + a ≤ σ → ∀ {X : ℕ}, (X : ℝ) ≤ T ^ 2 →
      ∀ c : ℕ → ℂ, (∀ n, ‖c n‖ ≤ 1) →
        ∑ d ∈ Ioc 0 X, (∫ t in Ioi T⁻¹,
          ‖gaussianTheta j (fun n ↦ c n * J(-(d : ℤ) | n)) t‖ * t ^ (-σ)) ^ 2 ≤
            C * T ^ (2 * σ + 2 * (a / 4) + 1) := by
  let η := a / 4
  obtain ⟨K, hK⟩ := sum_sq_gaussianTheta_jacobiSym_le j (show 0 < η by dsimp [η]; positivity)
  refine ⟨max K 1 / a / (3 * a / 2), div_pos (div_pos (lt_of_lt_of_le zero_lt_one (le_max_right ..))
    ha) (by positivity), ?_⟩
  intro T σ hT hσ X hX c hc
  let S := Ioi T⁻¹
  let θ (d : ℕ) (t : ℝ) := ‖gaussianTheta j (fun n ↦ c n * J(-(d : ℤ) | n)) t‖
  let A (t : ℝ) := t ^ (-(1 + a) / 2)
  let B (d : ℕ) (t : ℝ) := t ^ ((1 + a) / 2 - σ) * θ d t
  let e := a - 2 * σ - 2 * η
  let M (t : ℝ) := (max K 1 * T ^ 2) * t ^ e
  have hS {t : ℝ} (ht : t ∈ S) : 0 < t := (inv_pos.mpr hT).trans ht
  have he : e < -1 := by dsimp [e, η]; linarith
  have hM : IntegrableOn M S := (integrableOn_Ioi_rpow_of_lt he (inv_pos.mpr hT)).const_mul _
  have hA₂ {t : ℝ} (ht : t ∈ S) : A t ^ 2 = t ^ (-1 - a) := by
    dsimp [A]
    rw [← Real.rpow_mul_natCast (hS ht).le]
    congr 1
    push_cast
    ring
  have hB₂ (d : ℕ) {t : ℝ} (ht : t ∈ S) :
      B d t ^ 2 = t ^ (1 + a - 2 * σ) * θ d t ^ 2 := by
    dsimp [B]
    rw [mul_pow, ← Real.rpow_mul_natCast (hS ht).le]
    congr 2
    push_cast
    ring
  have hsum {t : ℝ} (ht : t ∈ S) : ∑ d ∈ Ioc 0 X, B d t ^ 2 ≤ M t := by
    simp_rw [hB₂ _ ht, ← Finset.mul_sum]
    calc
      _ ≤ t ^ (1 + a - 2 * σ) * (max K 1 * (T ^ 2 * t ^ (-1 - 2 * η))) := by
        exact mul_le_mul_of_nonneg_left ((hK T hT t ht.le X hX c hc).trans
          (mul_le_mul_of_nonneg_right (le_max_left K 1) (by have := hS ht; positivity)))
          (Real.rpow_nonneg (hS ht).le _)
      _ = M t := by
        dsimp [M, e]
        rw [show a - 2 * σ - 2 * η = (1 + a - 2 * σ) + (-1 - 2 * η) by ring,
          Real.rpow_add (hS ht)]
        ring
  have hiB (d : ℕ) (hd : d ∈ Ioc 0 X) : IntegrableOn (fun t ↦ B d t ^ 2) S := by
    apply hM.mono' (by dsimp [B, θ]; fun_prop [gaussianTheta, gaussianMonomial])
    apply ae_restrict_of_forall_mem measurableSet_Ioi
    intro t ht
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (Finset.single_le_sum (fun i _ ↦ sq_nonneg (B i t)) hd).trans (hsum ht)
  have hpA : MemLp A 2 (volume.restrict S) :=
    (memLp_two_iff_integrable_sq (by dsimp [A]; fun_prop)).2
      ((integrableOn_Ioi_rpow_of_lt (show -1 - a < -1 by linarith) (inv_pos.mpr hT)).congr_fun
        (fun _ ht ↦ (hA₂ ht).symm) measurableSet_Ioi)
  have hIA : (∫ t in S, A t ^ 2) = T ^ a / a := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun _ ht ↦ hA₂ ht),
      integral_Ioi_rpow_of_lt (show -1 - a < -1 by linarith) (inv_pos.mpr hT)]
    simp only [show -1 - a + 1 = -a by ring, Real.inv_rpow hT.le, Real.rpow_neg hT.le, inv_inv]
    ring
  have hcs (d : ℕ) (hd : d ∈ Ioc 0 X) :
      (∫ t in S, θ d t * t ^ (-σ)) ^ 2 ≤ (T ^ a / a) * ∫ t in S, B d t ^ 2 := by
    have hpB : MemLp (B d) 2 (volume.restrict S) :=
      (memLp_two_iff_integrable_sq (by dsimp [B, θ]; fun_prop [gaussianTheta, gaussianMonomial])).2
        (hiB d hd)
    have h := integral_mul_le_Lp_mul_Lq_of_nonneg
      (μ := volume.restrict S) (f := A) (g := B d)
      (show (2 : ℝ).HolderConjugate 2 by rw [Real.holderConjugate_iff]; norm_num)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ Real.rpow_nonneg (hS ht).le _)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
        have := hS ht
        dsimp [B]
        positivity)
      (by simpa using hpA) (by simpa using hpB)
    have hmul : (∫ t in S, A t * B d t) = ∫ t in S, θ d t * t ^ (-σ) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      dsimp [A, B]
      rw [← mul_assoc, ← Real.rpow_add (hS ht),
        show -(1 + a) / 2 + ((1 + a) / 2 - σ) = -σ by ring, mul_comm]
    simp only [Real.rpow_two, ← Real.sqrt_eq_rpow, hmul] at h
    have hnonneg : 0 ≤ ∫ t in S, θ d t * t ^ (-σ) :=
      integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
        have := hS ht
        positivity)
    have hsq := pow_le_pow_left₀ hnonneg h 2
    rwa [mul_pow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
      Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _), hIA] at hsq
  have hden : 3 * a / 2 ≤ -(e + 1) := by dsimp [e, η]; linarith
  have hIM : (∫ t in S, M t) = (max K 1 * T ^ 2) * (T ^ (-(e + 1)) / (-(e + 1))) := by
    dsimp only [S, M]
    rw [integral_const_mul, integral_Ioi_rpow_of_lt he (inv_pos.mpr hT),
      Real.inv_rpow hT.le, Real.rpow_neg hT.le, div_neg]
    ring
  change ∑ d ∈ Ioc 0 X, (∫ t in S, θ d t * t ^ (-σ)) ^ 2 ≤ _
  calc
    _ ≤ (T ^ a / a) * ∫ t in S, ∑ d ∈ Ioc 0 X, B d t ^ 2 := by
      rw [integral_finsetSum _ hiB, Finset.mul_sum]
      exact Finset.sum_le_sum hcs
    _ ≤ (T ^ a / a) * ∫ t in S, M t := by
      exact mul_le_mul_of_nonneg_left
        (setIntegral_mono_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (fun _ ht ↦ hsum ht) hM) (by positivity)
    _ ≤ (T ^ a / a) * ((max K 1 * T ^ 2) * (T ^ (-(e + 1)) / (3 * a / 2))) := by
      rw [hIM]
      gcongr
    _ = _ := by
      rw [← Real.rpow_two T]
      have hexp : 2 * σ + 2 * (a / 4) + 1 = a + (2 + -(e + 1)) := by
        dsimp [e, η]
        ring
      rw [hexp, Real.rpow_add hT, Real.rpow_add hT]
      ring

/-- The exact scalar norm integral after the inversion `t ↦ (q * t)⁻¹`. -/
private theorem integral_gaussianTheta_norm_below_eq_dual {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} {j : Fin 2} (hχ : χ.IsPrimitive) (hχ₁ : χ ≠ 1)
    (hj : χ (-1) = (-1) ^ j.1) {T : ℝ} (hT : 0 < T) (σ : ℝ) :
    (∫ t in Ioo 0 T⁻¹, ‖gaussianTheta j (χ ·) t‖ * t ^ (σ - 1)) =
      (q : ℝ) ^ (1 / 2 - σ) *
        ∫ t in Ioi (T / (q : ℝ)), ‖gaussianTheta j (χ ·) t‖ * t ^ (-σ) := by
  let Q : ℝ := q
  let S := Ioi (T / Q)
  let f (t : ℝ) := (Q * t)⁻¹
  have hQ : 0 < Q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have ht₀ {t : ℝ} (ht : t ∈ S) : 0 < t := (div_pos hT hQ).trans ht
  have hmul_inv (t : ℝ) : Q * f t = t⁻¹ := by
    dsimp [f]
    rw [mul_inv_rev, mul_left_comm, mul_inv_cancel₀ hQ.ne', mul_one]
  have hf₂ (t : ℝ) : f (f t) = t := by
    change (Q * f t)⁻¹ = t
    rw [hmul_inv, inv_inv]
  have hfi : f '' S = Ioo 0 T⁻¹ := by
    ext t
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨inv_pos.mpr (mul_pos hQ (ht₀ hv)), (inv_lt_inv₀ (mul_pos hQ (ht₀ hv)) hT).2
        (by rw [mul_comm]; exact (div_lt_iff₀ hQ).1 hv)⟩
    · intro ht
      refine ⟨f t, (div_lt_iff₀ hQ).2 ?_, hf₂ t⟩
      rw [mul_comm, hmul_inv]
      simpa only [inv_inv] using (inv_lt_inv₀ (inv_pos.mpr hT) ht.1).2 ht.2
  have hderiv (t : ℝ) (ht : t ∈ S) :
      HasDerivWithinAt f (-Q / (Q * t) ^ 2) S t :=
    (hasDerivAt_const_mul Q).hasDerivWithinAt.fun_inv (mul_pos hQ (ht₀ ht)).ne'
  have hinj : InjOn f S := fun x _ y _ hxy ↦ by
    simpa only [hf₂ x, hf₂ y] using congrArg f hxy
  rw [← hfi, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj,
    ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht' := ht₀ ht
  have hJ : |(-Q) / (Q * t) ^ 2| = Q ^ (-1 : ℝ) * t ^ (-2 : ℝ) := by
    rw [abs_div, abs_neg, abs_of_pos hQ, abs_of_nonneg (sq_nonneg _),
      Real.rpow_neg hQ.le, Real.rpow_neg ht'.le, Real.rpow_one, Real.rpow_two]
    field_simp
  change |(-Q) / (Q * t) ^ 2| • (‖gaussianTheta j (χ ·) (f t)‖ * f t ^ (σ - 1)) =
    Q ^ (1 / 2 - σ) * (‖gaussianTheta j (χ ·) t‖ * t ^ (-σ))
  have hFE : √Q * t * ‖gaussianTheta j (χ ·) t‖ = ‖gaussianTheta j (χ ·) (f t)‖ :=
    norm_gaussianTheta_functional_equation hχ₁ hj hχ ht'
  rw [smul_eq_mul, hJ, ← hFE, show f t = (Q * t)⁻¹ from rfl,
    Real.inv_rpow (mul_nonneg hQ.le ht'.le), ← Real.rpow_neg (mul_nonneg hQ.le ht'.le),
    Real.mul_rpow hQ.le ht'.le,
    Real.sqrt_eq_rpow]
  rw [show 1 / 2 - σ = (-1 + 1 / 2) + -(σ - 1) by ring,
    Real.rpow_add hQ, Real.rpow_add hQ,
    show -σ = (-2 + 1) + -(σ - 1) by ring, Real.rpow_add ht', Real.rpow_add ht',
    Real.rpow_one]
  ring

/-- The below-cutoff Mellin integral is bounded by the full weighted dual tail. -/
private theorem norm_integral_gaussianTheta_below_le_dual {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} {j : Fin 2} (hχ : χ.IsPrimitive) (hχ₁ : χ ≠ 1)
    (hj : χ (-1) = (-1) ^ j.1) {T : ℝ} (hT : 0 < T) (hqT : (q : ℝ) ≤ T ^ 2)
    {s : ℂ} (hs : 0 ≤ s.re) :
    ‖∫ t in Ioo 0 T⁻¹, (t : ℂ) ^ (s - 1) • gaussianTheta j (χ ·) t‖ ≤
      (q : ℝ) ^ (1 / 2 - s.re) *
        ∫ t in Ioi T⁻¹, ‖gaussianTheta j (χ ·) t‖ * t ^ (-s.re) := by
  have hQ : 0 < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hsub : T⁻¹ ≤ T / (q : ℝ) := by
    apply (le_div_iff₀ hQ).2
    calc
      T⁻¹ * (q : ℝ) ≤ T⁻¹ * T ^ 2 := mul_le_mul_of_nonneg_left hqT (inv_nonneg.mpr hT.le)
      _ = T := by rw [sq, ← mul_assoc, inv_mul_cancel₀ hT.ne', one_mul]
  have htail : IntegrableOn (fun t : ℝ ↦ ‖gaussianTheta j (χ ·) t‖ * t ^ (-s.re))
      (Ioi T⁻¹) := by
    refine ((integrableOn_exp_neg_Ioi T⁻¹).const_mul
      ((3 * (q : ℝ) * Real.exp 1) * T⁻¹ ^ (-s.re))).mono'
      (by fun_prop [gaussianTheta, gaussianMonomial]) ?_
    apply ae_restrict_of_forall_mem measurableSet_Ioi
    intro t ht
    have ht' : 0 < t := (inv_pos.mpr hT).trans ht
    rw [Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ (3 * (q : ℝ) * Real.exp 1 * Real.exp (-t)) * T⁻¹ ^ (-s.re) :=
        mul_le_mul (norm_gaussianTheta_char_le hχ₁ hj ht')
          (Real.rpow_le_rpow_of_nonpos (inv_pos.mpr hT) ht.le (neg_nonpos.mpr hs))
          (by positivity) (by positivity)
      _ = _ := by ring
  calc
    _ ≤ ∫ t in Ioo 0 T⁻¹, ‖(t : ℂ) ^ (s - 1) • gaussianTheta j (χ ·) t‖ :=
      norm_integral_le_integral_norm _
    _ = ∫ t in Ioo 0 T⁻¹, ‖gaussianTheta j (χ ·) t‖ * t ^ (s.re - 1) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      simp only [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht.1, Complex.sub_re,
        Complex.one_re, mul_comm]
    _ = (q : ℝ) ^ (1 / 2 - s.re) * ∫ t in Ioi (T / (q : ℝ)),
          ‖gaussianTheta j (χ ·) t‖ * t ^ (-s.re) :=
      integral_gaussianTheta_norm_below_eq_dual hχ hχ₁ hj hT s.re
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (setIntegral_mono_set htail
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
          have ht₀ : 0 < t := (inv_pos.mpr hT).trans ht
          positivity) ?_) (by positivity)
      exact Filter.Eventually.of_forall (Ioi_subset_Ioi hsub)

/-- The normalized below-cutoff moment on a dyadic block of primitive characters with
Jacobi coefficients. A fixed upper bound on `s.re` gives one constant across the strip. -/
private theorem sum_sq_gaussianTheta_below_div_le
    (j : Fin 2) {f : ℕ} [NeZero f] (c : ℕ → ℂ) (hc : ∀ n, ‖c n‖ ≤ 1)
    {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∃ C > 0, ∀ {X : ℕ}, 0 < X → ∀ (D : Finset ℕ), D ⊆ Ioc X (2 * X) →
      ∀ (χ : ∀ d : D, DirichletCharacter ℂ (f * d.1)),
      (∀ d, (χ d).IsPrimitive) → (∀ d, χ d ≠ 1) →
      (∀ d, χ d (-1) = (-1) ^ j.1) →
      (∀ (d : D) (n : ℕ), 0 < n → χ d n = c n * J(-(d.1 : ℤ) | n)) →
      ∀ {s : ℂ}, 1 / 2 + a ≤ s.re → s.re ≤ b →
        (∑ d ∈ D.attach, ‖∫ t in Ioo 0 (√(2 * (f : ℝ) * (X : ℝ)))⁻¹,
          (t : ℂ) ^ (s - 1) • gaussianTheta j (χ d ·) t‖ ^ 2) / (X : ℝ) ≤
            C * (X : ℝ) ^ (-3 * a / 4) := by
  obtain ⟨K, hKpos, hK⟩ := sum_sq_weighted_gaussianTheta_jacobiSym_le j ha
  have hf : 0 < (f : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne f))
  refine ⟨K * 2 ^ (b + a / 4 + 1 / 2) * (f : ℝ) ^ (1 - 3 * a / 4), by positivity, ?_⟩
  intro X hX D hD χ hχ hχ₁ hj hcoeff s hs hsb
  let F : ℝ := (f : ℝ) * (X : ℝ)
  let T := √(2 * (f : ℝ) * (X : ℝ))
  let σ := s.re
  let e := 2 * σ + 2 * (a / 4) + 1
  have hx : 0 < (X : ℝ) := Nat.cast_pos.mpr hX
  have hF : 0 < F := mul_pos hf hx
  have hF₁ : 1 ≤ F :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne f)))
      (by exact_mod_cast hX)
  have hT : 0 < T := Real.sqrt_pos.2 (by positivity)
  have heT : T ^ 2 = 2 * F := by
    change (√(2 * (f : ℝ) * (X : ℝ))) ^ 2 = 2 * F
    rw [Real.sq_sqrt (by positivity)]
    dsimp [F]
    ring
  have hXt : ((2 * X : ℕ) : ℝ) ≤ T ^ 2 := by
    simp only [heT, Nat.cast_mul, Nat.cast_ofNat, F]
    have hf₁ : (1 : ℝ) ≤ f := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne f))
    nlinarith only [mul_nonneg (sub_nonneg.mpr hf₁) hx.le]
  let A (d : ℕ) := ∫ t in Ioi T⁻¹,
    ‖gaussianTheta j (fun n ↦ c n * J(-(d : ℤ) | n)) t‖ * t ^ (-σ)
  have hA (d : ℕ) : 0 ≤ A d :=
    integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
      have ht₀ : 0 < t := (inv_pos.mpr hT).trans ht
      positivity)
  have hD' : D ⊆ Ioc 0 (2 * X) := fun d hd ↦ by
    obtain ⟨hd₁, hd₂⟩ := Finset.mem_Ioc.mp (hD hd)
    exact Finset.mem_Ioc.mpr ⟨hX.trans hd₁, hd₂⟩
  have hterm (d : D) :
      ‖∫ t in Ioo 0 T⁻¹, (t : ℂ) ^ (s - 1) • gaussianTheta j (χ d ·) t‖ ^ 2 ≤
        F ^ (1 - 2 * σ) * (A d.1) ^ 2 := by
    obtain ⟨hd₁, hd₂⟩ := Finset.mem_Ioc.mp (hD d.2)
    have hd₀ : 0 < d.1 := hX.trans hd₁
    let : NeZero (f * d.1) := ⟨Nat.ne_of_gt (Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne f)) hd₀)⟩
    have hFd : F ≤ ((f * d.1 : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hd₁.le) hf.le
    have hqT : ((f * d.1 : ℕ) : ℝ) ≤ T ^ 2 := by
      rw [heT, Nat.cast_mul, show 2 * F = (f : ℝ) * (2 * (X : ℝ)) by dsimp [F]; ring]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hd₂) hf.le
    have hθ (t : ℝ) : gaussianTheta j (χ d ·) t =
        gaussianTheta j (fun n ↦ c n * J(-(d.1 : ℤ) | n)) t := by
      unfold gaussianTheta
      exact tsum_congr fun n ↦ congrArg (· * _) (hcoeff d n n.pos)
    have hs₀ : 0 ≤ s.re := by linarith
    have hnorm := norm_integral_gaussianTheta_below_le_dual (s := s) (hχ d) (hχ₁ d) (hj d) hT hqT hs₀
    rw [show (∫ t in Ioi T⁻¹, ‖gaussianTheta j (χ d ·) t‖ * t ^ (-s.re)) = A d.1 by
      simp_rw [hθ]; rfl] at hnorm
    change _ ≤ ((f * d.1 : ℕ) : ℝ) ^ (1 / 2 - σ) * A d.1 at hnorm
    calc
      _ ≤ (F ^ (1 / 2 - σ) * A d.1) ^ 2 := by
        apply pow_le_pow_left₀ (norm_nonneg _)
        exact hnorm.trans (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos hF hFd (by dsimp [σ]; linarith)) (hA d.1))
      _ = _ := by
        rw [mul_pow, ← Real.rpow_mul_natCast hF.le, show (1 / 2 - σ) * (↑(2 : ℕ) : ℝ) =
          1 - 2 * σ by push_cast; ring]
  have hmoment :
      ∑ d ∈ D.attach, ‖∫ t in Ioo 0 T⁻¹,
        (t : ℂ) ^ (s - 1) • gaussianTheta j (χ d ·) t‖ ^ 2 ≤
          F ^ (1 - 2 * σ) * (K * T ^ e) := by
    calc
      _ ≤ ∑ d ∈ D.attach, F ^ (1 - 2 * σ) * (A d.1) ^ 2 :=
        Finset.sum_le_sum fun d _ ↦ hterm d
      _ = F ^ (1 - 2 * σ) * ∑ d ∈ D, (A d) ^ 2 := by
        rw [← Finset.mul_sum]
        exact congrArg (F ^ (1 - 2 * σ) * ·) (Finset.sum_attach D (fun d ↦ A d ^ 2))
      _ ≤ F ^ (1 - 2 * σ) * ∑ d ∈ Ioc 0 (2 * X), (A d) ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hD'
          (fun _ _ _ ↦ sq_nonneg _)) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (hK hT hs hXt c hc) (by positivity)
  have hTe : T ^ e = (2 : ℝ) ^ (σ + a / 4 + 1 / 2) * F ^ (σ + a / 4 + 1 / 2) := by
    rw [show e = (↑(2 : ℕ) : ℝ) * (σ + a / 4 + 1 / 2) by dsimp [e]; push_cast; ring,
      Real.rpow_natCast_mul hT.le, heT, Real.mul_rpow (by norm_num) hF.le]
  change (∑ d ∈ D.attach, ‖∫ t in Ioo 0 T⁻¹,
    (t : ℂ) ^ (s - 1) • gaussianTheta j (χ d ·) t‖ ^ 2) / (X : ℝ) ≤ _
  calc
    _ ≤ (F ^ (1 - 2 * σ) * (K * T ^ e)) / (X : ℝ) :=
      div_le_div_of_nonneg_right hmoment hx.le
    _ = K * 2 ^ (σ + a / 4 + 1 / 2) * F ^ (3 / 2 - σ + a / 4) / (X : ℝ) := by
      rw [hTe, show 3 / 2 - σ + a / 4 = (1 - 2 * σ) + (σ + a / 4 + 1 / 2) by ring,
        Real.rpow_add hF (1 - 2 * σ) (σ + a / 4 + 1 / 2)]
      ring
    _ ≤ K * 2 ^ (b + a / 4 + 1 / 2) * F ^ (1 - 3 * a / 4) / (X : ℝ) := by
      have h₂ : (2 : ℝ) ^ (σ + a / 4 + 1 / 2) ≤ 2 ^ (b + a / 4 + 1 / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp [σ]; linarith)
      have hFe : F ^ (3 / 2 - σ + a / 4) ≤ F ^ (1 - 3 * a / 4) :=
        Real.rpow_le_rpow_of_exponent_le hF₁ (by dsimp [σ]; linarith)
      exact div_le_div_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left h₂ hKpos.le) hFe (by positivity) (by positivity))
        hx.le
    _ = _ := by
      rw [show F ^ (1 - 3 * a / 4) = (f : ℝ) ^ (1 - 3 * a / 4) *
        ((X : ℝ) * (X : ℝ) ^ (-3 * a / 4)) by
          dsimp [F]
          rw [Real.mul_rpow hf.le hx.le, Real.rpow_sub hx, Real.rpow_one,
            show -3 * a / 4 = -(3 * a / 4) by ring, Real.rpow_neg hx.le,
            div_eq_mul_inv (X : ℝ) ((X : ℝ) ^ (3 * a / 4))]]
      field_simp

open DirichletCharacter jacobiSym legendreSym Nat in
private theorem quadTwist_eq_jacobi_of_mod_eight {f d : ℕ} [Fact d.Prime]
    (ψ : DirichletCharacter ℂ f) (hd : d % 8 = 7) (n : ℕ) (hn : 0 < n) :
    quadTwist ψ d n = ψ n * J(-(d : ℤ) | n) := by
  let ⟨k, m, hm, e⟩ := exists_eq_two_pow_mul_odd hn.ne'
  simpa [hm.pos.ne', mul_left, pow_left, at_two, qrSign, mul_right', pow_right, mod_left (-d) 2,
    *, Int.odd_iff.1, jacobiSym.neg, to_jacobiSym, quadratic_reciprocity' hm, ← ZMod.natCast_mod,
    odd_iff, (by omega : d % 2 = 1 ∧ d % 4 = 3)] using quadTwist_apply ψ d n

open DirichletCharacter Nat in
private theorem quadTwist_isPrimitive_of_coprime {f d : ℕ} [NeZero f] [Fact d.Prime]
    (ψ : DirichletCharacter ℂ f) (hψ : ψ.IsPrimitive) (hd₂ : d ≠ 2) (hfd : f.Coprime d) :
    (quadTwist ψ d).IsPrimitive := by
  have h₁ : quadTwist (1 : DirichletCharacter ℂ 1) d ≠ 1 :=
    quadTwist_ne_one _ d hd₂ (Nat.coprime_one_left d)
  have h (B : DirichletCharacter ℂ (f * d)) :=
    (conductor_mul_dvd_lcm_conductor (quadTwist ψ d) B⁻¹).trans (Nat.lcm_dvd_mul ..)
  have hbase := h (quadTwist 1 d)
  have hlegendre := h (ψ.changeLevel ⟨d, rfl⟩)
  have hprime := (@quadTwist 1 1 d _).conductor_dvd_level
  apply (quadTwist ψ d).conductor_dvd_level.antisymm
  have hcancel (A B : DirichletCharacter ℂ (f * d)) : A * B * A⁻¹ = B := by
    rw [mul_comm A B, mul_inv_cancel_right]
  simp_all [quadTwist, dvd_prime Fact.out, eq_one_iff_conductor_eq_one, conductor_inv,
    conductor_changeLevel, IsPrimitive]
  exact hfd.mul_dvd_of_dvd_of_dvd (hfd.dvd_mul_right.mp hbase)
    (hfd.symm.dvd_mul_right.mp hlegendre)

/-- The primes in the dyadic block `(X, 2*X]` that are 7 modulo 8 and coprime to `f`. -/
def thetaTwistPrimeBlock (f X : ℕ) : Finset ℕ :=
  (Ioc X (2 * X)).filter (fun d ↦ d.Prime ∧ d % 8 = 7 ∧ f.Coprime d)

private theorem thetaTwistPrimeBlock_conditions {f X : ℕ} (d : thetaTwistPrimeBlock f X) :
    d.1.Prime ∧ d.1 % 8 = 7 ∧ f.Coprime d.1 := (Finset.mem_filter.mp d.2).2

/-- For a fixed primitive `ψ`, the normalized squared below-cutoff theta–Mellin remainder
over the dyadic prime twists is at most `C * X ^ (-3*a/4)` uniformly on the specified strip. -/
theorem sum_sq_quadTwist_gaussianTheta_below_div_le
    {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f) (hψ : ψ.IsPrimitive)
    (j : Fin 2) (hpar : ψ (-1) = -(-1) ^ j.1) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∃ C > 0, ∀ {X : ℕ}, 0 < X → ∀ {s : ℂ}, 1 / 2 + a ≤ s.re → s.re ≤ b →
      (∑ d ∈ (thetaTwistPrimeBlock f X).attach,
        ‖∫ t in Ioo 0 (√(2 * (f : ℝ) * (X : ℝ)))⁻¹,
          (t : ℂ) ^ (s - 1) •
            gaussianTheta j (@quadTwist f ψ d.1 ⟨(thetaTwistPrimeBlock_conditions d).1⟩ ·) t‖ ^ 2)
          / (X : ℝ) ≤ C * (X : ℝ) ^ (-3 * a / 4) := by
  obtain ⟨C, hC, H⟩ := sum_sq_gaussianTheta_below_div_le j (f := f) (ψ ·) (fun _ ↦ by simp) ha b
  refine ⟨C, hC, ?_⟩
  intro X hX s hs hb
  let D := thetaTwistPrimeBlock f X
  let χ (d : D) := @quadTwist f ψ d.1 ⟨(thetaTwistPrimeBlock_conditions d).1⟩
  have hD : D ⊆ Ioc X (2 * X) := Finset.filter_subset _ _
  refine H hX D hD χ ?_ ?_ ?_ ?_ hs hb
  · intro d
    have hd := thetaTwistPrimeBlock_conditions d
    let : Fact d.1.Prime := ⟨hd.1⟩
    exact quadTwist_isPrimitive_of_coprime ψ hψ (by omega) hd.2.2
  · intro d
    have hd := thetaTwistPrimeBlock_conditions d
    let : Fact d.1.Prime := ⟨hd.1⟩
    exact quadTwist_ne_one ψ d.1 (by omega) hd.2.2
  · intro d
    have hd := thetaTwistPrimeBlock_conditions d
    let : Fact d.1.Prime := ⟨hd.1⟩
    change quadTwist ψ d.1 (-1) = _
    simpa (disch := omega) [hpar, legendreSym.at_neg_one, ↓ZMod.χ₄_nat_three_mod_four]
      using quadTwist_apply ψ d.1 (-1)
  · intro d n hn
    have hd := thetaTwistPrimeBlock_conditions d
    let : Fact d.1.Prime := ⟨hd.1⟩
    exact quadTwist_eq_jacobi_of_mod_eight ψ hd.2.1 n hn
