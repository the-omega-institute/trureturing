/- GID: D5/S3/Analytic/ShiftedXiPoisson/NymanBoundedFourthGapSpectralCorrection
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/NymanBoundedFourthGapSpectralCorrection
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Compute the signed fourth-gap coefficient uniformly at bounded scale for all spectral arguments. -/

import D5.S3.Analytic.ShiftedXiPoisson.NymanBoundedFourthGapCorrection
import D5.S3.Analytic.ShiftedXiPoisson.NymanFourthGapSpectralCorrection

/-! At bounded fourth-gap scale, removing an exponential rate in the
resolvent identity gives a triangular face with the original rates and
the shifted cutoff. Its leading coordinate-area integral supplies the
spectral part of the signed first correction. -/

set_option autoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.NymanBoundedFourthGapSpectralCorrection

open Real Set Finset MeasureTheory
open scoped BigOperators ENNReal

open D5.S3.Geometry.AlphaGeometry.PositiveSimplexGeometryAndMixing
  (chart chart_castSucc chart_last)
open D5.S3.Quantum.Measurement.ConditionalSubentropyGuessingBound
  (simplexCoords simplexCoords_isCompact simplex_volume)
open NymanFiniteGapMovingDepth
  (positiveRemainder positiveRemainder_nonneg positiveRemainder_difference)
open NymanThreeGapSplitting (homogeneous_cons rate)
open NymanFourthGapSpectralCorrection (rate_first_order rate_second_order rate_normalized_le)
open NymanUniformFourthGap (positiveRemainder_eq_simplex_power tetrahedron_volume_real)
open NymanBoundedFourthGapCorrection
  (fourthGap_bounded_lattice_signed_correction sum_weighted_abs_le)
open NymanCriticalPairing (positiveRemainder_perm)

private theorem shifted_face_power {M b c lam x y : ℝ} {k : ℕ}
    (hM : 0 ≤ M) (hb : |b| ≤ M) (hc : |c| ≤ M)
    (hk : 0 < k) (hl : 0 ≤ lam) (hlM : lam ≤ M) (hlk : lam ≤ k)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y ≤ 1) :
    let slack := 1 - (x + y)
    let A := b * x + c * y - lam * slack
    let z := x * rate b k + y * rate c k + slack * (1 - lam / k)
    |z ^ (k + 1) - exp A| ≤
      (4 * M ^ 2 * exp (2*M) + (M + M^2*exp M) * exp M) / (k : ℝ) := by
  dsimp only
  let slack := 1 - (x + y)
  let A := b * x + c * y - lam * slack
  let z := x * rate b k + y * rate c k + slack * (1 - lam / k)
  let u := exp (A / k)
  let C := M ^ 2 * exp M
  change |z ^ (k + 1) - exp A| ≤ _
  have hs : 0 ≤ slack := sub_nonneg.mpr hxy
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hA : |A| ≤ M := by
    calc
      _ ≤ (|b*x| + |c*y|) + |lam*slack| := (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ M*x + M*y + M*slack := by
        rw [abs_mul, abs_mul, abs_of_nonneg hx, abs_of_nonneg hy,
          abs_of_nonneg (mul_nonneg hl hs)]
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hb hx)
          (mul_le_mul_of_nonneg_right hc hy)) (mul_le_mul_of_nonneg_right hlM hs)
      _ = _ := by dsimp [slack]; ring
  have hA1 : A ≤ M := (le_abs_self _).trans hA
  have hr : 0 ≤ 1 - lam / (k : ℝ) := sub_nonneg.mpr ((div_le_one hk0).2 hlk)
  have hr1 : 1 - lam / (k : ℝ) ≤ 1 := sub_le_self _ (div_nonneg hl hk0.le)
  have hz0 : 0 ≤ z := by dsimp [z, rate]; positivity
  have hzCap : z ≤ exp (M / k) := by
    have h1 : 1 ≤ exp (M / (k : ℝ)) := one_le_exp (by positivity)
    have hB := exp_le_exp.mpr (div_le_div_of_nonneg_right ((le_abs_self b).trans hb) hk0.le)
    have hC := exp_le_exp.mpr (div_le_div_of_nonneg_right ((le_abs_self c).trans hc) hk0.le)
    calc
      _ ≤ (x * exp (M / k) + y * exp (M / k)) + slack * exp (M / k) :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left hB hx)
          (mul_le_mul_of_nonneg_left hC hy)) (mul_le_mul_of_nonneg_left (hr1.trans h1) hs)
      _ = _ := by dsimp [slack]; ring
  have huCap : u ≤ exp (M / k) := exp_le_exp.mpr (div_le_div_of_nonneg_right hA1 hk0.le)
  have herr (d : ℝ) (hd : |d| ≤ M) : |rate d k - 1 - d / (k : ℝ)| ≤ C / (k : ℝ)^2 := by
    refine (rate_second_order d hk).trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hd 2)
      (exp_le_exp.mpr hd) (exp_nonneg _) (sq_nonneg _)
  have hze : |z - (1 + A / (k : ℝ))| ≤ C / (k : ℝ)^2 := by
    rw [show z - (1 + A / (k : ℝ)) =
      x * (rate b k - 1 - b / (k : ℝ)) + y * (rate c k - 1 - c / (k : ℝ)) by
      dsimp [z, slack, A]; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hx, abs_of_nonneg hy]
    calc
      _ ≤ x * (C / (k : ℝ)^2) + y * (C / (k : ℝ)^2) :=
        add_le_add (mul_le_mul_of_nonneg_left (herr _ hb) hx)
          (mul_le_mul_of_nonneg_left (herr _ hc) hy)
      _ = (x+y) * (C / (k : ℝ)^2) := by ring
      _ ≤ _ := mul_le_of_le_one_left (by dsimp [C]; positivity) hxy
  have hue : |u - (1 + A / (k : ℝ))| ≤ C / (k : ℝ)^2 := by
    convert herr A hA using 1
    dsimp [u, rate]
    ring_nf
  have hzu : |z-u| ≤ 2*C / (k : ℝ)^2 := by
    refine (abs_sub_le z (1 + A / (k : ℝ)) u).trans ?_
    rw [abs_sub_comm (1 + A / (k : ℝ)) u]
    exact (add_le_add hze hue).trans_eq (by ring)
  have hmax : max |z| |u| ≤ exp (M / k) := by
    rw [abs_of_nonneg hz0, abs_of_pos (exp_pos (A/k))]
    exact max_le hzCap huCap
  have hmaxpow : max |z| |u| ^ k ≤ exp M := by
    refine (pow_le_pow_left₀ ((abs_nonneg _).trans (le_max_left _ _)) hmax k).trans_eq ?_
    rw [← exp_nat_mul, show (k : ℝ) * (M/k) = M by field_simp]
  have hstep : |z ^ (k + 1) - u ^ (k + 1)| ≤ 4*M^2*exp (2*M) / (k : ℝ) := by
    refine (abs_pow_sub_pow_le z u (k+1)).trans ?_
    simp only [Nat.add_sub_cancel, Nat.cast_succ]
    calc
      _ ≤ (2*C / (k : ℝ)^2) * ((k : ℝ)+1) * exp M :=
        mul_le_mul (mul_le_mul_of_nonneg_right hzu (by positivity)) hmaxpow
          (pow_nonneg ((abs_nonneg _).trans (le_max_left _ _)) _) (by dsimp [C]; positivity)
      _ ≤ (2*C / (k : ℝ)^2) * (2*(k : ℝ)) * exp M := by
        apply mul_le_mul_of_nonneg_right _ (exp_nonneg _)
        exact mul_le_mul_of_nonneg_left (by linarith) (by dsimp [C]; positivity)
      _ = _ := by rw [show 2*M = M+M by ring, exp_add]; dsimp [C]; field_simp; ring
  have huExact : u ^ (k + 1) = exp A * u := by
    rw [pow_succ, show u ^ k = exp A by dsimp [u]; rw [← exp_nat_mul]; congr 1; field_simp]
  have huPerturb : |u ^ (k + 1) - exp A| ≤ (M+C)*exp M / (k : ℝ) := by
    have huBound : |u - 1| ≤ (M + C) / (k : ℝ) := by
      refine (rate_first_order A hk).trans ?_
      apply div_le_div_of_nonneg_right _ hk0.le
      exact add_le_add hA (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hA 2)
        (exp_le_exp.mpr hA) (exp_nonneg _) (sq_nonneg _))
    rw [huExact, ← mul_sub_one, abs_mul, abs_of_pos (exp_pos _)]
    exact (mul_le_mul (exp_le_exp.mpr hA1) huBound (abs_nonneg _) (exp_nonneg M)).trans_eq (by ring)
  exact (abs_sub_le _ _ _).trans ((add_le_add hstep huPerturb).trans_eq (by dsimp [C]; ring))

private theorem abs_setIntegral_le_const_mul {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    {S : Set (Fin n → ℝ)} (hS : IsCompact S) (hf : IntegrableOn f S)
    {C : ℝ} (hC : ∀ x ∈ S, |f x| ≤ C) :
    |∫ x in S, f x| ≤ C * (volume S).toReal := by
  calc
    _ ≤ ∫ x in S, |f x| := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (μ := volume.restrict S) f)
    _ ≤ ∫ _ : Fin n → ℝ in S, C :=
      setIntegral_mono_on hf.abs
        (continuous_const.continuousOn.integrableOn_compact hS) hS.measurableSet hC
    _ = _ := by rw [setIntegral_const, measureReal_def, smul_eq_mul, mul_comm]

private theorem face_power_identity (k : ℕ) (x y r : ℝ) :
    positiveRemainder [x, y, r] k 0 =
      ((k : ℝ) + 1) * ((k : ℝ) + 2) *
        ∫ t : Fin 2 → ℝ in simplexCoords 3,
          (x * t 0 + y * t 1 + r * (1 - (t 0 + t 1))) ^ k := by
  let a : Fin 3 → ℝ := ![x, y, r]
  have ha : List.ofFn a = [x, y, r] := by simp [a, List.ofFn_succ]
  have hchart (t : Fin 2 → ℝ) : (∑ i, a i * chart (n := 3) t i) =
      x * t 0 + y * t 1 + r * (1 - (t 0 + t 1)) := by
    rw [Fin.sum_univ_castSucc, chart_last (m := 2)]
    simp [a, chart_castSucc, Fin.sum_univ_two]
  have hfactor : (((2 + k).factorial : ℝ) / k.factorial) =
      ((k : ℝ) + 1) * ((k : ℝ) + 2) := by
    rw [show 2 + k = (k + 1) + 1 by omega]
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  simpa only [ha, hchart, hfactor] using positiveRemainder_eq_simplex_power 2 k a

private theorem shifted_face_zero {M b c lam : ℝ} {k : ℕ}
    (hM : 0 ≤ M) (hb : |b| ≤ M) (hc : |c| ≤ M) (hk : 0 < k)
    (hl : 0 ≤ lam) (hlM : lam ≤ M) (hlk : lam ≤ k) :
    let F := ∫ t : Fin 2 → ℝ in simplexCoords 3,
      exp (b * t 0 + c * t 1 - lam * (1 - (t 0 + t 1)))
    let C := 4 * M ^ 2 * exp (2 * M) + (M + M ^ 2 * exp M) * exp M
    |positiveRemainder [rate b k, rate c k, 1 - lam / k] (k + 1) 0 / (k : ℝ)^2 - F| ≤
      (6 * C + 11 * exp M / 2) / (k : ℝ) ∧ |F| ≤ exp M / 2 := by
  dsimp only
  let r := 1 - lam / (k : ℝ)
  let E := fun t : Fin 2 → ℝ => exp (b * t 0 + c * t 1 - lam * (1 - (t 0 + t 1)))
  let P := fun t : Fin 2 → ℝ => (rate b k * t 0 + rate c k * t 1 +
    r * (1 - (t 0 + t 1))) ^ (k + 1)
  let C := 4 * M ^ 2 * exp (2 * M) + (M + M ^ 2 * exp M) * exp M
  let N := ((k : ℝ) + 2) * ((k : ℝ) + 3) / (k : ℝ) ^ 2
  change |positiveRemainder [rate b k, rate c k, r] (k + 1) 0 / (k : ℝ)^2 -
      (∫ t in simplexCoords 3, E t)| ≤ (6 * C + 11 * exp M / 2) / (k : ℝ) ∧
    |∫ t in simplexCoords 3, E t| ≤ exp M / 2
  have hv : (volume (simplexCoords 3)).toReal = 1 / 2 := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, simplex_volume]
    norm_num [Nat.factorial, ENNReal.toReal_inv]
  have hEint : IntegrableOn E (simplexCoords 3) := by
    have hcE : Continuous E := by unfold E; fun_prop
    exact hcE.continuousOn.integrableOn_compact (simplexCoords_isCompact 3)
  have hPint : IntegrableOn P (simplexCoords 3) := by
    have hcP : Continuous P := by unfold P; fun_prop
    exact hcP.continuousOn.integrableOn_compact (simplexCoords_isCompact 3)
  have hcoords (t : Fin 2 → ℝ) (ht : t ∈ simplexCoords 3) :
      0 ≤ t 0 ∧ 0 ≤ t 1 ∧ t 0 + t 1 ≤ 1 := by
    refine ⟨ht.1 0, ht.1 1, ?_⟩
    have hsum : (∑ i : Fin 2, t i) ≤ 1 := ht.2
    simpa only [Fin.sum_univ_two] using hsum
  have hE : |∫ t in simplexCoords 3, E t| ≤ exp M / 2 := by
    have h := abs_setIntegral_le_const_mul (simplexCoords_isCompact 3) hEint
      (C := exp M) (fun t ht => by
        obtain ⟨hx, hy, hxy⟩ := hcoords t ht
        dsimp [E]
        rw [abs_of_pos (exp_pos _)]
        apply exp_le_exp.mpr
        nlinarith [mul_le_mul_of_nonneg_right ((le_abs_self b).trans hb) hx,
          mul_le_mul_of_nonneg_right ((le_abs_self c).trans hc) hy,
          mul_nonneg hl (sub_nonneg.mpr hxy),
          mul_le_mul_of_nonneg_left hxy hM])
    rw [hv] at h
    exact h.trans_eq (by ring)
  have hclose : |(∫ t in simplexCoords 3, P t) - (∫ t in simplexCoords 3, E t)| ≤
      C / (2 * (k : ℝ)) := by
    rw [← integral_sub hPint hEint]
    have he := abs_setIntegral_le_const_mul (simplexCoords_isCompact 3)
      (hPint.sub hEint) (C := C / (k : ℝ)) (fun t ht => by
        obtain ⟨hx, hy, hxy⟩ := hcoords t ht
        simp only [Pi.sub_apply]
        simpa only [P, E, r, C, mul_comm (t 0), mul_comm (t 1),
          mul_comm (1 - (t 0 + t 1))] using
          shifted_face_power hM hb hc hk hl hlM hlk hx hy hxy)
    rw [hv] at he
    exact he.trans_eq (by ring)
  refine ⟨?_, hE⟩
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hkOne : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hn : N = 1 + (5 + 6 / (k : ℝ)) / (k : ℝ) := by
    dsimp [N]
    field_simp
    ring
  have hdelta : |N - 1| ≤ 11 / (k : ℝ) := by
    rw [hn, add_sub_cancel_left, abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right (by
      linarith [(div_le_self (by norm_num : (0 : ℝ) ≤ 6) hkOne)]) hkR.le
  have hN : |N| ≤ 12 := by
    calc
      _ ≤ |N - 1| + |(1 : ℝ)| := by simpa using abs_add_le (N - 1) (1 : ℝ)
      _ ≤ 11 / (k : ℝ) + 1 := by simpa using add_le_add_right hdelta (1 : ℝ)
      _ ≤ _ := by linarith [div_le_self (by norm_num : (0 : ℝ) ≤ 11) hkOne]
  have heq : positiveRemainder [rate b k, rate c k, r] (k + 1) 0 / (k : ℝ)^2 =
      N * ∫ t in simplexCoords 3, P t := by
    rw [face_power_identity]
    simp only [P, N, Nat.cast_add, Nat.cast_one]
    ring
  rw [heq]
  have hsplit : N * (∫ t in simplexCoords 3, P t) - (∫ t in simplexCoords 3, E t) =
      N * ((∫ t in simplexCoords 3, P t) - (∫ t in simplexCoords 3, E t)) +
        (N - 1) * (∫ t in simplexCoords 3, E t) := by ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact (add_le_add (mul_le_mul hN hclose (abs_nonneg _) (by norm_num))
    (mul_le_mul hdelta hE (abs_nonneg _) (by positivity))).trans_eq (by ring)
private theorem signed_resolvent_transfer
    {k q x alpha X U Y I L F delta eU eY eRate dRate iBound tBound : ℝ}
    (hk : 0 < k) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hdelta : 0 < delta) (hfloor : delta ≤ 1 + q * (x - 1))
    (hlink : (1 + q * (x - 1)) * X = U - q * Y / k)
    (hU : |U - (I + L / k)| ≤ eU / k ^ 2)
    (hY : |Y - F| ≤ eY / k)
    (hRate : |x - 1 - alpha / k| ≤ eRate / k ^ 2)
    (hdRate : |x - 1| ≤ dRate / k)
    (hi : |I| ≤ iBound) (ht : |L - q * (alpha * I + F)| ≤ tBound) :
    |X - (I + (L - q * (alpha * I + F)) / k)| ≤
      ((eU + eY + eRate * iBound + dRate * tBound) / delta) / k ^ 2 := by
  let T := L - q * (alpha * I + F)
  let H := 1 + q * (x - 1)
  have hH : 0 < H := hdelta.trans_le hfloor
  have hid : H * (X - (I + T / k)) =
      (U - (I + L / k)) - q * (Y - F) / k -
        q * (x - 1 - alpha / k) * I - q * (x - 1) * (T / k) := by
    rw [mul_sub]
    change (1 + q * (x - 1)) * X - _ = _
    rw [hlink]
    dsimp [H, T]
    ring
  have hqmul (z upper : ℝ) (hz : |z| ≤ upper) : |q * z| ≤ upper := by
    rw [abs_mul, abs_of_nonneg hq]
    exact (mul_le_of_le_one_left (abs_nonneg z) hq1).trans hz
  have hface : |q * (Y - F) / k| ≤ eY / k ^ 2 := by
    rw [abs_div, abs_of_pos hk]
    refine (div_le_div_of_nonneg_right (hqmul _ _ hY) hk.le).trans_eq ?_
    ring
  have hlinear : |q * (x - 1 - alpha / k) * I| ≤ eRate * iBound / k ^ 2 := by
    rw [abs_mul]
    refine (mul_le_mul (hqmul _ _ hRate) hi (abs_nonneg _) ((abs_nonneg _).trans hRate)).trans_eq ?_
    ring
  have hcross : |q * (x - 1) * (T / k)| ≤ dRate * tBound / k ^ 2 := by
    rw [abs_mul, abs_div, abs_of_pos hk]
    refine (mul_le_mul (hqmul _ _ hdRate) (div_le_div_of_nonneg_right ht hk.le)
      (div_nonneg (abs_nonneg _) hk.le) ((abs_nonneg _).trans hdRate)).trans_eq ?_
    ring
  have hsum :
      H * |X - (I + T / k)| ≤ (eU + eY + eRate * iBound + dRate * tBound) / k ^ 2 := by
    rw [← abs_of_pos hH, ← abs_mul, hid]
    calc
      _ ≤ |(U - (I + L / k)) - q * (Y - F) / k - q * (x - 1 - alpha / k) * I| +
          |q * (x - 1) * (T / k)| := abs_sub _ _
      _ ≤ |(U - (I + L / k)) - q * (Y - F) / k| + |q * (x - 1 - alpha / k) * I| +
          |q * (x - 1) * (T / k)| := by gcongr; exact abs_sub _ _
      _ ≤ (|U - (I + L / k)| + |q * (Y - F) / k|) + |q * (x - 1 - alpha / k) * I| +
          |q * (x - 1) * (T / k)| := by gcongr; exact abs_sub _ _
      _ ≤ (eU / k ^ 2 + eY / k ^ 2) + eRate * iBound / k ^ 2 + dRate * tBound / k ^ 2 :=
        add_le_add (add_le_add (add_le_add hU hface) hlinear) hcross
      _ = _ := by ring
  have hsum' := (mul_le_mul_of_nonneg_right hfloor (abs_nonneg (X - (I + T / k)))).trans hsum
  have hdivide := (le_div_iff₀ hdelta).2 (by simpa only [mul_comm delta] using hsum')
  exact hdivide.trans_eq (by ring)

private theorem normalized_cons_step (x : ℝ) (tail : List ℝ) (n : ℕ)
    (ht : ∀ u ∈ x :: tail, 0 ≤ u) (s : ℝ) (hs : 0 ≤ s) :
    let q := s / (1 + s)
    (1 + q * (x - 1)) * ((1 + s) * positiveRemainder (x :: tail) n s) =
      positiveRemainder (x :: tail) n 0 -
        q * ((1 + s) * positiveRemainder tail (n + 1) s) := by
  dsimp only
  have h := positiveRemainder_difference (x :: tail) ht s hs n
  rw [positiveRemainder.eq_3] at h
  have hs1 : 0 < 1 + s := by positivity
  have hq : (s / (1 + s)) * (1 + s) = s := div_mul_cancel₀ _ hs1.ne'
  calc
    _ = (1 + s * x) * positiveRemainder (x :: tail) n s := by
      rw [← mul_assoc, add_mul, mul_assoc (s / (1 + s)), mul_comm (x - 1),
        ← mul_assoc (s / (1 + s)), hq]
      ring
    _ = _ := by
      rw [← mul_assoc (s / (1 + s)), hq]
      linarith

private theorem rate_floor (a : ℝ) {k : ℕ} (hk : 0 < k) {q : ℝ}
    (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    exp (-|a|) ≤ 1 + q * (rate a k - 1) := by
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h0 : (0 : ℝ) < k := by exact_mod_cast hk
  have ha : |a / (k : ℝ)| ≤ |a| := by
    rw [abs_div, abs_of_pos h0]
    exact div_le_self (abs_nonneg _) h1
  have hlo : exp (-|a|) ≤ rate a k := by
    apply exp_le_exp.mpr
    linarith [neg_abs_le (a / (k : ℝ))]
  have hone : exp (-|a|) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))
  calc
    _ = (1 - q) * exp (-|a|) + q * exp (-|a|) := by ring
    _ ≤ (1 - q) * 1 + q * rate a k :=
      add_le_add (mul_le_mul_of_nonneg_left hone (sub_nonneg.mpr hq1))
        (mul_le_mul_of_nonneg_left hlo hq)
    _ = _ := by ring

private theorem shifted_pair_spectral_cap {M c r s : ℝ} {k n : ℕ} (hk : 0 < k) (hn : n ≤ k + 2)
    (hM : 0 ≤ M) (hc : |c| ≤ M) (hr : 0 ≤ r) (hr1 : r ≤ 1) (hs : 0 ≤ s) :
    |(1 + s) * positiveRemainder [rate c k, r] n s| ≤
      5 * exp (4 * M) * (k : ℝ) := by
  have h0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hpos : ∀ u ∈ [rate c k, r], 0 ≤ u := by simp [rate, exp_nonneg, hr]
  have hpow (i : ℕ) (hi : i ≤ n) : rate c k ^ i ≤ exp (3 * M) := by
    unfold rate
    rw [← exp_nat_mul]
    apply exp_le_exp.mpr
    have hiR : (i : ℝ) ≤ 3 * k := by
      have hit : i ≤ k + 2 := hi.trans hn
      have h := (show (i : ℝ) ≤ ((k + 2 : ℕ) : ℝ) by exact_mod_cast hit)
      push_cast at h
      linarith
    calc
      _ ≤ (i : ℝ) * (M / (k : ℝ)) := by gcongr; exact (le_abs_self c).trans hc
      _ ≤ 3 * (k : ℝ) * (M / (k : ℝ)) :=
        mul_le_mul_of_nonneg_right hiR (by positivity)
      _ = _ := by field_simp
  have hzero : positiveRemainder [rate c k, r] n 0 ≤
      (5 * (k : ℝ)) * exp (3 * M) := by
    rw [homogeneous_cons]
    calc
      _ ≤ ∑ _ ∈ range (n + 1), exp (3 * M) := by
        apply sum_le_sum
        intro i hi
        have him := Nat.le_of_lt_succ (mem_range.mp hi)
        rw [NymanTwoGapSplitting.singleton]
        simp only [zero_mul, add_zero, inv_one, mul_one]
        exact (mul_le_mul (hpow i him) (pow_le_one₀ hr hr1)
          (pow_nonneg hr _) (exp_nonneg _)).trans_eq (mul_one _)
      _ = ((n : ℝ) + 1) * exp (3 * M) := by
        simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      _ ≤ _ := by
        have hnR : (n : ℝ) ≤ (k : ℝ) + 2 := by exact_mod_cast hn
        exact mul_le_mul_of_nonneg_right (by linarith) (exp_nonneg _)
  rw [abs_of_nonneg (mul_nonneg (by positivity)
    (positiveRemainder_nonneg _ hpos s hs _))]
  calc
    _ ≤ exp |c| * positiveRemainder [rate c k, r] n 0 :=
      rate_normalized_le c hk [r] (by simp [hr]) _ hs
    _ ≤ exp M * ((5 * (k : ℝ)) * exp (3 * M)) :=
      mul_le_mul (exp_le_exp.mpr hc) hzero
        (positiveRemainder_nonneg _ hpos 0 le_rfl _) (exp_nonneg M)
    _ = _ := by rw [show 4 * M = M + 3 * M by ring, exp_add]; ring

private theorem scaled_cons_step (x : ℝ) (tail : List ℝ) (n : ℕ) {d s : ℝ}
    (hd : d ≠ 0) (ht : ∀ u ∈ x :: tail, 0 ≤ u) (hs : 0 ≤ s) :
    let q := s / (1 + s)
    (1 + q * (x - 1)) * ((1 + s) * positiveRemainder (x :: tail) n s / d) =
      positiveRemainder (x :: tail) n 0 / d -
        q * ((1 + s) * positiveRemainder tail (n + 1) s) / d := by
  dsimp only
  have h := normalized_cons_step x tail n ht s hs
  dsimp only at h
  field_simp [hd] at h ⊢
  linear_combination h

private theorem rate_displacement_cap {M a : ℝ} {k : ℕ} (hk : 0 < k) (ha : |a| ≤ M) :
    |rate a k - 1| ≤ (M + M ^ 2 * exp M) / (k : ℝ) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  refine (rate_first_order a hk).trans (div_le_div_of_nonneg_right ?_ hkR.le)
  exact add_le_add ha (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ha 2)
    (exp_le_exp.mpr ha) (exp_nonneg _) (sq_nonneg _))

private theorem shifted_face_spectral {M b c lam s : ℝ} {k : ℕ}
    (hM : 0 ≤ M) (hb : |b| ≤ M) (hc : |c| ≤ M) (hk : 0 < k)
    (hl : 0 ≤ lam) (hlM : lam ≤ M) (hlk : lam ≤ k) (hs : 0 ≤ s) :
    let F := ∫ t : Fin 2 → ℝ in simplexCoords 3,
      exp (b * t 0 + c * t 1 - lam * (1 - (t 0 + t 1)))
    let C := 4 * M ^ 2 * exp (2 * M) + (M + M ^ 2 * exp M) * exp M
    let D := M + M ^ 2 * exp M
    |(1 + s) * positiveRemainder [rate b k, rate c k, 1 - lam / k] (k + 1) s /
          (k : ℝ)^2 - F| ≤
      ((6 * C + 11 * exp M / 2 + D * (exp M / 2) + 5 * exp (4 * M)) /
        exp (-|b|)) / (k : ℝ) ∧ |F| ≤ exp M / 2 := by
  dsimp only
  let F := ∫ t : Fin 2 → ℝ in simplexCoords 3,
    exp (b * t 0 + c * t 1 - lam * (1 - (t 0 + t 1)))
  let C := 4 * M ^ 2 * exp (2 * M) + (M + M ^ 2 * exp M) * exp M
  let D := M + M ^ 2 * exp M
  obtain ⟨hzero, hF⟩ := shifted_face_zero hM hb hc hk hl hlM hlk
  refine ⟨?_, hF⟩
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  let r := 1 - lam / (k : ℝ)
  let q := s / (1 + s)
  let H := 1 + q * (rate b k - 1)
  let Y := (1 + s) * positiveRemainder [rate b k, rate c k, r] (k + 1) s / (k : ℝ) ^ 2
  let Z := positiveRemainder [rate b k, rate c k, r] (k + 1) 0 / (k : ℝ) ^ 2
  let W := (1 + s) * positiveRemainder [rate c k, r] (k + 2) s
  have hq : 0 ≤ q := by unfold q; positivity
  have hq1 : q ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hfloor : exp (-|b|) ≤ H := rate_floor b hk hq hq1
  have hH : 0 < H := (exp_pos _).trans_le hfloor
  have hr : 0 ≤ r := sub_nonneg.mpr ((div_le_one hkR).mpr hlk)
  have hr1 : r ≤ 1 := sub_le_self _ (div_nonneg hl hkR.le)
  have hp : ∀ u ∈ [rate b k, rate c k, r], 0 ≤ u := by simp [rate, exp_nonneg, hr]
  have hlink : H * Y = Z - q * W / (k : ℝ) ^ 2 := by
    exact scaled_cons_step (rate b k) [rate c k, r] (k + 1) (pow_ne_zero _ hkR.ne') hp hs
  have hstep : H * (Y - F) = (Z - F) - q * (rate b k - 1) * F - q * W / (k : ℝ) ^ 2 := by
    rw [mul_sub, hlink]
    unfold H
    ring
  have hrate : |q * (rate b k - 1) * F| ≤ (D * (exp M / 2)) / (k : ℝ) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hq]
    have hB := (mul_le_of_le_one_left (abs_nonneg (rate b k - 1)) hq1).trans
      (rate_displacement_cap hk hb)
    exact (mul_le_mul hB hF (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hpair : |q * W / (k : ℝ) ^ 2| ≤ (5 * exp (4 * M)) / (k : ℝ) := by
    rw [abs_div, abs_of_nonneg (sq_nonneg (k : ℝ)), abs_mul, abs_of_nonneg hq]
    have hW : |W| ≤ 5 * exp (4 * M) * (k : ℝ) :=
      shifted_pair_spectral_cap (n := k + 2) hk (by omega) hM hc hr hr1 hs
    have hqW := (mul_le_of_le_one_left (abs_nonneg W) hq1).trans hW
    exact (div_le_div_of_nonneg_right hqW (sq_nonneg _)).trans_eq (by field_simp)
  have hbound : H * |Y - F| ≤
      (6 * C + 11 * exp M / 2 + D * (exp M / 2) + 5 * exp (4 * M)) / (k : ℝ) := by
    rw [← abs_of_pos hH, ← abs_mul, hstep]
    calc
      _ ≤ |(Z - F) - q * (rate b k - 1) * F| + |q * W / (k : ℝ) ^ 2| := abs_sub _ _
      _ ≤ (|Z - F| + |q * (rate b k - 1) * F|) + |q * W / (k : ℝ) ^ 2| :=
        add_le_add (abs_sub (Z - F) (q * (rate b k - 1) * F)) le_rfl
      _ ≤ _ := (add_le_add (add_le_add hzero hrate) hpair).trans_eq (by ring)
  have hm := (mul_le_mul_of_nonneg_right hfloor (abs_nonneg (Y - F))).trans hbound
  have hd : |Y - F| ≤
      ((6 * C + 11 * exp M / 2 + D * (exp M / 2) + 5 * exp (4 * M)) / (k : ℝ)) /
        exp (-|b|) := (le_div_iff₀ (exp_pos _)).2 (by simpa only [mul_comm] using hm)
  exact hd.trans_eq (by ring)

private theorem tetrahedron_integral_caps (a : Fin 3 → ℝ) {lam M : ℝ}
    (ha : ∀ i, |a i| ≤ M) (hl : 0 ≤ lam) (hlM : lam ≤ M) :
    let A := fun t : Fin 3 → ℝ => (∑ i, t i * a i) - lam * (1 - ∑ i, t i)
    let Q := fun t : Fin 3 → ℝ => ((∑ i, t i * (a i)^2) - (A t)^2) / 2
    |∫ t in simplexCoords 4, exp (A t)| ≤ exp M / 6 ∧
      |∫ t in simplexCoords 4, exp (A t) * (6 + Q t)| ≤ exp M * (6 + M^2) / 6 := by
  dsimp only
  let A := fun t : Fin 3 → ℝ => (∑ i, t i * a i) - lam * (1 - ∑ i, t i)
  let Q := fun t : Fin 3 → ℝ => ((∑ i, t i * (a i)^2) - (A t)^2) / 2
  have hA (t : Fin 3 → ℝ) (ht : t ∈ simplexCoords 4) : |A t| ≤ M := by
    let w : ℝ := ∑ i, t i
    have hw : w ≤ 1 := ht.2
    have hslack : 0 ≤ 1 - w := sub_nonneg.mpr hw
    change |(∑ i, t i * a i) - lam * (1 - w)| ≤ M
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (mul_nonneg hl hslack)]
    have hweighted := sum_weighted_abs_le ht.1 ha
    change |∑ i, t i * a i| ≤ w * M at hweighted
    exact (add_le_add hweighted (mul_le_mul_of_nonneg_right hlM hslack)).trans_eq (by ring)
  have hQ (t : Fin 3 → ℝ) (ht : t ∈ simplexCoords 4) : |Q t| ≤ M ^ 2 := by
    have ha2 (i : Fin 3) : |(a i)^2| ≤ M ^ 2 := by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (a i)]
      exact pow_le_pow_left₀ (abs_nonneg _) (ha i) 2
    have hsum := sum_weighted_abs_le ht.1 ha2
    have hR := hsum.trans (mul_le_of_le_one_left (sq_nonneg M)
      (show (∑ i : Fin 3, t i) ≤ 1 from ht.2))
    have hA2 : |(A t)^2| ≤ M ^ 2 := by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (A t)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hA t ht) 2
    dsimp only [Q]
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact (div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add hR hA2))
      (by norm_num)).trans_eq (by ring)
  have hE : Continuous (fun t => exp (A t)) := by unfold A; fun_prop
  have hB : Continuous (fun t => exp (A t) * (6 + Q t)) := by unfold Q A; fun_prop
  have hpoint (t : Fin 3 → ℝ) (ht : t ∈ simplexCoords 4) : |exp (A t)| ≤ exp M := by
    rw [abs_of_pos (exp_pos _)]
    exact exp_le_exp.mpr ((le_abs_self _).trans (hA t ht))
  have hpointB (t : Fin 3 → ℝ) (ht : t ∈ simplexCoords 4) :
      |exp (A t) * (6 + Q t)| ≤ exp M * (6 + M ^ 2) := by
    rw [abs_mul]
    apply mul_le_mul (hpoint t ht) _ (abs_nonneg _) (exp_nonneg _)
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]
    exact add_le_add le_rfl (hQ t ht)
  have hS := simplexCoords_isCompact 4
  have hEI := abs_setIntegral_le_const_mul hS (hE.continuousOn.integrableOn_compact hS) hpoint
  have hBI := abs_setIntegral_le_const_mul hS (hB.continuousOn.integrableOn_compact hS) hpointB
  rw [tetrahedron_volume_real] at hEI hBI
  exact ⟨hEI.trans_eq (by ring), hBI.trans_eq (by ring)⟩

/-- The first signed correction of the bounded-scale fourth gap, uniform in the
nonnegative spectral argument. The face uses coordinate area at the original rates. -/
theorem fourthGap_bounded_spectral_signed_correction (a : Fin 3 → ℝ) (cutoff : ℝ)
    (hcutoff : 0 ≤ cutoff) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (lam s : ℝ), 0 < k →
      0 ≤ lam → lam ≤ cutoff → lam ≤ k → 0 ≤ s →
      let r := 1 - lam / (k : ℝ)
      let A := fun t : Fin 3 → ℝ => (∑ i, t i * a i) - lam * (1 - ∑ i, t i)
      let B := fun t : Fin 3 → ℝ => ((∑ i, t i * (a i)^2) - (A t)^2) / 2
      let I := ∫ t in simplexCoords 4, exp (A t)
      let L := ∫ t in simplexCoords 4, exp (A t) * (6 + B t)
      let F := ∫ t : Fin 2 → ℝ in simplexCoords 3,
        exp (a 1 * t 0 + a 2 * t 1 - lam * (1 - (t 0 + t 1)))
      let q := s / (1 + s)
      |(1 + s) * positiveRemainder [r, rate (a 0) k, rate (a 1) k, rate (a 2) k] k s /
        (k : ℝ)^3 - (I + (L - q * (a 0 * I + F)) / (k : ℝ))| ≤ C / (k : ℝ)^2 := by
  let M := cutoff + ∑ i, |a i|
  have hsum : 0 ≤ ∑ i, |a i| := sum_nonneg fun _ _ => abs_nonneg _
  have hM : 0 ≤ M := add_nonneg hcutoff hsum
  have ha (i : Fin 3) : |a i| ≤ M := by
    have hi := single_le_sum (f := fun j => |a j|) (fun _ _ => abs_nonneg _) (mem_univ i)
    exact hi.trans (le_add_of_nonneg_left hcutoff)
  let Cface := 4 * M ^ 2 * exp (2 * M) + (M + M ^ 2 * exp M) * exp M
  let D := M + M ^ 2 * exp M
  let E := M ^ 2 * exp M
  let Yerr := (6 * Cface + 11 * exp M / 2 + D * (exp M / 2) + 5 * exp (4 * M)) /
    exp (-|a 1|)
  let Icap := exp M / 6
  let Lcap := exp M * (6 + M^2) / 6
  let Tcap := Lcap + (M * Icap + exp M / 2)
  obtain ⟨Uerr, hUerr, hU⟩ := fourthGap_bounded_lattice_signed_correction a cutoff hcutoff
  refine ⟨(Uerr + Yerr + E * Icap + D * Tcap) / exp (-|a 0|), ?_, ?_⟩
  · dsimp [Yerr, E, Icap, D, Tcap, Lcap, Cface]; positivity
  intro k lam s hk hl hlc hlk hs
  dsimp only
  have hK : (0 : ℝ) < k := by exact_mod_cast hk
  have hlM : lam ≤ M := hlc.trans (le_add_of_nonneg_right hsum)
  let r := 1 - lam / (k : ℝ)
  let A := fun t : Fin 3 → ℝ => (∑ i, t i * a i) - lam * (1 - ∑ i, t i)
  let B := fun t : Fin 3 → ℝ => ((∑ i, t i * (a i)^2) - (A t)^2) / 2
  let I := ∫ t in simplexCoords 4, exp (A t)
  let L := ∫ t in simplexCoords 4, exp (A t) * (6 + B t)
  let F := ∫ t : Fin 2 → ℝ in simplexCoords 3,
    exp (a 1 * t 0 + a 2 * t 1 - lam * (1 - (t 0 + t 1)))
  let q := s / (1 + s)
  let H := 1 + q * (rate (a 0) k - 1)
  let rates := [r, rate (a 0) k, rate (a 1) k, rate (a 2) k]
  let alt := [rate (a 0) k, rate (a 1) k, rate (a 2) k, r]
  let X := (1 + s) * positiveRemainder rates k s / (k : ℝ)^3
  let U := positiveRemainder rates k 0 / (k : ℝ)^3
  let Y := (1 + s) * positiveRemainder [rate (a 1) k, rate (a 2) k, r] (k + 1) s / (k : ℝ)^2
  change |X - (I + (L - q * (a 0 * I + F)) / (k : ℝ))| ≤
    ((Uerr + Yerr + E * Icap + D * Tcap) / exp (-|a 0|)) / (k : ℝ)^2
  have hr : 0 ≤ r := sub_nonneg.mpr ((div_le_one hK).mpr hlk)
  have hpos : ∀ u ∈ rates, 0 ≤ u := by simp [rates, rate, hr, exp_nonneg]
  have hposAlt : ∀ u ∈ alt, 0 ≤ u := by simp [alt, rate, hr, exp_nonneg]
  have hp : rates.Perm alt := List.perm_append_comm (l₁ := [r]) (l₂ :=
    [rate (a 0) k, rate (a 1) k, rate (a 2) k])
  have hlink : H * X = U - q * Y / (k : ℝ) := by
    unfold X U
    rw [positiveRemainder_perm hp hpos s hs, positiveRemainder_perm hp hpos 0 le_rfl]
    have h := scaled_cons_step (rate (a 0) k) [rate (a 1) k, rate (a 2) k, r] k
      (pow_ne_zero 3 hK.ne') hposAlt hs
    dsimp only at h
    change H * ((1 + s) * positiveRemainder alt k s / (k : ℝ)^3) = _ at h
    rw [h]
    dsimp only [Y, q]
    ring
  have hq : 0 ≤ q := by unfold q; positivity
  have hq1 : q ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  obtain ⟨hY, hF⟩ := shifted_face_spectral hM (ha 1) (ha 2) hk hl hlM hlk hs
  obtain ⟨hI, hL⟩ := tetrahedron_integral_caps a ha hl hlM
  change |I| ≤ Icap at hI
  change |L| ≤ Lcap at hL
  have hT : |L - q * (a 0 * I + F)| ≤ Tcap := by
    have haI : |a 0 * I| ≤ M * Icap := by
      rw [abs_mul]
      exact mul_le_mul (ha 0) hI (abs_nonneg _) hM
    have hAF : |a 0 * I + F| ≤ M * Icap + exp M / 2 :=
      (abs_add_le _ _).trans (add_le_add haI hF)
    have hqAF : |q * (a 0 * I + F)| ≤ M * Icap + exp M / 2 := by
      rw [abs_mul, abs_of_nonneg hq]
      exact (mul_le_of_le_one_left (abs_nonneg _) hq1).trans hAF
    exact (abs_sub _ _).trans (add_le_add hL hqAF)
  have he : |rate (a 0) k - 1 - a 0 / (k : ℝ)| ≤ E / (k : ℝ)^2 := by
    refine (rate_second_order (a 0) hk).trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (ha 0) 2)
      (exp_le_exp.mpr (ha 0)) (exp_nonneg _) (sq_nonneg _)
  exact signed_resolvent_transfer hK hq hq1 (exp_pos _) (rate_floor (a 0) hk hq hq1)
    hlink (hU k lam hk hl hlc hlk) hY he (rate_displacement_cap hk (ha 0)) hI hT

end D5.S3.Analytic.ShiftedXiPoisson.NymanBoundedFourthGapSpectralCorrection
