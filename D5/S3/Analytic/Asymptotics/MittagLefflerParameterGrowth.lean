/- GID: D5/S3/Analytic/Asymptotics/MittagLefflerParameterGrowth
   generality: G
   mirror-B: D5/B/S3/Analytic/Asymptotics/MittagLefflerParameterGrowth
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: For every fixed complex z, the entire function b ↦ E₂,ᵦ(z) has order one and infinite exponential type. -/

/-
Chorge, Dixit and Kumar, arXiv:2612.05967v1, §10(2).
admission_basis: open-problem-resolution
Escape audit pending: https://github.com/the-omega-institute/trureturing/issues/39771
-/

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic
import D5.S3.Analytic.Asymptotics.GammaVerticalReciprocalBounds

open Complex Filter Set
open scoped BigOperators Topology

noncomputable section
namespace D5.S3.Analytic.Asymptotics.MittagLefflerParameterGrowth

private def reciprocalGamma (b : ℂ) : ℂ := (Complex.Gamma b)⁻¹

private def term (z b : ℂ) (n : ℕ) : ℂ :=
  z ^ n * reciprocalGamma (b + 2 * (n : ℂ))

/-- The two-parameter Mittag-Leffler series with first parameter fixed at two. -/
def value (z b : ℂ) : ℂ := ∑' n : ℕ, term z b n

private theorem reciprocalGamma_step (b : ℂ) :
    reciprocalGamma b = b * reciprocalGamma (b + 1) :=
  Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one b

private theorem reciprocalGamma_shift (w : ℂ) (n : ℕ) :
    reciprocalGamma w =
      (∏ j ∈ Finset.range n, (w + (j : ℂ))) * reciprocalGamma (w + (n : ℂ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Nat.cast_succ]
    rw [show w + ((n : ℂ) + 1) = w + (n : ℂ) + 1 by ring]
    conv_lhs => rw [ih, reciprocalGamma_step (w + (n : ℂ))]
    ring

private theorem norm_reciprocalGamma_shift (w : ℂ) (n : ℕ) :
    ‖reciprocalGamma w‖ =
      (∏ j ∈ Finset.range n, ‖w + (j : ℂ)‖) * ‖reciprocalGamma (w + (n : ℂ))‖ := by
  conv_lhs => rw [reciprocalGamma_shift w n]
  rw [norm_mul, norm_prod]

private theorem term_step (z b : ℂ) (n : ℕ) :
    term z b n * z =
      (b + 2 * (n : ℂ)) * (b + 2 * (n : ℂ) + 1) * term z b (n + 1) := by
  let u : ℂ := b + 2 * (n : ℂ)
  have hgamma : reciprocalGamma u = u * (u + 1) * reciprocalGamma (u + 1 + 1) := by
    conv_lhs => rw [reciprocalGamma_step u, reciprocalGamma_step (u + 1)]
    ring
  have hu : b + 2 * ((n + 1 : ℕ) : ℂ) = u + 1 + 1 := by push_cast; dsimp [u]; ring
  unfold term
  rw [hu, pow_succ, show b + 2 * (n : ℂ) = u from rfl, hgamma]
  ring

private theorem term_contracts_of_re (z b : ℂ) (n : ℕ) {L : ℝ}
    (hL : 1 ≤ L) (hz : 2 * ‖z‖ ≤ L)
    (hb : L ≤ (b + 2 * (n : ℂ)).re) :
    ‖term z b (n + 1)‖ ≤ (1 / 2 : ℝ) * ‖term z b n‖ := by
  let u : ℂ := b + 2 * (n : ℂ)
  change L ≤ u.re at hb
  have hfirst : L ≤ ‖u‖ := hb.trans (Complex.re_le_norm _)
  have hsecond : 1 ≤ ‖u + 1‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [Complex.add_re, Complex.one_re]
    linarith
  have hprod : L ≤ ‖u‖ * ‖u + 1‖ := by
    calc
      L ≤ ‖u‖ := hfirst
      _ = ‖u‖ * 1 := by simp
      _ ≤ ‖u‖ * ‖u + 1‖ := mul_le_mul_of_nonneg_left hsecond (norm_nonneg _)
  have hnorm := congrArg norm (term_step z b n)
  simp only [norm_mul] at hnorm
  change ‖term z b n‖ * ‖z‖ =
    ‖u‖ * ‖u + 1‖ * ‖term z b (n + 1)‖ at hnorm
  have h1 := mul_le_mul_of_nonneg_right hprod (norm_nonneg (term z b (n + 1)))
  have h2 := mul_le_mul_of_nonneg_left hz (norm_nonneg (term z b n))
  nlinarith

private theorem summable_term (z b : ℂ) : Summable (term z b) := by
  refine summable_of_ratio_norm_eventually_le (show (1 / 2 : ℝ) < 1 by norm_num) ?_
  let L : ℝ := max 1 (2 * ‖z‖)
  obtain ⟨J, hJ⟩ := exists_nat_ge (L + |b.re|)
  filter_upwards [eventually_ge_atTop J] with n hn
  apply term_contracts_of_re z b n (L := L) (le_max_left _ _) (le_max_right _ _)
  simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero]
  norm_num

  have hn' : (J : ℝ) ≤ n := by exact_mod_cast hn
  linarith [neg_abs_le b.re, abs_nonneg b.re]

private theorem value_shift (z b : ℂ) :
    value z b - z * value z (b + 2) = reciprocalGamma b := by
  have hterms (n : ℕ) : term z b (n + 1) = z * term z (b + 2) n := by
    unfold term
    push_cast
    rw [show b + 2 * ((n : ℂ) + 1) = b + 2 + 2 * (n : ℂ) by ring, pow_succ']
    ring
  have h := (summable_term z b).tsum_eq_zero_add
  unfold value
  rw [h]
  simp_rw [hterms]
  rw [tsum_mul_left]
  simp only [term, pow_zero, CharP.cast_eq_zero, mul_zero, add_zero, one_mul]
  ring

private theorem term_diff (z : ℂ) (n : ℕ) :
    Differentiable ℂ (fun b : ℂ => term z b n) := by
  unfold term reciprocalGamma
  exact (Complex.differentiable_one_div_Gamma.comp (differentiable_id.add_const _)).const_mul _

private theorem exists_term_majorant (z : ℂ) (r : ℝ) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ n b, b ∈ Metric.closedBall 0 r → ‖term z b n‖ ≤ u n := by
  let L : ℝ := max 1 (2 * ‖z‖)
  obtain ⟨J, hJ⟩ := exists_nat_ge (L + max r 0)
  have hstep (b : ℂ) (hb : b ∈ Metric.closedBall 0 r) (n : ℕ) (hn : J ≤ n) :
      ‖term z b (n + 1)‖ ≤ (1 / 2 : ℝ) * ‖term z b n‖ := by
    apply term_contracts_of_re z b n (L := L) (le_max_left _ _) (le_max_right _ _)
    simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
      mul_zero, sub_zero]
    norm_num
    have hn' : (J : ℝ) ≤ n := by exact_mod_cast hn
    have hb' : ‖b‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hb
    linarith [neg_abs_le b.re, Complex.abs_re_le_norm b, le_max_left r 0, le_max_right r 0]
  have hhead (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ b ∈ Metric.closedBall (0 : ℂ) r, ‖term z b n‖ ≤ C := by
    have hca : Continuous (fun b : ℂ => ‖term z b n‖) := (term_diff z n).continuous.norm
    obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : ℂ) r).image hca).bddAbove
    exact ⟨max C 0, le_max_right _ _, fun b hb =>
      (hC ⟨b, hb, rfl⟩).trans (le_max_left _ _)⟩
  choose C hCnonneg hC using hhead
  let u : ℕ → ℝ := fun n =>
    if n < J then C n else (1 / 2 : ℝ) ^ (n - J) * C J
  refine ⟨u, (summable_nat_add_iff J).mp ?_, ?_⟩
  · have heq : (fun n : ℕ => u (n + J)) =
        fun n : ℕ => (1 / 2 : ℝ) ^ n * C J := by
      funext n
      simp [u, show ¬ n + J < J by omega]
    rw [heq]
    exact (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
      (by norm_num)).mul_right _
  · intro n b hb
    by_cases hn : n < J
    · simpa [u, hn] using hC n b hb
    · simp only [u, ite_eq_right hn]
      have htail (k : ℕ) :
          ‖term z b (J + k)‖ ≤ (1 / 2 : ℝ) ^ k * C J := by
        induction k with
        | zero => simpa using hC J b hb
        | succ k ih =>
          calc
            ‖term z b (J + (k + 1))‖ ≤ (1 / 2 : ℝ) * ‖term z b (J + k)‖ := by
              rw [← Nat.add_assoc]
              exact hstep b hb (J + k) (by omega)
            _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * C J) :=
              mul_le_mul_of_nonneg_left ih (by norm_num)
            _ = (1 / 2 : ℝ) ^ (k + 1) * C J := by rw [pow_succ]; ring
      have h := htail (n - J)
      rwa [show J + (n - J) = n by omega] at h

private theorem differentiable_value (z : ℂ) : Differentiable ℂ (value z) := by
  intro b
  let r := ‖b‖ + 1
  obtain ⟨u, hu, hmajor⟩ := exists_term_majorant z r
  have hd : DifferentiableOn ℂ (value z) (Metric.ball 0 r) :=
    differentiableOn_tsum_of_summable_norm hu
      (fun n => (term_diff z n).differentiableOn) Metric.isOpen_ball
      (fun n w hw => hmajor n w (Metric.ball_subset_closedBall hw))
  have hb : b ∈ Metric.ball (0 : ℂ) r := by
    simp [r, Metric.mem_ball, dist_zero_right]
  exact hd.differentiableAt (Metric.isOpen_ball.mem_nhds hb)

private theorem strip_bound :
    ∃ (C : ℝ) (K : ℕ), 1 ≤ C ∧ ∀ (w : ℂ), 1 ≤ w.re → w.re ≤ 2 →
      ‖reciprocalGamma w‖ ≤ C * (1 + |w.im|) ^ K * Real.exp (Real.pi * |w.im| / 2) := by
  obtain ⟨C, K, h⟩ :=
    D5.S3.Analytic.Asymptotics.GammaVerticalReciprocalBounds.exists_norm_recip_Gamma_le 2
  refine ⟨max C 1, K, le_max_right _ _, fun w hw hw' => ?_⟩
  have hl := h w.re ⟨by linarith, hw'⟩ w.im
  rw [mul_comm I (w.im : ℂ), Complex.re_add_im] at hl
  exact hl.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity))

private theorem disk_bound :
    ∃ (C : ℝ) (K : ℕ), 1 ≤ C ∧ ∀ (R : ℝ), 2 ≤ R → ∀ (w : ℂ), ‖w‖ ≤ R →
      ‖reciprocalGamma w‖ ≤
        C * (1 + R) ^ K * Real.exp (Real.pi * R / 2) * (2 * R + 2) ^ (R + 2) := by
  obtain ⟨C, K, hC, hstrip⟩ := strip_bound
  refine ⟨C, K, hC, fun R hR w hw => ?_⟩
  let B := C * (1 + R) ^ K * Real.exp (Real.pi * R / 2)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hwindow (v : ℂ) (hv : v.im = w.im) (hlo : 1 ≤ v.re) (hhi : v.re ≤ 2) :
      ‖reciprocalGamma v‖ ≤ B := by
    have him := (Complex.abs_im_le_norm w).trans hw
    refine (hstrip v hlo hhi).trans ?_
    rw [hv]
    dsimp [B]
    gcongr
  have hbase : (1 : ℝ) ≤ 2 * R + 2 := by linarith
  by_cases hx : 1 ≤ w.re
  · let n := ⌊w.re - 1⌋₊
    let v : ℂ := w - (n : ℂ)
    have hnv : v + (n : ℂ) = w := by dsimp [v]; ring
    have hvre : v.re = w.re - (n : ℝ) := by simp [v]
    have hvim : v.im = w.im := by simp [v]
    have hf := Nat.floor_le (show 0 ≤ w.re - 1 by linarith)
    have hff := Nat.lt_floor_add_one (w.re - 1)
    change (n : ℝ) ≤ w.re - 1 at hf
    change w.re - 1 < (n : ℝ) + 1 at hff
    have hvlo : 1 ≤ v.re := by rw [hvre]; linarith
    have hvhi : v.re ≤ 2 := by rw [hvre]; linarith
    have hproduct : 1 ≤ ∏ j ∈ Finset.range n, ‖v + (j : ℂ)‖ := by
      rw [← Finset.prod_const_one (s := Finset.range n)]
      apply Finset.prod_le_prod₀
      · intro j hj
        norm_num
      · intro j hj
        refine le_trans ?_ (Complex.re_le_norm _)
        simp only [Complex.add_re, Complex.natCast_re]
        linarith [Nat.cast_nonneg (α := ℝ) j]
    have hshift := norm_reciprocalGamma_shift v n
    rw [hnv] at hshift
    have hlow := mul_le_mul_of_nonneg_right hproduct (norm_nonneg (reciprocalGamma w))
    rw [one_mul, ← hshift] at hlow
    refine hlow.trans ((hwindow v hvim hvlo hvhi).trans ?_)
    calc
      B = B * 1 := by ring
      _ ≤ B * (2 * R + 2) ^ (R + 2) :=
        mul_le_mul_of_nonneg_left (Real.one_le_rpow hbase (by linarith)) hB
  · let n := ⌈1 - w.re⌉₊
    let v : ℂ := w + (n : ℂ)
    have hvre : v.re = w.re + (n : ℝ) := by simp [v]
    have hvim : v.im = w.im := by simp [v]
    have hf := Nat.le_ceil (1 - w.re)
    have hff := Nat.ceil_lt_add_one (show 0 ≤ 1 - w.re by linarith)
    change 1 - w.re ≤ (n : ℝ) at hf
    change (n : ℝ) < 1 - w.re + 1 at hff
    have hnlower := (neg_abs_le w.re).trans' (neg_le_neg ((Complex.abs_re_le_norm w).trans hw))
    have hn : (n : ℝ) ≤ R + 2 := by linarith
    have hvlo : 1 ≤ v.re := by rw [hvre]; linarith
    have hvhi : v.re ≤ 2 := by rw [hvre]; linarith
    have hproduct : (∏ j ∈ Finset.range n, ‖w + (j : ℂ)‖) ≤ (2 * R + 2) ^ n := by
      rw [← show (∏ _j ∈ Finset.range n, (2 * R + 2)) = (2 * R + 2) ^ n by simp]
      apply Finset.prod_le_prod₀
      · intro j hj
        positivity
      · intro j hj
        refine (norm_add_le _ _).trans ?_
        rw [Complex.norm_natCast]
        have hjn : (j : ℝ) ≤ n := by exact_mod_cast (Finset.mem_range.mp hj).le
        linarith
    rw [norm_reciprocalGamma_shift w n]
    change _ * ‖reciprocalGamma v‖ ≤ _
    have hpow : (2 * R + 2) ^ n ≤ (2 * R + 2) ^ (R + 2) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hbase hn
    calc
      _ ≤ (2 * R + 2) ^ n * B :=
        mul_le_mul hproduct (hwindow v hvim hvlo hvhi) (norm_nonneg _) (by positivity)
      _ ≤ B * (2 * R + 2) ^ (R + 2) := by
        rw [mul_comm B]
        exact mul_le_mul_of_nonneg_right hpow hB

private theorem value_bound (z : ℂ) :
    ∃ (C : ℝ) (K L : ℕ), 1 ≤ C ∧ 1 ≤ L ∧ ∀ r : ℝ, 2 ≤ r →
      let J := ⌈r⌉₊ + L
      let R := r + 2 * (J : ℝ)
      ∀ b : ℂ, ‖b‖ ≤ r →
        ‖value z b‖ ≤ ((J : ℝ) + 2) * (max 1 ‖z‖) ^ J *
          (C * (1 + R) ^ K * Real.exp (Real.pi * R / 2) * (2 * R + 2) ^ (R + 2)) := by
  obtain ⟨C, K, hC, hdisk⟩ := disk_bound
  obtain ⟨L, hL⟩ := exists_nat_ge (max 1 (2 * ‖z‖))
  have hL1 : (1 : ℝ) ≤ L := (le_max_left _ _).trans hL
  refine ⟨C, K, L, hC, by exact_mod_cast hL1, ?_⟩
  intro r hr J R b hb
  let Z : ℝ := max 1 ‖z‖
  let U : ℝ := C * (1 + R) ^ K * Real.exp (Real.pi * R / 2) * (2 * R + 2) ^ (R + 2)
  let D : ℝ := Z ^ J * U
  have hR : 2 ≤ R := by dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) J]
  have hZ : 1 ≤ Z := le_max_left _ _
  have hUn : 0 ≤ U := by dsimp [U]; positivity
  have hDn : 0 ≤ D := by dsimp [D]; positivity
  have hhead (n : ℕ) (hn : n ≤ J) : ‖term z b n‖ ≤ D := by
    have harg : ‖b + 2 * (n : ℂ)‖ ≤ R := by
      refine (norm_add_le _ _).trans ?_
      have hnj : (n : ℝ) ≤ J := by exact_mod_cast hn
      rw [norm_mul, Complex.norm_natCast, show ‖(2 : ℂ)‖ = 2 by norm_num]
      dsimp [R]
      linarith
    have hzpow : ‖z‖ ^ n ≤ Z ^ J :=
      (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _).trans
        (pow_le_pow_right₀ hZ hn)
    simp only [term, norm_mul, norm_pow]
    exact mul_le_mul hzpow (hdisk R hR _ harg) (norm_nonneg _) (by positivity)
  have hstep (n : ℕ) (hn : J ≤ n) :
      ‖term z b (n + 1)‖ ≤ (1 / 2 : ℝ) * ‖term z b n‖ := by
    apply term_contracts_of_re z b n hL1 ((le_max_right _ _).trans hL)
    simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
      mul_zero, sub_zero]
    norm_num
    have hn' : (J : ℝ) ≤ n := by exact_mod_cast hn
    have hJ : r + (L : ℝ) ≤ J := by dsimp [J]; push_cast; linarith [Nat.le_ceil r]
    linarith [neg_abs_le b.re, Complex.abs_re_le_norm b]
  have htail (k : ℕ) : ‖term z b (J + k)‖ ≤ (1 / 2 : ℝ) ^ k * D := by
    induction k with
    | zero => simpa using hhead J le_rfl
    | succ k ih =>
      calc
        ‖term z b (J + (k + 1))‖ ≤ (1 / 2 : ℝ) * ‖term z b (J + k)‖ := by
          rw [← Nat.add_assoc]
          exact hstep (J + k) (by omega)
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * D) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (1 / 2 : ℝ) ^ (k + 1) * D := by rw [pow_succ]; ring
  have hnormsum := (summable_term z b).norm
  have htailSum : (∑' k : ℕ, ‖term z b (k + J)‖) ≤ 2 * D := by
    have hgeom := summable_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num)
    calc
      _ ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ k * D := Summable.tsum_le_tsum
        (fun k => by simpa [Nat.add_comm] using htail k)
        ((summable_nat_add_iff J).mpr hnormsum) (hgeom.mul_right _)
      _ = 2 * D := by rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have hheadSum : (∑ k ∈ Finset.range J, ‖term z b k‖) ≤ (J : ℝ) * D := by
    calc
      _ ≤ ∑ _k ∈ Finset.range J, D :=
        Finset.sum_le_sum fun k hk => hhead k (Finset.mem_range.mp hk).le
      _ = _ := by simp
  calc
    ‖value z b‖ ≤ ∑' n : ℕ, ‖term z b n‖ := norm_tsum_le_tsum_norm hnormsum
    _ ≤ ((J : ℝ) + 2) * D := by
      rw [← hnormsum.sum_add_tsum_nat_add J, add_mul]
      exact add_le_add hheadSum htailSum
    _ = _ := by dsimp [D, Z, U]; ring

private theorem gamma_lower (m : ℕ) (hm : 1 ≤ m) :
    ‖reciprocalGamma (1 / 2 - 2 * (m : ℂ))‖ ≥
      (m : ℝ) ^ m * (‖reciprocalGamma (1 / 2)‖ / 2) := by
  let w : ℂ := 1 / 2 - 2 * (m : ℂ)
  have hreal (j : ℕ) (hj : j < m + m) :
      ‖w + (j : ℂ)‖ = 2 * (m : ℝ) - (j : ℝ) - 1 / 2 := by
    have hjr : (j : ℝ) + 1 ≤ 2 * (m : ℝ) := by
      exact_mod_cast (show j + 1 ≤ 2 * m by omega)
    have heq : w + (j : ℂ) = ((1 / 2 - 2 * (m : ℝ) + j : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    ring
  have hhead : (m : ℝ) ^ m ≤ ∏ j ∈ Finset.range m, ‖w + (j : ℂ)‖ := by
    rw [← show (∏ _j ∈ Finset.range m, (m : ℝ)) = (m : ℝ) ^ m by simp]
    apply Finset.prod_le_prod₀
    · intro j hj
      positivity
    · intro j hj
      have hj' := Finset.mem_range.mp hj
      have hjr : (j : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt hj'
      rw [hreal j (by omega)]
      linarith
  have htail : (1 / 2 : ℝ) ≤ ∏ j ∈ Finset.range m, ‖w + ((m + j : ℕ) : ℂ)‖ := by
    obtain ⟨k, hk⟩ : ∃ k : ℕ, m = k + 1 := ⟨m - 1, by omega⟩
    conv_rhs => rw [show Finset.range m = Finset.range (k + 1) by rw [hk]]
    rw [Finset.prod_range_succ]
    have hlast := hreal (m + k) (by omega)
    have hkr : (m : ℝ) = (k : ℝ) + 1 := by exact_mod_cast hk
    have hlast' : ‖w + ((m + k : ℕ) : ℂ)‖ = (1 / 2 : ℝ) := by
      rw [hlast]
      push_cast
      linarith
    rw [hlast']
    have hones : 1 ≤ ∏ j ∈ Finset.range k, ‖w + ((m + j : ℕ) : ℂ)‖ := by
      rw [← Finset.prod_const_one (s := Finset.range k)]
      apply Finset.prod_le_prod₀
      · intro j hj
        norm_num
      · intro j hj
        have hj' := Finset.mem_range.mp hj
        have hjr : (j : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt hj'
        rw [hreal (m + j) (by omega)]
        push_cast
        linarith
    linarith
  have hw : w + ((m + m : ℕ) : ℂ) = 1 / 2 := by dsimp [w]; push_cast; ring
  change _ ≤ ‖reciprocalGamma w‖
  rw [norm_reciprocalGamma_shift w (m + m), hw, Finset.prod_range_add]
  have hprod := mul_le_mul hhead htail (by norm_num) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  calc
    _ = ((m : ℝ) ^ m * (1 / 2 : ℝ)) * ‖reciprocalGamma (1 / 2)‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hprod (norm_nonneg _)

/-- The supremum of the modulus on the closed disk of radius `r` about zero. -/
def maximum (z : ℂ) (r : ℝ) : ℝ :=
  sSup ((fun b => ‖value z b‖) '' Metric.closedBall (0 : ℂ) r)

/-- The disk maximum clamped below at `e`, for the double logarithm. -/
def positiveMaximum (z : ℂ) (r : ℝ) : ℝ := max (Real.exp 1) (maximum z r)

private theorem maximum_bddAbove (z : ℂ) (r : ℝ) :
    BddAbove ((fun b => ‖value z b‖) '' Metric.closedBall (0 : ℂ) r) :=
  ((isCompact_closedBall _ _).image (differentiable_value z).continuous.norm).bddAbove

private theorem le_maximum {z b : ℂ} {r : ℝ} (h : ‖b‖ ≤ r) : ‖value z b‖ ≤ maximum z r :=
  le_csSup (maximum_bddAbove z r) ⟨b, by simpa [Metric.mem_closedBall, dist_zero_right], rfl⟩

private theorem maximum_le {z : ℂ} {r D : ℝ} (hr : 0 ≤ r)
    (h : ∀ b : ℂ, ‖b‖ ≤ r → ‖value z b‖ ≤ D) : maximum z r ≤ D := by
  apply csSup_le (Set.Nonempty.image _ (Metric.nonempty_closedBall.mpr hr))
  rintro _ ⟨b, hb, rfl⟩
  apply h
  simpa [Metric.mem_closedBall, dist_zero_right] using hb

private theorem positiveMaximum_pos (z : ℂ) (r : ℝ) : 0 < positiveMaximum z r :=
  (Real.exp_pos _).trans_le (le_max_left _ _)

private theorem gamma_half_norm_pos : 0 < ‖reciprocalGamma (1 / 2)‖ := by
  apply norm_pos_iff.mpr
  exact inv_ne_zero (Complex.Gamma_ne_zero_of_re_pos (by norm_num))

private theorem gamma_le_maximum (z : ℂ) (m : ℕ) (hm : 1 ≤ m) {r : ℝ}
    (hr : 2 * (m : ℝ) ≤ r) :
    (m : ℝ) ^ m * (‖reciprocalGamma (1 / 2)‖ / (2 * (1 + ‖z‖))) ≤ positiveMaximum z r := by
  let b : ℂ := 1 / 2 - 2 * (m : ℂ)
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hb : ‖b‖ ≤ r := by
    have heq : b = ((1 / 2 - 2 * (m : ℝ) : ℝ) : ℂ) := by simp [b]
    rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hb' : ‖b + 2‖ ≤ r := by
    have heq : b + 2 = ((1 / 2 - 2 * (m : ℝ) + 2 : ℝ) : ℂ) := by simp [b]
    rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have h1 := (le_maximum (z := z) hb).trans (le_max_right (Real.exp 1) (maximum z r))
  have h2 := (le_maximum (z := z) hb').trans (le_max_right (Real.exp 1) (maximum z r))
  have h3 : ‖reciprocalGamma b‖ ≤ (1 + ‖z‖) * positiveMaximum z r := by
    rw [← value_shift z b]
    calc
      _ ≤ ‖value z b‖ + ‖z * value z (b + 2)‖ := norm_sub_le _ _
      _ ≤ _ := by
        rw [norm_mul, add_mul, one_mul]
        exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
  have hl := (gamma_lower m hm).trans h3
  have hd : 0 < 1 + ‖z‖ := by positivity
  calc
    _ = ((m : ℝ) ^ m * (‖reciprocalGamma (1 / 2)‖ / 2)) / (1 + ‖z‖) := by field_simp
    _ ≤ _ := (div_le_iff₀ hd).mpr (by linarith)

private theorem log_lower (z : ℂ) :
    ∀ᶠ r : ℝ in atTop, (1 / 12 : ℝ) * r * Real.log r ≤ Real.log (positiveMaximum z r) := by
  let c := ‖reciprocalGamma (1 / 2)‖ / (2 * (1 + ‖z‖))
  have hc : 0 < c := div_pos gamma_half_norm_pos (by positivity)
  filter_upwards [eventually_ge_atTop (9 : ℝ),
    eventually_ge_atTop (12 * |Real.log c|), Real.tendsto_log_atTop.eventually_ge_atTop 1] with
    r hr hrc hlogr
  let m := ⌊r / 2⌋₊
  have hfloor : (m : ℝ) ≤ r / 2 := Nat.floor_le (by linarith)
  have hfloor' : r / 2 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hm : r / 3 ≤ (m : ℝ) := by linarith
  have hm3 : (3 : ℝ) ≤ m := by linarith
  have hm1 : 1 ≤ m := by exact_mod_cast (show (1 : ℝ) ≤ m by linarith)
  have hmr : 0 < (m : ℝ) := by linarith
  have hmul := mul_nonneg (sub_nonneg.mpr hm3) (Nat.cast_nonneg (α := ℝ) m)
  have hrs : r ≤ (m : ℝ) ^ 2 := by nlinarith
  have hlogs := Real.log_le_log (by linarith : 0 < r) hrs
  rw [Real.log_pow] at hlogs
  norm_num at hlogs
  have hl := Real.log_le_log (by positivity : 0 < (m : ℝ) ^ m * c)
    (gamma_le_maximum z m hm1 (by linarith : 2 * (m : ℝ) ≤ r))
  rw [Real.log_mul (by positivity) hc.ne', Real.log_pow] at hl
  have hfirst := mul_le_mul_of_nonneg_left
    (show Real.log r / 2 ≤ Real.log (m : ℝ) by linarith) (Nat.cast_nonneg (α := ℝ) m)
  have hsecond := mul_le_mul_of_nonneg_right hm (show 0 ≤ Real.log r / 2 by linarith)
  have habs := neg_abs_le (Real.log c)
  have hthird := mul_le_mul_of_nonneg_left hlogr (show 0 ≤ r / 12 by linarith)
  linarith

private theorem log_upper (z : ℂ) :
    ∃ A > (0 : ℝ), ∀ᶠ r : ℝ in atTop, Real.log (positiveMaximum z r) ≤ A * r * Real.log r := by
  obtain ⟨C, K, L, hC, hL, hv⟩ := value_bound z
  let Z := max 1 ‖z‖
  have hZ : 1 ≤ Z := le_max_left _ _
  refine ⟨20 + 3 * Real.pi + 2 * (K : ℝ), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (12 : ℝ), eventually_ge_atTop C, eventually_ge_atTop Z,
    eventually_ge_atTop ((L : ℝ) + 1), Real.tendsto_log_atTop.eventually_ge_atTop 1] with
    r hr hrC hrZ hrL hrlog
  let J : ℕ := ⌈r⌉₊ + L
  let R : ℝ := r + 2 * (J : ℝ)
  let B := ((J : ℝ) + 2) * Z ^ J *
    (C * (1 + R) ^ K * Real.exp (Real.pi * R / 2) * (2 * R + 2) ^ (R + 2))
  have hr0 : 0 < r := by linarith
  have hJ0 : 0 ≤ (J : ℝ) := by positivity
  have hJ : (J : ℝ) ≤ 2 * r := by
    dsimp [J]
    push_cast
    linarith [Nat.ceil_lt_add_one hr0.le]
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  have hR : R ≤ 5 * r := by dsimp [R]; linarith
  have hCpos : 0 < C := by linarith
  have hZpos : 0 < Z := by linarith
  have hB : 1 ≤ B := by
    dsimp [B]
    apply one_le_mul_of_one_le_of_one_le
    · exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hZ)
    · apply one_le_mul_of_one_le_of_one_le
      · apply one_le_mul_of_one_le_of_one_le
        · exact one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (by linarith))
        · exact Real.one_le_exp (by positivity)
      · exact Real.one_le_rpow (by linarith) (by linarith)
  have hv' : maximum z r ≤ B := maximum_le hr0.le (hv r (by linarith))
  have hE := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)
  have hpos : positiveMaximum z r ≤ Real.exp 1 * B := by
    apply max_le
    · simpa using mul_le_mul_of_nonneg_left hB (Real.exp_pos 1).le
    · exact hv'.trans (by simpa using mul_le_mul_of_nonneg_right hE (by linarith : 0 ≤ B))
  have hlog := Real.log_le_log (positiveMaximum_pos z r) hpos
  have hLogC := Real.log_le_log hCpos hrC
  have hLogZ := Real.log_le_log hZpos hrZ
  have hsq (x : ℝ) (hx : 0 < x) (hxr : x ≤ r ^ 2) : Real.log x ≤ 2 * Real.log r := by
    have := Real.log_le_log hx hxr
    simpa [Real.log_pow] using this
  have hlogJ := hsq ((J : ℝ) + 2) (by positivity) (by nlinarith)
  have hlog1R := hsq (1 + R) (by positivity) (by nlinarith)
  have hlog2R := hsq (2 * R + 2) (by positivity) (by nlinarith)
  have hZJ := mul_le_mul_of_nonneg_left hLogZ hJ0
  have hJr := mul_le_mul_of_nonneg_right hJ (by linarith : 0 ≤ Real.log r)
  have hK := mul_le_mul_of_nonneg_left hlog1R (Nat.cast_nonneg (α := ℝ) K)
  have hRlog := mul_le_mul_of_nonneg_left hlog2R (by positivity : 0 ≤ R + 2)
  have hRr := mul_le_mul_of_nonneg_right
    (show R + 2 ≤ 6 * r by linarith) (by linarith : 0 ≤ 2 * Real.log r)
  have hPiR := mul_le_mul_of_nonneg_left hR Real.pi_pos.le
  have h2R := mul_le_mul_of_nonneg_left hrlog
    (show 0 ≤ 3 * Real.pi * r by positivity)
  have hposR := mul_nonneg (show 0 ≤ r by linarith) (show 0 ≤ Real.log r by linarith)
  have hPiStep := mul_nonneg Real.pi_pos.le hr0.le
  have hKlarge := mul_le_mul_of_nonneg_left (show 1 ≤ r by linarith)
    (mul_nonneg (by positivity) (show 0 ≤ Real.log r by linarith) : 0 ≤ 2 * (K : ℝ) * Real.log r)
  have hsingle := mul_le_mul_of_nonneg_right (show 1 ≤ r by linarith)
    (show 0 ≤ Real.log r by linarith)
  dsimp [B] at hlog
  repeat rw [Real.log_mul (by positivity) (by positivity)] at hlog
  rw [Real.log_rpow (by positivity)] at hlog
  simp only [Real.log_exp, Real.log_pow] at hlog
  nlinarith

private theorem maximum_attained (z : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    ∃ b : ℂ, ‖b‖ ≤ r ∧ ‖value z b‖ = maximum z r := by
  obtain ⟨b, hb, hmax⟩ := (isCompact_closedBall (0 : ℂ) r).exists_isMaxOn
    (Metric.nonempty_closedBall.mpr hr) (differentiable_value z).continuous.norm.continuousOn
  have hb' : ‖b‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hb
  refine ⟨b, hb', le_antisymm (le_maximum hb') (maximum_le hr ?_)⟩
  intro w hw
  exact hmax (by simpa [Metric.mem_closedBall, dist_zero_right] using hw)

private theorem envelope_limit {A : ℝ} (hA : 0 < A) :
    Tendsto (fun r : ℝ => Real.log (A * r * Real.log r) / Real.log r) atTop (𝓝 1) := by
  have hfirst : Tendsto (fun r : ℝ => Real.log A / Real.log r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hthird : Tendsto (fun r : ℝ => Real.log (Real.log r) / Real.log r) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp Real.tendsto_log_atTop
  have hsum : Tendsto (fun r : ℝ => (Real.log A / Real.log r + 1) +
      Real.log (Real.log r) / Real.log r) atTop (𝓝 1) := by
    simpa using (hfirst.add (tendsto_const_nhds :
      Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1))).add hthird
  apply hsum.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1] with
    r hr hlogr
  rw [Real.log_mul (by positivity) (by linarith : Real.log r ≠ 0),
    Real.log_mul hA.ne' (by linarith : r ≠ 0), add_div, add_div,
    div_self (by linarith : Real.log r ≠ 0)]

private theorem order_one (z : ℂ) :
    Tendsto (fun r : ℝ => Real.log (Real.log (positiveMaximum z r)) / Real.log r) atTop (𝓝 1) := by
  obtain ⟨A, hA, hu⟩ := log_upper z
  refine (envelope_limit (by norm_num : 0 < (1 / 12 : ℝ))).squeeze' (envelope_limit hA) ?_ ?_
  · filter_upwards [log_lower z, eventually_ge_atTop (1 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop 1] with r hl hr hlogr
    apply div_le_div_of_nonneg_right _ (by linarith)
    have hr0 : 0 < r := by linarith
    have hlog0 : 0 < Real.log r := by linarith
    exact Real.log_le_log (by positivity) hl
  · filter_upwards [hu, eventually_ge_atTop (1 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop 1] with r hh hr hlogr
    apply div_le_div_of_nonneg_right _ (by linarith)
    have he : Real.exp 1 ≤ positiveMaximum z r := le_max_left _ _
    have hlog : 1 ≤ Real.log (positiveMaximum z r) := by
      simpa using Real.log_le_log (Real.exp_pos 1) he
    exact Real.log_le_log (by linarith) hh

private theorem eventually_positiveMaximum_eq (z : ℂ) :
    ∀ᶠ r : ℝ in atTop, positiveMaximum z r = maximum z r := by
  filter_upwards [log_lower z, eventually_ge_atTop (24 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with r hl hr hlogr
  have hc := mul_le_mul_of_nonneg_left hlogr (show 0 ≤ (1 / 12 : ℝ) * r by positivity)
  have hlog : 1 < Real.log (positiveMaximum z r) := by linarith
  have hmax : Real.exp 1 < positiveMaximum z r := by
    rw [← Real.exp_log (positiveMaximum_pos z r)]
    exact Real.exp_lt_exp.mpr hlog
  exact max_eq_right (by
    unfold positiveMaximum at hmax
    by_contra! h
    rw [max_eq_left h.le] at hmax
    exact (lt_irrefl _ hmax))

private theorem infinite_exponential_type (z : ℂ) :
    Tendsto (fun r : ℝ => Real.log (maximum z r) / r) atTop atTop := by
  have hconst : Tendsto (fun r : ℝ => (1 / 12 : ℝ) * Real.log r) atTop atTop :=
    Real.tendsto_log_atTop.const_mul_atTop (by norm_num)
  refine tendsto_atTop_mono' atTop ?_ hconst
  filter_upwards [log_lower z, eventually_positiveMaximum_eq z,
    eventually_ge_atTop (1 : ℝ)] with r hl heq hr
  apply (le_div_iff₀ (by linarith : 0 < r)).mpr
  rw [heq] at hl
  linarith only [hl]

/-- The parameter function is entire, its disk maximum is attained, the order
quotient converges to one, and the order-one type quotient tends to infinity. -/
theorem result (z : ℂ) :
    Differentiable ℂ (value z) ∧
    (∀ r : ℝ, 0 ≤ r → ∃ b : ℂ, ‖b‖ ≤ r ∧ ‖value z b‖ = maximum z r) ∧
    Tendsto (fun r : ℝ => Real.log (Real.log (positiveMaximum z r)) / Real.log r)
      atTop (𝓝 1) ∧
    Tendsto (fun r : ℝ => Real.log (maximum z r) / r) atTop atTop :=
  ⟨differentiable_value z, fun _ hr => maximum_attained z hr,
    order_one z, infinite_exponential_type z⟩

end D5.S3.Analytic.Asymptotics.MittagLefflerParameterGrowth
