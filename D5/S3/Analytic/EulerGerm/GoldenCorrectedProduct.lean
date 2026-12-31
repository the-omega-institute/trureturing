/- GID: D5/S3/Analytic/EulerGerm/GoldenCorrectedProduct
   generality: I
   mirror-B: D5/B/S3/Analytic/EulerGerm/GoldenCorrectedProduct
   mirror-E: none(waiver:symbolic-uniform-estimate)
   anchors: []
   utility: none
   digest: Uniform golden tails and analytic corrected prime products of every order. -/

import D5.S3.Analytic.EulerGerm.FiniteIntegerEulerCancellation
import D5.S3.Analytic.EulerGerm.GermProductNonvanishingAboveTwoThirds
import D5.S3.Analytic.EulerGerm.GoldenGermNextExponentPattern
import D5.S3.Analytic.EulerGerm.LocalFactorZeroDivisor

/-! Geometric bounds for the actual golden series and its finite Euler corrections. -/

noncomputable section

namespace D5.S3.Analytic.EulerGerm.GoldenCorrectedProduct

open D5.S3.Analytic.GoldenEulerBeta GoldenLocalFactor LocalFactorZeroDivisor
open EvaluatedEulerCertificate FiniteIntegerEulerCancellation
open GermProductNonvanishingAboveTwoThirds GoldenGermNextExponentPattern

/-- Actual modes beyond the first M positive indices. -/
def goldenTail (M : ℕ) (p : Nat.Primes) (s : ℂ) : ℂ :=
  ∑' k : ℕ, (p : ℂ) ^ (-s * (o5Beta (k + (M + 1)) : ℂ))

/-- The correction uses every multiindex of degree one through N as a possible mode. -/
def goldenCorrected (M N : ℕ) (c : FunctionMode (Fin M) N → ℤ)
    (p : Nat.Primes) (s : ℂ) : ℂ :=
  germLocalFactor s p * ∏ i, (1 - monomialValue i.val
    (point (fun j : Fin M => o5Beta (j.val + 1)) p s)) ^ c i

private theorem ratio_lt {ε : ℝ} (he : 0 < ε) :
    (2 : ℝ) ^ (-ε * Real.goldenRatio) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    (mul_neg_of_neg_of_pos (neg_neg_of_pos he) (by positivity))

private theorem geometric_tail (M : ℕ) (p : Nat.Primes) (ε : ℝ) (he : 0 < ε)
    (s : ℂ) (hs : ε ≤ s.re) :
    Summable (fun k : ℕ => (p : ℂ) ^ (-s * (o5Beta (k + (M + 1)) : ℂ))) ∧
    ‖goldenTail M p s‖ ≤ (p : ℝ) ^ (-ε * o5Beta (M + 1)) /
      (1 - (2 : ℝ) ^ (-ε * Real.goldenRatio)) := by
  let B := o5Beta (M + 1)
  let A := (p : ℝ) ^ (-ε * B)
  let q := (2 : ℝ) ^ (-ε * Real.goldenRatio)
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast p.prop.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hq : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hsum := (summable_geometric_of_lt_one hq (ratio_lt he)).mul_left A
  have hmaj (k : ℕ) :
      ‖(p : ℂ) ^ (-s * (o5Beta (k + (M + 1)) : ℂ))‖ ≤ A * q ^ k := by
    have hb : B + Real.goldenRatio * k ≤ o5Beta (k + (M + 1)) := by
      induction k with
      | zero => simp [B]
      | succ k ih =>
        rw [Nat.succ_add, Nat.cast_succ]
        have hgap := golden_germ_next_exponent_pattern.1 (k + (M + 1))
        rcases hgap with h | h
        · linarith only [ih, h]
        · linarith only [ih, h, Real.goldenRatio_sq]
    have hn : 0 ≤ o5Beta (k + (M + 1)) := by
      rw [← Nat.add_assoc]
      exact le_trans (by positivity) (o5_beta_succ_ge_golden_sq_add (k + M))
    rw [Complex.norm_natCast_cpow_of_pos p.prop.pos]
    simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
    calc
      _ ≤ (p : ℝ) ^ (-ε * B + -ε * Real.goldenRatio * k) := by
        apply Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ p)
        nlinarith [mul_le_mul hb hs (by positivity : (0 : ℝ) ≤ ε) hn]
      _ = A * ((p : ℝ) ^ (-ε * Real.goldenRatio)) ^ k := by
        rw [Real.rpow_add hp0, ← Real.rpow_natCast ((p : ℝ) ^ (-ε * Real.goldenRatio)) k,
          ← Real.rpow_mul hp0.le]
      _ ≤ A * q ^ k := by
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hp0.le _)
        exact pow_le_pow_left₀ (Real.rpow_nonneg hp0.le _)
          (Real.rpow_le_rpow_of_nonpos (by norm_num) hp
            (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))) k
  have hn := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hmaj hsum
  refine ⟨hn.of_norm, (norm_tsum_le_tsum_norm hn).trans ((hn.tsum_le_tsum hmaj hsum).trans ?_)⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one hq (ratio_lt he), div_eq_mul_inv]

theorem golden_tail_uniform (M : ℕ) (p : Nat.Primes) :
    (∀ s : ℂ, 0 < s.re → germLocalFactor s p =
      1 + ∑ j : Fin M, point (fun i : Fin M => o5Beta (i.val + 1)) p s j + goldenTail M p s) ∧
    AnalyticOnNhd ℂ (goldenTail M p) {s : ℂ | 0 < s.re} ∧
    ∀ ε : ℝ, 0 < ε → ∀ s : ℂ, ε ≤ s.re →
      ‖goldenTail M p s‖ ≤ (p : ℝ) ^ (-ε * o5Beta (M + 1)) /
        (1 - (2 : ℝ) ^ (-ε * Real.goldenRatio)) ∧
      (2 ≤ ε * o5Beta (M + 1) →
        ‖goldenTail M p s‖ ≤ (1 - (2 : ℝ) ^ (-ε * Real.goldenRatio))⁻¹ / (p : ℝ) ^ 2) := by
  let b : Fin M → ℝ := fun j => o5Beta (j.val + 1)
  have split (s : ℂ) (hs : 0 < s.re) :
      germLocalFactor s p = 1 + ∑ j, point b p s j + goldenTail M p s := by
    let f := fun v : ℕ => (p : ℂ) ^ (-s * (o5Beta v : ℂ))
    have hf : Summable f :=
      (summable_nat_add_iff (f := f) (M + 1)).mp (geometric_tail M p _ hs s le_rfl).1
    have h0 : f 0 = 1 := by simp [f, o5_beta_zero]
    have hpt (j : Fin M) : point b p s j = f (j.val + 1) := by
      have hp : (p : ℂ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
      dsimp [point, b, f]
      rw [Complex.cpow_def_of_ne_zero hp, Complex.natCast_log]
      congr 1
      ring
    change (∑' v, f v) = _
    simp_rw [hpt]
    rw [← hf.sum_add_tsum_nat_add (M + 1), Finset.sum_range_succ', h0,
      Fin.sum_univ_eq_sum_range (fun k => f (k + 1)), add_comm _ (1 : ℂ)]
    rfl
  refine ⟨split, ?_, ?_⟩
  · have hfin : AnalyticOnNhd ℂ (fun s => 1 + ∑ j, point b p s j) {s : ℂ | 0 < s.re} := by
      apply AnalyticOnNhd.add analyticOnNhd_const
      apply Finset.analyticOnNhd_fun_sum
      intro i _ z _
      exact ((analyticAt_const.mul analyticAt_id).mul analyticAt_const).cexp'
    apply ((germLocalFactor_analyticOnNhd_pos p p.prop).sub hfin).congr
      (isOpen_lt continuous_const Complex.continuous_re)
    intro s hs
    simp only [Pi.sub_apply, split s hs, add_sub_cancel_left]
  · intro ε he s hs
    have hbound := (geometric_tail M p ε he s hs).2
    refine ⟨hbound, fun hcut => hbound.trans ?_⟩
    have hp : (1 : ℝ) ≤ p := by exact_mod_cast p.prop.one_lt.le
    calc
      _ ≤ (p : ℝ) ^ (-(2 : ℝ)) / (1 - (2 : ℝ) ^ (-ε * Real.goldenRatio)) := by
        apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr (ratio_lt he).le)
        exact Real.rpow_le_rpow_of_exponent_le hp (by linarith)
      _ = _ := by rw [Real.rpow_neg (by linarith : (0 : ℝ) ≤ p), Real.rpow_ofNat]; ring

theorem golden_corrected_product (M N : ℕ) :
    ∃ c : FunctionMode (Fin M) N → ℤ, ∀ ε : ℝ,
      2 ≤ ε * o5Beta (M + 1) →
      2 ≤ (N + 1 : ℝ) * ε * Real.goldenRatio ^ 2 →
      ∃ C : ℝ,
        (∀ p, AnalyticOnNhd ℂ (goldenCorrected M N c p) {s : ℂ | ε < s.re} ∧
          ∀ s : ℂ, ε < s.re → ‖goldenCorrected M N c p s - 1‖ ≤ C / (p : ℝ) ^ 2) ∧
        HasProdLocallyUniformlyOn (goldenCorrected M N c)
          (fun s => ∏' p, goldenCorrected M N c p s) {s : ℂ | ε < s.re} ∧
        AnalyticOnNhd ℂ (fun s => ∏' p, goldenCorrected M N c p s) {s : ℂ | ε < s.re} := by
  let a : Fin M → ℤ := fun _ => 1
  let b : Fin M → ℝ := fun j => o5Beta (j.val + 1)
  obtain ⟨c, _, _, _, _, hcert⟩ := finite_integer_euler_cancellation a N
  refine ⟨c, ?_⟩
  intro ε hM hN
  have he : 0 < ε := by
    by_contra! hn
    have := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ (N + 1 : ℝ)) hn)
      (sq_nonneg Real.goldenRatio)
    linarith
  let U := {s : ℂ | ε < s.re}
  have hu : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hb (j : Fin M) : Real.goldenRatio ^ 2 ≤ b j :=
    le_trans (le_add_of_nonneg_right (Nat.cast_nonneg j.val))
      (o5_beta_succ_ge_golden_sq_add _)
  obtain ⟨C, _, hR⟩ := hcert b (Real.goldenRatio ^ 2) ε
    (1 - (2 : ℝ) ^ (-ε * Real.goldenRatio))⁻¹ (sq_pos_of_pos Real.goldenRatio_pos) hb he
    (inv_nonneg.mpr (sub_nonneg.mpr (ratio_lt he).le)) hN
  have h := hR (goldenTail M)
    (fun p s hs => (golden_tail_uniform M p).2.1 s (he.trans hs))
    (fun p s hs => ((golden_tail_uniform M p).2.2 ε he s hs.le).2 hM)
  let K := goldenCorrected M N c
  have hk (p : Nat.Primes) : AnalyticOnNhd ℂ (K p) U ∧
      ∀ s : ℂ, ε < s.re → ‖K p s - 1‖ ≤ C / (p : ℝ) ^ 2 := by
    have eq : U.EqOn ((tailData a (polynomialMode N) c).corrected b (goldenTail M) p)
        (K p) := by
      intro s hs
      simp only [K, goldenCorrected, (golden_tail_uniform M p).1 s (he.trans hs),
        Data.corrected, tailData, a, b, Int.cast_one, one_mul, polynomialMode,
        Finsupp.coe_equivFunOnFinite_symm]
    refine ⟨(h p).1.congr hu eq, fun s hs => ?_⟩
    rw [← eq hs]
    exact (h p).2 s hs
  refine ⟨C, hk, ?_⟩
  have hsum : Summable (fun p : Nat.Primes => C / (p : ℝ) ^ 2) := by
    refine ((Nat.Primes.summable_rpow.mpr (by norm_num : -(2 : ℝ) < -1)).mul_left C).congr ?_
    intro p
    rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_ofNat, div_eq_mul_inv]
  have hp : HasProdLocallyUniformlyOn K (fun s => ∏' p, K p s) U := by
    have hct (p : Nat.Primes) : ContinuousOn (fun s => K p s - 1) U :=
      (hk p).1.continuousOn.sub continuousOn_const
    simpa using hsum.hasProdLocallyUniformlyOn_one_add hu
      (Filter.Eventually.of_forall fun p s hs => (hk p).2 s hs) hct
  have hfin (J : Finset Nat.Primes) : DifferentiableOn ℂ (fun s => ∏ p ∈ J, K p s) U :=
    (Finset.analyticOnNhd_fun_prod J (fun p _ => (hk p).1)).differentiableOn
  exact ⟨hp, (hp.differentiableOn (Filter.Eventually.of_forall hfin) hu).analyticOnNhd hu⟩

#print axioms golden_tail_uniform
#print axioms golden_corrected_product

example : ∃ c : FunctionMode (Fin 0) 0 → ℤ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ p : Nat.Primes, ∀ s : ℂ, 4 / 5 < s.re →
      ‖goldenCorrected 0 0 c p s - 1‖ ≤ C / (p : ℝ) ^ 2 := by
  have hcut : 2 ≤ (4 / 5 : ℝ) * Real.goldenRatio ^ 2 := by
    rw [Real.goldenRatio_sq, Real.goldenRatio]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]
  obtain ⟨c, hc⟩ := golden_corrected_product 0 0
  obtain ⟨C, h, _⟩ := hc (4 / 5)
    (by simpa only [Nat.zero_add, o5_beta_power_law.1] using hcut)
    (by simpa only [Nat.cast_zero, zero_add, one_mul] using hcut)
  refine ⟨c, C, ?_, fun p => (h p).2⟩
  have hn := le_trans (norm_nonneg _) ((h ⟨2, Nat.prime_two⟩).2 1 (by norm_num))
  change 0 ≤ C / ((2 : ℕ) : ℝ) ^ 2 at hn
  norm_num at hn
  linarith

example : ‖goldenTail 3 ⟨2, Nat.prime_two⟩ 1‖ ≤
    (1 - (2 : ℝ) ^ (-(1 : ℝ) * Real.goldenRatio))⁻¹ / (2 : ℝ) ^ 2 := by
  apply ((golden_tail_uniform 3 ⟨2, Nat.prime_two⟩).2.2 1 one_pos 1 (by simp)).2
  rw [one_mul]
  refine le_trans ?_ (o5_beta_succ_ge_golden_sq_add 3)
  exact le_trans (by norm_num : (2 : ℝ) ≤ ((3 : ℕ) : ℝ))
    (le_add_of_nonneg_left (sq_nonneg _))

example (p : Nat.Primes) : ¬ Summable (fun k : ℕ =>
    (p : ℂ) ^ (-(0 : ℂ) * (o5Beta k : ℂ))) := by
  simp [summable_const_iff]

end D5.S3.Analytic.EulerGerm.GoldenCorrectedProduct
