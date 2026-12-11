/- GID: D5/S3/Analysis/KovalyovOddBernoulli
   generality: G
   mirror-B: D5/B/S3/Analysis/KovalyovOddBernoulli
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: One odd Taylor lower bound implies the strict Bernoulli bound off zero. -/

/- Formalization classification
   proof_shape: question_5_4: content
   escape_witness: none
   admission_basis: open-problem-resolution (#43306, Proved)
   Direct frozen dependencies: none at the protected baseline
   Direct project dependency: D5.S3.Analysis.KovalyovOddBernoulli.Estimates
-/

import Batteries.Tactic.OpenPrivate
import D5.S3.Analysis.KovalyovOddBernoulli.Estimates
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Trunc

/-! # Odd-degree Bernoulli bounds in ordered exponential fields

A single odd-degree Taylor lower bound for the exponential implies the
corresponding binomial bound for positive bases, with equality exactly at base one.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analysis.KovalyovOddBernoulli

open private FieldExponential.zero FieldExponential.neg FieldExponential.nat_mul truncRising truncExp_zero
  question_of_normalized_gap question_at_zero pos_of_stdPart_pos finite_nat_div finite_truncExp
  stdPart_pow_finite stdPart_nat_div stdPart_truncExp exp_ge_truncExp_pow finite_exp_of_finite
  normGapPoly normGapPoly_coeff normGapPoly_eval_pos finite_sum stdPart_sum_finite
  finite_noninfinitesimal_gap odd_pos risingCoeff_pos pow_div_pow positive_infinite_gap truncExp_ge_one_add
  from D5.S3.Analysis.KovalyovOddBernoulli.Estimates

section InfiniteArguments

open Finset Polynomial ArchimedeanClass
open scoped Nat

noncomputable section

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

private theorem exp_sub_one_ge_sq (e : FieldExponential F) {n : ℕ} (hn : 0 < n)
    (lower : ∀ u, truncExp n u ≤ e.exp u) {s : F} (hs : 0 ≤ s) :
    s ^ 2 / 4 ≤ e.exp s - 1 := by
  have h := (truncExp_ge_one_add n hn (show 0 ≤ s / 2 by positivity)).trans (lower (s / 2))
  have hp := pow_le_pow_left₀ (show (0 : F) ≤ 1 + s / 2 by positivity) h 2
  rw [← FieldExponential.nat_mul e, Nat.cast_ofNat, mul_div_cancel₀ _ (by norm_num : (2 : F) ≠ 0)] at hp
  nlinarith only [hp, hs]

private theorem normalize_infinite_power (a b : F) (n k : ℕ) (hk : k ≤ n) (hb : b ≠ 0)
    (hba : 0 ≤ mk (a / b)) (hbi : 0 < mk b⁻¹) :
    0 ≤ mk (a ^ k / b ^ n) := by
  rw [pow_div_pow a b hb n k hk, mk_mul, mk_pow, mk_pow]
  exact add_nonneg (nsmul_nonneg hba _) (nsmul_nonneg hbi.le _)

private theorem infinitely_small_power_of_pos {u : F} (hu : 0 < mk u) {k : ℕ} (hk : 0 < k) :
    0 < mk (u ^ k) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [mk_pow, succ_nsmul]
  exact hu.trans_le (le_add_of_nonneg_left (nsmul_nonneg hu.le _))

private theorem negative_infinite_gap (e : FieldExponential F) {n : ℕ} (hn : Odd n)
    (lower : ∀ u, truncExp n u ≤ e.exp u) {z w : F} (hz₀ : z < 0) (hz : mk z < 0) (hw : 0 < w) :
    truncRising n w (1 - e.exp (-z)) < truncExp n (w * z) := by
  let t := 1 - e.exp (-z)
  have hn' := odd_pos hn
  have ht₀ : t < 0 := by
    have h := e.strictMono (neg_pos.mpr hz₀)
    rw [FieldExponential.zero e] at h
    exact sub_neg.mpr h
  have hlarge : (-z) ^ 2 / 4 ≤ -t := by
    simpa only [t, neg_sub] using exp_sub_one_ge_sq e hn' lower (neg_nonneg.mpr hz₀.le)
  have hmk : mk t ≤ mk z + mk z := by
    have ha := mk_le_mk_of_abs (show |(-z) ^ 2 / 4| ≤ |-t| by
      rw [abs_of_nonneg (by positivity), abs_of_pos (neg_pos.mpr ht₀)]
      exact hlarge)
    simpa [pow_two] using ha
  have ht : mk t < 0 := hmk.trans_lt ((add_le_add_left hz.le _).trans_lt (by simpa using hz))
  have hinv : 0 < mk t⁻¹ := by simpa using (Or.inl ht : mk t < 0 ∨ t = 0)
  have hr : 0 < mk (z / t) := by
    rw [mk_div]
    have hsum : mk t < mk z := hmk.trans_lt ((add_lt_add_iff_right_of_ne_top (mk_eq_top_iff.not.2 hz₀.ne)).2 hz |>.trans_le (by simp))
    exact LinearOrderedAddCommGroupWithTop.sub_pos.mpr (Or.inl hsum)
  have htpow : t ^ n < 0 := hn.pow_neg ht₀
  apply normGapPoly_eval_pos n z t w hn' hw
  intro j hj hjn
  let c := (normGapPoly n z t).coeff j
  have hratio : stdPart (c / t ^ n) =
      -((ascPochhammer ℕ n).coeff j : ℝ) / (n ! : ℝ) := by
    have hzj : 0 < mk (z ^ j / t ^ n) := by
      rw [pow_div_pow z t ht₀.ne n j hjn, mk_mul, mk_pow]
      exact add_pos_of_pos_of_nonneg (by
        rw [← mk_pow]; exact infinitely_small_power_of_pos hr hj)
        (nsmul_nonneg hinv.le _)
    let f (k : ℕ) : F := t ^ k / t ^ n / (k ! : F) * ((ascPochhammer ℕ k).coeff j : F)
    have hf (k : ℕ) (hk : k ≤ n) : 0 ≤ mk (f k) := by
      have hv : 0 ≤ mk (t ^ k / t ^ n) := normalize_infinite_power t t n k hk ht₀.ne
        (by simp [ht₀.ne]) hinv
      dsimp only [f]
      rw [mk_mul]
      exact add_nonneg (finite_nat_div hv _) (mk_natCast_nonneg _)
    have hs (k : ℕ) (hk : k < n) : stdPart (f k) = 0 := by
      have hv : 0 < mk (t ^ k / t ^ n) := by
        rw [pow_div_pow t t ht₀.ne n k hk.le, div_self ht₀.ne, one_pow, one_mul]
        exact infinitely_small_power_of_pos hinv (Nat.sub_pos_of_lt hk)
      have hv' : 0 ≤ mk (t ^ k / t ^ n / (k ! : F)) := finite_nat_div hv.le _
      dsimp only [f]
      rw [stdPart_mul hv' (mk_natCast_nonneg _), stdPart_nat_div hv.le,
        stdPart_eq_zero.mpr hv.ne', zero_div, zero_mul]
    have hfn : stdPart (f n) = ((ascPochhammer ℕ n).coeff j : ℝ) / (n ! : ℝ) := by
      simp only [f, div_self (pow_ne_zero n ht₀.ne)]
      rw [stdPart_mul (finite_nat_div (by simp : (0 : ArchimedeanClass F) ≤ mk (1 : F)) _)
        (mk_natCast_nonneg _), stdPart_nat_div (by simp), stdPart_one, stdPart_natCast]
      ring
    have hrewrite : c / t ^ n = z ^ j / t ^ n / (j ! : F) - ∑ k ∈ range (n + 1), f k := by
      dsimp only [c]
      rw [normGapPoly_coeff, ite_eq_left hjn, sub_div, sum_div]
      have hfirst : z ^ j / (j ! : F) / t ^ n = z ^ j / t ^ n / (j ! : F) := by ring
      rw [hfirst]
      congr 1
      apply sum_congr rfl
      intro k hk
      dsimp [f]
      ring
    rw [hrewrite, stdPart_sub (finite_nat_div hzj.le _)
      (finite_sum _ _ (fun k hk => hf k (Nat.le_of_lt_succ (mem_range.mp hk)))),
      stdPart_nat_div hzj.le, stdPart_eq_zero.mpr hzj.ne', zero_div,
      stdPart_sum_finite _ _ (fun k hk => hf k (Nat.le_of_lt_succ (mem_range.mp hk))),
      sum_range_succ, hfn]
    have hzero : ∑ k ∈ range n, stdPart (f k) = 0 :=
      sum_eq_zero fun k hk => hs k (mem_range.mp hk)
    rw [hzero, zero_add, zero_sub, neg_div]
  have hneg : stdPart (c / t ^ n) < 0 := by
    rw [hratio]
    have h : (0 : ℝ) < ((ascPochhammer ℕ n).coeff j : ℝ) := by exact_mod_cast risingCoeff_pos n j hj hjn
    exact div_neg_of_neg_of_pos (neg_neg_of_pos h) (by positivity)
  have hsmall : c / t ^ n < 0 :=
    lt_of_not_ge fun h => (not_lt_of_ge (stdPart_nonneg h)) hneg
  exact (div_neg_iff.mp hsmall).resolve_right (fun h => not_lt_of_ge h.2.le htpow) |>.1

end

end InfiniteArguments

section InfinitesimalPolynomialEstimates

open Finset Polynomial ArchimedeanClass Filter
open scoped Nat Topology

noncomputable section

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- Polynomial divisibility turns the first surviving coefficient into a standard part. -/
private theorem stdPart_eval_div_pow (p : F[X]) (d : ℕ)
    (hvanish : ∀ k < d, p.coeff k = 0) {u : F} (hu : 0 < mk u) (hu₀ : u ≠ 0)
    (hc : ∀ k, 0 ≤ mk (p.coeff k)) :
    0 ≤ mk (p.eval u / u ^ d) ∧ stdPart (p.eval u / u ^ d) = stdPart (p.coeff d) := by
  obtain ⟨q, hq⟩ := X_pow_dvd_iff.mpr hvanish
  have hfactor : p.eval u / u ^ d = q.eval u := by
    rw [hq, eval_mul, eval_pow, eval_X, mul_div_cancel_left₀ _ (pow_ne_zero _ hu₀)]
  have hcoeff (k : ℕ) : q.coeff k = p.coeff (k + d) := by rw [hq, coeff_X_pow_mul]
  have hfin (k : ℕ) : 0 ≤ mk (q.coeff k * u ^ k) := by
    rw [mk_mul, mk_pow, hcoeff]
    exact add_nonneg (hc _) (nsmul_nonneg hu.le _)
  have hst (k : ℕ) (hk : 0 < k) : stdPart (q.coeff k * u ^ k) = 0 := by
    rw [stdPart_mul (by rw [hcoeff]; exact hc _)
      (by rw [mk_pow]; exact nsmul_nonneg hu.le _)]
    rw [stdPart_eq_zero.mpr (infinitely_small_power_of_pos hu hk).ne', mul_zero]
  have heval : q.eval u = ∑ k ∈ range (q.natDegree + 1), q.coeff k * u ^ k :=
    eval_eq_sum_range u
  rw [hfactor, heval]
  refine ⟨finite_sum _ _ (fun k _ => hfin k), ?_⟩
  rw [stdPart_sum_finite _ _ (fun k _ => hfin k), sum_range_succ']
  have hz : ∑ k ∈ range q.natDegree, stdPart (q.coeff (k + 1) * u ^ (k + 1)) = 0 :=
    sum_eq_zero fun k _ => hst (k + 1) (by omega)
  rw [hz, zero_add, pow_zero, mul_one, hcoeff, zero_add]

private theorem powerSeries_pow_sub_factor {A : Type*} [CommRing A]
    (a b q : PowerSeries A) (d m : ℕ) (hab : a - b = PowerSeries.X ^ d * q)
    (ha : PowerSeries.constantCoeff a = 1) (hb : PowerSeries.constantCoeff b = 1) :
    ∃ r : PowerSeries A, a ^ m - b ^ m = PowerSeries.X ^ d * r ∧
      PowerSeries.constantCoeff r = (m : A) * PowerSeries.constantCoeff q := by
  induction m with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨r, hr, hrc⟩ := ih
    refine ⟨a * r + q * b ^ m, ?_, ?_⟩
    · calc
        _ = a * (a ^ m - b ^ m) + (a - b) * b ^ m := by simp only [pow_succ]; ring
        _ = _ := by rw [hr, hab]; ring
    · simp [ha, hb, hrc, Nat.cast_succ, add_mul, add_comm]

private theorem coeff_trunc_exp_power (d m k : ℕ) (hd : 0 < d) (a : F) (hk : k ≤ d) :
    ((PowerSeries.trunc d (PowerSeries.rescale a (PowerSeries.exp F))) ^ m).coeff k =
      PowerSeries.coeff k (PowerSeries.rescale ((m : F) * a) (PowerSeries.exp F)) -
      if k = d then (m : F) * (a ^ d / (d ! : F)) else 0 := by
  let b := PowerSeries.rescale a (PowerSeries.exp F)
  let p := PowerSeries.trunc d b
  let q : PowerSeries F := PowerSeries.mk (fun i => PowerSeries.coeff (i + d) b)
  have hab : (p : PowerSeries F) - b = PowerSeries.X ^ d * (-q) := by
    have h := PowerSeries.eq_X_pow_mul_shift_add_trunc d b
    change b = PowerSeries.X ^ d * q + (p : PowerSeries F) at h
    rw [mul_neg]
    linear_combination -h
  have hb : PowerSeries.constantCoeff b = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    dsimp only [b]
    rw [PowerSeries.coeff_rescale]
    simp
  have hp : PowerSeries.constantCoeff (p : PowerSeries F) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe]
    dsimp only [p]
    rw [PowerSeries.coeff_trunc, ite_eq_left hd, PowerSeries.coeff_zero_eq_constantCoeff_apply, hb]
  obtain ⟨r, hr, hrc⟩ := powerSeries_pow_sub_factor (p : PowerSeries F) b (-q) d m hab hp hb
  have hpow : b ^ m = PowerSeries.rescale ((m : F) * a) (PowerSeries.exp F) := by
    rw [show b = PowerSeries.rescale a (PowerSeries.exp F) from rfl, ← map_pow,
      PowerSeries.exp_pow_eq_rescale_exp, PowerSeries.rescale_rescale]
  have hc := congrArg (PowerSeries.coeff k) hr
  rw [map_sub, ← Polynomial.coe_pow, Polynomial.coeff_coe, hpow, PowerSeries.coeff_X_pow_mul'] at hc
  have hconst : PowerSeries.coeff 0 r = -((m : F) * (a ^ d / (d ! : F))) := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hrc, map_neg,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    dsimp only [q, b]
    rw [PowerSeries.coeff_mk, zero_add, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
    simp [div_eq_mul_inv]
  change (p ^ m).coeff k = _
  rcases hk.eq_or_lt with rfl | hlt
  · simp only [le_refl, ite_true, Nat.sub_self, hconst] at hc
    simp only [ite_true]
    linear_combination hc
  · simp only [not_le.mpr hlt, hlt.ne, ite_false, sub_zero] at hc ⊢
    exact sub_eq_zero.mp hc

private theorem eval_trunc_rescaled_exp (n : ℕ) (a u : F) :
    (PowerSeries.trunc (n + 1) (PowerSeries.rescale a (PowerSeries.exp F))).eval u =
      truncExp n (a * u) := by
  rw [← eval₂_id, PowerSeries.eval₂_trunc_eq_sum_range]
  unfold truncExp
  refine sum_congr rfl fun k _ => ?_
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  simp [div_eq_mul_inv, mul_pow]
  ring

private theorem finite_power_trunc_error (n m : ℕ) (hm : m ≠ 0)
    {u : F} (hu : 0 < mk u) (hu₀ : u ≠ 0) :
    0 ≤ mk ((truncExp n (u / (m : F)) ^ m - truncExp (n + 1) u) / u ^ (n + 1)) ∧
    stdPart ((truncExp n (u / (m : F)) ^ m - truncExp (n + 1) u) / u ^ (n + 1)) =
      -((m : ℝ) * (((m : ℝ)⁻¹) ^ (n + 1) / ((n + 1)! : ℝ))) := by
  let d := n + 1
  let a : F := (m : F)⁻¹
  let p := (PowerSeries.trunc d (PowerSeries.rescale a (PowerSeries.exp F))) ^ m -
    PowerSeries.trunc (d + 1) (PowerSeries.exp F)
  have hmF : (m : F) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hcoef (k : ℕ) (hk : k ≤ d) :
      p.coeff k = -(if k = d then (m : F) * (a ^ d / (d ! : F)) else 0) := by
    dsimp only [p]
    rw [coeff_sub, coeff_trunc_exp_power d m k (by omega) a hk, PowerSeries.coeff_trunc,
      ite_eq_left (by omega : k < d + 1), show (m : F) * a = 1 by exact mul_inv_cancel₀ hmF,
      PowerSeries.rescale_one, RingHom.id_apply]
    ring
  have hfinA (k : ℕ) :
      0 ≤ mk ((PowerSeries.trunc d (PowerSeries.rescale a (PowerSeries.exp F))).coeff k) := by
    rw [PowerSeries.coeff_trunc, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
    split_ifs
    · have ha : 0 ≤ mk a := by simp [a, mk_natCast hm]
      have hq : 0 ≤ mk ((algebraMap ℚ F) (1 / (k ! : ℚ))) := by
        change 0 ≤ mk (((1 / (k ! : ℚ)) : ℚ) : F)
        exact mk_ratCast_nonneg _
      rw [mk_mul, mk_pow]
      exact add_nonneg (nsmul_nonneg ha _) hq
    · simp
  have hfinB (k : ℕ) :
      0 ≤ mk ((PowerSeries.trunc (d + 1) (PowerSeries.exp F)).coeff k) := by
    rw [PowerSeries.coeff_trunc, PowerSeries.coeff_exp]
    split_ifs
    · exact mk_ratCast_nonneg _
    · simp
  have hfin_pow (r : F[X]) (hr : ∀ k, 0 ≤ mk (r.coeff k)) (l : ℕ) :
      ∀ k, 0 ≤ mk ((r ^ l).coeff k) := by
    induction l with
    | zero =>
      intro k
      rw [pow_zero, Polynomial.coeff_one]
      split_ifs <;> simp
    | succ l ih =>
      intro k
      rw [pow_succ, Polynomial.coeff_mul]
      exact finite_sum _ _ fun i _ => by rw [mk_mul]; exact add_nonneg (ih _) (hr _)
  have hfin (k : ℕ) : 0 ≤ mk (p.coeff k) := by
    dsimp only [p]
    rw [coeff_sub, sub_eq_add_neg]
    exact (le_min (hfin_pow _ hfinA m k) (by simpa using hfinB k)).trans (min_le_mk_add _ _)
  have hvanish (k : ℕ) (hk : k < d) : p.coeff k = 0 := by
    rw [hcoef k hk.le, ite_eq_right hk.ne, neg_zero]
  have h := stdPart_eval_div_pow p d hvanish hu hu₀ hfin
  have heval : p.eval u = truncExp n (u / (m : F)) ^ m - truncExp (n + 1) u := by
    simp only [p, d, eval_sub, eval_pow, eval_trunc_rescaled_exp]
    have h1 : (PowerSeries.trunc (n + 1 + 1) (PowerSeries.exp F)).eval u =
        truncExp (n + 1) u := by
      simpa only [PowerSeries.rescale_one, RingHom.id_apply, one_mul] using
        eval_trunc_rescaled_exp (n + 1) (1 : F) u
    rw [h1, show a * u = u / (m : F) by simp [a, div_eq_mul_inv, mul_comm]]
  have hleading : stdPart (p.coeff d) =
      -((m : ℝ) * (((m : ℝ)⁻¹) ^ d / (d ! : ℝ))) := by
    have ha : 0 ≤ mk a := by simp [a, mk_natCast hm]
    have hd : 0 ≤ mk (a ^ d) := by rw [mk_pow]; exact nsmul_nonneg ha _
    rw [hcoef d le_rfl, ite_eq_left rfl, stdPart_neg, stdPart_mul (mk_natCast_nonneg m)
      (finite_nat_div hd _), stdPart_nat_div hd, stdPart_pow_finite ha]
    simp [a]
  simpa only [d, heval, hleading] using h

end

end InfinitesimalPolynomialEstimates

section InfinitesimalExponentialEstimates

open Finset Polynomial ArchimedeanClass Filter
open scoped Nat Topology

noncomputable section

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

private theorem truncExp_inverse_error (d : ℕ) {u : F} (hu : 0 < mk u) (hu₀ : u ≠ 0) :
    0 ≤ ArchimedeanClass.mk ((1 - truncExp d u * truncExp d (-u)) / u ^ d) ∧
      stdPart ((1 - truncExp d u * truncExp d (-u)) / u ^ d) = 0 := by
  let a := PowerSeries.exp F
  let b := PowerSeries.rescale (-1 : F) a
  let p := 1 - PowerSeries.trunc (d + 1) a * PowerSeries.trunc (d + 1) b
  have hcoeff (k : ℕ) (hk : k ≤ d) : p.coeff k = 0 := by
    have hab : a * b = 1 := by
      have h := PowerSeries.exp_mul_exp_eq_exp_add (1 : F) (-1)
      simpa [a, b] using h
    dsimp only [p]
    have h := PowerSeries.coeff_mul_eq_coeff_trunc_mul_trunc a b (by omega : k < d + 1)
    rw [hab, ← Polynomial.coe_one, ← Polynomial.coe_mul, Polynomial.coeff_coe,
      Polynomial.coeff_coe] at h
    rw [coeff_sub, ← h, sub_self]
  have hfin (c : F) (hc : 0 ≤ mk c) (k : ℕ) :
      0 ≤ mk ((PowerSeries.trunc (d + 1) (PowerSeries.rescale c a)).coeff k) := by
    rw [PowerSeries.coeff_trunc, PowerSeries.coeff_rescale]
    dsimp only [a]
    rw [PowerSeries.coeff_exp]
    split_ifs
    · rw [mk_mul, mk_pow]
      exact add_nonneg (nsmul_nonneg hc _) (mk_ratCast_nonneg _)
    · simp
  have hA (k : ℕ) : 0 ≤ mk ((PowerSeries.trunc (d + 1) a).coeff k) := by
    simpa only [PowerSeries.rescale_one, RingHom.id_apply] using hfin 1 (by simp) k
  have hB (k : ℕ) : 0 ≤ mk ((PowerSeries.trunc (d + 1) b).coeff k) := hfin (-1) (by simp) k
  have hf (k : ℕ) : 0 ≤ mk (p.coeff k) := by
    dsimp only [p]
    rw [coeff_sub, sub_eq_add_neg]
    apply (le_min _ _).trans (min_le_mk_add _ _)
    · simp [Polynomial.coeff_one]
      split_ifs <;> simp
    · rw [mk_neg, Polynomial.coeff_mul]
      exact finite_sum _ _ fun i _ => by rw [mk_mul]; exact add_nonneg (hA _) (hB _)
  have h := stdPart_eval_div_pow p d (fun k hk => hcoeff k hk.le) hu hu₀ hf
  have heval : p.eval u = 1 - truncExp d u * truncExp d (-u) := by
    have hA' : (PowerSeries.trunc (d + 1) a).eval u = truncExp d u := by
      simpa [a] using eval_trunc_rescaled_exp d (1 : F) u
    simp [p, b, hA', a, eval_trunc_rescaled_exp]
  simpa only [heval, hcoeff d le_rfl, stdPart_zero] using h

private theorem finite_between {a b c : F} (ha : 0 ≤ mk a) (hc : 0 ≤ mk c)
    (hab : a ≤ b) (hbc : b ≤ c) : 0 ≤ mk b := by
  have hs : 0 ≤ mk (|a| + |c|) :=
    (le_min (by simpa using ha) (by simpa using hc)).trans (min_le_mk_add _ _)
  have h : |b| ≤ |(|a| + |c|)| := by
    rw [abs_of_nonneg (show 0 ≤ |a| + |c| from add_nonneg (abs_nonneg _) (abs_nonneg _)), abs_le]
    constructor <;> linarith [neg_abs_le a, le_abs_self c, abs_nonneg a, abs_nonneg c]
  exact hs.trans (mk_le_mk_of_abs h)

private theorem stdPart_exp_infinitesimal_error (e : FieldExponential F) {n : ℕ} (hn : Odd n)
    (lower : ∀ u, truncExp n u ≤ e.exp u) {u : F} (hu : 0 < mk u) (hu₀ : u ≠ 0) :
    0 ≤ mk ((e.exp u - truncExp (n + 1) u) / u ^ (n + 1)) ∧
    stdPart ((e.exp u - truncExp (n + 1) u) / u ^ (n + 1)) = 0 := by
  let d := n + 1
  let err := (e.exp u - truncExp d u) / u ^ d
  let bound (m : ℕ) := (m : ℝ) * (((m : ℝ)⁻¹) ^ d / (d ! : ℝ))
  have hd : Even d := hn.add_odd odd_one
  have hpow : 0 < u ^ d := lt_of_le_of_ne (hd.pow_nonneg u) (pow_ne_zero _ hu₀).symm
  have hnu : 0 < mk (-u) := by simpa using hu
  have hvalue {v : F} (hv : 0 < mk v) (k m : ℕ) :
      stdPart (truncExp k (v / (m : F))) = 1 := by
    rw [stdPart_truncExp k (finite_nat_div hv.le m), stdPart_nat_div hv.le,
      stdPart_eq_zero.mpr hv.ne', zero_div, truncExp_zero]
  have hApos (m : ℕ) : 0 < truncExp n (-u / (m : F)) := by
    apply pos_of_stdPart_pos
    rw [hvalue hnu]
    exact zero_lt_one
  have hbounds (m : ℕ) (hm : m ≠ 0) :
      ∃ L U : F, 0 ≤ mk L ∧ 0 ≤ mk U ∧ L ≤ err ∧ err ≤ U ∧
        stdPart L = -bound m ∧ stdPart U = bound m := by
    let A := truncExp n (-u / (m : F)) ^ m
    let L := (truncExp n (u / (m : F)) ^ m - truncExp d u) / u ^ d
    let U := (A⁻¹ - truncExp d u) / u ^ d
    have hpair : 0 ≤ mk U ∧ stdPart U = bound m := by
      have hA : 0 ≤ mk A := by
        dsimp only [A]
        rw [mk_pow]
        exact nsmul_nonneg (finite_truncExp n (finite_nat_div hnu.le m)) _
      have hAst : stdPart A = 1 := by
        dsimp only [A]
        rw [stdPart_pow_finite (finite_truncExp n (finite_nat_div hnu.le m)), hvalue hnu, one_pow]
      have hAeq : mk A = 0 := by
        by_contra h
        have := stdPart_eq_zero.mpr h
        rw [hAst] at this
        exact one_ne_zero this
      have hAid : A ≠ 0 := (pow_pos (hApos m) m).ne'
      let X₁ := (1 - truncExp d u * truncExp d (-u)) / u ^ d
      let X₂ := (A - truncExp d (-u)) / (-u) ^ d
      have hP : 0 ≤ mk (truncExp d u) := finite_truncExp d hu.le
      have hX₁ : 0 ≤ mk X₁ ∧ stdPart X₁ = 0 := truncExp_inverse_error d hu hu₀
      have hX₂ : 0 ≤ mk X₂ ∧ stdPart X₂ = -bound m :=
        finite_power_trunc_error n m hm hnu (neg_ne_zero.mpr hu₀)
      have hU : U = (X₁ - truncExp d u * X₂) / A := by
        dsimp only [U, X₁, X₂]
        rw [hd.neg_pow]
        field_simp [hAid, hu₀]
        ring
      have hPX₂ : 0 ≤ mk (truncExp d u * X₂) := by
        rw [mk_mul]
        exact add_nonneg hP hX₂.1
      have hbfin : 0 ≤ mk (X₁ - truncExp d u * X₂) := by
        rw [sub_eq_add_neg]
        exact (le_min hX₁.1 (by simpa using hPX₂)).trans (min_le_mk_add _ _)
      have hfU : 0 ≤ mk U := by rwa [hU, mk_div, hAeq, sub_zero]
      have hstU : stdPart U = bound m := by
        rw [hU, stdPart_div hbfin (by simp [hAeq]), stdPart_sub hX₁.1 hPX₂,
          stdPart_mul hP hX₂.1, hX₁.2, hX₂.2, hAst,
          stdPart_truncExp d hu.le, stdPart_eq_zero.mpr hu.ne', truncExp_zero]
        simp
      exact ⟨hfU, hstU⟩
    refine ⟨L, U, (finite_power_trunc_error n m hm hu hu₀).1, hpair.1,
      ?_, ?_, (finite_power_trunc_error n m hm hu hu₀).2, hpair.2⟩
    · apply div_le_div_of_nonneg_right _ hpow.le
      apply sub_le_sub_right
      apply exp_ge_truncExp_pow e lower u hm
      apply (pos_of_stdPart_pos (u := truncExp n (u / (m : F))) _).le
      rw [hvalue hu]
      exact zero_lt_one
    · apply div_le_div_of_nonneg_right _ hpow.le
      apply sub_le_sub_right
      have h := exp_ge_truncExp_pow e lower (-u) hm (hApos m).le
      rw [FieldExponential.neg e] at h
      simpa [A] using (inv_le_inv₀ (inv_pos.mpr (e.positive u)) (pow_pos (hApos m) m)).2 h
  obtain ⟨L, U, hL, hU, hLerr, hErrU, _, _⟩ := hbounds 1 (by decide)
  have he : 0 ≤ mk err := finite_between hL hU hLerr hErrU
  have hlim : Tendsto bound atTop (𝓝 0) := by
    have hv : Tendsto (fun m : ℕ => (m : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa only [one_div] using tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)
    have hlim' : Tendsto (fun m : ℕ => ((m : ℝ)⁻¹) ^ n / (d ! : ℝ)) atTop (𝓝 0) := by
      simpa only [zero_pow (odd_pos hn).ne', zero_div] using (hv.pow n).div_const (d ! : ℝ)
    refine hlim'.congr' ?_
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with m hm
    have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    dsimp only [bound, d]
    rw [pow_succ', ← mul_div_assoc, ← mul_assoc, mul_inv_cancel₀ hm', one_mul]
  have hall (m : ℕ) (hm : m ≠ 0) : -bound m ≤ stdPart err ∧ stdPart err ≤ bound m := by
    obtain ⟨a, b, ha, hb, hae, heb, hsa, hsb⟩ := hbounds m hm
    exact ⟨hsa ▸ stdPart_monotoneOn ha he hae, hsb ▸ stdPart_monotoneOn he hb heb⟩
  refine ⟨he, le_antisymm ?_ ?_⟩
  · exact ge_of_tendsto hlim ((eventually_ne_atTop (0 : ℕ)).mono fun m hm => (hall m hm).2)
  · exact le_of_tendsto (by simpa only [neg_zero] using hlim.neg)
      ((eventually_ne_atTop (0 : ℕ)).mono fun m hm => (hall m hm).1)

end

end InfinitesimalExponentialEstimates

section InfinitesimalSubstitution

open Finset Polynomial ArchimedeanClass
open scoped Nat

noncomputable section

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

private theorem finite_pow_diff_factor {s t : F} (hs : 0 ≤ mk s) (ht : 0 ≤ mk t) (k : ℕ) :
    ∃ v : F, 0 ≤ mk v ∧ s ^ k - t ^ k = (s - t) * v := by
  induction k with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨v, hv, he⟩ := ih
    refine ⟨s * v + t ^ k, ?_, ?_⟩
    · have h₁ : 0 ≤ mk (s * v) := by rw [mk_mul]; exact add_nonneg hs hv
      have h₂ : 0 ≤ mk (t ^ k) := by rw [mk_pow]; exact nsmul_nonneg ht _
      exact (le_min h₁ h₂).trans (min_le_mk_add _ _)
    · calc
        _ = s * (s ^ k - t ^ k) + (s - t) * t ^ k := by simp only [pow_succ]; ring
        _ = _ := by rw [he]; ring

private theorem finite_truncation_substitution (n j d : ℕ) {z s t : F}
    (hs : 0 ≤ mk s) (ht : 0 ≤ mk t)
    (hδ : 0 ≤ mk ((s - t) / z ^ d)) (hst : stdPart ((s - t) / z ^ d) = 0) :
    0 ≤ mk (((normGapPoly n z s).coeff j - (normGapPoly n z t).coeff j) / z ^ d) ∧
    stdPart (((normGapPoly n z s).coeff j - (normGapPoly n z t).coeff j) / z ^ d) = 0 := by
  let f (k : ℕ) := ((t ^ k / (k ! : F) - s ^ k / (k ! : F)) / z ^ d) *
    ((ascPochhammer ℕ k).coeff j : F)
  have hrewrite : ((normGapPoly n z s).coeff j - (normGapPoly n z t).coeff j) / z ^ d =
      ∑ k ∈ range (n + 1), f k := by
    rw [normGapPoly_coeff, normGapPoly_coeff]
    rw [show _ - _ = (∑ k ∈ range (n + 1), t ^ k / (k ! : F) * ((ascPochhammer ℕ k).coeff j : F)) -
        (∑ k ∈ range (n + 1), s ^ k / (k ! : F) * ((ascPochhammer ℕ k).coeff j : F)) by ring,
      ← sum_sub_distrib, sum_div]
    refine sum_congr rfl fun k _ => ?_
    dsimp only [f]
    ring
  have hft (k : ℕ) : 0 ≤ mk (f k) ∧ stdPart (f k) = 0 := by
    obtain ⟨v, hv, he⟩ := finite_pow_diff_factor hs ht k
    have he' : (t ^ k / (k ! : F) - s ^ k / (k ! : F)) / z ^ d =
        -(((s - t) / z ^ d) * v) / (k ! : F) := by
      rw [← sub_div, show t ^ k - s ^ k = -(s ^ k - t ^ k) by ring, he]
      ring
    have hfin : 0 ≤ mk (((s - t) / z ^ d) * v) := by rw [mk_mul]; exact add_nonneg hδ hv
    have hfin' : 0 ≤ mk (-(((s - t) / z ^ d) * v)) := by simpa using hfin
    have hfin'' := finite_nat_div hfin' (k !)
    dsimp only [f]
    rw [he']
    refine ⟨by rw [mk_mul]; exact add_nonneg hfin'' (mk_natCast_nonneg _), ?_⟩
    rw [stdPart_mul hfin'' (mk_natCast_nonneg _), stdPart_nat_div hfin', stdPart_neg,
      stdPart_mul hδ hv, hst, zero_mul, neg_zero, zero_div, zero_mul]
  rw [hrewrite]
  exact ⟨finite_sum _ _ (fun k _ => (hft k).1),
    (stdPart_sum_finite _ _ (fun k _ => (hft k).1)).trans (sum_eq_zero fun k _ => (hft k).2)⟩

private theorem infinitesimal_gap_substitution (e : FieldExponential F) {n : ℕ} (hn : Odd n)
    (lower : ∀ u, truncExp n u ≤ e.exp u) {z : F} (hz : 0 < mk z) (hz₀ : z ≠ 0) (j : ℕ) :
    let s := 1 - e.exp (-z)
    let t := 1 - truncExp (n + 1) (-z)
    0 ≤ mk (((normGapPoly n z s).coeff j - (normGapPoly n z t).coeff j) / z ^ (n + 1)) ∧
    stdPart (((normGapPoly n z s).coeff j - (normGapPoly n z t).coeff j) / z ^ (n + 1)) = 0 := by
  have hnz : 0 < mk (-z) := by simpa using hz
  have he := finite_exp_of_finite e lower hnz.le
  have ht := finite_truncExp (n + 1) hnz.le
  have hsub {a : F} (ha : 0 ≤ mk a) : 0 ≤ ArchimedeanClass.mk ((1 : F) - a) := by
    rw [sub_eq_add_neg]
    exact (le_min (by simp) (by simpa using ha)).trans (min_le_mk_add _ _)
  have h := stdPart_exp_infinitesimal_error e hn lower hnz (neg_ne_zero.mpr hz₀)
  have hpow : (-z) ^ (n + 1) = z ^ (n + 1) := (hn.add_odd odd_one).neg_pow z
  have hchange : ((1 - e.exp (-z)) - (1 - truncExp (n + 1) (-z))) / z ^ (n + 1) =
      -((e.exp (-z) - truncExp (n + 1) (-z)) / (-z) ^ (n + 1)) := by rw [hpow]; ring
  exact finite_truncation_substitution n j (n + 1) (hsub he) (hsub ht)
    (by rw [hchange, mk_neg]; exact h.1) (by rw [hchange, stdPart_neg, h.2, neg_zero])

private theorem gap_except_nonzero_infinitesimals (e : FieldExponential F) {n : ℕ} (hn : Odd n)
    (lower : ∀ u, truncExp n u ≤ e.exp u) {z w : F} (hz : z ≠ 0) (hw : 0 < w)
    (hlarge : mk z ≤ 0) :
    truncRising n w (1 - e.exp (-z)) < truncExp n (w * z) := by
  rcases hlarge.lt_or_eq with h | h
  · rcases lt_or_gt_of_ne hz with hneg | hpos
    · exact negative_infinite_gap e hn lower hneg h hw
    · exact positive_infinite_gap e hn hpos h hw
  · exact finite_noninfinitesimal_gap e hn lower h hw

end

end InfinitesimalSubstitution

section InfinitesimalCoefficientReduction

open Finset Polynomial ArchimedeanClass
open scoped Nat

noncomputable section

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

private def infinitesimalCoeffPolynomial (F : Type*) [Field F] [CharZero F] (n j : ℕ) : F[X] :=
  monomial j ((j ! : F)⁻¹) -
    ∑ k ∈ range (n + 1),
      C (((ascPochhammer ℕ k).coeff j : F) / (k ! : F)) *
        (1 - PowerSeries.trunc (n + 2) (PowerSeries.rescale (-1 : F) (PowerSeries.exp F))) ^ k

private theorem eval_infinitesimalCoeffPolynomial (n j : ℕ) (hj : j ≤ n) (u : F) :
    (infinitesimalCoeffPolynomial F n j).eval u =
      (normGapPoly n u (1 - truncExp (n + 1) (-u))).coeff j := by
  rw [normGapPoly_coeff, ite_eq_left hj]
  simp only [infinitesimalCoeffPolynomial, eval_sub, eval_monomial, eval_finsetSum, eval_mul,
    eval_C, eval_pow, eval_one, eval_trunc_rescaled_exp, neg_one_mul]
  simp only [div_eq_mul_inv]
  rw [mul_comm ((j ! : F)⁻¹)]
  congr 1
  exact sum_congr rfl fun k _ => by ring

private theorem finiteCoeff_infinitesimalCoeffPolynomial (n j k : ℕ) :
    0 ≤ mk ((infinitesimalCoeffPolynomial F n j).coeff k) := by
  let p := PowerSeries.trunc (n + 2) (PowerSeries.rescale (-1 : F) (PowerSeries.exp F))
  have hp (i : ℕ) : 0 ≤ mk (p.coeff i) := by
    dsimp only [p]
    rw [PowerSeries.coeff_trunc, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
    split_ifs
    · rw [mk_mul, mk_pow, mk_neg, mk_one, smul_zero, zero_add]
      exact mk_ratCast_nonneg _
    · simp
  have h₁ (i : ℕ) : 0 ≤ mk (((1 : F[X]) - p).coeff i) := by
    rw [coeff_sub, sub_eq_add_neg]
    apply (le_min _ _).trans (min_le_mk_add _ _)
    · rw [Polynomial.coeff_one]; split_ifs <;> simp
    · simpa using hp i
  have hpow (l i : ℕ) : 0 ≤ mk ((((1 : F[X]) - p) ^ l).coeff i) := by
    induction l generalizing i with
    | zero => rw [pow_zero, Polynomial.coeff_one]; split_ifs <;> simp
    | succ l ih =>
      rw [pow_succ, Polynomial.coeff_mul]
      exact finite_sum _ _ fun a _ => by rw [mk_mul]; exact add_nonneg (ih _) (h₁ _)
  have hleft : 0 ≤ mk ((monomial j ((j ! : F)⁻¹)).coeff k) := by
    rw [coeff_monomial]
    split_ifs
    · rw [mk_inv, mk_natCast (Nat.factorial_ne_zero _), neg_zero]
    · simp
  have hright : 0 ≤ mk ((∑ l ∈ range (n + 1),
      C (((ascPochhammer ℕ l).coeff j : F) / (l ! : F)) * (1 - p) ^ l).coeff k) := by
    rw [finsetSum_coeff]
    exact finite_sum _ _ fun l _ => by
      rw [coeff_C_mul, mk_mul]
      exact add_nonneg (finite_nat_div (mk_natCast_nonneg _) _) (hpow l k)
  change 0 ≤ mk ((monomial j ((j ! : F)⁻¹) - ∑ l ∈ range (n + 1),
      C (((ascPochhammer ℕ l).coeff j : F) / (l ! : F)) * (1 - p) ^ l).coeff k)
  rw [coeff_sub, sub_eq_add_neg]
  exact (le_min hleft (by simpa using hright)).trans (min_le_mk_add _ _)

private theorem question_of_infinitesimal_coefficients (e : FieldExponential F) {n : ℕ} (hn : Odd n)
    (lower : ∀ u, truncExp n u ≤ e.exp u)
    (hcoeff : ∀ j, 0 < j → j ≤ n →
      (∀ k < n + 1, (infinitesimalCoeffPolynomial F n j).coeff k = 0) ∧
      0 < stdPart ((infinitesimalCoeffPolynomial F n j).coeff (n + 1)))
    (x y : F) (hx : -1 < x) (hy : (n : F) < y) (hx₀ : x ≠ 0) :
    truncBinom n y x < e.exp (y * e.log (1 + x) (by linarith)) := by
  apply question_of_normalized_gap e n lower _ x y hx hy hx₀
  intro z w hz hw
  by_cases hzsmall : 0 < mk z
  · apply normGapPoly_eval_pos n z _ w (odd_pos hn) hw
    intro j hj hjn
    have h := stdPart_eval_div_pow (infinitesimalCoeffPolynomial F n j) (n + 1)
      (hcoeff j hj hjn).1 hzsmall hz (finiteCoeff_infinitesimalCoeffPolynomial n j)
    rw [eval_infinitesimalCoeffPolynomial n j hjn] at h
    have hsmall := infinitesimal_gap_substitution e hn lower hzsmall hz j
    let a := (normGapPoly n z (1 - e.exp (-z))).coeff j
    let b := (normGapPoly n z (1 - truncExp (n + 1) (-z))).coeff j
    change 0 < a
    change 0 ≤ mk (b / z ^ (n + 1)) ∧ _ at h
    change 0 ≤ mk ((a - b) / z ^ (n + 1)) ∧ _ at hsmall
    have hst : 0 < stdPart (a / z ^ (n + 1)) := by
      rw [show a / z ^ (n + 1) = (a - b) / z ^ (n + 1) + b / z ^ (n + 1) by ring,
        stdPart_add hsmall.1 h.1, hsmall.2, zero_add, h.2]
      exact (hcoeff j hj hjn).2
    have hpow : 0 < z ^ (n + 1) :=
      lt_of_le_of_ne ((hn.add_odd odd_one).pow_nonneg z) (pow_ne_zero _ hz).symm
    exact (div_pos_iff_of_pos_right hpow).mp (pos_of_stdPart_pos hst)
  · exact gap_except_nonzero_infinitesimals e hn lower hz hw (le_of_not_gt hzsmall)

/-- The coefficient identity needed to pass from formal substitution to the polynomial gap. -/
private def InfinitesimalCoefficientIdentity (F : Type*) [Field F] [CharZero F] (n : ℕ) : Prop :=
  ∀ j, 0 < j → j ≤ n → ∀ k ≤ n + 1,
    (infinitesimalCoeffPolynomial F n j).coeff k =
      if k = n + 1 then ((ascPochhammer ℕ (n + 1)).coeff j : F) / ((n + 1)! : F) else 0

end

end InfinitesimalCoefficientReduction

section FormalSeriesIdentity

open Finset
open scoped Nat

noncomputable section

namespace FormalRising

open PowerSeries

variable {A : Type*} [CommRing A] [Algebra ℚ A]

private def series (w : A) : PowerSeries A :=
  mk fun k => (ascPochhammer A k).eval w * algebraMap ℚ A (1 / (k ! : ℚ))

private theorem coeff_succ (w : A) (k : ℕ) :
    coeff (k + 1) (series w) * ((k : A) + 1) = (w + k) * coeff k (series w) := by
  simp only [series, coeff_mk, ascPochhammer_succ_eval]
  have hQ : (1 / ((k + 1)! : ℚ)) * ((k : ℚ) + 1) = 1 / (k ! : ℚ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    have hf : (k ! : ℚ) ≠ 0 := by positivity
    have hk : (k : ℚ) + 1 ≠ 0 := by positivity
    field_simp
  have h := congrArg (algebraMap ℚ A) hQ
  simp only [map_mul, map_add, map_natCast, map_one] at h
  calc
    _ = (ascPochhammer A k).eval w * (w + k) *
        (algebraMap ℚ A (1 / ((k + 1)! : ℚ)) * ((k : A) + 1)) := by ring
    _ = _ := by rw [h]; ring

@[simp] private theorem constantCoeff_series (w : A) : constantCoeff (series w) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, series, coeff_mk]
  simp

private theorem derivative_series_mul (w : A) :
    derivative (series w) * (1 - X) = C w * series w := by
  ext k
  rw [mul_sub, mul_one, map_sub, coeff_C_mul]
  cases k with
  | zero =>
    rw [coeff_zero_mul_X, sub_zero, coeff_derivative]
    simpa only [Nat.cast_zero, zero_add, add_zero, mul_one] using coeff_succ w 0
  | succ k =>
    rw [coeff_succ_mul_X, coeff_derivative, coeff_derivative]
    have h := coeff_succ w (k + 1)
    rw [Nat.cast_succ] at h
    simp only [Nat.cast_succ]
    linear_combination h

private theorem derivative_rescale_exp (a : A) :
    derivative (rescale a (exp A)) = C a * rescale a (exp A) := by
  ext k
  rw [coeff_derivative, coeff_C_mul, coeff_rescale, coeff_rescale]
  have h := congrArg (coeff k) (derivative_exp A)
  rw [coeff_derivative] at h
  rw [pow_succ]
  calc
    _ = (a * a ^ k) * (coeff (k + 1) (exp A) * ((k : A) + 1)) := by ring
    _ = _ := by rw [h]; ring

private def parameter : PowerSeries A := 1 - rescale (-1 : A) (exp A)

@[simp] private theorem constantCoeff_parameter : constantCoeff (parameter (A := A)) = 0 := by
  rw [parameter, map_sub, map_one, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale]
  simp

private theorem derivative_parameter : derivative (parameter (A := A)) = 1 - parameter := by
  rw [parameter, map_sub, derivative_one, zero_sub, derivative_rescale_exp]
  simp only [map_neg, map_one, neg_mul, one_mul, neg_neg, sub_sub_cancel]

private theorem unique_scaled_exp (w : A) (f : PowerSeries A)
    (hd : derivative f = C w * f) (hc : constantCoeff f = 1) :
    f = rescale w (exp A) := by
  ext k
  induction k with
  | zero => simp [coeff_zero_eq_constantCoeff_apply, hc, coeff_rescale]
  | succ k ih =>
    have h := congrArg (coeff k) hd
    have h' := congrArg (coeff k) (derivative_rescale_exp w)
    rw [coeff_derivative, coeff_C_mul, ih] at h
    rw [coeff_derivative, coeff_C_mul] at h'
    have hunit : IsUnit (((k + 1 : ℕ) : A)) := by
      have hq : IsUnit ((k + 1 : ℕ) : ℚ) := isUnit_iff_ne_zero.mpr (by positivity)
      simpa using hq.map (algebraMap ℚ A)
    exact hunit.mul_right_cancel (by simpa only [Nat.cast_succ] using h.trans h'.symm)

private theorem series_subst_parameter (w : A) :
    (series w).subst (parameter (A := A)) = rescale w (exp A) := by
  have hsub : HasSubst (parameter (A := A)) :=
    HasSubst.of_constantCoeff_zero' constantCoeff_parameter
  apply unique_scaled_exp w
  · rw [derivative_subst hsub, derivative_parameter]
    have h := congrArg (fun f : PowerSeries A => f.subst (parameter (A := A)))
      (derivative_series_mul w)
    rw [subst_mul hsub, subst_mul hsub, subst_sub hsub, subst_X hsub, subst_C] at h
    have hOne : (1 : PowerSeries A).subst (parameter (A := A)) = 1 := by
      rw [← coe_substAlgHom hsub, map_one]
    rw [hOne] at h
    exact h
  · rw [constantCoeff_eq, constantCoeff_subst_of_constantCoeff_zero constantCoeff_parameter,
      constantCoeff_series, map_one]

end FormalRising

end

end FormalSeriesIdentity

section TruncatedSeriesIdentity

open PowerSeries

namespace FormalRising

noncomputable section

variable {A : Type*} [CommRing A] [Algebra ℚ A]

private theorem coeff_parameter_one : coeff 1 (parameter (A := A)) = 1 := by
  rw [parameter, map_sub, coeff_one, coeff_rescale, coeff_exp]
  simp

private theorem truncated_series_subst_coeff (w : A) (d k : ℕ) (hk : k ≤ d) :
    coeff k ((↑((series w).trunc d) : PowerSeries A).subst (parameter (A := A))) =
      coeff k (rescale w (exp A)) - (if k = d then coeff d (series w) else 0) := by
  let t := parameter (A := A)
  let q := PowerSeries.mk (fun i => coeff (i + 1) t)
  let r := PowerSeries.mk (fun i => coeff (i + d) (series w))
  have hq : t = X * q := by
    have h := eq_X_pow_mul_shift_add_trunc 1 t
    change t = X ^ 1 * q + (↑(t.trunc 1) : PowerSeries A) at h
    simpa [trunc_one_left, coeff_zero_eq_constantCoeff_apply, t] using h
  have hq₀ : constantCoeff q = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    dsimp only [q]
    rw [coeff_mk, zero_add]
    exact coeff_parameter_one
  have hg : (series w).subst t =
      X ^ d * (q ^ d * r.subst t) + (↑((series w).trunc d) : PowerSeries A).subst t := by
    have h : series w = X ^ d * r + (↑((series w).trunc d) : PowerSeries A) :=
      eq_X_pow_mul_shift_add_trunc d (series w)
    have ht : HasSubst t := HasSubst.of_constantCoeff_zero' constantCoeff_parameter
    conv_lhs => rw [h]
    rw [subst_add ht, subst_mul ht, subst_pow ht, subst_X ht, hq, mul_pow, mul_assoc]
  have hc₀ : coeff 0 (q ^ d * r.subst t) = coeff d (series w) := by
    rw [coeff_zero_eq_constantCoeff_apply, map_mul, map_pow, hq₀, one_pow, one_mul,
      constantCoeff_eq, constantCoeff_subst_of_constantCoeff_zero
        (show MvPowerSeries.constantCoeff t = 0 from constantCoeff_parameter),
      Algebra.algebraMap_self, RingHom.id_apply,
      ← coeff_zero_eq_constantCoeff_apply]
    dsimp only [r]
    rw [coeff_mk, zero_add]
  have h := congrArg (coeff k) hg
  change coeff k ((series w).subst t) = _ at h
  rw [show (series w).subst t = rescale w (exp A) from series_subst_parameter w,
    map_add, coeff_X_pow_mul'] at h
  rcases hk.eq_or_lt with rfl | hlt
  · simp only [le_refl, ite_true, Nat.sub_self, hc₀] at h ⊢
    linear_combination -h
  · simp only [not_le.mpr hlt, hlt.ne, ite_false, zero_add, sub_zero] at h ⊢
    exact h.symm

private theorem truncated_formal_gap_coeff (w : A) (d k : ℕ) (hk : k ≤ d) :
    coeff k ((↑((rescale w (exp A)).trunc d) : PowerSeries A) -
      (↑((series w).trunc d) : PowerSeries A).subst (parameter (A := A))) =
      if k = d then coeff d (series w) - coeff d (rescale w (exp A)) else 0 := by
  rw [map_sub, Polynomial.coeff_coe, coeff_trunc, truncated_series_subst_coeff w d k hk]
  rcases hk.eq_or_lt with rfl | hlt
  · simp
  · simp [hlt, hlt.ne]

end
end FormalRising

end TruncatedSeriesIdentity

section BernoulliInequality

open Finset Polynomial ArchimedeanClass
open scoped Nat

noncomputable section

open FormalRising

section Coefficients

variable {F : Type*} [Field F] [CharZero F]

private theorem factorial_scalar (i : ℕ) :
    algebraMap ℚ F[X] (1 / (i ! : ℚ)) = Polynomial.C ((i ! : F)⁻¹) := by
  rw [IsScalarTower.algebraMap_eq ℚ F F[X], RingHom.comp_apply, Polynomial.algebraMap_eq]
  simp

private theorem coeff_series_X (i j : ℕ) :
    (PowerSeries.coeff i (series (Polynomial.X : F[X]))).coeff j =
      ((ascPochhammer ℕ i).coeff j : F) / (i ! : F) := by
  rw [series, PowerSeries.coeff_mk, ascPochhammer_eval₂ (Polynomial.C : F →+* F[X]),
    eval₂_C_X, factorial_scalar, Polynomial.coeff_mul_C,
    ← ascPochhammer_map (Nat.castRingHom F), Polynomial.coeff_map, div_eq_mul_inv]
  rfl

private theorem coeff_rescale_X (i j : ℕ) :
    (PowerSeries.coeff i (PowerSeries.rescale (Polynomial.X : F[X])
      (PowerSeries.exp F[X]))).coeff j = (Polynomial.monomial j ((j ! : F)⁻¹)).coeff i := by
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, factorial_scalar,
    Polynomial.coeff_mul_C, Polynomial.coeff_X_pow, Polynomial.coeff_monomial]
  split_ifs with h
  · subst j
    exact one_mul _
  · exact zero_mul _

private theorem coeff_parameter_pow (d k l : ℕ) (hk : k < d + 1) :
    PowerSeries.coeff k ((parameter (A := F[X])) ^ l) =
      Polynomial.C ((((1 : F[X]) - PowerSeries.trunc (d + 1)
        (PowerSeries.rescale (-1 : F) (PowerSeries.exp F))) ^ l).coeff k) := by
  let t := parameter (A := F)
  have ht : t.map Polynomial.C = parameter (A := F[X]) := by
    unfold t parameter
    rw [map_sub, map_one, ← PowerSeries.rescale_map, PowerSeries.map_exp, map_neg, map_one]
  have htr : t.trunc (d + 1) = 1 - PowerSeries.trunc (d + 1)
      (PowerSeries.rescale (-1 : F) (PowerSeries.exp F)) := by
    dsimp only [t, parameter]
    rw [map_sub, PowerSeries.trunc_one]
  have hpow := congrArg (fun p : F[X] => p.coeff k) (PowerSeries.trunc_trunc_pow t (d + 1) l)
  simp only [PowerSeries.coeff_trunc, ite_eq_left hk, ← Polynomial.coe_pow,
    Polynomial.coeff_coe] at hpow
  rw [← ht, ← map_pow, PowerSeries.coeff_map, ← hpow, htr]

private theorem infinitesimalCoefficientIdentity (n : ℕ) : InfinitesimalCoefficientIdentity F n := by
  intro j _ hj k hk
  let t := parameter (A := F[X])
  have ht : PowerSeries.HasSubst t :=
    PowerSeries.HasSubst.of_constantCoeff_zero' constantCoeff_parameter
  have h := congrArg (fun p : F[X] => p.coeff j)
    (truncated_formal_gap_coeff (Polynomial.X : F[X]) (n + 1) k hk)
  change (PowerSeries.coeff k ((↑((PowerSeries.rescale (Polynomial.X : F[X])
    (PowerSeries.exp F[X])).trunc (n + 1)) : PowerSeries F[X]) -
    (↑((series (Polynomial.X : F[X])).trunc (n + 1)) : PowerSeries F[X]).subst t)).coeff j =
    _ at h
  have hsubst : (↑((series (Polynomial.X : F[X])).trunc (n + 1)) :
      PowerSeries F[X]).subst t =
      ∑ l ∈ range (n + 1), PowerSeries.C
        (PowerSeries.coeff l (series (Polynomial.X : F[X]))) * t ^ l := by
    rw [PowerSeries.subst_coe ht, PowerSeries.trunc_apply, Nat.Ico_zero_eq_range, map_sum]
    apply sum_congr rfl
    intro l _
    change Polynomial.eval₂ (PowerSeries.C : F[X] →+* PowerSeries F[X]) t
      (Polynomial.monomial l (PowerSeries.coeff l (series (Polynomial.X : F[X])))) = _
    rw [Polynomial.eval₂_monomial]
  rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc, hsubst, map_sum,
    Polynomial.coeff_sub, Polynomial.finsetSum_coeff] at h
  have hleft : (if k < n + 1 then PowerSeries.coeff k (PowerSeries.rescale
      (Polynomial.X : F[X]) (PowerSeries.exp F[X])) else 0).coeff j =
      (Polynomial.monomial j ((j ! : F)⁻¹)).coeff k := by
    split_ifs with hlt
    · exact coeff_rescale_X k j
    · rw [Polynomial.coeff_zero, Polynomial.coeff_monomial, ite_eq_right (by omega : j ≠ k)]
  rw [hleft] at h
  have hterm (l : ℕ) :
      (PowerSeries.coeff k (PowerSeries.C (PowerSeries.coeff l
        (series (Polynomial.X : F[X]))) * t ^ l)).coeff j =
      (Polynomial.C (((ascPochhammer ℕ l).coeff j : F) / (l ! : F)) *
        (1 - PowerSeries.trunc (n + 2)
          (PowerSeries.rescale (-1 : F) (PowerSeries.exp F))) ^ l).coeff k := by
    rw [PowerSeries.coeff_C_mul, show t = parameter (A := F[X]) from rfl,
      coeff_parameter_pow (F := F) (n + 1) k l (by omega), Polynomial.coeff_mul_C,
      coeff_series_X, Polynomial.coeff_C_mul]
  simp_rw [hterm] at h
  rw [infinitesimalCoeffPolynomial, Polynomial.coeff_sub, Polynomial.finsetSum_coeff, h]
  split_ifs with heq
  · rw [Polynomial.coeff_sub, coeff_series_X, coeff_rescale_X,
      Polynomial.coeff_monomial, ite_eq_right (by omega : j ≠ n + 1), sub_zero]
  · exact Polynomial.coeff_zero j

end Coefficients

section OrderedField

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

private theorem question_5_4_strict (e : FieldExponential F) {n : ℕ} (hn : Odd n)
    (lower : ∀ u, truncExp n u ≤ e.exp u)
    (x y : F) (hx : -1 < x) (hy : (n : F) < y) (hx₀ : x ≠ 0) :
    truncBinom n y x < e.exp (y * e.log (1 + x) (by linarith)) := by
  apply question_of_infinitesimal_coefficients e hn lower _ x y hx hy hx₀
  intro j hj hjn
  have h := infinitesimalCoefficientIdentity (F := F) n j hj hjn
  constructor
  · intro k hk
    rw [h k hk.le, ite_eq_right hk.ne]
  · rw [h (n + 1) le_rfl, ite_eq_left rfl, stdPart_nat_div (mk_natCast_nonneg _),
      stdPart_natCast]
    have hnat := risingCoeff_pos (n + 1) j hj (by omega)
    exact div_pos (by exact_mod_cast hnat) (by positivity)

/-- The odd-degree Bernoulli inequality, with equality exactly at `x = 0`. -/
theorem question_5_4 (e : FieldExponential F) {n : ℕ} (hn : Odd n)
    (lower : ∀ u, truncExp n u ≤ e.exp u)
    (x y : F) (hx : -1 < x) (hy : (n : F) < y) :
    truncBinom n y x ≤ e.exp (y * e.log (1 + x) (by linarith)) ∧
      (truncBinom n y x = e.exp (y * e.log (1 + x) (by linarith)) ↔ x = 0) := by
  by_cases h : x = 0
  · subst x
    have heq : truncBinom n y 0 = e.exp (y * e.log (1 + 0) (by positivity)) := by
      simpa only [add_zero] using question_at_zero e n y
    exact ⟨heq.le, iff_of_true heq rfl⟩
  · have hlt := question_5_4_strict e hn lower x y hx hy h
    exact ⟨hlt.le, iff_of_false hlt.ne h⟩

end OrderedField

end

end BernoulliInequality

end D5.S3.Analysis.KovalyovOddBernoulli
