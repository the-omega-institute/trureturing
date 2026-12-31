/- GID: D5/S3/Analytic/EulerGerm/GoldenGermCriticalStripZeros
   generality: I
   mirror-B: D5/B/S3/Analytic/EulerGerm/GoldenGermCriticalStripZeros
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Local zeros, the critical half-plane and real orders of the golden Euler germ. -/

import D5.S3.Analytic.EulerGerm.GoldenGermContinuation
import D5.S3.Analytic.EulerGerm.GoldenGermSecondOrderRealAxisSign
import D5.S3.Analytic.EulerGerm.LocalFactorCriticalLineNonvanishing
import Batteries.Tactic.OpenPrivate

/-! Zero detection and singularities of the normal golden continuation. -/

noncomputable section

namespace D5.S3.Analytic.EulerGerm.GoldenGermCriticalStripZeros

open D5.S3.Analytic.GoldenEulerBeta GoldenLocalFactor GoldenCorrectedProduct
open FiniteIntegerEulerCancellation GoldenGermContinuation LocalFactorZeroDivisor
open GoldenGermSecondOrderFactorization LocalFactorCriticalLineNonvanishing
open D5.S3.Analytic.Regularity.GoldenGermSecondNormalizedFactorRegularity
open D5.S3.Analytic.Isolation.GoldenAuxiliaryZetaNonzero
open D5.S3.Analytic.Isolation.MeromorphicContinuationUniqueness
open Filter Topology

local notation "a₂" => (Real.goldenRatio ^ 2 : ℝ)
local notation "a₃" => (Real.goldenRatio ^ 3 : ℝ)
local notation "d" => (2 * Real.goldenRatio ^ 2 : ℝ)
local notation "b₄" => (1 / Real.goldenRatio ^ 4 : ℝ)

variable {M N : ℕ}

open private weight_lower mode_value zeta_meromorphic
  from D5.S3.Analytic.EulerGerm.GoldenGermContinuation
open private normalized_mode_norm_lt_one from D5.S3.Analytic.EulerGerm.LocalFactorZeroDivisor
open private germLocalFactor_nonzero_of_five_le_of_criticalSigma_le_re
  real_local_factor_summable natCast_le_o5Beta
  from D5.S3.Analytic.EulerGerm.LocalFactorCriticalLineNonvanishing
open private ofReal_real_local_factor_eq
  from D5.S3.Analytic.Regularity.GoldenGermSecondNormalizedFactorRegularity
open private riemannZeta_ne_zero_of_real_pos
  from D5.S3.Analytic.Isolation.GoldenAuxiliaryZetaNonzero

open EvaluatedEulerCertificate GermProductNonvanishingAboveTwoThirds

private theorem mode_ne (u : FunctionMode (Fin M) N) (p : Nat.Primes)
    {s : ℂ} (hs : 0 < s.re) :
    1 - monomialValue u.val (point (fun j => o5Beta (j.val + 1)) p s) ≠ 0 := by
  rw [mode_value]
  have h := normalized_mode_norm_lt_one s hs _ (lt_of_lt_of_le
    (by positivity : 0 < a₂) (weight_lower u)) p
  intro he
  rw [← sub_eq_zero.mp he, norm_one] at h
  exact lt_irrefl _ h

private theorem re_pos_of_local_ne {s : ℂ} {p : Nat.Primes}
    (h : germLocalFactor s p ≠ 0) : 0 < s.re := by
  have ht : Summable (fun v : ℕ => (p : ℂ) ^ (-s * (o5Beta v : ℂ))) := by
    by_contra hn
    exact h (tsum_eq_zero_of_not_summable hn)
  obtain ⟨v, hv⟩ := (ht.tendsto_atTop_zero.norm.eventually
    (gt_mem_nhds (by simp : ‖(0 : ℂ)‖ < 1))).exists
  change ‖(p : ℂ) ^ (-s * (o5Beta v : ℂ))‖ < 1 at hv
  rw [Complex.norm_natCast_cpow_of_pos p.prop.pos] at hv
  simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero] at hv
  by_contra! hn
  have hb : 0 ≤ o5Beta v := (Nat.cast_nonneg _).trans (natCast_le_o5Beta v)
  exact hv.not_ge (Real.one_le_rpow (by exact_mod_cast p.prop.one_lt.le)
    (mul_nonneg (neg_nonneg.mpr hn) hb))

/-- Absolute summability of deviations suffices for arbitrary signed corrections. -/
theorem golden_corrected_product_zero_iff (M N : ℕ)
    (c : FunctionMode (Fin M) N → ℤ) (s : ℂ)
    (h : Summable (fun p => ‖goldenCorrected M N c p s - 1‖)) :
    (∏' p, goldenCorrected M N c p s) = 0 ↔
      ∃ p : Nat.Primes, germLocalFactor s p = 0 := by
  constructor
  · intro hz
    by_contra! hn
    have hs := re_pos_of_local_ne (p := ⟨2, Nat.prime_two⟩) (hn _)
    have he (p : Nat.Primes) :
        1 + (goldenCorrected M N c p s - 1) = goldenCorrected M N c p s := by ring
    have hne := tprod_one_add_ne_zero_of_summable
      (f := fun p => goldenCorrected M N c p s - 1) (fun p => by
        rw [he]
        exact mul_ne_zero (hn p) (Finset.prod_ne_zero_iff.mpr fun u _ =>
          zpow_ne_zero _ (mode_ne u p hs))) h
    exact hne ((tprod_congr he).trans hz)
  · rintro ⟨p, hp⟩
    exact tprod_of_exists_eq_zero ⟨p, by simp [goldenCorrected, hp]⟩

private theorem real_strict (σ : ℝ) (hσ : 0 < σ) (p : Nat.Primes) :
    1 < (germLocalFactor (σ : ℂ) p).re := by
  rw [← ofReal_real_local_factor_eq σ p, Complex.ofReal_re]
  have h := real_local_factor_summable hσ p p.prop
  rw [h.tsum_eq_zero_add, o5_beta_zero, mul_zero, Real.rpow_zero]
  have hp : 0 < (p : ℝ) := by exact_mod_cast p.prop.pos
  exact lt_add_of_pos_right _ (((summable_nat_add_iff
    (f := fun v => (p : ℝ) ^ (-σ * o5Beta v)) 1).mpr h).tsum_pos
    (fun _ => Real.rpow_nonneg hp.le _) 0 (Real.rpow_pos_of_pos hp _))

private theorem real_ne (σ : ℝ) (hσ : 0 < σ) (p : Nat.Primes) :
    germLocalFactor (σ : ℂ) p ≠ 0 := by
  intro hz
  have h := real_strict σ hσ p
  norm_num [hz] at h

theorem golden_real_factors (σ : ℝ) (hσ : 0 < σ) :
    (∀ p : Nat.Primes, 1 < (germLocalFactor (σ : ℂ) p).re) ∧
    ∀ (M N : ℕ) (c : FunctionMode (Fin M) N → ℤ),
      Summable (fun p => ‖goldenCorrected M N c p (σ : ℂ) - 1‖) →
      (∏' p, goldenCorrected M N c p (σ : ℂ)) ≠ 0 := by
  refine ⟨real_strict σ hσ, fun M N c h hz => ?_⟩
  obtain ⟨p, hp⟩ := (golden_corrected_product_zero_iff M N c _ h).mp hz
  exact real_ne σ hσ p hp

theorem golden_local_zeros (s : ℂ) (hs : 1 / d ≤ s.re) :
    (∃ p : Nat.Primes, germLocalFactor s p = 0) ↔
      germLocalFactor s 2 = 0 ∨ germLocalFactor s 3 = 0 := by
  constructor
  · rintro ⟨⟨p, hp⟩, h⟩
    change germLocalFactor s p = 0 at h
    by_cases h5 : 5 ≤ p
    · exact (germLocalFactor_nonzero_of_five_le_of_criticalSigma_le_re hp h5 hs h).elim
    have hp2 := hp.two_le
    have : p ≤ 4 := by omega
    interval_cases p
    · exact .inl h
    · exact .inr h
    · norm_num at hp
  · rintro (h | h)
    · exact ⟨⟨2, Nat.prime_two⟩, h⟩
    · exact ⟨⟨3, Nat.prime_three⟩, h⟩

/-- The same coefficients work at every admissible cutoff, including its boundary. -/
theorem golden_corrected_closed (M N : ℕ) :
    ∃ c : FunctionMode (Fin M) N → ℤ, ∀ s : ℂ,
      2 ≤ s.re * o5Beta (M + 1) → 2 ≤ (N + 1 : ℝ) * s.re * a₂ →
      Summable (fun p => ‖goldenCorrected M N c p s - 1‖) ∧
        ((∏' p, goldenCorrected M N c p s) = 0 ↔
          ∃ p : Nat.Primes, germLocalFactor s p = 0) := by
  obtain ⟨c, hc⟩ := golden_corrected_product M N
  refine ⟨c, fun s hm hn => ?_⟩
  obtain ⟨C, h, _⟩ := hc s.re hm hn
  have hs : 0 < s.re := by
    by_contra! he
    have := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ (N + 1 : ℝ)) he)
      (sq_nonneg Real.goldenRatio)
    linarith
  have hsum : Summable (fun p : Nat.Primes => C / (p : ℝ) ^ 2) := by
    refine ((Nat.Primes.summable_rpow.mpr (by norm_num : -(2 : ℝ) < -1)).mul_left C).congr ?_
    intro p
    rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_ofNat, div_eq_mul_inv]
  suffices ht : Summable (fun p => ‖goldenCorrected M N c p s - 1‖) from
    ⟨ht, golden_corrected_product_zero_iff M N c s ht⟩
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) hsum
  refine le_on_closure (s := {w : ℂ | s.re < w.re})
    (f := fun w => ‖goldenCorrected M N c p w - 1‖)
    (g := fun _ => C / (p : ℝ) ^ 2) (h p).2 ?_ continuousOn_const (by simp)
  rw [Complex.closure_setOfPred_lt_re]
  intro w hw
  have hw' : 0 < w.re := hs.trans_le hw
  apply ContinuousAt.continuousWithinAt
  apply ContinuousAt.norm
  refine ContinuousAt.sub ?_ continuousAt_const
  unfold goldenCorrected
  refine ((germLocalFactor_analyticOnNhd_pos p p.prop w hw').continuousAt).mul ?_
  let F (u : FunctionMode (Fin M) N) (v : ℂ) :=
    (1 - monomialValue u.val (point (fun j => o5Beta (j.val + 1)) p v)) ^ c u
  refine tendsto_finsetProd (f := F) (a := fun u => F u w) Finset.univ ?_
  intro u _
  refine ContinuousAt.zpow₀ (a := w) (f := fun v : ℂ =>
    1 - monomialValue u.val (point (fun j => o5Beta (j.val + 1)) p v))
    ?_ (c u) (.inl (mode_ne u p hw'))
  simp_rw [mode_value]
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  simp_rw [Complex.cpow_def_of_ne_zero hp]
  fun_prop

private abbrev scaled (a : ℝ) := riemannZeta ∘ fun z : ℂ => (a : ℂ) * z

private abbrev remainder (s : ℂ) :=
  ∏' p : Nat.Primes, (1 - (p : ℂ) ^ (-s * (a₃ : ℂ))) *
    (1 + (p : ℂ) ^ (-s * (a₂ : ℂ)))⁻¹ * germLocalFactor s p

private abbrev model := scaled a₂ * scaled a₃ * (scaled d)⁻¹ * remainder

private theorem levels : 0 < a₂ ∧ a₂ < a₃ ∧ a₃ < d ∧ d < Real.goldenRatio ^ 4 := by
  have h := Real.one_lt_goldenRatio
  have e : a₃ = 2 * Real.goldenRatio + 1 := by
    rw [show a₃ = a₂ * Real.goldenRatio by ring, Real.goldenRatio_sq]
    nlinarith [Real.goldenRatio_sq]
  have e' : Real.goldenRatio ^ 4 = 3 * Real.goldenRatio + 2 := by
    rw [show Real.goldenRatio ^ 4 = a₃ * Real.goldenRatio by ring, e]
    nlinarith [Real.goldenRatio_sq]
  rw [e', e, Real.goldenRatio_sq]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem room : b₄ < 1 / d :=
  one_div_lt_one_div_of_lt (by positivity) levels.2.2.2

private theorem scaled_mer (a : ℝ) (s : ℂ) : MeromorphicAt (scaled a) s :=
  (zeta_meromorphic _).comp_analyticAt
    (show AnalyticAt ℂ (fun z : ℂ => (a : ℂ) * z) s from analyticAt_const.mul analyticAt_id)

private theorem scaled_an (a : ℝ) {s : ℂ} (hs : s.im ≠ 0) : AnalyticAt ℂ (scaled a) s := by
  have h : (a : ℂ) * s ≠ 1 := by
    intro he
    have hi := congrArg Complex.im he
    simp [hs] at hi
    simp [hi] at he
  exact (analyticOn_riemannZeta ((a : ℂ) * s) h).comp
    (show AnalyticAt ℂ (fun z : ℂ => (a : ℂ) * z) s from analyticAt_const.mul analyticAt_id)

private theorem rem_an {s : ℂ} (hs : b₄ < s.re) : AnalyticAt ℂ remainder s :=
  golden_germ_second_normalized_factor_regularity.1 s hs

private theorem model_mer : MeromorphicOn model {s : ℂ | b₄ < s.re} :=
  fun s hs => (((scaled_mer a₂ s).mul (scaled_mer a₃ s)).mul
    (scaled_mer d s).inv).mul (rem_an hs).meromorphicAt

private theorem comparison {Z : ℂ → ℂ} (hz : MeromorphicOn Z {s : ℂ | b₄ < s.re})
    (he : ∀ s : ℂ, 1 / a₂ < s.re → Z s = ∏' p : Nat.Primes, germLocalFactor s p)
    {s : ℂ} (hs : b₄ < s.re) : Z =ᶠ[𝓝[≠] s] model := by
  let U := {z : ℂ | b₄ < z.re}
  let V := {z : ℂ | 1 / a₂ < z.re}
  have hu : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hv : IsOpen V := isOpen_lt continuous_const Complex.continuous_re
  have sub : V ⊆ U := fun z h => lt_trans (room.trans
    (one_div_lt_one_div_of_lt levels.1 (levels.2.1.trans levels.2.2.1))) h
  have hvm : (1 : ℂ) ∈ V := by
    change 1 / a₂ < (1 : ℂ).re
    rw [Complex.one_re, div_lt_one levels.1, Real.goldenRatio_sq]
    linarith [Real.goldenRatio_pos]
  have eq : Set.EqOn (toMeromorphicNFOn Z U) (toMeromorphicNFOn model U) U := by
    apply meromorphic_continuation_unique hu (convex_halfSpace_re_gt _).isPreconnected
      hv ⟨1, hvm⟩ sub (meromorphicNFOn_toMeromorphicNFOn _ _)
      (meromorphicNFOn_toMeromorphicNFOn _ _)
    obtain ⟨F, ⟨hF, hprod⟩, _⟩ := golden_germ_second_order_factorization.1
    intro z hz'
    have near : Z =ᶠ[𝓝 z] model := (hv.eventually_mem hz').mono fun w hw =>
      (he w hw).trans ((hF ⟨w, sub hw⟩ hw).symm.trans (hprod _))
    rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hz (sub hz'),
      toMeromorphicNFOn_eq_toMeromorphicNFAt model_mer (sub hz')]
    exact (toMeromorphicNFAt_eventuallyEq_nhds_congr
      (near.filter_mono nhdsWithin_le_nhds)).eq_of_nhds
  have hnear : toMeromorphicNFOn Z U =ᶠ[𝓝 s] toMeromorphicNFOn model U :=
    (hu.eventually_mem hs).mono fun _ h => eq h
  exact (hz.toMeromorphicNFOn_eq_self_on_nhdsNE hs).symm.trans
    ((hnear.filter_mono nhdsWithin_le_nhds).trans
      (model_mer.toMeromorphicNFOn_eq_self_on_nhdsNE hs))

section Coefficients

open MvPolynomial

private def jet (j : Fin M) (P : MvPolynomial (Fin M) ℤ) (x y : ℤ) : Prop :=
  constantCoeff P = 1 ∧ P.coeff (Finsupp.single j 1) = -x ∧
    2 * P.coeff (Finsupp.single j 2) = x * (x - 1) - 2 * y

private theorem jet_mul {j : Fin M} {P Q : MvPolynomial (Fin M) ℤ} {x y z w : ℤ}
    (hp : jet j P x y) (hq : jet j Q z w) : jet j (P * Q) (x + z) (y + w) := by
  obtain ⟨hp, h₁, h₂⟩ := hp
  obtain ⟨hq, h₃, h₄⟩ := hq
  refine ⟨by rw [map_mul, hp, hq, one_mul], ?_, ?_⟩
  · rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, ← constantCoeff_eq, hp, hq, h₁, h₃]
  · rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, ← constantCoeff_eq, hp, hq, h₁, h₃]
    rw [← Finsupp.single_tsub, show (2 : ℕ) - 1 = 1 by decide, h₃]
    linear_combination h₂ + h₄

private theorem jet_one (j : Fin M) : jet j 1 0 0 := by
  simp [jet, coeff_one, eq_comm (a := (0 : Fin M →₀ ℕ))]

private theorem jet_pow {j : Fin M} {P : MvPolynomial (Fin M) ℤ} {x y : ℤ}
    (hp : jet j P x y) (n : ℕ) : jet j (P ^ n) (n * x) (n * y) := by
  induction n with
  | zero => simpa using jet_one j
  | succ n ih => simpa [pow_succ, add_mul] using jet_mul ih hp

private def count (c : FunctionMode (Fin M) N → ℤ) (j : Fin M) (k : ℕ) : ℤ :=
  ∑ u, if polynomialMode N u = Finsupp.single j k then ((c u).toNat : ℤ) else 0

private theorem jet_correction (c : FunctionMode (Fin M) N → ℤ) (j : Fin M) :
    jet j (correctionProduct (polynomialMode N) c) (count c j 1) (count c j 2) := by
  classical
  unfold correctionProduct count
  generalize (Finset.univ : Finset (FunctionMode (Fin M) N)) = S
  induction S using Finset.induction_on with
  | empty => simpa using jet_one j
  | @insert u S hu ih =>
    rw [Finset.prod_insert hu, Finset.sum_insert hu, Finset.sum_insert hu]
    refine jet_mul ?_ ih
    have hne : polynomialMode N u ≠ 0 := by
      intro h
      have h' : u.val = 0 := by
        simpa [polynomialMode] using congrArg (fun f : Fin M →₀ ℕ => (f : Fin M → ℕ)) h
      simpa [h'] using u.prop.1
    have h : jet j (1 - monomial (polynomialMode N u) 1)
        (if polynomialMode N u = Finsupp.single j 1 then 1 else 0)
        (if polynomialMode N u = Finsupp.single j 2 then 1 else 0) := by
      simp only [jet, map_sub, map_one, constantCoeff_monomial, ite_eq_right hne,
        coeff_sub, coeff_one, coeff_monomial]
      have h₁ : (0 : Fin M →₀ ℕ) ≠ Finsupp.single j 1 :=
        (Finsupp.single_ne_zero.mpr one_ne_zero).symm
      have h₂ : (0 : Fin M →₀ ℕ) ≠ Finsupp.single j 2 :=
        (Finsupp.single_ne_zero.mpr (by decide)).symm
      simp only [ite_eq_right h₁, ite_eq_right h₂]
      split_ifs <;> norm_num
    simpa only [mul_ite, mul_one, mul_zero] using jet_pow h (c u).toNat

private theorem count_eq (c : FunctionMode (Fin M) N → ℤ)
    (u : FunctionMode (Fin M) N) (j : Fin M) (k : ℕ)
    (hu : polynomialMode N u = Finsupp.single j k) :
    count c j k - count (-c) j k = c u := by
  have he (v : FunctionMode (Fin M) N) :
      polynomialMode N v = Finsupp.single j k ↔ v = u := by
    rw [← hu]
    constructor
    · intro e
      exact Subtype.ext (Finsupp.equivFunOnFinite.symm.injective e)
    · rintro rfl
      rfl
  simp [count, he]

private theorem forced (c : FunctionMode (Fin M) N → ℤ) (j : Fin M)
    (hc : ∀ k : ℕ, 1 ≤ k → k ≤ N → k ≤ 2 →
      (residual (fun _ => 1) (polynomialMode N) c).coeff (Finsupp.single j k) = 0)
    (u : FunctionMode (Fin M) N) (k : ℕ) (hk : k ≤ 2)
    (hu : polynomialMode N u = Finsupp.single j k) :
    c u = if k = 1 then 1 else -1 := by
  have hd : 1 ≤ k ∧ k ≤ N := by
    have hs : ∑ i, u.val i = k := by
      simpa [polynomialMode, Finsupp.univ_sum_single_apply] using
        congrArg (fun f : Fin M →₀ ℕ => ∑ i, f i) hu
    rw [← hs]
    exact u.prop
  have hl : jet j (linearPolynomial (fun _ => 1)) (-1) 1 := by
    simp [jet, linearPolynomial, coeff_one, coeff_single_X,
      eq_comm (a := (0 : Fin M →₀ ℕ))]
  obtain ⟨_, hp, hq⟩ := jet_mul hl (jet_correction c j)
  obtain ⟨_, hm, hn⟩ := jet_correction (-c) j
  simp only [FiniteIntegerEulerCancellation.residual, coeff_sub, sub_eq_zero] at hc
  have h₁ := hc 1 le_rfl (hd.1.trans hd.2) (by decide)
  rw [hp, hm] at h₁
  rw [← count_eq c u j k hu]
  by_cases he : k = 1
  · subst k
    rw [ite_eq_left rfl]
    omega
  have hk' : k = 2 := by omega
  subst k
  rw [ite_eq_right he]
  rw [hc 2 (by decide) hd.2 le_rfl, hn, show -1 + count c j 1 = count (-c) j 1 by omega] at hq
  linarith

end Coefficients

private theorem unit_mode (u : FunctionMode (Fin M) N) (h : ∑ j, u.val j = 1) :
    ∃ j, polynomialMode N u = Finsupp.single j 1 := by
  have he : (polynomialMode N u).degree = 1 := by
    simpa [Finsupp.degree_eq_sum, polynomialMode] using h
  obtain ⟨j, hj⟩ := (Finsupp.sum_eq_one_iff _).mp he
  exact ⟨j, hj⟩

private theorem single_weight (u : FunctionMode (Fin M) N) (j : Fin M) (k : ℕ)
    (h : polynomialMode N u = Finsupp.single j k) :
    modeWeight u = k * o5Beta (j.val + 1) := by
  have hu : u.val = ⇑(Finsupp.single j k) := by
    simpa [polynomialMode] using congrArg (fun f : Fin M →₀ ℕ => (f : Fin M → ℕ)) h
  simp [modeWeight, hu, Finsupp.single_apply]

private theorem multi_bound (u : FunctionMode (Fin M) N) (h : 2 ≤ ∑ j, u.val j) :
    d ≤ modeWeight u ∧ (modeWeight u ≤ d →
      ∃ j : Fin M, j.val = 0 ∧ polynomialMode N u = Finsupp.single j 2) := by
  have hl : (∑ j, (u.val j : ℝ)) * a₂ + (∑ j, (u.val j : ℝ) * j.val) ≤ modeWeight u := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (o5_beta_succ_ge_golden_sq_add _) (by positivity)
  have h₂ : (2 : ℝ) ≤ ∑ j, (u.val j : ℝ) := by exact_mod_cast h
  have h₃ := mul_le_mul_of_nonneg_right h₂ (sq_nonneg Real.goldenRatio)
  have hp (j : Fin M) : 0 ≤ (u.val j : ℝ) * j.val := by positivity
  have h₄ := Finset.sum_nonneg (s := Finset.univ) fun j _ => hp j
  refine ⟨by linarith, fun he => ?_⟩
  have hsum : ∑ j, (u.val j : ℝ) * j.val = 0 := by linarith
  have hdeg : ∑ j, u.val j = 2 := by
    have hle : (∑ j, (u.val j : ℝ)) ≤ 2 := by
      apply le_of_mul_le_mul_right _ levels.1
      linarith
    exact le_antisymm (by exact_mod_cast hle) h
  have hm : 0 < M := by
    by_contra! hm
    obtain rfl := Nat.eq_zero_of_le_zero hm
    simp at hdeg
  let j : Fin M := ⟨0, hm⟩
  have hzero (i : Fin M) (hi : i ≠ j) : u.val i = 0 := by
    have hi' : i.val ≠ 0 := fun e => hi (Fin.ext e)
    have hz := congrFun ((Fintype.sum_eq_zero_iff_of_nonneg hp).mp hsum) i
    change (u.val i : ℝ) * (i.val : ℝ) = 0 at hz
    exact_mod_cast (mul_eq_zero.mp hz).resolve_right (by exact_mod_cast hi')
  have hj : u.val j = 2 := by
    rw [Finset.sum_eq_single j (fun i _ => hzero i) (by simp)] at hdeg
    exact hdeg
  refine ⟨j, rfl, ?_⟩
  ext i
  by_cases hi : i = j
  · simp [polynomialMode, hi, hj]
  · simp [polynomialMode, hi, hzero i hi]

/-- Only vanishing of the pure coefficients through order two is needed. -/
theorem golden_cancellation_modes (M N : ℕ) (c : FunctionMode (Fin M) N → ℤ)
    (hc : ∀ j : Fin M, ∀ k : ℕ, 1 ≤ k → k ≤ N → k ≤ 2 →
      (residual (fun _ => 1) (polynomialMode N) c).coeff (Finsupp.single j k) = 0)
    (u : FunctionMode (Fin M) N) :
    ((∑ j, u.val j) = 1 → c u = 1) ∧
    (c u < 0 → 2 ≤ ∑ j, u.val j ∧ d ≤ modeWeight u) ∧
    (modeWeight u ≤ d ↔
      ∃ j : Fin M,
        (polynomialMode N u = Finsupp.single j 1 ∧ j.val ≤ 1 ∧
          c u = 1 ∧ modeWeight u = if j.val = 0 then a₂ else a₃) ∨
        (polynomialMode N u = Finsupp.single j 2 ∧ j.val = 0 ∧
          c u = -1 ∧ modeWeight u = d)) := by
  have h₁ (h : ∑ j, u.val j = 1) : c u = 1 := by
    obtain ⟨j, hj⟩ := unit_mode u h
    exact forced c j (hc j) u 1 (by decide) hj
  have hpos := u.prop.1
  refine ⟨h₁, fun hn => ?_, ?_, ?_⟩
  · have h : 2 ≤ ∑ j, u.val j := by
      by_contra! he
      exact hn.not_ge (by rw [h₁ (by omega)]; decide)
    exact ⟨h, (multi_bound u h).1⟩
  · intro h
    by_cases he : ∑ j, u.val j = 1
    · obtain ⟨j, hj⟩ := unit_mode u he
      have hw := single_weight u j 1 hj
      rw [Nat.cast_one, one_mul] at hw
      have hle : j.val ≤ 1 := by
        by_contra! hx
        have mono : StrictMono o5Beta := by
          apply strictMono_nat_of_lt_succ
          intro i
          rcases GoldenGermNextExponentPattern.golden_germ_next_exponent_pattern.1 i with e | e
          · linarith [Real.goldenRatio_pos]
          · linarith [levels.1]
        have := mono.monotone (show 3 ≤ j.val + 1 by omega)
        rw [o5_beta_power_law.2.2] at this
        linarith [levels.2.2.2]
      refine ⟨j, .inl ⟨hj, hle, h₁ he, ?_⟩⟩
      rcases Nat.eq_zero_or_pos j.val with e | e
      · simpa [e, o5_beta_power_law.1] using hw
      · simpa [show j.val = 1 by omega, o5_beta_power_law.2.1] using hw
    · obtain ⟨j, hj, hu⟩ := (multi_bound u (by omega)).2 h
      exact ⟨j, .inr ⟨hu, hj, forced c j (hc j) u 2 le_rfl hu,
        le_antisymm h (multi_bound u (by omega)).1⟩⟩
  · rintro ⟨j, (⟨_, _, _, h⟩ | ⟨_, _, _, h⟩)⟩
    · rw [h]
      split
      · exact (levels.2.1.trans levels.2.2.1).le
      · exact levels.2.2.1.le
    · exact h.le

/-- Retain exactly the three low modes of the quadratic cancellation certificate. -/
private theorem rem_zero {s : ℂ} (hs : b₄ < s.re) :
    remainder s = 0 ↔ ∃ p : Nat.Primes, germLocalFactor s p = 0 := by
  classical
  let I := FunctionMode (Fin 2) 2
  let x : FunctionMode (Fin 2) 2 := ⟨![1, 0], by simp [Fin.sum_univ_two]⟩
  let y : FunctionMode (Fin 2) 2 := ⟨![0, 1], by simp [Fin.sum_univ_two]⟩
  let z : FunctionMode (Fin 2) 2 := ⟨![2, 0], by simp [Fin.sum_univ_two]⟩
  obtain ⟨c, hc, _⟩ := finite_integer_euler_cancellation (fun _ : Fin 2 => 1) 2
  have h (j : Fin 2) (k : ℕ) (hk : k ≤ 2) :
      (residual (fun _ => 1) (polynomialMode 2) c).coeff (Finsupp.single j k) = 0 := by
    simpa using hc (Finsupp.single j k)
      (by rw [Finsupp.univ_sum_single_apply]; exact hk)
  have H := golden_cancellation_modes 2 2 c (fun j k _ hk _ => h j k hk)
  have hx : c x = 1 := (H x).1 (by simp [x, Fin.sum_univ_two])
  have hy : c y = 1 := (H y).1 (by simp [y, Fin.sum_univ_two])
  have hz : c z = -1 := by
    refine forced c 0 (fun k _ hk _ => h 0 k hk) z 2 le_rfl ?_
    ext j
    fin_cases j <;> simp [polynomialMode, z]
  let S : Finset I := {x, y, z}
  let k : I → ℤ := fun u => if u ∈ S then c u else 0
  have hxy : x ≠ y := by
    intro e
    have he := congrArg (fun u : I => u.val 0) e
    norm_num [x, y] at he
  have hxz : x ≠ z := by
    intro e
    have he := congrArg (fun u : I => u.val 0) e
    norm_num [x, z] at he
  have hyz : y ≠ z := by
    intro e
    have he := congrArg (fun u : I => u.val 0) e
    norm_num [y, z] at he
  have hpos : 0 < s.re := lt_trans (by positivity) hs
  have eq (p : Nat.Primes) : goldenCorrected 2 2 k p s =
      (1 - (p : ℂ) ^ (-s * (a₃ : ℂ))) * (1 + (p : ℂ) ^ (-s * (a₂ : ℂ)))⁻¹ *
        germLocalFactor s p := by
    let f (u : I) := 1 - (p : ℂ) ^ (-s * (modeWeight u : ℂ))
    have he : (∏ u, f u ^ k u) = f x * (f y * (f z)⁻¹) := by
      rw [← Finset.prod_subset (Finset.subset_univ S)
        (f := fun u => f u ^ k u) (by intro u _ hu; simp [k, hu])]
      simp [S, k, hx, hy, hz, hxy, hxz, hyz]
    have ex : modeWeight x = a₂ := by simp [modeWeight, x, Fin.sum_univ_two, o5_beta_power_law.1]
    have ey : modeWeight y = a₃ := by
      simp [modeWeight, y, Fin.sum_univ_two, o5_beta_power_law.2.1]
    have ez : modeWeight z = d := by simp [modeWeight, z, Fin.sum_univ_two, o5_beta_power_law.1]
    let t := (p : ℂ) ^ (-s * (a₂ : ℂ))
    have hz' : (p : ℂ) ^ (-s * (d : ℂ)) = t ^ 2 := by
      rw [show -s * (d : ℂ) = ((2 : ℕ) : ℂ) * (-s * (a₂ : ℂ)) by push_cast; ring,
        Complex.cpow_nat_mul]
    have ht : 1 - t ≠ 0 := by
      intro e
      have hh : ‖t‖ < 1 := normalized_mode_norm_lt_one s hpos a₂ levels.1 p
      rw [← sub_eq_zero.mp e, norm_one] at hh
      exact lt_irrefl _ hh
    have hcancel : (1 - t) * (1 - t ^ 2)⁻¹ = (1 + t)⁻¹ := by
      rw [show 1 - t ^ 2 = (1 + t) * (1 - t) by ring, mul_inv_rev, ← mul_assoc,
        mul_inv_cancel₀ ht, one_mul]
    unfold goldenCorrected
    simp_rw [mode_value]
    change germLocalFactor s p * (∏ u, f u ^ k u) = _
    rw [he]
    simp only [f, ex, ey, ez, hz']
    rw [mul_left_comm (1 - t), hcancel, mul_comm (germLocalFactor s p)]
  have ht : Summable (fun p => ‖goldenCorrected 2 2 k p s - 1‖) := by
    simp_rw [eq]
    exact golden_germ_second_order_factorization.2 s hs
  simpa only [eq, remainder] using golden_corrected_product_zero_iff 2 2 k s ht

private theorem off_real (Zqc : ℂ → ℂ)
    (hz : MeromorphicNFOn Zqc {s : ℂ | b₄ < s.re})
    (he : ∀ s : ℂ, 1 / a₂ < s.re → Zqc s = ∏' p : Nat.Primes, germLocalFactor s p)
    (s : ℂ) (hs : 1 / d ≤ s.re) (hi : s.im ≠ 0) :
    AnalyticAt ℂ Zqc s ∧ (Zqc s = 0 ↔
      riemannZeta ((a₂ : ℂ) * s) = 0 ∨ riemannZeta ((a₃ : ℂ) * s) = 0 ∨
      germLocalFactor s 2 = 0 ∨ germLocalFactor s 3 = 0) := by
  have ht := room.trans_le hs
  have hn : scaled d s ≠ 0 := by
    apply riemannZeta_ne_zero_of_one_le_re
    simpa [scaled, mul_comm] using (div_le_iff₀ (by positivity : 0 < d)).mp hs
  have ha : AnalyticAt ℂ model s :=
    (((scaled_an a₂ hi).mul (scaled_an a₃ hi)).mul
      ((scaled_an d hi).inv hn)).mul (rem_an ht)
  have eq := ((hz ht).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds ha.meromorphicNFAt).mp
    (comparison hz.meromorphicOn he ht)
  refine ⟨ha.congr eq.symm, ?_⟩
  have hr : remainder s = 0 ↔ germLocalFactor s 2 = 0 ∨ germLocalFactor s 3 = 0 :=
    (rem_zero ht).trans (golden_local_zeros s hs)
  rw [eq.eq_of_nhds]
  simp only [model, Pi.mul_apply, Pi.inv_apply, mul_eq_zero, inv_eq_zero, hn, or_false, hr,
    or_assoc]
  rfl

theorem golden_germ_critical_halfplane_zeros (Zqc : ℂ → ℂ)
    (hz : MeromorphicNFOn Zqc {s : ℂ | b₄ < s.re})
    (he : ∀ s : ℂ, 1 / a₂ < s.re → Zqc s = ∏' p : Nat.Primes, germLocalFactor s p) :
    (∀ s : ℂ, 1 / d ≤ s.re → s.im ≠ 0 →
      AnalyticAt ℂ Zqc s ∧ (Zqc s = 0 ↔
        riemannZeta ((a₂ : ℂ) * s) = 0 ∨ riemannZeta ((a₃ : ℂ) * s) = 0 ∨
        germLocalFactor s 2 = 0 ∨ germLocalFactor s 3 = 0)) ∧
    ∀ ρ : ℂ, riemannZeta ρ = 0 → 1 / 2 ≤ ρ.re →
    AnalyticAt ℂ Zqc (ρ / (a₂ : ℂ)) ∧ Zqc (ρ / (a₂ : ℂ)) = 0 := by
  refine ⟨off_real Zqc hz he, ?_⟩
  intro ρ hρ hr
  have hi : ρ.im ≠ 0 := by
    intro h
    have er : (ρ.re : ℂ) = ρ := Complex.ext rfl (by simp [h])
    have hl : ρ.re < 1 := lt_of_not_ge fun hh => riemannZeta_ne_zero_of_one_le_re hh hρ
    exact riemannZeta_ne_zero_of_real_pos (by linarith : 0 < ρ.re) hl.ne (by rwa [er])
  have ha : (a₂ : ℂ) ≠ 0 := by exact_mod_cast levels.1.ne'
  have hs : 1 / d ≤ (ρ / (a₂ : ℂ)).re := by
    rw [Complex.div_ofReal_re, ← div_div]
    exact div_le_div_of_nonneg_right hr levels.1.le
  have hne : (ρ / (a₂ : ℂ)).im ≠ 0 := by
    rw [Complex.div_ofReal_im]
    exact div_ne_zero hi levels.1.ne'
  obtain ⟨h, e⟩ := off_real Zqc hz he _ hs hne
  exact ⟨h, e.mpr (.inl (by rwa [mul_div_cancel₀ _ ha]))⟩

private theorem pole : meromorphicOrderAt riemannZeta 1 = -1 := by
  have he : riemannZeta =ᶠ[𝓝[≠] (1 : ℂ)] (fun z : ℂ => z - 1)⁻¹ * riemannZeta₁ := by
    filter_upwards [self_mem_nhdsWithin] with z hz using riemannZeta_eq_inv_sub_mul hz
  have h : AnalyticAt ℂ (fun z : ℂ => z - 1) 1 := analyticAt_id.sub analyticAt_const
  have ht := differentiable_riemannZeta₁.analyticAt 1
  rw [meromorphicOrderAt_congr he, meromorphicOrderAt_mul h.meromorphicAt.inv ht.meromorphicAt,
    meromorphicOrderAt_inv, meromorphicOrderAt_id_sub_const,
    ht.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr (by simp), add_zero]

private theorem scaled_order (a x : ℝ) (ha : 0 < a) (hx : 0 < x) :
    meromorphicOrderAt (scaled a) ((1 / x : ℝ) : ℂ) = if a = x then -1 else 0 := by
  have hg : AnalyticAt ℂ (fun z : ℂ => (a : ℂ) * z) ((1 / x : ℝ) : ℂ) :=
    analyticAt_const.mul analyticAt_id
  rw [scaled, meromorphicOrderAt_comp_of_deriv_ne_zero hg (by
    rw [deriv_const_mul_id]
    exact_mod_cast ha.ne')]
  change meromorphicOrderAt riemannZeta ((a : ℂ) * ((1 / x : ℝ) : ℂ)) = _
  rw [← Complex.ofReal_mul, mul_one_div]
  split_ifs with e
  · rw [e, div_self hx.ne', Complex.ofReal_one, pole]
  · have hn : a / x ≠ 1 := by rwa [Ne, div_eq_one_iff_eq hx.ne']
    have hc : ((a / x : ℝ) : ℂ) ≠ 1 := by exact_mod_cast hn
    exact (analyticOn_riemannZeta _ hc).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr
      (riemannZeta_ne_zero_of_real_pos (by positivity) hn)

private theorem real_order {Z : ℂ → ℂ} (hz : MeromorphicOn Z {s : ℂ | b₄ < s.re})
    (he : ∀ s : ℂ, 1 / a₂ < s.re → Z s = ∏' p : Nat.Primes, germLocalFactor s p)
    (x : ℝ) (hx : 0 < x) (hu : x < Real.goldenRatio ^ 4) :
    meromorphicOrderAt Z ((1 / x : ℝ) : ℂ) =
      (if a₂ = x then -1 else 0) + (if a₃ = x then -1 else 0) +
        -(if d = x then -1 else 0) := by
  let s : ℂ := ((1 / x : ℝ) : ℂ)
  have hs : b₄ < s.re := one_div_lt_one_div_of_lt hx hu
  have hn : remainder s ≠ 0 := by
    intro h
    obtain ⟨p, hp⟩ := (G3_eq_zero_iff_exists_local_factor_zero s hs).mp h
    exact real_ne _ (one_div_pos.mpr hx) p hp
  have h₁ := (scaled_mer a₂ s).mul (scaled_mer a₃ s)
  have h₂ := (scaled_mer d s).inv
  rw [meromorphicOrderAt_congr (comparison hz he hs), model,
    meromorphicOrderAt_mul (h₁.mul h₂) (rem_an hs).meromorphicAt,
    (rem_an hs).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hn, add_zero,
    meromorphicOrderAt_mul h₁ h₂, meromorphicOrderAt_mul (scaled_mer _ _) (scaled_mer _ _),
    meromorphicOrderAt_inv, scaled_order _ _ levels.1 hx,
    scaled_order _ _ (by positivity) hx, scaled_order _ _ (by positivity) hx]

theorem golden_germ_real_axis_singularities (Zqc : ℂ → ℂ)
    (hz : MeromorphicOn Zqc {s : ℂ | b₄ < s.re})
    (he : ∀ s : ℂ, 1 / a₂ < s.re → Zqc s = ∏' p : Nat.Primes, germLocalFactor s p) :
    meromorphicOrderAt Zqc (1 / (Real.goldenRatio : ℂ) ^ 2) = -1 ∧
    meromorphicOrderAt Zqc (1 / (Real.goldenRatio : ℂ) ^ 3) = -1 ∧
    meromorphicOrderAt Zqc (1 / (2 * (Real.goldenRatio : ℂ) ^ 2)) = 1 ∧
    ∀ σ : ℝ, b₄ < σ → σ ≠ 1 / a₂ → σ ≠ 1 / a₃ → σ ≠ 1 / d →
      meromorphicOrderAt Zqc (σ : ℂ) = 0 := by
  obtain ⟨ha, hab, hbd, hdu⟩ := levels
  have had := hab.trans hbd
  have hb := ha.trans hab
  have hd := ha.trans had
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := real_order hz he a₂ ha (had.trans hdu)
    rw [ite_eq_left rfl, ite_eq_right hab.ne', ite_eq_right had.ne', neg_zero,
      add_zero, add_zero] at h
    simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow] using h
  · have h := real_order hz he a₃ hb (hbd.trans hdu)
    rw [ite_eq_right hab.ne, ite_eq_left rfl, ite_eq_right hbd.ne', neg_zero,
      zero_add, add_zero] at h
    simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow] using h
  · have h := real_order hz he d hd hdu
    rw [ite_eq_right had.ne, ite_eq_right hbd.ne, ite_eq_left rfl, zero_add,
      zero_add, neg_neg] at h
    simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow, Complex.ofReal_mul,
      Complex.ofReal_ofNat] using h
  · intro σ hσ h₁ h₂ h₃
    have hpos : 0 < σ := lt_trans (by positivity) hσ
    have hlt : 1 / σ < Real.goldenRatio ^ 4 := by
      rw [div_lt_iff₀ hpos, mul_comm]
      exact (div_lt_iff₀ (by positivity : 0 < Real.goldenRatio ^ 4)).mp hσ
    have aux (y : ℝ) (hy : σ ≠ 1 / y) : y ≠ 1 / σ := by
      intro e
      apply hy
      rw [e, one_div_one_div]
    simpa only [one_div_one_div, ite_eq_right (aux _ h₁),
      ite_eq_right (aux _ h₂),
      ite_eq_right (aux _ h₃), neg_zero, add_zero] using
        real_order hz he _ (one_div_pos.mpr hpos) hlt

#print axioms golden_corrected_product_zero_iff
#print axioms golden_real_factors
#print axioms golden_local_zeros
#print axioms golden_corrected_closed
#print axioms golden_cancellation_modes
#print axioms golden_germ_critical_halfplane_zeros
#print axioms golden_germ_real_axis_singularities

example : ∃ Z : ℂ → ℂ, MeromorphicNFOn Z {s : ℂ | 0 < s.re} ∧
    meromorphicOrderAt Z (1 / (2 * (Real.goldenRatio : ℂ) ^ 2)) = 1 := by
  obtain ⟨Z, hm, hn, he, _⟩ := golden_germ_continuation
  have h : MeromorphicOn Z {s : ℂ | b₄ < s.re} :=
    fun s hs => hm s (lt_trans (by positivity : 0 < b₄) hs)
  exact ⟨Z, hn, (golden_germ_real_axis_singularities Z h he).2.2.1⟩

end D5.S3.Analytic.EulerGerm.GoldenGermCriticalStripZeros
