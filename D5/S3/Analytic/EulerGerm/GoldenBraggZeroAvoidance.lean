/- GID: D5/S3/Analytic/EulerGerm/GoldenBraggZeroAvoidance
   generality: I
   mirror-B: D5/B/S3/Analytic/EulerGerm/GoldenBraggZeroAvoidance
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Fibonacci interference and uniform zero exclusion for golden local factors. -/

import D5.S3.Analytic.EulerGerm.GoldenGermCriticalStripZeros
import D5.S3.Analytic.EulerGerm.LocalFactorUniversalScaling
import Batteries.Tactic.OpenPrivate

/-! Integer harmonics of Fibonacci frequencies for golden Euler factors. -/

noncomputable section

namespace D5.S3.Analytic.EulerGerm.GoldenBraggZeroAvoidance

open D5.S3.Analytic.GoldenEulerBeta GoldenLocalFactor GoldenGermCriticalStripZeros
open Filter Topology
open private re_pos_of_local_ne from D5.S3.Analytic.EulerGerm.GoldenGermCriticalStripZeros
open private local_factor_summable_pos from D5.S3.Analytic.EulerGerm.LocalFactorUniversalScaling

local notation "φ" => Real.goldenRatio
local notation "π" => Real.pi
local notation "L" => germLocalFactor

def braggFreq (p : Nat.Primes) (m : ℤ) (k : ℕ) : ℝ :=
  2 * π * m * Nat.fib k / Real.log p

def braggRatio (p : Nat.Primes) (σ : ℝ) : ℝ :=
  (p : ℝ) ^ (-σ * φ)

def braggDefect (m : ℤ) (k : ℕ) : ℝ :=
  2 * π * |(m : ℝ)| * φ ^ (-(k : ℤ))

def braggBound (p : Nat.Primes) (σ : ℝ) (m : ℤ) (k : ℕ) (t : ℝ) : ℝ :=
  braggRatio p σ / (1 - braggRatio p σ) ^ 2 *
    (braggDefect m k + φ ^ 2 * Real.log p * |t - braggFreq p m k|)

/-- A negative radius gives an empty window. -/
def braggRadius (p : Nat.Primes) (σ : ℝ) (m : ℤ) (k : ℕ) : ℝ :=
  ((1 - braggRatio p σ) ^ 2 / braggRatio p σ - braggDefect m k) / (φ ^ 2 * Real.log p)

private def offset (v : ℕ) : ℤ := ⌊((v : ℝ) + 1) * φ⌋ - 1 - v

private theorem split_beta (v : ℕ) : o5Beta v = (offset v : ℝ) + v * φ := by
  unfold o5Beta offset
  push_cast
  ring

private theorem envelope (v : ℕ) : v * φ ≤ o5Beta v ∧ o5Beta v ≤ φ ^ 2 * v := by
  have hlo : (v : ℤ) + 1 ≤ ⌊((v : ℝ) + 1) * φ⌋ := by
    rw [Int.le_floor]
    push_cast
    exact le_mul_of_one_le_right (by positivity) Real.one_lt_goldenRatio.le
  have hhi : ⌊((v : ℝ) + 1) * φ⌋ < ((v : ℤ) + 1) * 2 := by
    rw [Int.floor_lt]
    push_cast
    exact mul_lt_mul_of_pos_left Real.goldenRatio_lt_two (by positivity)
  have ha : 0 ≤ (offset v : ℝ) := by
    exact_mod_cast (show 0 ≤ offset v by unfold offset; omega)
  have hb : (offset v : ℝ) ≤ v := by
    exact_mod_cast (show offset v ≤ (v : ℤ) by unfold offset; omega)
  rw [split_beta, Real.goldenRatio_sq]
  constructor <;> linarith

private theorem phase_integer (m : ℤ) (k v : ℕ) :
    ∃ z : ℤ, (m : ℝ) * Nat.fib k * o5Beta v =
      z - (m : ℝ) * v * (1 - φ) ^ k := by
  refine ⟨m * (Nat.fib k * offset v + (v : ℤ) * Nat.fib (k + 1)), ?_⟩
  rw [split_beta, Real.one_sub_goldenConj, ← Real.fib_succ_sub_goldenRatio_mul_fib]
  push_cast
  ring

private def angle (p : Nat.Primes) (m : ℤ) (k v : ℕ) (t : ℝ) : ℝ :=
  2 * π * m * v * (1 - φ) ^ k - (t - braggFreq p m k) * Real.log p * o5Beta v

private theorem phase_reduction (p : Nat.Primes) (m : ℤ) (k v : ℕ) (σ t : ℝ) :
    (p : ℂ) ^ (-(σ + t * Complex.I) * (o5Beta v : ℂ)) =
      (p : ℂ) ^ (-(σ : ℂ) * (o5Beta v : ℂ)) *
        Complex.exp (Complex.I * angle p m k v t) := by
  obtain ⟨z, hz⟩ := phase_integer m k v
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  have hl : 0 < Real.log p := Real.log_pos (by exact_mod_cast p.prop.one_lt)
  have hb : braggFreq p m k * Real.log p = 2 * π * m * Nat.fib k :=
    div_mul_cancel₀ _ hl.ne'
  have ha : angle p m k v t = -t * Real.log p * o5Beta v + z * (2 * π) := by
    unfold angle
    rw [sub_mul t, hb]
    linear_combination 2 * π * hz
  rw [Complex.cpow_def_of_ne_zero hp, Complex.cpow_def_of_ne_zero hp,
    ha]
  push_cast
  rw [mul_add Complex.I, show Complex.I * ((z : ℂ) * (2 * (π : ℂ))) =
      z * (2 * π * Complex.I) by ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, ← Complex.exp_add]
  congr 1
  ring

private theorem angle_bound (p : Nat.Primes) (m : ℤ) (k v : ℕ) (t : ℝ) :
    |angle p m k v t| ≤
      v * (braggDefect m k + φ ^ 2 * Real.log p * |t - braggFreq p m k|) := by
  have hl : 0 < Real.log p := Real.log_pos (by exact_mod_cast p.prop.one_lt)
  have hβ : 0 ≤ o5Beta v := le_trans (by positivity) (envelope v).1
  have hφ : |1 - φ| = φ⁻¹ := by
    rw [abs_of_neg (sub_neg.mpr Real.one_lt_goldenRatio), Real.one_sub_goldenConj,
      Real.inv_goldenRatio]
  refine (abs_sub _ _).trans ?_
  simp only [abs_mul, abs_pow, hφ, abs_of_pos hl, abs_of_nonneg hβ, Nat.abs_cast,
    abs_of_pos Real.pi_pos, Nat.abs_ofNat]
  unfold braggDefect
  rw [zpow_neg, zpow_natCast, inv_pow]
  refine le_trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (envelope v).2
      (mul_nonneg (abs_nonneg (t - braggFreq p m k)) hl.le))) ?_
  exact le_of_eq (by ring)

private theorem ratio_range (p : Nat.Primes) {σ : ℝ} (hσ : 0 < σ) :
    0 < braggRatio p σ ∧ braggRatio p σ < 1 :=
  ⟨Real.rpow_pos_of_pos (by exact_mod_cast p.prop.pos) _,
   Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.prop.one_lt)
     (mul_neg_of_neg_of_pos (neg_neg_of_pos hσ) Real.goldenRatio_pos)⟩

/-- Cancellation modulo whole turns leaves only the conjugate and the detuning. -/
theorem golden_bragg_deviation_bound (p : Nat.Primes) (σ : ℝ)
    (m : ℤ) (k : ℕ) (t : ℝ) :
    ‖L (σ + t * Complex.I) p - L (σ : ℂ) p‖ ≤ braggBound p σ m k t := by
  by_cases hσ : 0 < σ
  case neg =>
    have hx : L (σ + t * Complex.I) p = 0 :=
      Classical.byContradiction fun hn => hσ (by simpa using re_pos_of_local_ne (p := p) hn)
    have hy : L (σ : ℂ) p = 0 :=
      Classical.byContradiction fun hn => hσ (re_pos_of_local_ne (p := p) hn)
    rw [hx, hy, sub_zero, norm_zero]
    have hl : 0 < Real.log p := Real.log_pos (by exact_mod_cast p.prop.one_lt)
    unfold braggBound braggDefect braggRatio
    positivity
  obtain ⟨hr, hr'⟩ := ratio_range p hσ
  have hgeo := hasSum_coe_mul_geometric_of_norm_lt_one
    (show ‖braggRatio p σ‖ < 1 by rwa [Real.norm_eq_abs, abs_of_pos hr])
  have hx := local_factor_summable_pos (σ + t * Complex.I) (by simpa using hσ) p
  have hy := local_factor_summable_pos (σ : ℂ) hσ p
  let a := braggDefect m k + φ ^ 2 * Real.log p * |t - braggFreq p m k|
  refine (hx.hasSum.sub hy.hasSum).norm_le_of_bounded (hgeo.mul_right a) ?_
  intro v
  have hb : ‖(p : ℂ) ^ (-(σ : ℂ) * (o5Beta v : ℂ))‖ ≤ braggRatio p σ ^ v := by
    rw [Complex.norm_natCast_cpow_of_pos p.prop.pos, braggRatio,
      ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast p.prop.one_lt.le)
    rw [mul_assoc, mul_comm φ]
    exact mul_le_mul_of_nonpos_left (envelope v).1 (neg_nonpos.mpr hσ.le)
  have ha : ‖Complex.exp (Complex.I * angle p m k v t) - 1‖ ≤ v * a :=
    Real.norm_exp_I_mul_ofReal_sub_one_le.trans (by
      rw [Real.norm_eq_abs]
      exact angle_bound p m k v t)
  simp only [phase_reduction p m k v σ t, ← mul_sub_one, norm_mul]
  exact (mul_le_mul hb ha (norm_nonneg _) (pow_nonneg hr.le _)).trans (by
    exact le_of_eq (by ring))

private theorem defect_limit (m : ℤ) : Tendsto (braggDefect m) atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (inv_pos.mpr Real.goldenRatio_pos).le (inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio)
  unfold braggDefect
  simpa only [zpow_neg, zpow_natCast, inv_pow, mul_zero] using
    h.const_mul (2 * π * |(m : ℝ)|)

private theorem radius_growth (p : Nat.Primes) (m : ℤ) (k : ℕ) :
    StrictMonoOn (fun σ => braggRadius p σ m k) (Set.Ioi 0) := by
  intro x hx y hy h
  have hl : 0 < Real.log p := Real.log_pos (by exact_mod_cast p.prop.one_lt)
  have hr : braggRatio p y < braggRatio p x :=
    Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast p.prop.one_lt)
      (mul_lt_mul_of_pos_right (neg_lt_neg h) Real.goldenRatio_pos)
  have hx' := sub_pos.mpr (ratio_range p hx).2
  have hy' := sub_pos.mpr (ratio_range p hy).2
  apply div_lt_div_of_pos_right _ (by positivity : 0 < φ ^ 2 * Real.log p)
  apply sub_lt_sub_right
  exact div_lt_div₀' (by gcongr) hr (by positivity) (ratio_range p hy).1

private theorem in_window (p : Nat.Primes) {σ : ℝ} (hne : braggRatio p σ ≠ 1)
    (m : ℤ) (k : ℕ) (t : ℝ) :
    |t - braggFreq p m k| ≤ braggRadius p σ m k ↔ braggBound p σ m k t ≤ 1 := by
  have hl : 0 < Real.log p := Real.log_pos (by exact_mod_cast p.prop.one_lt)
  have hr : 0 < braggRatio p σ := Real.rpow_pos_of_pos (by exact_mod_cast p.prop.pos) _
  have hd := sq_pos_of_ne_zero (sub_ne_zero.mpr hne.symm)
  unfold braggRadius braggBound
  rw [le_div_iff₀ (by positivity : 0 < φ ^ 2 * Real.log p), le_sub_iff_add_le,
    le_div_iff₀ hr, div_mul_eq_mul_div₀, div_le_iff₀ hd, one_mul]
  constructor <;> intro h <;> linarith only [h]

private theorem vertical (p : Nat.Primes) (σ : ℝ) (m : ℤ) (k : ℕ) (t : ℝ) :
    (L (σ : ℂ) p).re - braggBound p σ m k t ≤ (L (σ + t * Complex.I) p).re ∧
    (braggBound p σ m k t < (L (σ : ℂ) p).re →
      0 < (L (σ + t * Complex.I) p).re ∧ L (σ + t * Complex.I) p ≠ 0) := by
  have h := golden_bragg_deviation_bound p σ m k t
  rw [norm_sub_rev] at h
  have he := (Complex.re_le_norm _).trans h
  rw [Complex.sub_re] at he
  have hb : (L (σ : ℂ) p).re - braggBound p σ m k t ≤
      (L (σ + t * Complex.I) p).re := by linarith only [he]
  refine ⟨hb, fun ht => ?_⟩
  have hp := (sub_pos.mpr ht).trans_le hb
  exact ⟨hp, fun hz => hp.ne' (by rw [hz, Complex.zero_re])⟩

/-- Uniform closed windows on every positive half-plane and strict repulsion of zeros. -/
theorem golden_bragg_zero_avoidance (p : Nat.Primes) (σ : ℝ) (hσ : 0 < σ) (m : ℤ) :
    1 < (L (σ : ℂ) p).re ∧
    Tendsto (fun k => L (σ + braggFreq p m k * Complex.I) p) atTop (𝓝 (L (σ : ℂ) p)) ∧
    (∀ᶠ k in atTop, 0 < braggRadius p σ m k) ∧
    ∀ k : ℕ,
      (∀ t : ℝ, (L (σ : ℂ) p).re - braggBound p σ m k t ≤
          (L (σ + t * Complex.I) p).re ∧
        (braggBound p σ m k t < (L (σ : ℂ) p).re →
          0 < (L (σ + t * Complex.I) p).re ∧ L (σ + t * Complex.I) p ≠ 0)) ∧
      (∀ s : ℂ, σ ≤ s.re → |s.im - braggFreq p m k| ≤ braggRadius p σ m k →
        0 < (L s p).re ∧ L s p ≠ 0) ∧
      ∀ s : ℂ, σ ≤ s.re → L s p = 0 →
        (L (s.re : ℂ) p).re ≤ braggBound p s.re m k s.im ∧
        braggRadius p σ m k < |s.im - braggFreq p m k| := by
  obtain ⟨hr, hr'⟩ := ratio_range p hσ
  have hd := sq_pos_of_pos (sub_pos.mpr hr')
  refine ⟨(golden_real_factors σ hσ).1 p, ?_, ?_, fun k => ?_⟩
  · have hlim : Tendsto (fun k => braggRatio p σ / (1 - braggRatio p σ) ^ 2 *
        braggDefect m k) atTop (𝓝 0) := by
      simpa using (defect_limit m).const_mul (braggRatio p σ / (1 - braggRatio p σ) ^ 2)
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) hlim
    simpa [braggBound] using golden_bragg_deviation_bound p σ m k (braggFreq p m k)
  · have hl : 0 < Real.log p := Real.log_pos (by exact_mod_cast p.prop.one_lt)
    filter_upwards [(defect_limit m).eventually (gt_mem_nhds (div_pos hd hr))] with k hk
    exact div_pos (sub_pos.mpr hk) (by positivity)
  · have hw (s : ℂ) (hs : σ ≤ s.re)
        (ht : |s.im - braggFreq p m k| ≤ braggRadius p σ m k) :
        0 < (L s p).re ∧ L s p ≠ 0 := by
      have hpos := hσ.trans_le hs
      have ht' := ht.trans ((radius_growth p m k).monotoneOn hσ hpos hs)
      have hb := (in_window p (ratio_range p hpos).2.ne m k s.im).mp ht'
      have hv := (vertical p s.re m k s.im).2
        (hb.trans_lt ((golden_real_factors s.re hpos).1 p))
      rwa [Complex.re_add_im] at hv
    refine ⟨vertical p σ m k, hw, fun s hs hz => ⟨?_, ?_⟩⟩
    · have h := (vertical p s.re m k s.im).1
      rw [Complex.re_add_im, hz, Complex.zero_re] at h
      exact sub_nonpos.mp h
    · exact lt_of_not_ge fun he => (hw s hs he).2 hz

/-- In overlapping windows only the two scaled zeta tests remain off the real axis. -/
theorem golden_bragg_critical_zeros (Zqc : ℂ → ℂ)
    (hz : MeromorphicNFOn Zqc {s : ℂ | 1 / φ ^ 4 < s.re})
    (he : ∀ s : ℂ, 1 / φ ^ 2 < s.re → Zqc s = ∏' p : Nat.Primes, L s p)
    (s : ℂ) (hs : 1 / (2 * φ ^ 2) ≤ s.re) (hi : s.im ≠ 0)
    (hw : ∀ p : Nat.Primes, p.val ≤ 3 → ∃ (m : ℤ) (k : ℕ),
      |s.im - braggFreq p m k| ≤ braggRadius p s.re m k) :
    AnalyticAt ℂ Zqc s ∧ (Zqc s = 0 ↔
      riemannZeta (((φ ^ 2 : ℝ) : ℂ) * s) = 0 ∨
      riemannZeta (((φ ^ 3 : ℝ) : ℂ) * s) = 0) := by
  have hn (p : Nat.Primes) (hp : p.val ≤ 3) : L s p ≠ 0 := by
    obtain ⟨m, k, hk⟩ := hw p hp
    have hpos : 0 < s.re := lt_of_lt_of_le (by positivity) hs
    exact (((golden_bragg_zero_avoidance p s.re hpos m).2.2.2 k).2.1 s le_rfl hk).2
  have h₂ : L s 2 ≠ 0 := hn ⟨2, Nat.prime_two⟩ (by decide)
  have h₃ : L s 3 ≠ 0 := hn ⟨3, Nat.prime_three⟩ (by decide)
  simpa only [h₂, h₃, or_false] using
    (golden_germ_critical_halfplane_zeros Zqc hz he).1 s hs hi

end D5.S3.Analytic.EulerGerm.GoldenBraggZeroAvoidance
