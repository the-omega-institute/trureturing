/- GID: D5/S3/Analytic/ShiftedXiPoisson/MultiplicityMomentInstability
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/MultiplicityMomentInstability
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.SpecialFunctions.ImproperIntegrals]
   utility: none
   digest: Construct moment-constrained weights with exponentially close Nyman coefficients. -/

import D5.S3.Analytic.PetzDyadicEscapeSpectrum
import D5.S3.Analytic.ShiftedXiPoisson.MultiplicityInversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped BigOperators

noncomputable section

namespace D5.S3.Analytic.ShiftedXiPoisson.MultiplicityMomentInstability

open D5.S3.Analytic.ShiftedXiPoisson.MultiplicityAbelComposition (multiplicityProfile multiplicityProfile_bounds)
open D5.S3.Analytic.ShiftedXiPoisson.MultiplicityInversion (multiplicityCoefficient)

/-- The mass of an atom of multiplicity one and a shifted, rescaled finite tail. -/
private def mixture {n : ℕ} (scale : ℝ) (tail : Fin (n + 1) → ℝ) (index : ℕ) : ℝ :=
  (if index = 0 then 1 - scale else 0) +
    scale * (if h : n - 1 ≤ index ∧ index - (n - 1) < n + 1 then
      tail ⟨index - (n - 1), h.2⟩ else 0)

private lemma mixture_nonneg {n : ℕ} {scale : ℝ} (hscale : scale ∈ Icc 0 1)
    (tail : Fin (n + 1) → ℝ) (htail : ∀ j, 0 ≤ tail j) :
    ∀ index, 0 ≤ mixture scale tail index := by
  intro index
  unfold mixture
  apply add_nonneg
  · split_ifs
    · exact sub_nonneg.mpr hscale.2
    · exact le_rfl
  · apply mul_nonneg hscale.1
    split_ifs
    · exact htail _
    · exact le_rfl

private lemma mixture_support {n : ℕ} (hn : 2 ≤ n) (scale : ℝ)
    (tail : Fin (n + 1) → ℝ) {index : ℕ} (hindex : 2 * n ≤ index) :
    mixture scale tail index = 0 := by
  have hzero : index ≠ 0 := by omega
  have houtside : ¬ (n - 1 ≤ index ∧ index - (n - 1) < n + 1) := by omega
  simp only [mixture, ite_eq_right hzero, dite_eq_right houtside, mul_zero, add_zero]

private lemma shifted_indices {n : ℕ} (j : Fin (n + 1)) :
    n - 1 + j.val - (n - 1) = j.val := by omega

private lemma mixture_on_shifted {n : ℕ} (hn : 2 ≤ n) (scale : ℝ)
    (tail : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    mixture scale tail (n - 1 + j.val) = scale * tail j := by
  have hzero : n - 1 + j.val ≠ 0 := by omega
  have hs : n - 1 ≤ n - 1 + j.val ∧ (n - 1 + j.val) - (n - 1) < n + 1 := by
    rw [shifted_indices]
    exact ⟨Nat.le_add_right _ _, j.isLt⟩
  simp only [mixture, ite_eq_right hzero, dite_eq_left hs, zero_add]
  have he : (⟨n - 1 + j.val - (n - 1), hs.2⟩ : Fin (n + 1)) = j := by
    exact Fin.ext (shifted_indices j)
  rw [he]

private lemma mixture_at_zero {n : ℕ} (hn : 2 ≤ n) (scale : ℝ)
    (tail : Fin (n + 1) → ℝ) :
    mixture scale tail 0 = 1 - scale := by
  have hleft : ¬ n - 1 ≤ 0 := by omega
  simp [mixture, hleft]

private lemma mixture_tsum {n : ℕ} (hn : 2 ≤ n) (scale : ℝ)
    (tail : Fin (n + 1) → ℝ) (f : ℕ → ℝ) :
    (∑' index, mixture scale tail index * f index) =
      (1 - scale) * f 0 + scale * ∑ j : Fin (n + 1), tail j * f (n - 1 + j.val) := by
  classical
  let shift : Fin (n + 1) ↪ ℕ :=
    ⟨fun j => n - 1 + j.val, fun _ _ h => Fin.ext (Nat.add_left_cancel h)⟩
  let shifts := Finset.univ.map shift
  let indices := insert 0 shifts
  have hzero : 0 ∉ shifts := by
    simp only [shifts, Finset.mem_map, Finset.mem_univ, true_and]
    rintro ⟨j, hj⟩
    change n - 1 + j.val = 0 at hj
    omega
  have hsupport : ∀ index ∉ indices, mixture scale tail index * f index = 0 := by
    intro index hnot
    have hz : index ≠ 0 := by
      intro he
      subst index
      exact hnot (Finset.mem_insert_self _ _)
    have hs : ¬ (n - 1 ≤ index ∧ index - (n - 1) < n + 1) := by
      intro h
      apply hnot
      apply Finset.mem_insert_of_mem
      exact Finset.mem_map.mpr ⟨⟨index - (n - 1), h.2⟩, Finset.mem_univ _, by
        change n - 1 + (index - (n - 1)) = index
        omega⟩
    simp only [mixture, ite_eq_right hz, dite_eq_right hs, mul_zero, add_zero, zero_mul]
  rw [tsum_eq_sum hsupport, Finset.sum_insert hzero, mixture_at_zero hn]
  change (1 - scale) * f 0 + (∑ index ∈ Finset.univ.map shift,
      mixture scale tail index * f index) = _
  rw [Finset.sum_map, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  change mixture scale tail (n - 1 + j.val) * f (n - 1 + j.val) = _
  rw [mixture_on_shifted hn]
  ring

private lemma mixture_qmoment {n q : ℕ} (hn : 2 ≤ n)
    (tail : Fin (n + 1) → ℝ) (htail : ∀ j, 0 ≤ tail j)
    (hmass : ∑ j, tail j = 1) :
    (∑' i : ℕ, mixture (((2 * n : ℕ) : ℝ) ^ q)⁻¹ tail i * (i + 1 : ℝ) ^ q) ≤
      2 - (((2 * n : ℕ) : ℝ) ^ q)⁻¹ := by
  let bound : ℝ := ((2 * n : ℕ) : ℝ) ^ q
  have hbound : 0 < bound := by
    dsimp [bound]
    positivity
  change (∑' i : ℕ, mixture bound⁻¹ tail i * (i + 1 : ℝ) ^ q) ≤ 2 - bound⁻¹
  rw [mixture_tsum hn]
  simp only [Nat.cast_zero, zero_add, one_pow, mul_one]
  have hs : (∑ j : Fin (n + 1), tail j * ((n - 1 + j.val : ℕ) + 1 : ℝ) ^ q) ≤ bound := by
    calc
      _ ≤ ∑ j : Fin (n + 1), tail j * bound := by
        apply Finset.sum_le_sum
        intro j _
        apply mul_le_mul_of_nonneg_left _ (htail j)
        have hj : n - 1 + j.val + 1 ≤ 2 * n := by omega
        have hcast : ((n - 1 + j.val : ℕ) + 1 : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by
          exact_mod_cast hj
        exact pow_le_pow_left₀ (by positivity) hcast q
      _ = bound := by rw [← Finset.sum_mul, hmass, one_mul]
  calc
    _ ≤ 1 - bound⁻¹ + bound⁻¹ * bound := by
      exact add_le_add_right (mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hbound.le)) _
    _ = 2 - bound⁻¹ := by rw [inv_mul_cancel₀ hbound.ne']; ring

private lemma mixture_integrable {n : ℕ} (hn : 2 ≤ n) {scale : ℝ}
    (hscale : scale ∈ Icc 0 1) (tail : Fin (n + 1) → ℝ)
    (htail : ∀ j, 0 ≤ tail j) {depth : ℝ} (hdepth : depth ∈ Icc 0 1) :
    Integrable (fun u : ℝ => multiplicityProfile (mixture scale tail) (depth / (1 + u ^ 2))) := by
  let envelope : ℝ := ∑' i : ℕ, (i + 1 : ℝ) * mixture scale tail i
  have hs : Summable (fun i : ℕ => (i + 1 : ℝ) * mixture scale tail i) :=
    summable_of_ne_finset_zero (s := Finset.range (2 * n)) (fun i hi => by
      have hi' : 2 * n ≤ i := Nat.le_of_not_gt (by simpa using hi)
      simp [mixture_support hn scale tail hi'])
  have hnneg := mixture_nonneg hscale tail htail
  have hprofile (y : ℝ) : multiplicityProfile (mixture scale tail) y =
      (1 - scale) * y + scale * ∑ j : Fin (n + 1),
        tail j * (1 - (1 - y) ^ ((n - 1 + j.val) + 1)) := by
    unfold multiplicityProfile
    rw [mixture_tsum hn]
    congr 1
    simp
  have hm : Measurable (fun u : ℝ =>
      multiplicityProfile (mixture scale tail) (depth / (1 + u ^ 2))) := by
    simp_rw [hprofile]
    fun_prop
  refine (integrable_inv_one_add_sq.const_mul envelope).mono' hm.aestronglyMeasurable ?_
  filter_upwards [] with u
  let y := depth / (1 + u ^ 2)
  have hy0 : 0 ≤ y := div_nonneg hdepth.1 (by positivity)
  have hy1 : y ≤ 1 := (div_le_iff₀ (by positivity : 0 < 1 + u^2)).mpr (by
    nlinarith [sq_nonneg u, hdepth.2])
  obtain ⟨hpos, hup⟩ := multiplicityProfile_bounds hnneg hs ⟨hy0, hy1⟩
  change ‖multiplicityProfile (mixture scale tail) y‖ ≤ envelope * (1 + u ^ 2)⁻¹
  rw [Real.norm_eq_abs, abs_of_nonneg hpos]
  calc
    _ ≤ y * envelope := hup
    _ ≤ envelope * (1 + u ^ 2)⁻¹ := by
      rw [mul_comm y]
      have he : 0 ≤ envelope := tsum_nonneg fun i => mul_nonneg (by positivity) (hnneg i)
      apply mul_le_mul_of_nonneg_left _ he
      unfold y
      rw [div_eq_mul_inv]
      exact mul_le_of_le_one_left (by positivity) hdepth.2

private lemma coefficient_gap {n : ℕ} (hn : 2 ≤ n) {scale C : ℝ}
    (hscale : scale ∈ Icc 0 1) (left right : Fin (n + 1) → ℝ)
    (hl : ∀ j, 0 ≤ left j) (hr : ∀ j, 0 ≤ right j) (hC : 0 ≤ C)
    (hmean : (∑' i : ℕ, (i + 1 : ℝ) * mixture scale left i) =
      ∑' i : ℕ, (i + 1 : ℝ) * mixture scale right i)
    (hprofile : ∀ y ∈ Ico (0 : ℝ) 1,
      |multiplicityProfile (mixture scale left) y -
        multiplicityProfile (mixture scale right) y| ≤ C * y)
    {k : ℝ} (hk : k ∈ Icc 0 1) :
    |multiplicityCoefficient (mixture scale left) k -
      multiplicityCoefficient (mixture scale right) k| ≤ 2 * Real.pi * C := by
  let depth := 4 * k / (1 + k)^2
  have hk0 : 0 ≤ k := hk.1
  have hdpos : 0 < (1 + k)^2 := by positivity
  have hd : depth ∈ Icc 0 1 := by
    constructor
    · change 0 ≤ 4 * k / (1 + k)^2
      positivity
    · apply (div_le_iff₀ hdpos).mpr
      nlinarith only [sq_nonneg (1 - k)]
  let l := fun u : ℝ => multiplicityProfile (mixture scale left) (depth / (1 + u^2))
  let r := fun u : ℝ => multiplicityProfile (mixture scale right) (depth / (1 + u^2))
  have hil : Integrable l := mixture_integrable hn hscale left hl hd
  have hir : Integrable r := mixture_integrable hn hscale right hr hd
  have hae : ∀ᵐ u : ℝ ∂volume, u ≠ 0 := by
    have hm : volume ({(0 : ℝ)} : Set ℝ) = 0 := measure_singleton _
    apply ae_iff.mpr
    change volume ({u : ℝ | ¬ u ≠ 0}) = 0
    have hset : {u : ℝ | ¬ u ≠ 0} = {0} := by
      ext u
      simp
    exact hset ▸ hm
  have henv : ∀ᵐ u : ℝ ∂volume,
      |l u - r u| ≤ C * (1 + u ^ 2)⁻¹ := by
    filter_upwards [hae] with u hu
    have hy0 : 0 ≤ depth / (1 + u^2) := div_nonneg hd.1 (by positivity)
    have hy1 : depth / (1 + u^2) < 1 := (div_lt_iff₀ (by positivity)).mpr (by
      nlinarith [sq_pos_of_ne_zero hu, hd.2])
    exact (hprofile _ ⟨hy0, hy1⟩).trans (by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity) hd.2) hC)
  have hI : |∫ u, (l - r) u| ≤ C * Real.pi := by
    calc
      _ ≤ ∫ u, |(l - r) u| := by
        simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (l - r))
      _ ≤ ∫ u : ℝ, C * (1 + u^2)⁻¹ := by
        apply integral_mono_ae (hil.sub hir).abs (integrable_inv_one_add_sq.const_mul C)
        filter_upwards [henv] with u hu using hu
      _ = C * Real.pi := by rw [integral_const_mul, integral_univ_inv_one_add_sq]
  unfold multiplicityCoefficient
  rw [hmean]
  change |4 * Real.pi * _ - (1 + k) * (∫ u, l u) -
      (4 * Real.pi * _ - (1 + k) * (∫ u, r u))| ≤ _
  rw [show (_ - (1 + k) * (∫ u, l u) - (_ - (1 + k) * (∫ u, r u))) =
      -(1 + k) * ((∫ u, l u) - (∫ u, r u)) by ring,
    abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 1 + k), ← integral_sub hil hir]
  calc
    _ ≤ (1 + k) * (C * Real.pi) := mul_le_mul_of_nonneg_left hI (by positivity)
    _ ≤ 2 * Real.pi * C := by
      calc
        _ ≤ 2 * (C * Real.pi) :=
          mul_le_mul_of_nonneg_right (by linarith [hk.2]) (mul_nonneg hC Real.pi_nonneg)
        _ = _ := by ring

private lemma mixture_distance {n : ℕ} (hn : 2 ≤ n) {scale : ℝ} (hscale : 0 ≤ scale)
    (left right : Fin (n + 1) → ℝ)
    (hl : ∀ j, 0 ≤ left j) (hr : ∀ j, 0 ≤ right j)
    (hdisjoint : ∀ j, left j = 0 ∨ right j = 0) :
    (∑' i : ℕ, (i + 1 : ℝ) * |mixture scale left i - mixture scale right i|) =
      scale * ∑ j, (left j + right j) * ((n - 1 + j.val : ℕ) + 1 : ℝ) := by
  classical
  let shift : Fin (n + 1) ↪ ℕ :=
    ⟨fun j => n - 1 + j.val, fun _ _ h => Fin.ext (Nat.add_left_cancel h)⟩
  rw [tsum_eq_sum (s := Finset.univ.map shift)]
  · rw [Finset.sum_map, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have he : |left j - right j| = left j + right j := by
      rcases hdisjoint j with h | h
      · rw [h, zero_sub, abs_neg, abs_of_nonneg (hr j), zero_add]
      · rw [h, sub_zero, abs_of_nonneg (hl j), add_zero]
    change ((n - 1 + j.val : ℕ) + 1 : ℝ) *
      |mixture scale left (n - 1 + j.val) - mixture scale right (n - 1 + j.val)| = _
    simp only [mixture_on_shifted hn, ← mul_sub, abs_mul, abs_of_nonneg hscale, he]
    ring
  · intro i hi
    have hout : ¬ (n - 1 ≤ i ∧ i - (n - 1) < n + 1) := by
      intro h
      apply hi
      exact Finset.mem_map.mpr ⟨⟨i - (n - 1), h.2⟩, Finset.mem_univ _, by
        change n - 1 + (i - (n - 1)) = i
        omega⟩
    simp only [mixture, dite_eq_right hout, mul_zero, add_zero, sub_self, abs_zero, mul_zero]

open D5.S3.Analytic.PetzDyadicEscapeSpectrum
  (evenBinomial oddBinomial binomialRate binomial_laws_normalized binomial_laws_equal_mean
    rateMoment_eq_sum tiltedRateMoment binomial_laplace_difference)

private lemma parity_tail_total_mean {n : ℕ} (hn : 2 ≤ n) :
    (∑ j : Fin (n + 1), (evenBinomial n j + oddBinomial n j) *
      ((n - 1 + j.val : ℕ) + 1 : ℝ)) = 3 * n := by
  obtain ⟨_, _, he, ho⟩ := binomial_laws_normalized n (by omega)
  have hmass : (∑ j : Fin (n + 1), (evenBinomial n j + oddBinomial n j)) = 2 := by
    rw [Finset.sum_add_distrib, he, ho]
    norm_num
  have hsplit (j : Fin (n + 1)) :
      evenBinomial n j + oddBinomial n j = (n.choose j.val : ℝ) / (2 : ℝ)^(n-1) := by
    rcases Nat.even_or_odd j.val with hj | hj
    · simp only [evenBinomial, oddBinomial, ite_eq_left hj,
        ite_eq_right (Nat.not_odd_iff_even.mpr hj), add_zero]
      rfl
    · simp only [evenBinomial, oddBinomial, ite_eq_right (Nat.not_even_iff_odd.mpr hj),
        ite_eq_left hj, zero_add]
      rfl
  have hmom : (∑ j : Fin (n + 1), (evenBinomial n j + oddBinomial n j) * (j.val : ℝ)) = n := by
    simp_rw [hsplit, div_mul_eq_mul_div]
    rw [← Finset.sum_div, Fin.sum_univ_eq_sum_range (fun j : ℕ => (n.choose j : ℝ) * (j : ℝ))]
    have hcast :
        (∑ j ∈ Finset.range (n+1), (j : ℝ) * (n.choose j : ℝ)) =
          (n : ℝ) * (2 : ℝ)^(n-1) := by exact_mod_cast Nat.sum_range_mul_choose n
    simp_rw [mul_comm (↑(n.choose _) : ℝ)]
    rw [hcast, mul_div_cancel_right₀ _ (by positivity)]
  calc
    _ = (∑ j : Fin (n + 1), (evenBinomial n j + oddBinomial n j) * ((n : ℝ) + j.val)) := by
      apply Finset.sum_congr rfl
      intro j _
      have hi : n - 1 + j.val + 1 = n + j.val := by omega
      have hie : ((n - 1 + j.val : ℕ) + 1 : ℝ) = (n : ℝ) + j.val := by exact_mod_cast hi
      rw [hie]
    _ = _ := by
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hmass, hmom]
      ring

private lemma parity_mixture_profile {n : ℕ} (hn : 2 ≤ n) (scale : ℝ)
    {y : ℝ} (hy : y ∈ Ico 0 1) :
    multiplicityProfile (mixture scale (evenBinomial n)) y -
      multiplicityProfile (mixture scale (oddBinomial n)) y =
      -(scale * ((1 - y)^n * y^n / (2 : ℝ)^(n-1))) := by
  let z : ℝ := 1 - y
  have hz : 0 < z := sub_pos.mpr hy.2
  have hrates (j : Fin (n + 1)) :
      (binomialRate n (n : ℝ) 1 j) = (((n - 1 + j.val) + 1 : ℕ) : ℝ) := by
    have hidx : n - 1 + j.val + 1 = n + j.val := by omega
    rw [hidx]
    simp [binomialRate]
  have hexp (m : ℕ) :
      Real.exp (-(-Real.log z * (m : ℝ))) = z^m := by
    rw [neg_mul, neg_neg, ← mul_comm, Real.exp_nat_mul, Real.exp_log hz]
  have hpow : 1 - z = y := by simp only [z]; ring
  have hmain := binomial_laplace_difference n (n : ℝ) 1 (-Real.log z)
  simp only [tiltedRateMoment, pow_zero, mul_one, hrates, hexp, neg_neg,
    Real.exp_log hz, hpow] at hmain
  obtain ⟨_, _, hl, hr⟩ := binomial_laws_normalized n (by omega)
  unfold multiplicityProfile
  rw [mixture_tsum hn, mixture_tsum hn]
  simp only [mul_sub, Finset.sum_sub_distrib, mul_one, hl, hr]
  linear_combination -scale * hmain

/-- For each natural moment order, the probability weights have bounded moments,
exact weighted separation, and exponentially close full-line coefficients. -/
theorem bounded_moment_coefficient_instability (n q : ℕ) (hn : 2 ≤ n) :
    ∃ w v : ℕ → ℝ,
      (∀ i, 0 ≤ w i ∧ 0 ≤ v i) ∧
      (∀ i, 2 * n ≤ i → w i = 0 ∧ v i = 0) ∧
      (∑' i, w i) = 1 ∧ (∑' i, v i) = 1 ∧
      (∑' i : ℕ, (i + 1 : ℝ) * w i) = (∑' i : ℕ, (i + 1 : ℝ) * v i) ∧
      (∑' i : ℕ, w i * (i + 1 : ℝ)^q) ≤ 2 - (((2 * n : ℕ) : ℝ)^q)⁻¹ ∧
      (∑' i : ℕ, v i * (i + 1 : ℝ)^q) ≤ 2 - (((2 * n : ℕ) : ℝ)^q)⁻¹ ∧
      (∑' i : ℕ, (i + 1 : ℝ) * |w i - v i|) = 3 * (n : ℝ) / ((2 * n : ℕ) : ℝ)^q ∧
      ∀ k ∈ Icc (0 : ℝ) 1,
        |multiplicityCoefficient w k - multiplicityCoefficient v k| ≤
          2 * Real.pi / (((2 * n : ℕ) : ℝ)^q * (8 : ℝ)^(n-1)) := by
  let scale : ℝ := ((((2 * n : ℕ) : ℝ)^q))⁻¹
  let left := evenBinomial n
  let right := oddBinomial n
  have hb : 1 ≤ (((2 * n : ℕ) : ℝ)^q) := one_le_pow₀ (by exact_mod_cast (show 1 ≤ 2 * n by omega))
  have hscale : scale ∈ Icc 0 1 := ⟨by positivity, inv_le_one_of_one_le₀ hb⟩
  obtain ⟨hl, hr, hml, hmr⟩ := binomial_laws_normalized n (by omega)
  have hmass (tail : Fin (n + 1) → ℝ) (hm : ∑ j, tail j = 1) :
      (∑' i, mixture scale tail i) = 1 := by
    have he := mixture_tsum hn scale tail (fun _ => 1)
    simpa only [mul_one, hm, sub_add_cancel] using he
  have hmean : (∑' i : ℕ, (i + 1 : ℝ) * mixture scale left i) =
      ∑' i : ℕ, (i + 1 : ℝ) * mixture scale right i := by
    simp_rw [mul_comm ((_:ℕ) + 1 : ℝ), mixture_tsum hn]
    have he := binomial_laws_equal_mean n (by omega) (n : ℝ) 1
    simp only [rateMoment_eq_sum, binomialRate, mul_one, pow_one] at he
    have hidx (j : Fin (n + 1)) : ((n - 1 + j.val : ℕ) + 1 : ℝ) = (n : ℝ) + j.val := by
      have h : n - 1 + j.val + 1 = n + j.val := by omega
      exact_mod_cast h
    simpa only [hidx] using congrArg (fun a : ℝ => (1 - scale) * ((0 : ℕ) + 1 : ℝ) +
      scale * a) he
  have hdisjoint (j : Fin (n + 1)) : left j = 0 ∨ right j = 0 := by
    rcases Nat.even_or_odd j.val with h | h
    · exact Or.inr (by simp [right, oddBinomial, Nat.not_odd_iff_even.mpr h])
    · exact Or.inl (by simp [left, evenBinomial, Nat.not_even_iff_odd.mpr h])
  refine ⟨mixture scale left, mixture scale right,
    fun i => ⟨mixture_nonneg hscale left hl i, mixture_nonneg hscale right hr i⟩,
    fun i hi => ⟨mixture_support hn scale left hi, mixture_support hn scale right hi⟩,
    hmass left hml, hmass right hmr, hmean,
    mixture_qmoment hn left hl hml, mixture_qmoment hn right hr hmr, ?_, ?_⟩
  · rw [mixture_distance hn hscale.1 left right hl hr hdisjoint]
    change scale * (∑ j, (evenBinomial n j + oddBinomial n j) *
      ((n - 1 + j.val : ℕ) + 1 : ℝ)) = _
    rw [parity_tail_total_mean hn]
    simp [scale, div_eq_mul_inv, mul_comm]
  · intro k hk
    have hb₁ : 0 ≤ (2 : ℝ)^(n-1) := by positivity
    have hC : 0 ≤ scale / (8 : ℝ)^(n-1) := by positivity
    have hsmall (y : ℝ) (hy : y ∈ Ico (0 : ℝ) 1) :
        |multiplicityProfile (mixture scale left) y -
          multiplicityProfile (mixture scale right) y| ≤ scale / (8 : ℝ)^(n-1) * y := by
      rw [parity_mixture_profile hn scale hy, abs_neg, abs_of_nonneg (by
        exact mul_nonneg hscale.1 (div_nonneg (mul_nonneg (pow_nonneg (by linarith [hy.2]) _)
          (pow_nonneg hy.1 _)) hb₁))]
      have hproduct : (1 - y) * y ≤ (1 / 4 : ℝ) := by
        nlinarith [sq_nonneg (y - 1 / 2)]
      have hproduct0 : 0 ≤ (1 - y) * y := mul_nonneg (by linarith [hy.2]) hy.1
      have h : (1 - y)^n * y^n ≤ y * (1 / 4 : ℝ)^(n-1) := by
        rw [← mul_pow]
        calc
          _ = ((1 - y) * y)^(n-1) * ((1 - y) * y) := by
            simpa only [Nat.sub_add_cancel (by omega : 1 ≤ n)] using
              (pow_succ ((1 - y) * y) (n - 1))
          _ ≤ (1 / 4 : ℝ)^(n-1) * y :=
            mul_le_mul (pow_le_pow_left₀ hproduct0 hproduct _) (by nlinarith [sq_nonneg y])
              hproduct0 (by positivity)
          _ = _ := by ring
      have hdiv : (1 - y)^n * y^n / (2 : ℝ)^(n-1) ≤ y / (8 : ℝ)^(n-1) := by
        refine (div_le_div_of_nonneg_right h hb₁).trans_eq ?_
        rw [div_pow, one_pow, mul_one_div, div_div, ← mul_pow]
        norm_num
      convert mul_le_mul_of_nonneg_left hdiv hscale.1 using 1
      ring
    refine (coefficient_gap hn hscale left right hl hr hC hmean hsmall hk).trans_eq ?_
    dsimp [scale]
    field_simp

end D5.S3.Analytic.ShiftedXiPoisson.MultiplicityMomentInstability

#print axioms D5.S3.Analytic.ShiftedXiPoisson.MultiplicityMomentInstability.bounded_moment_coefficient_instability
