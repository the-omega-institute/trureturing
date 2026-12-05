/- GID: D5/S3/Weil/Mertens/IntegratedExplicit/PrimeCounts/PrimeCountingSecants
   generality: I
   mirror-B: D5/B/S3/Weil/Mertens/IntegratedExplicit/PrimeCounts/PrimeCountingSecants
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Prime counting estimates from secants of the integrated von Mangoldt formula. -/
import D5.S3.Weil.Mertens.IntegratedExplicit.WholeFormula
import D5.S3.Weil.Mertens.IntegratedExplicit.RHActualHSqrtBound
import D5.S3.Zeros.GRH
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Filter Set Finset Real Asymptotics MeasureTheory intervalIntegral
open scoped Topology

namespace D5.S3.Weil.Mertens.IntegratedExplicit

open D5.S3.Arith.Robin.CompleteMertensPeak
open D5.S3.Weil.ZeroData.ActualReciprocalSquareBounds

noncomputable section

private def mainTerm (x : ℝ) : ℝ :=
  x * log x - (1 + eulerMascheroniConstant) * x

private def weightedMangoldt (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n / (n : ℝ)

private theorem ramp_error :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x → |mangoldtPart x - mainTerm x| ≤ C * √x := by
  let A := (101 / 100 : ℝ) * firstLiMass
  let C := |log (2 * Real.pi)| + (1 - log 2)
  refine ⟨A + C, ?_, ?_⟩
  · have hc0 := trivialT_nonneg (y := 0) le_rfl
    have hc1 := trivialT_le_mass (y := 0) le_rfl
    have hm := actualH_sqrt_bound_of_rh_registered.2 riemannHypothesis 0
    simp only [Real.exp_zero, zero_div, mul_one] at hm
    dsimp [A, C]
    linarith [norm_nonneg (actualH 0), abs_nonneg (log (2 * Real.pi))]
  · intro x hx
    have hx₀ : 0 < x := by linarith
    have hy : 0 < log x := Real.log_pos (by linarith)
    have h := congrArg Complex.re (actual_integrated_explicit_formula hy)
    rw [Real.exp_log hx₀, U_eq_complete_ramps hx₀.le, Complex.ofReal_re] at h
    have hb := actualH_sqrt_bound_of_rh_registered.2 riemannHypothesis (log x)
    have hpow : exp (log x / 2) = √x := by
      rw [sqrt_eq_rpow, Real.rpow_def_of_pos hx₀]
      congr 1
      ring
    rw [hpow] at hb
    have hz := (Complex.abs_re_le_norm (actualH (log x))).trans hb
    have ht := trivialT_le_mass hy.le
    have ht₀ := trivialT_nonneg hy.le
    have hs : 1 ≤ √x := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith)
    have he : mangoldtPart x - mainTerm x =
        (actualH (log x)).re + log (2 * Real.pi) - trivialT (log x) := by
      dsimp [mainTerm]
      linarith
    rw [he]
    calc
      _ ≤ |(actualH (log x)).re| + |log (2 * Real.pi)| + |trivialT (log x)| := by
        simpa only [abs_neg, sub_eq_add_neg] using
          (abs_add_le ((actualH (log x)).re + log (2 * Real.pi)) (-trivialT (log x))).trans
            (add_le_add_left (abs_add_le _ _) _)
      _ ≤ A * √x + C := by
        rw [abs_of_nonneg ht₀]
        dsimp [A, C]
        linarith
      _ ≤ (A + C) * √x := by
        rw [add_mul]
        apply add_le_add_right
        exact le_mul_of_one_le_right (by dsimp [C]; linarith [abs_nonneg (log (2 * Real.pi))]) hs

/-- The inclusive weighted sum lies between secants on both sides of the cutoff. -/
private theorem ramp_secants {a x b : ℝ} (ha : 0 ≤ a) (hax : a ≤ x) (hxb : x ≤ b) :
    mangoldtPart x - mangoldtPart a ≤ (x - a) * weightedMangoldt x ∧
    (b - x) * weightedMangoldt x ≤ mangoldtPart b - mangoldtPart x := by
  let N := ⌊b⌋₊ + 1
  have hb : b < (N : ℝ) := by simpa [N] using Nat.lt_floor_add_one b
  have hx := ha.trans hax
  have hN : ⌊x⌋₊ < N := by
    exact (Nat.floor_lt hx).2 (hxb.trans_lt hb)
  have hsub : Finset.Ioc 0 ⌊x⌋₊ ⊆ Finset.range N := by
    intro n hn
    exact Finset.mem_range.mpr ((Finset.mem_Ioc.mp hn).2.trans_lt hN)
  have hsum (u : ℝ) : u * weightedMangoldt x =
      ∑ n ∈ Finset.range N, if n ∈ Finset.Ioc 0 ⌊x⌋₊ then
        u * (ArithmeticFunction.vonMangoldt n / (n : ℝ)) else 0 := by
    rw [weightedMangoldt, Finset.mul_sum, ← Finset.sum_filter]
    rw [Finset.filter_mem_eq_of_subset hsub]
  rw [mangoldtPart_eq_range hx (hxb.trans_lt hb),
    mangoldtPart_eq_range ha ((hax.trans hxb).trans_lt hb),
    mangoldtPart_eq_range (hx.trans hxb) hb, hsum, hsum,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  constructor <;> apply Finset.sum_le_sum <;> intro n _
  · split_ifs with hn
    · have hn' := Finset.mem_Ioc.mp hn
      have hnₓ := (Nat.le_floor_iff hx).mp hn'.2
      rw [ramp_eq_affine hn'.1 hnₓ]
      have hc := mul_le_mul_of_nonneg_left
        (le_max_left (a / (n : ℝ) - 1) 0) (ArithmeticFunction.vonMangoldt_nonneg (n := n))
      change _ ≤ mangoldtRamp n a at hc
      calc
        _ ≤ ArithmeticFunction.vonMangoldt n * (x / (n : ℝ) - 1) -
          ArithmeticFunction.vonMangoldt n * (a / (n : ℝ) - 1) := sub_le_sub_left hc _
        _ = _ := by ring
    · rw [show mangoldtRamp n x = 0 by
        by_cases h : n = 0
        · simp [h, mangoldtRamp]
        · exact ramp_zero_of_lt hx (Nat.lt_of_floor_lt (by
            simp only [Finset.mem_Ioc] at hn
            omega))]
      linarith [mangoldtRamp_nonneg n a]
  · split_ifs with hn
    · have hn' := Finset.mem_Ioc.mp hn
      have hnₓ := (Nat.le_floor_iff hx).mp hn'.2
      rw [ramp_eq_affine hn'.1 hnₓ, ramp_eq_affine hn'.1 (hnₓ.trans hxb)]
      ring_nf
      exact le_rfl
    · rw [show mangoldtRamp n x = 0 by
        by_cases h : n = 0
        · simp [h, mangoldtRamp]
        · exact ramp_zero_of_lt hx (Nat.lt_of_floor_lt (by
            simp only [Finset.mem_Ioc] at hn
            omega)), sub_zero]
      exact mangoldtRamp_nonneg n b

private theorem main_slope {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ c ∈ Ioo a b, mainTerm b - mainTerm a =
      (b - a) * (log c - eulerMascheroniConstant) := by
  have hd (t : ℝ) (ht : 0 < t) :
      HasDerivAt mainTerm (log t - eulerMascheroniConstant) t := by
    convert ((hasDerivAt_id t).mul (Real.hasDerivAt_log ht.ne')).sub
      ((hasDerivAt_id t).const_mul (1 + eulerMascheroniConstant)) using 1
    · ext z
      dsimp [mainTerm]
    · simp [ht.ne']
      ring
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope mainTerm
    (fun t => log t - eulerMascheroniConstant) hab
    (fun t ht => (hd t (ha.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => hd t (ha.trans ht.1))
  exact ⟨c, hc, (eq_div_iff (sub_ne_zero.mpr hab.ne')).mp he |>.symm.trans (mul_comm _ _)⟩

private theorem log_gap {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    log b - log a ≤ (b - a) / a := by
  have hb := ha.trans_le hab
  have h := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at h
  simpa only [sub_div, div_self ha.ne'] using h

private theorem power_estimate :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 16 ≤ x →
      |Chebyshev.psi x - x| ≤ C * x ^ (3 / 4 : ℝ) := by
  obtain ⟨C, hC, herr⟩ := ramp_error
  refine ⟨2 + 5 * C, by positivity, ?_⟩
  intro x hx
  let q := √(√x)
  let h := q ^ 3
  have hx₀ : 0 < x := by linarith
  have hq₂ : q ^ 2 = √x := Real.sq_sqrt (Real.sqrt_nonneg x)
  have hq₄ : q ^ 4 = x := by
    rw [show q ^ 4 = (q ^ 2) ^ 2 by ring, hq₂, Real.sq_sqrt hx₀.le]
  have hq : 2 ≤ q := by
    have ht := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hx)
    norm_num at ht
    exact ht
  have hq₀ : 0 < q := by linarith
  have hh : 0 < h := by dsimp [h]; positivity
  have hxq : q * h = x := by rw [← hq₄]; dsimp [h]; ring
  have hhalf : 2 * h ≤ x := by rw [← hxq]; gcongr
  have ha : 2 ≤ x - h := by linarith
  have hax : x - h < x := by linarith
  have hxb : x < x + h := by linarith
  have hb : x + h ≤ 2 * x := by linarith
  have hroot {y : ℝ} (hy : y ≤ 2 * x) : √y ≤ 2 * q ^ 2 := by
    calc
      _ ≤ √(4 * x) := Real.sqrt_le_sqrt (by linarith)
      _ = 2 * q ^ 2 := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hq₂]; norm_num
  have herror {y : ℝ} (hy : 2 ≤ y) (hy' : y ≤ 2 * x) :
      |mangoldtPart y - mainTerm y| ≤ 2 * C * q ^ 2 := by
    calc
      _ ≤ C * √y := herr y hy
      _ ≤ C * (2 * q ^ 2) := mul_le_mul_of_nonneg_left (hroot hy') hC
      _ = _ := by ring
  have hxerror : |mangoldtPart x - mainTerm x| ≤ C * q ^ 2 := by
    rw [hq₂]
    exact herr x (by linarith)
  obtain ⟨cl, hcl, hl⟩ := main_slope (show 0 < x - h by linarith) hax
  obtain ⟨cr, hcr, hr⟩ := main_slope hx₀ hxb
  have hl' : mainTerm x - mainTerm (x - h) = h * (log cl - eulerMascheroniConstant) := by
    convert hl using 2
    ring
  have hr' : mainTerm (x + h) - mainTerm x = h * (log cr - eulerMascheroniConstant) := by
    convert hr using 2
    ring
  have hlogl : (log x - log cl) * q ≤ 2 := by
    have hc : 0 < cl := by linarith [hcl.1]
    have hh' := (le_div_iff₀ hc).mp (log_gap hc hcl.2.le)
    have hle : 0 ≤ log x - log cl := sub_nonneg.mpr (Real.log_le_log hc hcl.2.le)
    have hmul := mul_le_mul_of_nonneg_left (show q * h ≤ 2 * cl by linarith [hcl.1]) hle
    have hbound : (log x - log cl) * q * h ≤ 2 * h := by
      calc
        _ = (log x - log cl) * (q * h) := by ring
        _ ≤ (log x - log cl) * (2 * cl) := hmul
        _ ≤ 2 * h := by linarith [hcl.1]
    exact le_of_mul_le_mul_right hbound hh
  have hlogr : (log cr - log x) * q ≤ 2 := by
    have hh' := (le_div_iff₀ hx₀).mp (log_gap hx₀ hcr.1.le)
    have hb' : (log cr - log x) * q * h ≤ 2 * h := by
      rw [mul_assoc, hxq]
      linarith [hcr.2]
    exact le_of_mul_le_mul_right hb' hh
  have hlscale : h * (log x - log cl) ≤ 2 * q ^ 2 := by
    dsimp [h]
    calc
      _ = q ^ 2 * ((log x - log cl) * q) := by ring
      _ ≤ q ^ 2 * 2 := mul_le_mul_of_nonneg_left hlogl (sq_nonneg q)
      _ = _ := by ring
  have hrscale : h * (log cr - log x) ≤ 2 * q ^ 2 := by
    dsimp [h]
    calc
      _ = q ^ 2 * ((log cr - log x) * q) := by ring
      _ ≤ q ^ 2 * 2 := mul_le_mul_of_nonneg_left hlogr (sq_nonneg q)
      _ = _ := by ring
  obtain ⟨hsleft, hsright⟩ :=
    ramp_secants (a := x - h) (x := x) (b := x + h) (by linarith) hax.le hxb.le
  rw [show x - (x - h) = h by ring] at hsleft
  rw [show x + h - x = h by ring] at hsright
  have hleft := abs_le.mp (herror (y := x - h) ha (by linarith))
  have hright := abs_le.mp (herror (y := x + h) (by linarith) hb)
  have hcenter := abs_le.mp hxerror
  have hB : |h * (weightedMangoldt x - (log x - eulerMascheroniConstant))| ≤
      (2 + 3 * C) * q ^ 2 := by
    rw [abs_le]
    constructor <;> nlinarith only [hsleft, hsright, hleft.2, hright.2, hcenter.1,
      hcenter.2, hl', hr', hlscale, hrscale]
  have hpsi : Chebyshev.psi x - x =
      q * (h * (weightedMangoldt x - (log x - eulerMascheroniConstant))) -
        (mangoldtPart x - mainTerm x) := by
    have he := U_eq_complete_ramps hx₀.le
    unfold D5.S3.Arith.Robin.CompleteMertensPeak.U at he
    change x * weightedMangoldt x - _ - _ + _ = _ at he
    rw [← mul_assoc, hxq]
    dsimp [mainTerm]
    linarith
  have hp : h = x ^ (3 / 4 : ℝ) := by
    dsimp [h, q]
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx₀.le,
      ← Real.rpow_mul_natCast hx₀.le]
    norm_num
  rw [← hp, hpsi]
  calc
    _ ≤ q * |h * (weightedMangoldt x - (log x - eulerMascheroniConstant))| +
        |mangoldtPart x - mainTerm x| := by
      simpa only [abs_mul, abs_of_nonneg hq₀.le, abs_neg, sub_eq_add_neg] using
        abs_add_le (q * (h * (weightedMangoldt x - (log x - eulerMascheroniConstant))))
          (-(mangoldtPart x - mainTerm x))
    _ ≤ q * ((2 + 3 * C) * q ^ 2) + C * q ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_left hB hq₀.le) hxerror
    _ ≤ _ := by
      have hm : q ^ 2 ≤ h := by
        dsimp [h]
        nlinarith [mul_nonneg (sq_nonneg q) (show 0 ≤ q - 1 by linarith)]
      have hc := mul_le_mul_of_nonneg_left hm hC
      have hc' := mul_nonneg (show 0 ≤ C * h by positivity) (show (0 : ℝ) ≤ 1 by norm_num)
      dsimp [h] at *
      nlinarith only [hc, hc']

private theorem theta_error :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x →
      |Chebyshev.theta x - x| ≤ C * x ^ (3 / 4 : ℝ) := by
  obtain ⟨A, hA, hbound⟩ := power_estimate
  obtain ⟨B, hB⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let C := A + |B| + Chebyshev.psi 16 + 16
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C, hC, ?_⟩
  intro x hx
  have h₀ : 0 ≤ x := by linarith
  have h₁ : 1 ≤ x := by linarith
  have hp : 1 ≤ x ^ (3 / 4 : ℝ) := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow zero_le_one h₁ (by norm_num : (0 : ℝ) ≤ 3/4)
  by_cases hx' : 16 ≤ x
  · have hpow : √x ≤ x ^ (3 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num)
    have hnon := Chebyshev.theta_le_psi x
    have hd : |Chebyshev.theta x - Chebyshev.psi x| ≤ |B| * x ^ (3 / 4 : ℝ) := by
      rw [abs_of_nonpos (sub_nonpos.mpr hnon), neg_sub]
      calc
        _ ≤ B * √x := hB x
        _ ≤ |B| * √x := mul_le_mul_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg x)
        _ ≤ _ := mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
    rw [show Chebyshev.theta x - x =
      (Chebyshev.theta x - Chebyshev.psi x) + (Chebyshev.psi x - x) by ring]
    calc
      _ ≤ |Chebyshev.theta x - Chebyshev.psi x| + |Chebyshev.psi x - x| := abs_add_le _ _
      _ ≤ (|B| + A) * x ^ (3 / 4 : ℝ) := by rw [add_mul]; gcongr; exact hbound x hx'
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg h₀ _)
        dsimp [C]
        linarith [Chebyshev.psi_nonneg 16]
  · have htheta := (Chebyshev.theta_le_psi x).trans (Chebyshev.psi_mono (le_of_not_ge hx'))
    apply (abs_le.mpr ⟨?_, ?_⟩).trans (le_mul_of_one_le_right hC hp)
    · dsimp [C]
      linarith [Chebyshev.theta_nonneg x, abs_nonneg B, Chebyshev.psi_nonneg 16,
        le_of_not_ge hx']
    · dsimp [C]
      linarith [abs_nonneg B]

private theorem logarithmic_integrals {x : ℝ} (hx : 2 ≤ x) :
    (∫ t in (2 : ℝ)..x, 1 / log t) =
       x / log x - 2 / log 2 + (∫ t in (2 : ℝ)..x, 1 / (log t)^2) ∧
    (∫ t in (2 : ℝ)..x, 1 / (t * (log t)^2)) = 1 / log 2 - 1 / log x := by
  have ht {t : ℝ} (h : t ∈ uIcc 2 x) : 1 < t := by
    rw [uIcc_of_le hx] at h
    linarith [h.1]
  have h₁ : ContinuousOn (fun t : ℝ => 1 / log t) (uIcc 2 x) := by
    intro t h
    have ht₀ : t ≠ 0 := by linarith [ht h]
    have hl := (Real.log_pos (ht h)).ne'
    fun_prop
  have h₂ := Chebyshev.intervalIntegrable_one_div_log_sq (a := 2) (b := x)
    (by norm_num) (by linarith)
  have h₃ : ContinuousOn (fun t : ℝ => 1 / (t * (log t)^2)) (uIcc 2 x) := by
    intro t h
    have ht₀ : t ≠ 0 := by linarith [ht h]
    have hl := (Real.log_pos (ht h)).ne'
    have hp : t * (log t)^2 ≠ 0 := mul_ne_zero ht₀ (pow_ne_zero 2 hl)
    fun_prop
  constructor
  · have hd (t : ℝ) (h : t ∈ uIcc 2 x) :
        HasDerivAt (fun z => z / log z) (1 / log t - 1 / (log t)^2) t := by
      have ht₀ : t ≠ 0 := by linarith [ht h]
      have hl := (Real.log_pos (ht h)).ne'
      convert (hasDerivAt_id t).div (Real.hasDerivAt_log ht₀) hl using 1
      · rfl
      · dsimp
        field_simp
    have hi := integral_eq_sub_of_hasDerivAt hd (h₁.intervalIntegrable.sub h₂)
    rw [integral_sub h₁.intervalIntegrable h₂] at hi
    linarith
  · have hd (t : ℝ) (h : t ∈ uIcc 2 x) :
        HasDerivAt (fun z => -(1 / log z)) (1 / (t * (log t)^2)) t := by
      have ht₀ : t ≠ 0 := by linarith [ht h]
      have hl := (Real.log_pos (ht h)).ne'
      convert ((hasDerivAt_const t (1 : ℝ)).div (Real.hasDerivAt_log ht₀) hl).neg using 1
      field_simp
      ring
    rw [integral_eq_sub_of_hasDerivAt hd h₃.intervalIntegrable]
    ring

set_option maxHeartbeats 800000 in
/-- Partial summation of the ramp-derived Chebyshev estimate gives a prime-counting error. -/
theorem primeCounting_sub_logIntegral_bound :
    let count := Nat.primeCounting
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x →
      |(count ⌊x⌋₊ : ℝ) - (∫ t in (2 : ℝ)..x, 1 / log t)| ≤
        C * x ^ (3 / 4 : ℝ) := by
  change ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x →
    |(Nat.primeCounting ⌊x⌋₊ : ℝ) - (∫ t in (2 : ℝ)..x, 1 / log t)| ≤ C * x ^ (3 / 4 : ℝ)
  obtain ⟨C, hC, htheta⟩ := theta_error
  have hl₂ := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  refine ⟨(2 * C + 2) / log 2, by positivity, ?_⟩
  intro x hx
  let s := x ^ (3 / 4 : ℝ)
  have hs : 0 ≤ s := Real.rpow_nonneg (by linarith) _
  have hs₁ : 1 ≤ s := by
    simpa [s] using Real.rpow_le_rpow zero_le_one (show 1 ≤ x by linarith)
      (by norm_num : (0 : ℝ) ≤ 3/4)
  have hxlog : log 2 ≤ log x := Real.log_le_log (by norm_num) hx
  have hxl : 0 < log x := hl₂.trans_le hxlog
  have hbase := Chebyshev.intervalIntegrable_one_div_log_sq (a := 2) (b := x)
    (by norm_num) (by linarith)
  have hθ : IntervalIntegrable (fun t => Chebyshev.theta t / (t * (log t)^2)) volume 2 x :=
    IntegrableOn.intervalIntegrable (by
      rw [uIcc_of_le hx]
      exact Chebyshev.integrableOn_theta_div_id_mul_log_sq x)
  have hdiff : IntervalIntegrable (fun t : ℝ => (Chebyshev.theta t - t) / (t * (log t)^2))
      volume 2 x := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx] at hθ hbase ⊢
    apply (hθ.sub hbase).congr_fun
    · intro t ht
      have ht₀ : t ≠ 0 := by linarith [ht.1]
      have hl := (Real.log_pos (show 1 < t by linarith [ht.1])).ne'
      simp only [Pi.sub_apply]
      field_simp
    · exact measurableSet_Ioc
  have hbase' : IntervalIntegrable (fun t : ℝ => C * s * (1 / (t * (log t)^2))) volume 2 x := by
    apply IntervalIntegrable.const_mul
    apply ContinuousOn.intervalIntegrable
    intro t ht
    rw [uIcc_of_le hx] at ht
    have ht₀ : t ≠ 0 := by linarith [ht.1]
    have hl := (Real.log_pos (show 1 < t by linarith [ht.1])).ne'
    have h : t * (log t)^2 ≠ 0 := mul_ne_zero ht₀ (pow_ne_zero 2 hl)
    fun_prop
  have hi : |∫ t in (2 : ℝ)..x, (Chebyshev.theta t - t) / (t * (log t)^2)|
      ≤ C * s / log 2 := by
    calc
      _ ≤ ∫ t in (2 : ℝ)..x, |(Chebyshev.theta t - t) / (t * (log t)^2)| :=
        abs_integral_le_integral_abs hx
      _ ≤ ∫ t in (2 : ℝ)..x, C * s * (1 / (t * (log t)^2)) := by
        apply integral_mono_on hx hdiff.abs hbase'
        intro t ht
        have ht₀ : 0 < t := by linarith [ht.1]
        have ht' : t ^ (3 / 4 : ℝ) ≤ s := Real.rpow_le_rpow ht₀.le ht.2 (by norm_num)
        rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ t * (log t)^2), mul_one_div]
        exact div_le_div_of_nonneg_right
          ((htheta t ht.1).trans (mul_le_mul_of_nonneg_left ht' hC)) (by positivity)
      _ ≤ _ := by
        rw [intervalIntegral.integral_const_mul, (logarithmic_integrals hx).2]
        calc
          _ ≤ C * s * (1 / log 2) :=
            mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)
          _ = _ := by ring
  have hfirst : |(Chebyshev.theta x - x) / log x| ≤ C * s / log 2 := by
    rw [abs_div, abs_of_pos hxl]
    exact (div_le_div_of_nonneg_right (htheta x hx) hxl.le).trans
      (div_le_div_of_nonneg_left (by positivity) hl₂ hxlog)
  have hsub : (∫ t in (2 : ℝ)..x, (Chebyshev.theta t - t) / (t * (log t)^2)) =
      (∫ t in (2 : ℝ)..x, Chebyshev.theta t / (t * (log t)^2)) -
        (∫ t in (2 : ℝ)..x, 1 / (log t)^2) := by
    rw [← integral_sub hθ hbase]
    apply integral_congr
    intro t ht
    rw [uIcc_of_le hx] at ht
    have ht₀ : t ≠ 0 := by linarith [ht.1]
    have hl := (Real.log_pos (show 1 < t by linarith [ht.1])).ne'
    field_simp
  have he : (Nat.primeCounting ⌊x⌋₊ : ℝ) - (∫ t in (2 : ℝ)..x, 1 / log t) =
      (Chebyshev.theta x - x) / log x +
        (∫ t in (2 : ℝ)..x, (Chebyshev.theta t - t) / (t * (log t)^2)) + 2 / log 2 := by
    rw [Chebyshev.primeCounting_eq_theta_div_log_add_integral hx,
      (logarithmic_integrals hx).1, hsub, sub_div]
    ring
  rw [he]
  calc
    _ ≤ |(Chebyshev.theta x - x) / log x| +
        |∫ t in (2 : ℝ)..x, (Chebyshev.theta t - t) / (t * (log t)^2)| + |2 / log 2| :=
      (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ C * s / log 2 + C * s / log 2 + 2 / log 2 := by
      rw [abs_of_pos (by positivity : 0 < 2 / log 2)]
      gcongr
    _ ≤ _ := by
      change _ ≤ (2 * C + 2) / log 2 * s
      have hh := mul_le_mul_of_nonneg_left hs₁ (show 0 ≤ 2 / log 2 by positivity)
      linarith only [hh, show (2 * C + 2) / log 2 * s =
        C * s / log 2 + C * s / log 2 + (2 / log 2) * s by ring]

end
end D5.S3.Weil.Mertens.IntegratedExplicit
