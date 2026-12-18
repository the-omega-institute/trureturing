/- GID: D5/S3/Weil/ZetaTail/PositiveOrdinateLaw
   generality: I
   mirror-B: D5/B/S3/Weil/ZetaTail/PositiveOrdinateLaw
   mirror-E: none(waiver:analytic-inequality)
   anchors: []
   utility: none
   digest: The corrected positive zero spectrum has a sharp logarithmic moment threshold. -/

import D5.S3.Weil.ZetaTail.DyadicLogMoment
import Mathlib.MeasureTheory.Measure.WithDensity
import D5.S3.Weil.ZetaAnalytic.RiemannPoissonDensity
import D5.S3.Weil.ZeroData.CenteredLi.Decomposition
import D5.S3.Weil.ZeroData.ActualReciprocalSquareBounds
import D5.S3.Weil.ZetaBridge.ClassicExplicitFormula
import D5.S3.Weil.ZetaSeam.StatementSeamClosed
import D5.S3.Weil.ZeroData.CumulativeRvmError
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The corrected probability on positive zeta ordinates

The analytic multiplicities in the actual zero counting measure agree with the
positive spectral enumeration. The first Li coefficient normalizes the measure.
-/

namespace D5.S3.Weil.ZetaTail.PositiveOrdinateLaw

set_option autoImplicit false

noncomputable section
open Set MeasureTheory
open D5.S3.Weil.ZeroSum
open D5.S3.Weil.ZetaBridge.ClassicExplicitFormula
open scoped ENNReal

private theorem count_on_window (Z : ZeroData) (L U : ℝ) :
    (Measure.sum fun n => (Z.multiplicity n : ℝ≥0∞) • Measure.dirac (Z.zero n).im)
      (Ioc L U) = (Zeta23.Ncount L U : ℝ≥0∞) := by
  classical
  let A : Set ℕ := {n | (Z.zero n).im ∈ Ioc L U}
  let B := Zeta23.zerosIn L U
  let e := zeroEquiv Z
  have hmem (n : ℕ) : n ∈ A ↔ Z.zero n ∈ B := by
    constructor
    · intro hn
      exact ⟨(e n).property, hn.1, hn.2⟩
    · intro hn
      exact ⟨hn.2.1, hn.2.2⟩
  have hB : B.Finite := Zeta23.zerosIn_finite L U
  have hA : A.Finite := (hB.preimage Z.zero_injective.injOn).subset
    (fun _ hn => (hmem _).mp hn)
  rw [Measure.sum_apply _ measurableSet_Ioc, Zeta23.Ncount,
    finsum_mem_eq_finite_toFinset_sum _ hB, Nat.cast_sum]
  simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Ioc]
  rw [tsum_eq_sum (s := hA.toFinset)]
  · apply Finset.sum_bij (fun n _ => Z.zero n)
    · intro n hn
      exact hB.mem_toFinset.mpr ((hmem n).mp (hA.mem_toFinset.mp hn))
    · intro n _ m _ h
      exact Z.zero_injective h
    · intro ρ hρ
      have h := hB.mem_toFinset.mp hρ
      let r : {rho : ℂ // Zeta23.IsNontrivialZero rho} := ⟨ρ, h.1⟩
      have he : Z.zero (e.symm r) = ρ := congrArg Subtype.val (e.apply_symm_apply r)
      exact ⟨e.symm r, hA.mem_toFinset.mpr ((hmem _).mpr (he ▸ h)), he⟩
    · intro n hn
      have hm : (Z.zero n).im ∈ Ioc L U := hA.mem_toFinset.mp hn
      simp [hm, multiplicity_eq_zeroMult]
  · intro n hn
    have hm : (Z.zero n).im ∉ Ioc L U := fun h => hn (hA.mem_toFinset.mpr h)
    simp [hm]

open D5.S3.Weil.ZetaAnalytic.RiemannPoissonDensity (zeroCountingMeasure)
open D5.S3.Weil.ZeroData.CenteredLi
open D5.S3.Weil.ZeroData.PositiveOrdinateSpectrum
open D5.S3.Weil.ZeroData.ActualReciprocalSquareBounds (firstLiMass firstLiMass_pos)
open D5.S3.Zeros.Endpoints.CanonicalLiLocalExpansion

private theorem positive_count_on_window (Z : ZeroData) {L U : ℝ} (hL : 0 ≤ L) :
    ((zeroCountingMeasure Z).restrict (Ioi 0)) (Ioc L U) =
      (Zeta23.Ncount L U : ℝ≥0∞) := by
  rw [Measure.restrict_apply measurableSet_Ioc,
    inter_eq_left.mpr (show Ioc L U ⊆ Ioi 0 from fun _ h => hL.trans_lt h.1)]
  exact count_on_window Z L U

private theorem kernel_zero_value (t : ℝ) :
    kernel 0 t = 1 / (t ^ 2 + 1 / 4) := by
  simp only [kernel, pow_zero, mul_one, a, Complex.inv_re, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re,
    Complex.one_im, zero_mul, mul_zero, one_mul, sub_zero, add_zero, zero_add,
    Complex.normSq_apply]
  ring_nf

private def spectrumOrdinateLaw (hRH : RiemannHypothesis) : Measure ℝ :=
  let S := zetaSpectrum hRH
  Measure.sum fun j : S.index =>
    ENNReal.ofReal ((2 / firstLiMass) *
      ((S.mult j : ℝ) * (1 / ((S.gamma j) ^ 2 + 1 / 4)))) •
      Measure.dirac (S.gamma j)

private theorem spectrumOrdinateLaw_probability (hRH : RiemannHypothesis) :
    IsProbabilityMeasure (spectrumOrdinateLaw hRH) := by
  let S := zetaSpectrum hRH
  let weight (j : S.index) : ℝ :=
    (2 / firstLiMass) * ((S.mult j : ℝ) * (1 / ((S.gamma j) ^ 2 + 1 / 4)))
  have hsum : HasSum weight (1 : ℝ) := by
    have h := (actual_kernel_hasSum hRH 0).mul_left (2 / firstLiMass)
    simp only [zero_add, canonical_li_zero, sub_zero, kernel_zero_value] at h
    have hv : 2 / firstLiMass * canonicalLiCoefficient 1 = 1 := by
      rw [canonical_li_one]
      have he : firstLiMass =
          2 * (1 + Real.eulerMascheroniConstant / 2 - Real.log (2 * Real.sqrt Real.pi)) := by
        unfold firstLiMass
        ring
      rw [div_mul_eq_mul_div, ← he, div_self firstLiMass_pos.ne']
    rw [hv] at h
    exact h
  have hweight (j : S.index) : 0 ≤ weight j := by
    dsimp only [weight]
    exact mul_nonneg (div_nonneg (by norm_num) firstLiMass_pos.le)
      (mul_nonneg (Nat.cast_nonneg _) (one_div_nonneg.mpr (by positivity)))
  constructor
  rw [spectrumOrdinateLaw, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (mem_univ _), mul_one]
  change (∑' j, ENNReal.ofReal (weight j)) = 1
  rw [← ENNReal.ofReal_tsum_of_nonneg hweight hsum.summable, hsum.tsum_eq, ENNReal.ofReal_one]

open D5.S3.Weil.ZeroData.UnconditionalCanonicalZeroData (zetaZeroData)

private theorem positiveOrdinateLaw_density (hRH : RiemannHypothesis) :
    ((zeroCountingMeasure zetaZeroData).restrict (Ioi 0)).withDensity
      (fun t => ENNReal.ofReal ((2 / firstLiMass) * (1 / (t ^ 2 + 1 / 4)))) =
    spectrumOrdinateLaw hRH := by
  classical
  let D : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal ((2 / firstLiMass) * (1 / (t ^ 2 + 1 / 4)))
  let Z := zetaZeroData
  let P : Set ℕ := {i | 0 < (Z.zero i).im}
  let S := zetaSpectrum hRH
  let f (i : ℕ) := (Z.multiplicity i : ℝ≥0∞) • D (Z.zero i).im • Measure.dirac (Z.zero i).im
  change ((zeroCountingMeasure Z).restrict (Ioi 0)).withDensity D = _
  rw [zeroCountingMeasure, Measure.restrict_sum _ measurableSet_Ioi, withDensity_sum]
  have hterm (i : ℕ) :
      Measure.withDensity
        (((Z.multiplicity i : ℝ≥0∞) • Measure.dirac (Z.zero i).im).restrict (Ioi 0)) D = P.indicator f i := by
    rw [Measure.restrict_smul, restrict_dirac, withDensity_smul_measure]
    by_cases hi : 0 < (Z.zero i).im
    · have hi' : (Z.zero i).im ∈ Ioi (0 : ℝ) := hi
      rw [ite_eq_left hi', dirac_withDensity, indicator_of_mem (show i ∈ P from hi)]
    · have hi' : (Z.zero i).im ∉ Ioi (0 : ℝ) := hi
      rw [ite_eq_right hi', withDensity_zero_left, smul_zero, indicator_of_notMem (show i ∉ P from hi)]
  simp_rw [hterm]
  refine Measure.ext fun A hA => ?_
  rw [spectrumOrdinateLaw, Measure.sum_apply _ hA, Measure.sum_apply _ hA]
  calc
    (∑' i, P.indicator f i A) = ∑' i, P.indicator (fun n => f n A) i := by
      apply tsum_congr
      intro i
      by_cases hi : i ∈ P
      · rw [indicator_of_mem hi, indicator_of_mem hi]
      · rw [indicator_of_notMem hi, indicator_of_notMem hi]
        simp
    _ = ∑' i : P, f i A := (tsum_subtype P (fun n => f n A)).symm
    _ = _ := by
      let e := positiveZeroEquiv Z
      let g (j : S.index) : ℝ≥0∞ :=
        (ENNReal.ofReal ((2 / firstLiMass) *
          ((S.mult j : ℝ) * (1 / ((S.gamma j) ^ 2 + 1 / 4)))) •
          Measure.dirac (S.gamma j)) A
      change (∑' i : P, f i A) = ∑' j : S.index, g j
      refine Eq.trans ?_ (e.tsum_eq g)
      apply tsum_congr
      intro i
      change (f i.val) A =
        (ENNReal.ofReal ((2 / firstLiMass) *
            ((S.mult (e i) : ℝ) * (1 / ((S.gamma (e i)) ^ 2 + 1 / 4)))) •
          Measure.dirac (S.gamma (e i))) A
      have hgamma : S.gamma (e i) = (Z.zero i.val).im := rfl
      have hmult : S.mult (e i) = Z.multiplicity i.val := (multiplicity_eq_zeroMult Z i.val).symm
      rw [hgamma, hmult]
      have hprod : (2 / firstLiMass) *
            ((Z.multiplicity i.val : ℝ) * (1 / ((Z.zero i.val).im ^ 2 + 1 / 4))) =
          (Z.multiplicity i.val : ℝ) *
            ((2 / firstLiMass) * (1 / ((Z.zero i.val).im ^ 2 + 1 / 4))) := by ring
      rw [hprod, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      change (f i.val) A = (((Z.multiplicity i.val : ℝ≥0∞) * D (Z.zero i.val).im) •
          Measure.dirac (Z.zero i.val).im) A
      rw [mul_smul]

open Filter
open scoped Topology
open D5.S3.Analytic.Oscillation.OrdinateCounting

private theorem actual_dyadic_count_bound :
    ∃ G : ℝ, 2 ≤ G ∧
      ∀ x : ℝ, G ≤ x →
      (1 / (4 * Real.pi)) * (x * Real.log x) ≤ (Zeta23.Ncount x (2 * x) : ℝ) ∧
      (Zeta23.Ncount x (2 * x) : ℝ) ≤ (1 / Real.pi) * (x * Real.log x) := by
  let c : ℝ := 1 / (2 * Real.pi)
  have hc : 0 < c := by dsimp [c]; positivity
  have hlimit : Tendsto
      (fun x : ℝ => (Zeta23.Ncount x (2 * x) : ℝ) / (x * Real.log x))
      atTop (𝓝 c) := by
    have h₁ : Tendsto (fun x : ℝ => (Zeta23.Ncount 0 x : ℝ) / (x * Real.log x)) atTop (𝓝 c) := by
      simpa only [Zeta23.zetaZeroConfig_N, c] using
        D5.S3.Weil.ZeroData.CumulativeRiemannVonMangoldt.cumulative_count_asymptotic
    have hscale : Tendsto (fun x : ℝ => 2 * x) atTop atTop :=
      tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
    have hratio : Tendsto (fun x : ℝ => 2 * (1 + Real.log 2 / Real.log x)) atTop (𝓝 2) := by
      have hzero : Tendsto (fun x : ℝ => Real.log 2 / Real.log x) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using
          (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul (Real.log 2)
      simpa only [add_zero, mul_one] using ((tendsto_const_nhds (x := (1 : ℝ))).add hzero).const_mul 2
    have h₂ : Tendsto (fun x : ℝ => (Zeta23.Ncount 0 (2 * x) : ℝ) / (x * Real.log x))
        atTop (𝓝 (c * 2)) := by
      apply ((h₁.comp hscale).mul hratio).congr'
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      simp only [Function.comp_def]
      have hxne : x ≠ 0 := by linarith
      have hlog := (Real.log_pos hx).ne'
      have hlog₂ := (Real.log_pos (by linarith : 1 < 2 * x)).ne'
      rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hxne] at hlog₂ ⊢
      field_simp [hxne, hlog, hlog₂]
      ring
    have hd := h₂.sub h₁
    change Tendsto _ atTop (𝓝 (c * 2 - c)) at hd
    rw [show c * 2 - c = c by ring] at hd
    apply hd.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    have hcount : (Zeta23.Ncount 0 (2 * x) : ℝ) =
        (Zeta23.Ncount 0 x : ℝ) + (Zeta23.Ncount x (2 * x) : ℝ) := by
      exact_mod_cast Zeta23.Ncount_add hx (by linarith : x ≤ 2 * x)
    change (Zeta23.Ncount 0 (2 * x) : ℝ) / (x * Real.log x) -
      (Zeta23.Ncount 0 x : ℝ) / (x * Real.log x) = _
    simp only [← sub_div, hcount, add_sub_cancel_left]
  have hbounds := hlimit.eventually (Ioo_mem_nhds
    (show c / 2 < c by linarith) (show c < 2 * c by linarith))
  obtain ⟨G, hG⟩ := eventually_atTop.1 hbounds
  refine ⟨max G 2, le_max_right _ _, ?_⟩
  intro x hx
  have h := hG x ((le_max_left _ _).trans hx)
  have hx' : 2 ≤ x := (le_max_right _ _).trans hx
  have hpos : 0 < x * Real.log x :=
    mul_pos (by linarith) (Real.log_pos (by linarith))
  have hl := (lt_div_iff₀ hpos).mp h.1
  have hu := (div_lt_iff₀ hpos).mp h.2
  have hcl : c / 2 = 1 / (4 * Real.pi) := by dsimp [c]; ring
  have hcu : 2 * c = 1 / Real.pi := by dsimp [c]; ring
  rw [hcl] at hl
  rw [hcu] at hu
  exact ⟨hl.le, hu.le⟩

private theorem density_readout_bounds (s t : ℝ) (ht : 2 ≤ t) :
    ENNReal.ofReal (1 / firstLiMass) * ENNReal.ofReal (1 / (t * Real.log t ^ s)) ≤
      ENNReal.ofReal ((2 / firstLiMass) * (1 / (t ^ 2 + 1 / 4))) *
        ENNReal.ofReal (t / Real.log t ^ s) ∧
    ENNReal.ofReal ((2 / firstLiMass) * (1 / (t ^ 2 + 1 / 4))) *
        ENNReal.ofReal (t / Real.log t ^ s) ≤
      ENNReal.ofReal (2 / firstLiMass) * ENNReal.ofReal (1 / (t * Real.log t ^ s)) := by
  have ht0 : 0 < t := by linarith
  have hlog : 0 < Real.log t ^ s := Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _
  have hm := firstLiMass_pos
  have hquad : 0 < t ^ 2 + 1 / 4 := by positivity
  have h₁ : (1 / firstLiMass) * (1 / (t * Real.log t ^ s)) ≤
      ((2 / firstLiMass) * (1 / (t ^ 2 + 1 / 4))) * (t / Real.log t ^ s) := by
    have h := sq_nonneg (t - 2)
    have hlow : (1 / t) ≤ (2 * t) / (t ^ 2 + 1 / 4) := by
      apply (div_le_div_iff₀ ht0 hquad).mpr
      nlinarith
    calc
      _ = (1 / (firstLiMass * Real.log t ^ s)) * (1 / t) := by
        field_simp
      _ ≤ (1 / (firstLiMass * Real.log t ^ s)) * ((2 * t) / (t ^ 2 + 1 / 4)) :=
        mul_le_mul_of_nonneg_left hlow (by positivity)
      _ = _ := by field_simp
  have h₂ : ((2 / firstLiMass) * (1 / (t ^ 2 + 1 / 4))) * (t / Real.log t ^ s) ≤
      (2 / firstLiMass) * (1 / (t * Real.log t ^ s)) := by
    have hu : t / (t ^ 2 + 1 / 4) ≤ 1 / t := by
      apply (div_le_div_iff₀ hquad ht0).mpr
      nlinarith
    calc
      _ = (2 / (firstLiMass * Real.log t ^ s)) * (t / (t ^ 2 + 1 / 4)) := by
        field_simp
      _ ≤ (2 / (firstLiMass * Real.log t ^ s)) * (1 / t) :=
        mul_le_mul_of_nonneg_left hu (by positivity)
      _ = _ := by field_simp
  constructor
  · rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / firstLiMass),
      ← ENNReal.ofReal_mul (by positivity :
        0 ≤ (2 / firstLiMass) * (1 / (t ^ 2 + 1 / 4)))]
    exact ENNReal.ofReal_le_ofReal h₁
  · rw [← ENNReal.ofReal_mul (by positivity :
      0 ≤ (2 / firstLiMass) * (1 / (t ^ 2 + 1 / 4))),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 / firstLiMass)]
    exact ENNReal.ofReal_le_ofReal h₂

/-- The corrected spectrum weights the positive ordinate counting measure. -/
def referenceLaw : Measure ℝ :=
  ((zeroCountingMeasure zetaZeroData).restrict (Ioi 0)).withDensity
    (fun t => ENNReal.ofReal ((2 / firstLiMass) * (1 / (t ^ 2 + 1 / 4))))

private theorem positiveOrdinateLaw_tail_compare (s : ℝ)
    {G : ℝ} (hG : 2 ≤ G) :
    let ν := (zeroCountingMeasure zetaZeroData).restrict (Ioi 0)
    let I := ∫⁻ t in Ioi G, ENNReal.ofReal (1 / (t * Real.log t ^ s)) ∂ν
    let T := ∫⁻ t in Ioi G, ENNReal.ofReal (t / Real.log t ^ s) ∂referenceLaw
    ENNReal.ofReal (1 / firstLiMass) * I ≤ T ∧
      T ≤ ENNReal.ofReal (2 / firstLiMass) * I := by
  dsimp only
  let ν := (zeroCountingMeasure zetaZeroData).restrict (Ioi 0)
  let f (t : ℝ) := ENNReal.ofReal ((2 / firstLiMass) * (1 / (t ^ 2 + 1 / 4)))
  let g (t : ℝ) := ENNReal.ofReal (t / Real.log t ^ s)
  let k (t : ℝ) := ENNReal.ofReal (1 / (t * Real.log t ^ s))
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hg : Measurable g := by dsimp [g]; fun_prop
  have hk : Measurable k := by dsimp [k]; fun_prop
  have heq : ν.withDensity f = referenceLaw := rfl
  change ENNReal.ofReal (1 / firstLiMass) * (∫⁻ t in Ioi G, k t ∂ν) ≤
      (∫⁻ t in Ioi G, g t ∂referenceLaw) ∧
    (∫⁻ t in Ioi G, g t ∂referenceLaw) ≤
      ENNReal.ofReal (2 / firstLiMass) * (∫⁻ t in Ioi G, k t ∂ν)
  rw [← heq, setLIntegral_withDensity_eq_setLIntegral_mul ν hf hg measurableSet_Ioi]
  constructor
  · rw [← lintegral_const_mul _ hk]
    exact setLIntegral_mono' measurableSet_Ioi
      (fun t ht => (density_readout_bounds s t (hG.trans (mem_Ioi.mp ht).le)).1)
  · rw [← lintegral_const_mul _ hk]
    exact setLIntegral_mono' measurableSet_Ioi
      (fun t ht => (density_readout_bounds s t (hG.trans (mem_Ioi.mp ht).le)).2)

open D5.S3.Weil.ZetaTail.DyadicLogMoment

/-- The corrected reference is a probability. Above a fixed cutoff its logarithmic
readout has the stated two-sided bounds or an infinite first moment. -/
theorem referenceLaw_logMomentTail :
    (RiemannHypothesis → IsProbabilityMeasure referenceLaw) ∧
    ∃ G : ℝ, 2 ≤ G ∧ ∀ g : ℝ, G ≤ g → ∀ s : ℝ, 0 ≤ s →
      let tail := ∫⁻ t in Ioi g, ENNReal.ofReal (t / Real.log t ^ s) ∂referenceLaw
      (2 < s →
        let bound := Real.log g ^ (2 - s) / ((s - 2) * Real.log 2)
        ENNReal.ofReal (1 / firstLiMass) *
            ENNReal.ofReal (((1 / (4 * Real.pi)) / 2 ^ (s + 1)) * bound) ≤ tail ∧
          tail ≤ ENNReal.ofReal (2 / firstLiMass) *
            ENNReal.ofReal ((1 / Real.pi) * (Real.log g ^ (1 - s) + bound))) ∧
      (s ≤ 2 → tail = ∞) := by
  refine ⟨?_, ?_⟩
  · intro hRH
    have hreference : referenceLaw = spectrumOrdinateLaw hRH := positiveOrdinateLaw_density hRH
    rw [hreference]
    exact spectrumOrdinateLaw_probability hRH
  obtain ⟨G, hG, hcount⟩ := actual_dyadic_count_bound
  refine ⟨G, hG, ?_⟩
  intro g hg s hs
  dsimp only
  let ν := (zeroCountingMeasure zetaZeroData).restrict (Ioi 0)
  have heach (j : ℕ) :
      let x := g * 2 ^ j
      ENNReal.ofReal ((1 / (4 * Real.pi)) * (x * Real.log x)) ≤ ν (Ioc x (2 * x)) ∧
      ν (Ioc x (2 * x)) ≤ ENNReal.ofReal ((1 / Real.pi) * (x * Real.log x)) := by
    let x := g * 2 ^ j
    change ENNReal.ofReal ((1 / (4 * Real.pi)) * (x * Real.log x)) ≤ ν (Ioc x (2 * x)) ∧
      ν (Ioc x (2 * x)) ≤ ENNReal.ofReal ((1 / Real.pi) * (x * Real.log x))
    have hg0 : 0 ≤ g := by linarith [hG.trans hg]
    have hgx : g ≤ x := by
      simpa only [x, mul_one] using mul_le_mul_of_nonneg_left
        (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := j)) hg0
    rw [positive_count_on_window zetaZeroData (hg0.trans hgx)]
    rw [← ENNReal.ofReal_natCast]
    exact ⟨ENNReal.ofReal_le_ofReal (hcount x (hg.trans hgx)).1,
      ENNReal.ofReal_le_ofReal (hcount x (hg.trans hgx)).2⟩
  have htail := logMomentTail_of_dyadic_count ν hs (hG.trans hg)
    (by positivity : 0 < 1 / (4 * Real.pi)) heach
  have hcomp := positiveOrdinateLaw_tail_compare s (hG.trans hg)
  constructor
  · intro hs'
    have h := htail.1 hs'
    dsimp only at h hcomp
    constructor
    · refine le_trans ?_ hcomp.1
      gcongr
      exact h.1
    · refine le_trans hcomp.2 ?_
      gcongr
      exact h.2
  · intro hs'
    have hinf := htail.2 hs'
    dsimp only at hcomp hinf
    have h := hcomp.1
    change ENNReal.ofReal (1 / firstLiMass) *
      (∫⁻ t in Ioi g, ENNReal.ofReal (1 / (t * Real.log t ^ s)) ∂ν) ≤ _ at h
    rw [hinf, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (one_div_pos.mpr firstLiMass_pos)).ne'] at h
    exact top_le_iff.mp h


/-! ## Two-term asymptotic for a strict cutoff -/

open Filter
open scoped Topology Interval

private theorem finite_measure_partial_summation
    {G V : ℝ} (hGV : G ≤ V) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hm : ∀ᵐ u ∂μ, u ∈ Ioc G V) {f d : ℝ → ℝ}
    (hf : Measurable f) (hd : Measurable d)
    (hDer : ∀ t ∈ Icc G V, HasDerivAt f (d t) t)
    (hCont : ContinuousOn d (Icc G V)) :
    (∫ u, f u ∂μ) = μ.real univ * f V -
      ∫ t in G..V, μ.real (Iic t) * d t := by
  have hfc : ContinuousOn f (Icc G V) := fun t ht => (hDer t ht).continuousAt.continuousWithinAt
  obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn hfc
  have hfInt : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable A
    (hm.mono fun _ hu => hA _ (Ioc_subset_Icc_self hu))
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hCont
  let kernel (t u : ℝ) := if u ≤ t then d t else 0
  let ν := volume.restrict (Ioc G V)
  have hMeas : Measurable (Function.uncurry kernel) := by
    exact Measurable.ite (measurableSet_le measurable_snd measurable_fst)
      (hd.comp measurable_fst) measurable_const
  have hν : IsFiniteMeasure ν := inferInstance
  have hProd : ∀ᵐ p ∂ν.prod μ, p.1 ∈ Ioc G V := by
    apply (Measure.ae_prod_iff_ae_ae (by
      exact measurable_fst measurableSet_Ioc)).2
    exact (ae_restrict_mem measurableSet_Ioc).mono fun _ ht => ae_of_all _ fun _ => ht
  have hBound : ∀ᵐ p ∂ν.prod μ, ‖Function.uncurry kernel p‖ ≤ max B 0 := by
    filter_upwards [hProd] with p hp
    dsimp [Function.uncurry, kernel]
    split_ifs
    · exact (hB p.1 (Ioc_subset_Icc_self hp)).trans (le_max_left _ _)
    · simpa only [norm_zero, abs_zero] using le_max_right B 0
  have h := intervalIntegral_integral_swap (μ := μ) (f := kernel)
    (show Integrable (Function.uncurry kernel) ((volume.restrict (uIoc G V)).prod μ) by
      rw [uIoc_of_le hGV]
      exact Integrable.of_bound hMeas.aestronglyMeasurable (max B 0) hBound)
  have hRight (t : ℝ) : (∫ u, kernel t u ∂μ) = μ.real (Iic t) * d t := by
    change (∫ u, (Iic t).indicator (fun _ => d t) u ∂μ) = _
    rw [integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul]
  have hLeft : ∀ᵐ u ∂μ, (∫ t in G..V, kernel t u) = f V - f u := by
    filter_upwards [hm] with u hu
    rw [intervalIntegral.integral_of_le hGV]
    change (∫ t, (Ici u).indicator d t ∂ν) = _
    rw [integral_indicator measurableSet_Ici]
    change (∫ t, d t ∂((volume.restrict (Ioc G V)).restrict (Ici u))) = _
    rw [Measure.restrict_restrict measurableSet_Ici]
    have hset : Ici u ∩ Ioc G V = Icc u V := by
      have hsubset : Ici u ⊆ Ioi G := fun _ ht => hu.1.trans_le ht
      rw [← Ioi_inter_Iic, ← inter_assoc, inter_eq_left.mpr hsubset, Ici_inter_Iic]
    rw [hset, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hu.2]
    have hsub : Icc u V ⊆ Icc G V := Icc_subset_Icc_left hu.1.le
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t ht
      exact hDer t (hsub (by simpa only [uIcc_of_le hu.2] using ht))
    · exact (hCont.mono hsub).intervalIntegrable_of_Icc hu.2
  simp_rw [hRight] at h
  rw [integral_congr_ae hLeft, integral_sub (integrable_const _) hfInt,
    integral_const, smul_eq_mul] at h
  linarith only [h]

private theorem count_monotone : Monotone (fun t : ℝ => (Zeta23.Ncount 0 t : ℝ)) := by
  intro x y hxy
  change (Zeta23.Ncount 0 x : ℝ) ≤ (Zeta23.Ncount 0 y : ℝ)
  exact_mod_cast Zeta23.Ncount_mono le_rfl hxy

private theorem actual_count_partial_summation
    {G V : ℝ} (hG : 0 ≤ G) (hGV : G ≤ V)
    {f d : ℝ → ℝ} (hf : Measurable f) (hd : Measurable d)
    (hDer : ∀ t ∈ Icc G V, HasDerivAt f (d t) t)
    (hCont : ContinuousOn d (Icc G V)) :
    (∫ u in Ioc G V, f u ∂(zeroCountingMeasure zetaZeroData)) =
        (Zeta23.Ncount 0 V : ℝ) * f V - (Zeta23.Ncount 0 G : ℝ) * f G -
        ∫ t in G..V, (Zeta23.Ncount 0 t : ℝ) * d t := by
  let ν := zeroCountingMeasure zetaZeroData
  let μ := ν.restrict (Ioc G V)
  have hν (t : ℝ) : ν (Ioc G t) = (Zeta23.Ncount G t : ℝ≥0∞) :=
    count_on_window zetaZeroData G t
  have : IsFiniteMeasure μ := ⟨by
    change (ν.restrict (Ioc G V)) univ < ⊤
    rw [Measure.restrict_apply_univ, hν]
    simp⟩
  have hμ : ∀ᵐ u ∂μ, u ∈ Ioc G V := ae_restrict_mem measurableSet_Ioc
  have hcount (t : ℝ) (ht : G ≤ t) :
      ν.real (Ioc G t) = (Zeta23.Ncount 0 t : ℝ) - (Zeta23.Ncount 0 G : ℝ) := by
    have h := congrArg (fun n : ℕ => (n : ℝ))
      (Zeta23.Ncount_add (a := 0) (b := G) (c := t) hG ht)
    rw [Nat.cast_add] at h
    rw [measureReal_def, hν, ENNReal.toReal_natCast]
    linarith
  have hcum (t : ℝ) (ht : t ∈ Icc G V) :
      μ.real (Iic t) = (Zeta23.Ncount 0 t : ℝ) - (Zeta23.Ncount 0 G : ℝ) := by
    rw [measureReal_restrict_apply measurableSet_Iic, Iic_inter_Ioc_of_le ht.2,
      hcount t ht.1]
  have hFTC : (∫ t in G..V, d t) = f V - f G := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · rwa [uIcc_of_le hGV]
    · exact hCont.intervalIntegrable_of_Icc hGV
  have hi : IntervalIntegrable d volume G V := hCont.intervalIntegrable_of_Icc hGV
  have hNd : IntervalIntegrable (fun t : ℝ => (Zeta23.Ncount 0 t : ℝ) * d t) volume G V := by
    have hN : IntervalIntegrable (fun t : ℝ => (Zeta23.Ncount 0 t : ℝ)) volume G V :=
      count_monotone.intervalIntegrable
    apply hN.mul_continuousOn
    simpa only [uIcc_of_le hGV] using hCont
  have h := finite_measure_partial_summation hGV μ hμ hf hd hDer hCont
  rw [measureReal_restrict_apply_univ, hcount V hGV] at h
  rw [intervalIntegral.integral_congr (fun t ht => by
    rw [hcum t (by simpa only [uIcc_of_le hGV] using ht)])] at h
  simp_rw [sub_mul] at h
  rw [intervalIntegral.integral_sub hNd (hi.const_mul _), intervalIntegral.integral_const_mul,
    hFTC] at h
  change (∫ u, f u ∂μ) = _
  linarith only [h]

private def tailKernel (s t : ℝ) : ℝ := Real.log t ^ (-s) / t

private def tailDeriv (s t : ℝ) : ℝ :=
  -(1 + s / Real.log t) * Real.log t ^ (-s) / t ^ 2

private theorem tailKernel_hasDeriv (s : ℝ) {t : ℝ} (ht : 1 < t) :
    HasDerivAt (tailKernel s) (tailDeriv s t) t := by
  have ht0 : 0 < t := by linarith
  have hlog := Real.log_pos ht
  have hlogDeriv := Real.hasDerivAt_log ht0.ne'
  have h := (hlogDeriv.rpow_const (Or.inl hlog.ne') :
    HasDerivAt (fun r => Real.log r ^ (-s))
      (t⁻¹ * (-s) * Real.log t ^ (-s - 1)) t).div (hasDerivAt_id t) ht0.ne'
  unfold tailKernel tailDeriv
  convert h using 1 <;> try rfl
  rw [Real.rpow_sub hlog, Real.rpow_one]
  simp only [id_eq]
  field_simp [ht0.ne', hlog.ne']
  ring

private theorem tailDeriv_continuousOn (s : ℝ) :
    ContinuousOn (tailDeriv s) (Ioi 1) := by
  have hlog : ContinuousOn Real.log (Ioi 1) :=
    fun t ht => (Real.continuousAt_log (by linarith [show 1 < t from ht])).continuousWithinAt
  have hinv : ContinuousOn (fun t => s / Real.log t) (Ioi 1) :=
    continuousOn_const.div hlog (fun _ ht => (Real.log_pos ht).ne')
  exact ((continuousOn_const.add hinv).neg.mul
    (hlog.rpow_const (fun _ ht => Or.inl (Real.log_pos ht).ne'))).div
      (continuous_id.pow 2).continuousOn
      (fun t ht => pow_ne_zero _ (by linarith [show 1 < t from ht]))

private theorem log_one_le {t : ℝ} (ht : Real.exp 1 ≤ t) : 1 ≤ Real.log t := by
  simpa using Real.log_le_log (Real.exp_pos 1) ht

private theorem exp_one_gt_one : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one

private theorem tailDeriv_residual_bound {s G t D E : ℝ} (hs : 2 < s)
    (hG : Real.exp 1 ≤ G) (hGt : G ≤ t) (hD : 0 ≤ D)
    (hE : |E| ≤ D * Real.log t ^ 2) :
    |E * tailDeriv s t| ≤ D * (1 + s) * Real.log G ^ (2 - s) * t ^ (-2 : ℝ) := by
  have hG1 := exp_one_gt_one.trans_le hG
  have ht0 : 0 < t := by linarith
  have hG0 : 0 < G := by linarith
  have hlog := log_one_le (hG.trans hGt)
  have hlpos : 0 < Real.log t := by linarith
  have hs0 : 0 ≤ s := by linarith
  have hterm : 0 ≤ 1 + s / Real.log t := by positivity
  have hratio : s / Real.log t ≤ s := by
    rw [div_le_iff₀ hlpos]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hlog hs0
  have hpow : Real.log t ^ (2 - s) ≤ Real.log G ^ (2 - s) :=
    Real.rpow_le_rpow_of_nonpos (Real.log_pos hG1) (Real.log_le_log hG0 hGt) (by linarith)
  rw [abs_mul, tailDeriv, abs_div, abs_mul, abs_neg, abs_of_nonneg hterm,
    abs_of_nonneg (by positivity : 0 ≤ Real.log t ^ (-s)), abs_of_nonneg (sq_nonneg t),
    Real.rpow_neg ht0.le, Real.rpow_two]
  calc
    _ ≤ (D * Real.log t ^ 2) * ((1 + s) * Real.log t ^ (-s) / t ^ 2) := by
      gcongr
    _ = D * (1 + s) * Real.log t ^ (2 - s) * (t ^ 2)⁻¹ := by
      rw [show 2 - s = 2 + -s by ring, Real.rpow_add hlpos, Real.rpow_two]
      ring
    _ ≤ _ := by gcongr

private theorem tailKernel_residual_bound {s G t D E : ℝ} (hs : 2 < s)
    (hG : Real.exp 1 ≤ G) (hGt : G ≤ t) (hD : 0 ≤ D)
    (hE : |E| ≤ D * Real.log t ^ 2) :
    |E * tailKernel s t| ≤ D * Real.log G ^ (2 - s) / t := by
  have hG1 := exp_one_gt_one.trans_le hG
  have ht0 : 0 < t := by linarith
  have hG0 : 0 < G := by linarith
  have hlpos : 0 < Real.log t := Real.log_pos (hG1.trans_le hGt)
  have hpow : Real.log t ^ (2 - s) ≤ Real.log G ^ (2 - s) :=
    Real.rpow_le_rpow_of_nonpos (Real.log_pos hG1) (Real.log_le_log hG0 hGt) (by linarith)
  rw [abs_mul, tailKernel, abs_of_nonneg (by positivity : 0 ≤ Real.log t ^ (-s) / t)]
  calc
    _ ≤ D * Real.log t ^ 2 * (Real.log t ^ (-s) / t) :=
      mul_le_mul_of_nonneg_right hE (by positivity)
    _ = D * Real.log t ^ (2 - s) / t := by
      rw [show 2 - s = 2 + -s by ring, Real.rpow_add hlpos, Real.rpow_two]
      ring
    _ ≤ _ := by gcongr

private theorem log_power_kernel_integral {s G : ℝ} (hs : 1 < s) (hG : 1 < G) :
    IntegrableOn (fun t : ℝ => 1 / (t * Real.log t ^ s)) (Ioi G) ∧
    (∫ t in Ioi G, 1 / (t * Real.log t ^ s)) =
      Real.log G ^ (1 - s) / (s - 1) := by
  let primitive := fun t : ℝ => Real.log t ^ (1 - s) / (1 - s)
  have hs₀ : 1 - s ≠ 0 := by linarith
  have hlim : Tendsto primitive atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (show 0 < s - 1 by linarith)).comp
      Real.tendsto_log_atTop
    have h' := h.div_const (1-s)
    simpa [primitive, Function.comp_def, show -(s-1) = 1-s by ring] using h'
  have hder (t : ℝ) (ht : G ≤ t) :
      HasDerivAt primitive (1 / (t * Real.log t ^ s)) t := by
    have ht₁ : 1 < t := hG.trans_le ht
    have ht₀ : 0 < t := by linarith
    have hl := Real.log_pos ht₁
    have h := ((Real.hasDerivAt_log ht₀.ne').rpow_const (Or.inl hl.ne' :
      Real.log t ≠ 0 ∨ 1 ≤ 1 - s)).div_const (1-s)
    convert h using 1
    rw [show 1 - s - 1 = -s by ring, Real.rpow_neg hl.le]
    field_simp [ht₀.ne', hs₀, (Real.rpow_pos_of_pos hl s).ne']
  have hn (t : ℝ) (ht : G ≤ t) : 0 ≤ 1 / (t * Real.log t ^ s) := by
    have hl := Real.log_pos (hG.trans_le ht)
    have ht₀ : 0 < t := by linarith
    positivity
  have hi := integrableOn_Ioi_deriv_of_nonneg' hder (fun t ht => hn t ht.le) hlim
  refine ⟨hi, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hder hi hlim]
  dsimp [primitive]
  field_simp [hs₀, (show s - 1 ≠ 0 by linarith)]
  ring

private def smoothCount (t : ℝ) : ℝ :=
  1 / (2 * Real.pi) * t * (Real.log t - Real.log (2 * Real.pi) - 1)

private def smoothDensity (t : ℝ) : ℝ :=
  1 / (2 * Real.pi) * (Real.log t - Real.log (2 * Real.pi))

private def ordinateResidual (t : ℝ) : ℝ := (Zeta23.Ncount 0 t : ℝ) - smoothCount t

private theorem smoothCount_hasDeriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt smoothCount (smoothDensity t) t := by
  have hlog := ((Real.hasDerivAt_log ht.ne').sub_const (Real.log (2 * Real.pi))).sub_const 1
  have h := ((hasDerivAt_id t).const_mul (1 / (2 * Real.pi))).mul hlog
  unfold smoothCount smoothDensity
  convert h using 1 <;> try rfl
  simp only [id_eq, mul_one, mul_assoc, mul_inv_cancel₀ ht.ne']
  ring

private theorem smoothCount_continuousOn : ContinuousOn smoothCount (Ioi 0) :=
  fun _ ht => (smoothCount_hasDeriv ht).continuousAt.continuousWithinAt

private theorem smoothDensity_continuousOn : ContinuousOn smoothDensity (Ioi 0) := by
  have hl : ContinuousOn Real.log (Ioi 0) :=
    fun _ ht => (Real.continuousAt_log (mem_Ioi.mp ht).ne').continuousWithinAt
  exact continuousOn_const.mul (hl.sub continuousOn_const)

private theorem ordinateResidual_measurable : Measurable ordinateResidual := by
  have hA : Measurable smoothCount := by unfold smoothCount; fun_prop
  exact count_monotone.measurable.sub hA

private theorem ordinateResidual_bound :
    ∃ U D : ℝ, 1 < U ∧ 0 ≤ D ∧ ∀ t, U ≤ t → |ordinateResidual t| ≤ D * Real.log t ^ 2 := by
  obtain ⟨U, D, hU, hD, hE⟩ := ZeroData.CumulativeRvmError.cumulative_rvm_error
  refine ⟨U, D, hU, hD, fun t ht => ?_⟩
  have ht0 : 0 < t := by linarith
  simpa only [ordinateResidual, smoothCount, Real.log_div ht0.ne' (by positivity :
    (2 * Real.pi) ≠ 0)] using hE t ht

private theorem finite_window_residual (s : ℝ) {G V : ℝ}
    (hG : 1 < G) (hGV : G ≤ V) :
    (∫ t in Ioc G V, tailKernel s t ∂zeroCountingMeasure zetaZeroData) -
      (∫ t in G..V, smoothDensity t * tailKernel s t) =
    ordinateResidual V * tailKernel s V - ordinateResidual G * tailKernel s G -
      ∫ t in G..V, ordinateResidual t * tailDeriv s t := by
  have hG0 : 0 < G := by linarith
  have hmem : [[G, V]] ⊆ Ioi 1 := by
    rw [uIcc_of_le hGV]
    exact fun _ ht => hG.trans_le ht.1
  have hmem0 : [[G, V]] ⊆ Ioi 0 :=
    hmem.trans (Ioi_subset_Ioi (by norm_num))
  have hf : Measurable (tailKernel s) := by unfold tailKernel; fun_prop
  have hd : Measurable (tailDeriv s) := by unfold tailDeriv; fun_prop
  have hcont := (tailDeriv_continuousOn s).mono hmem
  have hcont' : ContinuousOn (tailDeriv s) (Icc G V) := by
    rwa [uIcc_of_le hGV] at hcont
  have hcount := actual_count_partial_summation hG0.le hGV hf hd
    (fun t ht => tailKernel_hasDeriv s (hG.trans_le ht.1)) hcont'
  have hA := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := smoothCount) (v := tailKernel s)
    (smoothCount_continuousOn.mono hmem0)
    (fun t ht => (tailKernel_hasDeriv s (hmem ht)).continuousAt.continuousWithinAt)
    (fun t ht => smoothCount_hasDeriv (hmem0 (Ioo_subset_Icc_self ht)))
    (fun t ht => tailKernel_hasDeriv s (hmem (Ioo_subset_Icc_self ht)))
    ((smoothDensity_continuousOn.mono hmem0).intervalIntegrable)
    (hcont.intervalIntegrable)
  have hNi := count_monotone.intervalIntegrable (μ := volume) (a := G) (b := V)
  have hNd := hNi.mul_continuousOn (μ := volume) hcont
  have hAd := ((smoothCount_continuousOn.mono hmem0).mul hcont).intervalIntegrable
    (μ := volume)
  have hsub : (∫ t in G..V, ordinateResidual t * tailDeriv s t) =
      (∫ t in G..V, (Zeta23.Ncount 0 t : ℝ) * tailDeriv s t) -
      (∫ t in G..V, smoothCount t * tailDeriv s t) := by
    calc
      _ = ∫ t in G..V, (Zeta23.Ncount 0 t : ℝ) * tailDeriv s t -
          smoothCount t * tailDeriv s t :=
        intervalIntegral.integral_congr (fun _ _ => sub_mul _ _ _)
      _ = _ := intervalIntegral.integral_sub hNd
        (show IntervalIntegrable (fun t => smoothCount t * tailDeriv s t) volume G V from hAd)
  rw [hsub]
  simp only [ordinateResidual, sub_mul]
  linarith only [hcount, hA]

private theorem tailKernel_eq_inv {s t : ℝ} (ht : 1 < t) :
    tailKernel s t = 1 / (t * Real.log t ^ s) := by
  unfold tailKernel
  rw [Real.rpow_neg (Real.log_pos ht).le]
  simp only [div_eq_mul_inv, mul_inv, one_mul, mul_comm]

private theorem count_tail_integrable {s G : ℝ} (hG : 2 ≤ G)
    (htail : (∫⁻ t in Ioi G, ENNReal.ofReal (t / Real.log t ^ s) ∂referenceLaw) < ⊤) :
    IntegrableOn (tailKernel s) (Ioi G) (zeroCountingMeasure zetaZeroData) := by
  let ν := zeroCountingMeasure zetaZeroData
  have hG1 : 1 < G := by linarith
  have hmeas : Measurable (tailKernel s) := by unfold tailKernel; fun_prop
  have hae : ∀ᵐ t ∂ν.restrict (Ioi G), 0 ≤ tailKernel s t := by
    filter_upwards [ae_restrict_mem (μ := ν) measurableSet_Ioi] with t ht
    have ht1 := hG1.trans ht
    exact div_nonneg (Real.rpow_nonneg (Real.log_nonneg ht1.le) _) (zero_le_one.trans ht1.le)
  have hsupp : Ioi G ∩ Ioi 0 = Ioi G :=
    inter_eq_left.mpr (Ioi_subset_Ioi (by linarith))
  have hcompare := (positiveOrdinateLaw_tail_compare s hG).1
  rw [Measure.restrict_restrict measurableSet_Ioi, hsupp] at hcompare
  have hcongr : (∫⁻ t in Ioi G, ENNReal.ofReal (1 / (t * Real.log t ^ s)) ∂ν) =
      ∫⁻ t in Ioi G, ENNReal.ofReal (tailKernel s t) ∂ν := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := ν) measurableSet_Ioi] with t ht
    rw [tailKernel_eq_inv (hG1.trans ht)]
  rw [hcongr] at hcompare
  apply (lintegral_ofReal_ne_top_iff_integrable hmeas.aestronglyMeasurable hae).mp
  intro htop
  rw [htop, ENNReal.mul_top
    (ENNReal.ofReal_pos.mpr (one_div_pos.mpr firstLiMass_pos)).ne'] at hcompare
  exact htail.ne (top_le_iff.mp hcompare)

private theorem smooth_tail_integral {s G : ℝ} (hs : 2 < s) (hG : 1 < G) :
    IntegrableOn (fun t => smoothDensity t * tailKernel s t) (Ioi G) ∧
    (∫ t in Ioi G, smoothDensity t * tailKernel s t) =
      (1 / (2 * Real.pi)) * (Real.log G ^ (2 - s) / (s - 2) -
        Real.log (2 * Real.pi) * (Real.log G ^ (1 - s) / (s - 1))) := by
  obtain ⟨hi1, hI1⟩ := log_power_kernel_integral (s := s - 1) (by linarith) hG
  obtain ⟨hi2, hI2⟩ := log_power_kernel_integral (s := s) (by linarith) hG
  let a (t : ℝ) := 1 / (t * Real.log t ^ (s - 1))
  let b (t : ℝ) := 1 / (t * Real.log t ^ s)
  let c := 1 / (2 * Real.pi)
  let L := Real.log (2 * Real.pi)
  have heq (t : ℝ) (ht : t ∈ Ioi G) :
      smoothDensity t * tailKernel s t = c * (a t - L * b t) := by
    have ht1 := hG.trans ht
    have ht0 : 0 < t := by linarith
    have hl := Real.log_pos ht1
    rw [tailKernel_eq_inv ht1, smoothDensity]
    dsimp [c, L, a, b]
    rw [Real.rpow_sub hl, Real.rpow_one]
    field_simp [ht0.ne', hl.ne', (Real.rpow_pos_of_pos hl s).ne']
  have hI : IntegrableOn (fun t => c * (a t - L * b t)) (Ioi G) :=
    ((hi1.sub (hi2.const_mul L)).const_mul c)
  refine ⟨hI.congr_fun (fun t ht => (heq t ht).symm) measurableSet_Ioi, ?_⟩
  have hai : Integrable a (volume.restrict (Ioi G)) := hi1
  have hbi : Integrable (fun t => L * b t) (volume.restrict (Ioi G)) := hi2.const_mul L
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
    integral_sub hai hbi, integral_const_mul]
  change c * ((∫ t in Ioi G, a t) - L * ∫ t in Ioi G, b t) = _
  rw [show (∫ t in Ioi G, a t) = _ from hI1,
    show (∫ t in Ioi G, b t) = _ from hI2]
  rw [show 1 - (s - 1) = 2 - s by ring, show s - 1 - 1 = s - 2 by ring]

private theorem count_tail_error {s G D : ℝ}
    (hs : 2 < s) (hG : Real.exp 1 ≤ G) (hD : 0 ≤ D)
    (hE : ∀ t, G ≤ t → |ordinateResidual t| ≤ D * Real.log t ^ 2)
    (hcount : IntegrableOn (tailKernel s) (Ioi G) (zeroCountingMeasure zetaZeroData)) :
    |(∫ t in Ioi G, tailKernel s t ∂zeroCountingMeasure zetaZeroData) -
      (∫ t in Ioi G, smoothDensity t * tailKernel s t)| ≤
        D * (2 + s) * (Real.log G ^ (2 - s) / G) := by
  have hG1 : 1 < G := exp_one_gt_one.trans_le hG
  have hG0 : 0 < G := by linarith
  have hd : Measurable (tailDeriv s) := by unfold tailDeriv; fun_prop
  let B := D * (1 + s) * Real.log G ^ (2 - s)
  have hBa (t : ℝ) (ht : t ∈ Ioi G) :
      |ordinateResidual t * tailDeriv s t| ≤ B * t ^ (-2 : ℝ) :=
    tailDeriv_residual_bound hs hG ht.le hD (hE t ht.le)
  have hBi : IntegrableOn (fun t : ℝ => B * t ^ (-2 : ℝ)) (Ioi G) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hG0).const_mul B
  have hEi : IntegrableOn (fun t => ordinateResidual t * tailDeriv s t) (Ioi G) := by
    apply hBi.mono'
    · exact (ordinateResidual_measurable.mul hd).aestronglyMeasurable
    · exact (ae_restrict_mem measurableSet_Ioi).mono (fun t ht => hBa t ht)
  have hEint : |∫ t in Ioi G, ordinateResidual t * tailDeriv s t| ≤ B / G := by
    apply abs_integral_le_integral_abs.trans
    have bound := integral_mono_ae hEi.abs hBi
      ((ae_restrict_mem measurableSet_Ioi).mono (fun t ht => hBa t ht))
    apply bound.trans_eq
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hG0]
    norm_num
    rw [Real.rpow_neg_one, div_eq_mul_inv]
  have hV : Tendsto (fun t => ordinateResidual t * tailKernel s t) atTop (𝓝 0) := by
    have hzero := (tendsto_inv_atTop_zero.const_mul (D * Real.log G ^ (2 - s)))
    rw [mul_zero] at hzero
    apply squeeze_zero_norm' _ hzero
    filter_upwards [eventually_ge_atTop G] with t ht
    simpa only [div_eq_mul_inv, Real.norm_eq_abs] using
      tailKernel_residual_bound hs hG ht hD (hE t ht)
  have hsmooth := (smooth_tail_integral hs hG1).1
  have hleft := (intervalIntegral_tendsto_integral_Ioi G hcount tendsto_id).sub
    (intervalIntegral_tendsto_integral_Ioi G hsmooth tendsto_id)
  have hright := (hV.sub_const (ordinateResidual G * tailKernel s G)).sub
    (intervalIntegral_tendsto_integral_Ioi G hEi tendsto_id)
  have hlim := tendsto_nhds_unique hleft (hright.congr' (by
    filter_upwards [eventually_ge_atTop G] with V hGV
    simpa only [id_eq, intervalIntegral.integral_of_le hGV] using
      (finite_window_residual s hG1 hGV).symm))
  rw [hlim, zero_sub]
  apply (abs_sub _ _).trans
  rw [abs_neg]
  have hb := tailKernel_residual_bound hs hG le_rfl hD (hE G le_rfl)
  calc
    _ ≤ D * Real.log G ^ (2 - s) / G + B / G := add_le_add hb hEint
    _ = _ := by dsimp [B]; ring

private def correctedKernel (s t : ℝ) : ℝ :=
  t / (t ^ 2 + 1 / 4) / Real.log t ^ s

private theorem reference_tail_eq_count {s G : ℝ} (hG : 0 ≤ G) :
    (∫ t in Ioi G, t / Real.log t ^ s ∂referenceLaw) =
      (2 / firstLiMass) * ∫ t in Ioi G, correctedKernel s t ∂zeroCountingMeasure zetaZeroData := by
  let density (t : ℝ) := ENNReal.ofReal ((2 / firstLiMass) * (1 / (t ^ 2 + 1 / 4)))
  let ν := zeroCountingMeasure zetaZeroData
  let μ := ν.restrict (Ioi 0)
  have hmeas : Measurable density := by dsimp [density]; fun_prop
  change (∫ t in Ioi G, t / Real.log t ^ s ∂μ.withDensity density) = _
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hmeas.aemeasurable
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _ measurableSet_Ioi]
  have hsub : Ioi G ∩ Ioi 0 = Ioi G :=
    inter_eq_left.mpr (Ioi_subset_Ioi hG)
  change (∫ t, (density t).toReal * (t / Real.log t ^ s) ∂(μ.restrict (Ioi G))) = _
  rw [show μ = ν.restrict (Ioi 0) from rfl, Measure.restrict_restrict measurableSet_Ioi,
    hsub, ← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun t => by
    dsimp [density]
    have hmass := firstLiMass_pos
    rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ (2 / firstLiMass) *
      (1 / (t ^ 2 + 1 / 4)))]
    unfold correctedKernel
    ring

private theorem correctedKernel_sub_tailKernel {s G t : ℝ}
    (hG : 1 < G) (ht : t ∈ Ioi G) :
    |correctedKernel s t - tailKernel s t| ≤
      (1 / (4 * G ^ 2)) * tailKernel s t := by
  have ht1 : 1 < t := hG.trans ht
  have ht0 : 0 < t := zero_lt_one.trans ht1
  have hG0 : 0 < G := zero_lt_one.trans hG
  have hq : 0 < Real.log t ^ s := Real.rpow_pos_of_pos (Real.log_pos ht1) _
  have hden : 0 < t ^ 2 + (1 : ℝ) / 4 := by positivity
  have hfactor : 0 < 4 * t ^ 2 + (1 : ℝ) := by positivity
  have hK : 0 ≤ tailKernel s t := by rw [tailKernel_eq_inv ht1]; positivity
  have hdif : correctedKernel s t - tailKernel s t =
      -(1 / (4 * t ^ 2 + 1) * tailKernel s t) := by
    rw [tailKernel_eq_inv ht1, correctedKernel]
    field_simp [ht0.ne', hq.ne', hden.ne', hfactor.ne']
    ring
  rw [hdif, abs_neg, abs_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_right _ hK
  apply one_div_le_one_div_of_le (by positivity)
  have hp := pow_le_pow_left₀ hG0.le ht.le 2
  linarith

private theorem corrected_tail_error {s G : ℝ} (hG : 1 < G)
    (hI : IntegrableOn (tailKernel s) (Ioi G) (zeroCountingMeasure zetaZeroData)) :
    |(∫ t in Ioi G, correctedKernel s t ∂zeroCountingMeasure zetaZeroData) -
      (∫ t in Ioi G, tailKernel s t ∂zeroCountingMeasure zetaZeroData)| ≤
        (1 / (4 * G ^ 2)) * ∫ t in Ioi G, tailKernel s t ∂zeroCountingMeasure zetaZeroData := by
  let ν := zeroCountingMeasure zetaZeroData
  let μ := ν.restrict (Ioi G)
  let c := 1 / (4 * G ^ 2)
  have hf : Measurable (correctedKernel s) := by unfold correctedKernel; fun_prop
  have hg : Measurable (tailKernel s) := by unfold tailKernel; fun_prop
  have hbig : Integrable (fun t => c * tailKernel s t) μ := hI.const_mul _
  have hbound : ∀ᵐ t ∂μ, |correctedKernel s t - tailKernel s t| ≤ c * tailKernel s t :=
    (ae_restrict_mem measurableSet_Ioi).mono (fun _ ht => correctedKernel_sub_tailKernel hG ht)
  have hdiff : Integrable (fun t => correctedKernel s t - tailKernel s t) μ :=
    hbig.mono' (hf.sub hg).aestronglyMeasurable hbound
  have hcorrected : Integrable (correctedKernel s) μ := by
    apply (hdiff.add hI).congr
    exact ae_of_all _ fun t => sub_add_cancel _ _
  rw [← integral_sub hcorrected hI, ← integral_const_mul]
  exact abs_integral_le_integral_abs.trans (integral_mono_ae hdiff.abs hbig hbound)

private theorem smooth_tail_bound {s G : ℝ} (hs : 2 < s) (hG : Real.exp 1 ≤ G) :
    |∫ t in Ioi G, smoothDensity t * tailKernel s t| ≤
      (1 / (2 * Real.pi) * (1 / (s - 2) + |Real.log (2 * Real.pi)| / (s - 1))) *
        Real.log G ^ (2 - s) := by
  rw [(smooth_tail_integral hs (exp_one_gt_one.trans_le hG)).2, abs_mul,
    abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi))]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hlpos : 0 < Real.log G := by linarith [log_one_le hG]
  have hs1 : 0 < s - 1 := by linarith
  have hs2 : 0 < s - 2 := by linarith
  have hp : Real.log G ^ (1 - s) ≤ Real.log G ^ (2 - s) :=
    Real.rpow_le_rpow_of_exponent_le (log_one_le hG) (by linarith)
  calc
    _ ≤ |Real.log G ^ (2 - s) / (s - 2)| +
        |Real.log (2 * Real.pi) * (Real.log G ^ (1 - s) / (s - 1))| := abs_sub _ _
    _ ≤ Real.log G ^ (2 - s) / (s - 2) +
        |Real.log (2 * Real.pi)| * (Real.log G ^ (2 - s) / (s - 1)) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.log G ^ (2-s) / (s-2)),
        abs_of_nonneg (by positivity : 0 ≤ Real.log G ^ (1-s) / (s-1))]
      gcongr
    _ = _ := by ring

/-- The strict actual reference tail has the two logarithmic terms from the
cumulative zero density, with a remainder of order `(log G)^(2-s) / G`. -/
theorem referenceLaw_logMomentTail_twoTerms {s : ℝ} (hs : 2 < s) :
    ∃ G₀ C : ℝ, 1 < G₀ ∧ 0 ≤ C ∧ ∀ G, G₀ ≤ G →
      |(∫ t in Ioi G, t / Real.log t ^ s ∂referenceLaw) -
        (1 / (Real.pi * firstLiMass)) *
          (Real.log G ^ (2 - s) / (s - 2) -
            Real.log (2 * Real.pi) * (Real.log G ^ (1 - s) / (s - 1)))| ≤
        C * (Real.log G ^ (2 - s) / G) := by
  obtain ⟨U, D, hU, hD, hE⟩ := ordinateResidual_bound
  obtain ⟨A, hA, htail⟩ := referenceLaw_logMomentTail.2
  let G₀ := max (max A U) (Real.exp 1)
  let K := 1 / (2 * Real.pi) * (1 / (s - 2) + |Real.log (2 * Real.pi)| / (s - 1))
  let R := D * (2 + s)
  have hs0 : 0 ≤ s := by linarith
  have hs1 : 0 < s - 1 := by linarith
  have hs2 : 0 < s - 2 := by linarith
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hM := firstLiMass_pos
  have hG₀ : 1 < G₀ := exp_one_gt_one.trans_le (le_max_right _ _)
  refine ⟨G₀, (2 / firstLiMass) * (R + (R + K) / 4), hG₀, by positivity, ?_⟩
  intro G hG
  have hAG : A ≤ G := ((le_max_left A U).trans (le_max_left _ _)).trans hG
  have hUG : U ≤ G := ((le_max_right A U).trans (le_max_left _ _)).trans hG
  have hlogG : Real.exp 1 ≤ G := (le_max_right _ _).trans hG
  have hG1 := hG₀.trans_le hG
  have hG0 : 0 < G := by linarith
  have hl : 0 < Real.log G := Real.log_pos hG1
  have htail_fin : (∫⁻ t in Ioi G, ENNReal.ofReal (t / Real.log t ^ s) ∂referenceLaw) < ⊤ :=
    (((htail G hAG s hs0).1 hs).2).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have hI := count_tail_integrable (hA.trans hAG) htail_fin
  let I := ∫ t in Ioi G, tailKernel s t ∂zeroCountingMeasure zetaZeroData
  let J := ∫ t in Ioi G, correctedKernel s t ∂zeroCountingMeasure zetaZeroData
  let S := ∫ t in Ioi G, smoothDensity t * tailKernel s t
  let F := Real.log G ^ (2 - s)
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hIS : |I - S| ≤ R * (F / G) :=
    count_tail_error hs hlogG hD (fun t ht => hE t (hUG.trans ht)) hI
  have hIF : I ≤ (R + K) * F := by
    have hS : |S| ≤ K * F := smooth_tail_bound hs hlogG
    have hFG : F / G ≤ F := by
      rw [div_le_iff₀ hG0]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hG1.le hF
    calc
      I = (I - S) + S := by ring
      _ ≤ |I - S| + |S| := add_le_add (le_abs_self _) (le_abs_self _)
      _ ≤ R * F + K * F := add_le_add (hIS.trans
        (mul_le_mul_of_nonneg_left hFG hR)) hS
      _ = _ := by ring
  have hJI : |J - I| ≤ ((R + K) / 4) * (F / G) := by
    calc
      _ ≤ (1 / (4 * G ^ 2)) * I := corrected_tail_error hG1 hI
      _ ≤ (1 / (4 * G ^ 2)) * ((R + K) * F) :=
        mul_le_mul_of_nonneg_left hIF (by positivity)
      _ = ((R + K) / 4) * (F / G) / G := by field_simp [hG0.ne']
      _ ≤ _ := by
        rw [div_le_iff₀ hG0]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hG1.le
          (by positivity : 0 ≤ ((R + K) / 4) * (F / G))
  have hJS : |J - S| ≤ (R + (R + K) / 4) * (F / G) := by
    calc
      |J - S| = |(J - I) + (I - S)| := by rw [show J - I + (I - S) = J - S by ring]
      _ ≤ |J - I| + |I - S| := abs_add_le _ _
      _ ≤ ((R + K) / 4) * (F / G) + R * (F / G) := add_le_add hJI hIS
      _ = _ := by ring
  rw [reference_tail_eq_count hG0.le]
  have hscale : (2 / firstLiMass) * S =
      (1 / (Real.pi * firstLiMass)) *
        (Real.log G ^ (2 - s) / (s - 2) -
          Real.log (2 * Real.pi) * (Real.log G ^ (1 - s) / (s - 1))) := by
    dsimp only [S]
    rw [(smooth_tail_integral hs hG1).2]
    ring
  rw [← hscale, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 2 / firstLiMass),
    mul_assoc]
  exact mul_le_mul_of_nonneg_left hJS (by positivity)


open Filter
open scoped Topology

private theorem strict_tail_layer {ν ρ : Measure ℝ} [SFinite ν] [SFinite ρ]
    (G : ℝ) {k : ℝ → ℝ≥0∞} (hk : Measurable k) :
    (∫⁻ u in Ioi G, ∫⁻ t in Ici u, k t ∂ρ ∂ν) =
      ∫⁻ t, k t * ν (Ioc G t) ∂ρ := by
  let f := fun (u t : ℝ) => (Ici u).indicator k t
  have hf : Measurable (Function.uncurry f) := by
    change Measurable (fun p : ℝ × ℝ => if p.1 ≤ p.2 then k p.2 else 0)
    exact (hk.comp measurable_snd).ite
      (measurableSet_le measurable_fst measurable_snd) measurable_const
  calc
    (∫⁻ u in Ioi G, ∫⁻ t in Ici u, k t ∂ρ ∂ν) =
        ∫⁻ u in Ioi G, ∫⁻ t, f u t ∂ρ ∂ν := by
      apply lintegral_congr
      intro u
      exact (lintegral_indicator measurableSet_Ici k).symm
    _ = ∫⁻ t, ∫⁻ u in Ioi G, f u t ∂ν ∂ρ :=
      lintegral_lintegral_swap hf.aemeasurable
    _ = ∫⁻ t, k t * ν (Ioc G t) ∂ρ := by
      apply lintegral_congr
      intro t
      have heq : (fun u => f u t) = (Iic t).indicator (fun _ => k t) := by
        funext u
        rfl
      rw [heq, lintegral_indicator_const measurableSet_Iic,
        Measure.restrict_apply measurableSet_Iic, inter_comm]
      rfl

private theorem inverse_cube_integral {G : ℝ} (hG : 0 < G) :
    IntegrableOn (fun t : ℝ => 2 / t ^ 3) (Ioi G) ∧
      (∫ t in Ioi G, 2 / t ^ 3) = 1 / G ^ 2 := by
  have hpow : (-3 : ℝ) < -1 := by norm_num
  have hkernel (t : ℝ) (ht : t ∈ Ioi G) :
      2 / t ^ 3 = 2 * t ^ (-3 : ℝ) := by
    rw [show (-3 : ℝ) = -(3 : ℝ) by norm_num,
      Real.rpow_neg (hG.trans ht).le, Real.rpow_ofNat, div_eq_mul_inv]
  have hInt : IntegrableOn (fun t : ℝ => 2 * t ^ (-3 : ℝ)) (Ioi G) :=
    (integrableOn_Ioi_rpow_of_lt hpow hG).const_mul 2
  refine ⟨hInt.congr_fun (fun t ht => (hkernel t ht).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hkernel, integral_const_mul,
    integral_Ioi_rpow_of_lt hpow hG,
    show (-3 : ℝ) + 1 = -(2 : ℝ) by norm_num,
    Real.rpow_neg hG.le, Real.rpow_ofNat]
  ring

private theorem inverse_square_layer {G : ℝ} (hG : 0 < G) :
    (∫⁻ t in Ici G, ENNReal.ofReal (2 / t ^ 3)) = ENNReal.ofReal (1 / G ^ 2) := by
  obtain ⟨hI, hval⟩ := inverse_cube_integral hG
  rw [← restrict_Ioi_eq_restrict_Ici, ← ofReal_integral_eq_lintegral_ofReal hI]
  · rw [hval]
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := G))] with t ht
    have : 0 < t := hG.trans ht
    positivity

private theorem log_shift_integral {G b : ℝ} (hG : 0 < G)
    (hb : b ≤ Real.log G) :
    IntegrableOn (fun t : ℝ => 2 * (Real.log t - b) / t ^ 2) (Ioi G) ∧
      (∫ t in Ioi G, 2 * (Real.log t - b) / t ^ 2) =
        2 * (Real.log G - b + 1) / G := by
  let F := fun t : ℝ => -(2 * (Real.log t - b + 1) / t)
  have hF (t : ℝ) (ht : G ≤ t) :
      HasDerivAt F (2 * (Real.log t - b) / t ^ 2) t := by
    have ht0 := (hG.trans_le ht).ne'
    have hnum := (((Real.hasDerivAt_log ht0).sub_const b).add_const 1).const_mul 2
    convert ((hnum.div (hasDerivAt_id t) ht0).neg) using 1 <;> try rfl
    simp only [id_eq]
    field_simp [ht0]
    ring
  have hlog : Tendsto (fun t : ℝ => Real.log t / t) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hi : Tendsto (fun t : ℝ => 1 / t) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_inv_atTop_zero
  have hlim : Tendsto F atTop (𝓝 0) := by
    have h := ((hlog.add (hi.const_mul (1 - b))).const_mul (2 : ℝ)).neg
    have hEq : F = fun t => -(2 * (Real.log t / t + (1 - b) * (1 / t))) := by
      funext t
      dsimp [F]
      ring
    simpa [hEq] using h
  have hnonneg : ∀ t ∈ Ioi G, 0 ≤ 2 * (Real.log t - b) / t ^ 2 := by
    intro t ht
    have h := hb.trans (Real.log_le_log hG ht.le)
    positivity
  have hI := integrableOn_Ioi_deriv_of_nonneg' hF hnonneg hlim
  refine ⟨hI, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hF hI hlim]
  simp [F]

private theorem log_squared_integral {G : ℝ} (hG : 0 < G) :
    IntegrableOn (fun t : ℝ => 2 * Real.log t ^ 2 / t ^ 3) (Ioi G) ∧
      (∫ t in Ioi G, 2 * Real.log t ^ 2 / t ^ 3) =
        (Real.log G ^ 2 + Real.log G + 1 / 2) / G ^ 2 := by
  let F := fun t : ℝ => -((Real.log t ^ 2 + Real.log t + 1 / 2) / t ^ 2)
  have hF (t : ℝ) (ht : G ≤ t) :
      HasDerivAt F (2 * Real.log t ^ 2 / t ^ 3) t := by
    have ht0 := (hG.trans_le ht).ne'
    have hl := Real.hasDerivAt_log ht0
    have hnum := (((hl.pow 2).add hl).add_const (1 / 2 : ℝ))
    convert ((hnum.div (hasDerivAt_pow 2 t) (pow_ne_zero 2 ht0)).neg) using 1
    simp only [Pi.add_apply, Pi.pow_apply]
    field_simp [ht0]
    ring
  have hlog : Tendsto (fun t : ℝ => Real.log t / t) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hlogs : Tendsto (fun t : ℝ => Real.log t ^ 2 / t) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have hi : Tendsto (fun t : ℝ => 1 / t) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_inv_atTop_zero
  have hlim : Tendsto F atTop (𝓝 0) := by
    have h := (((hlogs.add hlog).add (hi.const_mul (1 / 2 : ℝ))).mul hi).neg
    have hEq : F = fun t =>
        -((Real.log t ^ 2 / t + Real.log t / t + (1 / 2 : ℝ) * (1 / t)) * (1 / t)) := by
      funext t
      dsimp [F]
      ring
    simpa [hEq] using h
  have hnonneg : ∀ t ∈ Ioi G, 0 ≤ 2 * Real.log t ^ 2 / t ^ 3 := by
    intro t ht
    have : 0 < t := hG.trans ht
    positivity
  have hI := integrableOn_Ioi_deriv_of_nonneg' hF hnonneg hlim
  refine ⟨hI, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hF hI hlim]
  simp [F]

private theorem weighted_count_integral {ν : Measure ℝ} [SFinite ν] {G : ℝ}
    (hG : 0 < G) (hfinite : ∀ t, ν (Ioc G t) ≠ ∞) :
    (∫⁻ t in Ioi G, ENNReal.ofReal (1 / t ^ 2) ∂ν) =
      ∫⁻ t in Ioi G, ENNReal.ofReal ((2 / t ^ 3) * ν.real (Ioc G t)) := by
  calc
    (∫⁻ t in Ioi G, ENNReal.ofReal (1 / t ^ 2) ∂ν) =
        ∫⁻ t in Ioi G, ∫⁻ x in Ici t, ENNReal.ofReal (2 / x ^ 3) ∂volume ∂ν := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := ν) (measurableSet_Ioi (a := G))] with t ht
      exact (inverse_square_layer (hG.trans ht)).symm
    _ = ∫⁻ t, ENNReal.ofReal (2 / t ^ 3) * ν (Ioc G t) :=
      strict_tail_layer G (by fun_prop)
    _ = ∫⁻ t in Ioi G, ENNReal.ofReal ((2 / t ^ 3) * ν.real (Ioc G t)) := by
      rw [← lintegral_indicator measurableSet_Ioi]
      apply lintegral_congr
      intro t
      by_cases ht : G < t
      · have ht0 := hG.trans ht
        rw [indicator_of_mem (show t ∈ Ioi G from ht), ENNReal.ofReal_mul (by positivity),
          ofReal_measureReal (hfinite t)]
      · have hempty : Ioc G t = ∅ := Ioc_eq_empty_of_le (le_of_not_gt ht)
        rw [indicator_of_notMem (show t ∉ Ioi G from ht), hempty, measure_empty, mul_zero]

private theorem reciprocal_tail_count_error {ν : Measure ℝ} [SFinite ν]
    {G b c D : ℝ} (hG : 0 < G) (hlog : 1 ≤ Real.log G)
    (hb : b + 1 ≤ Real.log G) (hD : 0 ≤ D)
    (hfinite : ∀ t, ν (Ioc G t) ≠ ∞)
    (hcount : ∀ t, G < t →
      |ν.real (Ioc G t) - c * (t * (Real.log t - (b + 1)) -
          G * (Real.log G - (b + 1)))| ≤ D * (Real.log t ^ 2 + Real.log G ^ 2)) :
    IntegrableOn (fun t : ℝ => 1 / t ^ 2) (Ioi G) ν ∧
    |(∫ t in Ioi G, 1 / t ^ 2 ∂ν) - c * (Real.log G - b + 1) / G| ≤
      4 * D * (Real.log G ^ 2 / G ^ 2) := by
  let w : ℝ → ℝ := fun t => 2 / t ^ 3
  let main : ℝ → ℝ := fun t => c * (2 * (Real.log t - (b + 1)) / t ^ 2) -
    c * (G * (Real.log G - (b + 1))) * w t
  let f : ℝ → ℝ := fun t => w t * ν.real (Ioc G t)
  let bound : ℝ → ℝ := fun t => D * (2 * Real.log t ^ 2 / t ^ 3 + Real.log G ^ 2 * w t)
  obtain ⟨hw, hwval⟩ := inverse_cube_integral hG
  obtain ⟨hmain, hmainval⟩ := log_shift_integral hG hb
  obtain ⟨hquad, hquadval⟩ := log_squared_integral hG
  have hmi : IntegrableOn main (Ioi G) := by
    exact (hmain.const_mul c).sub (hw.const_mul (c * (G * (Real.log G - (b + 1)))))
  have hbi : IntegrableOn bound (Ioi G) := by
    exact (hquad.add (hw.const_mul (Real.log G ^ 2))).const_mul D
  have hmCount : Monotone (fun t => ν (Ioc G t)) := by
    intro x y hxy
    exact measure_mono (Ioc_subset_Ioc_right hxy)
  have hfm : Measurable f :=
    (show Measurable w by unfold w; fun_prop).mul
      (ENNReal.measurable_toReal.comp hmCount.measurable)
  have hmainm : Measurable main := by unfold main w; fun_prop
  have hpoint (t : ℝ) (ht : t ∈ Ioi G) : |f t - main t| ≤ bound t := by
    have ht0 := hG.trans (mem_Ioi.mp ht)
    have hw0 : 0 ≤ w t := by unfold w; positivity
    have heq : f t - main t =
        w t * (ν.real (Ioc G t) -
          c * (t * (Real.log t - (b + 1)) - G * (Real.log G - (b + 1)))) := by
      dsimp [f, main, w]
      field_simp [ht0.ne']
    rw [heq, abs_mul, abs_of_nonneg hw0]
    calc
      _ ≤ w t * (D * (Real.log t ^ 2 + Real.log G ^ 2)) :=
        mul_le_mul_of_nonneg_left (hcount t ht) hw0
      _ = bound t := by dsimp [bound, w]; ring
  have hdiff : IntegrableOn (fun t => f t - main t) (Ioi G) :=
    hbi.mono' (hfm.sub hmainm).aestronglyMeasurable (by
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := G))] with t ht
      simpa only [Real.norm_eq_abs] using hpoint t ht)
  have hfi : IntegrableOn f (Ioi G) := by
    apply (hdiff.add hmi).congr
    exact ae_of_all _ fun t => sub_add_cancel (f t) (main t)
  have hfnn : 0 ≤ᵐ[volume.restrict (Ioi G)] f := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := G))] with t ht
    have : 0 < t := hG.trans ht
    dsimp [f, w]
    exact mul_nonneg (by positivity) measureReal_nonneg
  have htm : Measurable (fun t : ℝ => 1 / t ^ 2) := by fun_prop
  have htnn : 0 ≤ᵐ[ν.restrict (Ioi G)] (fun t : ℝ => 1 / t ^ 2) :=
    ae_of_all _ fun _ => by positivity
  have hEq := weighted_count_integral hG hfinite
  have hTI : IntegrableOn (fun t : ℝ => 1 / t ^ 2) (Ioi G) ν := by
    refine ⟨htm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal htnn, hEq, ← ofReal_integral_eq_lintegral_ofReal hfi hfnn]
    exact ENNReal.ofReal_lt_top
  have hval : (∫ t in Ioi G, 1 / t ^ 2 ∂ν) = ∫ t in Ioi G, f t := by
    rw [integral_eq_lintegral_of_nonneg_ae htnn htm.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae hfnn hfm.aestronglyMeasurable, hEq]
  have hmval : (∫ t in Ioi G, main t) = c * (Real.log G - b + 1) / G := by
    unfold main
    rw [integral_sub (hmain.const_mul c) (hw.const_mul _),
      integral_const_mul, integral_const_mul, hmainval, hwval]
    field_simp [hG.ne']
    ring
  refine ⟨hTI, ?_⟩
  rw [hval, ← hmval, ← integral_sub hfi hmi]
  calc
    _ ≤ ∫ t in Ioi G, |f t - main t| := abs_integral_le_integral_abs
    _ ≤ ∫ t in Ioi G, bound t := by
      apply integral_mono_ae hdiff.abs hbi
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := G))] with t ht
      exact hpoint t ht
    _ = D * ((Real.log G ^ 2 + Real.log G + 1 / 2) / G ^ 2 +
        Real.log G ^ 2 * (1 / G ^ 2)) := by
      unfold bound
      rw [integral_const_mul, integral_add hquad (hw.const_mul _), integral_const_mul,
        hquadval, hwval]
    _ ≤ 4 * D * (Real.log G ^ 2 / G ^ 2) := by
      have hG2 : 0 < G ^ 2 := by positivity
      calc
        _ = D * ((2 * Real.log G ^ 2 + Real.log G + 1 / 2) / G ^ 2) := by ring
        _ ≤ D * ((4 * Real.log G ^ 2) / G ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ hD
          apply div_le_div_of_nonneg_right _ hG2.le
          nlinarith [sq_nonneg (Real.log G - 1)]
        _ = _ := by ring

private theorem corrected_reciprocal_error {ν : Measure ℝ} {G : ℝ}
    (hG : 0 < G) (hI : IntegrableOn (fun t : ℝ => 1 / t ^ 2) (Ioi G) ν) :
    IntegrableOn (fun t : ℝ => 1 / (t ^ 2 + 1 / 4)) (Ioi G) ν ∧
      |(∫ t in Ioi G, 1 / (t ^ 2 + 1 / 4) ∂ν) -
        ∫ t in Ioi G, 1 / t ^ 2 ∂ν| ≤
      1 / (4 * G ^ 2) * ∫ t in Ioi G, 1 / t ^ 2 ∂ν := by
  let f : ℝ → ℝ := fun t => 1 / t ^ 2
  let g : ℝ → ℝ := fun t => 1 / (t ^ 2 + 1 / 4)
  let c : ℝ := 1 / (4 * G ^ 2)
  have hpoint (t : ℝ) (ht : t ∈ Ioi G) : |g t - f t| ≤ c * f t := by
    have ht0 := hG.trans ht
    have ht2 : 0 < t ^ 2 := by positivity
    have hden : 0 < t ^ 2 + 1 / 4 := by positivity
    have hdiff : g t - f t = -((1 / 4) / (t ^ 2 + 1 / 4) * f t) := by
      dsimp [g, f]
      field_simp [ht2.ne', hden.ne']
      ring
    rw [hdiff, abs_neg, abs_of_nonneg (by dsimp [f]; positivity)]
    apply mul_le_mul_of_nonneg_right _ (by dsimp [f]; positivity)
    dsimp [c]
    have hsq := pow_le_pow_left₀ hG.le (mem_Ioi.mp ht).le 2
    rw [show (1 / 4 : ℝ) / (t ^ 2 + 1 / 4) = 1 / (4 * (t ^ 2 + 1 / 4)) by
      field_simp [hden.ne'] ]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hbig : IntegrableOn (fun t => c * f t) (Ioi G) ν := hI.const_mul c
  have hm : Measurable (fun t => g t - f t) := by unfold f g; fun_prop
  have hdiff : IntegrableOn (fun t => g t - f t) (Ioi G) ν :=
    hbig.mono' hm.aestronglyMeasurable (by
      filter_upwards [ae_restrict_mem (μ := ν) (measurableSet_Ioi (a := G))] with t ht
      simpa only [Real.norm_eq_abs] using hpoint t ht)
  have hg : IntegrableOn g (Ioi G) ν := (hdiff.add hI).congr
    (ae_of_all _ fun t => sub_add_cancel (g t) (f t))
  refine ⟨hg, ?_⟩
  rw [← integral_sub hg hI, ← integral_const_mul]
  exact abs_integral_le_integral_abs.trans (integral_mono_ae hdiff.abs hbig (by
    filter_upwards [ae_restrict_mem (μ := ν) (measurableSet_Ioi (a := G))] with t ht
    exact hpoint t ht))

/-- The corrected positive-ordinate law has a two-term probability tail at a
strict cutoff, including cutoffs that are zero ordinates. -/
theorem referenceLaw_strictMass_twoTerms :
    ∃ G₀ C : ℝ, 1 < G₀ ∧ 0 ≤ C ∧ ∀ G, G₀ ≤ G →
      |referenceLaw.real (Ioi G) -
        (Real.log (G / (2 * Real.pi)) + 1) / (Real.pi * firstLiMass * G)| ≤
      C * (Real.log G ^ 2 / G ^ 2) := by
  let ν := zeroCountingMeasure zetaZeroData
  have hWindow (G t : ℝ) : zeroCountingMeasure zetaZeroData (Ioc G t) =
      (Zeta23.Ncount G t : ℝ≥0∞) := count_on_window zetaZeroData G t
  let b := Real.log (2 * Real.pi)
  let c := 1 / (2 * Real.pi)
  have hc : 0 < c := by dsimp [c]; positivity
  let : SFinite ν := by
    unfold ν zeroCountingMeasure
    have (n : ℕ) : IsFiniteMeasure
        ((zetaZeroData.multiplicity n : ℝ≥0∞) • Measure.dirac (zetaZeroData.zero n).im) := by
      refine ⟨?_⟩
      rw [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
      exact ENNReal.natCast_lt_top _
    infer_instance
  obtain ⟨U, D, hU, hD, hRvm⟩ := D5.S3.Weil.ZeroData.CumulativeRvmError.cumulative_rvm_error
  let G₀ := max U (max (Real.exp 1) (Real.exp (b + 1)))
  let K := 4 * D + c * (|b| + 2)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hM : 0 < firstLiMass := firstLiMass_pos
  refine ⟨G₀, (2 / firstLiMass) * (4 * D + K / 4),
    hU.trans_le (le_max_left _ _), by positivity, ?_⟩
  intro G hG
  have hUG : U ≤ G := (le_max_left _ _).trans hG
  have hG1 : 1 < G := hU.trans_le hUG
  have hG0 : 0 < G := zero_lt_one.trans hG1
  have hlog : 1 ≤ Real.log G := by
    rw [← Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos _)
    exact (le_max_left _ _).trans ((le_max_right _ _).trans hG)
  have hb : b + 1 ≤ Real.log G := by
    rw [← Real.log_exp (b + 1)]
    apply Real.log_le_log (Real.exp_pos _)
    exact (le_max_right _ _).trans ((le_max_right _ _).trans hG)
  have hfinite (t : ℝ) : ν (Ioc G t) ≠ ∞ := by
    change zeroCountingMeasure zetaZeroData (Ioc G t) ≠ ∞
    rw [hWindow]
    simp
  have hcount (t : ℝ) (ht : G < t) :
      |ν.real (Ioc G t) - c * (t * (Real.log t - (b + 1)) -
        G * (Real.log G - (b + 1)))| ≤ D * (Real.log t ^ 2 + Real.log G ^ 2) := by
    have hν : ν.real (Ioc G t) = (Zeta23.Ncount 0 t : ℝ) - (Zeta23.Ncount 0 G : ℝ) := by
      have h := congrArg (fun n : ℕ => (n : ℝ))
        (Zeta23.Ncount_add (a := 0) (b := G) (c := t) hG0.le ht.le)
      rw [Nat.cast_add] at h
      change (zeroCountingMeasure zetaZeroData (Ioc G t)).toReal = _
      rw [hWindow, ENNReal.toReal_natCast]
      linarith
    have hE (x : ℝ) (hx : G ≤ x) :
        |(Zeta23.Ncount 0 x : ℝ) - c * x * (Real.log x - (b + 1))| ≤ D * Real.log x ^ 2 := by
      have hx0 := hG0.trans_le hx
      have hr := hRvm x (hUG.trans hx)
      rw [Real.log_div hx0.ne' (by positivity : (2 * Real.pi) ≠ 0)] at hr
      simpa only [c, b, sub_sub] using hr
    rw [hν, show
      (Zeta23.Ncount 0 t : ℝ) - (Zeta23.Ncount 0 G : ℝ) -
        c * (t * (Real.log t - (b + 1)) - G * (Real.log G - (b + 1))) =
      ((Zeta23.Ncount 0 t : ℝ) - c * t * (Real.log t - (b + 1))) -
        ((Zeta23.Ncount 0 G : ℝ) - c * G * (Real.log G - (b + 1))) by ring]
    exact (abs_sub _ _).trans (by rw [mul_add]; exact add_le_add (hE t ht.le) (hE G le_rfl))
  obtain ⟨hI, hIS⟩ := reciprocal_tail_count_error hG0 hlog hb hD hfinite hcount
  obtain ⟨hJ, hJI⟩ := corrected_reciprocal_error hG0 hI
  let I := ∫ t in Ioi G, 1 / t ^ 2 ∂ν
  let J := ∫ t in Ioi G, 1 / (t ^ 2 + 1 / 4) ∂ν
  let S := c * (Real.log G - b + 1) / G
  have hIbig : I ≤ K * Real.log G ^ 2 := by
    have hG2 : 1 ≤ G ^ 2 := by nlinarith
    have hL : 0 ≤ Real.log G ^ 2 := sq_nonneg _
    have hErr : 4 * D * (Real.log G ^ 2 / G ^ 2) ≤ 4 * D * Real.log G ^ 2 := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact div_le_self hL hG2
    have hL1 : Real.log G ≤ Real.log G ^ 2 := by nlinarith [sq_nonneg (Real.log G - 1)]
    have hN : 0 ≤ Real.log G - b + 1 := by linarith
    have hS : S ≤ c * ((|b| + 2) * Real.log G ^ 2) := by
      dsimp [S]
      apply (div_le_self (mul_nonneg hc.le hN) hG1.le).trans
      apply mul_le_mul_of_nonneg_left _ hc.le
      have h := mul_le_mul_of_nonneg_left (show 1 ≤ Real.log G ^ 2 by linarith) (abs_nonneg b)
      nlinarith [neg_abs_le b]
    calc
      I ≤ |I - S| + S := by linarith [le_abs_self (I - S)]
      _ ≤ 4 * D * Real.log G ^ 2 + c * ((|b| + 2) * Real.log G ^ 2) :=
        add_le_add (hIS.trans hErr) hS
      _ = K * Real.log G ^ 2 := by dsimp [K]; ring
  have hJS : |J - S| ≤ (4 * D + K / 4) * (Real.log G ^ 2 / G ^ 2) := by
    calc
      _ = |(J - I) + (I - S)| := by rw [show J - I + (I - S) = J - S by ring]
      _ ≤ |J - I| + |I - S| := abs_add_le _ _
      _ ≤ 1 / (4 * G ^ 2) * (K * Real.log G ^ 2) +
          4 * D * (Real.log G ^ 2 / G ^ 2) := add_le_add
            (hJI.trans (mul_le_mul_of_nonneg_left hIbig (by positivity))) hIS
      _ = _ := by ring
  have hmass : referenceLaw.real (Ioi G) = (2 / firstLiMass) * J := by
    unfold referenceLaw
    rw [measureReal_def, withDensity_apply _ measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.mpr (Ioi_subset_Ioi hG0.le)]
    simp_rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 / firstLiMass)]
    rw [lintegral_const_mul _ (by fun_prop), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    congr 1
    change (∫⁻ t in Ioi G, ENNReal.ofReal (1 / (t ^ 2 + 1 / 4)) ∂ν).toReal =
      ∫ t in Ioi G, 1 / (t ^ 2 + 1 / 4) ∂ν
    exact (integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun _ => by positivity) hJ.aestronglyMeasurable).symm
  rw [hmass, show (Real.log (G / (2 * Real.pi)) + 1) / (Real.pi * firstLiMass * G) =
      (2 / firstLiMass) * S by
        dsimp [S, b, c]
        rw [Real.log_div hG0.ne' (by positivity)]
        field_simp [hM.ne', hG0.ne', Real.pi_ne_zero] ]
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 2 / firstLiMass), mul_assoc]
  exact mul_le_mul_of_nonneg_left hJS (by positivity)

end

end D5.S3.Weil.ZetaTail.PositiveOrdinateLaw
