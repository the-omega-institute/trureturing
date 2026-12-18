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

end

end D5.S3.Weil.ZetaTail.PositiveOrdinateLaw
