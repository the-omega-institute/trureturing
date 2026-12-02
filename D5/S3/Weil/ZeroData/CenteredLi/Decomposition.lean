/- GID: D5/S3/Weil/ZeroData/CenteredLi/Decomposition
   generality: I
   mirror-B: D5/B/S3/Weil/ZeroData/CenteredLi/Decomposition
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Inclusive finite zero counts give the exact discrepancy decomposition. -/

import D5.S3.Weil.ZeroData.CenteredLi.Core
import D5.S3.Weil.ZeroData.PositiveOrdinateSpectrum
import D5.S3.Zeros.Endpoints.CanonicalLiLocalExpansion
import D5.S3.Weil.ZeroData.CenteredLi.Angle
import D5.S3.Weil.Probability.ActualCanonicalLiForwardPairedResolvent
import D5.S3.Weil.ZetaBridge.ClassicExplicitFormula
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Tactic

noncomputable section

namespace D5.S3.Weil.ZeroData.CenteredLi

open Complex Filter MeasureTheory Set
open scoped BigOperators Topology ComplexConjugate
open D5.S3.Analytic.Oscillation.OrdinateCounting
open D5.S3.Weil.ZeroData.PositiveOrdinateSpectrum
open D5.S3.Weil.ZeroData.ZetaOrdinatePhaseStiffness (PositiveZetaZero)
open D5.S3.Weil.ZeroSum
open D5.S3.Weil.ZetaBridge.ClassicExplicitFormula
open D5.S3.Weil.ZeroData.UnconditionalCanonicalZeroData
open D5.S3.Weil.Probability.ActualCanonicalLiForwardPairedResolvent
open D5.S3.Zeros.Endpoints.CanonicalLiLocalExpansion
open D5.S3.Zeros.ActualZeroGeometry
open D5.S3.Weil.Probability.CanonicalLiDiskEquivalence

def centered (n : ℕ) : ℝ :=
  canonicalLiCoefficient (n + 1) - canonicalLiCoefficient n -
    ((harmonic n : ℝ) - Real.log (2 * Real.pi)) / 2

lemma continuous_a : Continuous a := by
  exact (continuous_const.add
    (continuous_const.mul Complex.continuous_ofReal)).inv₀ a_denominator_ne_zero

lemma continuous_q : Continuous q := continuous_const.sub continuous_a

def kernelSlope (n : ℕ) (t : ℝ) : ℝ :=
  2 * ((-Complex.I * a t ^ 2) * q t ^ n +
    a t * ((n : ℂ) * q t ^ (n - 1) * (Complex.I * a t ^ 2))).re

lemma kernel_hasDerivAt (n : ℕ) (t : ℝ) :
    HasDerivAt (kernel n) (kernelSlope n t) t := by
  have ha := hasDerivAt_a t
  have hq : HasDerivAt q (Complex.I * a t ^ 2) t := by
    have hraw := (hasDerivAt_const t (1 : ℂ)).sub ha
    have hraw' := hraw.congr_deriv
      (show (0 : ℂ) - (-Complex.I * a t ^ 2) = Complex.I * a t ^ 2 by ring)
    exact hraw'.congr_of_eventuallyEq (Eventually.of_forall (fun u => rfl))
  have hd := ha.mul (hq.pow n)
  have hr := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd).const_mul 2
  have hk := hr.congr_of_eventuallyEq (f₁ := kernel n)
    (Eventually.of_forall (fun u => rfl))
  exact hk.congr_deriv (by rfl)

lemma deriv_kernel (n : ℕ) : deriv (kernel n) = kernelSlope n := by
  funext t
  exact (kernel_hasDerivAt n t).deriv

lemma continuous_kernel (n : ℕ) : Continuous (kernel n) := by
  unfold kernel
  exact continuous_const.mul
    (Complex.continuous_re.comp (continuous_a.mul (continuous_q.pow n)))

lemma continuous_kernelSlope (n : ℕ) : Continuous (kernelSlope n) := by
  have hc : Continuous (fun t : ℝ => (-Complex.I * a t ^ 2) * q t ^ n +
      a t * ((n : ℂ) * q t ^ (n - 1) * (Complex.I * a t ^ 2))) :=
    (((continuous_const.mul (continuous_a.pow 2)).mul (continuous_q.pow n)).add
      (continuous_a.mul
        ((continuous_const.mul (continuous_q.pow (n - 1))).mul
          (continuous_const.mul (continuous_a.pow 2)))))
  unfold kernelSlope
  exact continuous_const.mul (Complex.continuous_re.comp hc)

lemma continuous_deriv_kernel (n : ℕ) : Continuous (deriv (kernel n)) := by
  rw [deriv_kernel]
  exact continuous_kernelSlope n

lemma cut_tendsto (S : Spectrum) : Tendsto S.cut atTop atTop := by
  classical
  apply tendsto_atTop_finset_of_monotone
  · intro U V hUV j hj
    simpa only [Spectrum.cut, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using
      (show S.gamma j ≤ U from by simpa [Spectrum.cut] using hj).trans hUV
  · intro j
    exact ⟨S.gamma j, by simp [Spectrum.cut]⟩

def positiveZeroEquiv (Z : ZeroData) :
    {i : ℕ // 0 < (Z.zero i).im} ≃ PositiveZetaZero :=
  Equiv.ofBijective
    (fun i => ⟨Z.zero i.val, (zeroEquiv Z i.val).property, i.property⟩)
    ⟨by
      intro i j hij
      apply Subtype.ext
      exact Z.zero_injective (Subtype.ext_iff.mp hij), by
      intro rho
      obtain ⟨i, hi⟩ := (zeroEquiv Z).surjective ⟨rho.val, rho.property.1⟩
      have hzero : Z.zero i = rho.val := congrArg Subtype.val hi
      refine ⟨⟨i, by simpa only [hzero] using rho.property.2⟩, ?_⟩
      exact Subtype.ext hzero⟩

lemma actual_pair_difference (hRH : RiemannHypothesis) (n i : ℕ) :
    pairCoefficient (n + 1) i - pairCoefficient n i =
      if 0 < (zetaZeroData.zero i).im then
        (zetaZeroData.multiplicity i : ℝ) * kernel n (zetaZeroData.zero i).im else 0 := by
  have hline : (zetaZeroData.zero i).re = (1 : ℝ) / 2 :=
    Zeta23.RH_implies_on_line hRH (zeroEquiv zetaZeroData i).property
  have hrho : zetaZeroData.zero i =
      (1 / 2 : ℂ) + Complex.I * ((zetaZeroData.zero i).im : ℂ) := by
    apply Complex.ext
    · norm_num
      exact hline
    · simp
  have hratio : zeroRatio i = q (zetaZeroData.zero i).im := by
    change 1 - 1 / zetaZeroData.zero i =
      1 - ((1 / 2 : ℂ) + Complex.I * ((zetaZeroData.zero i).im : ℂ))⁻¹
    simpa only [one_div] using congrArg (fun z : ℂ => 1 - z⁻¹) hrho
  have hgamma : (zetaZeroData.gamma i).re = (zetaZeroData.zero i).im := by
    simp [ZeroData.gamma, spectralParameter, D5.S3.Weil.Convention.criticalAbscissa]
  by_cases hi : 0 < (zetaZeroData.zero i).im
  · have hpow :
        (1 - q (zetaZeroData.zero i).im ^ (n + 1)) -
            (1 - q (zetaZeroData.zero i).im ^ n) =
          a (zetaZeroData.zero i).im * q (zetaZeroData.zero i).im ^ n := by
      rw [pow_succ]
      dsimp [q]
      ring
    have hre := congrArg Complex.re hpow
    simp only [Complex.sub_re, Complex.one_re] at hre
    simp only [pairCoefficient, hgamma, hi, ite_true, hratio, kernel]
    nlinarith
  · simp only [pairCoefficient, hgamma, hi, ite_false, sub_self]

lemma actual_kernel_hasSum (hRH : RiemannHypothesis) (n : ℕ) :
    HasSum
      (fun j : (zetaSpectrum hRH).index =>
        ((zetaSpectrum hRH).mult j : ℝ) * kernel n ((zetaSpectrum hRH).gamma j))
      (canonicalLiCoefficient (n + 1) - canonicalLiCoefficient n) := by
  classical
  let Z := zetaZeroData
  let P : Set ℕ := {i | 0 < (Z.zero i).im}
  let g : ℕ → ℝ := fun i => if i ∈ P then
    (Z.multiplicity i : ℝ) * kernel n (Z.zero i).im else 0
  let f : PositiveZetaZero → ℝ := fun j =>
    ((zetaSpectrum hRH).mult j : ℝ) * kernel n ((zetaSpectrum hRH).gamma j)
  let e : P ≃ PositiveZetaZero := positiveZeroEquiv Z
  have hnext := (pairCoefficient_abs_summable (n + 1)).of_abs
  have hprev := (pairCoefficient_abs_summable n).of_abs
  have hg : Summable g := (hnext.sub hprev).congr (fun i =>
    by simpa only [g, P, Set.mem_setOf_eq, Z] using actual_pair_difference hRH n i)
  have hpos : Summable (fun i : P =>
      (Z.multiplicity i.val : ℝ) * kernel n (Z.zero i.val).im) := by
    have hi : Summable (P.indicator (fun i : ℕ =>
        (Z.multiplicity i : ℝ) * kernel n (Z.zero i).im)) := by
      apply hg.congr
      intro i
      simp only [g, Set.indicator_apply]
    have hh := (summable_subtype_iff_indicator (s := P) (f := fun i : ℕ =>
      (Z.multiplicity i : ℝ) * kernel n (Z.zero i).im)).mpr hi
    apply hh.congr
    intro i
    rfl
  have he (i : P) : f (e i) =
      (Z.multiplicity i.val : ℝ) * kernel n (Z.zero i.val).im := by
    change (Zeta23.zeroMult (Z.zero i.val) : ℝ) * kernel n (Z.zero i.val).im = _
    rw [← multiplicity_eq_zeroMult]
  have hf : Summable f := e.summable_iff.mp (hpos.congr (fun i => (he i).symm))
  have hcanonical : canonicalLiCoefficient (n + 1) - canonicalLiCoefficient n = ∑' i, g i := by
    rw [canonicalLiCoefficient_eq_actual_pairSum (n + 1)
        (.inr (rh_iff_xi_right_half_plane.mp hRH)),
      canonicalLiCoefficient_eq_actual_pairSum n (.inr (rh_iff_xi_right_half_plane.mp hRH))]
    change (∑' i, pairCoefficient (n + 1) i) - (∑' i, pairCoefficient n i) = _
    rw [← hnext.tsum_sub hprev]
    apply tsum_congr
    intro i
    simpa only [g, P, Set.mem_setOf_eq, Z] using actual_pair_difference hRH n i
  have hsum : canonicalLiCoefficient (n + 1) - canonicalLiCoefficient n = ∑' j, f j := by
    calc
      _ = ∑' i, g i := hcanonical
      _ = ∑' i : P, (Z.multiplicity i.val : ℝ) * kernel n (Z.zero i.val).im := by
        simpa only [Set.indicator, g] using
          (tsum_subtype P (fun i : ℕ =>
            (Z.multiplicity i : ℝ) * kernel n (Z.zero i).im)).symm
      _ = ∑' i : P, f (e i) := tsum_congr (fun i => (he i).symm)
      _ = ∑' j, f j := e.tsum_eq f
  rw [hsum]
  exact hf.hasSum

lemma actual_packet_tendsto (hRH : RiemannHypothesis) (n : ℕ) :
    Tendsto (fun T : ℝ => packet (zetaSpectrum hRH) T n) atTop
      (𝓝 (canonicalLiCoefficient (n + 1) - canonicalLiCoefficient n)) := by
  exact (actual_kernel_hasSum hRH n).comp (cut_tendsto (zetaSpectrum hRH))

lemma cut_filter (S : Spectrum) {U V : ℝ} (hUV : U ≤ V) :
    (S.cut V).filter (fun j => S.gamma j ≤ U) = S.cut U := by
  classical
  ext j
  simp only [Finset.mem_filter, Spectrum.cut, Set.Finite.mem_toFinset,
    Set.mem_setOf_eq]
  exact and_iff_right_of_imp (fun hj => hj.trans hUV)

lemma count_eq_sum_cut (S : Spectrum) {x V : ℝ} (hxV : x ≤ V) :
    (S.N x : ℝ) = ∑ j ∈ S.cut V, if S.gamma j ≤ x then (S.mult j : ℝ) else 0 := by
  classical
  rw [← Finset.sum_filter, cut_filter S hxV, Spectrum.N, Nat.cast_sum]

lemma finite_count_partial_summation (S : Spectrum) {U V : ℝ} (hUV : U ≤ V)
    {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : Continuous f') :
    (∑ j ∈ S.cut V, (S.mult j : ℝ) * f (S.gamma j)) -
        (∑ j ∈ S.cut U, (S.mult j : ℝ) * f (S.gamma j)) =
      f V * (S.N V : ℝ) - f U * (S.N U : ℝ) -
        ∫ t in U..V, (S.N t : ℝ) * f' t := by
  classical
  have primitive (x y : ℝ) : (∫ t in x..y, f' t) = f y - f x :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hf t)
      (hf'.intervalIntegrable x y)
  let g (j : S.index) (x : ℝ) : ℝ :=
    if S.gamma j ≤ x then (S.mult j : ℝ) * f' x else 0
  have hint (j : S.index) : IntervalIntegrable (g j) volume U V := by
    have h : IntervalIntegrable (fun x : ℝ => (S.mult j : ℝ) * f' x) volume U V :=
      (hf'.intervalIntegrable U V).const_mul (S.mult j : ℝ)
    have heq : g j = (Ici (S.gamma j)).indicator
        (fun x => (S.mult j : ℝ) * f' x) := by
      funext x
      simp only [g, Set.indicator_apply, Set.mem_Ici]
    rw [heq]
    exact ⟨h.1.indicator measurableSet_Ici, h.2.indicator measurableSet_Ici⟩
  have hsingle (j : S.index) (hj : j ∈ S.cut V) :
      (∫ t in U..V, g j t) =
        (S.mult j : ℝ) * f V - (S.mult j : ℝ) * f (S.gamma j) +
          (if S.gamma j ≤ U then (S.mult j : ℝ) * f (S.gamma j) else 0) -
          (if S.gamma j ≤ U then (S.mult j : ℝ) * f U else 0) := by
    have hjV : S.gamma j ≤ V := by simpa [Spectrum.cut] using hj
    by_cases hjU : S.gamma j ≤ U
    · have heq : (∫ t in U..V, g j t) = ∫ t in U..V, (S.mult j : ℝ) * f' t := by
        apply intervalIntegral.integral_congr_Ioo_of_le hUV
        intro t ht
        simp only [g, if_pos (hjU.trans ht.1.le)]
      rw [heq, intervalIntegral.integral_const_mul, primitive]
      simp only [hjU, if_pos]
      ring
    · have hjU' : U < S.gamma j := lt_of_not_ge hjU
      have heq : (∫ t in U..V, g j t) =
          ∫ t in U..V, (S.mult j : ℝ) * f' t -
            (Iic (S.gamma j)).indicator (fun x => (S.mult j : ℝ) * f' x) t := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [volume.ae_ne (S.gamma j)] with t ht _
        by_cases hjt : S.gamma j ≤ t
        · have hnot : ¬ t ≤ S.gamma j := by
            exact not_le.mpr (lt_of_le_of_ne hjt (Ne.symm ht))
          simp [g, Set.indicator, hjt, hnot]
        · have htj : t ≤ S.gamma j := (lt_of_not_ge hjt).le
          simp [g, Set.indicator, hjt, htj]
      have hbase : IntervalIntegrable (fun x : ℝ => (S.mult j : ℝ) * f' x) volume U V :=
        (hf'.intervalIntegrable U V).const_mul (S.mult j : ℝ)
      have hind : IntervalIntegrable
          ((Iic (S.gamma j)).indicator (fun x => (S.mult j : ℝ) * f' x)) volume U V :=
        ⟨hbase.1.indicator measurableSet_Iic, hbase.2.indicator measurableSet_Iic⟩
      have hind_eq : (∫ t in U..V,
          (Iic (S.gamma j)).indicator (fun x => (S.mult j : ℝ) * f' x) t) =
          ∫ t in U..S.gamma j, (S.mult j : ℝ) * f' t := by
        exact intervalIntegral.integral_indicator (μ := volume)
          (f := fun x => (S.mult j : ℝ) * f' x) ⟨hjU'.le, hjV⟩
      rw [heq, intervalIntegral.integral_sub hbase hind, hind_eq,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        primitive, primitive]
      simp [hjU]
      <;> ring
  have hcount : (∫ t in U..V, (S.N t : ℝ) * f' t) =
      ∑ j ∈ S.cut V, ∫ t in U..V, g j t := by
    calc
      _ = ∫ t in U..V, ∑ j ∈ S.cut V, g j t := by
        apply intervalIntegral.integral_congr_Ioo_of_le hUV
        intro t ht
        change (S.N t : ℝ) * f' t = ∑ j ∈ S.cut V, g j t
        rw [count_eq_sum_cut S ht.2.le, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hjt : S.gamma j ≤ t <;> simp [g, hjt]
      _ = _ := intervalIntegral.integral_finsetSum (fun j _ => hint j)
  have hfilter (w : S.index → ℝ) :
      (∑ j ∈ S.cut V, if S.gamma j ≤ U then w j else 0) = ∑ j ∈ S.cut U, w j := by
    rw [← Finset.sum_filter, cut_filter S hUV]
  have hV : (∑ j ∈ S.cut V, (S.mult j : ℝ) * f V) = (S.N V : ℝ) * f V := by
    rw [← Finset.sum_mul, Spectrum.N, Nat.cast_sum]
  have hU : (∑ j ∈ S.cut U, (S.mult j : ℝ) * f U) = (S.N U : ℝ) * f U := by
    rw [← Finset.sum_mul, Spectrum.N, Nat.cast_sum]
  rw [hcount, Finset.sum_congr rfl hsingle]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hV, hfilter, hfilter, hU]
  ring

lemma finite_packet_partial_summation (S : Spectrum) {U V : ℝ} (hUV : U ≤ V)
    (n : ℕ) :
    packet S V n - packet S U n =
      kernel n V * (S.N V : ℝ) - kernel n U * (S.N U : ℝ) -
        ∫ t in U..V, (S.N t : ℝ) * deriv (kernel n) t := by
  exact finite_count_partial_summation S hUV
    (fun t => by rw [deriv_kernel]; exact kernel_hasDerivAt n t)
    (continuous_deriv_kernel n)

lemma mainTerm_hasDerivAt {t : ℝ} (ht : 0 < t) :
    HasDerivAt mainTerm (mainDensity t) t := by
  have hc : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hz : t / (2 * Real.pi) ≠ 0 := div_ne_zero ht.ne' hc
  have hlin := (hasDerivAt_id t).div_const (2 * Real.pi)
  have hlog := hlin.log hz
  have hraw := hlin.mul (hlog.sub_const 1)
  have hmain := hraw.congr_of_eventuallyEq (f₁ := mainTerm)
    (Eventually.of_forall (fun x => rfl))
  apply hmain.congr_deriv
  dsimp [mainDensity]
  field_simp [ht.ne', hc]
  <;> ring

lemma mainDensity_intervalIntegrable (U V : ℝ) :
    IntervalIntegrable mainDensity volume U V := by
  have hc : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have h := (intervalIntegral.intervalIntegrable_log' (a := U / (2 * Real.pi))
    (b := V / (2 * Real.pi))).comp_mul_right (c := (2 * Real.pi)⁻¹)
  have hU : U / (2 * Real.pi) / (2 * Real.pi)⁻¹ = U := by field_simp [hc]
  have hV : V / (2 * Real.pi) / (2 * Real.pi)⁻¹ = V := by field_simp [hc]
  rw [hU, hV] at h
  change IntervalIntegrable
    (fun t : ℝ => Real.log (t / (2 * Real.pi)) / (2 * Real.pi)) volume U V
  convert h.div_const (2 * Real.pi) using 1 <;>
    simp only [Function.comp_def, div_eq_mul_inv]

lemma smooth_intervalIntegrable (n : ℕ) (U V : ℝ) :
    IntervalIntegrable (fun t => kernel n t * mainDensity t) volume U V := by
  simpa only [mul_comm] using
    (mainDensity_intervalIntegrable U V).mul_continuousOn (continuous_kernel n).continuousOn

lemma smoothHead_sub (n : ℕ) (U V : ℝ) :
    smoothHead V n - smoothHead U n = ∫ t in U..V, kernel n t * mainDensity t := by
  exact intervalIntegral.integral_interval_sub_left
    (smooth_intervalIntegrable n 0 V) (smooth_intervalIntegrable n 0 U)

lemma finite_discrepancy_identity (S : Spectrum) {U V : ℝ}
    (hU : 0 < U) (hUV : U ≤ V) (n : ℕ) :
    packet S V n - packet S U n - (smoothHead V n - smoothHead U n) =
      error S V * kernel n V - error S U * kernel n U -
        ∫ t in U..V, error S t * deriv (kernel n) t := by
  have hMc : ContinuousOn mainTerm (uIcc U V) := by
    intro t ht
    rw [uIcc_of_le hUV] at ht
    exact (mainTerm_hasDerivAt (hU.trans_le ht.1)).continuousAt.continuousWithinAt
  have hMd : ∀ t ∈ uIcc U V, HasDerivAt mainTerm (mainDensity t) t := by
    intro t ht
    rw [uIcc_of_le hUV] at ht
    exact mainTerm_hasDerivAt (hU.trans_le ht.1)
  have hKd : ∀ t ∈ uIcc U V, HasDerivAt (kernel n) (deriv (kernel n) t) t := by
    intro t _
    rw [deriv_kernel]
    exact kernel_hasDerivAt n t
  have hNint : IntervalIntegrable
      (fun t => (S.N t : ℝ) * deriv (kernel n) t) volume U V :=
    (count_mono S).intervalIntegrable.mul_continuousOn
      (continuous_deriv_kernel n).continuousOn
  have hMint : IntervalIntegrable
      (fun t => mainTerm t * deriv (kernel n) t) volume U V :=
    hMc.intervalIntegrable.mul_continuousOn (continuous_deriv_kernel n).continuousOn
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul hMd hKd
    (mainDensity_intervalIntegrable U V) ((continuous_deriv_kernel n).intervalIntegrable U V)
  have herror : (∫ t in U..V, error S t * deriv (kernel n) t) =
      (∫ t in U..V, (S.N t : ℝ) * deriv (kernel n) t) -
        ∫ t in U..V, mainTerm t * deriv (kernel n) t := by
    simp only [error, sub_mul]
    exact intervalIntegral.integral_sub hNint hMint
  have hpacket := finite_packet_partial_summation S hUV n
  rw [smoothHead_sub, hpacket, herror, hparts]
  have hcomm : (∫ t in U..V, mainDensity t * kernel n t) =
      ∫ t in U..V, kernel n t * mainDensity t := by
    congr 1
    funext t
    ring
  rw [hcomm]
  dsimp [error]
  ring

lemma actual_decomposition_of_limits (hRH : RiemannHypothesis) (n : ℕ)
    {U : ℝ} (hU : 0 < U)
    (hboundary : Tendsto
      (fun V : ℝ => error (zetaSpectrum hRH) V * kernel n V) atTop (𝓝 0))
    (herror : IntegrableOn
      (fun t => error (zetaSpectrum hRH) t * deriv (kernel n) t) (Ioi U))
    (hsmooth : Tendsto (fun V : ℝ => smoothHead V n) atTop
      (𝓝 ((harmonic n : ℝ) - (harmonic (n / 2) : ℝ) / 2 -
        Real.log (4 * Real.pi) / 2))) :
    centered n = packet (zetaSpectrum hRH) U n - smoothHead U n +
      remainder (zetaSpectrum hRH) U n + drift n := by
  let S := zetaSpectrum hRH
  have hfinite : ∀ᶠ V : ℝ in atTop,
      packet S V n - smoothHead V n - error S V * kernel n V +
          (∫ t in U..V, error S t * deriv (kernel n) t) =
        packet S U n - smoothHead U n - error S U * kernel n U := by
    filter_upwards [eventually_ge_atTop U] with V hUV
    have h := finite_discrepancy_identity S hU hUV n
    linarith
  have ht := (((actual_packet_tendsto hRH n).sub hsmooth).sub hboundary).add
    (intervalIntegral_tendsto_integral_Ioi U herror tendsto_id)
  have heq := tendsto_nhds_unique (ht.congr' hfinite) tendsto_const_nhds
  have hlog : Real.log (4 * Real.pi) = Real.log 2 + Real.log (2 * Real.pi) := by
    rw [show (4 : ℝ) * Real.pi = 2 * (2 * Real.pi) by ring,
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity : 2 * Real.pi ≠ 0)]
  simp only [sub_zero] at heq
  dsimp [centered, remainder, drift]
  rw [hlog] at heq
  dsimp [S] at heq
  linarith

end D5.S3.Weil.ZeroData.CenteredLi
