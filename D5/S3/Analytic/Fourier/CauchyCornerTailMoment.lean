/- GID: D5/S3/Analytic/Fourier/CauchyCornerTailMoment
   generality: G
   mirror-B: D5/B/S3/Analytic/Fourier/CauchyCornerTailMoment
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact first squared spectral moment and signed-shift loss of the Cauchy tail. -/

import D5.S3.Analytic.Fourier.CauchyCornerTailContinuity
import D5.S3.Quantum.Analysis.Wigner.IntegralKernelGram

/-! # First squared spectral moment of the signed Cauchy tail -/

set_option autoImplicit false

noncomputable section

open MeasureTheory MeasureTheory.Measure Set NullConeGravity HilbertSchmidt
open scoped ENNReal
open D5.S3.Observer.HilbertGeometry.HilbertPathFundamentalTheorem

namespace D5.S3.Analytic.Fourier.CauchyCornerTailMoment

open CauchyCornerTail (tailKernel)
open CauchyCornerTrace (denom denom_re)
open CauchyCornerTailContinuity (cauchy_corner_tail_regularizer_trace_norm)

local notation "vol" => (volume : Measure ℝ)
local notation "volPair" => (Measure.prod vol vol)

private theorem norm_sq_tail (a m N : ℝ) (p : ℝ × ℝ) :
    ‖tailKernel a m (Ioi N) p‖ ^ 2 =
      (Ioo (0 : ℝ) m ×ˢ Ioi N).indicator (fun p => ((p.1 + p.2) ^ 2 + a ^ 2)⁻¹) p := by
  by_cases hp : p ∈ (Ioo (0 : ℝ) m ×ˢ Ioi N)
  · have him : (denom a p.1 p.2).im = -(p.1 + p.2) := by
      simp [denom, Complex.sub_im, Complex.mul_im]
    rw [tailKernel, indicator_of_mem hp, indicator_of_mem hp, Complex.sq_norm,
      Complex.normSq_inv, Complex.normSq_apply, denom_re, him]
    ring
  · simp [tailKernel, hp]

private theorem rectangle_rpow {m N r : ℝ} (hm : 0 ≤ m) (hN : 0 < N) (hr : r < -1) :
    IntegrableOn (fun p : ℝ × ℝ => (p.1 + p.2) ^ r) (Ioo (0 : ℝ) m ×ˢ Ioi N) volPair ∧
      (∫ p : ℝ × ℝ in (Ioo (0 : ℝ) m ×ˢ Ioi N), (p.1 + p.2) ^ r ∂volPair) =
        -(∫ t in N..(N + m), t ^ (r + 1)) / (r + 1) := by
  have hI : IntegrableOn (fun p : ℝ × ℝ => (p.1 + p.2) ^ r) (Ioo (0 : ℝ) m ×ˢ Ioi N) volPair := by
    have hu : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo 0 m) vol :=
      integrableOn_const (by simp [Real.volume_Ioo])
    have hv := integrableOn_Ioi_rpow_of_lt hr hN
    have hdom : IntegrableOn (fun p : ℝ × ℝ => p.2 ^ r) (Ioo (0 : ℝ) m ×ˢ Ioi N) volPair := by
      rw [IntegrableOn, ← Measure.prod_restrict]
      simpa only [one_mul] using hu.mul_prod hv
    have hs : MeasurableSet (Ioo (0 : ℝ) m ×ˢ Ioi N) := measurableSet_Ioo.prod measurableSet_Ioi
    have hcont : ContinuousOn (fun p : ℝ × ℝ => (p.1 + p.2) ^ r) (Ioo 0 m ×ˢ Ioi N) :=
      (continuous_fst.add continuous_snd).continuousOn.rpow_const fun _ hp =>
        Or.inl (add_pos hp.1.1 (hN.trans hp.2)).ne'
    refine hdom.mono' (hcont.aestronglyMeasurable hs)
      ((ae_restrict_iff' hs).2 (.of_forall fun p hp => ?_))
    have hvpos : 0 < p.2 := hN.trans hp.2
    have hle : p.2 ≤ p.1 + p.2 := le_add_of_nonneg_left hp.1.1.le
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hvpos.le.trans hle) _)]
    exact Real.rpow_le_rpow_of_nonpos hvpos hle (by linarith)
  have hrow (u : ℝ) (hu : u ∈ Ioo 0 m) :
      (∫ v in Ioi N, (u + v) ^ r) = -(u + N) ^ (r + 1) / (r + 1) := by
    have hpre : (fun v : ℝ => v + u) ⁻¹' Ioi (u + N) = Ioi N := by
      ext v
      change u + N < v + u ↔ N < v
      constructor <;> intro h <;> linarith
    have htranslate := (measurePreserving_add_right vol u).setIntegral_preimage_emb
      (Homeomorph.addRight u).measurableEmbedding (fun t : ℝ => t ^ r) (Ioi (u + N))
    rw [hpre, integral_Ioi_rpow_of_lt hr (add_pos hu.1 hN)] at htranslate
    simpa only [add_comm u] using htranslate
  refine ⟨hI, ?_⟩
  rw [setIntegral_prod _ hI, setIntegral_congr_fun measurableSet_Ioo hrow,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hm]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_neg,
    intervalIntegral.integral_comp_add_right (fun t : ℝ => t ^ (r + 1)) N]
  simp [add_comm]

private theorem rectangle_inv_pow {m N : ℝ} (hm : 0 ≤ m) (hN : 0 < N)
    (k : ℕ) (hk : 1 < k) :
    IntegrableOn (fun p : ℝ × ℝ => ((p.1 + p.2) ^ k)⁻¹) (Ioo (0 : ℝ) m ×ˢ Ioi N) volPair ∧
      (∫ p : ℝ × ℝ in (Ioo (0 : ℝ) m ×ˢ Ioi N), ((p.1 + p.2) ^ k)⁻¹ ∂volPair) =
        -(∫ t in N..(N + m), t ^ (-(k : ℝ) + 1)) / (-(k : ℝ) + 1) := by
  have hk' : (1 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨hint, hval⟩ := rectangle_rpow hm hN (r := -(k : ℝ)) (by linarith)
  have hs : MeasurableSet (Ioo (0 : ℝ) m ×ˢ Ioi N) := measurableSet_Ioo.prod measurableSet_Ioi
  have he (p : ℝ × ℝ) (hp : p ∈ (Ioo (0 : ℝ) m ×ˢ Ioi N)) :
      ((p.1 + p.2) ^ k)⁻¹ = (p.1 + p.2) ^ (-(k : ℝ)) := by
    have h : 0 ≤ p.1 + p.2 := (add_pos hp.1.1 (hN.trans hp.2)).le
    rw [Real.rpow_neg h, Real.rpow_natCast]
  exact ⟨(integrableOn_congr_fun he hs).2 hint, (setIntegral_congr_fun hs he).trans hval⟩

private theorem rectangle_moments {m N : ℝ} (hm : 0 ≤ m) (hN : 0 < N) :
    (∫ p : ℝ × ℝ in (Ioo (0 : ℝ) m ×ˢ Ioi N), ((p.1 + p.2) ^ 2)⁻¹ ∂volPair) = Real.log (1 + m / N) ∧
    (∫ p : ℝ × ℝ in (Ioo (0 : ℝ) m ×ˢ Ioi N), ((p.1 + p.2) ^ 4)⁻¹ ∂volPair) =
      ((N ^ 2)⁻¹ - ((N + m) ^ 2)⁻¹) / 6 ∧
    (∫ p : ℝ × ℝ in (Ioo (0 : ℝ) m ×ˢ Ioi N), ((p.1 + p.2) ^ 6)⁻¹ ∂volPair) =
      ((N ^ 4)⁻¹ - ((N + m) ^ 4)⁻¹) / 20 := by
  have hb : 0 < N + m := add_pos_of_pos_of_nonneg hN hm
  have hz : (0 : ℝ) ∉ uIcc N (N + m) := by
    rw [uIcc_of_le (le_add_of_nonneg_right hm)]
    exact fun h => hN.not_ge h.1
  have h4 := integral_zpow (a := N) (b := N + m) (n := -3)
    (Or.inr ⟨by decide, hz⟩)
  have h6 := integral_zpow (a := N) (b := N + m) (n := -5)
    (Or.inr ⟨by decide, hz⟩)
  refine ⟨?_, ?_, ?_⟩
  · rw [(rectangle_inv_pow hm hN 2 (by decide)).2]
    norm_num only [Nat.cast_ofNat, show -(2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
    rw [integral_inv_of_pos hN hb, show (N + m) / N = 1 + m / N by field_simp]
    ring
  · rw [(rectangle_inv_pow hm hN 4 (by decide)).2]
    simp_rw [show -((4 : ℕ) : ℝ) + 1 = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    rw [h4]
    norm_num [zpow_neg]
    ring
  · rw [(rectangle_inv_pow hm hN 6 (by decide)).2]
    simp_rw [show -((6 : ℕ) : ℝ) + 1 = ((-5 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    rw [h6]
    norm_num [zpow_neg]
    ring

/-- The trace of the positive square of the signed physical Cauchy tail has exact
magnitude comparison, a logarithmic zero value and a uniform fourth-order remainder. -/
theorem cauchy_corner_tail_first_squared_moment (m N : ℝ) (hm : 0 ≤ m) (hN : 0 < N) :
    ∃ hK : ∀ a, MemLp (tailKernel a m (Ioi N)) 2 volPair,
      let D := fun a => integralKernelOp vol (tailKernel a m (Ioi N)) (hK a)
      let E := fun a => (trace (star (D a) * D a)
        (isTraceClass_star_mul_self_of_isHilbertSchmidt
          (integralKernelOp_hilbertSchmidt vol (tailKernel a m (Ioi N)) (hK a)))).re
      (∀ a, E a = ∫ p : ℝ × ℝ in (Ioo (0 : ℝ) m ×ˢ Ioi N), ((p.1 + p.2) ^ 2 + a ^ 2)⁻¹ ∂volPair) ∧
      (∀ a c, E c < E a ↔ 0 < m ∧ |a| < |c|) ∧
      (∀ a c, E c = E a ↔ m = 0 ∨ |a| = |c|) ∧
      E 0 = Real.log (1 + m / N) ∧
      (∀ a, let R := E a - Real.log (1 + m / N) +
          a ^ 2 * (((N ^ 2)⁻¹ - ((N + m) ^ 2)⁻¹) / 6)
        0 ≤ R ∧ R ≤ |a| ^ 4 * (((N ^ 4)⁻¹ - ((N + m) ^ 4)⁻¹) / 20)) := by
  have hK (a : ℝ) : MemLp (tailKernel a m (Ioi N)) 2 volPair := by
    obtain ⟨ha, _⟩ := cauchy_corner_tail_regularizer_trace_norm a a m N hm hN
    exact ha
  refine ⟨hK, ?_⟩
  intro D E
  let f (a : ℝ) (p : ℝ × ℝ) := ((p.1 + p.2) ^ 2 + a ^ 2)⁻¹
  have hs : MeasurableSet (Ioo (0 : ℝ) m ×ˢ Ioi N) := measurableSet_Ioo.prod measurableSet_Ioi
  have hf (a : ℝ) : IntegrableOn (f a) (Ioo (0 : ℝ) m ×ˢ Ioi N) volPair := by
    have hi := (memLp_two_iff_integrable_sq_norm (hK a).aestronglyMeasurable).1 (hK a)
    simp_rw [norm_sq_tail] at hi
    exact (integrable_indicator_iff hs).1 hi
  have he (a : ℝ) : E a = ∫ p in (Ioo (0 : ℝ) m ×ˢ Ioi N), f a p ∂volPair := by
    let Line := Lp ℂ 2 vol
    let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
    let : SecondCountableTopology Line := Lp.SecondCountableTopology
    obtain ⟨w, basis, hw⟩ := exists_hilbertBasis ℂ Line
    let : Countable w :=
      (CountableBasisPort.countable_of_orthonormal (hw ▸ basis.orthonormal)).to_subtype
    have ht := congrArg Complex.re (integralKernelOp_trace_star_mul vol basis _ (hK a))
    change E a = _ at ht
    rw [Complex.ofReal_re] at ht
    simp_rw [norm_sq_tail] at ht
    rw [integral_indicator hs] at ht
    exact ht
  have hpos (p : ℝ × ℝ) (hp : p ∈ (Ioo (0 : ℝ) m ×ˢ Ioi N)) : 0 < p.1 + p.2 :=
    add_pos hp.1.1 (hN.trans hp.2)
  have heq (a c : ℝ) (h : |a| = |c|) : E c = E a := by
    have hsq : a ^ 2 = c ^ 2 := by simpa only [sq_abs] using congrArg (fun x : ℝ => x ^ (2 : ℕ)) h
    simp only [he, f, hsq]
  have hempty (a : ℝ) (h : m = 0) : E a = 0 := by
    simp [he, h]
  have hlt (a c : ℝ) (hm' : 0 < m) (hac : |a| < |c|) : E c < E a := by
    have hsq : a ^ 2 < c ^ 2 := by
      simpa only [sq_abs] using pow_lt_pow_left₀ hac (abs_nonneg a) (by decide : 2 ≠ 0)
    have hg (p : ℝ × ℝ) (hp : p ∈ (Ioo (0 : ℝ) m ×ˢ Ioi N)) : 0 < f a p - f c p := by
      apply sub_pos.mpr
      exact inv_strictAnti₀ (add_pos_of_pos_of_nonneg (sq_pos_of_pos (hpos p hp))
        (sq_nonneg a)) (add_lt_add_right hsq _)
    let g := (Ioo (0 : ℝ) m ×ˢ Ioi N).indicator (fun p => f a p - f c p)
    have hi : Integrable g volPair := (integrable_indicator_iff hs).2 ((hf a).sub (hf c))
    have hn : 0 ≤ g := fun p => indicator_nonneg (fun q hq => (hg q hq).le) p
    have hp : 0 < volPair (Function.support g) := by
      have hsub : Ioo (0 : ℝ) m ×ˢ Ioo N (N + 1) ⊆ Function.support g := by
        intro p hp
        have hd : p ∈ (Ioo (0 : ℝ) m ×ˢ Ioi N) := ⟨hp.1, hp.2.1⟩
        change g p ≠ 0
        simpa only [g, indicator_of_mem hd] using (hg p hd).ne'
      apply lt_of_lt_of_le _ (measure_mono hsub)
      rw [Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
      simpa using hm'
    have hv := (integral_pos_iff_support_of_nonneg hn hi).2 hp
    rw [show (∫ p, g p ∂volPair) = E a - E c by
      dsimp only [g]
      rw [integral_indicator hs, integral_sub (hf a) (hf c), he a, he c]] at hv
    exact sub_pos.mp hv
  refine ⟨he, ?_, ?_, ?_, ?_⟩
  · intro a c
    constructor
    · intro h
      have hm' : 0 < m := lt_of_le_of_ne hm fun hz =>
        h.ne ((hempty c hz.symm).trans (hempty a hz.symm).symm)
      refine ⟨hm', ?_⟩
      rcases lt_trichotomy |a| |c| with hl | hec | hg
      · exact hl
      · exact (h.ne (heq a c hec)).elim
      · exact (lt_asymm h (hlt c a hm' hg)).elim
    · rintro ⟨hm', hac⟩
      exact hlt a c hm' hac
  · intro a c
    constructor
    · intro h
      by_cases hz : m = 0
      · exact Or.inl hz
      · have hm' : 0 < m := lt_of_le_of_ne hm (Ne.symm hz)
        refine Or.inr (le_antisymm ?_ ?_)
        · exact le_of_not_gt (fun hgt => (hlt c a hm' hgt).ne h.symm)
        · exact le_of_not_gt (fun hgt => (hlt a c hm' hgt).ne h)
    · rintro (hz | hac)
      · rw [hempty c hz, hempty a hz]
      · exact heq a c hac
  · simpa [he, f] using (rectangle_moments hm hN).1
  · intro a
    dsimp only
    obtain ⟨h2, h4, h6⟩ := rectangle_moments hm hN
    have hi4 := (rectangle_inv_pow hm hN 4 (by decide)).1
    have hi6 := (rectangle_inv_pow hm hN 6 (by decide)).1
    let g (p : ℝ × ℝ) := f a p - f 0 p + a ^ 2 * ((p.1 + p.2) ^ 4)⁻¹
    have hi : IntegrableOn g (Ioo (0 : ℝ) m ×ˢ Ioi N) volPair := ((hf a).sub (hf 0)).add (hi4.const_mul _)
    have hcalc (p : ℝ × ℝ) (hp : p ∈ (Ioo (0 : ℝ) m ×ˢ Ioi N)) :
        g p = a ^ 4 / ((p.1 + p.2) ^ 4 * ((p.1 + p.2) ^ 2 + a ^ 2)) := by
      have h := hpos p hp
      have hd : 0 < (p.1 + p.2) ^ 2 + a ^ 2 := by positivity
      dsimp [g, f]
      simp only [zero_pow (by decide : 2 ≠ 0), add_zero]
      field_simp [h.ne', hd.ne']
      <;> ring
    have hv : (∫ p in (Ioo (0 : ℝ) m ×ˢ Ioi N), g p ∂volPair) =
        E a - Real.log (1 + m / N) + a ^ 2 * (((N ^ 2)⁻¹ - ((N + m) ^ 2)⁻¹) / 6) := by
      calc
        _ = (∫ p in Ioo (0 : ℝ) m ×ˢ Ioi N, f a p - f 0 p ∂volPair) +
            (∫ p : ℝ × ℝ in Ioo (0 : ℝ) m ×ˢ Ioi N, a ^ 2 * ((p.1 + p.2) ^ 4)⁻¹ ∂volPair) :=
          integral_add ((hf a).sub (hf 0)) (hi4.const_mul (a ^ 2))
        _ = _ := by
          rw [integral_sub (hf a) (hf 0), integral_const_mul, ← he a, h4]
          simp only [f, zero_pow (by decide : 2 ≠ 0), add_zero, h2]
    rw [← hv]
    refine ⟨setIntegral_nonneg (f := g) hs (fun p hp => by rw [hcalc p hp]; positivity), ?_⟩
    rw [← h6, ← integral_const_mul]
    refine setIntegral_mono_on hi (hi6.const_mul _) hs (fun p hp => ?_)
    rw [hcalc p hp, show |a| ^ 4 = a ^ 4 by
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, pow_mul, sq_abs], ← div_eq_mul_inv]
    apply div_le_div_of_nonneg_left (by positivity) (pow_pos (hpos p hp) 6)
    calc
      (p.1 + p.2) ^ 6 = (p.1 + p.2) ^ 4 * (p.1 + p.2) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg a)) (by positivity)

end D5.S3.Analytic.Fourier.CauchyCornerTailMoment
