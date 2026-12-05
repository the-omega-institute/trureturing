/- GID: D5/S3/Analytic/MomentMinors/MultibandCriticalSupport
   generality: I
   mirror-B: D5/B/S3/Analytic/MomentMinors/MultibandCriticalSupport
   mirror-E: none(waiver:multiband-critical-support)
   anchors: []
   utility: none
   digest: The optimal uniform support width for bounded integer tests of multiband Gram positivity. -/
import D5.S3.Analytic.MomentMinors.MultibandProbePositivity
import D5.S3.Quantum.Information.StrongSubadditivity.Physlib.ForMathlib.HermitianMat.Inner
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Function.L2Space

/-! # Critical support width for the finite multiband probe criterion -/

namespace D5.S3.Analytic.MomentMinors.MultibandCriticalSupport

noncomputable section

open MeasureTheory Set Filter
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace

open D5.S3.Analytic.MomentMinors.ThreeBandProbePositivity
open D5.S3.Analytic.MomentMinors.MultibandProbePositivity

private theorem continuous_correlation {u : ℝ → ℂ} (hu : MemLp u 2 volume) :
    Continuous (correlation u) := by
  let translation (s : ℝ) : C(ℝ, ℝ) := ⟨fun x => x + s, continuous_id.add continuous_const⟩
  have hTranslation : Continuous translation := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous fun p : ℝ × ℝ => p.2 + p.1
    fun_prop
  have hMeasure (s : ℝ) : MeasurePreserving (translation s) volume volume :=
    measurePreserving_add_right volume s
  let f := hu.toLp u
  let shift (s : ℝ) := Lp.compMeasurePreserving (translation s) (hMeasure s) f
  have hShift : Continuous shift :=
    continuous_const.compMeasurePreservingLp hTranslation hMeasure (by norm_num)
  have hEq (s : ℝ) : correlation u s = ⟪f, shift s⟫_ℂ := by
    rw [L2.inner_def, correlation]
    apply integral_congr_ae
    filter_upwards [hu.coeFn_toLp, Lp.coeFn_compMeasurePreserving f (hMeasure s),
      (hMeasure s).quasiMeasurePreserving.ae_eq_comp hu.coeFn_toLp] with x hx hy hz
    rw [RCLike.inner_apply', show f x = u x from hx, show shift s x = f (translation s x) from hy,
      show f (translation s x) = u (translation s x) from hz]
    rfl
  rw [funext hEq]
  exact continuous_const.inner hShift

private theorem continuous_gram_spacing {u : ℝ → ℂ} (hu : MemLp u 2 volume)
    {n : ℕ} (q : ℕ) (a : ℤ → ℂ) (t : Fin n → ℝ) :
    Continuous (fun L => gram u L q a t) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  change Continuous fun L : ℝ =>
    (∑ l ∈ Finset.Icc (-(q : ℤ)) q, a l * correlation u (t j - t i - (l : ℝ) * L)) /
      (normalization u : ℂ)
  exact (continuous_finsetSum _ fun l _ => continuous_const.mul <|
    (continuous_correlation hu).comp (by fun_prop)).div_const _

private theorem nonzero_lattice_correlation {u : ℝ → ℂ} (hu : MemLp u 2 volume)
    {L w b : ℝ} (hL : 0 < L) (hw : w ≤ L)
    (hsupp : ∀ᵐ x : ℝ, x ∉ Set.Icc b (b + w) → u x = 0)
    (d : ℤ) (hd : d ≠ 0) : correlation u ((d : ℝ) * L) = 0 := by
  have hClosed : IsClosed {s : ℝ | correlation u ((d : ℝ) * s) = 0} :=
    isClosed_singleton.preimage ((continuous_correlation hu).comp (by fun_prop))
  have hAbove : Set.Ioi L ⊆ {s : ℝ | correlation u ((d : ℝ) * s) = 0} := by
    intro s hs
    have hs' : L < s := hs
    have hAbs : (1 : ℝ) ≤ |(d : ℝ)| := by exact_mod_cast Int.one_le_abs hd
    apply correlation_eq_zero_of_width hsupp
    rw [abs_mul, abs_of_pos (hL.trans hs')]
    exact (hw.trans_lt hs').trans_le (by simpa using mul_le_mul_of_nonneg_right hAbs (hL.trans hs').le)
  exact closure_minimal hAbove hClosed (show L ∈ closure (Set.Ioi L) by rw [closure_Ioi]; exact Set.mem_Ici.mpr (le_refl L))

private theorem lattice_gram_at_critical_width {u : ℝ → ℂ}
    (hu : MemLp u 2 volume) (hU : 0 < normalization u) {L w b : ℝ} (hL : 0 < L)
    (hw : w ≤ L) (hsupp : ∀ᵐ x : ℝ, x ∉ Set.Icc b (b + w) → u x = 0)
    (q : ℕ) (a : ℤ → ℂ) (ha : ∀ j, (q : ℤ) < |j| → a j = 0) {n : ℕ}
    (sites : Fin n → ℤ) : gram u L q a (fun i => (sites i : ℝ) * L) = sectionMatrix a sites := by
  ext i j
  let d := sites j - sites i
  change kernel u L q a ((sites j : ℝ) * L - (sites i : ℝ) * L) = a d
  have hN : (normalization u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hU.ne'
  have hlag (l : ℤ) : (sites j : ℝ) * L - (sites i : ℝ) * L - (l : ℝ) * L =
      ((d - l : ℤ) : ℝ) * L := by
    dsimp [d]
    push_cast
    ring
  unfold kernel
  simp_rw [hlag]
  rw [Finset.sum_eq_single d]
  · simp [correlation_zero, hN]
  · intro l _ hl
    rw [nonzero_lattice_correlation hu hL hw hsupp (d - l) (sub_ne_zero.mpr hl.symm), mul_zero]
  · intro hd
    have hd' : (q : ℤ) < |d| := by
      by_contra! h
      exact hd (Finset.mem_Icc.mpr (abs_le.mp h))
    rw [ha d hd', zero_mul]

/-- The bounded integer criterion holds when the support width is at most the spacing. -/
theorem all_probes_posSemidef_iff_bounded_patterns_at_critical_width {n : ℕ} (hn : 0 < n)
    {u : ℝ → ℂ} (hu : MemLp u 2 volume) (hU : 0 < normalization u)
    {L w b : ℝ} (hL : 0 < L) (hw : w ≤ L)
    (hsupp : ∀ᵐ x : ℝ, x ∉ Set.Icc b (b + w) → u x = 0)
    (q : ℕ) (a : ℤ → ℂ) (ha : ∀ j, (q : ℤ) < |j| → a j = 0)
    (hconj : ∀ j, a (-j) = conj (a j)) :
    (∀ t : Fin n → ℝ, (gram u L q a t).PosSemidef) ↔
      (∀ p : Fin n → ℤ, p ⟨0, hn⟩ = 0 → StrictMono p →
        (∀ i j : Fin n, j.val = i.val + 1 → p j - p i ≤ (q : ℤ) + 1) →
        (sectionMatrix a p).PosSemidef) := by
  constructor
  · intro h p _ _ _
    rw [← lattice_gram_at_critical_width hu hU hL hw hsupp q a ha p]
    exact h _
  · intro h t
    have hClosed : IsClosed {s : ℝ | (gram u s q a t).PosSemidef} :=
      HermitianMat.Matrix.PosSemiDef_isClosed.preimage (continuous_gram_spacing hu q a t)
    have hAbove : Set.Ioi L ⊆ {s : ℝ | (gram u s q a t).PosSemidef} := by
      intro s hs
      have hs' : L < s := hs
      exact (all_probes_posSemidef_iff_bounded_patterns hn
        hu hU (hL.trans hs') (hw.trans_lt hs') hsupp q a ha hconj).2 h t
    exact closure_minimal hAbove hClosed (show L ∈ closure (Set.Ioi L) by rw [closure_Ioi]; exact Set.mem_Ici.mpr (le_refl L))

private def boxPulse (a d : ℝ) : ℝ → ℂ :=
  (Set.Ioc a (a + d)).indicator (fun _ => 1)

private def signedPulses (L d : ℝ) : ℝ → ℂ :=
  fun x => boxPulse 0 d x - boxPulse L d x

private theorem boxIntegral (a d : ℝ) (hd : 0 ≤ d) :
    (∫ x, boxPulse a d x) = (d : ℂ) := by
  rw [boxPulse, integral_indicator measurableSet_Ioc, setIntegral_const]
  simp [measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal hd]

private theorem pulses_memLp (L d : ℝ) : MemLp (signedPulses L d) 2 volume := by
  apply MemLp.sub
  all_goals
    exact memLp_indicator_const _ measurableSet_Ioc.nullMeasurableSet _
      (.inr (by simp [Real.volume_Ioc]))

private theorem pulses_support {L d : ℝ} (hL : 0 < L) :
    ∀ x ∉ Set.Icc 0 (L + d), signedPulses L d x = 0 := by
  intro x hx
  have h1 : x ∉ Set.Ioc 0 d := fun h =>
    hx ⟨h.1.le, by linarith [h.2]⟩
  have h2 : x ∉ Set.Ioc L (L + d) := fun h =>
    hx ⟨hL.le.trans h.1.le, h.2⟩
  simp [signedPulses, boxPulse, h1, h2]

private theorem pulses_correlation_zero {L d : ℝ} (hd : 0 < d) (hdL : d < L) :
    correlation (signedPulses L d) 0 = (2 * d : ℝ) := by
  have hPointwise (x : ℝ) :
      conj (signedPulses L d x) * signedPulses L d (x + 0) =
        boxPulse 0 d x + boxPulse L d x := by
    by_cases h1 : x ∈ Set.Ioc 0 d
    · have h2 : x ∉ Set.Ioc L (L + d) := fun h => by linarith [h1.2, h.1]
      simp [signedPulses, boxPulse, h1, h2]
    · by_cases h2 : x ∈ Set.Ioc L (L + d)
      · simp [signedPulses, boxPulse, h1, h2]
      · simp [signedPulses, boxPulse, h1, h2]
  have hInt (a : ℝ) : Integrable (boxPulse a d) := by
    apply (integrable_indicator_iff measurableSet_Ioc).2
    exact integrableOn_const (by simp [Real.volume_Ioc])
  simp_rw [correlation, hPointwise]
  rw [integral_add (hInt 0) (hInt L), boxIntegral 0 d hd.le, boxIntegral L d hd.le]
  push_cast
  ring

private theorem pulses_correlation_step {L d : ℝ} (hd : 0 < d) (hdL : d < L) :
    correlation (signedPulses L d) L = -(d : ℂ) := by
  have hPointwise (x : ℝ) :
      conj (signedPulses L d x) * signedPulses L d (x + L) = -boxPulse 0 d x := by
    by_cases h1 : x ∈ Set.Ioc 0 d
    · have h2 : x ∉ Set.Ioc L (L + d) := fun h => by linarith [h1.2, h.1]
      have h3 : x + L ∉ Set.Ioc 0 d := fun h => by linarith [h1.1, h.2]
      have h4 : x + L ∈ Set.Ioc L (L + d) := ⟨by linarith [h1.1], by linarith [h1.2]⟩
      simp [signedPulses, boxPulse, h1, h2, h3, h4]
    · by_cases h2 : x ∈ Set.Ioc L (L + d)
      · have h3 : x + L ∉ Set.Ioc 0 d := fun h => by linarith [h2.1, h.2]
        have h4 : x + L ∉ Set.Ioc L (L + d) := fun h => by linarith [h2.1, h.2]
        simp [signedPulses, boxPulse, h1, h2, h3, h4]
      · simp [signedPulses, boxPulse, h1, h2]
  simp_rw [correlation, hPointwise, integral_neg, boxIntegral 0 d hd.le]

private def threeUnitBands (j : ℤ) : ℂ := if |j| ≤ 1 then 1 else 0

private theorem unit_sections_psd (p : Fin 2 → ℤ) (hp0 : p 0 = 0) (hp : StrictMono p)
    (hgap : ∀ i j : Fin 2, j.val = i.val + 1 → p j - p i ≤ (1 : ℤ) + 1) :
    (sectionMatrix threeUnitBands p).PosSemidef := by
  have hp1 : 0 < p 1 := by simpa only [hp0] using hp (show (0 : Fin 2) < 1 by decide)
  have hp2 : p 1 ≤ 2 := by simpa [hp0] using hgap 0 1 (by decide)
  have hCases : p 1 = 1 ∨ p 1 = 2 := by omega
  rcases hCases with h1 | h2
  · have hEq : sectionMatrix threeUnitBands p =
        Matrix.vecMulVec (fun _ : Fin 2 => (1 : ℂ)) (star (fun _ : Fin 2 => (1 : ℂ))) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [sectionMatrix, threeUnitBands, Matrix.vecMulVec, hp0, h1]
    rw [hEq]
    exact Matrix.posSemidef_vecMulVec_self_star _
  · have hEq : sectionMatrix threeUnitBands p = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [sectionMatrix, threeUnitBands, Matrix.one_apply, hp0, h2]
    rw [hEq]
    exact Matrix.PosSemidef.one

private theorem unit_kernels {L d : ℝ} (hd : 0 < d) (hdL : d < L) :
    let u := signedPulses L d
    normalization u = 2 * d ∧ kernel u L 1 threeUnitBands 0 = 0 ∧
      kernel u L 1 threeUnitBands L = ((1 / 2 : ℝ) : ℂ) ∧
      kernel u L 1 threeUnitBands (-L) = ((1 / 2 : ℝ) : ℂ) := by
  let u := signedPulses L d
  have hL : 0 < L := hd.trans hdL
  have hzero : correlation u 0 = (2 * d : ℝ) := pulses_correlation_zero hd hdL
  have hnorm : normalization u = 2 * d := by
    rw [correlation_zero] at hzero
    exact Complex.ofReal_inj.mp hzero
  have hstep : correlation u L = -(d : ℂ) := pulses_correlation_step hd hdL
  have hneg : correlation u (-L) = -(d : ℂ) := by
    rw [correlation_neg, hstep]
    simp
  have hwidth : L + d < |L + L| := by
    rw [abs_of_pos (by positivity)]
    linarith
  have hsupp : ∀ᵐ x : ℝ, x ∉ Set.Icc 0 (0 + (L + d)) → u x = 0 :=
    Eventually.of_forall (by simpa only [zero_add] using pulses_support (d := d) hL)
  have htwo : correlation u (L + L) = 0 := correlation_eq_zero_of_width hsupp hwidth
  have hmTwo : correlation u (-L - L) = 0 := by
    rw [show -L - L = -(L + L) by ring, correlation_neg, htwo]
    simp
  have hBands : Finset.Icc (-(1 : ℤ)) 1 = {(-1 : ℤ), 0, 1} := by decide
  have hD : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  have kernelFormula (s : ℝ) : kernel u L 1 threeUnitBands s =
      (correlation u (s + L) + correlation u s + correlation u (s - L)) /
        (normalization u : ℂ) := by
    unfold kernel
    norm_num [hBands, threeUnitBands, sub_neg_eq_add, Finset.sum_insert, Finset.sum_pair, add_assoc]
  refine ⟨hnorm, ?_, ?_, ?_⟩
  · rw [kernelFormula, zero_add, zero_sub, hstep, hneg, hzero, hnorm]
    push_cast
    have hz : -(d : ℂ) + 2 * (d : ℂ) + -(d : ℂ) = 0 := by ring
    rw [hz, zero_div]
  · rw [kernelFormula, sub_self, htwo, hstep, hzero, hnorm]
    push_cast
    field_simp
    ring
  · rw [kernelFormula, neg_add_cancel, hzero, hneg, hmTwo, hnorm]
    push_cast
    field_simp
    ring

/-- Every larger width admits a radius-one kernel that defeats the two-probe criterion. -/
theorem bounded_pattern_test_fails_above_spacing {L w : ℝ} (hL : 0 < L) (hw : L < w) :
    ∃ (u : ℝ → ℂ) (a : ℤ → ℂ),
      MemLp u 2 volume ∧ 0 < normalization u ∧
      (∀ᵐ x : ℝ, x ∉ Set.Icc 0 w → u x = 0) ∧ a 0 = 1 ∧
      (∀ j, (1 : ℤ) < |j| → a j = 0) ∧ (∀ j, a (-j) = conj (a j)) ∧
      (∀ p : Fin 2 → ℤ, p 0 = 0 → StrictMono p →
        (∀ i j : Fin 2, j.val = i.val + 1 → p j - p i ≤ (1 : ℤ) + 1) →
        (sectionMatrix a p).PosSemidef) ∧
      ∃ t : Fin 2 → ℝ, ¬ (gram u L 1 a t).PosSemidef := by
  let d := min (L / 2) ((w - L) / 2)
  have hd : 0 < d := by dsimp [d]; exact lt_min (by linarith) (by linarith)
  have hdL : d < L := by linarith [min_le_left (L / 2) ((w - L) / 2)]
  have hw' : L + d ≤ w := by linarith [min_le_right (L / 2) ((w - L) / 2)]
  let u := signedPulses L d
  obtain ⟨hnorm, hzero, hpos, hneg⟩ := unit_kernels hd hdL
  change normalization u = _ at hnorm
  change kernel u L 1 threeUnitBands 0 = _ at hzero
  change kernel u L 1 threeUnitBands L = _ at hpos
  change kernel u L 1 threeUnitBands (-L) = _ at hneg
  refine ⟨u, threeUnitBands, pulses_memLp L d, by rw [hnorm]; positivity, ?_, ?_, ?_, ?_,
    unit_sections_psd, ?_⟩
  · apply Eventually.of_forall
    intro x hx
    apply pulses_support hL
    exact fun h => hx ⟨h.1, h.2.trans hw'⟩
  · norm_num [threeUnitBands]
  · intro j hj
    simp [threeUnitBands, not_le.mpr hj]
  · intro j
    simp only [threeUnitBands, abs_neg]
    split_ifs <;> simp
  · let t : Fin 2 → ℝ := ![0, L]
    refine ⟨t, fun h => ?_⟩
    have hGram : gram u L 1 threeUnitBands t =
        Matrix.of (fun i j : Fin 2 => if i = j then 0 else ((1 / 2 : ℝ) : ℂ)) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [gram, t, hzero, hpos, hneg, Matrix.of_apply]
    rw [hGram] at h
    let v : Fin 2 → ℂ := ![1, -1]
    have hv := (Complex.nonneg_iff.mp (h.dotProduct_mulVec_nonneg v)).1
    norm_num [dotProduct, Matrix.mulVec, v, Fin.sum_univ_two, Matrix.of_apply,
      Pi.star_apply, Complex.star_def, Complex.mul_re] at hv

end

end D5.S3.Analytic.MomentMinors.MultibandCriticalSupport
