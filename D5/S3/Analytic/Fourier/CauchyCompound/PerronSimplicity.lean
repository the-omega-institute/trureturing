/- GID: D5/S3/Analytic/Fourier/CauchyCompound/PerronSimplicity
   generality: G
   mirror-B: D5/B/S3/Analytic/Fourier/CauchyCompound/PerronSimplicity
   mirror-E: none(waiver:symbolic-proof-no-numeric-artifact)
   anchors: []
   utility: none
   digest: Peripheral simplicity and the invariant spectral gap of the continued Cauchy compound. -/

import D5.S3.Analytic.Fourier.CauchyCompoundOperator

/-! The continued compound splits into its simple peripheral eigenline and
the invariant kernel of its left Perron functional, with a strict spectral gap. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.Fourier.CauchyCompound.PerronSimplicity

open MeasureTheory Set Filter
open CauchyCompoundMoment CauchyCompoundBounds CauchyCompoundOperator
open D5.S3.Arith.Lattices.HilbertSmith.CauchyDeterminant
open scoped ComplexConjugate ENNReal InnerProductSpace

noncomputable section

variable {k : ℕ}

private theorem pair_cone {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ℓ f : Lp ℂ 2 μ} (hℓ : ∀ᵐ X ∂μ, (ℓ X).im = 0 ∧ 0 < (ℓ X).re)
    (hf : f ∈ realPositiveCone μ) : ⟪ℓ, f⟫_ℂ = 0 → f = 0 := by
  intro hzero
  have hint := L2.integrable_inner (𝕜 := ℂ) ℓ f
  have hpoint : ∀ᵐ X ∂μ, (⟪ℓ X, f X⟫_ℂ).re = (f X).re * (ℓ X).re := by
    filter_upwards [hℓ] with X hX
    simp [RCLike.inner_apply, Complex.mul_re, hX.1]
  have hnonneg : 0 ≤ᵐ[μ] (fun X => (⟪ℓ X, f X⟫_ℂ).re) := by
    filter_upwards [hpoint, hℓ, hf] with X hX hℓX hfX
    exact hX ▸ mul_nonneg hfX.2 hℓX.2.le
  have hintzero : (∫ X, (⟪ℓ X, f X⟫_ℂ).re ∂μ) = 0 := by
    change (∫ X, RCLike.re (⟪ℓ X, f X⟫_ℂ) ∂μ) = 0
    rw [integral_re hint, ← L2.inner_def, hzero, map_zero]
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnonneg hint.re).mp hintzero,
    hpoint, hℓ, hf] with X hz hX hℓX hfX
  change (⟪ℓ X, f X⟫_ℂ).re = 0 at hz
  exact Complex.ext ((mul_eq_zero.mp (hX.symm.trans hz)).resolve_right hℓX.2.ne') hfX.1

private theorem pair_adjoint {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} {ℓ : Lp ℂ 2 μ} {r : ℝ}
    (hℓ : T.adjoint ℓ = (r : ℂ) • ℓ) (f : Lp ℂ 2 μ) :
    ⟪ℓ, T f⟫_ℂ = (r : ℂ) * ⟪ℓ, f⟫_ℂ := by
  rw [← T.adjoint_inner_left, hℓ, inner_smul_left, Complex.conj_ofReal]

private theorem ae_constant_phase {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : α → ℂ} (hF : Integrable F μ)
    (hnorm : ‖∫ X, F X ∂μ‖ = ∫ X, ‖F X‖ ∂μ)
    (hzero : (∫ X, F X ∂μ) ≠ 0) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ ∀ᵐ X ∂μ, a * F X = (‖F X‖ : ℂ) := by
  let w := ∫ X, F X ∂μ
  let a := conj w / (‖w‖ : ℂ)
  have hw : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hzero)
  have ha : ‖a‖ = 1 := by
    change ‖conj w / (‖w‖ : ℂ)‖ = 1
    rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hzero)]
  have haw : a * w = (‖w‖ : ℂ) := by
    change (conj w / (‖w‖ : ℂ)) * w = _
    rw [div_mul_eq_mul_div, Complex.conj_mul', pow_two, mul_div_cancel_right₀ _ hw]
  have hrot : Integrable (fun X => a * F X) μ := hF.const_mul a
  have hnn (X : α) : 0 ≤ ‖F X‖ - (a * F X).re := by
    apply sub_nonneg.mpr
    simpa only [norm_mul, ha, one_mul] using Complex.re_le_norm (a * F X)
  have hz : (∫ X, (‖F X‖ - (a * F X).re) ∂μ) = 0 := by
    change (∫ X, (‖F X‖ - RCLike.re (a * F X)) ∂μ) = 0
    rw [integral_sub hF.norm hrot.re, integral_re hrot,
      integral_const_mul, show (a * ∫ X, F X ∂μ) = (‖w‖ : ℂ) from haw,
      RCLike.re_to_complex, Complex.ofReal_re]
    exact sub_eq_zero.mpr hnorm.symm
  refine ⟨a, ha, ?_⟩
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hnn)
    (hF.norm.sub hrot.re)).mp hz] with X hX
  have hre : (a * F X).re = ‖F X‖ := (sub_eq_zero.mp hX).symm
  have him : (a * F X).im = 0 := by
    apply Complex.abs_re_eq_norm.mp
    rw [hre, abs_of_nonneg (norm_nonneg _), norm_mul, ha, one_mul]
  exact Complex.ext hre him

private theorem eigenvector_phase {N m b : ℝ} (hk : 0 < k) (hN : 0 < N)
    (hm : 0 < m) (hb : b ∈ Icc (-N) N)
    {z : ℂ} {f ℓ : Lp ℂ 2 (compoundMeasure k m)}
    (hf : f ≠ 0)
    (heig : continuedCauchyCompoundOp k hN hm hb f = z • f)
    (hleig : (continuedCauchyCompoundOp k hN hm hb).adjoint ℓ = (‖z‖ : ℂ) • ℓ)
    (hℓ : ∀ᵐ X ∂compoundMeasure k m, (ℓ X).im = 0 ∧ 0 < (ℓ X).re)
    (hz : z ≠ 0) :
    ∃ g : Lp ℂ 2 (compoundMeasure k m), ∃ a : ℂ, ‖a‖ = 1 ∧ a • f = g ∧
      continuedCauchyCompoundOp k hN hm hb g = (‖z‖ : ℂ) • g ∧
      (∀ᵐ X ∂compoundMeasure k m, (g X).im = 0 ∧ 0 < (g X).re) := by
  let μ := compoundMeasure k m
  let T := continuedCauchyCompoundOp k hN hm hb
  obtain ⟨g, hg₀, hg, hgpos, hdeficit⟩ :=
    continuedCauchyCompoundOp_modulus_subinvariant hk hN hm hb hf heig
  have hgeig : T g = (‖z‖ : ℂ) • g := by
    apply sub_eq_zero.mp
    apply pair_cone hℓ hdeficit
    rw [inner_sub_right, pair_adjoint hleig, inner_smul_right, sub_self]
  have hgstrict : ∀ᵐ X ∂μ, (g X).im = 0 ∧ 0 < (g X).re := by
    have ht := continuedCauchyCompoundOp_improvesCone hk hN hm hb hgpos hg₀
    rw [hgeig] at ht
    filter_upwards [ht, Lp.coeFn_smul (‖z‖ : ℂ) g, hgpos] with X hX hsmul hpos
    have hprod : 0 < ‖z‖ * (g X).re := by
      have hre := hX.2
      rwa [hsmul, Pi.smul_apply, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero] at hre
    exact ⟨hpos.1, pos_of_mul_pos_right hprod (norm_nonneg _)⟩
  have hch : ∀ᵐ U ∂μ, U ∈ orderedChamber m :=
    ae_restrict_mem (orderedChamber_open m).measurableSet
  have hK := continuedCauchyCompound_memLp (k := k) hN hm hb
  have hsq := (memLp_two_iff_integrable_sq_norm hK.aestronglyMeasurable).mp hK
  have hrows : ∀ᵐ U ∂μ, U ∈ orderedChamber m ∧
      Integrable (fun X => (continuedCauchyCompound N b U X : ℂ) * f X) μ ∧
      Integrable (fun X => (continuedCauchyCompound N b U X : ℂ) * g X) μ ∧
      (∫ X, (continuedCauchyCompound N b U X : ℂ) * f X ∂μ) = z * f U ∧
      (∫ X, (continuedCauchyCompound N b U X : ℂ) * g X ∂μ) = (‖z‖ : ℂ) * g U ∧
      g U = (‖f U‖ : ℂ) ∧ 0 < (g U).re := by
    have hrowf := continuedCauchyCompoundOp_ae hN hm hb f
    have hrowg := continuedCauchyCompoundOp_ae hN hm hb g
    rw [heig] at hrowf
    erw [hgeig] at hrowg
    filter_upwards [hch, hK.aestronglyMeasurable.prodMk_left, hsq.prod_right_ae,
      hrowf, hrowg, Lp.coeFn_smul z f, Lp.coeFn_smul (‖z‖ : ℂ) g, hg, hgstrict]
      with U hU hmeas hint hrf hrg hsf hsg hmod hpos
    have hLp := (memLp_two_iff_integrable_sq_norm hmeas).mpr hint
    exact ⟨hU, hLp.integrable_mul (Lp.memLp f), hLp.integrable_mul (Lp.memLp g),
      hrf.symm.trans hsf, hrg.symm.trans hsg, hmod, hpos.2⟩
  have : (ae μ).NeBot := ae_neBot.mpr fun hzero => by
    apply hg₀
    apply Lp.eq_zero_iff_ae_eq_zero.mpr
    change (g : (Fin k → ℝ) → ℂ) =ᵐ[μ] 0
    rw [hzero, ae_zero]
    exact Filter.eventually_bot
  obtain ⟨U, hU, hintf, hintg, hrowf, hrowg, hmod, hpos⟩ := hrows.exists
  let K := fun X => continuedCauchyCompound N b U X
  have hKpos : ∀ᵐ X ∂μ, 0 < K X := hch.mono fun X hX =>
    continuedCauchyCompound_pos hk hN hm hb hU hX
  have hn : ‖∫ X, (K X : ℂ) * f X ∂μ‖ = ∫ X, ‖(K X : ℂ) * f X‖ ∂μ := by
    calc
      _ = ‖z‖ * ‖f U‖ := by rw [hrowf, norm_mul]
      _ = (∫ X, (K X : ℂ) * g X ∂μ).re := by rw [hrowg, hmod, ← Complex.ofReal_mul]; rfl
      _ = _ := by
        rw [← RCLike.re_to_complex, ← integral_re hintg]
        apply integral_congr_ae
        filter_upwards [hg, hKpos] with X hX hKX
        change ((K X : ℂ) * g X).re = ‖(K X : ℂ) * f X‖
        rw [hX, ← Complex.ofReal_mul, Complex.ofReal_re, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hKX.le]
  have hw₀ : (∫ X, (K X : ℂ) * f X ∂μ) ≠ 0 := by
    rw [hrowf]
    exact mul_ne_zero hz (by intro h; simp [hmod, h] at hpos)
  obtain ⟨a, ha, hphase⟩ := ae_constant_phase hintf hn hw₀
  refine ⟨g, a, ha, Lp.ext ?_, hgeig, hgstrict⟩
  filter_upwards [hphase, hg, hKpos, Lp.coeFn_smul a f] with X hX hmodX hKX hsmul
  rw [hsmul, Pi.smul_apply, smul_eq_mul, hmodX]
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hKX.ne')
  change a * ((K X : ℂ) * f X) = (‖(K X : ℂ) * f X‖ : ℂ) at hX
  rw [← mul_assoc, mul_comm a (K X : ℂ), mul_assoc, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hKX.le, Complex.ofReal_mul] at hX
  exact hX

private theorem peripheral_pairing {N m b : ℝ} (hk : 0 < k) (hN : 0 < N)
    (hm : 0 < m) (hb : b ∈ Icc (-N) N)
    {z : ℂ} {f ℓ : Lp ℂ 2 (compoundMeasure k m)} {r : ℝ}
    (hr : 0 < r) (hrz : ‖z‖ = r) (hf : f ≠ 0)
    (heig : continuedCauchyCompoundOp k hN hm hb f = z • f)
    (hleig : (continuedCauchyCompoundOp k hN hm hb).adjoint ℓ = (r : ℂ) • ℓ)
    (hℓ : ∀ᵐ X ∂compoundMeasure k m, (ℓ X).im = 0 ∧ 0 < (ℓ X).re) :
    z = (r : ℂ) ∧ ⟪ℓ, f⟫_ℂ ≠ 0 := by
  have hz : z ≠ 0 := fun h => hr.ne' (by simpa [h] using hrz.symm)
  obtain ⟨g, a, ha, haf, hgeig, hgpos⟩ :=
    eigenvector_phase hk hN hm hb hf heig (by rw [hrz]; exact hleig) hℓ hz
  have ha₀ : a ≠ 0 := norm_ne_zero_iff.mp (ha.trans_ne one_ne_zero)
  have hg₀ : g ≠ 0 := haf ▸ smul_ne_zero ha₀ hf
  have hpair : ⟪ℓ, f⟫_ℂ ≠ 0 := by
    intro h
    apply hg₀
    apply pair_cone hℓ (hgpos.mono fun _ hX => ⟨hX.1, hX.2.le⟩)
    rw [← haf, inner_smul_right, h, mul_zero]
  refine ⟨mul_right_cancel₀ hpair ?_, hpair⟩
  rw [← inner_smul_right, ← heig, pair_adjoint hleig]

/-- The positive real radius is the unique peripheral spectral value.
Its generalized eigenspace at each positive order is the complex span of the
positive right Perron vector, which pairs nontrivially with the left one. -/
theorem continuedCauchyCompoundOp_perronSimple {N m b : ℝ} (hk : 0 < k)
    (hN : 0 < N) (hm : 0 < m) (hb : b ∈ Icc (-N) N) :
    let T := continuedCauchyCompoundOp k hN hm hb
    let r := (spectralRadius ℂ T).toReal
    0 < r ∧ (∀ z : ℂ, z ∈ spectrum ℂ T ∧ ‖z‖ = r ↔ z = (r : ℂ)) ∧
    ∃ u ℓ : Lp ℂ 2 (compoundMeasure k m),
      T u = (r : ℂ) • u ∧ T.adjoint ℓ = (r : ℂ) • ℓ ∧
      (∀ᵐ X ∂compoundMeasure k m, (u X).im = 0 ∧ 0 < (u X).re) ∧
      (∀ᵐ X ∂compoundMeasure k m, (ℓ X).im = 0 ∧ 0 < (ℓ X).re) ∧
      ⟪ℓ, u⟫_ℂ ≠ 0 ∧
      ∀ (n : ℕ) (f : Lp ℂ 2 (compoundMeasure k m)),
        ((T - (r : ℂ) • 1) ^ (n + 1)) f = 0 ↔ ∃ c : ℂ, f = c • u := by
  intro T r
  obtain ⟨hr, u, ℓ, hu, -, hueig, hℓeig, hupos, hℓpos⟩ :=
    continuedCauchyCompoundOp_positivePerronPair hk hN hm hb
  have hu₀ : u ≠ 0 := by
    intro h
    simp [h] at hu
  have hrnorm : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hper (z : ℂ) (f : Lp ℂ 2 (compoundMeasure k m)) (hz : ‖z‖ = r)
      (hf : f ≠ 0) (heig : T f = z • f) : z = (r : ℂ) ∧ ⟪ℓ, f⟫_ℂ ≠ 0 :=
    peripheral_pairing hk hN hm hb hr hz hf heig hℓeig hℓpos
  refine ⟨hr, ?_, u, ℓ, hueig, hℓeig, hupos, hℓpos, (hper _ u hrnorm hu₀ hueig).2, ?_⟩
  · intro z
    constructor
    · rintro ⟨hz, hnorm⟩
      have hz₀ : z ≠ 0 := fun h => hr.ne' (by simpa [h] using hnorm.symm)
      have hcompact := continuedCauchyCompoundOp_isCompact (k := k) hN hm hb
      obtain ⟨f, hf⟩ := (hcompact.hasEigenvalue_iff_mem_spectrum hz₀ |>.mpr hz)
        |>.exists_hasEigenvector
      exact (hper z f hnorm hf.2 hf.apply_eq_smul).1
    · rintro rfl
      refine ⟨?_, hrnorm⟩
      apply ((continuedCauchyCompoundOp_isCompact hN hm hb).hasEigenvalue_iff_mem_spectrum
        (Complex.ofReal_ne_zero.mpr hr.ne')).mp
      exact Module.End.hasEigenvalue_of_hasEigenvector <|
        Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr hueig, hu₀⟩
  · have hpair := (hper _ u hrnorm hu₀ hueig).2
    let D := T - (r : ℂ) • 1
    have hD (f : Lp ℂ 2 (compoundMeasure k m)) : D f = 0 ↔ T f = (r : ℂ) • f := by
      change (T f - (r : ℂ) • f = 0) ↔ _
      exact sub_eq_zero
    have hDu := (hD u).mpr hueig
    have hker (f : Lp ℂ 2 (compoundMeasure k m)) (hf : D f = 0) : ∃ c : ℂ, f = c • u := by
      let c := ⟪ℓ, f⟫_ℂ / ⟪ℓ, u⟫_ℂ
      refine ⟨c, sub_eq_zero.mp ?_⟩
      by_contra hne
      have hDf : D (f - c • u) = 0 := by rw [map_sub, map_smul, hf, hDu, smul_zero, sub_zero]
      have horth : ⟪ℓ, f - c • u⟫_ℂ = 0 := by
        rw [inner_sub_right, inner_smul_right]
        exact sub_eq_zero.mpr (div_mul_cancel₀ _ hpair).symm
      exact (hper _ _ hrnorm hne ((hD _).mp hDf)).2 horth
    have hpairD (f : Lp ℂ 2 (compoundMeasure k m)) : ⟪ℓ, D f⟫_ℂ = 0 := by
      change ⟪ℓ, T f - (r : ℂ) • f⟫_ℂ = 0
      rw [inner_sub_right, pair_adjoint hℓeig, inner_smul_right, sub_self]
    have hpowers (n : ℕ) (f : Lp ℂ 2 (compoundMeasure k m))
        (hf : (D ^ (n + 1)) f = 0) : D f = 0 := by
      induction n with
      | zero => simpa using hf
      | succ n ih =>
        have hn : D ((D ^ (n + 1)) f) = 0 := by
          simpa only [pow_succ', mul_apply_eq_comp] using hf
        obtain ⟨c, hc⟩ := hker _ hn
        have horth : ⟪ℓ, (D ^ (n + 1)) f⟫_ℂ = 0 := by
          rw [pow_succ', mul_apply_eq_comp]
          exact hpairD _
        rw [hc, inner_smul_right, mul_eq_zero] at horth
        exact ih (hc.trans (by rw [horth.resolve_right hpair, zero_smul]))
    intro n f
    change (D ^ (n + 1)) f = 0 ↔ _
    constructor
    · exact fun hf => hker f (hpowers n f hf)
    · rintro ⟨c, rfl⟩
      rw [pow_succ, mul_apply_eq_comp, map_smul, hDu, smul_zero, map_zero]

/-- A simple positive peripheral eigenline of a compact operator splits off continuously
using a normalized left eigenfunctional. The restriction to its kernel has smaller radius. -/
theorem compact_split_of_simple_peripheral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {T : E →L[ℂ] E} (hT : IsCompactOperator T)
    {u : E} {φ : E →L[ℂ] ℂ}
    (hr : 0 < (spectralRadius ℂ T).toReal) (hφu : φ u = 1)
    (hu : T u = ((spectralRadius ℂ T).toReal : ℂ) • u)
    (hφ : ∀ x, φ (T x) = ((spectralRadius ℂ T).toReal : ℂ) * φ x)
    (hper : ∀ z ∈ spectrum ℂ T, ‖z‖ = (spectralRadius ℂ T).toReal →
      z = ((spectralRadius ℂ T).toReal : ℂ))
    (hline : ∀ x, T x = ((spectralRadius ℂ T).toReal : ℂ) • x → ∃ c : ℂ, x = c • u) :
    ∃ hF : ∀ x ∈ φ.ker, T x ∈ φ.ker,
      let S := T.restrict hF
      IsClosed (φ.ker : Set E) ∧ IsCompactOperator S ∧
      spectralRadius ℂ S < spectralRadius ℂ T ∧
      ∃ e : (ℂ × φ.ker) ≃L[ℂ] E,
        (∀ c y, e (c, y) = c • u + (y : E)) ∧
        (∀ x, (e.symm x).1 = φ x) ∧
        (∀ c y, T (e (c, y)) = e (((spectralRadius ℂ T).toReal : ℂ) * c, S y)) := by
  let hF : ∀ x ∈ φ.ker, T x ∈ φ.ker := fun x hx => by
    change φ x = 0 at hx
    change φ (T x) = 0
    rw [hφ, hx, mul_zero]
  let S := T.restrict hF
  have hclosed := φ.isClosed_ker
  have hS : IsCompactOperator S := hT.restrict hF hclosed
  have hrad : 0 < spectralRadius ℂ T := pos_of_ne_zero (by
    intro h
    simp [h] at hr)
  refine ⟨hF, hclosed, hS, ?_, ?_⟩
  · change spectralRadius ℂ S < spectralRadius ℂ T
    rcases subsingleton_or_nontrivial φ.ker with htrivial | hnontrivial
    · have hzero : S = 0 := Subsingleton.elim _ _
      simpa only [hzero, spectrum.spectralRadius_zero] using hrad
    by_cases hzero : spectralRadius ℂ S = 0
    · simpa only [hzero] using hrad
    let : CompleteSpace φ.ker := hclosed.completeSpace_coe
    obtain ⟨z, hz, hnorm⟩ := spectrum.exists_nnnorm_eq_spectralRadius S
    have hz₀ : z ≠ 0 := by
      intro h
      exact hzero (by simpa [h] using hnorm.symm)
    obtain ⟨y, hy⟩ := ((hS.hasEigenvalue_iff_mem_spectrum hz₀).mpr hz).exists_hasEigenvector
    have hy₀ : (y : E) ≠ 0 := fun h => hy.2 (Subtype.ext h)
    have hTy : T (y : E) = z • (y : E) := congrArg Subtype.val hy.apply_eq_smul
    have hzT : z ∈ spectrum ℂ T := (hT.hasEigenvalue_iff_mem_spectrum hz₀).mp <|
      Module.End.hasEigenvalue_of_hasEigenvector <|
        Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr hTy, hy₀⟩
    rw [← hnorm]
    have hzle : (‖z‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ T := by
      rw [spectralRadius_eq_of_unital]
      exact le_iSup₂ (f := fun k _ => (‖k‖₊ : ℝ≥0∞)) z hzT
    refine lt_of_le_of_ne hzle fun heq => ?_
    have hnormT : ‖z‖ = (spectralRadius ℂ T).toReal := by
      simpa using congrArg ENNReal.toReal heq
    obtain ⟨c, hc⟩ := hline y (by simpa only [hper z hzT hnormT] using hTy)
    have hφy : φ y = 0 := y.property
    have hc₀ : c = 0 := by simpa [hc, hφu] using hφy
    exact hy₀ (by simp [hc, hc₀])
  · let toSpace := (ContinuousLinearMap.toSpanSingleton ℂ u).coprod φ.ker.subtypeL
    let residual := ((ContinuousLinearMap.id ℂ E) - φ.smulRight u).codRestrict φ.ker
      (fun x => by
        change φ (x - φ x • u) = 0
        simp [hφu])
    let toProd := φ.prod residual
    have hleft : Function.LeftInverse toProd toSpace := by
      rintro ⟨c, y⟩
      have hy : φ y = 0 := y.property
      have hcoord : φ (c • u + (y : E)) = c := by simp [hφu, hy]
      apply Prod.ext
      · exact hcoord
      · apply Subtype.ext
        change c • u + (y : E) - φ (c • u + (y : E)) • u = y
        rw [hcoord, add_sub_cancel_left]
    have hright : Function.RightInverse toProd toSpace := by
      intro x
      change φ x • u + (x - φ x • u) = x
      rw [add_sub_cancel]
    refine ⟨ContinuousLinearEquiv.equivOfInverse toSpace toProd hleft hright,
      fun _ _ => rfl, fun _ => rfl, ?_⟩
    intro c y
    change T (c • u + (y : E)) = (((spectralRadius ℂ T).toReal : ℂ) * c) • u + T y
    rw [map_add, map_smul, hu, smul_smul, mul_comm c]

/-- On the exact signed parameter interval the continued Cauchy compound has a continuous
Perron splitting, and its compact restriction to the left pairing kernel has a strict gap. -/
theorem continuedCauchyCompoundOp_perronGap {N m b : ℝ} (hk : 0 < k)
    (hN : 0 < N) (hm : 0 < m) (hb : b ∈ Icc (-N) N) :
    let E := Lp ℂ 2 (compoundMeasure k m)
    let T := continuedCauchyCompoundOp k hN hm hb
    let r := (spectralRadius ℂ T).toReal
    0 < r ∧ ∃ u ℓ : E,
      (∀ᵐ X ∂compoundMeasure k m, (u X).im = 0 ∧ 0 < (u X).re) ∧
      (∀ᵐ X ∂compoundMeasure k m, (ℓ X).im = 0 ∧ 0 < (ℓ X).re) ∧
      ⟪ℓ, u⟫_ℂ ≠ 0 ∧
      let φ := (⟪ℓ, u⟫_ℂ)⁻¹ • innerSL ℂ ℓ
      φ u = 1 ∧ (∀ x, φ (T x) = (r : ℂ) * φ x) ∧ φ.ker = (innerSL ℂ ℓ).ker ∧
      ∃ hF : ∀ x ∈ φ.ker, T x ∈ φ.ker,
        let S := T.restrict hF
        IsClosed (φ.ker : Set E) ∧ IsCompactOperator S ∧
        spectralRadius ℂ S < spectralRadius ℂ T ∧
        ∃ e : (ℂ × φ.ker) ≃L[ℂ] E,
          (∀ c y, e (c, y) = c • u + (y : E)) ∧
          (∀ x, (e.symm x).1 = φ x) ∧
          (∀ c y, T (e (c, y)) = e ((r : ℂ) * c, S y)) := by
  intro E T r
  obtain ⟨hr, hper, u, ℓ, hu, hℓ, hupos, hℓpos, hpair, hker⟩ :=
    continuedCauchyCompoundOp_perronSimple hk hN hm hb
  let φ := (⟪ℓ, u⟫_ℂ)⁻¹ • innerSL ℂ ℓ
  have hφu : φ u = 1 := inv_mul_cancel₀ hpair
  have hφ (x : E) : φ (T x) = (r : ℂ) * φ x := by
    change (⟪ℓ, u⟫_ℂ)⁻¹ * ⟪ℓ, T x⟫_ℂ = (r : ℂ) * ((⟪ℓ, u⟫_ℂ)⁻¹ * ⟪ℓ, x⟫_ℂ)
    rw [pair_adjoint hℓ, mul_left_comm]
  have hsame : φ.ker = (innerSL ℂ ℓ).ker := by
    ext x
    change (⟪ℓ, u⟫_ℂ)⁻¹ * ⟪ℓ, x⟫_ℂ = 0 ↔ ⟪ℓ, x⟫_ℂ = 0
    simp [mul_eq_zero, hpair]
  refine ⟨hr, u, ℓ, hupos, hℓpos, hpair, hφu, hφ, hsame, ?_⟩
  apply compact_split_of_simple_peripheral
    (continuedCauchyCompoundOp_isCompact hN hm hb) hr hφu hu hφ
    (fun z hz hnorm => (hper z).mp ⟨hz, hnorm⟩)
  intro x hx
  apply (hker 0 x).mp
  rw [Nat.zero_add, pow_one]
  change T x - (r : ℂ) • x = 0
  exact sub_eq_zero.mpr hx

end

end D5.S3.Analytic.Fourier.CauchyCompound.PerronSimplicity
