/- GID: D5/S3/Geometry/ProbabilityTransport/CutoffEnvelope/QuadraticUniform
   generality: I
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/CutoffEnvelope/QuadraticUniform
   mirror-E: none(waiver:noncomputational-measure-optimization)
   anchors: []
   utility: none
   digest: Exact quadratic slope envelope for a uniform removal cap on a compact interval. -/

import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.Derivatives
import Batteries.Tactic.OpenPrivate

open MeasureTheory Set
open scoped ENNReal
open CostTransport.CutoffEnvelope CostTransport.JointCappedCompactDual
open CostTransport.JointCappedMeasureCutoff CostTransport.JointCappedZeroMoments

set_option autoImplicit false

namespace CostTransport.CutoffEnvelope

open private objective values from D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.Derivatives

private theorem twoTails {b r t : ℝ} (hr : 0 ≤ r) :
    r ^ 2 < (t + b / 2) ^ 2 ↔ t < -b / 2 - r ∨ -b / 2 + r < t := by
  rw [← sq_abs (t + b / 2), sq_lt_sq₀ hr (abs_nonneg _), lt_abs]
  constructor <;> intro h <;> rcases h with h | h
  · right; linarith
  · left; linarith
  · right; linarith
  · left; linarith

private theorem oneTail {b q t : ℝ} (hq : q ≤ 2) (hbq : q ≤ b) (ht : -1 ≤ t) :
    (1 - q) ^ 2 + b * (1 - q) < t ^ 2 + b * t ↔ 1 - q < t := by
  have hd : t ^ 2 + b * t - ((1 - q) ^ 2 + b * (1 - q)) =
      (t - (1 - q)) * (t + (1 - q) + b) := by ring
  have hs : 0 ≤ t + (1 - q) + b := by linarith
  constructor
  · intro h
    have hp : 0 < (t - (1 - q)) * (t + (1 - q) + b) := by linarith
    exact sub_pos.mp (pos_of_mul_pos_left hp hs)
  · intro h
    have hs' : 0 < t + (1 - q) + b := by linarith
    have hp := mul_pos (sub_pos.mpr h) hs'
    linarith

private theorem integral_Icc_x {a z : ℝ} (h : a ≤ z) :
    (∫ t in Icc a z, t ∂volume) = (z^2 - a^2) / 2 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h]
  simp

private theorem integral_Icc_sq {a z : ℝ} (h : a ≤ z) :
    (∫ t in Icc a z, t^2 ∂volume) = (z^3 - a^3) / 3 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h]
  rw [integral_pow]
  norm_num

open CostTransport.JointCappedPlateauMoments

private theorem envelope_eq_cutoff_integral {K S : Set ℝ} (hK : IsCompact K)
    {F : ℝ → ℝ} (hF : ContinuousOn F K) {C : FiniteMeasure ℝ}
    (hC : ∀ᵐ x ∂(C : Measure ℝ), x ∈ K) {B m b top τ : ℝ}
    (htopK : top ∈ K) (htop : IsMaxOn (fun x => F x - b * x) K top)
    (hmB : m ≤ B) (hτ : 0 ≤ τ) (hτm : τ = 0 ∨ m = B)
    (hS : MeasurableSet S) (hm : (C : Measure ℝ).real S = m)
    (hfill : ∀ᵐ x ∂(C : Measure ℝ), x ∈ S ↔ τ < (F top - b * top) - (F x - b * x)) :
    envelope K F C B b = ∫ x in S, (F top - b * top) - (F x - b * x) ∂(C : Measure ℝ) := by
  let d : ℝ → ℝ := fun x => (F top - b * top) - (F x - b * x)
  change (∀ᵐ x ∂(C : Measure ℝ), x ∈ S ↔ τ < d x) at hfill
  have heq : (C : Measure ℝ).real {x | τ < d x} = m := by
    rw [← hm]
    apply measureReal_congr
    exact hfill.mono fun _ hx => propext hx.symm
  have hsub : {x | τ < d x} ⊆ {x | τ ≤ d x} := by
    intro x hx
    change τ ≤ d x
    exact le_of_lt (show τ < d x from hx)
  obtain ⟨l, u, lo, hi, _, _, _, _, hv, _⟩ :=
    fixed_mass_defect_interval hK hF hC htopK htop hmB hτ hτm heq.le
      (heq.ge.trans (measureReal_mono hsub))
  have hopt : envelope K F C B b = B * τ + ∫ x, max (d x - τ) 0 ∂(C : Measure ℝ) :=
    hv.isLUB.csSup_eq ⟨_, hv.1⟩
  rw [hopt]
  have ht : (fun x => max (d x - τ) 0) =ᵐ[(C : Measure ℝ)] S.indicator (fun x => d x - τ) := by
    filter_upwards [hfill] with x hfx
    by_cases hs : x ∈ S
    · rw [Set.indicator_of_mem hs, max_eq_left (sub_nonneg.mpr (hfx.mp hs).le)]
    · rw [Set.indicator_of_notMem hs, max_eq_right (sub_nonpos.mpr (le_of_not_gt (mt hfx.mpr hs)))]
  have hdi : Integrable d (C : Measure ℝ) :=
    supported_integrable hK (continuousOn_const.sub (hF.sub (continuousOn_const.mul continuous_id.continuousOn))) C hC
  rw [integral_congr_ae ht, integral_indicator hS, integral_sub hdi.integrableOn (integrable_const _),
    integral_const, Measure.real_def, Measure.restrict_apply_univ, ← Measure.real_def, smul_eq_mul, hm]
  rcases hτm with rfl | rfl <;> ring

open scoped NNReal

private abbrev K : Set ℝ := Icc (-1 : ℝ) 1

private noncomputable def uniformCap (κ : ℝ≥0) : FiniteMeasure ℝ :=
  ⟨(κ : ℝ≥0∞) • volume.restrict K, by
    constructor
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top⟩

private theorem uniformCap_supp (κ : ℝ≥0) :
    ∀ᵐ x ∂(uniformCap κ : Measure ℝ), x ∈ K :=
  Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _

private theorem uniformCap_mass_on {κ : ℝ≥0} {S : Set ℝ} (hS : MeasurableSet S)
    (hsub : S ⊆ K) : (uniformCap κ : Measure ℝ).real S = (κ : ℝ) * volume.real S := by
  change ((κ : ℝ≥0∞) • volume.restrict K).real S = _
  rw [measureReal_ennreal_smul_apply, ENNReal.coe_toReal, Measure.real_def,
    Measure.restrict_apply hS, inter_eq_left.mpr hsub, Measure.real_def]

private theorem uniformCap_setIntegral {κ : ℝ≥0} {S : Set ℝ} (hS : MeasurableSet S)
    (hsub : S ⊆ K) (f : ℝ → ℝ) :
    (∫ t in S, f t ∂(uniformCap κ : Measure ℝ)) = (κ : ℝ) * ∫ t in S, f t ∂volume := by
  change (∫ t, f t ∂(((κ : ℝ≥0∞) • volume.restrict K).restrict S)) = _
  rw [Measure.restrict_smul, Measure.restrict_restrict hS, inter_eq_left.mpr hsub,
    integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul]

private theorem quadratic_top {b : ℝ} (hb : 0 ≤ b) :
    let top := max (-1) (-b/2)
    top ∈ K ∧ IsMaxOn (fun t : ℝ => -t^2 - b*t) K top := by
  dsimp
  by_cases h : b ≤ 2
  · rw [max_eq_right (by linarith)]
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    intro t _
    change -t^2 - b*t ≤ -(-b/2)^2 - b*(-b/2)
    nlinarith [sq_nonneg (t+b/2)]
  · rw [max_eq_left (by linarith [lt_of_not_ge h])]
    refine ⟨by norm_num [K], ?_⟩
    intro t ht
    change -t^2 - b*t ≤ -(-1 : ℝ)^2 - b*(-1)
    have ht' : 0 ≤ t + 1 := by linarith [ht.1]
    nlinarith [mul_nonneg ht' (show 0 ≤ b - 2 by linarith [lt_of_not_ge h]),
      sq_nonneg (t+1)]

private theorem polynomial_interval {l u v b : ℝ} (h : l ≤ u) :
    (∫ t in Icc l u, v + t^2 + b*t ∂volume) =
      v*(u-l) + (u^3-l^3)/3 + b*(u^2-l^2)/2 := by
  have hc : IntegrableOn (fun _ : ℝ => v) (Icc l u) volume :=
    integrable_const (μ := volume.restrict (Icc l u)) v
  have hx : IntegrableOn (fun t : ℝ => t) (Icc l u) volume :=
    continuous_id.integrableOn_Icc
  have hx' : IntegrableOn (fun t : ℝ => t^2) (Icc l u) volume :=
    (continuous_id.pow 2).integrableOn_Icc
  have hcx : IntegrableOn (fun t : ℝ => v + t^2) (Icc l u) volume := hc.add hx'
  rw [integral_add hcx (hx.const_mul b), integral_add hc hx', integral_const,
    Measure.real_def, Measure.restrict_apply_univ, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr h),
    smul_eq_mul, integral_Icc_sq h, integral_const_mul, integral_Icc_x h]
  ring

private theorem one_tail_formula {κ : ℝ≥0} (hκ : 0 < (κ : ℝ)) {B b : ℝ} (hB : 0 ≤ B)
    (hb : min B (2 * (κ : ℝ)) / (κ : ℝ) ≤ b) :
    let m := min B (2 * (κ : ℝ))
    let q := m / (κ : ℝ)
    let top := max (-1 : ℝ) (-b/2)
    envelope K (fun t => -t^2) (uniformCap κ) B b =
      m * (-top^2 - b * top) + (κ : ℝ)*(q-q^2/2)*b + (κ : ℝ)*(q-q^2+q^3/3) := by
  dsimp
  let m : ℝ := min B (2 * (κ : ℝ))
  let q : ℝ := m / (κ : ℝ)
  let top : ℝ := max (-1) (-b/2)
  let F : ℝ → ℝ := fun t => -t^2
  let τ : ℝ := (F top - b*top) - (F (1-q) - b*(1-q))
  have hmB : m ≤ B := min_le_left ..
  have hmC : m ≤ 2 * (κ : ℝ) := min_le_right ..
  have hm : 0 ≤ m := le_min hB (by positivity)
  have hq0 : 0 ≤ q := div_nonneg hm hκ.le
  have hq2 : q ≤ 2 := (div_le_iff₀ hκ).mpr hmC
  have hq : q * (κ : ℝ) = m := div_mul_cancel₀ m hκ.ne'
  have hb0 : 0 ≤ b := hq0.trans hb
  have htop : top ∈ K ∧ IsMaxOn (fun t => F t-b*t) K top := quadratic_top hb0
  have hl : 1 - q ∈ K := ⟨by linarith, by linarith⟩
  have hτ : 0 ≤ τ := sub_nonneg.mpr (htop.2 hl)
  have hτm : τ = 0 ∨ m = B := by
    by_cases hB' : B ≤ 2 * (κ : ℝ)
    · exact Or.inr (min_eq_left hB')
    · left
      have hm' : m = 2 * (κ : ℝ) := min_eq_right (le_of_not_ge hB')
      have hq' : q = 2 := by dsimp [q]; rw [hm']; field_simp
      have hb' : 2 ≤ b := by rwa [← hq']
      have htop' : top = -1 := max_eq_left (by linarith)
      norm_num [τ, htop', hq', F]
  let S : Set ℝ := Ioc (1-q) 1
  have hS : S ⊆ K := fun t ht => ⟨hl.1.trans ht.1.le, ht.2⟩
  have hmass : (uniformCap κ : Measure ℝ).real S = m := by
    rw [uniformCap_mass_on measurableSet_Ioc hS, Real.volume_real_Ioc_of_le hl.2]
    linarith only [hq]
  have hfill : ∀ᵐ t ∂(uniformCap κ : Measure ℝ), t ∈ S ↔
      τ < (F top - b*top) - (F t - b*t) := by
    filter_upwards [uniformCap_supp κ] with t ht
    have ht' := (oneTail hq2 hb ht.1)
    have hτ' : τ < (F top - b*top) - (F t - b*t) ↔
        (1-q)^2 + b*(1-q) < t^2 + b*t := by
      dsimp [τ, F]
      constructor <;> intro h <;> linarith
    rw [hτ', ht']
    exact ⟨fun hs => hs.1, fun hs => ⟨hs, ht.2⟩⟩
  have hF : ContinuousOn F K := by fun_prop
  change envelope K F (uniformCap κ) B b =
    m * (-top^2 - b * top) + (κ : ℝ)*(q-q^2/2)*b + (κ : ℝ)*(q-q^2+q^3/3)
  rw [envelope_eq_cutoff_integral isCompact_Icc hF (uniformCap_supp κ) htop.1 htop.2
    hmB hτ hτm measurableSet_Ioc hmass hfill,
    uniformCap_setIntegral measurableSet_Ioc hS]
  have hconv : (fun t => (F top-b*top) - (F t-b*t)) =
      fun t => (-top^2-b*top) + t^2 + b*t := by
    funext t; dsimp [F]; ring
  rw [hconv, ← integral_Icc_eq_integral_Ioc, polynomial_interval hl.2]
  linear_combination (-top^2 - b*top) * hq

private theorem two_tail_formula {κ : ℝ≥0} (hκ : 0 < (κ : ℝ)) {B b : ℝ}
    (hb0 : 0 ≤ b) (hb : b ≤ min B (2 * (κ : ℝ)) / (κ : ℝ)) :
    let m := min B (2 * (κ : ℝ))
    let q := m / (κ : ℝ)
    let r := 1 - q/2
    envelope K (fun t => -t^2) (uniformCap κ) B b =
      (κ : ℝ) * b^2 / 2 + 2 * (κ : ℝ) * (1-r^3)/3 := by
  dsimp
  let m : ℝ := min B (2 * (κ : ℝ))
  let q : ℝ := m / (κ : ℝ)
  let r : ℝ := 1 - q/2
  let top : ℝ := -b/2
  let L : ℝ := top-r
  let R : ℝ := top+r
  let F : ℝ → ℝ := fun t => -t^2
  let τ : ℝ := r^2
  have hmB : m ≤ B := min_le_left ..
  have hq : q * (κ : ℝ) = m := div_mul_cancel₀ m hκ.ne'
  have hq2 : q ≤ 2 := (div_le_iff₀ hκ).mpr (min_le_right ..)
  have hb2 : b ≤ 2 := hb.trans hq2
  have hr : 0 ≤ r := by dsimp [r]; linarith
  have hLR : L ≤ R := by dsimp [L,R]; linarith
  have hL : -1 ≤ L := by dsimp [L,top,r]; linarith
  have hR : R ≤ 1 := by dsimp [R,top,r]; linarith
  have htop : top ∈ K ∧ IsMaxOn (fun t => F t-b*t) K top := by
    have h := quadratic_top hb0
    dsimp at h
    rw [max_eq_right (show (-1 : ℝ) ≤ -b/2 by linarith)] at h
    exact h
  have hτm : τ = 0 ∨ m = B := by
    by_cases hB' : B ≤ 2 * (κ : ℝ)
    · exact Or.inr (min_eq_left hB')
    · left
      have hm' : m = 2 * (κ : ℝ) := min_eq_right (le_of_not_ge hB')
      have hq' : q = 2 := by dsimp [q]; rw [hm']; field_simp
      norm_num [τ,r,hq']
  let S₁ : Set ℝ := Ico (-1) L
  let S₂ : Set ℝ := Ioc R 1
  let S := S₁ ∪ S₂
  have hs₁ : MeasurableSet S₁ := measurableSet_Ico
  have hs₂ : MeasurableSet S₂ := measurableSet_Ioc
  have hs := hs₁.union hs₂
  have hd : Disjoint S₁ S₂ := by
    refine Set.disjoint_left.mpr ?_
    intro t ht ht'
    exact (lt_irrefl t) (ht.2.trans (hLR.trans_lt ht'.1))
  have hS : S ⊆ K := by
    rintro t (ht | ht)
    · exact ⟨ht.1, ht.2.le.trans (hLR.trans hR)⟩
    · exact ⟨hL.trans (hLR.trans ht.1.le), ht.2⟩
  have hmass : (uniformCap κ : Measure ℝ).real S = m := by
    have hf₁ : volume S₁ ≠ ∞ := by
      change volume (Ico (-1) L) ≠ ∞
      rw [Real.volume_Ico]
      exact ENNReal.ofReal_ne_top
    have hf₂ : volume S₂ ≠ ∞ := by
      change volume (Ioc R 1) ≠ ∞
      rw [Real.volume_Ioc]
      exact ENNReal.ofReal_ne_top
    rw [uniformCap_mass_on hs hS, measureReal_union hd hs₂ hf₁ hf₂, Real.volume_real_Ico_of_le hL,
      Real.volume_real_Ioc_of_le hR]
    have hlength : L - (-1) + (1 - R) = q := by dsimp [L,R,r]; ring
    rw [hlength, mul_comm, hq]
  have hgap (t : ℝ) : (F top-b*top) - (F t-b*t) = (t+b/2)^2 := by
    dsimp [F,top]
    ring
  have hfill : ∀ᵐ t ∂(uniformCap κ : Measure ℝ), t ∈ S ↔
      τ < (F top - b*top) - (F t - b*t) := by
    filter_upwards [uniformCap_supp κ] with t ht
    rw [hgap, twoTails hr]
    change (t ∈ S₁ ∨ t ∈ S₂) ↔ t < L ∨ R < t
    constructor
    · rintro (hs | hs)
      · exact Or.inl hs.2
      · exact Or.inr hs.1
    · rintro (hh | hh)
      · exact Or.inl ⟨ht.1, hh⟩
      · exact Or.inr ⟨hh, ht.2⟩
  have hF : ContinuousOn F K := by fun_prop
  change envelope K F (uniformCap κ) B b = (κ : ℝ)*b^2/2 + 2*(κ : ℝ)*(1-r^3)/3
  rw [envelope_eq_cutoff_integral isCompact_Icc hF (uniformCap_supp κ) htop.1 htop.2
    hmB (sq_nonneg _) hτm hs hmass hfill, uniformCap_setIntegral hs hS]
  simp_rw [hgap]
  have hpoly : (fun t : ℝ => (t+b/2)^2) = fun t => b^2/4 + t^2 + b*t := by
    funext t; ring
  rw [hpoly]
  have hcont : Continuous (fun t : ℝ => b^2/4 + t^2 + b*t) := by fun_prop
  have hi₁ : IntegrableOn (fun t : ℝ => b^2/4 + t^2 + b*t) S₁ volume :=
    hcont.integrableOn_Icc.mono_set Ico_subset_Icc_self
  have hi₂ : IntegrableOn (fun t : ℝ => b^2/4 + t^2 + b*t) S₂ volume :=
    hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  change (κ : ℝ) * (∫ t in S₁ ∪ S₂, b^2/4 + t^2 + b*t ∂volume) = _
  rw [setIntegral_union hd hs₂ hi₁ hi₂]
  change (κ : ℝ) * ((∫ t in Ico (-1) L, b^2/4 + t^2 + b*t ∂volume) +
    ∫ t in Ioc R 1, b^2/4 + t^2 + b*t ∂volume) = _
  rw [← integral_Icc_eq_integral_Ico, ← integral_Icc_eq_integral_Ioc,
    polynomial_interval hL, polynomial_interval hR]
  dsimp [L,R,top]
  ring


private theorem neg_mem_K (t : ℝ) : -t ∈ K ↔ t ∈ K := by
  change (-1 ≤ -t ∧ -t ≤ 1) ↔ (-1 ≤ t ∧ t ≤ 1)
  constructor <;> intro h <;> exact ⟨by linarith [h.2], by linarith [h.1]⟩

private theorem reflect_uniform (κ : ℝ≥0) :
    (uniformCap κ : Measure ℝ).map (fun t => -t) = uniformCap κ := by
  change (((κ : ℝ≥0∞) • volume.restrict K).map (fun t : ℝ => -t)) =
    (κ : ℝ≥0∞) • volume.restrict K
  have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' K = K := Set.ext neg_mem_K
  rw [Measure.map_smul _ (μ := (volume : Measure ℝ).restrict K) measurable_neg.aemeasurable]
  change (κ : ℝ≥0∞) • ((volume : Measure ℝ).restrict K).map Neg.neg =
    (κ : ℝ≥0∞) • (volume : Measure ℝ).restrict K
  nth_rw 1 [← hpre]
  rw [← measurableEmbedding_neg.restrict_map, Measure.map_neg_eq_self]

private noncomputable def reflect (μ : FiniteMeasure ℝ) : FiniteMeasure ℝ :=
  μ.map (fun t => -t)

private theorem reflect_mass (μ : FiniteMeasure ℝ) : (reflect μ).mass = μ.mass := by
  apply ENNReal.coe_injective
  rw [FiniteMeasure.ennreal_mass, FiniteMeasure.ennreal_mass]
  change ((μ : Measure ℝ).map (fun t : ℝ => -t)) univ = (μ : Measure ℝ) univ
  rw [Measure.map_apply measurable_neg MeasurableSet.univ, preimage_univ]

private theorem reflect_feasible {κ : ℝ≥0} {B : ℝ} {p n : FiniteMeasure ℝ}
    (h : Feasible K (uniformCap κ) (2*B) p n) :
    Feasible K (uniformCap κ) (2*B) (reflect p) (reflect n) := by
  refine ⟨?_, ?_, by rw [reflect_mass, reflect_mass, h.2.2.1], by rw [reflect_mass]; exact h.2.2.2⟩
  · change ∀ᵐ t ∂((p : Measure ℝ).map (fun t => -t)), t ∈ K
    rw [ae_map_iff (f := fun t : ℝ => -t) measurable_neg.aemeasurable
      (p := fun t => t ∈ K) measurableSet_Icc]
    exact h.1.mono fun t ht => (neg_mem_K t).mpr ht
  · change (n : Measure ℝ).map (fun t => -t) ≤ (uniformCap κ : Measure ℝ)
    rw [← reflect_uniform κ]
    exact Measure.map_mono h.2.1 measurable_neg

private theorem reflect_integral_sq (p : FiniteMeasure ℝ) :
    (∫ t : ℝ, -t^2 ∂(reflect p : Measure ℝ)) = ∫ t : ℝ, -t^2 ∂(p : Measure ℝ) := by
  change (∫ t : ℝ, -t^2 ∂((p : Measure ℝ).map (fun t => -t))) = _
  have hcont : Continuous (fun t : ℝ => -t^2) := by fun_prop
  rw [integral_map measurable_neg.aemeasurable hcont.aestronglyMeasurable]
  simp

private theorem reflect_integral_coord (p : FiniteMeasure ℝ) :
    (∫ t : ℝ, t ∂(reflect p : Measure ℝ)) = -(∫ t : ℝ, t ∂(p : Measure ℝ)) := by
  change (∫ t : ℝ, t ∂((p : Measure ℝ).map (fun t => -t))) = _
  have hf : AEStronglyMeasurable (fun t : ℝ => t) ((p : Measure ℝ).map (fun t => -t)) :=
    continuous_id.aestronglyMeasurable
  calc
    _ = ∫ t : ℝ, -t ∂(p : Measure ℝ) :=
      integral_map (f := fun t : ℝ => t) measurable_neg.aemeasurable hf
    _ = _ := integral_neg _

private theorem uniform_envelope_even (κ : ℝ≥0) (B b : ℝ) :
    envelope K (fun t => -t^2) (uniformCap κ) B (-b) =
      envelope K (fun t => -t^2) (uniformCap κ) B b := by
  let F : ℝ → ℝ := fun t => -t^2
  have hflip (c : ℝ) (p n : FiniteMeasure ℝ) :
      objective F (-c) (reflect p) (reflect n) = objective F c p n := by
    unfold objective readoutDifference momentDefect F
    rw [reflect_integral_sq, reflect_integral_sq, reflect_integral_coord, reflect_integral_coord]
    ring
  have hmem (c v : ℝ) (h : v ∈ values K F (uniformCap κ) B c) :
      v ∈ values K F (uniformCap κ) B (-c) := by
    obtain ⟨p,n,hpair,hobj⟩ := h
    exact ⟨_, _, reflect_feasible hpair, (hflip c p n).trans hobj⟩
  have hvalues : values K F (uniformCap κ) B (-b) = values K F (uniformCap κ) B b := by
    ext v
    constructor
    · intro hv
      simpa only [neg_neg] using hmem (-b) v hv
    · exact hmem b v
  exact congrArg sSup hvalues

/-- The uniform cap gives two-tail, one-tail and exterior formulas for the original budget.
The formulas agree at both shared thresholds, including when the thresholds coincide. -/
theorem quadratic_uniform_envelope {κ : ℝ≥0} (hκ : 0 < (κ : ℝ))
    {B b : ℝ} (hB : 0 ≤ B) :
    let m := min B (2 * (κ : ℝ))
    let q := m / (κ : ℝ)
    let r := 1 - q/2
    let H := envelope K (fun t => -t^2) (uniformCap κ) B b
    (|b| ≤ q → H = (κ : ℝ)*|b|^2/2 + 2*(κ : ℝ)*(1-r^3)/3) ∧
    (q ≤ |b| → |b| ≤ 2 →
      H = m*|b|^2/4 + (κ : ℝ)*(q-q^2/2)*|b| + (κ : ℝ)*(q-q^2+q^3/3)) ∧
    (2 ≤ |b| → H = m*(|b|-1) + (κ : ℝ)*(q-q^2/2)*|b| + (κ : ℝ)*(q-q^2+q^3/3)) := by
  dsimp
  let q := min B (2*(κ : ℝ))/(κ : ℝ)
  have hq2 : q ≤ 2 := (div_le_iff₀ hκ).mpr (min_le_right ..)
  have he : envelope K (fun t => -t^2) (uniformCap κ) B |b| =
      envelope K (fun t => -t^2) (uniformCap κ) B b := by
    by_cases h : 0 ≤ b
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h), uniform_envelope_even]
  rw [← he]
  refine ⟨two_tail_formula hκ (abs_nonneg b), ?_, ?_⟩
  · intro hlo hhi
    have h := one_tail_formula hκ hB hlo
    dsimp at h
    rw [max_eq_right (show (-1 : ℝ) ≤ -|b|/2 by linarith)] at h
    linarith only [h]
  · intro hhi
    have h := one_tail_formula hκ hB (hq2.trans hhi)
    dsimp at h
    rw [max_eq_left (show -|b|/2 ≤ (-1 : ℝ) by linarith)] at h
    linarith only [h]

end CostTransport.CutoffEnvelope
