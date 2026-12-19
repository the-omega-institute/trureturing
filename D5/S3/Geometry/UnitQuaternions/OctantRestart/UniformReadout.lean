/- GID: D5/S3/Geometry/UnitQuaternions/OctantRestart/UniformReadout
   generality: I
   mirror-B: none(waiver:evidence-not-specified-by-formal-manifest)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A cap maximizes uniform variation at the cube-root cut. -/

import D5.S3.Geometry.UnitQuaternions.OctantRestart.PlanarArea
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
A cap maximizes uniform variation at the cube-root cut.

The author derives the area and restart laws in the research comment associated with
formalization request #1598.
-/

open Set MeasureTheory Filter
open scoped Pointwise Topology

namespace D5.S3.Geometry.UnitQuaternions.OctantRestart

noncomputable def capCut (b : ℝ) : ℝ := (b + 1) / (b^2 + b + 1)

noncomputable def localDensity (n s : ℝ) : ℝ := (n + 1)^2 / (1 + n*s)^3

noncomputable def uniformCapMass (s : ℝ) : ℝ := s^2

noncomputable def inheritedCapMass (n s : ℝ) : ℝ := ((n + 1)*s / (1 + n*s))^2

private theorem denominator_at_cut {n b : ℝ} (hc : b^3 = n + 1) :
    1 + n * capCut b = b^2 := by
  have hden : 0 < b^2 + b + 1 := by nlinarith [sq_nonneg (b + 1/2)]
  have hn : n = b^3 - 1 := by linarith
  unfold capCut
  rw [hn]
  calc
    1 + (b^3 - 1) * ((b+1) / (b^2+b+1)) =
        ((b^2+b+1) + (b^3-1)*(b+1)) / (b^2+b+1) := by
      rw [add_div (b^2+b+1) ((b^3-1)*(b+1)), div_self hden.ne', mul_div_assoc]
    _ = b^2 := (div_eq_iff hden.ne').2 (by ring)

private theorem cutoff_spec {n b : ℝ} (hb : 1 < b) (hc : b^3 = n + 1) :
    0 < capCut b ∧ capCut b < 1 ∧ 1 + n*capCut b = b^2 := by
  have hd : 0 < b^2 + b + 1 := by positivity
  refine ⟨div_pos (by linarith) hd, (div_lt_one hd).mpr ?_, denominator_at_cut hc⟩
  nlinarith [sq_nonneg b, mul_pos (show 0 < b by linarith) (show 0 < b by linarith)]

theorem cap_gap {n b : ℝ} (hc : b^3 = n + 1) :
    inheritedCapMass n (capCut b) - uniformCapMass (capCut b) =
      (b - 1)*(b + 1)^3 / (b^2 + b + 1)^2 := by
  have hden : 0 < b^2 + b + 1 := by nlinarith [sq_nonneg (b + 1/2)]
  unfold inheritedCapMass uniformCapMass
  rw [denominator_at_cut hc, ← hc]
  unfold capCut
  by_cases hb : b = 0
  · simp [hb]
  · field_simp [hb, hden.ne']
    ring

theorem density_ge_one_iff {n b s : ℝ} (hc : b^3 = n + 1) :
    1 ≤ localDensity n s ↔ 0 < 1+n*s ∧ 1+n*s ≤ b^2 := by
  by_cases hd : 0 < 1+n*s
  · rw [and_iff_right hd]
    unfold localDensity
    rw [le_div_iff₀ (pow_pos hd 3), one_mul, ← hc,
      show (b^3)^2 = (b^2)^3 by ring,
      pow_le_pow_iff_left₀ hd.le (sq_nonneg b) (by decide : (3 : ℕ) ≠ 0)]
  · simp only [hd, false_and, iff_false]
    have hpow : (1+n*s)^3 ≤ 0 := by
      have hh : 1+n*s ≤ 0 := le_of_not_gt hd
      nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (1+n*s)) hh]
    have hnonpos : localDensity n s ≤ 0 := div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hpow
    linarith

private theorem density_ge_one_iff_cap {n b s : ℝ} (hb : 1 < b) (hc : b^3 = n + 1) :
    1 ≤ localDensity n s ↔ 0 < 1+n*s ∧ s ≤ capCut b := by
  have hcub := pow_lt_pow_left₀ hb (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (3 : ℕ) ≠ 0)
  have hn : 0 < n := by nlinarith only [hc, hcub]
  rw [density_ge_one_iff hc, ← denominator_at_cut hc]
  exact and_congr_right' ((add_le_add_iff_left 1).trans (mul_le_mul_iff_right₀ hn))

theorem fresh_volume_fraction {a : ℝ} (ha : 0 ≤ a) :
    (planarArea (planarCap a)).toReal / (planarArea (planarCap 1)).toReal = a^2 := by
  rw [volume_planarCap a ha, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _),
    mul_div_cancel_right₀]
  exact ENNReal.toReal_ne_zero.mpr ⟨volume_planarCap_unit_pos.ne',
    volume_planarCap_unit_lt_top.ne⟩

theorem inherited_volume_fraction (n : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    (planarArea (cornerCoordinates n '' planarCap a)).toReal /
      (planarArea (cornerCoordinates n '' planarCap 1)).toReal = inheritedCapMass n a := by
  rw [cornerCoordinates_image_cap n ha, cornerCoordinates_image_cap n zero_le_one]
  have hnum : 0 ≤ a / (1 + (n : ℝ)*a) := by positivity
  have hden : 0 ≤ 1 / (1 + (n : ℝ)*1) := by positivity
  have hvol := ENNReal.toReal_ne_zero.mpr ⟨volume_planarCap_unit_pos.ne',
    volume_planarCap_unit_lt_top.ne⟩
  rw [volume_planarCap _ hnum, volume_planarCap _ hden, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofReal (sq_nonneg _), mul_div_mul_right _ _ hvol]
  unfold inheritedCapMass
  have h₁ : 0 < 1 + (n : ℝ) := by positivity
  have ha₁ : 0 < 1 + (n : ℝ) * a := by positivity
  simp only [mul_one, one_div]
  field_simp
  ring

noncomputable def eventGap (n : ℕ) (E : Set (ℝ × ℝ)) : ℝ :=
  (planarArea (cornerCoordinates n '' E)).toReal /
    (planarArea (cornerCoordinates n '' planarCap 1)).toReal -
  (planarArea E).toReal / (planarArea (planarCap 1)).toReal

private theorem integrableOn_density (n : ℕ) :
    IntegrableOn (fun z : ℝ × ℝ => localDensity n (z.1 + z.2)) (planarCap 1) planarArea := by
  have hcont : ContinuousOn (fun z : ℝ × ℝ => localDensity n (z.1 + z.2)) (planarCap 1) := by
    unfold localDensity
    refine continuousOn_const.div (by fun_prop) ?_
    intro z hz
    have h₁ := hz.1
    have h₂ := hz.2.1
    have h : 0 < 1 + (n : ℝ) * (z.1 + z.2) := by positivity
    exact pow_ne_zero _ h.ne'
  exact hcont.integrableOn_compact isCompact_planarCap_unit

private theorem eventGap_eq_integral (n : ℕ) {E : Set (ℝ × ℝ)}
    (hE : MeasurableSet E) (hsub : E ⊆ planarCap 1) :
    eventGap n E = (∫ z in E, (localDensity n (z.1 + z.2) - 1) ∂planarArea) /
      (planarArea (planarCap 1)).toReal := by
  have hsub' : E ⊆ {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 ≤ z.2} :=
    fun _ hz => ⟨(hsub hz).1, (hsub hz).2.1⟩
  have hvol : (planarArea (cornerCoordinates n '' planarCap 1)).toReal =
      (planarArea (planarCap 1)).toReal / ((n : ℝ) + 1)^2 := by
    rw [cornerCoordinates_image_cap n zero_le_one, volume_planarCap _ (by positivity),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)]
    simp only [mul_one, div_eq_mul_inv, one_mul, inv_pow, add_comm (1 : ℝ) n]
    ring
  have hd : ((n : ℝ) + 1)^2 ≠ 0 := pow_ne_zero _ (by positivity)
  have hV := ENNReal.toReal_ne_zero.mpr ⟨volume_planarCap_unit_pos.ne',
    volume_planarCap_unit_lt_top.ne⟩
  have hD :
      ((n : ℝ) + 1)^2 * (∫ z in E, (1 + (n : ℝ) * (z.1 + z.2))⁻¹ ^ 3 ∂planarArea) =
        ∫ z in E, localDensity n (z.1 + z.2) ∂planarArea := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun hE
    intro z hz
    simp [localDensity, div_eq_mul_inv, inv_pow]
  have hconst : IntegrableOn (fun _ : ℝ × ℝ => (1 : ℝ)) E planarArea :=
    integrableOn_const ((measure_mono hsub).trans_lt volume_planarCap_unit_lt_top).ne
  rw [eventGap, hvol, integral_corner_image_density n hE hsub',
    integral_sub ((integrableOn_density n).mono_set hsub) hconst,
    setIntegral_const,
    show (planarArea.real E • (1 : ℝ)) = (planarArea E).toReal by simp [Measure.real, smul_eq_mul]]
  rw [← hD]
  field_simp [hd, hV]


/-- The pulled-back conditional law is obtained by integrating the normalized density
against fresh coordinate area on every local Borel event. -/
theorem conditional_uniform_density (n : ℕ) {E : Set (ℝ × ℝ)}
    (hE : MeasurableSet E) (hsub : E ⊆ planarCap 1) :
    (planarArea (cornerCoordinates n '' E)).toReal /
        (planarArea (cornerCoordinates n '' planarCap 1)).toReal =
      (∫ z in E, localDensity n (z.1 + z.2) ∂planarArea) /
        (planarArea (planarCap 1)).toReal := by
  have hconst : IntegrableOn (fun _ : ℝ × ℝ => (1 : ℝ)) E planarArea :=
    integrableOn_const ((measure_mono hsub).trans_lt volume_planarCap_unit_lt_top).ne
  have h := eventGap_eq_integral n hE hsub
  rw [eventGap, integral_sub ((integrableOn_density n).mono_set hsub) hconst, sub_div,
    setIntegral_const,
    show (planarArea.real E • (1 : ℝ)) = (planarArea E).toReal by simp [Measure.real, smul_eq_mul]] at h
  simpa only [sub_add_cancel] using
    congrArg (fun t : ℝ => t + (planarArea E).toReal / (planarArea (planarCap 1)).toReal) h

private theorem signed_event_maximum {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ} (measurable : Measurable g) (integrable : Integrable g μ)
    (zero : ∫ x, g x ∂μ = 0) :
    IsGreatest {r : ℝ | ∃ E : Set α, MeasurableSet E ∧ r = |∫ x in E, g x ∂μ|}
      (∫ x in {x | 0 ≤ g x}, g x ∂μ) := by
  let C : Set α := {x | 0 ≤ g x}
  have measurableC : MeasurableSet C := measurableSet_le measurable_const measurable
  have total_nonneg : 0 ≤ ∫ x in C, g x ∂μ :=
    setIntegral_nonneg measurableC (fun _ hx => hx)
  refine ⟨⟨C, measurableC, (abs_of_nonneg total_nonneg).symm⟩, ?_⟩
  have upper (E : Set α) (hE : MeasurableSet E) :
      (∫ x in E, g x ∂μ) ≤ ∫ x in C, g x ∂μ := by
    rw [← integral_indicator hE, ← integral_indicator measurableC]
    apply integral_mono (integrable.indicator hE) (integrable.indicator measurableC)
    intro x
    by_cases hC : x ∈ C <;> by_cases hx : x ∈ E
    · simp only [indicator_of_mem, hx, hC, le_refl]
    · have nonneg : 0 ≤ g x := by simpa [C] using hC
      simpa only [indicator_of_notMem hx, indicator_of_mem hC] using nonneg
    · simpa only [indicator_of_mem hx, indicator_of_notMem hC] using le_of_not_ge hC
    · simp only [indicator_of_notMem hx, indicator_of_notMem hC, le_refl]
  rintro _ ⟨E, hE, rfl⟩
  rw [abs_le]
  refine ⟨?_, upper E hE⟩
  have split := integral_add_compl hE integrable
  rw [zero] at split
  linarith [upper Eᶜ hE.compl]


private theorem corner_all_events_optimum_of_one_lt {n : ℕ} {b : ℝ}
    (hb : 1 < b) (hc : b^3 = (n : ℝ) + 1) :
    MeasurableSet (planarCap (capCut b)) ∧
    planarCap (capCut b) ⊆ planarCap 1 ∧
    eventGap n (planarCap (capCut b)) = (b-1)*(b+1)^3 / (b^2+b+1)^2 ∧
    IsGreatest {r : ℝ | ∃ E : Set (ℝ × ℝ), MeasurableSet E ∧ E ⊆ planarCap 1 ∧
      r = |eventGap n E|} ((b-1)*(b+1)^3 / (b^2+b+1)^2) := by
  let g : ℝ × ℝ → ℝ := fun z => localDensity n (z.1 + z.2) - 1
  let μ := planarArea.restrict (planarCap 1)
  let V := (planarArea (planarCap 1)).toReal
  have hV : 0 < V :=
    ENNReal.toReal_pos volume_planarCap_unit_pos.ne' volume_planarCap_unit_lt_top.ne
  have hcap0 : 0 < capCut b := by
    unfold capCut
    exact div_pos (by linarith) (by positivity)
  have hcap1 : capCut b < 1 := by
    unfold capCut
    apply (div_lt_one (by positivity)).mpr
    linarith only [show 0 < b^2 by positivity]
  have hCapSub : planarCap (capCut b) ⊆ planarCap 1 :=
    fun _ hx => ⟨hx.1, hx.2.1, hx.2.2.trans hcap1.le⟩
  have hcapGap : eventGap n (planarCap (capCut b)) =
      (b-1)*(b+1)^3 / (b^2+b+1)^2 := by
    rw [eventGap, inherited_volume_fraction n hcap0.le, fresh_volume_fraction hcap0.le]
    exact cap_gap hc
  have hgn : 0 ≤ (b-1)*(b+1)^3 / (b^2+b+1)^2 := by positivity
  have hCapMeas := (isClosed_planarCap (capCut b)).measurableSet
  refine ⟨hCapMeas, hCapSub, hcapGap, ⟨⟨planarCap (capCut b), hCapMeas, hCapSub, ?_⟩, ?_⟩⟩
  · simp [hcapGap, abs_of_nonneg hgn]
  have hg : Measurable g := by
    unfold g localDensity
    fun_prop
  have hgI : Integrable g μ := by
    apply (integrableOn_density n).sub
    exact integrableOn_const volume_planarCap_unit_lt_top.ne
  have hz : ∫ z, g z ∂μ = 0 := by
    have hl := eventGap_eq_integral n (isClosed_planarCap 1).measurableSet Subset.rfl
    have hzero : eventGap n (planarCap 1) = 0 := by
      have hn' : (1 : ℝ) + n ≠ 0 := by positivity
      rw [eventGap, inherited_volume_fraction n zero_le_one, fresh_volume_fraction zero_le_one]
      simp [inheritedCapMass, add_comm (n : ℝ) 1, hn']
    change eventGap n (planarCap 1) = (∫ z, g z ∂μ) / V at hl
    exact (div_eq_zero_iff.mp (hl.symm.trans hzero)).resolve_right hV.ne'
  have hposSet : {z | 0 ≤ g z} ∩ planarCap 1 = planarCap (capCut b) := by
    ext z
    constructor
    · rintro ⟨hg', hz'⟩
      have hge : 1 ≤ localDensity (n : ℝ) (z.1 + z.2) := sub_nonneg.mp hg'
      exact ⟨hz'.1, hz'.2.1, ((density_ge_one_iff_cap hb hc).mp hge).2⟩
    · intro hz'
      have hs : 0 ≤ z.1 + z.2 := add_nonneg hz'.1 hz'.2.1
      have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      have hden : 0 < 1 + (n : ℝ)*(z.1 + z.2) := by positivity
      have hge := (density_ge_one_iff_cap hb hc).mpr ⟨hden, hz'.2.2⟩
      exact ⟨sub_nonneg.mpr hge, hCapSub hz'⟩
  rintro _ ⟨E, hE, hsub, rfl⟩
  have htest := (signed_event_maximum hg hgI hz).2 ⟨E, hE, rfl⟩
  change |∫ z in E, g z ∂μ| ≤ ∫ z in {z | 0 ≤ g z}, g z ∂μ at htest
  have hPosMeas : MeasurableSet {z | 0 ≤ g z} := measurableSet_le measurable_const hg
  change |∫ z, g z ∂μ.restrict E| ≤ ∫ z, g z ∂μ.restrict {z | 0 ≤ g z} at htest
  dsimp [μ] at htest
  rw [Measure.restrict_restrict_of_subset hsub, Measure.restrict_restrict hPosMeas,
    hposSet] at htest
  rw [← hcapGap, eventGap_eq_integral n hE hsub,
    eventGap_eq_integral n (isClosed_planarCap _).measurableSet hCapSub,
    abs_div, abs_of_pos hV]
  exact div_le_div_of_nonneg_right htest hV.le

theorem corner_all_events_optimum {n : ℕ} {b : ℝ} (hc : b^3 = (n : ℝ) + 1) :
    MeasurableSet (planarCap (capCut b)) ∧
    planarCap (capCut b) ⊆ planarCap 1 ∧
    eventGap n (planarCap (capCut b)) = (b-1)*(b+1)^3 / (b^2+b+1)^2 ∧
    IsGreatest {r : ℝ | ∃ E : Set (ℝ × ℝ), MeasurableSet E ∧ E ⊆ planarCap 1 ∧
      r = |eventGap n E|} ((b-1)*(b+1)^3 / (b^2+b+1)^2) := by
  have hdiff : b^2 + b + 1 > 0 := by nlinarith [sq_nonneg (b + 1/2)]
  have hbfactor : (b - 1) * (b^2 + b + 1) = (n : ℝ) := by
    linear_combination hc
  by_cases hn : n = 0
  · subst n
    simp only [Nat.cast_zero] at hbfactor
    have hb : b = 1 := by
      rcases mul_eq_zero.mp hbfactor with h | h
      · linarith
      · exact (hdiff.ne' h).elim
    subst b
    have hgap (E : Set (ℝ × ℝ)) : eventGap 0 E = 0 := by
      have hf : cornerCoordinates 0 = id := by
        funext z
        simp [cornerCoordinates]
      simp [eventGap, hf]
    have hcap : capCut 1 = 2/3 := by norm_num [capCut]
    have hsub : planarCap (capCut 1) ⊆ planarCap 1 := by
      intro z hz
      refine ⟨hz.1, hz.2.1, hz.2.2.trans ?_⟩
      norm_num [hcap]
    have hmeas := (isClosed_planarCap (capCut 1)).measurableSet
    refine ⟨hmeas, hsub, by norm_num [hgap], ?_⟩
    norm_num
    refine ⟨⟨∅, MeasurableSet.empty, empty_subset _, by simp [hgap]⟩, ?_⟩
    rintro _ ⟨E, _, _, rfl⟩
    simp [hgap]
  · have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hp : 0 < (b - 1) * (b^2 + b + 1) := hbfactor.symm ▸ hn'
    have hb : 1 < b := sub_pos.mp ((mul_pos_iff_of_pos_right hdiff).mp hp)
    exact corner_all_events_optimum_of_one_lt hb hc

/-- Seven marked returns give the exact discrepancy over all local Borel events. -/
theorem seven_returns_variation :
    eventGap 7 (planarCap (3/7)) = 27/49 ∧
    IsGreatest {r : ℝ | ∃ E : Set (ℝ × ℝ), MeasurableSet E ∧ E ⊆ planarCap 1 ∧
      r = |eventGap 7 E|} (27/49) := by
  obtain ⟨_, _, cap, optimum⟩ := corner_all_events_optimum (n := 7) (b := 2)
    (by norm_num)
  exact ⟨by norm_num [capCut] at cap ⊢; exact cap, by norm_num at optimum ⊢; exact optimum⟩

private noncomputable def uniformVariation (b : ℝ) : ℝ :=
  (b - 1) * (b + 1)^3 / (b^2 + b + 1)^2

theorem uniform_variation_complement (b : ℝ) :
    1 - uniformVariation b = (3*b^2 + 4*b + 2) / (b^2+b+1)^2 := by
  have hd : b^2 + b + 1 ≠ 0 := by
    intro he
    nlinarith only [sq_nonneg (b + 1/2), he]
  unfold uniformVariation
  apply (eq_div_iff (pow_ne_zero 2 hd)).mpr
  rw [sub_mul, one_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hd)]
  ring

theorem uniform_variation_gap_rate :
    Tendsto (fun b : ℝ => (1 - uniformVariation b) * b^2) atTop (𝓝 3) := by
  have hb : Tendsto (fun b : ℝ => b⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h₁ : Tendsto (fun b : ℝ => 3 + 4*b⁻¹ + 2*(b⁻¹)^2) atTop (𝓝 3) := by
    have h : Tendsto (fun b : ℝ => 3 + 4*b⁻¹ + 2*(b⁻¹)^2) atTop
        (𝓝 (3 + 4 * (0 : ℝ) + 2 * (0 : ℝ)^2)) :=
      (tendsto_const_nhds.add (hb.const_mul 4)).add ((hb.pow 2).const_mul 2)
    convert h using 1 <;> norm_num
  have h₂ : Tendsto (fun b : ℝ => (1 + b⁻¹ + (b⁻¹)^2)^2) atTop (𝓝 1) := by
    have h : Tendsto (fun b : ℝ => (1 + b⁻¹ + (b⁻¹)^2)^2) atTop
        (𝓝 ((1 + (0 : ℝ) + (0 : ℝ)^2)^2)) :=
      ((tendsto_const_nhds.add hb).add (hb.pow 2)).pow 2
    convert h using 1 <;> norm_num
  have h := h₁.div h₂ one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
  have hd : 0 < 1 + b⁻¹ + (b⁻¹)^2 := by positivity
  have he : 0 < b^2 + b + 1 := by positivity
  change (3+4*b⁻¹+2*(b⁻¹)^2)/(1+b⁻¹+(b⁻¹)^2)^2 =
    (1 - uniformVariation b) * b^2
  rw [uniform_variation_complement]
  field_simp [hb.ne', hd.ne', he.ne']

private theorem nat_succ_tendsto_atTop : Tendsto (fun n : ℕ => n+1) atTop atTop := by
  refine tendsto_atTop.2 fun k => (eventually_ge_atTop k).mono ?_
  intro n hn
  exact hn.trans (Nat.le_add_right n 1)

private theorem uniform_scalar_asymptotic :
    Tendsto (fun n : ℕ => (1 - uniformVariation (((n : ℝ)+1) ^ (1/3 : ℝ))) *
      (n : ℝ) ^ (2/3 : ℝ)) atTop (𝓝 3) := by
  let b : ℕ → ℝ := fun n => ((n : ℝ)+1) ^ (1/3 : ℝ)
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp nat_succ_tendsto_atTop
  have hb : Tendsto b atTop atTop :=
    (tendsto_rpow_atTop (show 0 < (1/3 : ℝ) by norm_num)).comp hcast
  have hmain : Tendsto (fun n => (1 - uniformVariation (b n)) * (b n)^2)
      atTop (𝓝 3) := uniform_variation_gap_rate.comp hb
  have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hsmall : Tendsto (fun n : ℕ => 1 / ((n : ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hratio : Tendsto (fun n : ℕ => (n : ℝ)/((n : ℝ)+1)) atTop (𝓝 1) := by
    have h := hone.sub hsmall
    rw [sub_zero] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    change 1 - 1 / ((n : ℝ)+1) = (n : ℝ)/((n : ℝ)+1)
    have hden : (n : ℝ)+1 ≠ 0 := by positivity
    field_simp
    ring
  have hp : Tendsto (fun n : ℕ => ((n : ℝ)/((n : ℝ)+1)) ^ (2/3 : ℝ))
      atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.one_rpow] using
      (Real.continuousAt_rpow_const 1 (2/3 : ℝ) (Or.inl one_ne_zero)).tendsto.comp hratio
  have hfinal := hmain.mul hp
  rw [mul_one] at hfinal
  refine hfinal.congr' (Eventually.of_forall fun n => ?_)
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hd : 0 < (n : ℝ) + 1 := by positivity
  have hpow := (Real.rpow_pos_of_pos hd (2/3 : ℝ)).ne'
  change ((1 - uniformVariation (b n)) * (b n)^2) *
      ((n : ℝ)/((n : ℝ)+1)) ^ (2/3 : ℝ) =
      (1 - uniformVariation (b n)) * (n : ℝ) ^ (2/3 : ℝ)
  have hsquare : (b n)^2 = ((n : ℝ)+1) ^ (2/3 : ℝ) := by
    dsimp [b]
    rw [← Real.rpow_mul_natCast hd.le]
    norm_num
  rw [hsquare, Real.div_rpow hn hd.le]
  field_simp [hpow]

/-- The complement of the supremum over all Borel discrepancies has scaled limit three. -/
theorem uniform_variation_asymptotic :
    Tendsto (fun n : ℕ =>
      (1 - sSup {r : ℝ | ∃ E : Set (ℝ × ℝ), MeasurableSet E ∧ E ⊆ planarCap 1 ∧
        r = |eventGap n E|}) * (n : ℝ) ^ (2/3 : ℝ)) atTop (𝓝 3) := by
  apply uniform_scalar_asymptotic.congr'
  refine Eventually.of_forall fun n => ?_
  let b : ℝ := ((n : ℝ) + 1) ^ (1/3 : ℝ)
  have hc : b^3 = (n : ℝ) + 1 := by
    dsimp [b]
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ (n : ℝ) + 1)]
    norm_num
  have heq := (corner_all_events_optimum (n := n) hc).2.2.2.csSup_eq
  simpa only [heq, uniformVariation, b]

end D5.S3.Geometry.UnitQuaternions.OctantRestart
