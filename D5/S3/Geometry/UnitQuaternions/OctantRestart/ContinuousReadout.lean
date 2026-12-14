/- GID: D5/S3/Geometry/UnitQuaternions/OctantRestart/ContinuousReadout
   generality: I
   mirror-B: none(waiver:evidence-not-specified-by-formal-manifest)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A continuous illumination positive at the marked corner has the stated cap mass and limiting variation. -/

import D5.S3.Geometry.UnitQuaternions.OctantRestart.PlanarArea
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.SpecificLimits.Basic

/-!
A continuous illumination positive at the marked corner has the stated cap mass and limiting variation.

The author derives the area and restart laws in the research comment associated with
formalization request #1598.
-/

open Set MeasureTheory Filter
open scoped Pointwise Topology

namespace D5.S3.Geometry.UnitQuaternions.OctantRestart

private noncomputable def heldCap (n : ℕ) : Set (ℝ × ℝ) :=
  planarCap (1 / (1 + (n : ℝ)))

private theorem heldCap_sub (n : ℕ) : heldCap n ⊆ planarCap 1 := by
  intro z hz
  have hn : (1 : ℝ) ≤ 1+n := le_add_of_nonneg_right (Nat.cast_nonneg n)
  have hd : (0 : ℝ) < 1+n := by positivity
  have hsmall : 1 / (1 + (n : ℝ)) ≤ 1 :=
    (div_le_iff₀ hd).mpr ((one_mul (1 + (n : ℝ))).symm ▸ hn)
  exact ⟨hz.1, hz.2.1, hz.2.2.trans hsmall⟩

private theorem corner_mem : (0 : ℝ × ℝ) ∈ planarCap 1 :=
  ⟨le_rfl, le_rfl, by norm_num⟩

theorem held_corner_mass_scaled (w : ℝ × ℝ → ℝ)
    (hw : ContinuousWithinAt w (planarCap 1) 0) (hint : IntegrableOn w (planarCap 1) planarArea) :
    Tendsto (fun n : ℕ => ((n : ℝ)+1)^2 *
      ((∫ z in heldCap n, w z ∂planarArea) / (planarArea (planarCap 1)).toReal))
      atTop (𝓝 (w 0)) := by
  have hsmall : Tendsto (fun n : ℕ => 1 / (1 + (n : ℝ))) atTop (𝓝 0) := by
    simpa only [add_comm (1 : ℝ)] using
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0))
  have hC := Metric.continuousWithinAt_iff.mp hw
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := hC (ε/2) (by positivity)
  filter_upwards [hsmall.eventually_lt_const hδ] with n hn
  set C := heldCap n
  let V := (planarArea (planarCap 1)).toReal
  have hsub : C ⊆ planarCap 1 := heldCap_sub n
  have hfinite : planarArea C < ⊤ :=
    (measure_mono hsub).trans_lt volume_planarCap_unit_lt_top
  have hV : 0 < V :=
    ENNReal.toReal_pos volume_planarCap_unit_pos.ne' volume_planarCap_unit_lt_top.ne
  have ha : 0 < 1 / (1 + (n : ℝ)) := by positivity
  have hmass : (planarArea C).toReal = V / ((n : ℝ)+1)^2 := by
    change (planarArea (planarCap (1 / (1 + (n : ℝ))))).toReal = _
    rw [volume_planarCap _ ha.le, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)]
    simp only [div_eq_mul_inv, one_mul, inv_pow, add_comm (1 : ℝ) n]
    ring
  have hW : IntegrableOn w C planarArea :=
    hint.mono_set hsub
  have hconstant : IntegrableOn (fun _ : ℝ × ℝ => w 0) C planarArea :=
    integrableOn_const hfinite.ne
  have hbound : ∀ z ∈ C, ‖w z - w 0‖ ≤ ε/2 := by
    intro z hz
    have hsum : z.1 + z.2 ≤ 1 / (1 + (n : ℝ)) := hz.2.2
    have hnorm : dist z 0 ≤ 1 / (1 + (n : ℝ)) := by
      rw [dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hz.1, abs_of_nonneg hz.2.1, max_le_iff]
      exact ⟨(le_add_of_nonneg_right hz.2.1).trans hsum,
        (le_add_of_nonneg_left hz.1).trans hsum⟩
    have h := hclose (hsub hz) (hnorm.trans_lt hn)
    simpa [Real.dist_eq, Real.norm_eq_abs] using h.le
  have hint := norm_setIntegral_le_of_norm_le_const hfinite hbound
  rw [integral_sub hW hconstant, setIntegral_const, Measure.real, smul_eq_mul, hmass] at hint
  rw [Real.dist_eq]
  have hfactor : 0 < ((n : ℝ)+1)^2 / V := by positivity
  have hcoeff : ((n : ℝ)+1)^2 / V * (V / ((n : ℝ)+1)^2) = 1 := by
    field_simp
  have hscaled := mul_le_mul_of_nonneg_left hint hfactor.le
  rw [Real.norm_eq_abs, ← abs_of_nonneg hfactor.le, ← abs_mul] at hscaled
  have htarget :
      ((n : ℝ)+1)^2 / V * ((∫ z in C, w z ∂planarArea) -
        V / ((n : ℝ)+1)^2 * w 0) =
      ((n : ℝ)+1)^2 * ((∫ z in C, w z ∂planarArea) / V) - w 0 := by
    rw [mul_sub, ← mul_assoc, hcoeff, one_mul]
    ring
  rw [htarget, abs_of_pos hfactor] at hscaled
  have hRhs : ((n : ℝ)+1)^2 / V * (ε/2 * (V / ((n : ℝ)+1)^2)) = ε/2 := by
    rw [mul_left_comm, hcoeff, mul_one]
  exact (hscaled.trans_eq hRhs).trans_lt (by linarith)

private noncomputable def heldMass (w : ℝ × ℝ → ℝ) (n : ℕ) : ℝ :=
  (∫ z in heldCap n, w z ∂planarArea) / (planarArea (planarCap 1)).toReal

private theorem image_heldCap (n m : ℕ) :
    cornerCoordinates n '' heldCap m = heldCap (n+m) := by
  unfold heldCap
  rw [cornerCoordinates_image_cap n (by positivity)]
  congr 1
  push_cast
  have hm : (0 : ℝ) < 1+m := by positivity
  have hnm : (0 : ℝ) < 1 + (n : ℝ) + m := by positivity
  have hd : (0 : ℝ) < 1 + (n : ℝ) * (1 / (1+(m : ℝ))) := by positivity
  field_simp [hm.ne', hnm.ne', hd.ne'] <;> ring


private theorem scale_ratio (n m : ℕ) :
    ((1 + (m : ℝ) / ((n : ℝ)+1))^2)⁻¹ =
      ((n : ℝ)+1)^2 / (((n+m : ℕ) : ℝ)+1)^2 := by
  push_cast
  have hn : (0 : ℝ) < n+1 := by positivity
  have hnm : (0 : ℝ) < n+m+1 := by positivity
  have h : 1 + (m : ℝ) / ((n : ℝ)+1) =
      ((n : ℝ)+(m : ℝ)+1) / ((n : ℝ)+1) := by
    apply (eq_div_iff hn.ne').mpr
    rw [add_mul, one_mul, div_mul_cancel₀ _ hn.ne']
    ring
  rw [h, div_pow, inv_div]

private theorem scaled_mass_cancel {a b x y : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (b*x)/(a*y)*(a/b) = x/y := by
  rw [div_mul_div_comm,
    show b*x*a = (a*b)*x by ring,
    show a*y*b = (a*b)*y by ring,
    mul_div_mul_left _ _ (mul_ne_zero ha hb)]


private theorem tendsto_add_nat_const (m : ℕ) : Tendsto (fun n : ℕ => n+m) atTop atTop := by
  refine tendsto_atTop.2 fun k => (eventually_ge_atTop k).mono ?_
  intro n h
  exact h.trans (Nat.le_add_right n m)

private theorem tendsto_scale_sq (m : ℕ) :
    Tendsto (fun n : ℕ => (1 + (m : ℝ) / ((n : ℝ)+1))^2) atTop (𝓝 1) := by
  have hn : Tendsto (fun n : ℕ => 1 / ((n : ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hconst : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have h := (hconst.add (hn.const_mul (m : ℝ))).pow 2
  simpa [div_eq_mul_inv] using h

private theorem scaled_ratio_tendsto (M : ℕ → ℝ) (l : ℝ) (m : ℕ)
    (hl : l ≠ 0) (hs : Tendsto (fun n : ℕ => ((n : ℝ)+1)^2 * M n) atTop (𝓝 l)) :
    Tendsto (fun n : ℕ => M (n+m) / M n) atTop (𝓝 1) := by
  let S : ℕ → ℝ := fun n => ((n : ℝ)+1)^2 * M n
  change Tendsto S atTop (𝓝 l) at hs
  have hratio : Tendsto (fun n : ℕ => S (n+m) / S n) atTop (𝓝 1) := by
    have hpair : Tendsto (fun n : ℕ => (S (n+m), S n)) atTop (𝓝 (l, l)) :=
      (hs.comp (tendsto_add_nat_const m)).prodMk_nhds hs
    have hdiv : ContinuousAt (fun z : ℝ × ℝ => z.1 / z.2) (l, l) :=
      continuousAt_fst.div continuousAt_snd hl
    simpa only [Function.comp_def, div_self hl] using hdiv.tendsto.comp hpair
  have ht : Tendsto
      (fun n : ℕ => (S (n+m) / S n) * ((1 + (m : ℝ) / ((n : ℝ)+1))^2)⁻¹)
      atTop (𝓝 1) := by
    simpa only [inv_one, mul_one] using hratio.mul ((tendsto_scale_sq m).inv₀ one_ne_zero)
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  dsimp only [S]
  rw [scale_ratio n m]
  have h₁ : ((n : ℝ)+1)^2 ≠ 0 := by positivity
  have h₂ : (((n+m : ℕ) : ℝ)+1)^2 ≠ 0 := by positivity
  exact scaled_mass_cancel h₁ h₂

theorem held_corner_mass_ratio (w : ℝ × ℝ → ℝ)
    (hw : ContinuousWithinAt w (planarCap 1) 0) (hint : IntegrableOn w (planarCap 1) planarArea)
    (hnonzero : w 0 ≠ 0) (m : ℕ) :
    Tendsto (fun n : ℕ => heldMass w (n+m) / heldMass w n) atTop (𝓝 1) :=
  scaled_ratio_tendsto (heldMass w) (w 0) m hnonzero (held_corner_mass_scaled w hw hint)

private noncomputable def freshMass (w : ℝ × ℝ → ℝ) (E : Set (ℝ × ℝ)) : ℝ :=
  (∫ z in E, w z ∂planarArea) / (planarArea (planarCap 1)).toReal

private noncomputable def conditionalMass (w : ℝ × ℝ → ℝ) (n : ℕ)
    (E : Set (ℝ × ℝ)) : ℝ :=
  freshMass w (cornerCoordinates n '' E) / heldMass w n

private theorem held_mass_tendsto_zero (w : ℝ × ℝ → ℝ)
    (hw : ContinuousOn w (planarCap 1)) : Tendsto (heldMass w) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => 1 / ((n : ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h' := (held_corner_mass_scaled w (hw 0 corner_mem)
    (hw.integrableOn_compact isCompact_planarCap_unit)).mul (h.pow 2)
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] at h'
  refine h'.congr' (Eventually.of_forall fun n => ?_)
  change (((n : ℝ)+1)^2 * heldMass w n) * (1 / ((n : ℝ)+1))^2 = heldMass w n
  have hnonzero : (n : ℝ)+1 ≠ 0 := by positivity
  rw [div_pow, one_pow, ← div_eq_mul_one_div, mul_comm,
    mul_div_cancel_right₀ _ (pow_ne_zero _ hnonzero)]

theorem continuous_corner_event_witness (w : ℝ × ℝ → ℝ)
    (hw : ContinuousOn w (planarCap 1)) (hpos : 0 < w 0) {ε : ℝ} (he : 0 < ε) :
    ∃ E : Set (ℝ × ℝ), MeasurableSet E ∧ E ⊆ planarCap 1 ∧
      ∀ᶠ n : ℕ in atTop, 1-ε < conditionalMass w n E - freshMass w E := by
  have hsmall := (held_mass_tendsto_zero w hw).eventually_lt_const (show 0 < ε/2 by positivity)
  obtain ⟨m, hm⟩ := hsmall.exists
  refine ⟨heldCap m, (isClosed_planarCap _).measurableSet, heldCap_sub m, ?_⟩
  have hbound : 1 - ε/2 < 1 := by linarith
  have hratio := held_corner_mass_ratio w (hw 0 corner_mem)
    (hw.integrableOn_compact isCompact_planarCap_unit) hpos.ne' m
  filter_upwards [hratio.eventually_const_lt hbound] with n hn
  change 1-ε < freshMass w (cornerCoordinates n '' heldCap m) / heldMass w n - heldMass w m
  rw [image_heldCap n m]
  change 1 - ε/2 < heldMass w (n+m) / heldMass w n at hn
  change 1-ε < heldMass w (n+m) / heldMass w n - heldMass w m
  linarith only [hn, hm]

private noncomputable def weightedVariation (w : ℝ × ℝ → ℝ) (n : ℕ) : ℝ :=
  sSup {r | ∃ E : Set (ℝ × ℝ), MeasurableSet E ∧ E ⊆ planarCap 1 ∧
    r = |conditionalMass w n E - freshMass w E|}

theorem continuous_corner_variation_tendsto_one (w : ℝ × ℝ → ℝ)
    (hw : ContinuousOn w (planarCap 1))
    (hnonneg : ∀ z ∈ planarCap 1, 0 ≤ w z) (hpos : 0 < w 0)
    (hnormalized : freshMass w (planarCap 1) = 1) :
    Tendsto (weightedVariation w) atTop (𝓝 1) := by
  have hV : 0 ≤ (planarArea (planarCap 1)).toReal := ENNReal.toReal_nonneg
  have hint : IntegrableOn w (planarCap 1) planarArea :=
    hw.integrableOn_compact isCompact_planarCap_unit
  have hmono (E F : Set (ℝ × ℝ)) (hEF : E ⊆ F) (hF : F ⊆ planarCap 1) :
      freshMass w E ≤ freshMass w F := by
    have hc : ∀ᵐ z ∂planarArea.restrict (planarCap 1), z ∈ planarCap 1 :=
      ae_restrict_mem (isClosed_planarCap _).measurableSet
    have hnonnegF : 0 ≤ᵐ[planarArea.restrict F] w :=
      (ae_mono (Measure.restrict_mono hF le_rfl)) (hc.mono hnonneg)
    exact div_le_div_of_nonneg_right
      (setIntegral_mono_set (hint.mono_set hF) hnonnegF (Eventually.of_forall hEF)) hV
  have hzero (E : Set (ℝ × ℝ)) (hE : E ⊆ planarCap 1) : 0 ≤ freshMass w E := by
    simpa [freshMass] using hmono ∅ E (empty_subset _) hE
  have hbound (n : ℕ) :
      1 ∈ upperBounds {r : ℝ | ∃ E : Set (ℝ × ℝ), MeasurableSet E ∧ E ⊆ planarCap 1 ∧
        r = |conditionalMass w n E - freshMass w E|} := by
    rintro _ ⟨E, _, hE, rfl⟩
    have himg : cornerCoordinates n '' E ⊆ heldCap n := by
      simpa only [heldCap, cornerCoordinates_image_cap n zero_le_one, mul_one]
        using image_mono (f := cornerCoordinates n) hE
    have hheld : heldMass w n = freshMass w (heldCap n) := rfl
    have hfull : freshMass w E ≤ 1 := (hmono E _ hE Subset.rfl).trans_eq hnormalized
    have hden : 0 ≤ heldMass w n := hzero _ (heldCap_sub n)
    have hcond₀ : 0 ≤ conditionalMass w n E :=
      div_nonneg (hzero _ (himg.trans (heldCap_sub n))) hden
    have hcond₁ : conditionalMass w n E ≤ 1 := by
      rcases hden.eq_or_lt with h | h
      · simp [conditionalMass, ← h]
      · exact (div_le_one h).mpr ((hmono _ _ himg (heldCap_sub n)).trans_eq hheld.symm)
    rw [abs_le]
    constructor <;> linarith only [hcond₀, hcond₁, hfull, hzero E hE]
  have hupper (n : ℕ) : weightedVariation w n ≤ 1 := by
    unfold weightedVariation
    apply csSup_le
    · exact ⟨_, ⟨∅, MeasurableSet.empty, empty_subset _, rfl⟩⟩
    · exact hbound n
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    obtain ⟨E, hm, hE, he⟩ :=
      continuous_corner_event_witness w hw hpos (sub_pos.mpr ha)
    filter_upwards [he] with n hn
    have hmem :
        |conditionalMass w n E - freshMass w E| ∈
          {r : ℝ | ∃ F : Set (ℝ × ℝ), MeasurableSet F ∧ F ⊆ planarCap 1 ∧
            r = |conditionalMass w n F - freshMass w F|} := ⟨E, hm, hE, rfl⟩
    have hlo : a < conditionalMass w n E - freshMass w E := by linarith only [hn]
    exact (hlo.trans_le (le_abs_self _)).trans_le (le_csSup ⟨1, hbound n⟩ hmem)
  · intro a ha
    exact Eventually.of_forall fun n => (hupper n).trans_lt ha

end D5.S3.Geometry.UnitQuaternions.OctantRestart
