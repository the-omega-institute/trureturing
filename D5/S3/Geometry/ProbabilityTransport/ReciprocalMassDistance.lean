/- GID: D5/S3/Geometry/ProbabilityTransport/ReciprocalMassDistance
   generality: I
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/ReciprocalMassDistance
   mirror-E: none(waiver:noncomputational-measure-optimization)
   anchors: []
   utility: none
   digest: The essential upper endpoint controls the reciprocal cost of cancelling ordinary mass. -/

import D5.S3.Geometry.ProbabilityTransport.CarrierResidualRobustness

/-! # Reciprocal cost of removing ordinary mass -/

namespace CostTransport.ReciprocalMassDistance

open MeasureTheory Set Filter
open scoped ENNReal
open CostTransport.SignedResidualTailCheck (reciprocal_integrable)

private theorem correction_on_tail (Q : Measure ℝ) [IsFiniteMeasure Q]
    (a : ℝ) {r : ℝ} (hr : 0 < r) (hTail : 0 < Q (Ioi r)) :
    ∃ u : ℝ → ℝ, Integrable u Q ∧ (∫ w, u w ∂Q) = a ∧
      (∫ w, |u w / w| ∂Q) ≤ |a| / r := by
  let A := Ioi r
  let k := a / Q.real A
  let u := A.indicator (fun _ : ℝ => k)
  have hA : MeasurableSet A := measurableSet_Ioi
  have hMass : 0 < Q.real A := ENNReal.toReal_pos hTail.ne' (measure_ne_top Q A)
  have huI : Integrable u Q := (integrable_const _).indicator hA
  refine ⟨u, huI, ?_, ?_⟩
  · rw [integral_indicator_const _ hA]
    change Q.real A * (a / Q.real A) = a
    rw [mul_comm, div_mul_cancel₀ _ hMass.ne']
  · have hEq (w : ℝ) : |u w/w| = A.indicator (fun w => |k| / w) w := by
      by_cases hw : w ∈ A
      · have hpos : 0 < w := hr.trans hw
        simp [u, hw, abs_div, abs_of_pos hpos]
      · simp [u, hw]
    have hRestricted : Integrable (fun w => |k| / w) (Q.restrict A) := by
      exact reciprocal_integrable (Q.restrict A) _ (integrable_const _) hr
        ((ae_restrict_mem hA).mono fun w hw => (show r < w from hw).le)
    simp_rw [hEq]
    rw [integral_indicator hA]
    calc
      _ ≤ ∫ _ in A, |k| / r ∂Q := by
        refine integral_mono_ae hRestricted (integrable_const _)
          ((ae_restrict_mem hA).mono fun w hw => ?_)
        exact div_le_div_of_nonneg_left (abs_nonneg _) hr (show r < w from hw).le
      _ = |a| / r := by
        rw [setIntegral_const, smul_eq_mul]
        dsimp [k]
        rw [abs_div, abs_of_pos hMass]
        field_simp [hMass.ne']

/-- Reciprocal costs of changing a density into another integrable density of mass zero. -/
def massZeroCosts (Q : Measure ℝ) (e : ℝ → ℝ) : Set ℝ :=
  {d | ∃ h : ℝ → ℝ, Integrable h Q ∧ (∫ w, h w ∂Q) = 0 ∧
    d = ∫ w, |(e w - h w) / w| ∂Q}

private theorem cost_nonnegative (Q : Measure ℝ) (e : ℝ → ℝ) :
    BddBelow (massZeroCosts Q e) :=
  ⟨0, fun _ ⟨_h, _, _, hd⟩ => hd.symm ▸ integral_nonneg (fun _ => abs_nonneg _)⟩

private theorem cost_nonempty (Q : Measure ℝ) (e : ℝ → ℝ) :
    (massZeroCosts Q e).Nonempty :=
  ⟨_, 0, by simp, by simp, rfl⟩

private theorem distance_le_tail (Q : Measure ℝ) [IsFiniteMeasure Q]
    (e : ℝ → ℝ) (he : Integrable e Q) {r : ℝ} (hr : 0 < r) (hTail : 0 < Q (Ioi r)) :
    sInf (massZeroCosts Q e) ≤ |∫ w, e w ∂Q| / r := by
  obtain ⟨u, huI, huMass, huCost⟩ := correction_on_tail Q (∫ w, e w ∂Q) hr hTail
  let h := e - u
  have hMass : (∫ w, h w ∂Q) = 0 := by
    simp [h, Pi.sub_apply, integral_sub he huI, huMass]
  have hCost : (∫ w, |u w/w| ∂Q) ∈ massZeroCosts Q e := by
    refine ⟨h, he.sub huI, hMass, ?_⟩
    simp [h, Pi.sub_apply]
  exact (csInf_le (cost_nonnegative Q e) hCost).trans huCost

private theorem cost_lower_of_support (Q : Measure ℝ) (e : ℝ → ℝ) (he : Integrable e Q)
    {c s : ℝ} (hc : 0 < c) (hQ : ∀ᵐ w ∂Q, c ≤ w) (hs : 0 < s)
    (hSupport : ∀ᵐ w ∂Q, w ≤ s) :
    |∫ w, e w ∂Q| / s ≤ sInf (massZeroCosts Q e) := by
  apply le_csInf (cost_nonempty Q e)
  rintro d ⟨h, hh, hMass, rfl⟩
  let u := e - h
  have huI : Integrable u Q := he.sub hh
  have huRec := reciprocal_integrable Q u huI hc hQ
  have hU : (∫ w, u w ∂Q) = ∫ w, e w ∂Q := by
    rw [show (∫ w, u w ∂Q) = (∫ w, e w ∂Q) - ∫ w, h w ∂Q from integral_sub he hh,
      hMass, sub_zero]
  have hOrd : |∫ w, u w ∂Q| ≤ ∫ w, |u w| ∂Q := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := Q) u
  have hUpper : (∫ w, |u w| ∂Q) ≤ ∫ w, |u w / w| * s ∂Q := by
    refine integral_mono_ae huI.abs (huRec.abs.mul_const s) ?_
    filter_upwards [hQ, hSupport] with w hw hws
    have hwp := hc.trans_le hw
    have hEq : |u w| = |u w / w| * w := by
      rw [abs_div, abs_of_pos hwp, div_mul_cancel₀ _ hwp.ne']
    exact hEq.le.trans (mul_le_mul_of_nonneg_left hws (abs_nonneg _))
  rw [integral_mul_const] at hUpper
  rw [← hU]
  exact (div_le_iff₀ hs).mpr (hOrd.trans hUpper)

private theorem distance_eq_at_finite_support (Q : Measure ℝ) [IsFiniteMeasure Q] [NeZero Q]
    (e : ℝ → ℝ) (he : Integrable e Q)
    {c s : ℝ} (hc : 0 < c) (hQ : ∀ᵐ w ∂Q, c ≤ w)
    (hSupport : ∀ᵐ w ∂Q, w ≤ s) (hTail : ∀ r < s, 0 < Q (Ioi r)) :
    sInf (massZeroCosts Q e) = |∫ w, e w ∂Q| / s := by
  obtain ⟨w, hw⟩ := (hQ.and hSupport).exists
  have hs : 0 < s := hc.trans_le (hw.1.trans hw.2)
  refine le_antisymm ?_ (cost_lower_of_support Q e he hc hQ hs hSupport)
  by_contra! hh
  let D := sInf (massZeroCosts Q e)
  let a := |∫ w, e w ∂Q|
  have hD : 0 < D := (div_nonneg (abs_nonneg _) hs.le).trans_lt hh
  have ha : a / D < s := (div_lt_iff₀ hD).mpr (by
    have ht := (div_lt_iff₀ hs).mp hh
    linarith [mul_comm D s])
  obtain ⟨r, hr, hrs⟩ := exists_between ha
  have hrpos : 0 < r := (div_nonneg (abs_nonneg _) hD.le).trans_lt hr
  have hCost := distance_le_tail Q e he hrpos (hTail r hrs)
  have hv := (div_lt_iff₀ hD).mp hr
  have hh' : a / r < D := (div_lt_iff₀ hrpos).mpr (by linarith [mul_comm r D])
  exact (not_lt_of_ge hCost) hh'

private theorem distance_eq_zero_of_unbounded (Q : Measure ℝ) [IsFiniteMeasure Q]
    (e : ℝ → ℝ) (he : Integrable e Q) (hTail : ∀ r : ℝ, 0 < Q (Ioi r)) :
    sInf (massZeroCosts Q e) = 0 := by
  have hNonneg : 0 ≤ sInf (massZeroCosts Q e) := le_csInf (cost_nonempty Q e)
    (fun _ ⟨_, _, _, hd⟩ => hd.symm ▸ integral_nonneg (fun _ => abs_nonneg _))
  refine le_antisymm ?_ hNonneg
  by_contra! hh
  let D := sInf (massZeroCosts Q e)
  let a := |∫ w, e w ∂Q|
  let r := a / D + 1
  have hr : 0 < r := add_pos_of_nonneg_of_pos (div_nonneg (abs_nonneg _) hh.le) zero_lt_one
  have hu := distance_le_tail Q e he hr (hTail r)
  have hProd : a < D*r := by
    dsimp [r]
    rw [mul_add, mul_div_cancel₀ _ hh.ne', mul_one]
    linarith
  exact (not_lt_of_ge hu) ((div_lt_iff₀ hr).mpr hProd)

private theorem reciprocal_sub_le (Q : Measure ℝ) (f g : ℝ → ℝ)
    (hf : Integrable f Q) (hg : Integrable g Q) {c : ℝ}
    (hc : 0 < c) (hQ : ∀ᵐ w ∂Q, c ≤ w) :
    (∫ w, |(f w - g w)/w| ∂Q) ≤
      (∫ w, |f w/w| ∂Q) + ∫ w, |g w/w| ∂Q := by
  have hf' := reciprocal_integrable Q f hf hc hQ
  have hg' := reciprocal_integrable Q g hg hc hQ
  rw [← integral_add hf'.abs hg'.abs]
  simp_rw [sub_div]
  exact integral_mono (hf'.sub hg').abs (hf'.abs.add hg'.abs)
    (fun w => by simpa using abs_sub_le (f w/w) 0 (g w/w))

private theorem exists_mass_zero_near_with_budget (Q : Measure ℝ) [IsFiniteMeasure Q]
    (e : ℝ → ℝ) (he : Integrable e Q) {c ρ ε : ℝ}
    (hc : 0 < c) (hQ : ∀ᵐ w ∂Q, c ≤ w) (hTail : ∀ r : ℝ, 0 < Q (Ioi r))
    (hρ : 0 < ρ) (hε : 0 < ε) (hBudget : (∫ w, |e w/w| ∂Q) ≤ ρ) :
    ∃ h : ℝ → ℝ, Integrable h Q ∧ (∫ w, h w ∂Q) = 0 ∧
      (∫ w, |h w/w| ∂Q) ≤ ρ ∧ (∫ w, |(e w-h w)/w| ∂Q) < ε := by
  let a := ∫ w, e w ∂Q
  let δ := ε/4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let r := |a|/δ+1
  have hr : 0 < r := add_pos_of_nonneg_of_pos (div_nonneg (abs_nonneg _) hδ.le) zero_lt_one
  have hCost : |a| / r ≤ δ := by
    apply (div_le_iff₀ hr).mpr
    dsimp [r]
    rw [mul_add, mul_div_cancel₀ _ hδ.ne', mul_one]
    linarith
  obtain ⟨u, huI, huM, huC⟩ := correction_on_tail Q a hr (hTail r)
  have hSum : 0 < ρ+δ := add_pos hρ hδ
  let k := ρ / (ρ+δ)
  have hk : 0 ≤ k := div_nonneg hρ.le hSum.le
  have hk1 : k ≤ 1 := (div_le_one hSum).mpr (by linarith)
  have hkSum : k*(ρ+δ)=ρ := div_mul_cancel₀ _ hSum.ne'
  let h (w : ℝ) := k*(e w-u w)
  have hhI : Integrable h Q := (he.sub huI).const_mul k
  refine ⟨h, hhI, ?_, ?_, ?_⟩
  · change (∫ w, k*(e w-u w) ∂Q) = 0
    rw [integral_const_mul, integral_sub he huI, huM]
    simp [a]
  · change (∫ w, |(k*(e w-u w))/w| ∂Q) ≤ ρ
    simp_rw [mul_div_assoc, abs_mul, abs_of_nonneg hk]
    rw [integral_const_mul]
    calc
      _ ≤ k * ((∫ w, |e w / w| ∂Q) + ∫ w, |u w / w| ∂Q) :=
        mul_le_mul_of_nonneg_left (reciprocal_sub_le Q e u he huI hc hQ) hk
      _ ≤ k * (ρ+δ) := mul_le_mul_of_nonneg_left (add_le_add hBudget (huC.trans hCost)) hk
      _ = ρ := hkSum
  · let f (w : ℝ) := (1-k)*e w
    let g (w : ℝ) := -(k*u w)
    have hfI : Integrable f Q := he.const_mul _
    have hgI : Integrable g Q := (huI.const_mul k).neg
    have hDif (w : ℝ) : e w-h w = f w-g w := by dsimp [h,f,g]; ring
    have hF : (∫ w, |f w/w| ∂Q) ≤ (1-k)*ρ := by
      simp_rw [f, mul_div_assoc, abs_mul, abs_of_nonneg (sub_nonneg.mpr hk1)]
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hBudget (sub_nonneg.mpr hk1)
    have hG : (∫ w, |g w/w| ∂Q) ≤ k*δ := by
      simp_rw [g, neg_div, abs_neg, mul_div_assoc, abs_mul, abs_of_nonneg hk]
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (huC.trans hCost) hk
    simp_rw [hDif]
    have hLe := (reciprocal_sub_le Q f g hfI hgI hc hQ).trans (add_le_add hF hG)
    have hkδ := mul_le_mul_of_nonneg_right hk1 hδ.le
    have ht : (1-k)*ρ+k*δ < ε := by
      have hEq : (1-k)*ρ = k*δ := by linarith
      rw [hEq]
      have hδε : δ = ε/4 := rfl
      linarith
    exact hLe.trans_lt ht

open CostTransport.CarrierResidualRobustness (correction_add correction_sub)
open CostTransport.ReciprocalMomentCorrection (correction)

/-- If the finite carrier has positive mass arbitrarily far out, ordinary-mass
conserving errors and unrestricted errors give the same robust minimum test. -/
theorem stable_mass_zero_iff_unrestricted_of_unbounded (Q : Measure ℝ) [IsFiniteMeasure Q]
    (g : ℝ → ℝ) (hg : Integrable g Q) {c l q r ρ : ℝ}
    (hc : 0 < c) (hcl : c ≤ l) (hQ : ∀ᵐ w ∂Q, c ≤ w) (hq : q ∈ Icc l r)
    (hTail : ∀ x : ℝ, 0 < Q (Ioi x)) (hρ : 0 < ρ) :
    (∀ e : ℝ → ℝ, Integrable e Q → (∫ w, e w ∂Q) = 0 →
      (∫ w, |e w/w| ∂Q) ≤ ρ → IsMinOn (correction Q (g + e)) (Icc l r) q) ↔
    (∀ e : ℝ → ℝ, Integrable e Q → (∫ w, |e w/w| ∂Q) ≤ ρ →
      IsMinOn (correction Q (g + e)) (Icc l r) q) := by
  have hPos := hQ.mono fun _ hw => hc.trans_le hw
  have hqPos := hc.le.trans (hcl.trans hq.1)
  refine ⟨?_, fun h e he _ hb => h e he hb⟩
  intro h e he hb t ht
  let F (w : ℝ) := max (w-q) 0 - max (w-t) 0
  have hF (w : ℝ) : |F w| ≤ |t-q| := by
    simpa only [F, show w-q-(w-t) = t-q by ring] using abs_max_sub_max_le_abs (w-q) (w-t) 0
  have hMeas : Measurable F := by unfold F; fun_prop
  have htPos := hc.le.trans (hcl.trans ht.1)
  let D := correction Q g t - correction Q g q
  have bound_iff (u : ℝ → ℝ) (hu : Integrable u Q) :
      correction Q (g + u) q ≤ correction Q (g + u) t ↔
        (∫ w, (u w/w)*F w ∂Q) ≤ D := by
    rw [correction_add Q g u hg hu hPos hqPos, correction_add Q g u hg hu hPos htPos]
    dsimp only [D,F]
    rw [← correction_sub Q u hu hPos hqPos htPos]
    constructor <;> intro h <;> linarith
  change correction Q (g + e) q ≤ correction Q (g + e) t
  apply (bound_iff e he).mpr
  by_contra! hBad
  let P := ∫ w, (e w/w)*F w ∂Q
  let B := |t-q|
  let ε := (P-D)/(B+1)
  have hB : 0 ≤ B := abs_nonneg _
  have hBP : 0 < B+1 := by linarith
  have hε : 0 < ε := div_pos (sub_pos.mpr hBad) hBP
  obtain ⟨u, hu, huz, hub, huNear⟩ := exists_mass_zero_near_with_budget Q e he hc hQ hTail hρ hε hb
  have huD := (bound_iff u hu).mp (h u hu huz hub ht)
  have hE := reciprocal_integrable Q e he hc hQ
  have hU := reciprocal_integrable Q u hu hc hQ
  have hEB : Integrable (fun w => (e w/w)*F w) Q :=
    hE.mul_bdd (c := B) hMeas.aestronglyMeasurable
      (Eventually.of_forall fun w => by simpa only [Real.norm_eq_abs] using hF w)
  have hUB : Integrable (fun w => (u w/w)*F w) Q :=
    hU.mul_bdd (c := B) hMeas.aestronglyMeasurable
      (Eventually.of_forall fun w => by simpa only [Real.norm_eq_abs] using hF w)
  have hNear : P - (∫ w, (u w/w)*F w ∂Q) ≤
      (∫ w, |(e w-u w)/w| ∂Q)*B := by
    dsimp only [P]
    rw [← integral_sub hEB hUB, ← integral_mul_const]
    simp_rw [sub_div]
    refine integral_mono (hEB.sub hUB) ((hE.sub hU).abs.mul_const B) (fun w => ?_)
    rw [← sub_mul]
    exact (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hF w) (abs_nonneg _))
  have hLim : ε*B < P-D := by
    have hEq : ε*(B+1)=P-D := div_mul_cancel₀ _ hBP.ne'
    linarith
  have hSharp := (mul_le_mul_of_nonneg_right huNear.le hB).trans_lt hLim
  exact (not_lt_of_ge (by linarith [huD, hNear])) hSharp

/-- The least reciprocal cost of removing ordinary mass is its absolute value
divided by the finite essential endpoint. An infinite endpoint gives infimum zero. -/
theorem distance_eq_div_essential_endpoint (Q : Measure ℝ) [IsFiniteMeasure Q] [NeZero Q]
    (e : ℝ → ℝ) (he : Integrable e Q)
    {c : ℝ} (hc : 0 < c) (hQ : ∀ᵐ w ∂Q, c ≤ w) :
    sInf (massZeroCosts Q e) =
      |∫ w, e w ∂Q| / (essSup (fun w => ENNReal.ofReal w) Q).toReal := by
  let M := essSup (fun w => ENNReal.ofReal w) Q
  have upper_of_null (r : ℝ) (hz : Q (Ioi r) = 0) : M ≤ ENNReal.ofReal r := by
    have hae : ∀ᵐ w ∂Q, w ≤ r := ae_iff.mpr (by simpa only [not_le, ← mem_Ioi, Set.ofPred_mem_eq] using hz)
    exact essSup_le_of_ae_le _ (hae.mono fun _ hw => ENNReal.ofReal_le_ofReal hw)
  by_cases hm : M = ∞
  · have hTail (r : ℝ) : 0 < Q (Ioi r) := by
      by_contra! h
      have hb := upper_of_null r (le_antisymm h bot_le)
      rw [hm, top_le_iff] at hb
      exact ENNReal.ofReal_ne_top hb
    change sInf (massZeroCosts Q e) = _ / M.toReal
    rw [distance_eq_zero_of_unbounded Q e he hTail, hm, ENNReal.toReal_top, div_zero]
  · have hSupport : ∀ᵐ w ∂Q, w ≤ M.toReal := by
      filter_upwards [ENNReal.ae_le_essSup (μ := Q) (fun w => ENNReal.ofReal w), hQ] with w hw hwc
      simpa only [ENNReal.toReal_ofReal (hc.le.trans hwc)] using ENNReal.toReal_mono hm hw
    obtain ⟨w, hws⟩ := (hQ.and hSupport).exists
    have hs : 0 < M.toReal := hc.trans_le (hws.1.trans hws.2)
    have hTail (r : ℝ) (hr : r < M.toReal) : 0 < Q (Ioi r) := by
      by_contra! h
      have hBound := ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (upper_of_null r (le_antisymm h bot_le))
      rw [ENNReal.toReal_ofReal'] at hBound
      exact (not_le_of_gt (max_lt hr hs)) hBound
    exact distance_eq_at_finite_support Q e he hc hQ hSupport hTail

end CostTransport.ReciprocalMassDistance
