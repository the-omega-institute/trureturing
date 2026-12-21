/- GID: D5/S3/Geometry/ProbabilityTransport/JointCappedCompact
   generality: I
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/JointCappedCompact
   mirror-E: none(waiver:noncomputational-measure-optimization)
   anchors: []
   utility: none
   digest: Relaxing additions to supported measures preserves capped readout bounds on compact support. -/

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

open Set MeasureTheory
open scoped ENNReal

namespace CostTransport.JointCappedCompact

private noncomputable def moment (G : ℝ → ℝ × ℝ) (P : Measure ℝ) : ℝ × ℝ := ∫ t, G t ∂P

private def momentRange (Q : Measure ℝ) (G : ℝ → ℝ × ℝ) : Set (ℝ × ℝ) :=
  {x | ∃ P : Measure ℝ, IsProbabilityMeasure P ∧ P ≪ Q ∧ Integrable G P ∧ x = moment G P}

private theorem convex_momentRange (Q : Measure ℝ) (G : ℝ → ℝ × ℝ) :
    Convex ℝ (momentRange Q G) := by
  rintro _ ⟨P, hP, hPQ, hGP, rfl⟩ _ ⟨R, hR, hRQ, hGR, rfl⟩ a b ha hb hab
  have := hP
  have := hR
  let S := ENNReal.ofReal a • P + ENNReal.ofReal b • R
  refine ⟨S, ⟨?_⟩, ?_, ?_, ?_⟩
  · simp [S, Measure.add_apply, ENNReal.ofReal_add ha hb |>.symm, hab]
  · exact (hPQ.smul_left _).add_left (hRQ.smul_left _)
  · exact (hGP.smul_measure ENNReal.ofReal_ne_top).add_measure
      (hGR.smul_measure ENNReal.ofReal_ne_top)
  · unfold S moment
    rw [integral_add_measure (hGP.smul_measure ENNReal.ofReal_ne_top)
      (hGR.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure]
    simp [ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]

private theorem support_integrable {Q P : Measure ℝ} [IsFiniteMeasure P]
    {G : ℝ → ℝ × ℝ} (hK : IsCompact Q.support)
    (hG : ContinuousOn G Q.support) (hPK : ∀ᵐ t ∂P, t ∈ Q.support) :
    Integrable G P := by
  have h := hG.integrableOn_compact (μ := P) hK
  rw [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hPK] at h
  exact h

private theorem support_point_in_moment_closure
    {Q : Measure ℝ} [IsFiniteMeasure Q] {G : ℝ → ℝ × ℝ}
    (hK : IsCompact Q.support) (hG : ContinuousOn G Q.support)
    (x : ℝ) (hx : x ∈ Q.support) :
    G x ∈ closure (momentRange Q G) := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have hgx : ContinuousWithinAt G Q.support x := hG x hx
  obtain ⟨δ, hδ, hnear⟩ :=
    Metric.continuousWithinAt_iff.mp hgx (ε / 2) (by linarith)
  -- Restrict the reference measure to a positive-mass neighborhood.
  let U := Metric.ball x δ ∩ Q.support
  have hU : MeasurableSet U := Metric.isOpen_ball.measurableSet.inter hK.measurableSet
  have hMass : Q U ≠ 0 := by
    have heq : U =ᵐ[Q] Metric.ball x δ := by
      filter_upwards [Q.support_mem_ae] with y hy
      simp [U, hy]
    rw [measure_congr heq]
    exact ((Measure.mem_support_iff_forall x).mp hx _ (Metric.ball_mem_nhds x hδ)).ne'
  let P := (Q U)⁻¹ • Q.restrict U
  have hP : IsProbabilityMeasure P := ⟨by
    simp [P, ENNReal.inv_mul_cancel hMass (measure_ne_top Q U)]⟩
  have := hP
  have hPQ : P ≪ Q := Measure.absolutelyContinuous_of_le Measure.restrict_le_self |>.smul_left _
  have hPU : ∀ᵐ y ∂P, y ∈ U := by
    have hlocal : P ≪ Q.restrict U := Measure.AbsolutelyContinuous.rfl.smul_left _
    exact (ae_restrict_mem hU).filter_mono hlocal.ae_le
  have hGP := support_integrable hK hG (hPU.mono fun _ hy => hy.2)
  refine ⟨moment G P, ⟨P, hP, hPQ, hGP, rfl⟩, ?_⟩
  have hbound : ∀ᵐ y ∂P, ‖G y - G x‖ ≤ ε / 2 := by
    filter_upwards [hPU] with y hy
    exact (by simpa [dist_eq_norm] using hnear hy.2 hy.1 : ‖G y - G x‖ < ε / 2).le
  have hint := norm_integral_le_of_norm_le_const hbound
  rw [integral_sub hGP (integrable_const _)] at hint
  simp [integral_const, Measure.real] at hint
  rw [dist_comm, dist_eq_norm]
  exact lt_of_le_of_lt hint (half_lt_self hε)

private theorem relaxed_moment_in_closure {Q P : Measure ℝ} [IsFiniteMeasure Q]
    [IsProbabilityMeasure P] {G : ℝ → ℝ × ℝ}
    (hK : IsCompact Q.support) (hG : ContinuousOn G Q.support)
    (hPK : ∀ᵐ t ∂P, t ∈ Q.support) :
    moment G P ∈ closure (momentRange Q G) :=
  (convex_momentRange Q G).closure.integral_mem isClosed_closure
    (hPK.mono fun x hx => support_point_in_moment_closure hK hG x hx)
    (support_integrable hK hG hPK)


private theorem correct_first_coordinate_one_side
    (s side : Set (ℝ × ℝ)) (hs : Convex ℝ s) (p a : ℝ × ℝ)
    (ha : a ∈ s) (hne : a.1 ≠ p.1)
    (hside : ∀ q ∈ side, (q.1 ≤ p.1 ∧ p.1 < a.1) ∨ (a.1 < p.1 ∧ p.1 ≤ q.1))
    (hp : p ∈ closure (s ∩ side)) :
    p ∈ closure {q ∈ s | q.1 = p.1} := by
  -- The mixing weight tends to zero at the target moment pair.
  let weight (q : ℝ × ℝ) := (p.1 - q.1) / (a.1 - q.1)
  let fix (q : ℝ × ℝ) := (1 - weight q) • q + weight q • a
  have hcont_w : ContinuousAt weight p := by
    unfold weight
    exact (continuousAt_const.sub continuousAt_fst).div
      (continuousAt_const.sub continuousAt_fst) (sub_ne_zero.mpr hne)
  have hcont : ContinuousAt fix p := by
    unfold fix
    fun_prop
  have hfix : fix p = p := by simp [fix, weight]
  suffices hc : fix p ∈ closure {q ∈ s | q.1 = p.1} by simpa only [hfix] using hc
  apply closure_mono _ (mem_closure_image hcont hp)
  rintro _ ⟨q, ⟨hq, hqside⟩, rfl⟩
  rcases hside q hqside with ⟨hqp, hpa⟩ | ⟨hap, hpq⟩
  · have hden : 0 < a.1 - q.1 := by linarith
    have hw₀ : 0 ≤ weight q := div_nonneg (sub_nonneg.mpr hqp) hden.le
    have hw₁ : weight q ≤ 1 := (div_le_iff₀ hden).mpr (by linarith)
    refine ⟨hs hq ha (by linarith) hw₀ (by ring), ?_⟩
    change (1 - weight q) * q.1 + weight q * a.1 = p.1
    have hmul : weight q * (a.1 - q.1) = p.1 - q.1 := div_mul_cancel₀ _ hden.ne'
    calc
      (1 - weight q) * q.1 + weight q * a.1 = q.1 + weight q * (a.1 - q.1) := by ring
      _ = p.1 := by rw [hmul]; ring
  · have hden : a.1 - q.1 < 0 := by linarith
    have hw₀ : 0 ≤ weight q := div_nonneg_of_nonpos (sub_nonpos.mpr hpq) hden.le
    have hw₁ : weight q ≤ 1 := (div_le_iff_of_neg hden).mpr (by linarith)
    refine ⟨hs hq ha (by linarith) hw₀ (by ring), ?_⟩
    change (1 - weight q) * q.1 + weight q * a.1 = p.1
    have hmul : weight q * (a.1 - q.1) = p.1 - q.1 := div_mul_cancel₀ _ hden.ne
    calc
      (1 - weight q) * q.1 + weight q * a.1 = q.1 + weight q * (a.1 - q.1) := by ring
      _ = p.1 := by rw [hmul]; ring

private theorem correct_first_coordinate (s : Set (ℝ × ℝ)) (hs : Convex ℝ s)
    (p l r : ℝ × ℝ) (hp : p ∈ closure s) (hl : l ∈ s) (hr : r ∈ s)
    (hlp : l.1 < p.1) (hpr : p.1 < r.1) :
    p ∈ closure {q ∈ s | q.1 = p.1} := by
  let lo : Set (ℝ × ℝ) := {q | q.1 ≤ p.1}
  let hi : Set (ℝ × ℝ) := {q | p.1 ≤ q.1}
  have hsplit : s = (s ∩ lo) ∪ (s ∩ hi) := by
    ext q
    constructor
    · intro hq
      rcases le_total q.1 p.1 with h | h
      · exact Or.inl ⟨hq, h⟩
      · exact Or.inr ⟨hq, h⟩
    · rintro (⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq
  rw [hsplit, closure_union] at hp
  rcases hp with hp | hp
  · exact correct_first_coordinate_one_side s lo hs p r hr hpr.ne'
      (fun _ hq => Or.inl ⟨hq, hpr⟩) hp
  · exact correct_first_coordinate_one_side s hi hs p l hl hlp.ne
      (fun _ hq => Or.inr ⟨hlp, hq⟩) hp


private theorem support_endpoint_readout {P : Measure ℝ} [IsProbabilityMeasure P]
    (F : ℝ → ℝ) (a : ℝ) (hi : Integrable (fun t : ℝ => t) P)
    (hmean : (∫ t : ℝ, t ∂P) = a)
    (hbound : (∀ᵐ t ∂P, a ≤ t) ∨ (∀ᵐ t ∂P, t ≤ a)) :
    (∫ t, F t ∂P) = F a := by
  -- At an endpoint the deviation has one sign and integral zero.
  have heq : ∀ᵐ t ∂P, t = a := by
    rcases hbound with hlow | hupp
    · have hn : 0 ≤ᵐ[P] fun t : ℝ => t - a := hlow.mono fun t ht => sub_nonneg.mpr ht
      have hzero : (∫ t : ℝ, t - a ∂P) = 0 := by
        rw [integral_sub hi (integrable_const _), integral_const, hmean]
        simp [Measure.real]
      exact ((integral_eq_zero_iff_of_nonneg_ae hn (hi.sub (integrable_const _))).mp hzero).mono
        (fun t ht => sub_eq_zero.mp ht)
    · have hn : 0 ≤ᵐ[P] fun t : ℝ => a - t := hupp.mono fun t ht => sub_nonneg.mpr ht
      have hzero : (∫ t : ℝ, a - t ∂P) = 0 := by
        rw [integral_sub (integrable_const _) hi, integral_const, hmean]
        simp [Measure.real]
      exact ((integral_eq_zero_iff_of_nonneg_ae hn ((integrable_const a).sub hi)).mp hzero).mono
        (fun t ht => (sub_eq_zero.mp ht).symm)
  exact integral_eq_const (heq.mono fun t ht => congrArg F ht)

private theorem approximate_probability_readout
    (Q P N : Measure ℝ) [IsFiniteMeasure Q] [IsProbabilityMeasure P] [IsProbabilityMeasure N]
    (F : ℝ → ℝ) (hK : IsCompact Q.support) (hF : ContinuousOn F Q.support)
    (hPK : ∀ᵐ t ∂P, t ∈ Q.support) (hNQ : N ≪ Q)
    (hmean : (∫ t : ℝ, t ∂P) = ∫ t : ℝ, t ∂N) (ε : ℝ) (hε : 0 < ε) :
    ∃ A : Measure ℝ, IsProbabilityMeasure A ∧ A ≪ Q ∧
      (∫ t : ℝ, t ∂A) = (∫ t : ℝ, t ∂P) ∧ |(∫ t, F t ∂A) - ∫ t, F t ∂P| < ε := by
  let G (t : ℝ) := (t, F t)
  have hG : ContinuousOn G Q.support := continuousOn_id.prodMk hF
  have hgiP := support_integrable hK hG hPK
  have hQK : ∀ᵐ t ∂Q, t ∈ Q.support := Q.support_mem_ae
  have hNK : ∀ᵐ t ∂N, t ∈ Q.support := hQK.filter_mono hNQ.ae_le
  have hgiN := support_integrable hK hG hNK
  obtain ⟨z, hz⟩ := hPK.exists
  obtain ⟨lo, hlo, hlo'⟩ := hK.exists_isMinOn ⟨z, hz⟩ continuousOn_id
  obtain ⟨hi, hhi, hhi'⟩ := hK.exists_isMaxOn ⟨z, hz⟩ continuousOn_id
  let p := moment G P
  have hp1 : p.1 = ∫ t : ℝ, t ∂P := fst_integral hgiP
  have hp2 : p.2 = ∫ t, F t ∂P := snd_integral hgiP
  have hboundL : ∀ᵐ t ∂P, lo ≤ t := hPK.mono fun t ht => hlo' ht
  have hboundR : ∀ᵐ t ∂P, t ≤ hi := hPK.mono fun t ht => hhi' ht
  have hleft : lo ≤ p.1 := by
    rw [hp1]
    simpa [integral_const, Measure.real] using
      (integral_mono_ae (integrable_const lo) hgiP.fst hboundL)
  have hright : p.1 ≤ hi := by
    rw [hp1]
    simpa [integral_const, Measure.real] using
      (integral_mono_ae hgiP.fst (integrable_const hi) hboundR)
  by_cases hleft' : lo < p.1
  · by_cases hright' : p.1 < hi
    · let S := momentRange Q G
      have hp : p ∈ closure S := relaxed_moment_in_closure hK hG hPK
      have hloS : G lo ∈ closure S := support_point_in_moment_closure hK hG lo hlo
      have hhiS : G hi ∈ closure S := support_point_in_moment_closure hK hG hi hhi
      obtain ⟨l, hl, hdl⟩ := Metric.mem_closure_iff.mp hloS (p.1 - lo) (sub_pos.mpr hleft')
      obtain ⟨r, hr, hdr⟩ := Metric.mem_closure_iff.mp hhiS (hi - p.1) (sub_pos.mpr hright')
      have hlp : l.1 < p.1 := by
        have hb := ((le_max_left _ _).trans_lt (show max (dist lo l.1) (dist (F lo) l.2) < p.1 - lo from hdl))
        rw [Real.dist_eq] at hb
        linarith [(abs_lt.mp hb).1]
      have hpr : p.1 < r.1 := by
        have hb := ((le_max_left _ _).trans_lt (show max (dist hi r.1) (dist (F hi) r.2) < hi - p.1 from hdr))
        rw [Real.dist_eq] at hb
        linarith [(abs_lt.mp hb).2]
      have hslice := correct_first_coordinate S (convex_momentRange Q G) p l r hp hl hr hlp hpr
      obtain ⟨q, ⟨⟨A, hA, hAQ, hAG, rfl⟩, hq⟩, hd⟩ := Metric.mem_closure_iff.mp hslice ε hε
      refine ⟨A, hA, hAQ, (fst_integral hAG).symm.trans (hq.trans hp1), ?_⟩
      have hread := (le_max_right (dist p.1 (moment G A).1) (dist p.2 (moment G A).2)).trans_lt hd
      rw [dist_comm, hp2, show (moment G A).2 = ∫ t, F t ∂A from snd_integral hAG, Real.dist_eq] at hread
      exact hread
    · have he : p.1 = hi := le_antisymm hright (le_of_not_gt hright')
      have heP := hp1.symm.trans he
      have heN := hmean.symm.trans heP
      have hreadP := support_endpoint_readout F hi hgiP.fst heP (Or.inr hboundR)
      have hreadN := support_endpoint_readout F hi hgiN.fst heN
        (Or.inr (hNK.mono fun t ht => hhi' ht))
      exact ⟨N, ‹_›, hNQ, hmean.symm, by simpa [hreadP, hreadN] using hε⟩
  · have he : p.1 = lo := le_antisymm (le_of_not_gt hleft') hleft
    have heP := hp1.symm.trans he
    have heN := hmean.symm.trans heP
    have hreadP := support_endpoint_readout F lo hgiP.fst heP (Or.inl hboundL)
    have hreadN := support_endpoint_readout F lo hgiN.fst heN
      (Or.inl (hNK.mono fun t ht => hlo' ht))
    exact ⟨N, ‹_›, hNQ, hmean.symm, by simpa [hreadP, hreadN] using hε⟩


/-- An absolutely continuous measure with matching mass and mean can approximate the readout. -/
private theorem approximate_readout_preserving_moments
    (Q P N : Measure ℝ) [IsFiniteMeasure Q] [IsFiniteMeasure P] [IsFiniteMeasure N]
    (F : ℝ → ℝ) (hK : IsCompact Q.support) (hF : ContinuousOn F Q.support)
    (hPK : ∀ᵐ t ∂P, t ∈ Q.support) (hNQ : N ≪ Q)
    (hmass : P univ = N univ) (hmean : (∫ t : ℝ, t ∂P) = ∫ t : ℝ, t ∂N)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ A : Measure ℝ, A ≪ Q ∧ A univ = P univ ∧
      (∫ t : ℝ, t ∂A) = (∫ t : ℝ, t ∂P) ∧ |(∫ t, F t ∂A) - ∫ t, F t ∂P| < ε := by
  by_cases hz : P univ = 0
  · have hpzero := Measure.measure_univ_eq_zero.mp hz
    subst P
    exact ⟨0, Measure.AbsolutelyContinuous.zero _, rfl, rfl, by simpa using hε⟩
  let m := P univ
  have hm : m ≠ 0 := hz
  have ht : m ≠ ∞ := measure_ne_top P univ
  have hmreal : 0 < m.toReal := ENNReal.toReal_pos hm ht
  let P' := m⁻¹ • P
  let N' := m⁻¹ • N
  have hp' : IsProbabilityMeasure P' := ⟨by simp [P', ← show m = P univ from rfl, ENNReal.inv_mul_cancel hm ht]⟩
  have hn' : IsProbabilityMeasure N' := ⟨by simp [N', ← hmass, ← show m = P univ from rfl,
      ENNReal.inv_mul_cancel hm ht]⟩
  have hpQ : ∀ᵐ t ∂P', t ∈ Q.support := hPK.filter_mono
    (Measure.AbsolutelyContinuous.rfl.smul_left m⁻¹).ae_le
  have hmean' : (∫ t : ℝ, t ∂P') = ∫ t : ℝ, t ∂N' := by
    simp [P', N', hmean]
  obtain ⟨A, hA, hAQ, hAm, hAF⟩ := approximate_probability_readout Q P' N' F hK hF hpQ
    (hNQ.smul_left _) hmean' (ε / m.toReal) (div_pos hε hmreal)
  have := hA
  have hinv : m.toReal * (m⁻¹).toReal = 1 := by
    rw [ENNReal.toReal_inv]
    exact mul_inv_cancel₀ hmreal.ne'
  refine ⟨m • A, hAQ.smul_left _, by simp [m], ?_, ?_⟩
  · simp only [P', integral_smul_measure, smul_eq_mul] at hAm ⊢
    rw [hAm, ← mul_assoc, hinv, one_mul]
  · simp only [P', integral_smul_measure, smul_eq_mul] at hAF ⊢
    have hexact : m.toReal * ((∫ t, F t ∂A) - (m⁻¹).toReal * ∫ t, F t ∂P) =
        m.toReal * (∫ t, F t ∂A) - ∫ t, F t ∂P := by
      rw [mul_sub, ← mul_assoc, hinv, one_mul]
    rw [← hexact, abs_mul, abs_of_pos hmreal]
    exact (mul_comm _ _).le.trans_lt ((lt_div_iff₀ hmreal).mp hAF)


/-- A capped relaxed pair admits arbitrarily close feasible signed densities. -/
private theorem approximate_capped_pair_by_density
    (Q P N : Measure ℝ) [IsFiniteMeasure Q] [IsFiniteMeasure P] [IsFiniteMeasure N]
    (F h : ℝ → ℝ) (rho : ℝ) (hK : IsCompact Q.support)
    (hF : ContinuousOn F Q.support) (hh : 0 ≤ᵐ[Q] h)
    (hPK : ∀ᵐ t ∂P, t ∈ Q.support)
    (hcap : N ≤ Q.withDensity (fun t => ENNReal.ofReal (h t)))
    (hmass : P univ = N univ) (hcost : P.real univ ≤ rho / 2)
    (hmean : (∫ t : ℝ, t ∂P) = ∫ t : ℝ, t ∂N)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ u : ℝ → ℝ, Integrable u Q ∧ Integrable (fun t => t * u t) Q ∧
      Integrable (fun t => F t * u t) Q ∧ (∫ t, u t ∂Q) = 0 ∧
      (∫ t, t * u t ∂Q) = 0 ∧ (∀ᵐ t ∂Q, 0 ≤ h t + u t) ∧
      (∫ t, |u t| ∂Q) ≤ rho ∧
      |(∫ t, F t * u t ∂Q) - ((∫ t, F t ∂P) - ∫ t, F t ∂N)| < ε := by
  have hNQ : N ≪ Q := (Measure.absolutelyContinuous_of_le hcap).trans
    (withDensity_absolutelyContinuous _ _)
  obtain ⟨A, hAQ, hAmass, hAmean, hAF⟩ :=
    approximate_readout_preserving_moments Q P N F hK hF hPK hNQ hmass hmean ε hε
  have : IsFiniteMeasure A := ⟨by rw [hAmass]; exact measure_lt_top P _⟩
  have hQK : ∀ᵐ t ∂Q, t ∈ Q.support := Q.support_mem_ae
  have hAK := hQK.filter_mono hAQ.ae_le
  have hNK := hQK.filter_mono hNQ.ae_le
  let p (t : ℝ) := (A.rnDeriv Q t).toReal
  let n (t : ℝ) := (N.rnDeriv Q t).toReal
  have hp : Integrable p Q := Measure.integrable_toReal_rnDeriv
  have hn : Integrable n Q := Measure.integrable_toReal_rnDeriv
  have hpos (t : ℝ) : 0 ≤ p t := ENNReal.toReal_nonneg
  have hneg (t : ℝ) : 0 ≤ n t := ENNReal.toReal_nonneg
  have hncap₀ : N.rnDeriv Q ≤ᵐ[Q] fun t => ENNReal.ofReal (h t) := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv _ _)
    intro s hs _
    rw [Measure.setLIntegral_rnDeriv hNQ s, ← withDensity_apply _ hs]
    exact hcap s
  have hncap : ∀ᵐ t ∂Q, n t ≤ h t := by
    filter_upwards [hncap₀, hh] with t hc ht
    change (N.rnDeriv Q t).toReal ≤ h t
    exact (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hc)
      ENNReal.ofReal_ne_top).2 hc |>.trans_eq (ENNReal.toReal_ofReal ht)
  let u (t : ℝ) := p t - n t
  have hu : Integrable u Q := hp.sub hn
  have hG : ContinuousOn (fun t : ℝ => (t, F t)) Q.support := continuousOn_id.prodMk hF
  have hAG := support_integrable hK hG hAK
  have hNG := support_integrable hK hG hNK
  have hpt : Integrable (fun t => p t * t) Q := (integrable_toReal_rnDeriv_mul_iff hAQ).2 hAG.fst
  have hnt : Integrable (fun t => n t * t) Q := (integrable_toReal_rnDeriv_mul_iff hNQ).2 hNG.fst
  have hpF : Integrable (fun t => p t * F t) Q := (integrable_toReal_rnDeriv_mul_iff hAQ).2 hAG.snd
  have hnF : Integrable (fun t => n t * F t) Q := (integrable_toReal_rnDeriv_mul_iff hNQ).2 hNG.snd
  have hmassP : (∫ t, p t ∂Q) = A.real univ := by
    simpa [p, integral_const, Measure.real] using
      (integral_toReal_rnDeriv_mul (f := fun _ => (1 : ℝ)) hAQ)
  have hmassN : (∫ t, n t ∂Q) = N.real univ := by
    simpa [n, integral_const, Measure.real] using
      (integral_toReal_rnDeriv_mul (f := fun _ => (1 : ℝ)) hNQ)
  have hmassA : A.real univ = P.real univ := congrArg ENNReal.toReal hAmass
  have hmassN' : N.real univ = P.real univ := congrArg ENNReal.toReal hmass.symm
  have ht_eq : (fun t => t * u t) = fun t => p t * t - n t * t := by
    funext t
    unfold u
    ring
  have hF_eq : (fun t => F t * u t) = fun t => p t * F t - n t * F t := by
    funext t
    unfold u
    ring
  refine ⟨u, hu, ht_eq ▸ hpt.sub hnt, hF_eq ▸ hpF.sub hnF, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [u, integral_sub hp hn, hmassP, hmassN, hmassA, hmassN', sub_self]
  · rw [ht_eq, integral_sub hpt hnt]
    have hta := integral_toReal_rnDeriv_mul (f := fun t : ℝ => t) hAQ
    have htn := integral_toReal_rnDeriv_mul (f := fun t : ℝ => t) hNQ
    change (∫ t, p t * t ∂Q) = _ at hta
    change (∫ t, n t * t ∂Q) = _ at htn
    rw [hta, htn, hAmean, hmean, sub_self]
  · filter_upwards [hncap] with t ht
    unfold u
    linarith [hpos t]
  · have hupper : (∫ t, |u t| ∂Q) ≤ ∫ t, p t + n t ∂Q :=
      integral_mono hu.abs (hp.add hn) (fun t => by
        unfold u
        exact abs_le.mpr ⟨by linarith [hpos t], by linarith [hneg t]⟩)
    rw [integral_add hp hn, hmassP, hmassN, hmassA, hmassN'] at hupper
    linarith
  · rw [hF_eq, integral_sub hpF hnF]
    have hfa := integral_toReal_rnDeriv_mul (f := F) hAQ
    have hfn := integral_toReal_rnDeriv_mul (f := F) hNQ
    change (∫ t, p t * F t ∂Q) = _ at hfa
    change (∫ t, n t * F t ∂Q) = _ at hfn
    rw [hfa, hfn]
    convert hAF using 2
    ring


private theorem density_readout (Q : Measure ℝ) {d : ℝ → ℝ}
    (hd : Integrable d Q) (hnn : ∀ t, 0 ≤ d t) (f : ℝ → ℝ) :
    (∫ t, f t ∂Q.withDensity (fun t => ENNReal.ofReal (d t))) =
      ∫ t, d t * f t ∂Q := by
  rw [integral_withDensity_eq_integral_toReal_smul₀ hd.aemeasurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f]
  simp only [ENNReal.toReal_ofReal (hnn _), smul_eq_mul]

/-- On compact support, allowing general positive additions preserves every upper bound. -/
theorem capped_readout_bound_iff_relaxed
    (Q : Measure ℝ) [IsFiniteMeasure Q] (F h : ℝ → ℝ) (rho bound : ℝ)
    (hK : IsCompact Q.support) (hF : ContinuousOn F Q.support) (hh : 0 ≤ᵐ[Q] h) :
    (∀ u : ℝ → ℝ, Integrable u Q → Integrable (fun t => t * u t) Q →
      Integrable (fun t => F t * u t) Q → (∫ t, u t ∂Q) = 0 →
      (∫ t, t * u t ∂Q) = 0 → (∀ᵐ t ∂Q, 0 ≤ h t + u t) →
      (∫ t, |u t| ∂Q) ≤ rho → (∫ t, F t * u t ∂Q) ≤ bound) ↔
    (∀ P N : Measure ℝ, IsFiniteMeasure P → IsFiniteMeasure N →
      (∀ᵐ t ∂P, t ∈ Q.support) → N ≤ Q.withDensity (fun t => ENNReal.ofReal (h t)) →
      P univ = N univ → (P.real univ ≤ rho / 2) →
      (∫ t : ℝ, t ∂P) = (∫ t : ℝ, t ∂N) →
      (∫ t, F t ∂P) - (∫ t, F t ∂N) ≤ bound) := by
  constructor
  · intro hD P N hP hN hPK hcap hmass hcost hmean
    by_contra! hlt
    let diff := (∫ t, F t ∂P) - (∫ t, F t ∂N) - bound
    have hdiff : 0 < diff := sub_pos.mpr hlt
    obtain ⟨u, hu, hut, huF, hm, ht, hc, hr, hclose⟩ :=
      approximate_capped_pair_by_density Q P N F h rho hK hF hh hPK hcap hmass hcost hmean diff hdiff
    have hval := hD u hu hut huF hm ht hc hr
    have hl := (abs_lt.mp hclose).1
    unfold diff at hl
    linarith
  · intro hM u hu hut huF hm ht hc hr
    let p (t : ℝ) := max (u t) 0
    let n (t : ℝ) := max (-u t) 0
    have hp₀ (t : ℝ) : 0 ≤ p t := le_max_right _ _
    have hn₀ (t : ℝ) : 0 ≤ n t := le_max_right _ _
    have hp : Integrable p Q := hu.pos_part
    have hn : Integrable n Q := hu.neg_part
    let P := Q.withDensity (fun t => ENNReal.ofReal (p t))
    let N := Q.withDensity (fun t => ENNReal.ofReal (n t))
    have hlp : (∫⁻ t, ENNReal.ofReal (p t) ∂Q) ≠ ∞ :=
      (lintegral_ofReal_ne_top_iff_integrable hp.1 (Filter.Eventually.of_forall hp₀)).mpr hp
    have hln : (∫⁻ t, ENNReal.ofReal (n t) ∂Q) ≠ ∞ :=
      (lintegral_ofReal_ne_top_iff_integrable hn.1 (Filter.Eventually.of_forall hn₀)).mpr hn
    have hpfin : IsFiniteMeasure P := isFiniteMeasure_withDensity hlp
    have hnfin : IsFiniteMeasure N := isFiniteMeasure_withDensity hln
    have hPQ : P ≪ Q := withDensity_absolutelyContinuous _ _
    have hNQ : N ≪ Q := withDensity_absolutelyContinuous _ _
    have hQK : ∀ᵐ t ∂Q, t ∈ Q.support := Q.support_mem_ae
    have hPK := hQK.filter_mono hPQ.ae_le
    have hNK := hQK.filter_mono hNQ.ae_le
    have hG : ContinuousOn (fun t : ℝ => (t, F t)) Q.support := continuousOn_id.prodMk hF
    have hPG := support_integrable hK hG hPK
    have hNG := support_integrable hK hG hNK
    have hcap : N ≤ Q.withDensity (fun t => ENNReal.ofReal (h t)) := by
      apply withDensity_mono
      filter_upwards [hh, hc] with t hh' hc'
      apply ENNReal.ofReal_le_ofReal
      exact max_le (by linarith) hh'
    have hsplit (t : ℝ) : p t - n t = u t := by
      unfold p n
      rcases le_total 0 (u t) with h | h
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
        ring
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
        ring
    have habs (t : ℝ) : p t + n t = |u t| := by
      unfold p n
      rcases le_total 0 (u t) with h | h
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h, add_zero]
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), abs_of_nonpos h, zero_add]
    have hpMass : P univ = ENNReal.ofReal (∫ t, p t ∂Q) := by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ofReal_integral_eq_lintegral_ofReal hp (Filter.Eventually.of_forall hp₀)]
    have hnMass : N univ = ENNReal.ofReal (∫ t, n t ∂Q) := by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ofReal_integral_eq_lintegral_ofReal hn (Filter.Eventually.of_forall hn₀)]
    have hmass : (∫ t, p t ∂Q) = ∫ t, n t ∂Q := by
      have hsub := integral_sub hp hn
      simp only [hsplit, hm] at hsub
      exact sub_eq_zero.mp hsub.symm
    have hcost : P.real univ ≤ rho / 2 := by
      rw [Measure.real, hpMass, ENNReal.toReal_ofReal (integral_nonneg hp₀)]
      have hadd := integral_add hp hn
      simp only [habs, hmass] at hadd
      linarith
    have hweighted (f : ℝ → ℝ) (hfP : Integrable f P) (hfN : Integrable f N) :
        (∫ t, f t ∂P) - (∫ t, f t ∂N) = ∫ t, f t * u t ∂Q := by
      have hpF : Integrable (fun t => p t * f t) Q := by
        have hfi := (integrable_withDensity_iff_integrable_smul₀'
          hp.aemeasurable.ennreal_ofReal (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hfP
        simpa only [ENNReal.toReal_ofReal (hp₀ _), smul_eq_mul] using hfi
      have hnF : Integrable (fun t => n t * f t) Q := by
        have hfi := (integrable_withDensity_iff_integrable_smul₀'
          hn.aemeasurable.ennreal_ofReal (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hfN
        simpa only [ENNReal.toReal_ofReal (hn₀ _), smul_eq_mul] using hfi
      rw [density_readout Q hp hp₀ f, density_readout Q hn hn₀ f, ← integral_sub hpF hnF]
      congr 1
      funext t
      rw [← hsplit t]
      ring
    have hmean := sub_eq_zero.mp ((hweighted (fun t : ℝ => t) hPG.fst hNG.fst).trans ht)
    rw [← hweighted F hPG.snd hNG.snd]
    exact hM P N hpfin hnfin hPK hcap (by rw [hpMass, hnMass, hmass]) hcost hmean

end CostTransport.JointCappedCompact
