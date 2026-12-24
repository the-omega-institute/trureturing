/- GID: D5/S3/Geometry/ProbabilityTransport/CutoffEnvelope/SquareRoot
   generality: I
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/CutoffEnvelope/SquareRoot
   mirror-E: none(waiver:noncomputational-measure-optimization)
   anchors: []
   utility: none
   digest: Linear cutoff bands and quadratic contact growth control moment distance. -/

import D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.Stability
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Square-root stability of cutoff moments -/

open MeasureTheory Set

set_option autoImplicit false

namespace CostTransport.CutoffEnvelope

/-- A linear punctured-sublevel bound imposes a quadratic integral cost
on any finite measure concentrated on the positive set. -/
theorem mass_sq_le_two_mul_integral_of_punctured_band {X : Type*} [MeasurableSpace X]
    (M : Measure X) [IsFiniteMeasure M] {f : X → ℝ}
    (hi : Integrable f M)
    (hpos : ∀ᵐ x ∂M, 0 < f x) {L : ℝ}
    (hband : ∀ s > 0, M.real {x | 0 < f x ∧ f x < s} ≤ L * s) :
    M.real univ ^ 2 ≤ 2 * L * ∫ x, f x ∂M := by
  let m := M.real univ
  let tail : ℝ → ℝ := fun t => M.real {x | t ≤ f x}
  have hm : 0 ≤ m := measureReal_nonneg
  have hL : 0 ≤ L := by
    simpa only [mul_one] using measureReal_nonneg.trans (hband 1 zero_lt_one)
  have hnn : 0 ≤ᵐ[M] f := hpos.mono fun x hx => hx.le
  have htailInt : Integrable tail (volume.restrict (Ioi 0)) := by
    have hmeas : Measurable (fun t : ℝ => M {x | t ≤ f x}) :=
      Antitone.measurable (fun _ _ h => measure_mono (fun _ hx => h.trans hx))
    have hfinite : (∫⁻ t in Ioi (0 : ℝ), M {x | t ≤ f x}) ≠ ⊤ := by
      rw [← lintegral_eq_lintegral_meas_le M hnn hi.aemeasurable]
      exact hi.lintegral_lt_top.ne
    exact integrable_toReal_of_lintegral_ne_top hmeas.aemeasurable hfinite
  have htail : ∀ t > 0, m - L * t ≤ tail t := by
    intro t ht
    have he : m = M.real {x | 0 < f x} := by
      apply measureReal_congr
      filter_upwards [hpos] with x hx
      simp [hx]
    have hcover : M.real {x | 0 < f x} ≤
        M.real {x | 0 < f x ∧ f x < t} + tail t :=
      (measureReal_mono (show {x | 0 < f x} ⊆
        {x | 0 < f x ∧ f x < t} ∪ {x | t ≤ f x} from
        fun x hx => if h : f x < t then Or.inl ⟨hx, h⟩ else Or.inr (le_of_not_gt h))).trans
        (measureReal_union_le _ _)
    linarith [hband t ht]
  have hnnTail : 0 ≤ᵐ[volume.restrict (Ioi 0)] tail :=
    Filter.Eventually.of_forall fun _ => measureReal_nonneg
  have hcost (a : ℝ) (ha : 0 ≤ a) : m * a - L * a^2 / 2 ≤ ∫ x, f x ∂M := by
    have hsub : Ioc (0 : ℝ) a ⊆ Ioi 0 := fun _ hx => hx.1
    have hle : volume.restrict (Ioc (0 : ℝ) a) ≤ volume.restrict (Ioi 0) :=
      Measure.restrict_mono hsub le_rfl
    have hlinear : IntervalIntegrable (fun t : ℝ => m - L*t) volume 0 a :=
      (continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable 0 a
    have hcomp := integral_mono_ae hlinear.1 (htailInt.mono_measure hle) (show
      (fun t : ℝ => m - L*t) ≤ᵐ[volume.restrict (Ioc 0 a)] tail from by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact htail t ht.1)
    have hcalc : (∫ t in Ioc (0 : ℝ) a, m - L*t) = m*a - L*a^2/2 := by
      rw [← intervalIntegral.integral_of_le ha,
        intervalIntegral.integral_sub (f := fun _ : ℝ => m) (g := fun t : ℝ => L * t) (continuous_const.intervalIntegrable 0 a)
          ((continuous_const.mul continuous_id).intervalIntegrable 0 a),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
      simp only [smul_eq_mul]
      ring
    rw [hcalc] at hcomp
    exact hcomp.trans ((integral_mono_measure hle hnnTail htailInt).trans_eq
      (hi.integral_eq_integral_meas_le hnn).symm)
  by_cases hzero : L = 0
  · have hmzero : m = 0 := by
      by_contra hmne
      have hmpos : 0 < m := lt_of_le_of_ne hm (Ne.symm hmne)
      have hc := hcost ((∫ x, f x ∂M) / m + 1)
        (by linarith [div_nonneg (integral_nonneg_of_ae hnn) hm])
      rw [hzero, zero_mul, zero_div, sub_zero, mul_add, mul_div_cancel₀ _ hmne] at hc
      linarith
    change m ^ 2 ≤ _
    rw [hmzero, hzero]
    simp
  · have hLpos : 0 < L := lt_of_le_of_ne hL (Ne.symm hzero)
    have hc := hcost (m / L) (div_nonneg hm hL)
    have h := mul_le_mul_of_nonneg_left hc (show 0 ≤ 2*L by positivity)
    change m ^ 2 ≤ _
    calc
      m ^ 2 = 2 * L * (m * (m / L) - L * (m / L)^2 / 2) := by field_simp; ring
      _ ≤ _ := h


/-- The same quadratic cost for the positive mass of a cap-dominated measure.
The restriction removes all equality-level mass. -/
private theorem positive_mass_sq_le_two_mul_hinge_integral {X : Type*} [MeasurableSpace X]
    (C M : Measure X) [IsFiniteMeasure C] (hMC : M ≤ C)
    {g : X → ℝ} (hg : Measurable g) (hi : Integrable (fun x => max (g x) 0) M)
    {L : ℝ}
    (hband : ∀ s > 0, C.real {x | 0 < g x ∧ g x < s} ≤ L*s) :
    M.real {x | 0 < g x} ^ 2 ≤ 2*L*∫ x, max (g x) 0 ∂M := by
  let : IsFiniteMeasure M := isFiniteMeasure_of_le C hMC
  let S := {x | 0 < g x}
  have hS : MeasurableSet S := hg measurableSet_Ioi
  let U := M.restrict S
  let f : X → ℝ := fun x => max (g x) 0
  have hU : U ≤ C := Measure.restrict_le_self.trans hMC
  have hiU : Integrable f U := hi.restrict
  have hpos : ∀ᵐ x ∂U, 0 < f x := by
    filter_upwards [ae_restrict_mem (μ := M) hS] with x hx
    exact (show 0 < g x from hx).trans_le (le_max_left _ _)
  have hbandU : ∀ s > 0, U.real {x | 0 < f x ∧ f x < s} ≤ L*s := by
    intro s hs
    have hset : {x | 0 < f x ∧ f x < s} = {x | 0 < g x ∧ g x < s} := by
      ext x
      change 0 < max (g x) 0 ∧ max (g x) 0 < s ↔ 0 < g x ∧ g x < s
      simp [lt_max_iff, max_lt_iff, hs]
    rw [hset]
    exact (ENNReal.toReal_mono (measure_ne_top C _) (hU _)).trans (hband s hs)
  have h := mass_sq_le_two_mul_integral_of_punctured_band U hiU hpos hbandU
  have hmass : U.real univ = M.real S := measureReal_restrict_apply_univ S
  have hintegral : (∫ x, f x ∂U) = ∫ x, f x ∂M := by
    rw [show U = M.restrict S from rfl, ← integral_indicator hS]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx]
        exact (max_eq_right (le_of_not_gt hx)).symm
  rwa [hmass, hintegral] at h


open CostTransport.JointCappedCompactDual CostTransport.JointCappedMeasureCutoff
open CostTransport.JointCappedCutoffLoss CostTransport.JointCappedTwoAtom
open CostTransport.JointCappedZeroMoments

private theorem addition_moment_bounds_sqrt {K : Set ℝ} (hK : IsCompact K) {P : Measure ℝ}
    [IsFiniteMeasure P] (hPK : ∀ᵐ x ∂P, x ∈ K) {d : ℝ → ℝ} (hd : ContinuousOn d K)
    (hd₀ : ∀ x ∈ K, 0 ≤ d x) {l u A m : ℝ} (hlu : l ≤ u) (hA : 0 ≤ A)
    (hm : P.real univ = m)
    (hgrowth : ∀ x ∈ K, Metric.infDist x (Icc l u)^2 ≤ A*d x) :
    let e := Real.sqrt (m*A*∫ x, d x ∂P)
    m*l - e ≤ (∫ x, x ∂P) ∧ (∫ x, x ∂P) ≤ m*u + e := by
  let q := fun x => Real.sqrt (A*d x)
  have hq : ContinuousOn q K :=
    Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul hd)
  have iP : Integrable d P := supported_integrable hK hd ⟨P, inferInstance⟩ hPK
  have iq : Integrable q P := supported_integrable hK hq ⟨P, inferInstance⟩ hPK
  have iq2 : Integrable (fun x => q x ^ 2) P := supported_integrable hK (hq.pow 2) ⟨P, inferInstance⟩ hPK
  have ix : Integrable id P :=
    supported_integrable hK continuous_id.continuousOn ⟨P, inferInstance⟩ hPK
  have hq2 : (∫ x, q x ^ 2 ∂P) = A * ∫ x, d x ∂P := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hPK] with x hx
    exact Real.sq_sqrt (mul_nonneg hA (hd₀ x hx))
  have hL : MemLp q (ENNReal.ofReal 2) P := by
    rw [show ENNReal.ofReal 2 = 2 by norm_num]
    exact (memLp_two_iff_integrable_sq iq.aestronglyMeasurable).2 iq2
  have hR : MemLp (fun _ : ℝ => (1 : ℝ)) (ENNReal.ofReal 2) P := memLp_const 1
  have hHolder := integral_mul_le_Lp_mul_Lq_of_nonneg
    (p := 2) (q := 2) (Real.holderConjugate_iff.mpr (by norm_num))
    (Filter.Eventually.of_forall fun x => Real.sqrt_nonneg (A * d x))
    (Filter.Eventually.of_forall fun _ => zero_le_one) hL hR
  have hbound : (∫ x, q x ∂P) ≤ Real.sqrt (m * A * ∫ x, d x ∂P) := by
    have h : (∫ x, q x ∂P) ≤
        (∫ x, q x ^ 2 ∂P) ^ (1 / 2 : ℝ) * (P.real univ) ^ (1 / 2 : ℝ) := by
      simpa only [mul_one, Real.rpow_two, Real.one_rpow, one_pow, integral_const, smul_eq_mul]
        using hHolder
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, mul_comm,
      ← Real.sqrt_mul measureReal_nonneg, hq2, hm, ← mul_assoc] at h
    exact h
  have pointwise : ∀ᵐ x ∂P, l - q x ≤ x ∧ x ≤ u + q x := by
    filter_upwards [hPK] with x hx
    have hlo : l - x ≤ Metric.infDist x (Icc l u) := by
      apply (Metric.le_infDist (nonempty_Icc.mpr hlu)).2
      intro y hy
      rw [Real.dist_eq, abs_sub_comm]
      exact (sub_le_sub_right hy.1 x).trans (le_abs_self _)
    have hhi : x - u ≤ Metric.infDist x (Icc l u) := by
      apply (Metric.le_infDist (nonempty_Icc.mpr hlu)).2
      intro y hy
      rw [Real.dist_eq]
      exact (sub_le_sub_left hy.2 x).trans (le_abs_self _)
    have hq' : Metric.infDist x (Icc l u) ≤ q x :=
      (Real.le_sqrt Metric.infDist_nonneg (mul_nonneg hA (hd₀ x hx))).2 (hgrowth x hx)
    constructor <;> linarith
  have hleft := integral_mono_ae ((integrable_const l).sub iq) ix
    (pointwise.mono fun x hx => hx.1)
  have hright := integral_mono_ae ix ((integrable_const u).add iq)
    (pointwise.mono fun x hx => hx.2)
  change (∫ x, l - q x ∂P) ≤ (∫ x, x ∂P) at hleft
  change (∫ x, x ∂P) ≤ (∫ x, u + q x ∂P) at hright
  rw [integral_sub (integrable_const _) iq, integral_const, smul_eq_mul, hm] at hleft
  rw [integral_add (integrable_const _) iq, integral_const, smul_eq_mul, hm] at hright
  dsimp only
  constructor <;> linarith

private theorem sqrt_split_le {a b D p n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hD : 0 ≤ D) (hp : 0 ≤ p) (hn : 0 ≤ n) :
    Real.sqrt (a*p) + D*Real.sqrt (b*n) ≤ Real.sqrt ((a+b*D^2)*(p+n)) := by
  rw [Real.sqrt_mul ha, Real.sqrt_mul hb, ← mul_assoc]
  apply (Real.le_sqrt (by positivity) (by positivity)).2
  let a' := Real.sqrt a
  let b' := D * Real.sqrt b
  let p' := Real.sqrt p
  let n' := Real.sqrt n
  change (a'*p' + b'*n')^2 ≤ _
  have h : (a'*p' + b'*n')^2 ≤ (a'^2 + b'^2)*(p'^2+n'^2) := by
    nlinarith [sq_nonneg (a'*n' - b'*p')]
  have ha' : a'^2 = a := Real.sq_sqrt ha
  have hb' : b'^2 = b*D^2 := by
    dsimp only [b']
    rw [mul_pow, Real.sq_sqrt hb, mul_comm]
  have hp' : p'^2 = p := Real.sq_sqrt hp
  have hn' : n'^2 = n := Real.sq_sqrt hn
  rwa [ha', hb', hp', hn'] at h


private theorem supported_positive_mass_sq_le {K : Set ℝ} (hK : IsCompact K)
    (C M : Measure ℝ) [IsFiniteMeasure C] (hMC : M ≤ C)
    (hCK : ∀ᵐ x ∂C, x ∈ K) {g : ℝ → ℝ} (hg : ContinuousOn g K)
    {L : ℝ}
    (hband : ∀ s > 0, C.real {x | 0 < g x ∧ g x < s} ≤ L*s) :
    M.real {x | 0 < g x} ^ 2 ≤ 2*L*∫ x, max (g x) 0 ∂M := by
  classical
  let f := K.piecewise g (fun _ => 0)
  have hf : Measurable f := hg.measurable_piecewise continuousOn_const hK.measurableSet
  have agree : f =ᵐ[C] g := by
    filter_upwards [hCK] with x hx
    simp [f, hx]
  have hMK := ae_mono hMC hCK
  have agreeM : f =ᵐ[M] g := ae_mono hMC agree
  let : IsFiniteMeasure M := isFiniteMeasure_of_le C hMC
  have hbandf : ∀ s > 0, C.real {x | 0 < f x ∧ f x < s} ≤ L*s := by
    intro s hs
    have heq : {x | 0 < f x ∧ f x < s} =ᵐ[C] {x | 0 < g x ∧ g x < s} := by
      filter_upwards [agree] with x hx
      simp [hx]
    rw [measureReal_congr heq]
    exact hband s hs
  have iMg : Integrable (fun x => max (g x) 0) M :=
    supported_integrable hK (hg.sup continuousOn_const) ⟨M, inferInstance⟩ hMK
  have hfg : (fun x => max (f x) 0) =ᵐ[M] (fun x => max (g x) 0) :=
    agreeM.mono fun x hx => by simp [hx]
  have iMf := iMg.congr hfg.symm
  have h := positive_mass_sq_le_two_mul_hinge_integral C M hMC hf iMf hbandf
  have heq : {x | 0 < f x} =ᵐ[M] {x | 0 < g x} := by
    filter_upwards [agreeM] with x hx
    simp [hx]
  rwa [measureReal_congr heq, integral_congr_ae hfg] at h

/-- Split square-root stability of the complete active moment interval, using a common
padding and the separate addition and removal cutoff integrals. -/
theorem qualifying_cutoff_moment_stability_sqrt {K : Set ℝ} (hK : IsCompact K)
    {F : ℝ → ℝ} (hF : ContinuousOn F K) (C : FiniteMeasure ℝ)
    (suppC : ∀ᵐ x ∂(C : Measure ℝ), x ∈ K) {B b top τ A L l u : ℝ}
    (htopK : top ∈ K) (htop : IsMaxOn (fun x => F x - b * x) K top)
    (hτ : 0 ≤ τ)
    (htail : (C : Measure ℝ).real {x | τ < gap F b top x} ≤ B)
    (hfill : τ = 0 ∨ B ≤ (C : Measure ℝ).real {x | τ ≤ gap F b top x})
    (hl : IsLeast (contactSet K F b top) l) (hu : IsGreatest (contactSet K F b top) u)
    (hgrowth : ∀ x ∈ K, Metric.infDist x (Icc l u)^2 ≤ A * gap F b top x)
    (hband : ∀ s > 0,
      max ((C : Measure ℝ).real {x | 0 < τ - gap F b top x ∧ τ - gap F b top x < s})
          ((C : Measure ℝ).real {x | 0 < gap F b top x - τ ∧ gap F b top x - τ < s}) ≤ L*s)
    (p n : FiniteMeasure ℝ) (hpn : Feasible K C (2 * B) p n) :
    let d := gap F b top
    let m := if τ = 0 then min B (C.mass : ℝ) else B
    let v := B * τ + ∫ x, max (d x - τ) 0 ∂(C : Measure ℝ)
    let δ := v - (readoutDifference F p n - b * momentDefect p n)
    let D := Metric.diam K
    ∃ r : FiniteMeasure ℝ, (r : Measure ℝ) ≤ (C : Measure ℝ) - (n : Measure ℝ) ∧
      Feasible K C (2*B) (p+r) (n+r) ∧
      ((p+r).mass : ℝ) = m ∧ ((n+r).mass : ℝ) = m ∧
      momentDefect (p+r) (n+r) = momentDefect p n ∧
      readoutDifference F (p+r) (n+r) = readoutDifference F p n ∧
      let P := ((p+r : FiniteMeasure ℝ) : Measure ℝ)
      let N := ((n+r : FiniteMeasure ℝ) : Measure ℝ)
      let δP := ∫ x, d x ∂P
      let δlo := ∫ x, max (τ - d x) 0 ∂N
      let δhi := ∫ x, max (d x - τ) 0 ∂((C : Measure ℝ) - N)
      let δN := δlo + δhi
      0 ≤ δP ∧ 0 ≤ δN ∧ δ = δP + δN ∧
      Metric.infDist (momentDefect p n) (activeDefects K F C B b v) ≤
        Real.sqrt (m * A * δP) + D * Real.sqrt (2 * L * max δlo δhi) ∧
      Real.sqrt (m * A * δP) + D * Real.sqrt (2 * L * max δlo δhi) ≤
        Real.sqrt (m * A * δP) + D * Real.sqrt (2 * L * δN) ∧
      Real.sqrt (m * A * δP) + D * Real.sqrt (2 * L * δN) ≤
        Real.sqrt ((m * A + 2 * L * D ^ 2) * δ) := by
  classical
  let d := fun x : ℝ => (F top - b * top) - (F x - b * x)
  let m := if τ = 0 then min B (C.mass : ℝ) else B
  let T := {x ∈ K | d x = 0}
  let v := B * τ + ∫ x, max (d x - τ) 0 ∂(C : Measure ℝ)
  let δ := v - (readoutDifference F p n - b * momentDefect p n)
  let J := activeDefects K F C B b v
  let H := (C : Measure ℝ)
  let D := Metric.diam K
  change H.real {x | τ < d x} ≤ B at htail
  change τ = 0 ∨ B ≤ H.real {x | τ ≤ d x} at hfill
  have hd : ContinuousOn d K := continuousOn_const.sub
    (hF.sub (continuousOn_const.mul continuous_id.continuousOn))
  have hd₀ (x : ℝ) (hx : x ∈ K) : 0 ≤ d x := sub_nonneg.mpr (htop hx)
  have hbounds : H.real {x | τ < d x} ≤ m ∧ m ≤ H.real {x | τ ≤ d x} := by
    by_cases hzero : τ = 0
    · subst τ
      have h := CostTransport.JointCappedZeroMoments.saturated_mass_bounds suppC htop htail
      simpa only [m, ite_eq_left rfl, H, d, CostTransport.JointCappedZeroMoments.gap] using h.2
    · simpa [m, hzero] using And.intro htail (hfill.resolve_left hzero)
  obtain ⟨hstrict, hclosed⟩ := hbounds
  have hm₀ : 0 ≤ m := measureReal_nonneg.trans hstrict
  have hmB : m ≤ B := by by_cases h : τ = 0 <;> simp [m, h]
  have hmC : m ≤ (C.mass : ℝ) :=
    hclosed.trans (by rw [← mass_real]; exact measureReal_mono (subset_univ _))
  have hτm : τ = 0 ∨ m = B := by
    by_cases h : τ = 0
    · exact Or.inl h
    · exact Or.inr (by simp [m, h])
  have hhalf : (2 * B) / 2 = B := by ring
  have hpm : (p.mass : ℝ) ≤ m := by
    by_cases hzero : τ = 0
    · simpa [m, hzero] using mass_le_budget_cap hpn
    · simpa [m, hzero, hhalf] using hpn.2.2.2
  obtain ⟨l', u', lo, hi, hl', hu', _, _, _, hface⟩ :=
    qualifying_cutoff_defect_interval hK hF suppC htopK htop hτ htail hfill
  have hll := hl.unique hl'
  have huu := hu.unique hu'
  subst l'
  subst u'
  let s := ∫ x, x ∂H.restrict {x | τ < d x}
  let lower := m * l - (s + hi)
  let upper := m * u - (s + lo)
  have hJfull : J = Icc lower upper := hface
  have hlu : l ≤ u := hl.2 hu.1
  obtain ⟨r, hr, hpad, hP, hN, hmom, hread⟩ :=
    exists_common_padding hK hF suppC hpn hpm hmB hmC
  let P := ((p + r : FiniteMeasure ℝ) : Measure ℝ)
  let N := ((n + r : FiniteMeasure ℝ) : Measure ℝ)
  let R := H - N
  let δP := ∫ x, d x ∂P
  let δlo := ∫ x, max (τ - d x) 0 ∂N
  let δhi := ∫ x, max (d x - τ) 0 ∂R
  let δN := δlo + δhi
  have hδP : 0 ≤ δP := integral_nonneg_of_ae (hpad.1.mono hd₀)
  have hδlo : 0 ≤ δlo := integral_nonneg fun _ => le_max_right _ _
  have hδhi : 0 ≤ δhi := integral_nonneg fun _ => le_max_right _ _
  have hδN : 0 ≤ δN := add_nonneg hδlo hδhi
  have hδ : δ = δP + δN := by
    have h := fixed_slope_loss_identity hK F hF C suppC (2*B) b top τ
      (p+r) (n+r) hpad
    dsimp only at h
    rw [hhalf, hmom, hread, hP] at h
    change δ = δP + τ * (B - m) + δlo + δhi at h
    have he : τ * (B-m) = 0 := by rcases hτm with he | he <;> simp [he]
    rw [he, add_zero] at h
    dsimp only [δN]
    linarith
  obtain ⟨M, hMC, hMm, hbelow, habove, hmomM⟩ :=
    exists_cutoff_repair hK ⟨top, htopK⟩ hd H N suppC hpad.2.1
      ((mass_real _).trans hN) hstrict hclosed
  let : IsFiniteMeasure M := isFiniteMeasure_of_le H hMC
  let N' : FiniteMeasure ℝ := ⟨M, inferInstance⟩
  have hN' : (N'.mass : ℝ) = m := (mass_real N').symm.trans hMm
  let a := ∫ x, x ∂M
  have opt_endpoint (t : ℝ) (ht : t ∈ T) : m * t - a ∈ J := by
    let P' := atom m t
    have hP' := atom_mass hm₀ t
    have hf : Feasible K C (2 * B) P' N' :=
      ⟨atom_supported ht.1 m, hMC, NNReal.eq (hP'.trans hN'.symm), by rwa [hhalf, hP']⟩
    have heq := (fixed_slope_eq_cutoff_cost_iff hK F hF C suppC
      (2 * B) b top τ htop hτ P' N' hf).2
    rw [hhalf] at heq
    have hsupp : ∀ᵐ x ∂(P' : Measure ℝ), d x = 0 :=
      (atom_supported (K := T) ht m).mono fun _ hx => hx.2
    refine ⟨P', N', hf, heq ⟨hsupp, hτm.imp_right (hP'.trans ·), hbelow, habove⟩, ?_⟩
    change (∫ x, x ∂(atom m t : Measure ℝ)) - a = m * t - a
    exact congrArg (fun x => x - a) (integral_atom id hm₀ t)
  have hleft := opt_endpoint l hl.1
  have hright := opt_endpoint u hu.1
  rw [hJfull] at hleft hright
  have hLU : lower ≤ upper := hleft.1.trans hleft.2
  have hL : 0 ≤ L := by
    have h := (le_max_left _ _).trans (hband 1 zero_lt_one)
    simpa only [mul_one] using measureReal_nonneg.trans h
  have hloBand : ∀ s > 0, H.real {x | 0 < τ - d x ∧ τ - d x < s} ≤ L*s :=
    fun s hs => (le_max_left _ _).trans (hband s hs)
  have hhiBand : ∀ s > 0, H.real {x | 0 < d x - τ ∧ d x - τ < s} ≤ L*s :=
    fun s hs => (le_max_right _ _).trans (hband s hs)
  have hlowMass := supported_positive_mass_sq_le (g := fun x => τ - d x) hK H N hpad.2.1 suppC
    (continuousOn_const.sub hd) hloBand
  have hhighMass := supported_positive_mass_sq_le (g := fun x => d x - τ) hK H R Measure.sub_le suppC
    (hd.sub continuousOn_const) hhiBand
  simp only [sub_pos] at hlowMass hhighMass
  let worse := max δlo δhi
  have hcoef : 0 ≤ 2 * L := by positivity
  have hworse : 0 ≤ worse := hδlo.trans (le_max_left _ _)
  have hlow : N.real {x | d x < τ} ≤ Real.sqrt (2 * L * worse) :=
    (Real.le_sqrt measureReal_nonneg (mul_nonneg hcoef hworse)).2
      (hlowMass.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hcoef))
  have hhigh : R.real {x | τ < d x} ≤ Real.sqrt (2 * L * worse) :=
    (Real.le_sqrt measureReal_nonneg (mul_nonneg hcoef hworse)).2
      (hhighMass.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hcoef))
  have hmove : |a - ∫ x, x ∂N| ≤ D * Real.sqrt (2 * L * worse) :=
    hmomM.trans (mul_le_mul_of_nonneg_left (max_le hlow hhigh) Metric.diam_nonneg)
  have hzero_of_neg (hA : A < 0) : δP = 0 ∧ δN = 0 := by
    have hz (x : ℝ) (hx : x ∈ K) : d x = 0 := by
      refine le_antisymm (le_of_not_gt fun hp => ?_) (hd₀ x hx)
      exact (mul_neg_of_neg_of_pos hA hp).not_ge
        ((sq_nonneg _).trans (hgrowth x hx))
    have hτmass : τ * m = 0 := by
      by_cases hzero : τ = 0
      · simp [hzero]
      · have htail₀ : H.real {x | τ ≤ d x} = 0 := by
          refine (measureReal_congr (t := ∅) ?_).trans measureReal_empty
          filter_upwards [suppC] with x hx
          simp [hz x hx, not_le.mpr (lt_of_le_of_ne hτ (Ne.symm hzero))]
        have hmzero : m = 0 := le_antisymm (htail₀ ▸ hclosed) hm₀
        simp [hmzero]
    have hNK : ∀ᵐ x ∂N, x ∈ K := ae_mono hpad.2.1 suppC
    have hRK : ∀ᵐ x ∂R, x ∈ K := ae_mono Measure.sub_le suppC
    have hlo : δlo = 0 := by
      calc
        δlo = ∫ _ : ℝ, τ ∂N := integral_congr_ae
          (hNK.mono fun x hx => by simp [hz x hx, max_eq_left hτ])
        _ = 0 := by
          rw [integral_const, smul_eq_mul, mass_real, hN, mul_comm, hτmass]
    have hhi : δhi = 0 := by
      rw [show δhi = ∫ _ : ℝ, 0 ∂R from integral_congr_ae
        (hRK.mono fun x hx => by
          simp [hz x hx, max_eq_right (neg_nonpos.mpr hτ)])]
      simp
    refine ⟨?_, by simp [δN, hlo, hhi]⟩
    rw [show δP = ∫ _ : ℝ, 0 ∂P from integral_congr_ae (hpad.1.mono hz)]
    simp
  have hAeff : 0 ≤ max A 0 := le_max_right _ _
  have hAprod : m * max A 0 * δP = m * A * δP := by
    by_cases hA : 0 ≤ A
    · rw [max_eq_left hA]
    · simp [(hzero_of_neg (lt_of_not_ge hA)).1]
  have hadd := addition_moment_bounds_sqrt hK (P := P) hpad.1 hd hd₀ hlu hAeff ((mass_real _).trans hP) (fun x hx =>
      (hgrowth x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hd₀ x hx)))
  dsimp only at hadd
  rw [hAprod] at hadd
  let bound := Real.sqrt (m * A * δP) + D * Real.sqrt (2 * L * worse)
  have hx : momentDefect p n = (∫ x, x ∂P) - ∫ x, x ∂N := hmom.symm
  have hlower : lower - bound ≤ momentDefect p n := by
    rw [hx]
    dsimp only [bound]
    linarith [hleft.1, hadd.1, (abs_le.mp hmove).1]
  have hupper : momentDefect p n ≤ upper + bound := by
    rw [hx]
    dsimp only [bound]
    linarith [hright.2, hadd.2, (abs_le.mp hmove).2]
  have hD : 0 ≤ D := Metric.diam_nonneg
  have hdist : Metric.infDist (momentDefect p n) J ≤ bound := by
    rw [hJfull]
    exact distance_interval_of_bounds hLU hlower hupper (by dsimp only [bound]; positivity)
  refine ⟨r, hr, hpad, hP, hN, hmom, hread, hδP, hδN, hδ, hdist, ?_, ?_⟩
  · have hle : worse ≤ δN :=
      max_le (le_add_of_nonneg_right hδhi) (le_add_of_nonneg_left hδlo)
    exact add_le_add_right (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hle hcoef)) hD) _
  · change Real.sqrt (m * A * δP) + D * Real.sqrt (2 * L * δN) ≤
      Real.sqrt ((m * A + 2 * L * D ^ 2) * δ)
    by_cases hA : 0 ≤ A
    · rw [hδ]
      exact sqrt_split_le (mul_nonneg hm₀ hA) hcoef hD hδP hδN
    · rcases hzero_of_neg (lt_of_not_ge hA) with ⟨hp, hn⟩
      simp [hδ, hp, hn]

end CostTransport.CutoffEnvelope
