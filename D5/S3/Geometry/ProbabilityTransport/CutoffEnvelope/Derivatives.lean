/- GID: D5/S3/Geometry/ProbabilityTransport/CutoffEnvelope/Derivatives
   generality: I
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/CutoffEnvelope/Derivatives
   mirror-E: none(waiver:noncomputational-measure-optimization)
   anchors: []
   utility: none
   digest: Full cutoff moment-defect intervals, one-sided envelope derivatives, and slope curvature. -/

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Strong
import D5.S3.Analytic.Convexity.Danskin
import D5.S3.Geometry.ProbabilityTransport.JointCappedZeroMoments

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
open CostTransport.JointCappedCompactDual CostTransport.JointCappedMeasureCutoff
open CostTransport.JointCappedCutoffLoss CostTransport.JointCappedTwoAtom
open CostTransport.JointCappedPlateauMoments CostTransport.JointCappedZeroMoments

set_option autoImplicit false

namespace CostTransport.CutoffEnvelope

private noncomputable def objective (F : ℝ → ℝ) (b : ℝ) (p n : FiniteMeasure ℝ) : ℝ :=
  readoutDifference F p n - b * momentDefect p n

private def values (K : Set ℝ) (F : ℝ → ℝ) (C : FiniteMeasure ℝ) (B b : ℝ) : Set ℝ :=
  {v | ∃ p n : FiniteMeasure ℝ, Feasible K C (2 * B) p n ∧ objective F b p n = v}

/-- First-moment differences of original feasible pairs attaining the given corrected payoff. -/
def activeDefects (K : Set ℝ) (F : ℝ → ℝ) (C : FiniteMeasure ℝ) (B b v : ℝ) : Set ℝ :=
  {z | ∃ p n : FiniteMeasure ℝ, Feasible K C (2 * B) p n ∧
    objective F b p n = v ∧ momentDefect p n = z}

private def fixedDefects (K : Set ℝ) (F : ℝ → ℝ) (C : FiniteMeasure ℝ) (B b v m : ℝ) : Set ℝ :=
  {z | ∃ p n : FiniteMeasure ℝ, Feasible K C (2 * B) p n ∧
    (p.mass : ℝ) = m ∧ objective F b p n = v ∧ momentDefect p n = z}

private noncomputable def certificate (F : ℝ → ℝ) (C : FiniteMeasure ℝ) (B b top τ : ℝ) : ℝ :=
  B * τ + ∫ x, max (gap F b top x - τ) 0 ∂(C : Measure ℝ)

/-- At a qualifying cutoff, the full active moment-defect interval is the addition interval
minus the removal interval. Common padding preserves the defect of a slack optimizer. -/
theorem qualifying_cutoff_defect_interval {K : Set ℝ} (hK : IsCompact K)
    {F : ℝ → ℝ} (hF : ContinuousOn F K) {C : FiniteMeasure ℝ}
    (suppC : ∀ᵐ x ∂(C : Measure ℝ), x ∈ K) {B b top τ : ℝ}
    (htopK : top ∈ K) (htop : IsMaxOn (fun x => F x - b * x) K top)
    (hτ : 0 ≤ τ)
    (hstrict : (C : Measure ℝ).real {x | τ < gap F b top x} ≤ B)
    (hclosed : τ = 0 ∨ B ≤ (C : Measure ℝ).real {x | τ ≤ gap F b top x}) :
    let m := if τ = 0 then min B (C.mass : ℝ) else B
    let T := contactSet K F b top
    let Cs := (C : Measure ℝ).restrict {x | τ < gap F b top x}
    let Cp := (C : Measure ℝ).restrict {x | gap F b top x = τ}
    let r := m - Cs.real univ
    let s := ∫ x, x ∂Cs
    let v := certificate F C B b top τ
    ∃ l u lo hi : ℝ, IsLeast T l ∧ IsGreatest T u ∧ lo ≤ hi ∧
      AttainableIntegral Cp id r = Icc lo hi ∧ IsGreatest (values K F C B b) v ∧
      activeDefects K F C B b v = Icc (m * l - (s + hi)) (m * u - (s + lo)) := by
  dsimp only
  let m := if τ = 0 then min B (C.mass : ℝ) else B
  let d := gap F b top
  let v := certificate F C B b top τ
  have hmB : m ≤ B := by by_cases he : τ = 0 <;> simp [m, he]
  have hτm : τ = 0 ∨ m = B := by by_cases he : τ = 0 <;> simp [m, he]
  have hlo : (C : Measure ℝ).real {x | τ < d x} ≤ m := by
    by_cases he : τ = 0
    · subst τ
      simpa only [m, ite_eq_left rfl] using (saturated_mass_bounds suppC htop hstrict).2.1
    · simpa only [m, ite_eq_right he] using hstrict
  have hhi : m ≤ (C : Measure ℝ).real {x | τ ≤ d x} := by
    by_cases he : τ = 0
    · subst τ
      simpa only [m, ite_eq_left rfl] using (saturated_mass_bounds suppC htop hstrict).2.2
    · simpa only [m, ite_eq_right he] using hclosed.resolve_left he
  obtain ⟨l, u, lo, hi, hl, hu, hle, hplateau, hmax, hfix⟩ :=
    fixed_mass_defect_interval hK hF suppC htopK htop hmB hτ hτm hlo hhi
  refine ⟨l, u, lo, hi, hl, hu, hle, hplateau, hmax, ?_⟩
  let s := ∫ x in {x | τ < d x}, x ∂(C : Measure ℝ)
  change fixedDefects K F C B b v m =
    Icc (m * l - (s + hi)) (m * u - (s + lo)) at hfix
  change activeDefects K F C B b v =
    Icc (m * l - (s + hi)) (m * u - (s + lo))
  rw [← hfix]
  ext z
  constructor
  · rintro ⟨p, n, hf, hv, hz⟩
    by_cases he : τ = 0
    · have hpm : (p.mass : ℝ) ≤ m := by
        simpa only [m, ite_eq_left he] using mass_le_budget_cap hf
      have hmC : m ≤ (C.mass : ℝ) := by simp [m, he]
      obtain ⟨r, _, hfr, hp, _, hd, hread⟩ := exists_common_padding hK hF suppC hf hpm hmB hmC
      have hv' : objective F b (p + r) (n + r) = v := by
        unfold objective at hv ⊢
        rw [hd, hread, hv]
      exact ⟨p + r, n + r, hfr, hp, hv', hd.trans hz⟩
    · have hpay := (CostTransport.JointCappedCutoffLoss.fixed_slope_eq_cutoff_cost_iff
        hK F hF C suppC (2 * B) b top τ htop hτ p n hf)
      have hhalf : (2 * B) / 2 = B := by ring
      rw [hhalf] at hpay
      obtain ⟨_, hmass, _⟩ := hpay.mp hv
      exact ⟨p, n, hf, (hmass.resolve_left he).trans (ite_eq_right he).symm, hv, hz⟩
  · rintro ⟨p, n, hf, _, hv, hz⟩
    exact ⟨p, n, hf, hv, hz⟩

private def feasibleImage (K : Set ℝ) (F : ℝ → ℝ) (C : FiniteMeasure ℝ) (B : ℝ) : Set (ℝ × ℝ) :=
  {z | ∃ p n : FiniteMeasure ℝ, Feasible K C (2 * B) p n ∧
    z = (momentDefect p n, readoutDifference F p n)}

private theorem zero_feasible (K : Set ℝ) (C : FiniteMeasure ℝ) {B : ℝ} (hB : 0 ≤ B) :
    Feasible K C (2 * B) 0 0 := by
  refine ⟨by simp, Measure.zero_le _, rfl, ?_⟩
  change 0 ≤ 2 * B / 2
  linarith

private theorem feasibleImage_nonempty (K : Set ℝ) (F : ℝ → ℝ) (C : FiniteMeasure ℝ)
    {B : ℝ} (hB : 0 ≤ B) : (feasibleImage K F C B).Nonempty :=
  ⟨_, 0, 0, zero_feasible K C hB, rfl⟩

/-- The greatest corrected payoff as a function of the slope. -/
noncomputable def envelope (K : Set ℝ) (F : ℝ → ℝ) (C : FiniteMeasure ℝ) (B b : ℝ) : ℝ :=
  sSup (values K F C B b)

private theorem right_direction_to_right {H : ℝ → ℝ} {b d : ℝ}
    (h : Danskin.HasRightDirDerivAt H b 1 d) :
    HasDerivWithinAt H d (Ioi b) b := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)]
  have hShift : Tendsto (fun q : ℝ => q - b) (𝓝[Ioi b] b) (𝓝[Ioi 0] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, eventually_nhdsWithin_of_forall (fun q hq => mem_Ioi.mpr (sub_pos.mpr (mem_Ioi.mp hq)))⟩
    have hc : Continuous (fun q : ℝ => q - b) := continuous_id.sub continuous_const
    simpa only [sub_self] using (hc.tendsto b).mono_left
      (nhdsWithin_le_nhds (s := Ioi b))
  have hd := h.comp hShift
  refine hd.congr (fun q => ?_)
  simp [slope, div_eq_inv_mul]

private theorem left_direction_to_left {H : ℝ → ℝ} {b d : ℝ}
    (h : Danskin.HasRightDirDerivAt H b (-1) d) :
    HasDerivWithinAt H (-d) (Iio b) b := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)]
  have hShift : Tendsto (fun q : ℝ => b - q) (𝓝[Iio b] b) (𝓝[Ioi 0] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, eventually_nhdsWithin_of_forall (fun q hq =>
      mem_Ioi.mpr (sub_pos.mpr (mem_Iio.mp hq)))⟩
    have hc : Continuous (fun q : ℝ => b - q) := continuous_const.sub continuous_id
    simpa only [sub_self] using (hc.tendsto b).mono_left
      (nhdsWithin_le_nhds (s := Iio b))
  have hd := (h.comp hShift).neg
  refine hd.congr (fun q => ?_)
  have harg : b + (b - q) • (-1 : ℝ) = q := by simp [smul_eq_mul]
  change -((H (b + (b - q) • (-1 : ℝ)) - H b) / (b - q)) =
    (q - b)⁻¹ * (H q - H b)
  rw [harg]
  rw [show b - q = -(q - b) by ring, div_neg, neg_neg, div_eq_inv_mul]

private theorem affine_image_danskin {A : Set (ℝ × ℝ)} (hA : IsCompact A) (hne : A.Nonempty)
    {H : ℝ → ℝ}
    (hH : ∀ q : ℝ, IsGreatest {t : ℝ | ∃ z ∈ A, z.2 - q * z.1 = t} (H q))
    {b lo hi : ℝ} (hle : lo ≤ hi)
    (hface : {x : ℝ | ∃ z ∈ A, z.2 - b * z.1 = H b ∧ z.1 = x} = Icc lo hi) :
    HasDerivWithinAt H (-hi) (Iio b) b ∧ HasDerivWithinAt H (-lo) (Ioi b) b := by
  let : CompactSpace A := isCompact_iff_compactSpace.mp hA
  let : Nonempty A := hne.to_subtype
  let f (q : ℝ) (z : A) := z.val.2 - q * z.val.1
  have hcont : Danskin.ContinuousOnProd f univ := by
    unfold Danskin.ContinuousOnProd
    exact ((continuous_snd.subtype_val.snd).sub
      (continuous_fst.mul continuous_snd.subtype_val.fst)).continuousOn
  have hconv : Danskin.ConvexOnFiber f univ := by
    intro z
    refine ⟨convex_univ, fun x _ y _ a c _ _ hac => le_of_eq ?_⟩
    dsimp [f, smul_eq_mul]
    linear_combination -(z.val.2) * hac
  have hV : Danskin.valueFunction f = H := by
    ext q
    change sSup (range (f q)) = H q
    have hset : range (f q) = {t : ℝ | ∃ z ∈ A, z.2 - q * z.1 = t} := by
      ext t
      constructor
      · rintro ⟨z, hz⟩
        exact ⟨z.val, z.property, hz⟩
      · rintro ⟨z, hz, ht⟩
        exact ⟨⟨z, hz⟩, ht⟩
    rw [hset]
    exact (hH q).isLUB.csSup_eq ⟨H q, (hH q).1⟩
  have fiber (v : ℝ) (z : A) :
      Danskin.HasRightDirDerivAt (fun q => f q z) b v (-v * z.val.1) := by
    unfold Danskin.HasRightDirDerivAt
    refine (tendsto_congr' ?_).mpr (tendsto_const_nhds : Tendsto
      (fun _ : ℝ => -v * z.val.1) (𝓝[Ioi 0] 0) (𝓝 (-v * z.val.1)))
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
    have ht' : t ≠ 0 := ne_of_gt ht
    dsimp [f, smul_eq_mul]
    apply (div_eq_iff ht').mpr
    ring
  have point {x : ℝ} (hx : x ∈ Icc lo hi) :
      ∃ z ∈ Danskin.argmax_iSup f b, z.val.1 = x := by
    rw [← hface] at hx
    obtain ⟨z, hz, hopt, hx⟩ := hx
    exact ⟨⟨z, hz⟩, by simpa only [Danskin.argmax_iSup, mem_ofPred_eq, hV] using hopt, hx⟩
  have bound (z : A) (hz : z ∈ Danskin.argmax_iSup f b) : z.val.1 ∈ Icc lo hi := by
    rw [← hface]
    exact ⟨z.val, z.property,
      by simpa only [Danskin.argmax_iSup, mem_ofPred_eq, hV] using hz, rfl⟩
  have dir (v : ℝ) :
      ∃ d : ℝ, Danskin.HasRightDirDerivAt H b v d ∧
        (∃ z ∈ Danskin.argmax_iSup f b, -v * z.val.1 = d) ∧
        ∀ z ∈ Danskin.argmax_iSup f b, -v * z.val.1 ≤ d := by
    obtain ⟨d, hd, ⟨z, hz, hzd⟩, hmax⟩ :=
      Danskin.hasRightDirDeriv_iSup f univ isOpen_univ convex_univ hcont hconv
        b v (mem_univ _) (fun z _ => ⟨_, fiber v z⟩)
    rw [hV] at hd
    exact ⟨d, hd, ⟨z, hz, tendsto_nhds_unique (fiber v z) hzd⟩,
      fun z' hz' => hmax z' hz' _ (fiber v z')⟩
  obtain ⟨dL, hdL, ⟨zL, hzL, heL⟩, hmaxL⟩ := dir (-1)
  obtain ⟨u, hu, hxu⟩ := point (show hi ∈ Icc lo hi from ⟨hle, le_rfl⟩)
  have hL : dL = hi := by
    have h₁ := (bound zL hzL).2
    have h₂ := hmaxL u hu
    rw [hxu] at h₂
    linarith [show zL.val.1 = dL by simpa using heL, show hi ≤ dL by simpa using h₂]
  obtain ⟨dR, hdR, ⟨zR, hzR, heR⟩, hmaxR⟩ := dir 1
  obtain ⟨l, hl, hxl⟩ := point (show lo ∈ Icc lo hi from ⟨le_rfl, hle⟩)
  have hR : dR = -lo := by
    have h₁ := (bound zR hzR).1
    have h₂ := hmaxR l hl
    rw [hxl] at h₂
    linarith [show -zR.val.1 = dR by simpa using heR, show -lo ≤ dR by simpa using h₂]
  exact ⟨left_direction_to_left (hL ▸ hdL), right_direction_to_right (hR ▸ hdR)⟩

private theorem envelope_isGreatest {K : Set ℝ} (hK : IsCompact K)
    {F : ℝ → ℝ} (hF : ContinuousOn F K) {C : FiniteMeasure ℝ}
    (suppC : ∀ᵐ t ∂(C : Measure ℝ), t ∈ K) {B : ℝ} (hB : 0 ≤ B) (q : ℝ) :
    IsGreatest (values K F C B q) (envelope K F C B q) := by
  let A := feasibleImage K F C B
  have hA : IsCompact A := (feasible_image_compact hK hF suppC (rho := 2 * B)).1
  have hne := feasibleImage_nonempty K F C hB
  let f : ℝ × ℝ → ℝ := fun z => z.2 - q * z.1
  have hf : Continuous f := continuous_snd.sub (continuous_const.mul continuous_fst)
  have heq : f '' A = values K F C B q := by
    ext t
    constructor
    · rintro ⟨z, ⟨p, n, hp, rfl⟩, hv⟩
      exact ⟨p, n, hp, hv⟩
    · rintro ⟨p, n, hp, hv⟩
      exact ⟨_, ⟨p, n, hp, rfl⟩, hv⟩
  obtain ⟨t, ht⟩ := (hA.image hf).exists_isGreatest (hne.image f)
  rw [heq] at ht
  have he : envelope K F C B q = t :=
    ht.isLUB.csSup_eq ⟨t, ht.1⟩
  exact he ▸ ht

private theorem feasible_envelope_danskin {K : Set ℝ} (hK : IsCompact K)
    {F : ℝ → ℝ} (hF : ContinuousOn F K) {C : FiniteMeasure ℝ}
    (suppC : ∀ᵐ t ∂(C : Measure ℝ), t ∈ K) {B : ℝ} (hB : 0 ≤ B)
    {b v lo hi : ℝ} (hv : IsGreatest (values K F C B b) v)
    (hle : lo ≤ hi) (hface : activeDefects K F C B b v = Icc lo hi) :
    HasDerivWithinAt (envelope K F C B) (-hi) (Iio b) b ∧
      HasDerivWithinAt (envelope K F C B) (-lo) (Ioi b) b := by
  have he : envelope K F C B b = v := hv.isLUB.csSup_eq ⟨v, hv.1⟩
  have hA : IsCompact (feasibleImage K F C B) :=
    (feasible_image_compact hK hF suppC (rho := 2 * B)).1
  refine affine_image_danskin hA (feasibleImage_nonempty K F C hB) ?_ hle ?_
  · intro q
    have hset : {t : ℝ | ∃ z ∈ feasibleImage K F C B, z.2 - q * z.1 = t} =
        values K F C B q := by
      ext t
      constructor
      · rintro ⟨z, ⟨p, n, hp, rfl⟩, hz⟩
        exact ⟨p, n, hp, hz⟩
      · rintro ⟨p, n, hp, hz⟩
        exact ⟨_, ⟨p, n, hp, rfl⟩, hz⟩
    rw [hset]
    exact envelope_isGreatest hK hF suppC hB q
  · rw [he, ← hface]
    ext x
    constructor
    · rintro ⟨z, ⟨p, n, hp, rfl⟩, hopt, hx⟩
      exact ⟨p, n, hp, hopt, hx⟩
    · rintro ⟨p, n, hp, hopt, hx⟩
      exact ⟨_, ⟨p, n, hp, rfl⟩, hopt, hx⟩

/-- The ordinary left and right derivatives are the least and greatest active slopes,
computed from the cutoff moment endpoints. -/
theorem qualifying_cutoff_derivatives {K : Set ℝ} (hK : IsCompact K)
    {F : ℝ → ℝ} (hF : ContinuousOn F K) {C : FiniteMeasure ℝ}
    (suppC : ∀ᵐ x ∂(C : Measure ℝ), x ∈ K) {B b top τ : ℝ}
    (htopK : top ∈ K) (htop : IsMaxOn (fun x => F x - b * x) K top)
    (hτ : 0 ≤ τ)
    (hstrict : (C : Measure ℝ).real {x | τ < gap F b top x} ≤ B)
    (hclosed : τ = 0 ∨ B ≤ (C : Measure ℝ).real {x | τ ≤ gap F b top x}) :
    let m := if τ = 0 then min B (C.mass : ℝ) else B
    let T := contactSet K F b top
    let Cs := (C : Measure ℝ).restrict {x | τ < gap F b top x}
    let Cp := (C : Measure ℝ).restrict {x | gap F b top x = τ}
    let r := m - Cs.real univ
    let s := ∫ x, x ∂Cs
    ∃ l u lo hi : ℝ, IsLeast T l ∧ IsGreatest T u ∧ lo ≤ hi ∧
      AttainableIntegral Cp id r = Icc lo hi ∧
      HasDerivWithinAt (envelope K F C B) (s + lo - m * u) (Iio b) b ∧
      HasDerivWithinAt (envelope K F C B) (s + hi - m * l) (Ioi b) b := by
  dsimp only
  let m := if τ = 0 then min B (C.mass : ℝ) else B
  let s := ∫ x in {x | τ < gap F b top x}, x ∂(C : Measure ℝ)
  have hB : 0 ≤ B := measureReal_nonneg.trans hstrict
  have hm : 0 ≤ m := by by_cases he : τ = 0 <;> simp [m, he, hB]
  obtain ⟨l, u, lo, hi, hl, hu, hle, hplateau, hv, hface⟩ :=
    qualifying_cutoff_defect_interval hK hF suppC htopK htop hτ hstrict hclosed
  have hmul : m * l ≤ m * u := mul_le_mul_of_nonneg_left (hu.2 hl.1) hm
  have hends : m * l - (s + hi) ≤ m * u - (s + lo) := by linarith
  obtain ⟨hL, hR⟩ := feasible_envelope_danskin hK hF suppC hB hv hends hface
  exact ⟨l, u, lo, hi, hl, hu, hle, hplateau,
    by simpa only [neg_sub] using hL, by simpa only [neg_sub] using hR⟩

private theorem smooth_lower {a z M : ℝ} {F g : ℝ → ℝ}
    (hF : ∀ t ∈ Icc a z, HasDerivAt F (g t) t)
    (hcurvature : ∀ x ∈ Icc a z, ∀ y ∈ Icc a z, x ≤ y → g x - g y ≤ M * (y - x))
    {x u : ℝ} (hx : x ∈ Icc a z) (hu : u ∈ Icc a z) :
    F x + g x * (u - x) - M / 2 * (u - x)^2 ≤ F u := by
  let G : ℝ → ℝ := fun t => F t + M / 2 * t^2
  have hG (t : ℝ) (ht : t ∈ Icc a z) : HasDerivAt G (g t + M * t) t := by
    have hd : HasDerivAt (fun r : ℝ => r ^ 2) (2 * t) t := by
      have h := (hasDerivAt_id t).pow 2
      change HasDerivAt (fun r : ℝ => r ^ 2) (2 * t ^ (2 - 1) * 1) t at h
      convert h using 1
      norm_num
    have hdG : HasDerivAt G (g t + M / 2 * (2 * t)) t := (hF t ht).add (hd.const_mul (M / 2))
    convert hdG using 1
    ring
  have hconv : ConvexOn ℝ (Icc a z) G :=
    MonotoneOn.convexOn_of_deriv (convex_Icc a z)
      (fun t ht => (hG t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hG t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (by
        intro r hr s hs hrs
        rw [(hG r (interior_subset hr)).deriv, (hG s (interior_subset hs)).deriv]
        linarith only [hcurvature r (interior_subset hr) s (interior_subset hs) hrs])
  have hsupport : G x + (g x + M * x) * (u - x) ≤ G u := by
    rcases lt_trichotomy x u with hxu | rfl | hux
    · have hs := hconv.le_slope_of_hasDerivAt hx hu hxu (hG x hx)
      rw [slope_def_field] at hs
      linarith [(le_div_iff₀ (sub_pos.mpr hxu)).mp hs]
    · simp
    · have hs := hconv.slope_le_of_hasDerivAt hu hx hux (hG x hx)
      rw [slope_def_field] at hs
      linarith [(div_le_iff₀ (sub_pos.mpr hux)).mp hs]
  dsimp [G] at hsupport
  linarith

private theorem trial {a z M b c x y : ℝ} {F g : ℝ → ℝ}
    (hM : 0 < M) (hx : x ∈ Icc a z) (hy : y ∈ Icc a z)
    (hb : IsMaxOn (fun t => F t - b * t) (Icc a z) x)
    (hc : IsMaxOn (fun t => F t - c * t) (Icc a z) y)
    (hbx : g x = b) (hcy : g y = c)
    (hcurvature : ∀ x ∈ Icc a z, ∀ y ∈ Icc a z, x ≤ y → g x - g y ≤ M * (y - x)) :
    x - (c - b) / M ∈ Icc a z := by
  have hb' : F y - b * y ≤ F x - b * x := hb hy
  have hc' : F x - c * x ≤ F y - c * y := hc hx
  have hm : 0 ≤ (c - b) * (x - y) := by nlinarith
  rcases lt_trichotomy b c with hbc | rfl | hcb
  · have hxy : y ≤ x :=
      sub_nonneg.mp (nonneg_of_mul_nonneg_right hm (sub_pos.mpr hbc))
    have hl := hcurvature y hy x hx hxy
    rw [hbx, hcy] at hl
    have hd : (c - b) / M ≤ x - y := (div_le_iff₀ hM).mpr (by linarith)
    have hp : 0 ≤ (c - b) / M := div_nonneg (sub_nonneg.mpr hbc.le) hM.le
    exact ⟨by linarith [hy.1], by linarith [hx.2]⟩
  · simpa using hx
  · have hxy : x ≤ y := by
      have hn : x - y ≤ 0 := nonpos_of_mul_nonneg_right hm (sub_neg.mpr hcb)
      linarith
    have hl := hcurvature x hx y hy hxy
    rw [hbx, hcy] at hl
    have hd : x - y ≤ (c - b) / M := (le_div_iff₀ hM).mpr (by linarith)
    have hp : (c - b) / M ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hcb.le) hM.le
    exact ⟨by linarith [hx.1], by linarith [hy.2]⟩

private theorem moved_atom_gain {a z M b c x : ℝ} {F g : ℝ → ℝ}
    (hM : 0 < M) (hF : ∀ t ∈ Icc a z, HasDerivAt F (g t) t)
    (hcurvature : ∀ x ∈ Icc a z, ∀ y ∈ Icc a z, x ≤ y → g x - g y ≤ M * (y - x))
    (hx : x ∈ Icc a z) (hbx : g x = b) (hu : x - (c - b) / M ∈ Icc a z) :
    (F x - b * x) - x * (c - b) + (c - b)^2 / (2 * M) ≤
      F (x - (c - b) / M) - c * (x - (c - b) / M) := by
  have hl := smooth_lower hF hcurvature hx hu
  rw [hbx] at hl
  convert sub_le_sub_right hl (c * (x - (c - b) / M)) using 1
  field_simp
  ring

private noncomputable def concentratedAddition (n : FiniteMeasure ℝ) (x : ℝ) : FiniteMeasure ℝ :=
  ⟨(n.mass : ℝ≥0∞) • Measure.dirac x, by
    refine ⟨?_⟩
    rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (mem_univ x), mul_one]
    exact ENNReal.coe_lt_top⟩

private theorem concentratedAddition_integral (n : FiniteMeasure ℝ) (x : ℝ) (f : ℝ → ℝ) :
    (∫ t, f t ∂(concentratedAddition n x : Measure ℝ)) = (n.mass : ℝ) * f x := by
  change (∫ t, f t ∂((n.mass : ℝ≥0∞) • Measure.dirac x)) = _
  rw [integral_smul_measure, ENNReal.coe_toReal, integral_dirac, smul_eq_mul]

private theorem concentratedAddition_feasible {K : Set ℝ} {C p n : FiniteMeasure ℝ}
    {B x : ℝ} (h : Feasible K C (2 * B) p n) (hx : x ∈ K) :
    Feasible K C (2 * B) (concentratedAddition n x) n := by
  have hm : (concentratedAddition n x).mass = n.mass := by
    apply ENNReal.coe_injective
    rw [FiniteMeasure.ennreal_mass]
    change ((n.mass : ℝ≥0∞) • Measure.dirac x) univ = _
    rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (mem_univ x), mul_one]
  refine ⟨?_, h.2.1, hm, ?_⟩
  · change ∀ᵐ t ∂((n.mass : ℝ≥0∞) • Measure.dirac x), t ∈ K
    apply Measure.ae_smul_measure _ _
    simpa [ae_dirac_eq] using hx
  · rw [hm, ← h.2.2.1]
    exact h.2.2.2

private theorem concentratedAddition_objective (F : ℝ → ℝ) (q : ℝ)
    (n : FiniteMeasure ℝ) (x : ℝ) :
    objective F q (concentratedAddition n x) n =
      (n.mass : ℝ) * (F x - q * x) - (∫ t, F t ∂(n : Measure ℝ)) +
        q * ∫ t : ℝ, t ∂(n : Measure ℝ) := by
  unfold objective readoutDifference momentDefect
  rw [concentratedAddition_integral, concentratedAddition_integral]
  ring

private theorem objective_le_concentratedAddition {K : Set ℝ} (hK : IsCompact K)
    {F : ℝ → ℝ} (hF : ContinuousOn F K) {C p n : FiniteMeasure ℝ}
    {B b x : ℝ} (h : Feasible K C (2 * B) p n)
    (hmax : IsMaxOn (fun t => F t - b * t) K x) :
    objective F b p n ≤ objective F b (concentratedAddition n x) n := by
  have hiF := supported_integrable hK hF p h.1
  have hit : Integrable (fun t : ℝ => t) (p : Measure ℝ) :=
    supported_integrable hK continuous_id.continuousOn p h.1
  have hG : (∫ t, F t - b * t ∂(p : Measure ℝ)) ≤
      (∫ _ : ℝ, F x - b * x ∂(p : Measure ℝ)) :=
    integral_mono_ae (hiF.sub (hit.const_mul b)) (integrable_const _)
      (h.1.mono fun _ ht => hmax ht)
  rw [integral_sub hiF (hit.const_mul b), integral_const_mul, integral_const, mass_real,
    smul_eq_mul, h.2.2.1] at hG
  rw [concentratedAddition_objective]
  unfold objective readoutDifference momentDefect
  change (∫ t, F t ∂(p : Measure ℝ)) - (∫ t, F t ∂(n : Measure ℝ)) -
    b * ((∫ t : ℝ, t ∂(p : Measure ℝ)) - ∫ t : ℝ, t ∂(n : Measure ℝ)) ≤ _
  change (∫ t, F t ∂(p : Measure ℝ)) - b * (∫ t : ℝ, t ∂(p : Measure ℝ)) ≤ _ at hG
  linarith

/-- The capped envelope has slope curvature at least the effective mass divided by the
one-sided derivative bound when each slope has a stationary maximizing coordinate. -/
theorem envelope_strongConvexOn {a z M B : ℝ} {F g : ℝ → ℝ}
    {C : FiniteMeasure ℝ} {I : Set ℝ} (hB : 0 ≤ B) (hM : 0 < M)
    (hF : ∀ t ∈ Icc a z, HasDerivAt F (g t) t)
    (hcurvature : ∀ x ∈ Icc a z, ∀ y ∈ Icc a z, x ≤ y → g x - g y ≤ M * (y - x))
    (hC : ∀ᵐ t ∂(C : Measure ℝ), t ∈ Icc a z) (hI : Convex ℝ I)
    (hcontact : ∀ b ∈ I, ∃ x ∈ Icc a z,
      IsMaxOn (fun t => F t - b * t) (Icc a z) x ∧ g x = b) :
    StrongConvexOn I (min B (C.mass : ℝ) / M) (envelope (Icc a z) F C B) := by
  let m := min B (C.mass : ℝ)
  let H := envelope (Icc a z) F C B
  have hFc : ContinuousOn F (Icc a z) := fun t ht => (hF t ht).continuousAt.continuousWithinAt
  have hm : 0 ≤ m := le_min hB (by positivity)
  have hmB : m ≤ B := min_le_left _ _
  have hmC : m ≤ (C.mass : ℝ) := min_le_right _ _
  have hgreat (q : ℝ) : IsGreatest (values (Icc a z) F C B q) (H q) :=
    envelope_isGreatest isCompact_Icc hFc hC hB q
  have lowerSupport (b : ℝ) (hb : b ∈ I) : ∃ slope : ℝ, ∀ c ∈ I,
      H b + slope * (c - b) + m / M / 2 * (c - b)^2 ≤ H c := by
    obtain ⟨x, hx, hbx, hbx'⟩ := hcontact b hb
    obtain ⟨p, n, hpn, hbmax⟩ := (hgreat b).1
    obtain ⟨r, _hr, hpad, _hp, hn, hmoment, hread⟩ :=
      exists_common_padding isCompact_Icc hFc hC hpn (mass_le_budget_cap hpn) hmB hmC
    have heq : objective F b (concentratedAddition (n + r) x) (n + r) = H b := by
      apply le_antisymm
      · exact (hgreat b).2 ⟨_, _, concentratedAddition_feasible hpad hx, rfl⟩
      · have hbpad : objective F b (p + r) (n + r) = H b := by
          unfold objective at hbmax ⊢
          rw [hmoment, hread, hbmax]
        rw [← hbpad]
        exact objective_le_concentratedAddition isCompact_Icc hFc hpad hbx
    let N := n + r
    refine ⟨(∫ t : ℝ, t ∂(N : Measure ℝ)) - m * x, ?_⟩
    intro c hc
    obtain ⟨y, hy, hcy, hcy'⟩ := hcontact c hc
    let u := x - (c - b) / M
    have hu : u ∈ Icc a z := trial hM hx hy hbx hcy hbx' hcy' hcurvature
    have hgain := mul_le_mul_of_nonneg_left (moved_atom_gain hM hF hcurvature hx hbx' hu) hm
    have hcompare : objective F c (concentratedAddition N u) N ≤ H c :=
      (hgreat c).2 ⟨_, _, concentratedAddition_feasible hpad hu, rfl⟩
    change objective F b (concentratedAddition N x) N = H b at heq
    have hNm : (N.mass : ℝ) = m := hn
    rw [concentratedAddition_objective, hNm] at heq hcompare
    change m * (F x - b * x - x * (c - b) + (c - b)^2 / (2 * M)) ≤
      m * (F u - c * u) at hgain
    have hquad : m / M / 2 * (c - b)^2 = m * ((c - b)^2 / (2 * M)) := by ring
    rw [hquad]
    linarith only [heq, hcompare, hgain]
  apply strongConvexOn_iff_convex.mpr
  simp only [Real.norm_eq_abs, sq_abs]
  refine ⟨hI, ?_⟩
  intro b hb c hc s t hs ht hst
  simp only [smul_eq_mul]
  let q := s * b + t * c
  change H q - m / M / 2 * q ^ 2 ≤
    s * (H b - m / M / 2 * b ^ 2) + t * (H c - m / M / 2 * c ^ 2)
  have hq : q ∈ I := by simpa only [q, smul_eq_mul] using hI hb hc hs ht hst
  obtain ⟨v, hv⟩ := lowerSupport q hq
  have hl (d : ℝ) (hd : d ∈ I) :
      (H q - m / M / 2 * q^2) + (v - 2 * (m / M / 2) * q) * (d - q) ≤
        H d - m / M / 2 * d^2 := by
    linarith only [hv d hd]
  have hsum := add_le_add (mul_le_mul_of_nonneg_left (hl b hb) hs)
      (mul_le_mul_of_nonneg_left (hl c hc) ht)
  have hcancel : s * (b - q) + t * (c - q) = 0 := by
    calc
      _ = q - (s + t) * q := by dsimp [q]; ring
      _ = 0 := by rw [hst, one_mul, sub_self]
  have hcombine : s * ((H q - m / M / 2 * q^2) +
        (v - 2 * (m / M / 2) * q) * (b - q)) +
      t * ((H q - m / M / 2 * q^2) +
        (v - 2 * (m / M / 2) * q) * (c - q)) =
      H q - m / M / 2 * q^2 := by
    linear_combination (H q - m / M / 2 * q^2) * hst +
      (v - 2 * (m / M / 2) * q) * hcancel
  rw [hcombine] at hsum
  exact hsum

end CostTransport.CutoffEnvelope
