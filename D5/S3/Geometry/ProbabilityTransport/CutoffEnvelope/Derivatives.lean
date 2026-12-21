/- GID: D5/S3/Geometry/ProbabilityTransport/CutoffEnvelope/Derivatives
   generality: I
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/CutoffEnvelope/Derivatives
   mirror-E: none(waiver:noncomputational-measure-optimization)
   anchors: []
   utility: none
   digest: Full cutoff moment-defect intervals and one-sided affine-envelope derivatives. -/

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
  have hB : 0 ≤ B := measureReal_nonneg.trans hstrict
  have hm₀ : 0 ≤ m := by by_cases he : τ = 0 <;> simp [m, he, hB]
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
    fixed_mass_defect_interval hK hF suppC htopK htop hm₀ hmB hτ hτm hlo hhi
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
    · have hbudget : (p.mass : ℝ) ≤ B := by linarith [hf.2.2.2]
      have hcap : (p.mass : ℝ) ≤ (C.mass : ℝ) := by
        rw [hf.2.2.1, ← mass_real, ← mass_real]
        exact ENNReal.toReal_mono (measure_ne_top (C : Measure ℝ) univ) (hf.2.1 univ)
      have hpm : (p.mass : ℝ) ≤ m := by simpa only [m, ite_eq_left he] using le_min hbudget hcap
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
    refine ⟨?_, eventually_nhdsWithin_of_forall (fun q hq => mem_Ioi.mpr (sub_pos.mpr (mem_Iio.mp hq)))⟩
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
  have hA : IsCompact A := (feasible_image_compact hK hF suppC (rho := 2 * B) (by positivity)).1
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
    (feasible_image_compact hK hF suppC (rho := 2 * B) (by positivity)).1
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

end CostTransport.CutoffEnvelope
