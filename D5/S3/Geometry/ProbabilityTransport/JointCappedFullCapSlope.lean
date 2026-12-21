/- GID: D5/S3/Geometry/ProbabilityTransport/JointCappedFullCapSlope
   generality: I
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/JointCappedFullCapSlope
   mirror-E: none(waiver:noncomputational-measure-optimization)
   anchors: []
   utility: none
   digest: Full-cap supporting slopes, the square-root optimum and its attained normalized limits. -/

import D5.S3.Geometry.ProbabilityTransport.JointCappedTwoAtom
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.FieldSimp

open MeasureTheory Set Filter
open CostTransport.JointCappedCompactDual
open CostTransport.JointCappedTwoAtom
open CostTransport.JointCappedMeasureCutoff
open scoped ENNReal Topology

set_option autoImplicit false

namespace CostTransport.JointCappedFullCapSlope

noncomputable section

/-- All corrected payoffs for the original two-atom cap and common budget. -/
def fixedSlopeValues (F : ℝ → ℝ) (A E B b : ℝ) : Set ℝ :=
  {v | ∃ p n : FiniteMeasure ℝ,
    Feasible (Icc 0 1) (endpointMeasure A E) (2 * B) p n ∧
    readoutDifference F p n - b * momentDefect p n = v}

/-- The maximum at a fixed affine slope. Attainment is proved below. -/
def fixedSlopeMaximum (F : ℝ → ℝ) (A E B b : ℝ) : ℝ :=
  sSup (fixedSlopeValues F A E B b)

private theorem integral_cap {F : ℝ → ℝ} (hF : ContinuousOn F (Icc 0 1))
    {A E : ℝ} (hA : 0 ≤ A) (hE : 0 ≤ E) :
    (∫ x, F x ∂(endpointMeasure A E : Measure ℝ)) = A * F 0 + E * F 1 := by
  rw [endpointMeasure, FiniteMeasure.toMeasure_add,
    integral_add_measure (supported_integrable isCompact_Icc hF _ (atom_supported (by norm_num) A))
      (supported_integrable isCompact_Icc hF _ (atom_supported (by norm_num) E)),
    integral_atom F hA, integral_atom F hE]

private theorem mean_mem {A E : ℝ} (hA : 0 < A) (hE : 0 < E) :
    E / (A + E) ∈ Ioo (0 : ℝ) 1 :=
  ⟨div_pos hE (by positivity), (div_lt_one (by positivity)).mpr (by linarith)⟩

private theorem full_pair {F : ℝ → ℝ} (hF : ContinuousOn F (Icc 0 1))
    {A E B t : ℝ} (hA : 0 < A) (hE : 0 < E) (hB : A + E ≤ B)
    (ht : t ∈ Icc (0 : ℝ) 1) (b : ℝ) :
    let p := atom (A + E) t
    let n := endpointMeasure A E
    Feasible (Icc 0 1) n (2 * B) p n ∧
      readoutDifference F p n - b * momentDefect p n =
        (A + E) * (F t - b * t) - (A * (F 0 - b * 0) + E * (F 1 - b * 1)) := by
  dsimp
  have hm : 0 ≤ A + E := by positivity
  refine ⟨⟨atom_supported ht _, le_rfl, NNReal.eq ((atom_mass hm t).trans
    (endpoint_mass hA.le hE.le).symm), ?_⟩, ?_⟩
  · rw [atom_mass hm]
    linarith
  · unfold readoutDifference momentDefect
    rw [integral_atom F hm, integral_cap hF hA.le hE.le,
      integral_atom (fun x : ℝ => x) hm,
      integral_cap (F := fun x : ℝ => x) continuousOn_id hA.le hE.le]
    ring

/-- The full cap forces a single mean. The explicit addition and removal
attain the equal-moment optimum given by the saturated chord-gap theorem. -/
private theorem full_cap_equal_moment_max {F : ℝ → ℝ} (hF : ContinuousOn F (Icc 0 1))
    (hConc : ConcaveOn ℝ (Icc 0 1) F) {A E B : ℝ}
    (hA : 0 < A) (hE : 0 < E) (hB : A + E ≤ B) :
    let q := E / (A + E)
    let p := atom (A + E) q
    let n := endpointMeasure A E
    Feasible (Icc 0 1) n (2 * B) p n ∧
      (p.mass : ℝ) = A + E ∧ (n.mass : ℝ) = A + E ∧
      momentDefect p n = 0 ∧
      readoutDifference F p n = (A + E) * chordGap F q ∧
      IsGreatest (equalMomentValues F A E B) ((A + E) * chordGap F q) := by
  let q := E / (A + E)
  have hm : 0 < A + E := by positivity
  have hq := mean_mem hA hE
  have hright : (A + E) * q = E := by
    dsimp [q]
    field_simp
  have hleft : (A + E) * (1 - q) = A := by linarith [hright]
  have hbound : 1 - A / (A + E) = q := by
    dsimp [q]
    field_simp
    ring
  have hs : feasibleMeans A E (A + E) = {q} := by
    unfold feasibleMeans
    rw [hbound, max_eq_right hq.1.le, min_eq_right hq.2.le, Icc_self]
  have hqM : q ∈ feasibleMeans A E (min B (A + E)) := by
    rw [min_eq_right hB, hs]
    simp
  have hmax : IsMaxOn (chordGap F) (feasibleMeans A E (min B (A + E))) q := by
    rw [min_eq_right hB, hs]
    exact isMaxOn_iff.mpr (by simp)
  have h := exact_max_at_mean hF hConc hA.le hE.le
    (show 0 < min B (A + E) by rwa [min_eq_right hB]) hqM hmax
  dsimp at h ⊢
  rw [min_eq_right hB, hleft, hright] at h
  exact h

/-- A maximizing residual gives the exact attained fixed-slope value. The
cutoff at zero bounds every feasible pair, and replacing the full cap by a
Dirac addition at the residual maximizer attains the bound. -/
private theorem full_cap_fixed_slope_at_max {F : ℝ → ℝ} (hF : ContinuousOn F (Icc 0 1))
    {A E B b z : ℝ} (hA : 0 < A) (hE : 0 < E) (hB : A + E ≤ B)
    (hz : z ∈ Icc (0 : ℝ) 1)
    (hMax : IsMaxOn (fun t => F t - b * t) (Icc 0 1) z) :
    IsGreatest (fixedSlopeValues F A E B b)
      ((A + E) * (F z - b * z) - (A * (F 0 - b * 0) + E * (F 1 - b * 1))) := by
  let G := fun t : ℝ => F t - b * t
  have hG : ContinuousOn G (Icc 0 1) := hF.sub (continuousOn_const.mul continuousOn_id)
  have hBudget : 0 ≤ 2 * B := by linarith
  obtain ⟨top, htop, htopMax, τ, _, _, _, hGreatest, hCost⟩ :=
    exists_fixed_slope_cutoff isCompact_Icc (nonempty_Icc.mpr (by norm_num)) F hF
      (endpointMeasure A E) (endpoint_supported (by norm_num) (by norm_num) A E) (2 * B) hBudget b
  have heq : G top = G z := le_antisymm (hMax htop) (htopMax hz)
  have hzero := hCost 0 le_rfl
  have hIntegral :
      (∫ t, max (G top - G t - 0) 0 ∂(endpointMeasure A E : Measure ℝ)) =
        A * (G top - G 0) + E * (G top - G 1) := by
    rw [← integral_cap (F := fun t => G top - G t) (continuousOn_const.sub hG) hA.le hE.le]
    apply integral_congr_ae
    filter_upwards [endpoint_supported (K := Icc (0 : ℝ) 1) (by norm_num) (by norm_num) A E] with t ht
    rw [sub_zero, max_eq_left (sub_nonneg.mpr (htopMax ht))]
  change _ ≤ (2 * B / 2) * 0 +
      (∫ t, max (G top - G t - 0) 0 ∂(endpointMeasure A E : Measure ℝ)) at hzero
  rw [hIntegral, mul_zero, zero_add, heq] at hzero
  refine ⟨⟨atom (A + E) z, endpointMeasure A E, (full_pair hF hA hE hB hz b).1,
    (full_pair hF hA hE hB hz b).2⟩, ?_⟩
  intro v hv
  have hv' := hGreatest.2 hv
  change v ≤ _ at hv'
  change v ≤ (A + E) * G z - (A * G 0 + E * G 1)
  linarith only [hv', hzero]

/-- Every fixed-slope maximum is attained under the original budget. -/
theorem full_cap_fixed_slope_max {F : ℝ → ℝ} (hF : ContinuousOn F (Icc 0 1))
    {A E B : ℝ} (hA : 0 < A) (hE : 0 < E) (hB : A + E ≤ B) (b : ℝ) :
    IsGreatest (fixedSlopeValues F A E B b) (fixedSlopeMaximum F A E B b) := by
  obtain ⟨z, hz, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1))
    (hF.sub ((continuousOn_const (c := b)).mul (continuousOn_id : ContinuousOn (fun t : ℝ => t) (Icc 0 1))))
  have h := full_cap_fixed_slope_at_max hF hA hE hB hz hmax
  unfold fixedSlopeMaximum
  rw [h.csSup_eq]
  exact h

/-- A slope bounds all feasible corrected payoffs by the equal-moment
optimum if and only if its affine residual supports the cap mean. -/
private theorem full_cap_support_iff {F : ℝ → ℝ} (hF : ContinuousOn F (Icc 0 1))
    {A E B b : ℝ} (hA : 0 < A) (hE : 0 < E) (hB : A + E ≤ B) :
    let q := E / (A + E)
    (∀ p n : FiniteMeasure ℝ, Feasible (Icc 0 1) (endpointMeasure A E) (2 * B) p n →
      readoutDifference F p n - b * momentDefect p n ≤ (A + E) * chordGap F q) ↔
      ∀ t ∈ Icc (0 : ℝ) 1, F t - b * t ≤ F q - b * q := by
  let q := E / (A + E)
  have hm : 0 < A + E := by positivity
  have hq : q ∈ Icc (0 : ℝ) 1 := ⟨(mean_mem hA hE).1.le, (mean_mem hA hE).2.le⟩
  have hright : (A + E) * q = E := by
    dsimp [q]
    field_simp
  have hvalue : (A + E) * chordGap F q =
      (A + E) * (F q - b * q) - (A * (F 0 - b * 0) + E * (F 1 - b * 1)) := by
    unfold chordGap
    linear_combination (F 0 - F 1 + b) * hright
  dsimp only
  change (∀ p n : FiniteMeasure ℝ, Feasible _ _ _ p n →
    readoutDifference F p n - b * momentDefect p n ≤ (A + E) * chordGap F q) ↔ _
  rw [hvalue]
  constructor
  · intro h t ht
    obtain ⟨hf, hv⟩ := full_pair hF hA hE hB ht b
    have hu := h _ _ hf
    rw [hv] at hu
    apply le_of_mul_le_mul_left _ hm
    linarith only [hu]
  · intro h p n hfeas
    exact (full_cap_fixed_slope_at_max hF hA hE hB hq (isMaxOn_iff.mpr h)).2
      ⟨p, n, hfeas, rfl⟩

/-- The full-cap equal-moment optimum is the attained minimum over all slopes.
Full-cap additions at the two endpoints supply the two defect signs required
by compact affine duality. -/
private theorem full_cap_minimum {F : ℝ → ℝ} (hF : ContinuousOn F (Icc 0 1))
    (hConc : ConcaveOn ℝ (Icc 0 1) F) {A E B : ℝ}
    (hA : 0 < A) (hE : 0 < E) (hB : A + E ≤ B) :
    IsLeast (range (fixedSlopeMaximum F A E B))
      ((A + E) * chordGap F (E / (A + E))) := by
  let M := (A + E) * chordGap F (E / (A + E))
  have hm : 0 < A + E := by positivity
  have hPrimal := (full_cap_equal_moment_max hF hConc hA hE hB).2.2.2.2.2
  obtain ⟨v, hv, hGLB, hAttain⟩ :=
    exists_primal_compact_affine_dual isCompact_Icc F hF (endpointMeasure A E)
      (endpoint_supported (by norm_num) (by norm_num) A E) (2 * B) (by linarith)
  have hvM : v = M := hv.unique hPrimal
  have hMoment (t : ℝ) :
      momentDefect (atom (A + E) t) (endpointMeasure A E) = (A + E) * t - E := by
    unfold momentDefect
    rw [integral_atom (fun x : ℝ => x) hm.le,
      integral_cap (F := fun x : ℝ => x) continuousOn_id hA.le hE.le]
    ring
  obtain ⟨b, hBound⟩ := hAttain
    ⟨atom (A + E) 1, endpointMeasure A E,
      (full_pair hF hA hE hB (by norm_num : (1 : ℝ) ∈ Icc 0 1) 0).1,
      by rw [hMoment]; linarith⟩
    ⟨atom (A + E) 0, endpointMeasure A E,
      (full_pair hF hA hE hB (by norm_num : (0 : ℝ) ∈ Icc 0 1) 0).1,
      by rw [hMoment]; linarith⟩
  rw [hvM] at hGLB hBound
  have hGreat (x : ℝ) := full_cap_fixed_slope_max hF hA hE hB x
  have hLower (x : ℝ) : M ≤ fixedSlopeMaximum F A E B x := by
    apply hGLB.1
    exact ⟨x, fun p n hp => (hGreat x).2 ⟨p, n, hp, rfl⟩⟩
  refine ⟨⟨b, le_antisymm ?_ (hLower b)⟩, ?_⟩
  · obtain ⟨p, n, hp, he⟩ := (hGreat b).1
    exact he ▸ hBound p n hp
  · rintro _ ⟨x, rfl⟩
    exact hLower x

/-- Exact characterization of every minimizing slope at full cap. -/
theorem full_cap_minimizer_iff {F : ℝ → ℝ} (hF : ContinuousOn F (Icc 0 1))
    (hConc : ConcaveOn ℝ (Icc 0 1) F) {A E B b : ℝ}
    (hA : 0 < A) (hE : 0 < E) (hB : A + E ≤ B) :
    let q := E / (A + E)
    IsMinOn (fixedSlopeMaximum F A E B) univ b ↔
      ∀ t ∈ Icc (0 : ℝ) 1, F t - b * t ≤ F q - b * q := by
  let q := E / (A + E)
  let M := (A + E) * chordGap F q
  have hMin := full_cap_minimum hF hConc hA hE hB
  have hGreat := full_cap_fixed_slope_max hF hA hE hB b
  dsimp only
  constructor
  · intro hb
    obtain ⟨x, hx⟩ := hMin.1
    have hu : fixedSlopeMaximum F A E B b ≤ M := (hb (mem_univ x)).trans_eq hx
    apply (full_cap_support_iff hF hA hE hB).mp
    intro p n hp
    exact (hGreat.2 ⟨p, n, hp, rfl⟩).trans hu
  · intro hSupport
    have hAll := (full_cap_support_iff hF hA hE hB).mpr hSupport
    obtain ⟨p, n, hp, he⟩ := hGreat.1
    have hu : fixedSlopeMaximum F A E B b ≤ M := he ▸ hAll p n hp
    exact isMinOn_iff.mpr fun x _ => hu.trans (hMin.2 (mem_range_self x))

/-- The square-root supporting slope at the full-cap mean. -/
def sqrtSlope (A E : ℝ) : ℝ :=
  (1 / 2) * Real.sqrt ((A + E) / E)

/-- The square-root equal-moment optimum at full cap. -/
def sqrtOptimum (A E : ℝ) : ℝ :=
  Real.sqrt (E * (A + E)) - E

private theorem sqrt_concave : ConcaveOn ℝ (Icc (0 : ℝ) 1) Real.sqrt :=
  Real.strictConcaveOn_sqrt.concaveOn.subset (fun _ ht => ht.1) (convex_Icc _ _)

private theorem sqrtSlope_eq {A E : ℝ} (hA : 0 < A) (hE : 0 < E) :
    sqrtSlope A E = 1 / (2 * Real.sqrt (E / (A + E))) := by
  have hm : 0 < A + E := by positivity
  unfold sqrtSlope
  rw [Real.sqrt_div hm.le, Real.sqrt_div hE.le]
  field_simp [(Real.sqrt_pos.2 hm).ne', (Real.sqrt_pos.2 hE).ne']

private theorem sqrt_support_iff {q b : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    (∀ t ∈ Icc (0 : ℝ) 1, Real.sqrt t - b * t ≤ Real.sqrt q - b * q) ↔
      b = 1 / (2 * Real.sqrt q) := by
  have hqK : q ∈ Icc (0 : ℝ) 1 := ⟨hq.1.le, hq.2.le⟩
  have hd := Real.hasDerivAt_sqrt hq.1.ne'
  constructor
  · intro h
    have hmax : IsMaxOn (fun t => Real.sqrt t - b * t) (Icc 0 1) q :=
      isMaxOn_iff.mpr h
    have hlocal := hmax.isLocalMax (Icc_mem_nhds hq.1 hq.2)
    have he := hlocal.hasDerivAt_eq_zero (hd.sub ((hasDerivAt_id q).const_mul b))
    simp only [mul_one] at he
    linarith
  · rintro rfl t ht
    rcases lt_trichotomy t q with htq | rfl | hqt
    · have hs := sqrt_concave.le_slope_of_hasDerivAt ht hqK htq hd
      rw [slope_def_field] at hs
      have hs' := (le_div_iff₀ (sub_pos.mpr htq)).mp hs
      linarith only [hs']
    · exact le_rfl
    · have hs := sqrt_concave.slope_le_of_hasDerivAt hqK ht hqt hd
      rw [slope_def_field] at hs
      have hs' := (div_le_iff₀ (sub_pos.mpr hqt)).mp hs
      linarith only [hs']

private theorem sqrt_chord_value {A E : ℝ} (hA : 0 < A) (hE : 0 < E) :
    (A + E) * chordGap Real.sqrt (E / (A + E)) = sqrtOptimum A E := by
  have hm : 0 < A + E := by positivity
  have hq : (A + E) * (E / (A + E)) = E := by field_simp
  have hs : (A + E) * Real.sqrt (E / (A + E)) = Real.sqrt (E * (A + E)) := by
    rw [Real.sqrt_div hE.le, Real.sqrt_mul hE.le]
    field_simp [(Real.sqrt_pos.2 hm).ne']
    nlinarith [Real.sq_sqrt hm.le]
  unfold chordGap sqrtOptimum
  simp only [Real.sqrt_zero, Real.sqrt_one, mul_zero, sub_zero, mul_one, mul_sub, hs, hq]

/-- At the original full-cap budget, the square-root slope is unique and
the actual fixed-slope maximum equals the equal-moment optimum. -/
theorem sqrt_full_cap_optimum {A E B : ℝ}
    (hA : 0 < A) (hE : 0 < E) (hB : A + E ≤ B) :
    (∀ b : ℝ, IsMinOn (fixedSlopeMaximum Real.sqrt A E B) univ b ↔ b = sqrtSlope A E) ∧
      fixedSlopeMaximum Real.sqrt A E B (sqrtSlope A E) = sqrtOptimum A E ∧
      IsGreatest (equalMomentValues Real.sqrt A E B) (sqrtOptimum A E) := by
  have hF := Real.continuous_sqrt.continuousOn (s := Icc (0 : ℝ) 1)
  have hPrimal := full_cap_equal_moment_max hF sqrt_concave hA hE hB
  have hv := sqrt_chord_value hA hE
  have hSlope := sqrtSlope_eq hA hE
  have hs (b : ℝ) : IsMinOn (fixedSlopeMaximum Real.sqrt A E B) univ b ↔ b = sqrtSlope A E := by
    have hiff := full_cap_minimizer_iff (b := b) hF sqrt_concave hA hE hB
    dsimp only at hiff
    rw [hiff, hSlope]
    exact sqrt_support_iff (mean_mem hA hE)
  refine ⟨hs, ?_, hv ▸ hPrimal.2.2.2.2.2⟩
  have hSupport := (full_cap_minimizer_iff hF sqrt_concave hA hE hB).mp
    ((hs (sqrtSlope A E)).mpr rfl)
  have hBound := (full_cap_support_iff hF hA hE hB).mpr hSupport
  have hGreat := full_cap_fixed_slope_max hF hA hE hB (sqrtSlope A E)
  apply le_antisymm
  · obtain ⟨p, n, hp, he⟩ := hGreat.1
    rw [← hv, ← he]
    exact hBound p n hp
  · have h := hGreat.2 ⟨_, _, hPrimal.1, rfl⟩
    rw [hPrimal.2.2.2.1, hPrimal.2.2.2.2.1, mul_zero, sub_zero, hv] at h
    exact h

/-- The saturated Dirac addition and cap removal attain the optimum at
zero moment defect, including at the unique minimizing slope. -/
theorem sqrt_full_cap_attaining_pair {A E B : ℝ}
    (hA : 0 < A) (hE : 0 < E) (hB : A + E ≤ B) :
    let q := E / (A + E)
    let p := atom (A + E) q
    let n := endpointMeasure A E
    Feasible (Icc 0 1) n (2 * B) p n ∧
      (p.mass : ℝ) = A + E ∧ (n.mass : ℝ) = A + E ∧
      momentDefect p n = 0 ∧
      readoutDifference Real.sqrt p n = sqrtOptimum A E ∧
      readoutDifference Real.sqrt p n - sqrtSlope A E * momentDefect p n =
        fixedSlopeMaximum Real.sqrt A E B (sqrtSlope A E) := by
  have h := full_cap_equal_moment_max Real.continuous_sqrt.continuousOn sqrt_concave hA hE hB
  obtain ⟨hFeas, hpMass, hnMass, hMoment, hValue, _⟩ := h
  rw [sqrt_chord_value hA hE] at hValue
  refine ⟨hFeas, hpMass, hnMass, hMoment, hValue, ?_⟩
  rw [hMoment, hValue, mul_zero, sub_zero, (sqrt_full_cap_optimum hA hE hB).2.1]

/-- Both normalized expressions have right-hand limits at zero cap mass
when the other cap mass is fixed and positive. -/
private theorem sqrt_full_cap_normalized_limits {A : ℝ} (hA : 0 < A) :
    Tendsto (fun E : ℝ => Real.sqrt E * sqrtSlope A E) (𝓝[>] 0)
      (𝓝 (Real.sqrt A / 2)) ∧
    Tendsto (fun E : ℝ => sqrtOptimum A E / Real.sqrt E) (𝓝[>] 0)
      (𝓝 (Real.sqrt A)) := by
  have hpos : ∀ᶠ E : ℝ in 𝓝[>] (0 : ℝ), 0 < E := eventually_mem_nhdsWithin
  have hcont : Continuous (fun E : ℝ => Real.sqrt (A + E)) :=
    Real.continuous_sqrt.comp (continuous_const.add continuous_id)
  have hlim : Tendsto (fun E : ℝ => Real.sqrt (A + E)) (𝓝[>] 0) (𝓝 (Real.sqrt A)) := by
    simpa only [ContinuousWithinAt, add_zero] using hcont.continuousAt.continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)
  have hlimSqrt : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa only [ContinuousWithinAt, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)
  constructor
  · apply (hlim.div_const 2).congr'
    filter_upwards [hpos] with E hE
    unfold sqrtSlope
    rw [Real.sqrt_div (show 0 ≤ A + E by positivity)]
    field_simp [(Real.sqrt_pos.2 hE).ne']
  · have hlim' := hlim.sub hlimSqrt
    rw [sub_zero] at hlim'
    apply hlim'.congr'
    filter_upwards [hpos] with E hE
    unfold sqrtOptimum
    rw [Real.sqrt_mul hE.le]
    field_simp [(Real.sqrt_pos.2 hE).ne']
    nlinarith [Real.sq_sqrt hE.le]

/-- The limits describe any actual minimizing slope and attained maximum
along a family of budgets satisfying the full-cap condition eventually. -/
theorem sqrt_full_cap_attained_limits {A : ℝ} (hA : 0 < A) (B b : ℝ → ℝ)
    (hB : ∀ᶠ E : ℝ in 𝓝[>] (0 : ℝ), A + E ≤ B E)
    (hb : ∀ᶠ E : ℝ in 𝓝[>] (0 : ℝ),
      IsMinOn (fixedSlopeMaximum Real.sqrt A E (B E)) univ (b E)) :
    Tendsto (fun E : ℝ => Real.sqrt E * b E) (𝓝[>] 0) (𝓝 (Real.sqrt A / 2)) ∧
    Tendsto (fun E : ℝ => fixedSlopeMaximum Real.sqrt A E (B E) (b E) / Real.sqrt E)
      (𝓝[>] 0) (𝓝 (Real.sqrt A)) := by
  have hpos : ∀ᶠ E : ℝ in 𝓝[>] (0 : ℝ), 0 < E := eventually_mem_nhdsWithin
  have h := sqrt_full_cap_normalized_limits hA
  constructor
  · apply h.1.congr'
    filter_upwards [hpos, hB, hb] with E hE hBE hbE
    rw [((sqrt_full_cap_optimum hA hE hBE).1 _).mp hbE]
  · apply h.2.congr'
    filter_upwards [hpos, hB, hb] with E hE hBE hbE
    have hopt := sqrt_full_cap_optimum hA hE hBE
    rw [(hopt.1 _).mp hbE, hopt.2.1]

end
end CostTransport.JointCappedFullCapSlope
