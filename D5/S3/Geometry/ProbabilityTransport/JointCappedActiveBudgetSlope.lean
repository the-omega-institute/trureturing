/- GID: D5/S3/Geometry/ProbabilityTransport/JointCappedActiveBudgetSlope
   generality: I
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/JointCappedActiveBudgetSlope
   mirror-E: none(waiver:noncomputational-measure-optimization)
   anchors: []
   utility: none
   digest: All optimal affine slopes for two positive endpoint capacities and a positive budget. -/

import D5.S3.Geometry.ProbabilityTransport.JointCappedFullCapSlope

open MeasureTheory Set
open CostTransport.JointCappedCompactDual
open CostTransport.JointCappedTwoAtom
open CostTransport.JointCappedMeasureCutoff
open CostTransport.JointCappedFullCapSlope
open scoped ENNReal

set_option autoImplicit false

namespace CostTransport.JointCappedActiveBudgetSlope

noncomputable section

/-- Readout after subtracting the linear moment price. -/
def affineResidual (F : ℝ → ℝ) (b t : ℝ) : ℝ := F t - b * t

/-- Affine interpolation between the readout values at zero and one. -/
def endpointChord (G : ℝ → ℝ) (r : ℝ) : ℝ := (1 - r) * G 0 + r * G 1

private theorem residual_gap (F : ℝ → ℝ) (b q : ℝ) :
    affineResidual F b q - endpointChord (affineResidual F b) q = chordGap F q := by
  unfold affineResidual endpointChord chordGap
  ring

-- The addition and removal can vary independently at the same common mass.
private theorem crossed_pair (F : ℝ → ℝ) (b : ℝ) {A E B m t r : ℝ}
    (hm : 0 < m) (hmB : m ≤ B) (ht : t ∈ Icc (0 : ℝ) 1)
    (hr : r ∈ feasibleMeans A E m) :
    let p := atom m t
    let n := endpointMeasure (m * (1 - r)) (m * r)
    Feasible (Icc 0 1) (endpointMeasure A E) (2 * B) p n ∧
      (p.mass : ℝ) = m ∧ (n.mass : ℝ) = m ∧
      momentDefect p n = m * (t - r) ∧
      readoutDifference F p n - b * momentDefect p n =
        m * (affineResidual F b t - endpointChord (affineResidual F b) r) := by
  obtain ⟨hrFeas, _, hnMass, _, _⟩ := realizes_feasible_mean F hm hmB hr
  have hrK := ((mem_feasibleMeans hm).mp hr).1
  dsimp only
  refine ⟨⟨atom_supported ht m, hrFeas.2.1,
    NNReal.eq ((atom_mass hm.le t).trans hnMass.symm), ?_⟩,
    atom_mass hm.le t, hnMass, ?_, ?_⟩
  · rw [atom_mass hm.le]
    linarith
  · unfold momentDefect
    rw [integral_atom _ hm.le, integral_removal _ hm.le hrK]
    simp only [mul_zero, mul_one, zero_add]
    ring
  · unfold readoutDifference momentDefect affineResidual endpointChord
    rw [integral_atom F hm.le, integral_removal F hm.le hrK,
      integral_atom (fun x : ℝ => x) hm.le, integral_removal (fun x : ℝ => x) hm.le hrK]
    ring

-- Local inference at a chosen feasible mean. No maximality assumption on the
-- chord gap is needed for this equivalence.
private theorem joint_bound_iff {F : ℝ → ℝ} (hF : ContinuousOn F (Icc 0 1))
    {A E B q b : ℝ} (hA : 0 < A) (hE : 0 < E) (hB : 0 < B)
    (hq : q ∈ feasibleMeans A E (min B (A + E))) :
    let m := min B (A + E)
    (∀ p n : FiniteMeasure ℝ, Feasible (Icc 0 1) (endpointMeasure A E) (2 * B) p n →
      readoutDifference F p n - b * momentDefect p n ≤ m * chordGap F q) ↔
    IsMaxOn (affineResidual F b) (Icc 0 1) q ∧
      IsMinOn (endpointChord (affineResidual F b)) (feasibleMeans A E m) q := by
  let m := min B (A + E)
  have hm : 0 < m := lt_min hB (by positivity)
  have hmB : m ≤ B := min_le_left _ _
  have hqK := ((mem_feasibleMeans hm).mp hq).1
  have hC : ∀ᵐ t ∂(endpointMeasure A E : Measure ℝ), t ∈ Icc (0 : ℝ) 1 :=
    endpoint_supported (by norm_num) (by norm_num) A E
  let G := affineResidual F b
  have hG : ContinuousOn G (Icc 0 1) := hF.sub (continuousOn_const.mul continuousOn_id)
  have hvalue : m * chordGap F q = m * (G q - endpointChord G q) := by
    rw [residual_gap]
  dsimp only
  change (∀ p n : FiniteMeasure ℝ, Feasible (Icc 0 1) (endpointMeasure A E) (2 * B) p n →
      readoutDifference F p n - b * momentDefect p n ≤ m * chordGap F q) ↔
    IsMaxOn G (Icc 0 1) q ∧ IsMinOn (endpointChord G) (feasibleMeans A E m) q
  constructor
  · intro h
    refine ⟨isMaxOn_iff.mpr ?_, isMinOn_iff.mpr ?_⟩
    · intro t ht
      have hp := crossed_pair F b hm hmB ht hq
      have hu := h _ _ hp.1
      rw [hp.2.2.2.2, hvalue] at hu
      have hu' := le_of_mul_le_mul_left hu hm
      dsimp [G] at *
      linarith
    · intro r hr
      have hp := crossed_pair F b hm hmB hqK hr
      have hu := h _ _ hp.1
      rw [hp.2.2.2.2, hvalue] at hu
      have hu' := le_of_mul_le_mul_left hu hm
      dsimp [G] at *
      linarith
  · rintro ⟨hMax, hMin⟩ p n hp
    obtain ⟨s, _, hPad, hpMass, hnMass, hMoment, hPayoff⟩ :=
      exists_common_padding isCompact_Icc hF hC hp (mass_le_saturated hA.le hE.le hp)
        hmB (endpoint_mass hA.le hE.le ▸ min_le_right B (A + E))
    let P := p + s
    let N := n + s
    have hPN : Feasible (Icc 0 1) (endpointMeasure A E) (2 * B) P N := hPad
    have hMassP : (P.mass : ℝ) = m := hpMass
    have hMassN : (N.mass : ℝ) = m := hnMass
    obtain ⟨a, e, ha, he, hac, hec, hN⟩ := endpoint_of_le hA.le hE.le hPN.2.1
    have hsum : a + e = m := by rw [hN, endpoint_mass ha he] at hMassN; exact hMassN
    let r := e / m
    have hright : m * r = e := by
      dsimp [r]
      rw [mul_comm, div_mul_cancel₀ _ hm.ne']
    have hleft : m * (1 - r) = a := by
      rw [mul_sub, mul_one, hright]
      linarith
    have hrK : r ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg he hm.le, (div_le_one hm).mpr (by linarith)⟩
    have hr := (mem_feasibleMeans hm).mpr ⟨hrK, hleft ▸ hac, hright ▸ hec⟩
    have hN' : N = endpointMeasure (m * (1 - r)) (m * r) := by
      rw [hleft, hright]
      exact hN
    have hNint : (∫ t, G t ∂(N : Measure ℝ)) = m * endpointChord G r := by
      rw [hN', integral_removal G hm.le hrK]
      rfl
    have hPint : (∫ t, G t ∂(P : Measure ℝ)) ≤ m * G q := by
      have h := integral_mono_ae (supported_integrable isCompact_Icc hG P hPN.1)
        (integrable_const (G q)) (hPN.1.mono (fun t ht => hMax ht))
      rw [integral_const, smul_eq_mul, mass_real, hMassP] at h
      exact h
    have integral_G (μ : FiniteMeasure ℝ) (hμ : ∀ᵐ t ∂(μ : Measure ℝ), t ∈ Icc (0 : ℝ) 1) :
        (∫ t, G t ∂(μ : Measure ℝ)) =
          (∫ t, F t ∂(μ : Measure ℝ)) - b * ∫ t : ℝ, t ∂(μ : Measure ℝ) := by
      have iF := supported_integrable isCompact_Icc hF μ hμ
      have it : Integrable (fun t : ℝ => t) (μ : Measure ℝ) :=
        supported_integrable isCompact_Icc continuousOn_id μ hμ
      exact (integral_sub iF (it.const_mul b)).trans (by rw [integral_const_mul])
    have hCorrected :
        readoutDifference F P N - b * momentDefect P N =
          (∫ t, G t ∂(P : Measure ℝ)) - ∫ t, G t ∂(N : Measure ℝ) := by
      rw [integral_G P hPN.1, integral_G N (ae_mono hPN.2.1 hC)]
      unfold readoutDifference momentDefect
      ring
    rw [← hPayoff, ← hMoment]
    change readoutDifference F P N - b * momentDefect P N ≤ _
    rw [hCorrected, hNint, hvalue]
    have hrem : m * endpointChord G q ≤ m * endpointChord G r :=
      mul_le_mul_of_nonneg_left (hMin hr) hm.le
    linarith only [hPint, hrem]

-- Check that the existing duality and cutoff suppliers give the exact minimum
-- at the equal-moment optimum, using the two crossed defect witnesses.
private theorem minimum_value {F : ℝ → ℝ} (hF : ContinuousOn F (Icc 0 1))
    (hConc : ConcaveOn ℝ (Icc 0 1) F) {A E B q : ℝ}
    (hA : 0 < A) (hE : 0 < E) (hB : 0 < B)
    (hq : q ∈ feasibleMeans A E (min B (A + E)))
    (hMax : IsMaxOn (chordGap F) (feasibleMeans A E (min B (A + E))) q) :
    IsLeast (range (fixedSlopeMaximum F A E B)) (min B (A + E) * chordGap F q) := by
  let m := min B (A + E)
  let r := E / (A + E)
  have hm : 0 < m := lt_min hB (by positivity)
  have hr := mean_mem hA hE
  have hrK : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2.le⟩
  have hrE : (A + E) * r = E := by
    dsimp [r]
    field_simp
  have hrA : (A + E) * (1 - r) = A := by linarith [hrE]
  have hrI : r ∈ feasibleMeans A E m := by
    apply (mem_feasibleMeans hm).mpr
    refine ⟨hrK, ?_, ?_⟩
    · rw [← hrA]
      exact mul_le_mul_of_nonneg_right (min_le_right B (A + E)) (sub_nonneg.mpr hrK.2)
    · rw [← hrE]
      exact mul_le_mul_of_nonneg_right (min_le_right B (A + E)) hrK.1
  have hC : ∀ᵐ t ∂(endpointMeasure A E : Measure ℝ), t ∈ Icc (0 : ℝ) 1 :=
    endpoint_supported (by norm_num) (by norm_num) A E
  obtain ⟨v, hv, _, hd⟩ := exists_primal_compact_affine_dual
    isCompact_Icc F hF (endpointMeasure A E) hC (2 * B) (by positivity)
  have hp := exact_max_at_mean hF hConc hA.le hE.le hm hq hMax
  have hvEq : v = m * chordGap F q := hv.unique hp.2.2.2.2.2
  have hPlus := crossed_pair F 0 hm (min_le_left B (A + E))
    (by norm_num : (1 : ℝ) ∈ Icc 0 1) hrI
  have hMinus := crossed_pair F 0 hm (min_le_left B (A + E))
    (by norm_num : (0 : ℝ) ∈ Icc 0 1) hrI
  obtain ⟨b, hb⟩ := hd
    ⟨_, _, hPlus.1, by rw [hPlus.2.2.2.1]; exact mul_pos hm (sub_pos.mpr hr.2)⟩
    ⟨_, _, hMinus.1, by rw [hMinus.2.2.2.1]; exact mul_neg_of_pos_of_neg hm (by linarith [hr.1])⟩
  have hGreat (b : ℝ) : IsGreatest (fixedSlopeValues F A E B b)
      (fixedSlopeMaximum F A E B b) := by
    obtain ⟨_, _, _, _, _, _, _, h, _⟩ := exists_fixed_slope_cutoff isCompact_Icc
      (nonempty_Icc.mpr (by norm_num)) F hF (endpointMeasure A E) hC (2 * B)
      (by positivity) b
    change IsGreatest (fixedSlopeValues F A E B b) _ at h
    unfold fixedSlopeMaximum
    rw [h.csSup_eq]
    exact h
  have hLower (b : ℝ) : m * chordGap F q ≤ fixedSlopeMaximum F A E B b := by
    apply (hGreat b).2
    exact ⟨_, _, hp.1, by rw [hp.2.2.2.1, hp.2.2.2.2.1, mul_zero, sub_zero]⟩
  refine ⟨⟨b, le_antisymm ?_ (hLower b)⟩, ?_⟩
  · obtain ⟨p, n, hFeas, he⟩ := (hGreat b).1
    rw [← hvEq, ← he]
    exact hb p n hFeas
  · rintro x ⟨b, rfl⟩
    exact hLower b

/-- An endpoint chord is minimized at a feasible mean exactly when its tilt has
the required sign in each direction available from that mean. -/
theorem endpoint_chord_min_iff {F : ℝ → ℝ} {b L U q : ℝ} (hq : q ∈ Icc L U) :
    IsMinOn (endpointChord (affineResidual F b)) (Icc L U) q ↔
      (q = L ∨ F 1 - F 0 ≤ b) ∧ (q = U ∨ b ≤ F 1 - F 0) := by
  let c := endpointChord (affineResidual F b)
  let d := F 1 - F 0 - b
  have hd (t : ℝ) : c t - c q = d * (t - q) := by
    unfold c d endpointChord affineResidual
    ring
  change IsMinOn c (Icc L U) q ↔ _
  constructor
  · intro h
    have hL : L ∈ Icc L U := ⟨le_rfl, hq.1.trans hq.2⟩
    have hU : U ∈ Icc L U := ⟨hq.1.trans hq.2, le_rfl⟩
    have hlow := sub_nonneg.mpr (isMinOn_iff.mp h L hL)
    have hupp := sub_nonneg.mpr (isMinOn_iff.mp h U hU)
    rw [hd] at hlow hupp
    constructor
    · by_cases heq : q = L
      · exact Or.inl heq
      · right
        by_contra hn
        have hp : 0 < d := by dsimp [d]; linarith [lt_of_not_ge hn]
        have hm : L - q < 0 := sub_neg.mpr (lt_of_le_of_ne hq.1 (Ne.symm heq))
        exact (not_lt_of_ge hlow) (mul_neg_of_pos_of_neg hp hm)
    · by_cases heq : q = U
      · exact Or.inl heq
      · right
        by_contra hn
        have hp : d < 0 := by dsimp [d]; linarith [lt_of_not_ge hn]
        have hm : 0 < U - q := sub_pos.mpr (lt_of_le_of_ne hq.2 heq)
        exact (not_lt_of_ge hupp) (mul_neg_of_neg_of_pos hp hm)
  · rintro ⟨hlow, hupp⟩
    apply isMinOn_iff.mpr
    intro t ht
    apply sub_nonneg.mp
    rw [hd]
    rcases le_total t q with h | h
    · rcases hlow with hqL | hb
      · have heq : t = q := le_antisymm h (hqL ▸ ht.1)
        simp [heq]
      · exact mul_nonneg_of_nonpos_of_nonpos (by dsimp [d]; linarith) (sub_nonpos.mpr h)
    · rcases hupp with hqU | hb
      · have heq : t = q := le_antisymm (hqU ▸ ht.2) h
        simp [heq]
      · exact mul_nonneg (by dsimp [d]; linarith) (sub_nonneg.mpr h)

-- Scalar specialization on the actual capacity interval. The square-root
-- supporting-slope result is imported from the full-cap module.
private theorem clipped_sqrt_support {A E B : ℝ} (hA : 0 < A) (hE : 0 < E) (hB : 0 < B) :
    let m := min B (A + E)
    let L := max 0 (1 - A / m)
    let U := min 1 (E / m)
    let q := max L (min U (1 / 4))
    q ∈ feasibleMeans A E m ∧ q ∈ Ioo (0 : ℝ) 1 ∧
      IsMaxOn (chordGap Real.sqrt) (feasibleMeans A E m) q ∧
      (∀ b, (IsMaxOn (affineResidual Real.sqrt b) (Icc 0 1) q ∧
          IsMinOn (endpointChord (affineResidual Real.sqrt b)) (feasibleMeans A E m) q) ↔
        b = 1 / (2 * Real.sqrt q)) ∧
      m * chordGap Real.sqrt q = m * (Real.sqrt q - q) := by
  let m := min B (A + E)
  let L := max 0 (1 - A / m)
  let U := min 1 (E / m)
  let q := max L (min U (1 / 4))
  let b₀ := 1 / (2 * Real.sqrt q)
  have hm : 0 < m := lt_min hB (by positivity)
  have hLU : L ≤ U := nonempty_Icc.mp
    (feasibleMeans_nonempty hA.le hE.le hm (min_le_right B (A + E)))
  have hL : L < 1 := by
    apply max_lt (by norm_num)
    linarith [div_pos hA hm]
  have hU : 0 < U := lt_min (by norm_num) (div_pos hE hm)
  have hq : q ∈ Icc L U := ⟨le_max_left _ _, max_le hLU (min_le_left _ _)⟩
  have hqInterior : q ∈ Ioo (0 : ℝ) 1 :=
    ⟨(lt_min hU (by norm_num : (0 : ℝ) < 1 / 4)).trans_le (le_max_right _ _),
      max_lt hL ((min_le_right U (1 / 4)).trans_lt (by norm_num))⟩
  have hsqrt : Real.sqrt (1 / 4) = (1 / 2 : ℝ) := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hpos : 0 < 2 * Real.sqrt q := by positivity
  have hSmall (h : q ≤ 1 / 4) : 1 ≤ b₀ := by
    have hs := Real.sqrt_le_sqrt h
    rw [hsqrt] at hs
    exact (le_div_iff₀ hpos).mpr (by linarith)
  have hLarge (h : 1 / 4 ≤ q) : b₀ ≤ 1 := by
    have hs := Real.sqrt_le_sqrt h
    rw [hsqrt] at hs
    exact (div_le_iff₀ hpos).mpr (by linarith)
  have hSupported : IsMaxOn (affineResidual Real.sqrt b₀) (Icc 0 1) q :=
    isMaxOn_iff.mpr ((sqrt_support_iff hqInterior).mpr rfl)
  have hRemoval : IsMinOn (endpointChord (affineResidual Real.sqrt b₀)) (Icc L U) q := by
    apply (endpoint_chord_min_iff hq).mpr
    rw [Real.sqrt_one, Real.sqrt_zero, sub_zero]
    by_cases hLower : 1 / 4 ≤ L
    · have heq : q = L := max_eq_left ((min_le_right U (1 / 4)).trans hLower)
      exact ⟨Or.inl heq, Or.inr (hLarge (heq ▸ hLower))⟩
    · by_cases hUpper : U ≤ 1 / 4
      · have heq : q = U := by dsimp [q]; rw [min_eq_left hUpper, max_eq_right hLU]
        exact ⟨Or.inr (hSmall (heq ▸ hUpper)), Or.inl heq⟩
      · have heq : q = 1 / 4 := by
          dsimp [q]
          rw [min_eq_right (le_of_not_ge hUpper), max_eq_right (le_of_not_ge hLower)]
        exact ⟨Or.inr (hSmall heq.le), Or.inr (hLarge heq.ge)⟩
  change q ∈ Icc L U ∧ q ∈ Ioo (0 : ℝ) 1 ∧
    IsMaxOn (chordGap Real.sqrt) (Icc L U) q ∧
    (∀ b, (IsMaxOn (affineResidual Real.sqrt b) (Icc 0 1) q ∧
      IsMinOn (endpointChord (affineResidual Real.sqrt b)) (Icc L U) q) ↔ b = b₀) ∧ _
  refine ⟨hq, hqInterior, isMaxOn_iff.mpr ?_, ?_, ?_⟩
  · intro t ht
    have htK := ((mem_feasibleMeans hm).mp ht).1
    have ha := isMaxOn_iff.mp hSupported t htK
    have hn := isMinOn_iff.mp hRemoval t ht
    rw [← residual_gap Real.sqrt b₀ t, ← residual_gap Real.sqrt b₀ q]
    linarith only [ha, hn]
  · intro b
    constructor
    · intro h
      exact (sqrt_support_iff hqInterior).mp (isMaxOn_iff.mp h.1)
    · rintro rfl
      exact ⟨hSupported, hRemoval⟩
  · simp [chordGap]

/-- At any maximizing feasible chord-gap mean, every optimal slope simultaneously
maximizes the corrected addition and minimizes the corrected removal chord. -/
theorem minimizer_iff {F : ℝ → ℝ} (hF : ContinuousOn F (Icc 0 1))
    (hConc : ConcaveOn ℝ (Icc 0 1) F) {A E B q b : ℝ}
    (hA : 0 < A) (hE : 0 < E) (hB : 0 < B)
    (hq : q ∈ feasibleMeans A E (min B (A + E)))
    (hMax : IsMaxOn (chordGap F) (feasibleMeans A E (min B (A + E))) q) :
    IsMinOn (fixedSlopeMaximum F A E B) univ b ↔
      IsMaxOn (affineResidual F b) (Icc 0 1) q ∧
        IsMinOn (endpointChord (affineResidual F b)) (feasibleMeans A E (min B (A + E))) q := by
  have hMin := minimum_value hF hConc hA hE hB hq hMax
  obtain ⟨_, _, _, _, _, _, _, hGreat, _⟩ := exists_fixed_slope_cutoff isCompact_Icc
    (nonempty_Icc.mpr (by norm_num)) F hF (endpointMeasure A E)
    (endpoint_supported (by norm_num) (by norm_num) A E) (2 * B) (by positivity) b
  change IsGreatest (fixedSlopeValues F A E B b) _ at hGreat
  have hGreat' : IsGreatest (fixedSlopeValues F A E B b) (fixedSlopeMaximum F A E B b) := by
    unfold fixedSlopeMaximum
    rw [hGreat.csSup_eq]
    exact hGreat
  have hJoint := joint_bound_iff (b := b) hF hA hE hB hq
  dsimp only at hJoint
  rw [← hJoint]
  constructor
  · intro hb p n hp
    obtain ⟨x, hx⟩ := hMin.1
    have hu := (isMinOn_iff.mp hb x (mem_univ x)).trans_eq hx
    exact (hGreat'.2 ⟨p, n, hp, rfl⟩).trans hu
  · intro hb
    obtain ⟨p, n, hp, he⟩ := hGreat'.1
    have hu : fixedSlopeMaximum F A E B b ≤ min B (A + E) * chordGap F q :=
      he ▸ hb p n hp
    exact isMinOn_iff.mpr fun x _ => hu.trans (hMin.2 (mem_range_self x))

/-- The square-root readout has a unique minimizing slope at the clipped mean
and an explicit attained fixed-slope value. -/
theorem sqrt_optimum {A E B : ℝ} (hA : 0 < A) (hE : 0 < E) (hB : 0 < B) :
    let m := min B (A + E)
    let q := max (max 0 (1 - A / m)) (min (min 1 (E / m)) (1 / 4))
    (∀ b, IsMinOn (fixedSlopeMaximum Real.sqrt A E B) univ b ↔
      b = 1 / (2 * Real.sqrt q)) ∧
    fixedSlopeMaximum Real.sqrt A E B (1 / (2 * Real.sqrt q)) =
      m * (Real.sqrt q - q) := by
  let m := min B (A + E)
  let q := max (max 0 (1 - A / m)) (min (min 1 (E / m)) (1 / 4))
  let b₀ := 1 / (2 * Real.sqrt q)
  obtain ⟨hq, _, hMax, hChar, hVal⟩ := clipped_sqrt_support hA hE hB
  have hF := Real.continuous_sqrt.continuousOn (s := Icc (0 : ℝ) 1)
  have hChar' (b : ℝ) : IsMinOn (fixedSlopeMaximum Real.sqrt A E B) univ b ↔ b = b₀ :=
    (minimizer_iff hF sqrt_concave hA hE hB hq hMax).trans (hChar b)
  have hMin := minimum_value hF sqrt_concave hA hE hB hq hMax
  have hb := (hChar' b₀).mpr rfl
  obtain ⟨x, hx⟩ := hMin.1
  have he : fixedSlopeMaximum Real.sqrt A E B b₀ = m * chordGap Real.sqrt q :=
    le_antisymm ((isMinOn_iff.mp hb x (mem_univ x)).trans_eq hx)
      (hMin.2 (mem_range_self b₀))
  exact ⟨hChar', he.trans hVal⟩

end
end CostTransport.JointCappedActiveBudgetSlope
