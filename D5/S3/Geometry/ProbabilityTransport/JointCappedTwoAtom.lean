/- GID: D5/S3/Geometry/ProbabilityTransport/JointCappedTwoAtom
   generality: I
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/JointCappedTwoAtom
   mirror-E: none(waiver:noncomputational-measure-optimization)
   anchors: []
   utility: none
   digest: The saturated chord gap gives the exact equal-moment optimum for a two-endpoint cap. -/

import D5.S3.Geometry.ProbabilityTransport.JointCappedMeasureCutoff
import Mathlib.Analysis.Convex.Integral
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open MeasureTheory Set CostTransport.JointCappedCompactDual
open scoped ENNReal

set_option autoImplicit false

namespace CostTransport.JointCappedTwoAtom

private theorem mass_real (p : FiniteMeasure ℝ) :
    (p : Measure ℝ).real univ = (p.mass : ℝ) := by
  rw [Measure.real, ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal]

private theorem mass_add (p n : FiniteMeasure ℝ) :
    ((p + n).mass : ℝ) = (p.mass : ℝ) + (n.mass : ℝ) := by
  rw [← mass_real, FiniteMeasure.toMeasure_add, measureReal_add_apply, mass_real, mass_real]

/-- Add the same part of the unused cap to both measures. The common mass can reach
any target between the original mass and the smaller of the budget and cap mass. -/
theorem exists_common_padding {K : Set ℝ} (hK : IsCompact K) {F : ℝ → ℝ}
    (hF : ContinuousOn F K) {C p n : FiniteMeasure ℝ}
    (hC : ∀ᵐ x ∂(C : Measure ℝ), x ∈ K) {B m : ℝ}
    (h : Feasible K C (2 * B) p n) (hm : (p.mass : ℝ) ≤ m)
    (hmB : m ≤ B) (hmC : m ≤ (C.mass : ℝ)) :
    ∃ r : FiniteMeasure ℝ, (r : Measure ℝ) ≤ (C : Measure ℝ) - (n : Measure ℝ) ∧
      Feasible K C (2 * B) (p + r) (n + r) ∧
      ((p + r).mass : ℝ) = m ∧ ((n + r).mass : ℝ) = m ∧
      momentDefect (p + r) (n + r) = momentDefect p n ∧
      readoutDifference F (p + r) (n + r) = readoutDifference F p n := by
  rcases h with ⟨hp, hnC, he, _⟩
  let R : Measure ℝ := (C : Measure ℝ) - (n : Measure ℝ)
  have hRC : R ≤ (C : Measure ℝ) := Measure.sub_le
  let : IsFiniteMeasure R := isFiniteMeasure_of_le C hRC
  have hsplit : R + (n : Measure ℝ) = (C : Measure ℝ) := Measure.sub_add_cancel_of_le hnC
  have hRmass : R.real univ + (n.mass : ℝ) = (C.mass : ℝ) := by
    rw [← mass_real n, ← measureReal_add_apply, hsplit, mass_real]
  have hlower : R.real ∅ ≤ m - (p.mass : ℝ) := by simpa using sub_nonneg.mpr hm
  have hupper : m - (p.mass : ℝ) ≤ R.real ∅ + R.real univ := by
    simp only [measureReal_empty, zero_add]
    rw [he]
    linarith
  obtain ⟨θ, _, hrR, hrMass⟩ :=
    CostTransport.JointCappedMeasureCutoff.exists_partial_restrict R (s := ∅) (t := univ)
      MeasurableSet.univ
      (empty_disjoint _) hlower hupper
  let rMeasure := R.restrict ∅ + θ • R.restrict univ
  let : IsFiniteMeasure rMeasure := isFiniteMeasure_of_le R hrR
  let r : FiniteMeasure ℝ := ⟨rMeasure, inferInstance⟩
  have hr : (r : Measure ℝ) ≤ R := hrR
  have hrK : ∀ᵐ x ∂(r : Measure ℝ), x ∈ K := ae_mono (hr.trans hRC) hC
  have hnK : ∀ᵐ x ∂(n : Measure ℝ), x ∈ K := ae_mono hnC hC
  have hmass : ((p + r).mass : ℝ) = m := by
    rw [mass_add, ← mass_real r]
    change (p.mass : ℝ) + rMeasure.real univ = m
    rw [hrMass]
    ring
  have hnMass : ((n + r).mass : ℝ) = m := by
    rw [← hmass, mass_add, mass_add, he]
  have hpreserve {f : ℝ → ℝ} (hf : ContinuousOn f K) :
      readoutDifference f (p + r) (n + r) = readoutDifference f p n := by
    have integrable := CostTransport.JointCappedMeasureCutoff.supported_integrable hK hf
    simp only [readoutDifference, FiniteMeasure.toMeasure_add,
      integral_add_measure (integrable p hp) (integrable r hrK),
      integral_add_measure (integrable n hnK) (integrable r hrK)]
    ring
  refine ⟨r, hr, ⟨?_, ?_, ?_, ?_⟩, hmass, hnMass,
    hpreserve continuousOn_id, hpreserve hF⟩
  · rw [FiniteMeasure.toMeasure_add, ae_add_measure_iff]
    exact ⟨hp, hrK⟩
  · rw [FiniteMeasure.toMeasure_add, add_comm]
    exact (add_le_add hr le_rfl).trans_eq hsplit
  · exact NNReal.eq (hmass.trans hnMass.symm)
  · rw [hmass]
    linarith

/-- The finite measure of mass `m` concentrated at `x`, for nonnegative `m`. -/
noncomputable def atom (m x : ℝ) : FiniteMeasure ℝ :=
  ⟨ENNReal.ofReal m • Measure.dirac x,
    Measure.smul_finite _ ENNReal.ofReal_ne_top⟩

/-- The cap with masses `c₀` and `c₁` at the two endpoints. -/
noncomputable def endpointMeasure (c₀ c₁ : ℝ) : FiniteMeasure ℝ :=
  atom c₀ 0 + atom c₁ 1

/-- Means allowed by the endpoint capacities at a positive common mass `m`. -/
def feasibleMeans (c₀ c₁ m : ℝ) : Set ℝ :=
  Icc (max 0 (1 - c₀ / m)) (min 1 (c₁ / m))

/-- The excess of the readout over its endpoint chord at the given mean. -/
def chordGap (F : ℝ → ℝ) (q : ℝ) : ℝ :=
  F q - (1 - q) * F 0 - q * F 1

/-- Values realized by finite additions and removals with equal first moments. -/
def equalMomentValues (F : ℝ → ℝ) (c₀ c₁ B : ℝ) : Set ℝ :=
  {v | ∃ p n : FiniteMeasure ℝ, Feasible (Icc 0 1) (endpointMeasure c₀ c₁) (2 * B) p n ∧
    momentDefect p n = 0 ∧ readoutDifference F p n = v}

private theorem atom_mass {m : ℝ} (hm : 0 ≤ m) (x : ℝ) :
    ((atom m x).mass : ℝ) = m := by
  rw [← mass_real]
  change (ENNReal.ofReal m • Measure.dirac x).real univ = m
  simp [ENNReal.toReal_ofReal hm, Measure.real]

private theorem endpoint_mass {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((endpointMeasure a b).mass : ℝ) = a + b := by
  rw [endpointMeasure, mass_add, atom_mass ha, atom_mass hb]

private theorem atom_supported {K : Set ℝ} {x : ℝ} (hx : x ∈ K) (m : ℝ) :
    ∀ᵐ t ∂(atom m x : Measure ℝ), t ∈ K := by
  apply Measure.ae_smul_measure _ _
  simpa [ae_dirac_eq] using hx

private theorem endpoint_supported {K : Set ℝ} (h₀ : (0 : ℝ) ∈ K) (h₁ : (1 : ℝ) ∈ K)
    (a b : ℝ) : ∀ᵐ x ∂(endpointMeasure a b : Measure ℝ), x ∈ K := by
  rw [endpointMeasure, FiniteMeasure.toMeasure_add, ae_add_measure_iff]
  exact ⟨atom_supported h₀ a, atom_supported h₁ b⟩

private theorem endpoints_toMeasure (a b : ℝ) :
    (endpointMeasure a b : Measure ℝ) =
      ENNReal.ofReal a • Measure.dirac 0 + ENNReal.ofReal b • Measure.dirac 1 := rfl

private theorem endpoint_le {a b c d : ℝ} (ha : a ≤ c) (hb : b ≤ d) :
    (endpointMeasure a b : Measure ℝ) ≤ (endpointMeasure c d : Measure ℝ) := by
  rw [endpoints_toMeasure, endpoints_toMeasure]
  apply Measure.le_iff'.mpr
  intro s
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  gcongr

private theorem endpoint_of_le {c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁)
    {n : FiniteMeasure ℝ} (hn : (n : Measure ℝ) ≤ (endpointMeasure c₀ c₁ : Measure ℝ)) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a ≤ c₀ ∧ b ≤ c₁ ∧ n = endpointMeasure a b := by
  let N := (n : Measure ℝ)
  have hs : ∀ᵐ x ∂N, x ∈ ({0} ∪ {1} : Set ℝ) :=
    ae_mono hn (endpoint_supported (by simp) (by simp) c₀ c₁)
  have hsplit : N = N.restrict {0} + N.restrict {1} := by
    calc
      N = N.restrict ({0} ∪ {1}) := (Measure.restrict_eq_self_of_ae_mem hs).symm
      _ = _ := Measure.restrict_union (by simp) (measurableSet_singleton _)
  let a := N.real {0}
  let b := N.real {1}
  refine ⟨a, b, measureReal_nonneg, measureReal_nonneg, ?_, ?_, ?_⟩
  · have h₀ := hn ({0} : Set ℝ)
    rw [endpoints_toMeasure] at h₀
    have h₀' : N {0} ≤ ENNReal.ofReal c₀ := by
      simpa [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply, smul_eq_mul] using h₀
    simpa [a, Measure.real, ENNReal.toReal_ofReal hc₀] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top h₀'
  · have h₁ := hn ({1} : Set ℝ)
    rw [endpoints_toMeasure] at h₁
    have h₁' : N {1} ≤ ENNReal.ofReal c₁ := by
      simpa [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply, smul_eq_mul] using h₁
    simpa [b, Measure.real, ENNReal.toReal_ofReal hc₁] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top h₁'
  · apply FiniteMeasure.toMeasure_injective
    rw [endpoints_toMeasure]
    change N = ENNReal.ofReal a • Measure.dirac 0 + ENNReal.ofReal b • Measure.dirac 1
    rw [show ENNReal.ofReal a = N {0} from ENNReal.ofReal_toReal (measure_ne_top _ _),
      show ENNReal.ofReal b = N {1} from ENNReal.ofReal_toReal (measure_ne_top _ _),
      ← Measure.restrict_singleton, ← Measure.restrict_singleton]
    exact hsplit

private theorem integral_atom (F : ℝ → ℝ) {m : ℝ} (hm : 0 ≤ m) (q : ℝ) :
    (∫ x, F x ∂(atom m q : Measure ℝ)) = m * F q := by
  change (∫ x, F x ∂(ENNReal.ofReal m • Measure.dirac q)) = _
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hm, smul_eq_mul]

private theorem integral_removal (F : ℝ → ℝ) {m q : ℝ} (hm : 0 ≤ m)
    (hq : q ∈ Icc (0 : ℝ) 1) :
    (∫ x, F x ∂(endpointMeasure (m * (1 - q)) (m * q) : Measure ℝ)) =
      m * ((1 - q) * F 0 + q * F 1) := by
  let p : unitInterval := ⟨q, hq⟩
  have hcoeff (z : unitInterval) :
      ENNReal.ofReal (z : ℝ) = (unitInterval.toNNReal z : ℝ≥0∞) := by
    rw [ENNReal.ofReal_eq_coe_nnreal z.property.1]
    congr 1
  have hBernoulli :
      (endpointMeasure (m * (1 - q)) (m * q) : Measure ℝ) =
        ENNReal.ofReal m • ProbabilityTheory.bernoulliMeasure 1 0 p := by
    rw [endpoints_toMeasure, ProbabilityTheory.bernoulliMeasure_def]
    change _ = ENNReal.ofReal m •
      ((unitInterval.toNNReal p : ℝ≥0∞) • Measure.dirac 1 +
        (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) • Measure.dirac 0)
    rw [smul_add, ← smul_assoc, ← smul_assoc, smul_eq_mul, smul_eq_mul,
      ENNReal.ofReal_mul hm, ENNReal.ofReal_mul hm, ← hcoeff, ← hcoeff]
    rw [unitInterval.coe_symm_eq]
    exact add_comm _ _
  rw [hBernoulli, integral_smul_measure, ProbabilityTheory.integral_bernoulliMeasure,
    ENNReal.toReal_ofReal hm]
  change m * (q * F 1 + (1 - q) * F 0) = _
  ring

private theorem mem_feasibleMeans {c₀ c₁ m q : ℝ} (hm : 0 < m) :
    q ∈ feasibleMeans c₀ c₁ m ↔ q ∈ Icc (0 : ℝ) 1 ∧ m * (1 - q) ≤ c₀ ∧ m * q ≤ c₁ := by
  simp only [feasibleMeans, mem_Icc, max_le_iff, le_min_iff]
  constructor
  · rintro ⟨⟨hq₀, hl⟩, hq₁, hu⟩
    have hleft := (le_div_iff₀ hm).mp (show 1 - q ≤ c₀ / m by linarith)
    exact ⟨⟨hq₀, hq₁⟩, by simpa [mul_comm] using hleft,
      by simpa [mul_comm] using (le_div_iff₀ hm).mp hu⟩
  · rintro ⟨⟨hq₀, hq₁⟩, hl, hu⟩
    have hleft := (le_div_iff₀ hm).mpr (show (1 - q) * m ≤ c₀ by simpa [mul_comm] using hl)
    exact ⟨⟨hq₀, by linarith⟩, hq₁, (le_div_iff₀ hm).mpr (by simpa [mul_comm] using hu)⟩

private theorem feasibleMeans_nonempty {c₀ c₁ m : ℝ} (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁)
    (hm : 0 < m) (hcap : m ≤ c₀ + c₁) : (feasibleMeans c₀ c₁ m).Nonempty := by
  apply nonempty_Icc.mpr
  apply max_le <;> apply le_min
  · norm_num
  · exact div_nonneg hc₁ hm.le
  · have := div_nonneg hc₀ hm.le
    linarith
  · apply (le_div_iff₀ hm).mpr
    have he : c₀ / m * m = c₀ := div_mul_cancel₀ _ hm.ne'
    rw [sub_mul, one_mul, he]
    linarith

/-- Every feasible mean at positive mass has a Dirac addition and endpoint removal
with that common mass, zero moment defect and the stated chord-gap payoff. -/
private theorem realizes_feasible_mean (F : ℝ → ℝ) {c₀ c₁ B m q : ℝ}
    (hm : 0 < m) (hmB : m ≤ B) (hq : q ∈ feasibleMeans c₀ c₁ m) :
    let p := atom m q
    let n := endpointMeasure (m * (1 - q)) (m * q)
    Feasible (Icc 0 1) (endpointMeasure c₀ c₁) (2 * B) p n ∧
      (p.mass : ℝ) = m ∧ (n.mass : ℝ) = m ∧
      momentDefect p n = 0 ∧ readoutDifference F p n = m * chordGap F q := by
  obtain ⟨hqK, hleft, hright⟩ := (mem_feasibleMeans hm).mp hq
  have hp := atom_mass hm.le q
  have hn : ((endpointMeasure (m * (1 - q)) (m * q)).mass : ℝ) = m := by
    rw [endpoint_mass (mul_nonneg hm.le (sub_nonneg.mpr hqK.2)) (mul_nonneg hm.le hqK.1)]
    ring
  refine ⟨⟨atom_supported hqK m, endpoint_le hleft hright,
    NNReal.eq (hp.trans hn.symm), ?_⟩, hp, hn, ?_, ?_⟩
  · rw [hp]
    linarith
  · unfold momentDefect
    rw [integral_atom _ hm.le, integral_removal _ hm.le hqK]
    simp
  · unfold readoutDifference chordGap
    rw [integral_atom _ hm.le, integral_removal _ hm.le hqK]
    ring

/-- At fixed positive mass, Jensen bounds the payoff by the gap at the common mean. -/
private theorem fixed_mass_upper {F : ℝ → ℝ} (hF : ContinuousOn F (Icc 0 1))
    (hConc : ConcaveOn ℝ (Icc 0 1) F) {c₀ c₁ B m : ℝ}
    (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) (hm : 0 < m) {p n : FiniteMeasure ℝ}
    (h : Feasible (Icc 0 1) (endpointMeasure c₀ c₁) (2 * B) p n)
    (hpMass : (p.mass : ℝ) = m) (hMoment : momentDefect p n = 0) :
    ∃ q ∈ feasibleMeans c₀ c₁ m,
      (⨍ x : ℝ, x ∂(p : Measure ℝ)) = q ∧
      readoutDifference F p n ≤ m * chordGap F q := by
  rcases h with ⟨hpK, hn, hEq, _⟩
  obtain ⟨a, b, ha, hb, hac, hbc, rfl⟩ := endpoint_of_le hc₀ hc₁ hn
  have hsum : a + b = m := by rw [← endpoint_mass ha hb, ← hEq, hpMass]
  let q := b / m
  have hright : m * q = b := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ hm.ne'
  have hleft : m * (1 - q) = a := by
    rw [mul_sub, mul_one, hright]
    linarith
  have hqK : q ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hb hm.le, (div_le_one hm).mpr (by linarith)⟩
  have hq := (mem_feasibleMeans hm).mpr ⟨hqK, hleft ▸ hac, hright ▸ hbc⟩
  have hN : endpointMeasure a b = endpointMeasure (m * (1 - q)) (m * q) := by
    rw [hleft, hright]
  have hnMoment : (∫ x : ℝ, x ∂(endpointMeasure a b : Measure ℝ)) = m * q := by
    rw [hN, integral_removal _ hm.le hqK]
    simp
  have hpMoment : (∫ x : ℝ, x ∂(p : Measure ℝ)) = m * q :=
    (sub_eq_zero.mp hMoment).trans hnMoment
  let : NeZero (p : Measure ℝ) := ⟨by
    intro hpZero
    apply hm.ne'
    rw [← hpMass, ← mass_real, hpZero, measureReal_zero_apply]⟩
  have integrable {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :=
    CostTransport.JointCappedMeasureCutoff.supported_integrable isCompact_Icc hf p hpK
  have hMean : (⨍ x : ℝ, x ∂(p : Measure ℝ)) = q := by
    rw [average_eq, smul_eq_mul, mass_real, hpMass, hpMoment,
      ← mul_assoc, inv_mul_cancel₀ hm.ne', one_mul]
  have hJensen := hConc.le_map_average (f := fun x : ℝ => x) hF isClosed_Icc hpK
    (integrable continuousOn_id) (integrable hF)
  change (⨍ x, F x ∂(p : Measure ℝ)) ≤ F (⨍ x : ℝ, x ∂(p : Measure ℝ)) at hJensen
  rw [hMean, average_eq, smul_eq_mul, mass_real, hpMass] at hJensen
  have hpUpper : (∫ x, F x ∂(p : Measure ℝ)) ≤ m * F q :=
    (div_le_iff₀ hm).mp (by simpa [div_eq_inv_mul, mul_comm] using hJensen)
      |>.trans_eq (mul_comm _ _)
  refine ⟨q, hq, hMean, ?_⟩
  unfold readoutDifference chordGap
  rw [hN, integral_removal _ hm.le hqK]
  linarith

private theorem mass_le_saturated {c₀ c₁ B : ℝ} (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁)
    {p n : FiniteMeasure ℝ}
    (h : Feasible (Icc 0 1) (endpointMeasure c₀ c₁) (2 * B) p n) :
    (p.mass : ℝ) ≤ min B (c₀ + c₁) := by
  refine le_min (by linarith [h.2.2.2]) ?_
  rw [h.2.2.1, ← endpoint_mass hc₀ hc₁, ← mass_real, ← mass_real]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (h.2.1 univ)

/-- A prescribed chord-gap maximizer determines an explicit attaining pair at the
saturated mass. Common padding bounds the payoff of every smaller feasible pair. -/
theorem exact_max_at_mean {F : ℝ → ℝ} (hF : ContinuousOn F (Icc 0 1))
    (hConc : ConcaveOn ℝ (Icc 0 1) F) {c₀ c₁ B q : ℝ}
    (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) (hm : 0 < min B (c₀ + c₁))
    (hq : q ∈ feasibleMeans c₀ c₁ (min B (c₀ + c₁)))
    (hMax : IsMaxOn (chordGap F) (feasibleMeans c₀ c₁ (min B (c₀ + c₁))) q) :
    let m := min B (c₀ + c₁)
    let p := atom m q
    let n := endpointMeasure (m * (1 - q)) (m * q)
    Feasible (Icc 0 1) (endpointMeasure c₀ c₁) (2 * B) p n ∧
      (p.mass : ℝ) = m ∧ (n.mass : ℝ) = m ∧
      momentDefect p n = 0 ∧ readoutDifference F p n = m * chordGap F q ∧
      IsGreatest (equalMomentValues F c₀ c₁ B) (m * chordGap F q) := by
  obtain ⟨hFeas, hpMass, hnMass, hFirst, hValue⟩ :=
    realizes_feasible_mean F hm (min_le_left _ _) hq
  refine ⟨hFeas, hpMass, hnMass, hFirst, hValue, ⟨⟨_, _, hFeas, hFirst, hValue⟩, ?_⟩⟩
  rintro v ⟨p, n, h, hMoment, rfl⟩
  have hK : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc
  have hC : ∀ᵐ x ∂(endpointMeasure c₀ c₁ : Measure ℝ), x ∈ Icc (0 : ℝ) 1 :=
    endpoint_supported (by norm_num) (by norm_num) c₀ c₁
  obtain ⟨r, _, hPad, hMass, _, hPadMoment, hPayoff⟩ :=
    exists_common_padding hK hF hC h (mass_le_saturated hc₀ hc₁ h)
      (min_le_left _ _) (endpoint_mass hc₀ hc₁ ▸ min_le_right B (c₀ + c₁))
  obtain ⟨t, ht, _, hUpper⟩ := fixed_mass_upper hF hConc hc₀ hc₁ hm hPad hMass
    (hPadMoment.trans hMoment)
  rw [hPayoff] at hUpper
  exact hUpper.trans (mul_le_mul_of_nonneg_left (isMaxOn_iff.mp hMax t ht) hm.le)

/-- The positive saturated-mass case. The scalar maximum is attained at a feasible
mean, and the explicit finite measures realize it. -/
theorem exists_exact_max {F : ℝ → ℝ} (hF : ContinuousOn F (Icc 0 1))
    (hConc : ConcaveOn ℝ (Icc 0 1) F) {c₀ c₁ B : ℝ}
    (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) (hm : 0 < min B (c₀ + c₁)) :
    let m := min B (c₀ + c₁)
    ∃ q ∈ feasibleMeans c₀ c₁ m,
      IsMaxOn (chordGap F) (feasibleMeans c₀ c₁ m) q ∧
      let p := atom m q
      let n := endpointMeasure (m * (1 - q)) (m * q)
      Feasible (Icc 0 1) (endpointMeasure c₀ c₁) (2 * B) p n ∧
      (p.mass : ℝ) = m ∧ (n.mass : ℝ) = m ∧
      momentDefect p n = 0 ∧ readoutDifference F p n = m * chordGap F q ∧
      IsGreatest (equalMomentValues F c₀ c₁ B) (m * chordGap F q) := by
  intro m
  have hGap : ContinuousOn (chordGap F) (Icc (0 : ℝ) 1) :=
    (hF.sub ((continuousOn_const.sub continuousOn_id).mul continuousOn_const)).sub
      (continuousOn_id.mul continuousOn_const)
  have hSubset : feasibleMeans c₀ c₁ m ⊆ Icc (0 : ℝ) 1 :=
    fun _ hq => ((mem_feasibleMeans hm).mp hq).1
  obtain ⟨q, hq, hMax⟩ := isCompact_Icc.exists_isMaxOn
    (feasibleMeans_nonempty hc₀ hc₁ hm (min_le_right _ _)) (hGap.mono hSubset)
  exact ⟨q, hq, hMax, exact_max_at_mean hF hConc hc₀ hc₁ hm hq hMax⟩

/-- At zero saturated mass the zero pair is feasible and every feasible pair is zero. -/
theorem exact_max_zero (F : ℝ → ℝ) {c₀ c₁ B : ℝ}
    (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) (hB : 0 ≤ B) (hm : min B (c₀ + c₁) = 0) :
    Feasible (Icc 0 1) (endpointMeasure c₀ c₁) (2 * B) 0 0 ∧
      momentDefect 0 0 = 0 ∧ readoutDifference F 0 0 = 0 ∧
      IsGreatest (equalMomentValues F c₀ c₁ B) 0 := by
  have hFeas : Feasible (Icc 0 1) (endpointMeasure c₀ c₁) (2 * B) 0 0 := by
    refine ⟨by simp [FiniteMeasure.toMeasure_zero], by exact bot_le, rfl, ?_⟩
    simp only [FiniteMeasure.zero_mass, NNReal.coe_zero]
    linarith
  have hFirst : momentDefect 0 0 = 0 := sub_self _
  have hPayoff : readoutDifference F 0 0 = 0 := sub_self _
  refine ⟨hFeas, hFirst, hPayoff, ⟨⟨0, 0, hFeas, hFirst, hPayoff⟩, ?_⟩⟩
  rintro v ⟨p, n, h, _, rfl⟩
  have hMass : (p.mass : ℝ) ≤ 0 := (mass_le_saturated hc₀ hc₁ h).trans_eq hm
  have hp0 : p.mass = 0 := NNReal.eq (le_antisymm hMass p.mass.coe_nonneg)
  have hn0 : n.mass = 0 := h.2.2.1.symm.trans hp0
  rw [(FiniteMeasure.mass_zero_iff p).mp hp0, (FiniteMeasure.mass_zero_iff n).mp hn0, hPayoff]

end CostTransport.JointCappedTwoAtom
