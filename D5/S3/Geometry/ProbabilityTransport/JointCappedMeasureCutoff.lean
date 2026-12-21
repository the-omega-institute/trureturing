/- GID: D5/S3/Geometry/ProbabilityTransport/JointCappedMeasureCutoff
   generality: I
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/JointCappedMeasureCutoff
   mirror-E: none(waiver:noncomputational-measure-optimization)
   anchors: []
   utility: none
   digest: A weighted cutoff attains the fixed-slope cost of a compact capped measure pair. -/

import D5.S3.Geometry.ProbabilityTransport.JointCappedCompactDual
import D5.S3.Geometry.ProbabilityTransport.OneSidedSurvivalCorrection
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

open MeasureTheory Set
open scoped ENNReal NNReal

set_option autoImplicit false

namespace CostTransport.JointCappedMeasureCutoff

private theorem exists_partial_restrict {α : Type*} [MeasurableSpace α]
    (C : Measure α) [IsFiniteMeasure C] {s t : Set α}
    (ht : MeasurableSet t) (hst : Disjoint s t) {m : ℝ}
    (lower : C.real s ≤ m) (upper : m ≤ C.real s + C.real t) :
    ∃ θ : ℝ≥0∞, θ ≤ 1 ∧ C.restrict s + θ • C.restrict t ≤ C ∧
      (C.restrict s + θ • C.restrict t).real univ = m := by
  let remainder := m - C.real s
  have remainder_nonneg : 0 ≤ remainder := sub_nonneg.mpr lower
  have remainder_le : remainder ≤ C.real t := by
    dsimp [remainder]
    linarith
  let fraction := remainder / C.real t
  have fraction_nonneg : 0 ≤ fraction := div_nonneg remainder_nonneg measureReal_nonneg
  have fraction_le : fraction ≤ 1 := by
    dsimp [fraction]
    exact div_le_one_of_le₀ remainder_le measureReal_nonneg
  have fraction_mass : fraction * C.real t = remainder := by
    by_cases atom_zero : C.real t = 0
    · rw [atom_zero, mul_zero]
      exact (le_antisymm (remainder_le.trans_eq atom_zero) remainder_nonneg).symm
    · exact div_mul_cancel₀ remainder atom_zero
  let θ := ENNReal.ofReal fraction
  have θ_le : θ ≤ 1 := by
    simpa [θ] using ENNReal.ofReal_le_ofReal fraction_le
  have partial_le : θ • C.restrict t ≤ C.restrict t := by
    refine Measure.le_iff'.2 ?_
    intro u
    rw [Measure.smul_apply, smul_eq_mul]
    calc
      θ * C.restrict t u ≤ 1 * C.restrict t u := by gcongr
      _ = C.restrict t u := one_mul _
  refine ⟨θ, θ_le, ?_, ?_⟩
  · calc
      C.restrict s + θ • C.restrict t ≤ C.restrict s + C.restrict t := add_le_add_right partial_le _
      _ = C.restrict (s ∪ t) := (Measure.restrict_union hst ht).symm
      _ ≤ C := Measure.restrict_le_self
  · have hfinite : (θ • C.restrict t) univ ≠ ∞ :=
      ne_top_of_le_ne_top (measure_ne_top (C.restrict t) univ) (partial_le univ)
    rw [measureReal_add_apply (h₂ := hfinite), measureReal_ennreal_smul_apply,
      measureReal_restrict_apply_univ, measureReal_restrict_apply_univ]
    rw [show θ.toReal = fraction from ENNReal.toReal_ofReal fraction_nonneg, fraction_mass]
    dsimp [remainder]
    ring

private theorem cutoff_upper {X : Type*} [MeasurableSpace X] (C N : Measure X)
    [IsFiniteMeasure C] (N_le : N ≤ C) (d : X → ℝ) (d_int : Integrable d C)
    {B τ : ℝ} (τ_nonneg : 0 ≤ τ) (mass_le : N.real univ ≤ B) :
    (∫ x, d x ∂N) ≤ B * τ + ∫ x, max (d x - τ) 0 ∂C := by
  let : IsFiniteMeasure N := isFiniteMeasure_of_le C N_le
  let hinge := fun x => max (d x - τ) 0
  have hinge_int : Integrable hinge C := (d_int.sub (integrable_const τ)).sup (integrable_const 0)
  have compare : (∫ x, d x ∂N) ≤ (∫ x, τ + hinge x ∂N) := by
    apply integral_mono (d_int.mono_measure N_le)
      ((integrable_const τ).add (hinge_int.mono_measure N_le))
    intro x
    have bound : d x - τ ≤ hinge x := le_max_left _ _
    change d x ≤ τ + hinge x
    linarith
  rw [integral_add (integrable_const τ) (hinge_int.mono_measure N_le), integral_const, smul_eq_mul] at compare
  have hinge_le : (∫ x, hinge x ∂N) ≤ ∫ x, hinge x ∂C :=
    integral_mono_measure N_le (Filter.Eventually.of_forall (fun x => le_max_right _ _)) hinge_int
  have budget_le : N.real univ * τ ≤ B * τ := mul_le_mul_of_nonneg_right mass_le τ_nonneg
  change (∫ x, d x ∂N) ≤ B * τ + ∫ x, hinge x ∂C
  linarith

private theorem cutoff_certificate {X : Type*} [MeasurableSpace X]
    (C : Measure X) [IsFiniteMeasure C] (d : X → ℝ) (d_meas : Measurable d)
    (d_int : Integrable d C) {B τ : ℝ} (τ_nonneg : 0 ≤ τ)
    (tail_le : C.real {x | τ < d x} ≤ B) (fill_le : τ = 0 ∨ B ≤ C.real {x | τ ≤ d x}) :
    IsGreatest {v | ∃ N : Measure X, N ≤ C ∧ N.real univ ≤ B ∧ (∫ x, d x ∂N) = v}
      (B * τ + ∫ x, max (d x - τ) 0 ∂C) := by
  let s := d ⁻¹' Ioi τ
  let t := d ⁻¹' {τ}
  have hs : MeasurableSet s := d_meas measurableSet_Ioi
  have ht : MeasurableSet t := d_meas (measurableSet_singleton τ)
  have hst : Disjoint s t := disjoint_left.mpr (fun x hx hy => (ne_of_gt hx) hy)
  have hclosed : s ∪ t = {x | τ ≤ d x} := by
    ext x
    simp only [s, t, mem_union, mem_preimage, mem_Ioi, mem_singleton_iff, mem_ofPred_eq]
    exact ⟨fun h => h.elim le_of_lt (fun h => h.ge), fun h => h.lt_or_eq.imp_right Eq.symm⟩
  let m := if τ = 0 then C.real s else B
  have lower : C.real s ≤ m := by
    by_cases hz : τ = 0 <;> simp [m, hz, show C.real s ≤ B from tail_le]
  have mass_le : m ≤ B := by
    by_cases hz : τ = 0 <;> simp [m, hz, show C.real s ≤ B from tail_le]
  have upper : m ≤ C.real s + C.real t := by
    by_cases hz : τ = 0
    · simp [m, hz]
    · rw [show m = B by simp [m, hz]]
      have sum_eq := measureReal_add_apply
        (μ₁ := C.restrict s) (μ₂ := C.restrict t) (s := univ)
      rw [← Measure.restrict_union hst ht, measureReal_restrict_apply_univ, hclosed,
        measureReal_restrict_apply_univ, measureReal_restrict_apply_univ] at sum_eq
      exact (fill_le.resolve_left hz).trans_eq sum_eq
  obtain ⟨θ, _, N_le, mass_eq⟩ := exists_partial_restrict C ht hst lower upper
  let N := C.restrict s + θ • C.restrict t
  have N_le' : N ≤ C := N_le
  let : IsFiniteMeasure N := isFiniteMeasure_of_le C N_le'
  let hinge := fun x => max (d x - τ) 0
  have hinge_int : Integrable hinge C := (d_int.sub (integrable_const τ)).sup (integrable_const 0)
  have s_eq : ∀ᵐ x ∂C.restrict s, d x = τ + hinge x := by
    filter_upwards [ae_restrict_mem (μ := C) hs] with x hx
    change τ < d x at hx
    simp [hinge, max_eq_left (sub_nonneg.mpr hx.le)]
  have t_eq : ∀ᵐ x ∂C.restrict t, d x = τ := ae_restrict_mem (μ := C) ht
  have t_hinge : ∀ᵐ x ∂C.restrict t, hinge x = 0 := t_eq.mono (fun x hx => by simp [hinge, hx])
  have on_N : ∀ᵐ x ∂N, d x = τ + hinge x := by
    rw [show N = C.restrict s + θ • C.restrict t from rfl, ae_add_measure_iff]
    exact ⟨s_eq, Measure.ae_smul_measure (t_eq.mono (fun x hx => by simp [hinge, hx])) θ⟩
  have off_s : (∫ x in sᶜ, hinge x ∂C) = 0 := by
    have eq_zero : ∀ᵐ x ∂C.restrict sᶜ, hinge x = 0 := by
      filter_upwards [ae_restrict_mem (μ := C) hs.compl] with x hx
      change ¬ τ < d x at hx
      simp [hinge, max_eq_right (sub_nonpos.mpr (le_of_not_gt hx))]
    simpa using integral_congr_ae eq_zero
  have on_s : (∫ x in s, hinge x ∂C) = ∫ x, hinge x ∂C := by
    simpa only [off_s, add_zero] using integral_add_compl hs hinge_int
  have on_t : (∫ x, hinge x ∂(θ • C.restrict t)) = 0 := by
    simpa using integral_congr_ae (Measure.ae_smul_measure t_hinge θ)
  have split : (∫ x, hinge x ∂N) = ∫ x, hinge x ∂C := by
    have h_s : Integrable hinge (C.restrict s) := hinge_int.mono_measure Measure.restrict_le_self
    have h_t : Integrable hinge (θ • C.restrict t) := by
      exact (integrable_congr (Measure.ae_smul_measure t_hinge θ)).2
        (integrable_zero _ _ _)
    change (∫ x, hinge x ∂(C.restrict s + θ • C.restrict t)) = _
    rw [integral_add_measure h_s h_t, on_s, on_t, add_zero]
  have payoff : (∫ x, d x ∂N) = B * τ + ∫ x, hinge x ∂C := by
    rw [integral_congr_ae on_N, integral_add (integrable_const τ) (hinge_int.mono_measure N_le'),
      integral_const, smul_eq_mul, split, show N.real univ = m from mass_eq]
    by_cases hz : τ = 0 <;> simp [m, hz]
  refine ⟨⟨N, N_le', (show N.real univ = m from mass_eq).trans_le mass_le, payoff⟩, ?_⟩
  rintro y ⟨Q, hQ, hm, rfl⟩
  exact cutoff_upper C Q hQ d d_int τ_nonneg hm

private theorem cutoff_exists {X : Type*} [MeasurableSpace X]
    (C : Measure X) [IsFiniteMeasure C] (d : X → ℝ) (d_meas : Measurable d)
    {D B : ℝ} (D_nonneg : 0 ≤ D) (B_nonneg : 0 ≤ B)
    (d_bounds : ∀ᵐ x ∂C, d x ∈ Icc 0 D) :
    ∃ τ ∈ Icc 0 D, C.real {x | τ < d x} ≤ B ∧
      (τ = 0 ∨ B ≤ C.real {x | τ ≤ d x}) := by
  by_cases big_budget : C.real univ ≤ B
  · exact ⟨0, ⟨le_rfl, D_nonneg⟩,
      (measureReal_mono (subset_univ _)).trans big_budget, Or.inl rfl⟩
  rcases B_nonneg.eq_or_lt with zero_budget | positive_budget
  · have tail_zero : C {x | D < d x} = 0 := by
      have bounded : ∀ᵐ x ∂C, d x ≤ D := d_bounds.mono (fun _ hx => hx.2)
      simpa only [not_le] using ae_iff.mp bounded
    refine ⟨D, ⟨D_nonneg, le_rfl⟩, ?_, Or.inr ?_⟩
    · rw [Measure.real_def, tail_zero, ENNReal.toReal_zero, ← zero_budget]
    · simp [← zero_budget]
  let μ := C.map d
  have m_pos : 0 < C.real univ := positive_budget.trans (lt_of_not_ge big_budget)
  have m0 : C univ ≠ 0 := fun h => m_pos.ne' (by simp [Measure.real_def, h])
  have mfin : C univ ≠ ∞ := measure_ne_top C univ
  have m_eq : μ univ = C univ := Measure.map_apply d_meas MeasurableSet.univ
  let ν := (C univ)⁻¹ • μ
  let : IsProbabilityMeasure ν := ⟨by
    change (C univ)⁻¹ * μ univ = 1
    rw [m_eq, ENNReal.inv_mul_cancel m0 mfin]⟩
  let p := B / C.real univ
  have p_pos : 0 < p := div_pos positive_budget m_pos
  have p_lt : p < 1 := (div_lt_one m_pos).mpr (lt_of_not_ge big_budget)
  have ν_bounds : ∀ᵐ x ∂ν, x ∈ Icc 0 D := by
    apply Measure.ae_smul_measure _ _
    exact (ae_map_iff d_meas.aemeasurable measurableSet_Icc).2 d_bounds
  let τ := ν.quantile (1 - p)
  have τ_mem : τ ∈ Icc 0 D := CostTransport.ReciprocalMomentCorrection.quantile_mem
    ν_bounds (show 1 - p ∈ Ioo 0 1 from ⟨sub_pos.mpr p_lt, by linarith⟩)
  have tails := CostTransport.OneSidedSurvivalCorrection.quantile_tail_bounds ν p_pos p_lt
  change ν.real (Ioi τ) ≤ p ∧ p ≤ ν.real (Ici τ) at tails
  have tail_eq (E : Set ℝ) (hE : MeasurableSet E) :
      ν.real E = C.real (d ⁻¹' E) / C.real univ := by
    change ((C univ)⁻¹ • C.map d).real E = _
    rw [measureReal_ennreal_smul_apply, map_measureReal_apply d_meas hE, ENNReal.toReal_inv]
    simp [Measure.real_def, div_eq_mul_inv, mul_comm]
  rw [tail_eq _ measurableSet_Ioi, tail_eq _ measurableSet_Ici] at tails
  refine ⟨τ, τ_mem, ?_, Or.inr ?_⟩
  · exact (div_le_div_iff_of_pos_right m_pos).mp tails.1
  · exact (div_le_div_iff_of_pos_right m_pos).mp tails.2

open CostTransport.JointCappedCompactDual

private theorem supported_integrable {K : Set ℝ} (hK : IsCompact K) {f : ℝ → ℝ}
    (hf : ContinuousOn f K) (μ : FiniteMeasure ℝ) (supp : ∀ᵐ t ∂(μ : Measure ℝ), t ∈ K) :
    Integrable f (μ : Measure ℝ) := by
  have hi := hf.integrableOn_compact (μ := (μ : Measure ℝ)) hK
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem supp] at hi

/-- A cutoff for the deficit of the slope-corrected readout yields the largest feasible
corrected payoff. Its cost minimizes the scalar bound over nonnegative cutoffs. -/
theorem exists_fixed_slope_cutoff {K : Set ℝ} (hK : IsCompact K) (hne : K.Nonempty)
    (F : ℝ → ℝ) (hF : ContinuousOn F K) (C : FiniteMeasure ℝ)
    (suppC : ∀ᵐ t ∂(C : Measure ℝ), t ∈ K) (rho : ℝ) (hRho : 0 ≤ rho) (b : ℝ) :
    let G := fun t : ℝ => F t - b * t
    ∃ top ∈ K, IsMaxOn G K top ∧
      ∃ τ, 0 ≤ τ ∧
        (C : Measure ℝ).real {t | τ < G top - G t} ≤ rho / 2 ∧
        (τ = 0 ∨ rho / 2 ≤ (C : Measure ℝ).real {t | τ ≤ G top - G t}) ∧
        IsGreatest {v | ∃ p n : FiniteMeasure ℝ, Feasible K C rho p n ∧
          readoutDifference F p n - b * momentDefect p n = v}
          ((rho / 2) * τ + ∫ t, max (G top - G t - τ) 0 ∂(C : Measure ℝ)) ∧
        ∀ σ, 0 ≤ σ →
          (rho / 2) * τ + (∫ t, max (G top - G t - τ) 0 ∂(C : Measure ℝ)) ≤
            (rho / 2) * σ + ∫ t, max (G top - G t - σ) 0 ∂(C : Measure ℝ) := by
  classical
  let G := fun t : ℝ => F t - b * t
  have hG : ContinuousOn G K := hF.sub (continuousOn_const.mul continuous_id.continuousOn)
  obtain ⟨top, topK, top_max⟩ := hK.exists_isMaxOn hne hG
  obtain ⟨bottom, bottomK, bottom_min⟩ := hK.exists_isMinOn hne hG
  let d₀ := fun t => G top - G t
  let d := K.piecewise d₀ (fun _ => 0)
  let D := d₀ bottom
  let B := rho / 2
  have hd₀ : ContinuousOn d₀ K := continuousOn_const.sub hG
  have d_meas : Measurable d := hd₀.measurable_piecewise continuousOn_const hK.measurableSet
  have d_eq : EqOn d d₀ K := fun t ht => by simp [d, ht]
  have d_bounds : ∀ᵐ t ∂(C : Measure ℝ), d t ∈ Icc 0 D := by
    filter_upwards [suppC] with t ht
    rw [d_eq ht]
    exact ⟨sub_nonneg.mpr (top_max ht), sub_le_sub_left (bottom_min ht) _⟩
  have D_nonneg : 0 ≤ D := sub_nonneg.mpr (top_max bottomK)
  have d_int : Integrable d (C : Measure ℝ) :=
    (supported_integrable hK hd₀ C suppC).congr (suppC.mono (fun t ht => (d_eq ht).symm))
  obtain ⟨τ, τ_mem, tail_le, fill_le⟩ :=
    cutoff_exists (C : Measure ℝ) d d_meas D_nonneg (show 0 ≤ B by positivity) d_bounds
  let cost := fun σ => B * σ + ∫ t, max (d t - σ) 0 ∂(C : Measure ℝ)
  have cost_eq (σ : ℝ) : cost σ =
      (rho / 2) * σ + ∫ t, max (G top - G t - σ) 0 ∂(C : Measure ℝ) := by
    dsimp [cost, B]
    congr 1
    exact integral_congr_ae (suppC.mono (fun t ht => by dsimp; rw [d_eq ht]))
  have d_max := cutoff_certificate (C : Measure ℝ) d d_meas d_int τ_mem.1 tail_le fill_le
  change IsGreatest {v | ∃ N : Measure ℝ, N ≤ (C : Measure ℝ) ∧ N.real univ ≤ B ∧
    (∫ t, d t ∂N) = v} (cost τ) at d_max
  obtain ⟨N, N_le, N_mass, N_integral⟩ := d_max.1
  have all_cost (σ : ℝ) (σ_nonneg : 0 ≤ σ) : cost τ ≤ cost σ := by
    rw [← N_integral]
    exact cutoff_upper (C : Measure ℝ) N N_le d d_int σ_nonneg N_mass
  have tail_eq : (C : Measure ℝ).real {t | τ < d t} =
      (C : Measure ℝ).real {t | τ < G top - G t} := by
    apply measureReal_congr
    filter_upwards [suppC] with t ht
    exact congrArg (fun v : ℝ => τ < v) (d_eq ht)
  have fill_eq : (C : Measure ℝ).real {t | τ ≤ d t} =
      (C : Measure ℝ).real {t | τ ≤ G top - G t} := by
    apply measureReal_congr
    filter_upwards [suppC] with t ht
    exact congrArg (fun v : ℝ => τ ≤ v) (d_eq ht)
  refine ⟨top, topK, top_max, τ, τ_mem.1, tail_eq ▸ tail_le, ?_, ?_, ?_⟩
  · rw [← fill_eq]
    exact fill_le
  · rw [← cost_eq]
    let n : FiniteMeasure ℝ := ⟨N, isFiniteMeasure_of_le C N_le⟩
    let p : FiniteMeasure ℝ := ⟨N univ • Measure.dirac top, by
      refine ⟨?_⟩
      rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (mem_univ top), mul_one]
      exact (N_le univ).trans_lt (measure_lt_top (C : Measure ℝ) univ)⟩
    have p_supp : ∀ᵐ t ∂(p : Measure ℝ), t ∈ K := by
      apply Measure.ae_smul_measure _ _
      simpa [ae_dirac_eq] using topK
    have p_univ : (p : Measure ℝ) univ = N univ := by
      change (N univ • Measure.dirac top) univ = N univ
      rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (mem_univ top), mul_one]
    have p_mass : p.mass = n.mass := by
      apply ENNReal.coe_injective
      rw [FiniteMeasure.ennreal_mass, FiniteMeasure.ennreal_mass, p_univ]
      rfl
    have p_bound : (p.mass : ℝ) ≤ B := by
      change (p : Measure ℝ).real univ ≤ B
      rwa [Measure.real_def, p_univ]
    have p_integral : (∫ t, G t ∂(p : Measure ℝ)) = N.real univ * G top := by
      change (∫ t, G t ∂(N univ • Measure.dirac top)) = _
      rw [integral_smul_measure, integral_dirac, smul_eq_mul, Measure.real_def]
    have integral_G (μ : FiniteMeasure ℝ) (hμ : ∀ᵐ t ∂(μ : Measure ℝ), t ∈ K) :
        (∫ t, G t ∂(μ : Measure ℝ)) =
          (∫ t, F t ∂(μ : Measure ℝ)) - b * (∫ t, t ∂(μ : Measure ℝ)) := by
      have iF := supported_integrable hK hF μ hμ
      have it : Integrable (fun t : ℝ => t) (μ : Measure ℝ) :=
        supported_integrable hK continuous_id.continuousOn μ hμ
      exact (integral_sub iF (it.const_mul b)).trans (by rw [integral_const_mul])
    have reduce (p n : FiniteMeasure ℝ) (hp : ∀ᵐ t ∂(p : Measure ℝ), t ∈ K)
        (hn : ∀ᵐ t ∂(n : Measure ℝ), t ∈ K) :
        readoutDifference F p n - b * momentDefect p n =
          (∫ t, G t ∂(p : Measure ℝ)) - ∫ t, G t ∂(n : Measure ℝ) := by
      rw [integral_G p hp, integral_G n hn]
      unfold readoutDifference momentDefect
      ring
    have deficit (μ : FiniteMeasure ℝ) (hμ : ∀ᵐ t ∂(μ : Measure ℝ), t ∈ K) :
        (∫ t, d t ∂(μ : Measure ℝ)) =
          (μ : Measure ℝ).real univ * G top - ∫ t, G t ∂(μ : Measure ℝ) := by
      rw [integral_congr_ae (hμ.mono (fun t ht => d_eq ht))]
      exact (integral_sub (integrable_const _) (supported_integrable hK hG μ hμ)).trans
        (by rw [integral_const, smul_eq_mul])
    have compare (p n : FiniteMeasure ℝ) (hpair : Feasible K C rho p n) :
        readoutDifference F p n - b * momentDefect p n ≤
          ∫ t, d t ∂(n : Measure ℝ) := by
      rcases hpair with ⟨hp, hn, hm, _⟩
      have hnK : ∀ᵐ t ∂(n : Measure ℝ), t ∈ K := ae_mono hn suppC
      have mass_eq : (p : Measure ℝ).real univ = (n : Measure ℝ).real univ :=
        congrArg (fun m : ℝ≥0 => (m : ℝ)) hm
      have add_le : (∫ t, G t ∂(p : Measure ℝ)) ≤ (n : Measure ℝ).real univ * G top := by
        rw [← mass_eq, ← smul_eq_mul, ← integral_const]
        exact integral_mono_ae (supported_integrable hK hG p hp) (integrable_const _)
          (hp.mono (fun _ ht => top_max ht))
      rw [reduce p n hp hnK, deficit n hnK]
      linarith
    refine ⟨?_, ?_⟩
    · refine ⟨p, n, ⟨p_supp, N_le, p_mass, p_bound⟩, ?_⟩
      have hnK : ∀ᵐ t ∂(n : Measure ℝ), t ∈ K := ae_mono N_le suppC
      rw [reduce p n p_supp hnK, p_integral, ← N_integral]
      change _ = ∫ t, d t ∂(n : Measure ℝ)
      rw [deficit n hnK]
      rfl
    · rintro v ⟨p, n, hp, rfl⟩
      refine (compare p n hp).trans (d_max.2 ⟨n, hp.2.1, ?_, rfl⟩)
      change (n.mass : ℝ) ≤ B
      rw [← hp.2.2.1]
      exact hp.2.2.2
  · intro σ σ_nonneg
    rw [← cost_eq τ, ← cost_eq σ]
    exact all_cost σ σ_nonneg

end CostTransport.JointCappedMeasureCutoff
