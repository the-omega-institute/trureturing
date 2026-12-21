/- GID: D5/S3/Geometry/ProbabilityTransport/JointCappedCutoffLoss
   generality: I
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/JointCappedCutoffLoss
   mirror-E: none(waiver:noncomputational-measure-optimization)
   anchors: []
   utility: none
   digest: Exact cutoff loss and quantitative violations for compact finite-measure pairs. -/

import D5.S3.Geometry.ProbabilityTransport.JointCappedMeasureCutoff
import Mathlib.MeasureTheory.Measure.Sub

open MeasureTheory Set
open CostTransport.JointCappedCompactDual
open CostTransport.JointCappedMeasureCutoff

set_option autoImplicit false

namespace CostTransport.JointCappedCutoffLoss

private theorem residual_continuous {K : Set ℝ} {F : ℝ → ℝ}
    (hF : ContinuousOn F K) (b : ℝ) :
    ContinuousOn (fun t : ℝ => F t - b * t) K :=
  hF.sub (continuousOn_const.mul continuous_id.continuousOn)

/-- The cutoff certificate minus a feasible corrected payoff is the sum of the addition
deficit, priced budget slack, removal below the cutoff and unused capacity above it. -/
theorem fixed_slope_loss_identity {K : Set ℝ} (hK : IsCompact K)
    (F : ℝ → ℝ) (hF : ContinuousOn F K) (C : FiniteMeasure ℝ)
    (suppC : ∀ᵐ t ∂(C : Measure ℝ), t ∈ K) (rho b top τ : ℝ)
    (p n : FiniteMeasure ℝ) (hpair : Feasible K C rho p n) :
    let G := fun t : ℝ => F t - b * t
    let d := fun t : ℝ => G top - G t
    let u := (p.mass : ℝ)
    let S := (C : Measure ℝ) - (n : Measure ℝ)
    ((rho / 2) * τ + (∫ t, max (d t - τ) 0 ∂(C : Measure ℝ))) -
        (readoutDifference F p n - b * momentDefect p n) =
      (∫ t, d t ∂(p : Measure ℝ)) + τ * (rho / 2 - u) +
        (∫ t, max (τ - d t) 0 ∂(n : Measure ℝ)) +
        ∫ t, max (d t - τ) 0 ∂S := by
  dsimp only
  let G := fun t : ℝ => F t - b * t
  let d := fun t : ℝ => G top - G t
  let S := (C : Measure ℝ) - (n : Measure ℝ)
  change ((rho / 2) * τ + (∫ t, max (d t - τ) 0 ∂(C : Measure ℝ))) -
      (readoutDifference F p n - b * momentDefect p n) =
    (∫ t, d t ∂(p : Measure ℝ)) + τ * (rho / 2 - (p.mass : ℝ)) +
      (∫ t, max (τ - d t) 0 ∂(n : Measure ℝ)) +
      ∫ t, max (d t - τ) 0 ∂S
  rcases hpair with ⟨hp, hn, hm, _⟩
  have hnK : ∀ᵐ t ∂(n : Measure ℝ), t ∈ K := ae_mono hn suppC
  have hG : ContinuousOn G K := residual_continuous hF b
  have hd : ContinuousOn d K := continuousOn_const.sub hG
  have integral_G (μ : FiniteMeasure ℝ) (hμ : ∀ᵐ t ∂(μ : Measure ℝ), t ∈ K) :
      (∫ t, G t ∂(μ : Measure ℝ)) =
        (∫ t, F t ∂(μ : Measure ℝ)) - b * (∫ t, t ∂(μ : Measure ℝ)) := by
    have iF := supported_integrable hK hF μ hμ
    have it : Integrable (fun t : ℝ => t) (μ : Measure ℝ) :=
      supported_integrable hK continuous_id.continuousOn μ hμ
    exact (integral_sub iF (it.const_mul b)).trans (by rw [integral_const_mul])
  have integral_d (μ : FiniteMeasure ℝ) (hμ : ∀ᵐ t ∂(μ : Measure ℝ), t ∈ K) :
      (∫ t, d t ∂(μ : Measure ℝ)) =
        (μ.mass : ℝ) * G top - ∫ t, G t ∂(μ : Measure ℝ) := by
    exact (integral_sub (integrable_const _) (supported_integrable hK hG μ hμ)).trans
      (by rw [integral_const, smul_eq_mul]; rfl)
  have payoff : readoutDifference F p n - b * momentDefect p n =
      (∫ t, d t ∂(n : Measure ℝ)) - ∫ t, d t ∂(p : Measure ℝ) := by
    rw [integral_d n hnK, integral_d p hp, hm, integral_G n hnK, integral_G p hp]
    unfold readoutDifference momentDefect
    ring
  have positiveC : Integrable (fun t => max (d t - τ) 0) (C : Measure ℝ) :=
    ((supported_integrable hK hd C suppC).sub (integrable_const τ)).sup (integrable_const 0)
  have positiveN := positiveC.mono_measure hn
  have positiveS := positiveC.mono_measure (show S ≤ (C : Measure ℝ) from Measure.sub_le)
  have negativeN : Integrable (fun t => max (τ - d t) 0) (n : Measure ℝ) :=
    ((integrable_const τ).sub (supported_integrable hK hd n hnK)).sup (integrable_const 0)
  have cap_split : (∫ t, max (d t - τ) 0 ∂(C : Measure ℝ)) =
      (∫ t, max (d t - τ) 0 ∂S) + ∫ t, max (d t - τ) 0 ∂(n : Measure ℝ) :=
    calc
      (∫ t, max (d t - τ) 0 ∂(C : Measure ℝ)) =
          (∫ t, max (d t - τ) 0 ∂(S + (n : Measure ℝ))) :=
        congrArg (fun μ : Measure ℝ => ∫ t, max (d t - τ) 0 ∂μ)
          (Measure.sub_add_cancel_of_le hn).symm
      _ = _ := integral_add_measure positiveS positiveN
  have removal : (∫ t, d t ∂(n : Measure ℝ)) =
      (n.mass : ℝ) * τ + (∫ t, max (d t - τ) 0 ∂(n : Measure ℝ)) -
        ∫ t, max (τ - d t) 0 ∂(n : Measure ℝ) := by
    have pointwise (t : ℝ) : d t = τ + max (d t - τ) 0 - max (τ - d t) 0 := by
      rcases le_total τ (d t) with ht | ht
      · rw [max_eq_left (sub_nonneg.mpr ht), max_eq_right (sub_nonpos.mpr ht)]
        ring
      · rw [max_eq_right (sub_nonpos.mpr ht), max_eq_left (sub_nonneg.mpr ht)]
        ring
    calc
      (∫ t, d t ∂(n : Measure ℝ)) =
          ∫ t, (τ + max (d t - τ) 0 - max (τ - d t) 0) ∂(n : Measure ℝ) :=
        integral_congr_ae (Filter.Eventually.of_forall pointwise)
      _ = _ := by
        have sum_int : Integrable (fun t => τ + max (d t - τ) 0) (n : Measure ℝ) :=
          (integrable_const τ).add positiveN
        rw [integral_sub sum_int negativeN,
          integral_add (integrable_const τ) positiveN, integral_const, smul_eq_mul]
        rfl
  rw [payoff, removal, cap_split, ← hm]
  ring


private theorem loss_term_facts {K : Set ℝ} (hK : IsCompact K)
    (F : ℝ → ℝ) (hF : ContinuousOn F K) (C : FiniteMeasure ℝ)
    (suppC : ∀ᵐ t ∂(C : Measure ℝ), t ∈ K) (rho b top τ : ℝ)
    (htop : IsMaxOn (fun t : ℝ => F t - b * t) K top)
    (p n : FiniteMeasure ℝ) (hpair : Feasible K C rho p n) :
    let d := fun t : ℝ => (F top - b * top) - (F t - b * t)
    let S := (C : Measure ℝ) - (n : Measure ℝ)
    Integrable d (p : Measure ℝ) ∧ (∀ᵐ t ∂(p : Measure ℝ), 0 ≤ d t) ∧
      Integrable (fun t => max (τ - d t) 0) (n : Measure ℝ) ∧
      Integrable (fun t => max (d t - τ) 0) S := by
  let d := fun t : ℝ => (F top - b * top) - (F t - b * t)
  have hd : ContinuousOn d K := continuousOn_const.sub (residual_continuous hF b)
  have ip := supported_integrable hK hd p hpair.1
  have iC := supported_integrable hK hd C suppC
  have inn := iC.mono_measure hpair.2.1
  have iS := iC.mono_measure
    (show (C : Measure ℝ) - (n : Measure ℝ) ≤ (C : Measure ℝ) from Measure.sub_le)
  exact ⟨ip, hpair.1.mono (fun t ht => sub_nonneg.mpr (htop ht)),
    ((integrable_const τ).sub inn).sup (integrable_const 0),
    (iS.sub (integrable_const τ)).sup (integrable_const 0)⟩

private theorem integral_hinge_eq_zero {μ : Measure ℝ} {f : ℝ → ℝ}
    (hf : Integrable (fun t => max (f t) 0) μ) :
    (∫ t, max (f t) 0 ∂μ) = 0 ↔ μ {t | 0 < f t} = 0 := by
  rw [integral_eq_zero_iff_of_nonneg (fun t => le_max_right (f t) 0) hf]
  have contact : (∀ᵐ t ∂μ, f t ≤ 0) ↔ μ {t | 0 < f t} = 0 := by
    rw [ae_iff]
    simp only [not_le]
  refine Iff.trans ⟨?_, ?_⟩ contact
  · intro h
    exact h.mono (fun t ht => (le_max_left (f t) 0).trans_eq ht)
  · intro h
    exact h.mono (fun _ ht => max_eq_right ht)

/-- A feasible pair attains the cutoff certificate exactly when each of its four
nonnegative losses vanishes. -/
theorem fixed_slope_eq_cutoff_cost_iff {K : Set ℝ} (hK : IsCompact K)
    (F : ℝ → ℝ) (hF : ContinuousOn F K) (C : FiniteMeasure ℝ)
    (suppC : ∀ᵐ t ∂(C : Measure ℝ), t ∈ K) (rho b top τ : ℝ)
    (htop : IsMaxOn (fun t : ℝ => F t - b * t) K top) (hτ : 0 ≤ τ)
    (p n : FiniteMeasure ℝ) (hpair : Feasible K C rho p n) :
    let d := fun t : ℝ => (F top - b * top) - (F t - b * t)
    let S := (C : Measure ℝ) - (n : Measure ℝ)
    readoutDifference F p n - b * momentDefect p n =
        (rho / 2) * τ + (∫ t, max (d t - τ) 0 ∂(C : Measure ℝ)) ↔
      (∀ᵐ t ∂(p : Measure ℝ), d t = 0) ∧
        (τ = 0 ∨ (p.mass : ℝ) = rho / 2) ∧
        (n : Measure ℝ) {t | d t < τ} = 0 ∧ S {t | τ < d t} = 0 := by
  let d := fun t : ℝ => (F top - b * top) - (F t - b * t)
  let S := (C : Measure ℝ) - (n : Measure ℝ)
  obtain ⟨ip, hp, inn, iS⟩ := loss_term_facts hK F hF C suppC rho b top τ htop p n hpair
  have loss := fixed_slope_loss_identity hK F hF C suppC rho b top τ p n hpair
  dsimp only at loss ip hp inn iS
  have hP := integral_nonneg_of_ae hp
  have hN := integral_nonneg (μ := (n : Measure ℝ)) (f := fun t => max (τ - d t) 0)
    (fun _ => le_max_right _ _)
  have hS := integral_nonneg (μ := S) (f := fun t => max (d t - τ) 0)
    (fun _ => le_max_right _ _)
  have hB : 0 ≤ τ * (rho / 2 - (p.mass : ℝ)) :=
    mul_nonneg hτ (sub_nonneg.mpr hpair.2.2.2)
  have eqP : (∫ t, d t ∂(p : Measure ℝ)) = 0 ↔ ∀ᵐ t ∂(p : Measure ℝ), d t = 0 :=
    integral_eq_zero_iff_of_nonneg_ae hp ip
  have eqN : (∫ t, max (τ - d t) 0 ∂(n : Measure ℝ)) = 0 ↔
      (n : Measure ℝ) {t | d t < τ} = 0 := by
    simpa only [sub_pos] using integral_hinge_eq_zero inn
  have eqS : (∫ t, max (d t - τ) 0 ∂S) = 0 ↔ S {t | τ < d t} = 0 := by
    simpa only [sub_pos] using integral_hinge_eq_zero iS
  have eqB : τ * (rho / 2 - (p.mass : ℝ)) = 0 ↔
      τ = 0 ∨ (p.mass : ℝ) = rho / 2 := by
    rw [mul_eq_zero, sub_eq_zero, eq_comm (a := rho / 2)]
  change _ = _ ↔ _ ∧ _ ∧ _ ∧ _
  rw [← eqP, ← eqB, ← eqN, ← eqS]
  constructor
  · intro h
    rw [h, sub_self] at loss
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    rw [h₁, h₂, h₃, h₄] at loss
    linarith

/-- The combined mass of violations of size at least epsilon is bounded by the
certificate gap divided by epsilon. -/
theorem fixed_slope_violation_mass_le {K : Set ℝ} (hK : IsCompact K)
    (F : ℝ → ℝ) (hF : ContinuousOn F K) (C : FiniteMeasure ℝ)
    (suppC : ∀ᵐ t ∂(C : Measure ℝ), t ∈ K) (rho b top τ : ℝ)
    (htop : IsMaxOn (fun t : ℝ => F t - b * t) K top) (hτ : 0 ≤ τ)
    (p n : FiniteMeasure ℝ) (hpair : Feasible K C rho p n)
    (ε : ℝ) (hε : 0 < ε) :
    let d := fun t : ℝ => (F top - b * top) - (F t - b * t)
    let S := (C : Measure ℝ) - (n : Measure ℝ)
    (p : Measure ℝ).real {t | ε ≤ d t} +
        (n : Measure ℝ).real {t | ε ≤ τ - d t} +
        S.real {t | ε ≤ d t - τ} ≤
      (((rho / 2) * τ + (∫ t, max (d t - τ) 0 ∂(C : Measure ℝ))) -
        (readoutDifference F p n - b * momentDefect p n)) / ε := by
  obtain ⟨ip, hp, inn, iS⟩ := loss_term_facts hK F hF C suppC rho b top τ htop p n hpair
  have added := mul_meas_ge_le_integral_of_nonneg hp ip ε
  have removed := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall (fun _ => le_max_right _ _)) inn ε
  have unused := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall (fun _ => le_max_right _ _)) iS ε
  simp only [Pi.zero_apply, le_max_iff, not_le.mpr hε, or_false] at removed unused
  have budget : 0 ≤ τ * (rho / 2 - (p.mass : ℝ)) :=
    mul_nonneg hτ (sub_nonneg.mpr hpair.2.2.2)
  have loss := fixed_slope_loss_identity hK F hF C suppC rho b top τ p n hpair
  dsimp only at loss ⊢
  rw [le_div_iff₀ hε, mul_comm _ ε, mul_add, mul_add, loss]
  linarith


/-- Every nonnegative minimizing cutoff at a maximizing corrected readout represents
the attained fixed-slope value. -/
theorem fixed_slope_value_eq_cutoff_cost {K : Set ℝ} (hK : IsCompact K)
    (F : ℝ → ℝ) (hF : ContinuousOn F K) (C : FiniteMeasure ℝ)
    (suppC : ∀ᵐ t ∂(C : Measure ℝ), t ∈ K)
    (rho : ℝ) (hRho : 0 ≤ rho) (b top τ H : ℝ)
    (htopK : top ∈ K) (htop : IsMaxOn (fun t : ℝ => F t - b * t) K top) (hτ : 0 ≤ τ)
    (hH : IsGreatest {v | ∃ p n : FiniteMeasure ℝ, Feasible K C rho p n ∧
      readoutDifference F p n - b * momentDefect p n = v} H)
    (hmin : ∀ σ, 0 ≤ σ →
      (rho / 2) * τ + (∫ t, max ((F top - b * top) - (F t - b * t) - τ) 0 ∂(C : Measure ℝ)) ≤
      (rho / 2) * σ + ∫ t, max ((F top - b * top) - (F t - b * t) - σ) 0 ∂(C : Measure ℝ)) :
    H = (rho / 2) * τ + ∫ t, max ((F top - b * top) - (F t - b * t) - τ) 0 ∂(C : Measure ℝ) := by
  let G := fun t : ℝ => F t - b * t
  let J := fun (top σ : ℝ) => (rho / 2) * σ +
    ∫ t, max (G top - G t - σ) 0 ∂(C : Measure ℝ)
  obtain ⟨top', htop'K, htop', τ', hτ', _, _, hH', hmin'⟩ :=
    exists_fixed_slope_cutoff hK ⟨top, htopK⟩ F hF C suppC rho hRho b
  have htop_eq : G top' = G top :=
    le_antisymm (htop htop'K) (htop' htopK)
  have hJ (σ : ℝ) : J top' σ = J top σ := by
    unfold J
    rw [htop_eq]
  have hH_eq : H = J top' τ' :=
    le_antisymm (hH'.2 hH.1) (hH.2 hH'.1)
  have hmin'_at_τ : J top' τ' ≤ J top' τ := hmin' τ hτ
  have hmin_at_τ' : J top τ ≤ J top τ' := hmin τ' hτ'
  change H = J top τ
  rw [hH_eq]
  exact le_antisymm (hmin'_at_τ.trans_eq (hJ τ)) (hmin_at_τ'.trans_eq (hJ τ').symm)

end CostTransport.JointCappedCutoffLoss
