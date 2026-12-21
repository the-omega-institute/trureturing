/- GID: D5/S3/Geometry/ProbabilityTransport/JointCappedEndpointSlope
   generality: I
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/JointCappedEndpointSlope
   mirror-E: none(waiver:noncomputational-measure-optimization)
   anchors: []
   utility: none
   digest: Cap tails determine defect signs and endpoint secants determine optimal slopes. -/

import D5.S3.Geometry.ProbabilityTransport.JointCappedCompactDual
import Mathlib.Tactic.GCongr

open MeasureTheory Set CostTransport.JointCappedCompactDual
open scoped ENNReal NNReal

set_option autoImplicit false

namespace CostTransport.JointCappedEndpointSlope

private theorem supported_integrable {K : Set ℝ} (hK : IsCompact K) {f : ℝ → ℝ}
    (hf : ContinuousOn f K) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (supp : ∀ᵐ t ∂μ, t ∈ K) : Integrable f μ := by
  have hi := hf.integrableOn_compact (μ := μ) hK
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem supp] at hi

private theorem exists_cap_pair {K : Set ℝ} {C : FiniteMeasure ℝ} {rho x : ℝ}
    (rho_pos : 0 < rho) (hx : x ∈ K) :
    ∃ c : ℝ≥0, 0 < c ∧ ∃ P N : FiniteMeasure ℝ,
      Feasible K C rho P N ∧ (N : Measure ℝ) = (c : ℝ≥0∞) • (C : Measure ℝ) ∧
      (P : Measure ℝ) = (N : Measure ℝ) univ • Measure.dirac x := by
  let α := min 1 ((rho / 2) / ((C.mass : ℝ) + 1))
  have denominator : 0 < (C.mass : ℝ) + 1 := by positivity
  have α_pos : 0 < α := lt_min zero_lt_one (div_pos (by positivity) denominator)
  let c : ℝ≥0 := ⟨α, α_pos.le⟩
  have c_le : c ≤ 1 := by
    change α ≤ (1 : ℝ)
    exact min_le_left _ _
  have mass_le : (c : ℝ) * C.mass ≤ rho / 2 := by
    have h := (le_div_iff₀ denominator).mp (min_le_right 1 ((rho / 2) / ((C.mass : ℝ) + 1)))
    change α * (C.mass : ℝ) ≤ rho / 2
    nlinarith [α_pos.le]
  let N : FiniteMeasure ℝ := c • C
  have N_repr : (N : Measure ℝ) = (c : ℝ≥0∞) • (C : Measure ℝ) :=
    FiniteMeasure.toMeasure_smul c C
  have N_le : (N : Measure ℝ) ≤ C := by
    rw [N_repr, Measure.le_iff']
    intro A
    rw [Measure.smul_apply]
    change (c : ℝ≥0∞) * (C : Measure ℝ) A ≤ (C : Measure ℝ) A
    calc
      _ ≤ (1 : ℝ≥0∞) * (C : Measure ℝ) A := by
        gcongr
        exact_mod_cast c_le
      _ = _ := one_mul _
  let P : FiniteMeasure ℝ := ⟨(N : Measure ℝ) univ • Measure.dirac x, by
    refine ⟨?_⟩
    rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (mem_univ x), mul_one]
    exact measure_lt_top _ _⟩
  have P_supp : ∀ᵐ t ∂(P : Measure ℝ), t ∈ K := by
    apply Measure.ae_smul_measure _ _
    simpa [ae_dirac_eq] using hx
  have equal_mass : P.mass = N.mass := by
    apply ENNReal.coe_injective
    rw [FiniteMeasure.ennreal_mass, FiniteMeasure.ennreal_mass]
    change ((N : Measure ℝ) univ • Measure.dirac x) univ = _
    rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (mem_univ x), mul_one]
  have P_budget : (P.mass : ℝ) ≤ rho / 2 := by
    rw [equal_mass]
    change (N : Measure ℝ).real univ ≤ _
    rw [N_repr, measureReal_ennreal_smul_apply, ENNReal.coe_toReal]
    exact mass_le
  exact ⟨c, α_pos, P, N, ⟨P_supp, N_le, equal_mass, P_budget⟩, N_repr, rfl⟩

private theorem support_readout_sign {K : Set ℝ} (hK : IsCompact K)
    {C : FiniteMeasure ℝ} (suppC : ∀ᵐ t ∂(C : Measure ℝ), t ∈ K)
    {g : ℝ → ℝ} (hg : ContinuousOn g K) {rho z : ℝ} (rho_pos : 0 < rho) (zK : z ∈ K)
    (maxZ : IsMaxOn g K z) :
    (∃ P N : FiniteMeasure ℝ, Feasible K C rho P N ∧ 0 < readoutDifference g P N) ↔
      0 < (C : Measure ℝ) {t | g t < g z} := by
  have cap_int : Integrable g (C : Measure ℝ) := supported_integrable hK hg suppC
  constructor
  · rintro ⟨P, N, ⟨P_supp, N_le, hmass, _⟩, hdef⟩
    by_contra! hnull
    have hnullN : (N : Measure ℝ) {t | g t < g z} = 0 :=
      le_antisymm ((N_le _).trans hnull) bot_le
    have hN_ge : ∀ᵐ t ∂(N : Measure ℝ), g z ≤ g t := by
      rw [ae_iff]
      simp only [not_le]
      exact hnullN
    have hN_supp : ∀ᵐ t ∂(N : Measure ℝ), t ∈ K := ae_mono N_le suppC
    have hN_eq : ∀ᵐ t ∂(N : Measure ℝ), g t = g z := by
      filter_upwards [hN_supp, hN_ge] with t ht hge
      exact le_antisymm (maxZ ht) hge
    have N_integral : (∫ t, g t ∂(N : Measure ℝ)) = (N.mass : ℝ) * g z := by
      change _ = (N : Measure ℝ).real univ * g z
      simpa only [integral_const, smul_eq_mul] using integral_congr_ae hN_eq
    have P_integral : (∫ t, g t ∂(P : Measure ℝ)) ≤ (P.mass : ℝ) * g z := by
      change _ ≤ (P : Measure ℝ).real univ * g z
      simpa only [integral_const, smul_eq_mul] using
        integral_mono_ae (supported_integrable hK hg P_supp)
          (integrable_const (g z)) (P_supp.mono (fun _ ht => maxZ ht))
    rw [hmass] at P_integral
    unfold readoutDifference at hdef
    linarith
  · intro htail
    obtain ⟨c, c_pos, P, N, hpair, N_repr, P_repr⟩ := exists_cap_pair (C := C) rho_pos zK
    have hpositive : 0 < ∫ t, (g z - g t) ∂(C : Measure ℝ) := by
      apply (integral_pos_iff_support_of_nonneg_ae
        (suppC.mono (fun _ ht => sub_nonneg.mpr (maxZ ht)))
        ((integrable_const (g z)).sub cap_int)).mpr
      apply htail.trans_le
      apply measure_mono
      intro t ht
      exact sub_ne_zero.mpr (ne_of_gt ht)
    have N_int : Integrable g (N : Measure ℝ) :=
      cap_int.mono_measure hpair.2.1
    have intEq : readoutDifference g P N = ∫ t, (g z - g t) ∂(N : Measure ℝ) := by
      unfold readoutDifference
      rw [P_repr, integral_smul_measure, integral_dirac, smul_eq_mul,
        integral_sub (integrable_const (g z)) N_int, integral_const, smul_eq_mul]
      rfl
    refine ⟨P, N, hpair, ?_⟩
    rw [intEq, N_repr, integral_smul_measure, smul_eq_mul, ENNReal.coe_toReal]
    exact mul_pos (show 0 < (c : ℝ) from c_pos) hpositive

private theorem moment_signs {K : Set ℝ} (hK : IsCompact K)
    {C : FiniteMeasure ℝ} (suppC : ∀ᵐ t ∂(C : Measure ℝ), t ∈ K)
    {rho a z : ℝ} (rho_pos : 0 < rho) (aK : a ∈ K) (zK : z ∈ K)
    (minA : IsMinOn id K a) (maxZ : IsMaxOn id K z) :
    ((∃ P N : FiniteMeasure ℝ, Feasible K C rho P N ∧ 0 < momentDefect P N) ↔
      0 < (C : Measure ℝ) (Iio z)) ∧
    ((∃ P N : FiniteMeasure ℝ, Feasible K C rho P N ∧ momentDefect P N < 0) ↔
      0 < (C : Measure ℝ) (Ioi a)) := by
  have id_cont : ContinuousOn (fun t : ℝ => t) K := continuous_id.continuousOn
  constructor
  · exact support_readout_sign hK suppC id_cont rho_pos zK maxZ
  · have neg_max : IsMaxOn (fun t : ℝ => -t) K a := by
      intro t ht
      change -t ≤ -a
      exact neg_le_neg (show a ≤ t from minA ht)
    have signs : (∃ P N : FiniteMeasure ℝ, Feasible K C rho P N ∧
        0 < readoutDifference (fun t => -t) P N) ↔ 0 < (C : Measure ℝ) {t | -t < -a} :=
      support_readout_sign hK suppC id_cont.neg rho_pos aK neg_max
    have tail_eq : {t : ℝ | -t < -a} = Ioi a := by
      ext t
      change (-t : ℝ) < -a ↔ a < t
      exact neg_lt_neg_iff
    rw [tail_eq] at signs
    have eq (p n : FiniteMeasure ℝ) : readoutDifference (fun t => -t) p n = -momentDefect p n := by
      unfold readoutDifference momentDefect
      rw [integral_neg, integral_neg]
      ring
    constructor
    · rintro ⟨p, n, hp, hneg⟩
      exact signs.mp ⟨p,n,hp,by rw [eq]; exact neg_pos.mpr hneg⟩
    · intro htail
      obtain ⟨p,n,hp,hpos⟩ := signs.mpr htail
      rw [eq] at hpos
      exact ⟨p,n,hp,neg_pos.mp hpos⟩

private theorem point_cutoff {K : Set ℝ} (hK : IsCompact K) {C : FiniteMeasure ℝ}
    {e rho : ℝ} (eK : e ∈ K) (rho_pos : 0 < rho)
    (suppC : ∀ᵐ t ∂(C : Measure ℝ), t = e)
    (cap_pos : 0 < (C : Measure ℝ) univ) {g : ℝ → ℝ} (hg : ContinuousOn g K) :
    (∀ p n : FiniteMeasure ℝ, Feasible K C rho p n → readoutDifference g p n ≤ 0) ↔
      IsMaxOn g K e := by
  have cap_on_K : ∀ᵐ t ∂(C : Measure ℝ), t ∈ K := suppC.mono (fun _ ht => ht ▸ eK)
  constructor
  · intro bound t ht
    change g t ≤ g e
    by_contra! hlt
    obtain ⟨z, zK, zMax⟩ := hK.exists_isMaxOn ⟨e,eK⟩ hg
    have tail_all : {t | g t < g z} =ᵐ[(C : Measure ℝ)] univ :=
      suppC.mono (fun t heq => by simp [heq, hlt.trans_le (zMax ht)])
    have tail_pos : 0 < (C : Measure ℝ) {t | g t < g z} := by
      rw [measure_congr tail_all]
      exact cap_pos
    obtain ⟨p,n,hp,hpos⟩ :=
      (support_readout_sign hK cap_on_K hg rho_pos zK zMax).mpr tail_pos
    exact (not_lt_of_ge (bound p n hp)) hpos
  · intro maximum p n hp
    by_contra! hpos
    have tail_null : {t | g t < g e} =ᵐ[(C : Measure ℝ)] ∅ :=
      suppC.mono (fun t heq => by simp [heq])
    have tail_pos :=
      (support_readout_sign hK cap_on_K hg rho_pos eK maximum).mp ⟨p,n,hp,hpos⟩
    rw [measure_congr tail_null, measure_empty] at tail_pos
    exact (lt_irrefl (0 : ℝ≥0∞)) tail_pos

private theorem endpoint_zero {K : Set ℝ} (hK : IsCompact K) {C : FiniteMeasure ℝ}
    {e rho : ℝ} (hRho : 0 ≤ rho)
    (edge : (∀ t ∈ K, t ≤ e) ∨ (∀ t ∈ K, e ≤ t))
    (suppC : ∀ᵐ t ∂(C : Measure ℝ), t = e) (F : ℝ → ℝ) :
    IsGreatest {y | ∃ p n : FiniteMeasure ℝ, Feasible K C rho p n ∧
      momentDefect p n = 0 ∧ readoutDifference F p n = y} 0 := by
  refine ⟨⟨0, 0, ?_, ?_, ?_⟩, ?_⟩
  · change (∀ᵐ t ∂(0 : Measure ℝ), t ∈ K) ∧
      (0 : Measure ℝ) ≤ C ∧ (0 : ℝ≥0) = 0 ∧ (0 : ℝ) ≤ rho / 2
    exact ⟨by simp, bot_le, rfl, by positivity⟩
  · simp [momentDefect]
  · simp [readoutDifference]
  rintro _ ⟨p,n,⟨p_supp,n_le,mass_eq,_⟩,moment_eq,rfl⟩
  have n_at : ∀ᵐ t ∂(n : Measure ℝ), t = e := ae_mono n_le suppC
  have p_mass : (p : Measure ℝ).real univ = (n : Measure ℝ).real univ :=
    congrArg (fun m : ℝ≥0 => (m : ℝ)) mass_eq
  have n_moment : (∫ t, t ∂(n : Measure ℝ)) = (n : Measure ℝ).real univ * e := by
    simpa only [integral_const, smul_eq_mul] using integral_congr_ae n_at
  have p_moment : (∫ t, t ∂(p : Measure ℝ)) = (p : Measure ℝ).real univ * e := by
    unfold momentDefect at moment_eq
    rw [p_mass, ← n_moment]
    exact sub_eq_zero.mp moment_eq
  have p_time : Integrable (fun t : ℝ => t) (p : Measure ℝ) :=
    supported_integrable hK continuous_id.continuousOn p_supp
  have p_at : ∀ᵐ t ∂(p : Measure ℝ), t = e := by
    rcases edge with upper | lower
    · have hInt : Integrable (fun t => e - t) (p : Measure ℝ) := (integrable_const e).sub p_time
      have hZero : (∫ t, e - t ∂(p : Measure ℝ)) = 0 := by
        rw [integral_sub (integrable_const e) p_time, integral_const, smul_eq_mul, p_moment, sub_self]
      have hAE := (integral_eq_zero_iff_of_nonneg_ae
        (p_supp.mono (fun t ht => sub_nonneg.mpr (upper t ht))) hInt).mp hZero
      exact hAE.mono (fun t ht => (sub_eq_zero.mp ht).symm)
    · have hInt : Integrable (fun t => t - e) (p : Measure ℝ) := p_time.sub (integrable_const e)
      have hZero : (∫ t, t - e ∂(p : Measure ℝ)) = 0 := by
        rw [integral_sub p_time (integrable_const e), integral_const, smul_eq_mul, p_moment, sub_self]
      have hAE := (integral_eq_zero_iff_of_nonneg_ae
        (p_supp.mono (fun t ht => sub_nonneg.mpr (lower t ht))) hInt).mp hZero
      exact hAE.mono (fun t ht => sub_eq_zero.mp ht)
  unfold readoutDifference
  rw [integral_congr_ae (p_at.mono (fun t ht => congrArg F ht)),
    integral_congr_ae (n_at.mono (fun t ht => congrArg F ht)),
    integral_const, integral_const, p_mass, sub_self]

private theorem corrected_payoff {K : Set ℝ} (hK : IsCompact K) {C : FiniteMeasure ℝ}
    (suppC : ∀ᵐ t ∂(C : Measure ℝ), t ∈ K) {F : ℝ → ℝ} (hF : ContinuousOn F K)
    {rho b : ℝ} {p n : FiniteMeasure ℝ} (hp : Feasible K C rho p n) :
    readoutDifference (fun t => F t - b * t) p n =
      readoutDifference F p n - b * momentDefect p n := by
  have n_supp : ∀ᵐ t ∂(n : Measure ℝ), t ∈ K := ae_mono hp.2.1 suppC
  have corrected (μ : FiniteMeasure ℝ) (hμ : ∀ᵐ t ∂(μ : Measure ℝ), t ∈ K) :
      (∫ t, (F t - b * t) ∂(μ : Measure ℝ)) =
        (∫ t, F t ∂(μ : Measure ℝ)) - b * (∫ t, t ∂(μ : Measure ℝ)) := by
    have f_int := supported_integrable hK hF hμ
    have t_int : Integrable (fun t : ℝ => t) (μ : Measure ℝ) :=
      supported_integrable hK continuous_id.continuousOn hμ
    exact (integral_sub f_int (t_int.const_mul b)).trans (by rw [integral_const_mul])
  unfold readoutDifference momentDefect
  rw [corrected p hp.1, corrected n n_supp]
  ring

private theorem endpoint_slope {K : Set ℝ} (hK : IsCompact K) {C : FiniteMeasure ℝ}
    {e rho : ℝ} (eK : e ∈ K) (rho_pos : 0 < rho)
    (edge : (∀ t ∈ K, t ≤ e) ∨ (∀ t ∈ K, e ≤ t))
    (suppC : ∀ᵐ t ∂(C : Measure ℝ), t = e) (cap_pos : 0 < (C : Measure ℝ) univ)
    (F : ℝ → ℝ) (hF : ContinuousOn F K) :
    IsGreatest {y | ∃ p n : FiniteMeasure ℝ, Feasible K C rho p n ∧
      momentDefect p n = 0 ∧ readoutDifference F p n = y} 0 ∧
    ∀ b : ℝ,
      (∀ p n : FiniteMeasure ℝ, Feasible K C rho p n →
        readoutDifference F p n - b * momentDefect p n ≤ 0) ↔
      IsMaxOn (fun t => F t - b * t) K e := by
  refine ⟨endpoint_zero hK rho_pos.le edge suppC F, ?_⟩
  intro b
  have cap_on_K : ∀ᵐ t ∂(C : Measure ℝ), t ∈ K := suppC.mono (fun _ ht => ht ▸ eK)
  have hG : ContinuousOn (fun t : ℝ => F t - b*t) K :=
    hF.sub (continuousOn_const.mul continuous_id.continuousOn)
  rw [← point_cutoff hK eK rho_pos suppC cap_pos hG]
  exact ⟨fun bound p n hp => by rw [corrected_payoff hK cap_on_K hF hp]; exact bound p n hp,
    fun bound p n hp => by rw [← corrected_payoff hK cap_on_K hF hp]; exact bound p n hp⟩

private theorem secant_bound_iff {K : Set ℝ} (F : ℝ → ℝ) (e b : ℝ) :
    IsMaxOn (fun t => F t - b * t) K e ↔
      ∀ t ∈ K, (e < t → (F t - F e) / (t - e) ≤ b) ∧
        (t < e → b ≤ (F t - F e) / (t - e)) := by
  constructor
  · intro h t ht
    have hh : F t - b * t ≤ F e - b * e := h ht
    constructor
    · intro pos
      apply (div_le_iff₀ (sub_pos.mpr pos)).2
      linarith
    · intro neg
      apply (le_div_iff_of_neg (sub_neg.mpr neg)).2
      linarith
  · intro h t ht
    change F t - b * t ≤ F e - b * e
    rcases lt_trichotomy e t with pos | eq | neg
    · have hh := (div_le_iff₀ (sub_pos.mpr pos)).mp ((h t ht).1 pos)
      linarith
    · rw [eq]
    · have hh := (le_div_iff_of_neg (sub_neg.mpr neg)).mp ((h t ht).2 neg)
      linarith

private theorem endpoint_optimal_slopes {K : Set ℝ} (hK : IsCompact K) {C : FiniteMeasure ℝ}
    {e rho : ℝ} (eK : e ∈ K) (rho_pos : 0 < rho)
    (edge : (∀ t ∈ K, t ≤ e) ∨ (∀ t ∈ K, e ≤ t))
    (suppC : ∀ᵐ t ∂(C : Measure ℝ), t = e) (cap_pos : 0 < (C : Measure ℝ) univ)
    (F : ℝ → ℝ) (hF : ContinuousOn F K) :
    IsGreatest {y | ∃ p n : FiniteMeasure ℝ, Feasible K C rho p n ∧
      momentDefect p n = 0 ∧ readoutDifference F p n = y} 0 ∧
    ∀ b : ℝ,
      (∀ p n : FiniteMeasure ℝ, Feasible K C rho p n →
        readoutDifference F p n - b * momentDefect p n ≤ 0) ↔
      ∀ t ∈ K, (e < t → (F t - F e) / (t - e) ≤ b) ∧
        (t < e → b ≤ (F t - F e) / (t - e)) := by
  obtain ⟨primal, slopes⟩ := endpoint_slope hK eK rho_pos edge suppC cap_pos F hF
  exact ⟨primal, fun b => (slopes b).trans (secant_bound_iff F e b)⟩

private theorem missing_tail_carries_endpoint {K : Set ℝ} {C : FiniteMeasure ℝ}
    (suppC : ∀ᵐ t ∂(C : Measure ℝ), t ∈ K) {a z : ℝ}
    (minA : IsMinOn id K a) (maxZ : IsMaxOn id K z) :
    ((C : Measure ℝ) (Iio z) = 0 → ∀ᵐ t ∂(C : Measure ℝ), t = z) ∧
    ((C : Measure ℝ) (Ioi a) = 0 → ∀ᵐ t ∂(C : Measure ℝ), t = a) := by
  constructor
  · intro null
    have h : ∀ᵐ t ∂(C : Measure ℝ), z ≤ t := by
      rw [ae_iff]
      simp only [not_le]
      exact null
    filter_upwards [suppC, h] with t ht ht'
    exact le_antisymm (maxZ ht) ht'
  · intro null
    have h : ∀ᵐ t ∂(C : Measure ℝ), t ≤ a := by
      rw [ae_iff]
      simp only [not_le]
      exact null
    filter_upwards [suppC, h] with t ht ht'
    exact le_antisymm ht' (minA ht)

private theorem zero_mass_or_singleton {K : Set ℝ} {C : FiniteMeasure ℝ} {rho : ℝ}
    (suppC : ∀ᵐ t ∂(C : Measure ℝ), t ∈ K)
    (degenerate : C = 0 ∨ rho = 0 ∨ K.Subsingleton)
    (F : ℝ → ℝ) {p n : FiniteMeasure ℝ} (hp : Feasible K C rho p n) :
    momentDefect p n = 0 ∧ readoutDifference F p n = 0 := by
  have both_zero (hn : n = 0) : momentDefect p n = 0 ∧ readoutDifference F p n = 0 := by
    have mp_zero : p.mass = 0 := by rw [hp.2.2.1, hn, FiniteMeasure.zero_mass]
    have hp_zero := (FiniteMeasure.mass_zero_iff p).1 mp_zero
    simp [momentDefect, readoutDifference, hp_zero, hn]
  rcases degenerate with hd | hd | hd
  · apply both_zero
    apply FiniteMeasure.toMeasure_injective
    rw [FiniteMeasure.toMeasure_zero]
    exact le_antisymm (by simpa [hd] using hp.2.1) bot_le
  · have pb := hp.2.2.2
    rw [hd, zero_div] at pb
    have pz : p.mass = 0 := by
      apply NNReal.coe_injective
      exact le_antisymm pb p.mass.coe_nonneg
    exact both_zero ((FiniteMeasure.mass_zero_iff n).1 (hp.2.2.1 ▸ pz))
  · by_cases hne : K.Nonempty
    · obtain ⟨e, eK⟩ := hne
      have p_at : ∀ᵐ t ∂(p : Measure ℝ), t = e := hp.1.mono (fun t ht => hd ht eK)
      have nK : ∀ᵐ t ∂(n : Measure ℝ), t ∈ K := ae_mono hp.2.1 suppC
      have n_at : ∀ᵐ t ∂(n : Measure ℝ), t = e := nK.mono (fun t ht => hd ht eK)
      have mass_eq : (p : Measure ℝ).real univ = (n : Measure ℝ).real univ :=
        congrArg (fun m : ℝ≥0 => (m : ℝ)) hp.2.2.1
      have integrals (f : ℝ → ℝ) : (∫ t, f t ∂(p : Measure ℝ)) = ∫ t, f t ∂(n : Measure ℝ) := by
        rw [integral_congr_ae (p_at.mono (fun _ ht => congrArg f ht)),
          integral_congr_ae (n_at.mono (fun _ ht => congrArg f ht)),
          integral_const, integral_const, mass_eq]
      exact ⟨sub_eq_zero.mpr (integrals id), sub_eq_zero.mpr (integrals F)⟩
    · have C0 : C = 0 := by
        apply FiniteMeasure.toMeasure_injective
        rw [FiniteMeasure.toMeasure_zero]
        apply Measure.measure_univ_eq_zero.mp
        have eqK : K = ∅ := not_nonempty_iff_eq_empty.mp hne
        simpa [eqK] using ae_iff.mp suppC
      apply both_zero
      apply FiniteMeasure.toMeasure_injective
      rw [FiniteMeasure.toMeasure_zero]
      exact le_antisymm (by simpa [C0] using hp.2.1) bot_le

/-- Cap tails detect the feasible signs of the first-moment defect. When the cap lies
at an endpoint, a slope bounds the corrected payoff by zero exactly when it satisfies
the endpoint secant inequalities. -/
theorem classify_compact_slope_attainment {K : Set ℝ} (hK : IsCompact K)
    {C : FiniteMeasure ℝ} (suppC : ∀ᵐ t ∂(C : Measure ℝ), t ∈ K)
    {rho a z : ℝ} (aK : a ∈ K) (zK : z ∈ K)
    (minA : IsMinOn id K a) (maxZ : IsMaxOn id K z)
    (F : ℝ → ℝ) (hF : ContinuousOn F K) :
    (0 < rho →
      ((∃ p n : FiniteMeasure ℝ, Feasible K C rho p n ∧ 0 < momentDefect p n) ↔
        0 < (C : Measure ℝ) (Iio z)) ∧
      ((∃ p n : FiniteMeasure ℝ, Feasible K C rho p n ∧ momentDefect p n < 0) ↔
        0 < (C : Measure ℝ) (Ioi a))) ∧
    ((C = 0 ∨ rho = 0 ∨ K.Subsingleton) → ∀ p n : FiniteMeasure ℝ,
      Feasible K C rho p n → momentDefect p n = 0 ∧ readoutDifference F p n = 0) ∧
    (∀ e : ℝ, ((e = a ∧ (C : Measure ℝ) (Ioi a) = 0) ∨
          (e = z ∧ (C : Measure ℝ) (Iio z) = 0)) →
      0 < rho → 0 < (C : Measure ℝ) univ →
      IsGreatest {y | ∃ p n : FiniteMeasure ℝ, Feasible K C rho p n ∧
        momentDefect p n = 0 ∧ readoutDifference F p n = y} 0 ∧
      ∀ b : ℝ,
        (∀ p n : FiniteMeasure ℝ, Feasible K C rho p n →
          readoutDifference F p n - b * momentDefect p n ≤ 0) ↔
        ∀ t ∈ K, (e < t → (F t - F e) / (t - e) ≤ b) ∧
          (t < e → b ≤ (F t - F e) / (t - e))) := by
  refine ⟨fun rho_pos => moment_signs hK suppC rho_pos aK zK minA maxZ,
    fun degenerate _ _ pair => zero_mass_or_singleton suppC degenerate F pair, ?_⟩
  have tail := missing_tail_carries_endpoint suppC minA maxZ
  rintro e (⟨rfl, null⟩ | ⟨rfl, null⟩) rho_pos cap_pos
  · exact endpoint_optimal_slopes hK aK rho_pos (Or.inr (fun _ ht => minA ht))
      (tail.2 null) cap_pos F hF
  · exact endpoint_optimal_slopes hK zK rho_pos (Or.inl (fun _ ht => maxZ ht))
      (tail.1 null) cap_pos F hF

end CostTransport.JointCappedEndpointSlope
