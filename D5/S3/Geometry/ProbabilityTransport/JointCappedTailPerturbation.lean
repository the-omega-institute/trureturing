/- GID: D5/S3/Geometry/ProbabilityTransport/JointCappedTailPerturbation
   generality: I
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/JointCappedTailPerturbation
   mirror-E: none(waiver:noncomputational-measure-optimization)
   anchors: []
   utility: none
   digest: Added cap mass controls the value and forces endpoint slopes to escape. -/

import D5.S3.Geometry.ProbabilityTransport.JointCappedEndpointSlope
import Mathlib.Topology.Order.Lattice

open MeasureTheory Set
open CostTransport.JointCappedCompactDual
open CostTransport.JointCappedEndpointSlope (classify_compact_slope_attainment)
open CostTransport.JointCappedMeasureCutoff (exists_fixed_slope_cutoff supported_integrable)
open scoped ENNReal NNReal

set_option autoImplicit false

namespace CostTransport.JointCappedTailPerturbation

private theorem add_cap_support {K : Set ℝ} {C E : FiniteMeasure ℝ}
    (hC : ∀ᵐ t ∂(C : Measure ℝ), t ∈ K) (hE : ∀ᵐ t ∂(E : Measure ℝ), t ∈ K) :
    ∀ᵐ t ∂((C + E : FiniteMeasure ℝ) : Measure ℝ), t ∈ K := by
  rw [FiniteMeasure.toMeasure_add, ae_add_measure_iff]
  exact ⟨hC, hE⟩

private theorem feasible_add_cap {K : Set ℝ} {C E p n : FiniteMeasure ℝ} {rho : ℝ}
    (h : Feasible K C rho p n) : Feasible K (C + E) rho p n := by
  refine ⟨h.1, h.2.1.trans ?_, h.2.2⟩
  rw [FiniteMeasure.toMeasure_add]
  exact Measure.le_add_right le_rfl

/-- Adding supported cap increases the attained fixed-slope payoff by at most
the added mass times the oscillation of the slope-corrected readout. -/
theorem exists_fixed_slope_cap_comparison {K : Set ℝ} (hK : IsCompact K)
    (hne : K.Nonempty) (F : ℝ → ℝ) (hF : ContinuousOn F K) (C E : FiniteMeasure ℝ)
    (suppC : ∀ᵐ t ∂(C : Measure ℝ), t ∈ K) (suppE : ∀ᵐ t ∂(E : Measure ℝ), t ∈ K)
    (rho : ℝ) (hRho : 0 ≤ rho) (b : ℝ) :
    let G := fun t => F t - b * t
    let values := fun cap : FiniteMeasure ℝ => {v | ∃ p n : FiniteMeasure ℝ,
      Feasible K cap rho p n ∧ readoutDifference F p n - b * momentDefect p n = v}
    ∃ lo ∈ K, IsMinOn G K lo ∧ ∃ hi ∈ K, IsMaxOn G K hi ∧
      ∃ base added, IsGreatest (values C) base ∧ IsGreatest (values (C + E)) added ∧
        0 ≤ added - base ∧ added - base ≤ (E : Measure ℝ).real K * (G hi - G lo) := by
  let G := fun t => F t - b * t
  have hG : ContinuousOn G K := hF.sub (continuousOn_const.mul continuousOn_id)
  obtain ⟨lo, loK, loMin⟩ := hK.exists_isMinOn hne hG
  obtain ⟨hi, hiK, hiMax, cutoff, cutoff_nonneg, _, _, baseGreatest, _⟩ :=
    exists_fixed_slope_cutoff hK hne F hF C suppC rho hRho b
  obtain ⟨hi', hiK', hiMax', cutoff', _, _, _, addedGreatest, addedCost⟩ :=
    exists_fixed_slope_cutoff hK hne F hF (C + E) (add_cap_support suppC suppE) rho hRho b
  have hiEq : G hi' = G hi := le_antisymm (hiMax hiK') (hiMax' hiK)
  let excess := fun t => max (G hi - G t - cutoff) 0
  have hExcess : ContinuousOn excess K := by
    unfold excess
    exact ((continuousOn_const.sub hG).sub continuousOn_const).sup continuousOn_const
  have intC := supported_integrable hK hExcess C suppC
  have intE := supported_integrable hK hExcess E suppE
  have oscillation_nonneg : 0 ≤ G hi - G lo := sub_nonneg.mpr (hiMax loK)
  have int_le : (∫ t, excess t ∂(E : Measure ℝ)) ≤
      (E : Measure ℝ).real K * (G hi - G lo) := by
    have pointwise : ∀ᵐ t ∂(E : Measure ℝ), excess t ≤ G hi - G lo :=
      suppE.mono (fun t ht => max_le
        ((sub_le_self _ cutoff_nonneg).trans (sub_le_sub_left (loMin ht) _))
        oscillation_nonneg)
    have mass_eq : (E : Measure ℝ) K = (E : Measure ℝ) univ :=
      measure_congr (suppE.mono (fun _ ht => by simp [ht]))
    rw [Measure.real, mass_eq, ← Measure.real, ← smul_eq_mul, ← integral_const]
    exact integral_mono_ae intE (integrable_const _) pointwise
  have added_le := addedCost cutoff cutoff_nonneg
  change (rho / 2) * cutoff' + (∫ t, max (G hi' - G t - cutoff') 0
      ∂((C + E : FiniteMeasure ℝ) : Measure ℝ)) ≤
    (rho / 2) * cutoff + (∫ t, max (G hi' - G t - cutoff) 0
      ∂((C + E : FiniteMeasure ℝ) : Measure ℝ)) at added_le
  rw [hiEq] at added_le
  change _ ≤ (rho / 2) * cutoff +
    ∫ t, excess t ∂((C + E : FiniteMeasure ℝ) : Measure ℝ) at added_le
  conv at added_le => rhs; rw [FiniteMeasure.toMeasure_add, integral_add_measure intC intE]
  refine ⟨lo, loK, loMin, hi, hiK, hiMax, _, _, baseGreatest, addedGreatest, ?_, ?_⟩
  · obtain ⟨p, n, hp, hpay⟩ := baseGreatest.1
    exact sub_nonneg.mpr (addedGreatest.2 ⟨p, n, feasible_add_cap hp, hpay⟩)
  · change (rho / 2) * cutoff' +
        (∫ t, max (G hi' - G t - cutoff') 0 ∂((C + E : FiniteMeasure ℝ) : Measure ℝ)) -
        ((rho / 2) * cutoff + ∫ t, excess t ∂(C : Measure ℝ)) ≤ _
    rw [hiEq]
    linarith only [added_le, int_le]

/-- Endpoint secants force uniform escape of all optimal slopes under small additions
to the cap. An addition charging the open side of the endpoint gives attainment. -/
theorem endpoint_cap_perturbation {K : Set ℝ} (hK : IsCompact K)
    {a z e : ℝ} (aK : a ∈ K) (zK : z ∈ K)
    (minA : IsMinOn id K a) (maxZ : IsMaxOn id K z)
    (F : ℝ → ℝ) (hF : ContinuousOn F K) {rho : ℝ} (rho_pos : 0 < rho)
    (C₀ : FiniteMeasure ℝ) (suppC₀ : ∀ᵐ t ∂(C₀ : Measure ℝ), t = e)
    (cap_pos : 0 < (C₀ : Measure ℝ) univ)
    (outgoing :
      (e = a ∧ ∀ L : ℝ, ∃ t ∈ K, a < t ∧ L < (F t - F a) / (t - a)) ∨
      (e = z ∧ ∀ L : ℝ, ∃ t ∈ K, t < z ∧ (F t - F z) / (t - z) < L)) :
    let values := fun E : FiniteMeasure ℝ => {v | ∃ p n : FiniteMeasure ℝ,
      Feasible K (C₀ + E) rho p n ∧ momentDefect p n = 0 ∧ readoutDifference F p n = v}
    let bound := fun (E : FiniteMeasure ℝ) (b v : ℝ) => ∀ p n : FiniteMeasure ℝ,
      Feasible K (C₀ + E) rho p n → readoutDifference F p n - b * momentDefect p n ≤ v
    let optimum := fun E => sSup (values E)
    optimum 0 = 0 ∧
    (∀ E : FiniteMeasure ℝ, (∀ᵐ t ∂(E : Measure ℝ), t ∈ K) →
      IsGreatest (values E) (optimum E) ∧ IsGLB {v | ∃ b, bound E b v} (optimum E) ∧
      ((e = a ∧ 0 < (E : Measure ℝ) (Ioi a)) ∨ (e = z ∧ 0 < (E : Measure ℝ) (Iio z)) →
        ∃ b, bound E b (optimum E))) ∧
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ E : FiniteMeasure ℝ, (∀ᵐ t ∂(E : Measure ℝ), t ∈ K) →
        (E : Measure ℝ).real K < δ → 0 ≤ optimum E ∧ optimum E < ε) ∧
    ∀ L : ℝ, ∃ δ : ℝ, 0 < δ ∧
      ∀ E : FiniteMeasure ℝ, (∀ᵐ t ∂(E : Measure ℝ), t ∈ K) →
        (E : Measure ℝ).real K < δ → ∀ b : ℝ, bound E b (optimum E) →
          (e = a → L < b) ∧ (e = z → b < L) := by
  intro values bound optimum
  have hne : K.Nonempty := ⟨a, aK⟩
  have sep : a < z := by
    rcases outgoing with ⟨_, secants⟩ | ⟨_, secants⟩
    · obtain ⟨t, ht, hat, _⟩ := secants 0
      exact hat.trans_le (maxZ ht)
    · obtain ⟨t, ht, htz, _⟩ := secants 0
      exact lt_of_le_of_lt (minA ht) htz
  have eK : e ∈ K := outgoing.elim (fun h => h.1.symm ▸ aK) (fun h => h.1.symm ▸ zK)
  have capOnK : ∀ᵐ t ∂(C₀ : Measure ℝ), t ∈ K := suppC₀.mono (fun _ ht => ht ▸ eK)
  have tail_null {S : Set ℝ} (he : e ∉ S) : (C₀ : Measure ℝ) S = 0 := by
    calc
      (C₀ : Measure ℝ) S = (C₀ : Measure ℝ) ∅ :=
        measure_congr (suppC₀.mono (fun t ht => by simp [ht, he]))
      _ = 0 := measure_empty
  have tail_full {S : Set ℝ} (he : e ∈ S) : 0 < (C₀ : Measure ℝ) S := by
    have eq : (C₀ : Measure ℝ) S = (C₀ : Measure ℝ) univ :=
      measure_congr (suppC₀.mono (fun t ht => by simp [ht, he]))
    rwa [eq]
  have lower_null (he : e = a) : (C₀ : Measure ℝ) (Ioi a) = 0 :=
    tail_null (by simp [he])
  have upper_null (he : e = z) : (C₀ : Measure ℝ) (Iio z) = 0 :=
    tail_null (by simp [he])
  have classification :=
    classify_compact_slope_attainment hK capOnK (rho := rho) aK zK minA maxZ F hF
  have endpointNull : (e = a ∧ (C₀ : Measure ℝ) (Ioi a) = 0) ∨
      (e = z ∧ (C₀ : Measure ℝ) (Iio z) = 0) :=
    outgoing.imp (fun h => ⟨h.1, lower_null h.1⟩) (fun h => ⟨h.1, upper_null h.1⟩)
  obtain ⟨basePrimal, baseSecants⟩ := classification.2.2 e endpointNull rho_pos cap_pos
  obtain ⟨baseValue, baseGreatest, baseGLB, _⟩ :=
    exists_primal_compact_affine_dual hK F hF C₀ capOnK rho rho_pos.le
  rw [baseGreatest.unique basePrimal] at baseGLB
  have primal_zero : IsGreatest (values 0) 0 := by
    simpa only [values, add_zero] using basePrimal
  have perturbed (E : FiniteMeasure ℝ) (suppE : ∀ᵐ t ∂(E : Measure ℝ), t ∈ K) :
      IsGreatest (values E) (optimum E) ∧ IsGLB {v | ∃ b, bound E b v} (optimum E) ∧
      ((e = a ∧ 0 < (E : Measure ℝ) (Ioi a)) ∨ (e = z ∧ 0 < (E : Measure ℝ) (Iio z)) →
        ∃ b, bound E b (optimum E)) := by
    have capOnK' := add_cap_support capOnK suppE
    obtain ⟨v, hv, glb, attain⟩ :=
      exists_primal_compact_affine_dual hK F hF (C₀ + E) capOnK' rho rho_pos.le
    have eq : optimum E = v := hv.csSup_eq
    rw [eq]
    refine ⟨hv, glb, ?_⟩
    intro tail
    have tail_pos {S : Set ℝ}
        (pos : 0 < (C₀ : Measure ℝ) S ∨ 0 < (E : Measure ℝ) S) :
        0 < ((C₀ + E : FiniteMeasure ℝ) : Measure ℝ) S := by
      rw [FiniteMeasure.toMeasure_add, Measure.add_apply]
      exact pos.elim (fun h => h.trans_le le_self_add)
        (fun h => h.trans_le le_add_self)
    have tails : 0 < ((C₀ + E : FiniteMeasure ℝ) : Measure ℝ) (Iio z) ∧
        0 < ((C₀ + E : FiniteMeasure ℝ) : Measure ℝ) (Ioi a) := by
      rcases tail with ⟨he, pos⟩ | ⟨he, pos⟩
      · exact ⟨tail_pos (Or.inl (tail_full (he.symm ▸ sep))), tail_pos (Or.inr pos)⟩
      · exact ⟨tail_pos (Or.inr pos), tail_pos (Or.inl (tail_full (he.symm ▸ sep)))⟩
    obtain ⟨positive, negative⟩ :=
      (classify_compact_slope_attainment hK capOnK' aK zK minA maxZ F hF).1 rho_pos
    exact attain (positive.mpr tails.1) (negative.mpr tails.2)
  have convergence (ε : ℝ) (εpos : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧
      ∀ E : FiniteMeasure ℝ, (∀ᵐ t ∂(E : Measure ℝ), t ∈ K) →
        (E : Measure ℝ).real K < δ → 0 ≤ optimum E ∧ optimum E < ε := by
    have trial : ∃ b : ℝ, ∀ p n : FiniteMeasure ℝ, Feasible K C₀ rho p n →
        readoutDifference F p n - b * momentDefect p n ≤ ε / 2 := by
      by_contra h
      have lower : ε / 2 ≤ (0 : ℝ) := baseGLB.2 (by
        rintro u ⟨b, hb⟩
        exact le_of_not_ge (fun hu => h ⟨b, fun p n hp => (hb p n hp).trans hu⟩))
      linarith
    obtain ⟨b, hb⟩ := trial
    let G := fun t => F t - b * t
    have hG : ContinuousOn G K := hF.sub (continuousOn_const.mul continuousOn_id)
    obtain ⟨lo, loK, loMin⟩ := hK.exists_isMinOn hne hG
    obtain ⟨hi, hiK, hiMax⟩ := hK.exists_isMaxOn hne hG
    let osc := G hi - G lo
    have osc_nonneg : 0 ≤ osc := sub_nonneg.mpr (hiMax loK)
    have denom_pos : 0 < osc + 1 := by linarith
    refine ⟨(ε / 2) / (osc + 1), div_pos (by linarith) denom_pos, ?_⟩
    intro E suppE small
    obtain ⟨lo', loK', loMin', hi', hiK', hiMax', base, added, baseMax, addedMax, _, compare⟩ :=
      exists_fixed_slope_cap_comparison hK hne F hF C₀ E capOnK suppE rho rho_pos.le b
    have loEq : G lo' = G lo := le_antisymm (loMin' loK) (loMin loK')
    have hiEq : G hi' = G hi := le_antisymm (hiMax hiK') (hiMax' hiK)
    change added - base ≤ (E : Measure ℝ).real K * (G hi' - G lo') at compare
    rw [hiEq, loEq] at compare
    have hprod := (lt_div_iff₀ denom_pos).mp small
    have hm : 0 ≤ (E : Measure ℝ).real K := ENNReal.toReal_nonneg
    have error_lt : (E : Measure ℝ).real K * osc < ε / 2 := by linarith only [hprod, hm]
    have base_le : base ≤ ε / 2 := by
      obtain ⟨p, n, hp, rfl⟩ := baseMax.1
      exact hb p n hp
    have primal := (perturbed E suppE).1
    have opt_le : optimum E ≤ added := by
      obtain ⟨p, n, hp, hd, hv⟩ := primal.1
      exact addedMax.2 ⟨p, n, hp, by simpa only [hd, mul_zero, sub_zero] using hv⟩
    obtain ⟨p, n, hp, hd, hv⟩ := basePrimal.1
    exact ⟨primal.2 ⟨p, n, feasible_add_cap hp, hd, hv⟩,
      by linarith only [opt_le, base_le, compare, error_lt]⟩
  refine ⟨primal_zero.csSup_eq, perturbed, convergence, ?_⟩
  intro L
  have gap : ∃ p n : FiniteMeasure ℝ, Feasible K C₀ rho p n ∧
      0 < readoutDifference F p n - L * momentDefect p n := by
    by_contra! h
    have secantBound := (baseSecants L).mp h
    rcases outgoing with ⟨he, secants⟩ | ⟨he, secants⟩
    · obtain ⟨t, ht, hat, large⟩ := secants L
      rw [he] at secantBound
      exact large.not_ge ((secantBound t ht).1 hat)
    · obtain ⟨t, ht, htz, small⟩ := secants L
      rw [he] at secantBound
      exact small.not_ge ((secantBound t ht).2 htz)
  obtain ⟨p, n, hp, gap_pos⟩ := gap
  obtain ⟨δ, δpos, smallValue⟩ := convergence _ gap_pos
  refine ⟨δ, δpos, ?_⟩
  intro E suppE small b optimal
  have value_lt := (smallValue E suppE small).2
  have upper := optimal p n (feasible_add_cap hp)
  obtain ⟨positive, negative⟩ := classification.1 rho_pos
  constructor
  · intro he
    by_contra! hb
    have hd : 0 ≤ momentDefect p n := le_of_not_gt (fun h => by
      have tail := negative.mp ⟨p, n, hp, h⟩
      rw [lower_null he] at tail
      exact (lt_irrefl _) tail)
    have slope_le := mul_le_mul_of_nonneg_right hb hd
    linarith only [value_lt, upper, slope_le]
  · intro he
    by_contra! hb
    have hd : momentDefect p n ≤ 0 := le_of_not_gt (fun h => by
      have tail := positive.mp ⟨p, n, hp, h⟩
      rw [upper_null he] at tail
      exact (lt_irrefl _) tail)
    have slope_le := mul_le_mul_of_nonpos_right hb hd
    linarith only [value_lt, upper, slope_le]

end CostTransport.JointCappedTailPerturbation
