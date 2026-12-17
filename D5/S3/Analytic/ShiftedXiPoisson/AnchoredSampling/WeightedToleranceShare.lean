/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceShare
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceShare
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.Real.Sqrt]
   utility: none
   digest: Transferring a small tolerance to the anchor lowers the optimum cost and inner ratio at scale one. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedVanishingAnchor

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceShare

open Filter Set
open scoped Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedOuter
  (weightedCost weightedCost_eq_scalar weighted_outer_endpoint_criterion)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingStability (triplePositiveFactor)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness (legalRatios)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedVanishingAnchor
  (weighted_vanishing_anchor_estimates)

private noncomputable def discount (x : ℝ) : ℝ := 3 / (2 * x) + 3 / (1 - x) + 1 / 2

private theorem anchor_transfer_eq {α β γ x : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hγ : 0 ≤ γ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    weightedCost α β γ 1 x 1 =
      weightedCost 0 (α + β) γ 1 x 1 - α * discount x := by
  have ht : (1 : ℝ) ∈ Ioc 0 1 := ⟨zero_lt_one, le_rfl⟩
  rw [weightedCost_eq_scalar hα hβ hγ ht hx.1 hx.2 le_rfl,
    weightedCost_eq_scalar le_rfl (add_nonneg hα hβ) hγ ht hx.1 hx.2 le_rfl]
  change ((8 - 2 * (1 * 1)) * ((α + β) * triplePositiveFactor 1 x - α * 1 / (4 * x)) +
     (8 - 2 * (1 * x)) * ((γ - α) * triplePositiveFactor 1 1 + α * 1 / (4 * 1))) / (1 - x) =
    ((8 - 2 * (1 * 1)) * ((0 + (α + β)) * triplePositiveFactor 1 x - 0 * 1 / (4 * x)) +
     (8 - 2 * (1 * x)) * ((γ - 0) * triplePositiveFactor 1 1 + 0 * 1 / (4 * 1))) / (1 - x) -
      α * discount x
  have hfactor : triplePositiveFactor 1 1 = (1 / 2 : ℝ) := by
    norm_num [triplePositiveFactor]
  rw [hfactor]
  unfold discount
  field_simp [hx.1.ne', (sub_pos.mpr hx.2).ne']
  ring

private theorem discount_antitone {x z : ℝ} (hx : 0 < x) (hxz : x < z)
    (hz : z ≤ 1 / 3) : discount z < discount x := by
  have hz₀ := hx.trans hxz
  have hx₁ : 0 < 1 - x := by linarith
  have hz₁ : 0 < 1 - z := by linarith
  have hboundx : 2 * x ≤ 1 - x := by linarith
  have hboundz : 2 * z ≤ 1 - z := by linarith
  have hinv : 4 * (x * z) ≤ (1 - x) * (1 - z) := by
    nlinarith [mul_le_mul hboundx hboundz (by positivity : 0 ≤ 2 * z) hx₁.le]
  have hlt : 3 / ((1 - x) * (1 - z)) < 3 / (2 * (x * z)) := by
    apply div_lt_div_of_pos_left (by norm_num) (by positivity)
    nlinarith [mul_pos hx hz₀]
  have hid : discount x - discount z =
      (z - x) * (3 / (2 * (x * z)) - 3 / ((1 - x) * (1 - z))) := by
    unfold discount
    field_simp [hx.ne', hz₀.ne', hx₁.ne', hz₁.ne']
    ring
  exact sub_pos.mp (hid ▸ mul_pos (sub_pos.mpr hxz) (sub_pos.mpr hlt))

private theorem inner_only_differentiable {ρ γ x : ℝ} (hρ : 0 ≤ ρ) (hγ : 0 ≤ γ)
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    DifferentiableAt ℝ (fun z => weightedCost 0 ρ γ 1 z 1) x := by
  let f (z : ℝ) := (6 * (ρ * triplePositiveFactor 1 z) + (8 - 2 * z) * (γ / 2)) / (1 - z)
  have heq : (fun z => weightedCost 0 ρ γ 1 z 1) =ᶠ[𝓝 x] f := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with z hz
    rw [weightedCost_eq_scalar le_rfl hρ hγ (show (1 : ℝ) ∈ Ioc 0 1 by norm_num)
      hz.1 hz.2 le_rfl]
    change ((8 - 2 * (1 * 1)) * ((0 + ρ) * triplePositiveFactor 1 z - 0 * 1 / (4 * z)) +
      (8 - 2 * (1 * z)) * ((γ - 0) * triplePositiveFactor 1 1 + 0 * 1 / (4 * 1))) /
        (1 - z) = f z
    have hfactor : triplePositiveFactor 1 1 = (1 / 2 : ℝ) := by
      norm_num [triplePositiveFactor]
    rw [hfactor]
    simp only [one_mul, zero_add, zero_mul, zero_div, sub_zero, add_zero, f]
    ring
  apply DifferentiableAt.congr_of_eventuallyEq _ heq
  simp only [f, triplePositiveFactor, one_mul]
  have hx₀ := hx.1.ne'
  have hx₁ := (sub_pos.mpr hx.2).ne'
  have hs : DifferentiableAt ℝ (fun z : ℝ => Real.sqrt (1 - z)) x :=
    ((Real.hasDerivAt_sqrt hx₁).comp x ((hasDerivAt_id x).const_sub 1)).differentiableAt
  fun_prop (disch := positivity)

private theorem discount_hasDeriv {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt discount (-3 / (2 * x ^ 2) + 3 / (1 - x) ^ 2) x := by
  have hx₀ := hx.1
  have h0 : 2 * x ≠ 0 := by positivity
  have h1 := (sub_pos.mpr hx.2).ne'
  have ha := (hasDerivAt_const x (3 : ℝ)).fun_div ((hasDerivAt_id x).const_mul 2) h0
  have hb := (hasDerivAt_const x (3 : ℝ)).fun_div ((hasDerivAt_id x).const_sub 1) h1
  convert (ha.add hb).add_const (1 / 2 : ℝ) using 1
  · rfl
  · simp only [id_eq]
    field_simp [hx.1.ne', h1]
    ring

private theorem discount_deriv_neg {x : ℝ} (hx : 0 < x) (hsmall : x ≤ 1 / 3) :
    -3 / (2 * x ^ 2) + 3 / (1 - x) ^ 2 < 0 := by
  have h₁ : 0 < 1 - x := by linarith
  have h₂ : 2 * x ≤ 1 - x := by linarith
  have hs : 2 * x ^ 2 < (1 - x) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h₂) (show 0 ≤ 1 - x + 2 * x by linarith), sq_pos_of_pos hx]
  have hd : 3 / (1 - x) ^ 2 < 3 / (2 * x ^ 2) :=
    div_lt_div_of_pos_left (by norm_num) (by positivity) hs
  rw [neg_div]
  linarith

private theorem endpoint_local_min {α β γ : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ legalRatios) (hp₂ : p.2 = 1)
    (hm : IsMinOn (fun z : ℝ × ℝ => weightedCost α β γ 1 z.1 z.2) legalRatios p) :
    IsLocalMin (fun x => weightedCost α β γ 1 x 1) p.1 := by
  have hright := hp.2.1
  rw [hp₂] at hright
  filter_upwards [Ioo_mem_nhds hp.1 hright] with x hx
  have h := hm (show (x, (1 : ℝ)) ∈ legalRatios from ⟨hx.1, hx.2, le_rfl⟩)
  change weightedCost α β γ 1 p.1 p.2 ≤ weightedCost α β γ 1 x 1 at h
  rw [hp₂] at h
  exact h

/-- At scale one, moving the small total tolerance from the inner reading to the
anchor strictly decreases both the optimal inner ratio and the minimum. -/
theorem weighted_anchor_transfer_at_one {γ η : ℝ} (hγ : 0 < γ) (hη : 0 < η)
    (hη' : η ≤ 1 / 168) :
    let innerOnly := fun z : ℝ × ℝ => weightedCost 0 (γ * η ^ 3) γ 1 z.1 z.2
    let anchorOnly := fun z : ℝ × ℝ => weightedCost (γ * η ^ 3) 0 γ 1 z.1 z.2
    ∀ p ∈ legalRatios, IsMinOn innerOnly legalRatios p →
      ∀ q ∈ legalRatios, IsMinOn anchorOnly legalRatios q →
        q.1 < p.1 ∧ anchorOnly q < innerOnly p := by
  dsimp only
  intro p hp hminp q hq hminq
  let ρ := γ * η ^ 3
  have hρ : 0 < ρ := mul_pos hγ (pow_pos hη 3)
  have ht : (1 : ℝ) ∈ Ioc 0 1 := ⟨zero_lt_one, le_rfl⟩
  have hp₂ : p.2 = 1 :=
    (weighted_outer_endpoint_criterion le_rfl hρ hγ.le).2.1.mpr hγ.le 1 ht p ⟨hp, hminp⟩
  obtain ⟨hq₂, hratio, _⟩ := weighted_vanishing_anchor_estimates hγ hη hη' ht q hq hminq
  have hp₁ : p.1 ∈ Ioo (0 : ℝ) 1 := ⟨hp.1, hp.2.1.trans_le hp.2.2⟩
  have hq₁ : q.1 ∈ Ioo (0 : ℝ) 1 := ⟨hq.1, hq.2.1.trans_le hq.2.2⟩
  have hfirst := hminp hq
  have hsecond := hminq hp
  change weightedCost 0 ρ γ 1 p.1 p.2 ≤ weightedCost 0 ρ γ 1 q.1 q.2 at hfirst
  change weightedCost ρ 0 γ 1 q.1 q.2 ≤ weightedCost ρ 0 γ 1 p.1 p.2 at hsecond
  rw [hp₂, hq₂] at hfirst hsecond
  simp only [anchor_transfer_eq hρ.le le_rfl hγ.le hp₁,
    anchor_transfer_eq hρ.le le_rfl hγ.le hq₁, add_zero] at hsecond
  have hdisc : discount p.1 ≤ discount q.1 := by
    rw [← sub_nonneg]
    apply (mul_nonneg_iff_of_pos_left hρ).mp
    rw [mul_sub]
    linarith
  have hbalance :
      (4 / (1 + Real.sqrt (1 - (1 : ℝ)))) ^ ((1 : ℝ) / 3) ≤ 2 := by
    norm_num only [sub_self, Real.sqrt_zero, add_zero, div_one]
    have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ (3 : ℝ) := by norm_num
    calc (4 : ℝ) ^ ((1 : ℝ) / 3) ≤ (2 ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) :=
          Real.rpow_le_rpow (by norm_num) hpow (by norm_num)
      _ = 2 := by rw [← Real.rpow_mul (by norm_num)]; norm_num
  have hsmall : q.1 / η ≤ 16 := by nlinarith [hratio, hbalance, hη']
  have hqsmall : q.1 ≤ 1 / 3 := by
    have h := (div_le_iff₀ hη).mp hsmall
    linarith
  constructor
  · by_contra! hpq
    rcases hpq.lt_or_eq with hlt | heq
    · exact (not_lt_of_ge hdisc) (discount_antitone hp.1 hlt hqsmall)
    have hpmin := endpoint_local_min hp hp₂ hminp
    have hqmin := endpoint_local_min hq hq₂ hminq
    rw [← heq] at hqmin
    have hinner := (inner_only_differentiable hρ.le hγ.le hp₁).hasDerivAt
    rw [hpmin.deriv_eq_zero] at hinner
    have hd := discount_hasDeriv hp₁
    have hlocal : (fun z => weightedCost ρ 0 γ 1 z 1) =ᶠ[𝓝 p.1]
        (fun z => weightedCost 0 ρ γ 1 z 1 - ρ * discount z) := by
      filter_upwards [Ioo_mem_nhds hp₁.1 hp₁.2] with z hz
      simpa only [add_zero] using anchor_transfer_eq hρ.le le_rfl hγ.le hz
    have hcombine := (hinner.sub (hd.const_mul ρ)).congr_of_eventuallyEq hlocal
    have hz := hcombine.deriv
    rw [hqmin.deriv_eq_zero, zero_sub] at hz
    have hn := discount_deriv_neg hp₁.1 (heq ▸ hqsmall)
    nlinarith [mul_neg_of_pos_of_neg hρ hn]
  · have hp_pos := hp₁.1
    have hp_gap := sub_pos.mpr hp₁.2
    have hdpos : 0 < discount p.1 := by
      unfold discount
      positivity
    change weightedCost ρ 0 γ 1 q.1 q.2 < weightedCost 0 ρ γ 1 p.1 p.2
    rw [hq₂, hp₂, anchor_transfer_eq hρ.le le_rfl hγ.le hq₁]
    simp only [add_zero]
    have hpdisc : 0 < ρ * discount p.1 := mul_pos hρ hdpos
    change weightedCost 0 ρ γ 1 q.1 1 - ρ * discount q.1 <
      weightedCost 0 ρ γ 1 p.1 1
    linarith [mul_le_mul_of_nonneg_left hdisc hρ.le]

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceShare
