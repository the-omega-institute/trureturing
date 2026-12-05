/- GID: D5/S3/Analytic/ShiftedXiPoisson/NymanMovingRadius
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/NymanMovingRadius
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.MeasureTheory.Integral.IntegralEqImproper]
   utility: none
   digest: Bound the integrated finite-gap remainder under dilation of every gap. -/

import D5.S3.Analytic.ShiftedXiPoisson.NymanCriticalPairing

/-! # Gap dilation and moving critical radius -/

namespace D5.S3.Analytic.ShiftedXiPoisson.NymanMovingRadius

open NymanFiniteGapMovingDepth
open NymanHigherGapCorrections (gapRemainder gapRemainder_bounds higherRemainder_integrable
  higherRemainderMass)
open NymanCriticalPairing (finite_gap_series_critical_pairing gapRemainder_eq_positiveRemainder
  positiveRemainder_scale)
open Filter MeasureTheory Set
open scoped Topology

private theorem positiveRemainder_antitoneOn (rates : List ℝ)
    (hr : ∀ rate ∈ rates, 0 ≤ rate) (order : ℕ) :
    AntitoneOn (positiveRemainder rates order) (Ici 0) := by
  induction rates generalizing order with
  | nil =>
    cases order <;> simp [positiveRemainder, reciprocalProduct, AntitoneOn]
  | cons rate rates ih =>
    have hrate := hr rate (List.mem_cons_self ..)
    have htail : ∀ r ∈ rates, 0 ≤ r := fun r h => hr r (List.mem_cons_of_mem _ h)
    induction order with
    | zero =>
      intro s hs t ht hst
      have hs' : 0 ≤ s := hs
      have ht' : 0 ≤ t := ht
      have hi : (1 + t * rate)⁻¹ ≤ (1 + s * rate)⁻¹ :=
        (inv_le_inv₀ (by positivity) (by positivity)).2
          (add_le_add_right (mul_le_mul_of_nonneg_right hst hrate) 1)
      have hrec : reciprocalProduct rates t ≤ reciprocalProduct rates s :=
        by simpa only [positiveRemainder.eq_1] using ih htail 0 hs ht hst
      have hrec0 : 0 ≤ reciprocalProduct rates t :=
        by simpa only [positiveRemainder.eq_1] using positiveRemainder_nonneg rates htail t ht' 0
      simp only [positiveRemainder.eq_1, reciprocalProduct, List.map_cons, List.prod_cons]
      exact mul_le_mul hi hrec hrec0 (by positivity)
    | succ order horder =>
      intro s hs t ht hst
      simp only [positiveRemainder.eq_3]
      exact add_le_add (ih htail (order + 1) hs ht hst)
        (mul_le_mul_of_nonneg_left (horder hs ht hst) hrate)

private theorem depthRemainder_antitoneOn (m j : ℕ) {a : ℝ} (ha : 0 < a) :
    AntitoneOn (depthRemainder m j a) (Ici 0) := by
  intro s hs t ht hst
  exact mul_le_mul_of_nonneg_left
    (positiveRemainder_antitoneOn _ (depthRates_nonneg m ha) j hs ht hst) (by positivity)

private theorem depthRemainder_dilate_bounds (m j : ℕ) {a ρ s : ℝ}
    (ha : 0 < a) (hρ : 0 < ρ) (hs : 0 < s) :
    min 1 ρ⁻¹ * depthRemainder m (j + 1) a s ≤ depthRemainder m (j + 1) a (ρ * s) ∧
      depthRemainder m (j + 1) a (ρ * s) ≤ max 1 ρ⁻¹ * depthRemainder m (j + 1) a s := by
  let R := depthRemainder m (j + 1) a
  have hmono : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → x ≤ y → x * R x ≤ y * R y := by
    intro x y hx hy hxy
    dsimp only [R]
    rw [← depthRemainder_difference m j ha hx, ← depthRemainder_difference m j ha hy]
    exact sub_le_sub_left (depthRemainder_antitoneOn m j ha hx hy hxy) _
  have hρs := mul_pos hρ hs
  by_cases h : ρ ≤ 1
  · have hle : ρ * s ≤ s := mul_le_of_le_one_left hs.le h
    have hR : R s ≤ R (ρ * s) :=
      depthRemainder_antitoneOn m (j + 1) ha hρs.le hs.le hle
    have hi : 1 ≤ ρ⁻¹ := (one_le_inv₀ hρ).2 h
    have hprod := hmono hρs.le hs.le hle
    rw [min_eq_left hi, max_eq_right hi, one_mul]
    refine ⟨hR, ?_⟩
    rw [← div_eq_inv_mul, le_div_iff₀ hρ]
    exact le_of_mul_le_mul_left (by simpa only [mul_comm s, mul_left_comm, mul_assoc]
      using hprod) hs
  · have h₁ : 1 ≤ ρ := le_of_lt (lt_of_not_ge h)
    have hle : s ≤ ρ * s := le_mul_of_one_le_left hs.le h₁
    have hR : R (ρ * s) ≤ R s :=
      depthRemainder_antitoneOn m (j + 1) ha hs.le hρs.le hle
    have hi : ρ⁻¹ ≤ 1 := (inv_le_one₀ hρ).2 h₁
    have hprod := hmono hs.le hρs.le hle
    rw [min_eq_right hi, max_eq_left hi, one_mul]
    refine ⟨?_, hR⟩
    rw [← div_eq_inv_mul, div_le_iff₀ hρ]
    exact le_of_mul_le_mul_left (by simpa only [mul_comm s, mul_left_comm, mul_assoc]
      using hprod) hs

private theorem gapRemainder_dilate (k n : ℕ) (p : Fin (n + 1) → ℝ) {c u : ℝ}
    (hc : 0 < c) (hu : 0 < u) :
    gapRemainder k n (fun i => c * p i) (c * u) = (c ^ 2) ^ k * gapRemainder k n p u := by
  rw [gapRemainder_eq_positiveRemainder k n _ _ (mul_pos hc hu),
    gapRemainder_eq_positiveRemainder k n p u hu]
  have hlist : (List.ofFn fun i => (c * p i) ^ 2) =
      (List.ofFn fun i => (p i) ^ 2).map (c ^ 2 * ·) := by
    simp only [List.map_ofFn, mul_pow]
    rfl
  have hparam : c ^ 2 * ((c * u) ^ 2)⁻¹ = (u ^ 2)⁻¹ := by
    rw [mul_pow, mul_inv_rev]
    field_simp [hc.ne', hu.ne']
  rw [hlist, positiveRemainder_scale, hparam]

/-- Dilation of every gap gives the same exponential factor at all orders,
with comparison factors depending only on the dilation. -/
theorem higherRemainderMass_dilate_bounds (m k n : ℕ) {a c : ℝ} (ha : 0 < a)
    (hc : 0 < c) (p : Fin (n + 1) → ℝ) :
    min c c⁻¹ * (c ^ 2) ^ k * higherRemainderMass m k n a p ≤
      higherRemainderMass m k n a (fun i => c * p i) ∧
    higherRemainderMass m k n a (fun i => c * p i) ≤
      max c c⁻¹ * (c ^ 2) ^ k * higherRemainderMass m k n a p := by
  let p' : Fin (n + 1) → ℝ := fun i => c * p i
  let F (u : ℝ) := gapRemainder k n p u * depthRemainder m (n + k + 1) a (u ^ 2)
  let G (u : ℝ) := gapRemainder k n p' u * depthRemainder m (n + k + 1) a (u ^ 2)
  let w := (c ^ 2) ^ k
  let lo := min 1 (c ^ 2)⁻¹
  let hi := max 1 (c ^ 2)⁻¹
  have hI : IntegrableOn F (Ioi (0 : ℝ)) := higherRemainder_integrable m k n ha p
  have hIG : IntegrableOn (fun u => G (c * u)) (Ioi (0 : ℝ)) :=
    (integrableOn_Ioi_comp_mul_left_iff G 0 hc).2 (by
      simpa only [mul_zero] using higherRemainder_integrable m k n ha p')
  have hpoint {u : ℝ} (hu : 0 < u) :
      (lo * w) * F u ≤ G (c * u) ∧ G (c * u) ≤ (hi * w) * F u := by
    have hg := (gapRemainder_bounds k n p hu).1
    have ⟨hl, hh⟩ := depthRemainder_dilate_bounds m (n + k) ha
      (show 0 < c ^ 2 by positivity) (sq_pos_of_pos hu)
    have heq : G (c * u) = (w * gapRemainder k n p u) *
        depthRemainder m (n + k + 1) a (c ^ 2 * u ^ 2) := by
      dsimp only [G, w]
      rw [gapRemainder_dilate k n p hc hu, mul_pow]
    rw [heq]
    have hwg : 0 ≤ w * gapRemainder k n p u := mul_nonneg (by dsimp [w]; positivity) hg
    constructor
    · convert mul_le_mul_of_nonneg_left hl hwg using 1
      dsimp only [F, lo]
      ring
    · convert mul_le_mul_of_nonneg_left hh hwg using 1
      dsimp only [F, hi]
      ring
  have hlow := integral_mono_ae (hI.const_mul (lo * w)) hIG (by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
    exact (hpoint (mem_Ioi.mp hu)).1)
  have hhigh := integral_mono_ae hIG (hI.const_mul (hi * w)) (by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
    exact (hpoint (mem_Ioi.mp hu)).2)
  rw [integral_const_mul] at hlow hhigh
  have hcInt : c * (∫ u in Ioi (0 : ℝ), G (c * u)) = ∫ u in Ioi (0 : ℝ), G u := by
    simpa only [smul_eq_mul, mul_zero] using integral_comp_mul_left_Ioi' G 0 hc
  have hlow' := mul_le_mul_of_nonneg_left hlow (show 0 ≤ (4 / Real.pi) * c by positivity)
  have hhigh' := mul_le_mul_of_nonneg_left hhigh (show 0 ≤ (4 / Real.pi) * c by positivity)
  have hinv : c * (c ^ 2)⁻¹ = c⁻¹ := by field_simp [hc.ne'] <;> ring
  have hlo : c * lo = min c c⁻¹ := by
    rw [show lo = min 1 (c ^ 2)⁻¹ from rfl, mul_min_of_nonneg _ _ hc.le, mul_one, hinv]
  have hhi : c * hi = max c c⁻¹ := by
    rw [show hi = max 1 (c ^ 2)⁻¹ from rfl, mul_max_of_nonneg _ _ hc.le, mul_one, hinv]
  change min c c⁻¹ * w * ((4 / Real.pi) * ∫ u in Ioi (0 : ℝ), F u) ≤
      (4 / Real.pi) * (∫ u in Ioi (0 : ℝ), G u) ∧
    (4 / Real.pi) * (∫ u in Ioi (0 : ℝ), G u) ≤
      max c c⁻¹ * w * ((4 / Real.pi) * ∫ u in Ioi (0 : ℝ), F u)
  rw [← hcInt, ← hlo, ← hhi]
  constructor
  · convert hlow' using 1 <;> ring
  · convert hhigh' using 1 <;> ring

/-- At a fixed critical gap shape, the same normalized limit holds along every sequence
of positive dilations tending to one. -/
theorem higherRemainderMass_moving_critical_limit (m n : ℕ) {a : ℝ}
    (ha : 0 < a) (p : Fin (n + 1) → ℝ) {b v : ℝ} (hcrit : b * v = 1)
    (d g : ℕ) {depthTail gapTail : List ℝ}
    (hdepth : (depthRates m a).Perm (List.replicate (d + 1) b ++ depthTail))
    (hgap : (List.ofFn fun i => (p i) ^ 2).Perm (List.replicate (g + 1) v ++ gapTail))
    (hdt : ∀ r ∈ depthTail, r < b) (hgt : ∀ r ∈ gapTail, r < v)
    (u : ℕ → ℝ) (hu : ∀ k, 0 < u k) (hlim : Tendsto u atTop (𝓝 1)) :
    let C := (a ^ m)⁻¹ * b ^ (n + 1) *
      reciprocalProduct (depthTail.map (· / b)) (-1) *
      reciprocalProduct (gapTail.map (· / v)) (-1) /
      (Real.sqrt b * (d.factorial : ℝ) * (g.factorial : ℝ))
    Tendsto (fun k : ℕ => higherRemainderMass m k n a (fun i => u k * p i) /
      (((u k) ^ 2) ^ k * (k : ℝ) ^ (d + g))) atTop (𝓝 C) := by
  dsimp only
  have hgap_nonneg : ∀ r ∈ List.ofFn (fun i => (p i) ^ 2), 0 ≤ r := by
    intro r hr
    obtain ⟨i, hi⟩ := (List.mem_ofFn' (fun i => (p i) ^ 2) r).mp hr
    rw [← hi]
    exact sq_nonneg (p i)
  have hv : 0 ≤ v := hgap_nonneg v (hgap.mem_iff.mpr (by simp [List.replicate_succ]))
  have hb : 0 < b := pos_of_mul_pos_left (hcrit ▸ zero_lt_one) hv
  have hdepth_tail : ∀ r ∈ depthTail, 0 ≤ r ∧ r < b := by
    intro r hr
    exact ⟨depthRates_nonneg m ha r (hdepth.mem_iff.mpr (List.mem_append.mpr (Or.inr hr))),
      hdt r hr⟩
  have hgap_tail : ∀ r ∈ gapTail, 0 ≤ r ∧ r < v := by
    intro r hr
    exact ⟨hgap_nonneg r (hgap.mem_iff.mpr (List.mem_append.mpr (Or.inr hr))), hgt r hr⟩
  have hbase := (finite_gap_series_critical_pairing m n ha p hb hcrit d g
    hdepth hgap hdepth_tail hgap_tail).2.1
  have hinv : Tendsto (fun k => (u k)⁻¹) atTop (𝓝 1) := by
    simpa only [inv_one] using hlim.inv₀ one_ne_zero
  have hmin : Tendsto (fun k => min (u k) (u k)⁻¹) atTop (𝓝 1) := by
    simpa only [min_self] using hlim.min hinv
  have hmax : Tendsto (fun k => max (u k) (u k)⁻¹) atTop (𝓝 1) := by
    simpa only [max_self] using hlim.max hinv
  have hlo := hmin.mul hbase
  have hhi := hmax.mul hbase
  simp only [one_mul] at hlo hhi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    have hbnd := (higherRemainderMass_dilate_bounds m k n ha (hu k) p).1
    have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk
    have hden : 0 < ((u k) ^ 2) ^ k * (k : ℝ) ^ (d + g) :=
      mul_pos (pow_pos (pow_pos (hu k) 2) k) (pow_pos hk0 _)
    have h := div_le_div_of_nonneg_right hbnd hden.le
    convert h using 1
    · field_simp [(hu k).ne', hk0.ne']
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    have hbnd := (higherRemainderMass_dilate_bounds m k n ha (hu k) p).2
    have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk
    have hden : 0 < ((u k) ^ 2) ^ k * (k : ℝ) ^ (d + g) :=
      mul_pos (pow_pos (pow_pos (hu k) 2) k) (pow_pos hk0 _)
    have h := div_le_div_of_nonneg_right hbnd hden.le
    convert h using 1
    · field_simp [(hu k).ne', hk0.ne']

end D5.S3.Analytic.ShiftedXiPoisson.NymanMovingRadius
