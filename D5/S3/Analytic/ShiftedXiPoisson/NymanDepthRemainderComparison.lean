/- GID: D5/S3/Analytic/ShiftedXiPoisson/NymanDepthRemainderComparison
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/NymanDepthRemainderComparison
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Compare the signed resolvent remainders at different positive depths. -/

import D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapMovingDepth
import Mathlib.Algebra.Ring.GeomSum

set_option autoImplicit false

open MeasureTheory Set

namespace D5.S3.Analytic.ShiftedXiPoisson.NymanDepthRemainderComparison

open NymanFiniteGapMovingDepth
  (depthRemainder depthRemainderMass integrable_depthRemainder positiveRemainder reciprocalProduct)

private noncomputable def depthPart (m j : ℕ) (a s : ℝ) : ℝ :=
  (a ^ m)⁻¹ * positiveRemainder (List.replicate m a⁻¹) j s

private theorem depthPart_zero_order (m : ℕ) {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s) :
    depthPart m 0 a s = ((a + s)⁻¹) ^ m := by
  unfold depthPart
  rw [positiveRemainder]
  simp only [reciprocalProduct, List.map_replicate, List.prod_replicate, ← inv_pow, ← mul_pow,
    ← mul_inv]
  have h : a * (1 + s * a⁻¹) = a + s := by
    field_simp [ha.ne']
  rw [h]

private theorem depthPart_succ (m j : ℕ) (a s : ℝ) :
    depthPart (m + 1) (j + 1) a s =
      a⁻¹ * (depthPart m (j + 1) a s + depthPart (m + 1) j a s) := by
  unfold depthPart
  rw [List.replicate_succ, positiveRemainder]
  simp only [pow_succ, mul_inv]
  ring

private theorem depthPart_compare {a b s : ℝ} (ha : 0 < a) (hab : a ≤ b) (hs : 0 ≤ s) :
    ∀ m j : ℕ, 0 ≤ depthPart m j b s ∧ depthPart m j b s ≤ depthPart m j a s ∧
      depthPart m j a s ≤ (b / a) ^ (m + j) * depthPart m j b s := by
  have hb : 0 < b := ha.trans_le hab
  have harec : 0 ≤ a⁻¹ := inv_nonneg.mpr ha.le
  have hbrec : 0 ≤ b⁻¹ := inv_nonneg.mpr hb.le
  have hba : b⁻¹ ≤ a⁻¹ := inv_anti₀ ha hab
  have hr : 1 ≤ b / a := (one_le_div ha).mpr hab
  have hr0 : 0 ≤ b / a := zero_le_one.trans hr
  have hscale : a⁻¹ = (b / a) * b⁻¹ := by field_simp
  intro m
  induction m with
  | zero =>
    intro j
    cases j <;> simp [depthPart, positiveRemainder, reciprocalProduct]
  | succ m ih =>
    intro j
    induction j with
    | zero =>
      simp only [depthPart_zero_order _ ha hs, depthPart_zero_order _ hb hs, Nat.add_zero]
      have hsa : 0 < a + s := ha.trans_le (le_add_of_nonneg_right hs)
      have hsb : 0 < b + s := hb.trans_le (le_add_of_nonneg_right hs)
      have hlow : (b + s)⁻¹ ≤ (a + s)⁻¹ := inv_anti₀ hsa (add_le_add_left hab s)
      have hup : (a + s)⁻¹ ≤ (b / a) * (b + s)⁻¹ := by
        rw [inv_eq_one_div (a + s), inv_eq_one_div (b + s), mul_one_div]
        apply (div_le_div_iff₀ hsa hsb).2
        rw [div_mul_eq_mul_div, le_div_iff₀ ha]
        nlinarith [mul_nonneg (sub_nonneg.mpr hab) hs]
      exact ⟨by positivity, pow_le_pow_left₀ (inv_nonneg.mpr hsb.le) hlow _,
        by rw [← mul_pow]; exact pow_le_pow_left₀ (inv_nonneg.mpr hsa.le) hup _⟩
    | succ j hj =>
      obtain ⟨hB, hL, hU⟩ := ih (j + 1)
      obtain ⟨hB', hL', hU'⟩ := hj
      rw [depthPart_succ, depthPart_succ]
      refine ⟨mul_nonneg hbrec (add_nonneg hB hB'),
        mul_le_mul hba (add_le_add hL hL') (add_nonneg hB hB') harec, ?_⟩
      have hexp : m + 1 + j = m + (j + 1) := by omega
      rw [hexp] at hU'
      calc
        _ ≤ a⁻¹ * ((b / a) ^ (m + (j + 1)) *
            (depthPart m (j + 1) b s + depthPart (m + 1) j b s)) := by
          simpa only [mul_add] using mul_le_mul_of_nonneg_left (add_le_add hU hU') harec
        _ = _ := by
          rw [hscale, show m + 1 + (j + 1) = (m + (j + 1)) + 1 by omega, pow_succ]
          ring


private noncomputable def unitDepthPart (k m j : ℕ) (a s : ℝ) : ℝ :=
  (a ^ m)⁻¹ * positiveRemainder (List.replicate k 1 ++ List.replicate m a⁻¹) j s

private theorem unitDepthPart_zero_order (k m : ℕ) (a s : ℝ) :
    unitDepthPart (k + 1) m 0 a s = (1 + s)⁻¹ * unitDepthPart k m 0 a s := by
  simp only [unitDepthPart, List.replicate_succ, List.cons_append, positiveRemainder,
    reciprocalProduct, List.map_cons, List.prod_cons, mul_one]
  ring

private theorem unitDepthPart_succ (k m j : ℕ) (a s : ℝ) :
    unitDepthPart (k + 1) m (j + 1) a s =
      unitDepthPart k m (j + 1) a s + unitDepthPart (k + 1) m j a s := by
  simp only [unitDepthPart, List.replicate_succ, List.cons_append, positiveRemainder, one_mul, mul_add]

private theorem unitDepthPart_compare {a b s : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hs : 0 ≤ s) (m : ℕ) :
    ∀ k j : ℕ, 0 ≤ unitDepthPart k m j b s ∧
      unitDepthPart k m j b s ≤ unitDepthPart k m j a s ∧
      unitDepthPart k m j a s ≤ (b / a) ^ (m + j) * unitDepthPart k m j b s := by
  have hr : 1 ≤ b / a := (one_le_div ha).mpr hab
  intro k
  induction k with
  | zero =>
    simpa only [unitDepthPart, List.replicate_zero, List.nil_append, depthPart]
      using depthPart_compare ha hab hs m
  | succ k ih =>
    intro j
    induction j with
    | zero =>
      obtain ⟨hB, hL, hU⟩ := ih 0
      have hweight : 0 ≤ (1 + s)⁻¹ := by positivity
      rw [unitDepthPart_zero_order, unitDepthPart_zero_order]
      refine ⟨mul_nonneg hweight hB, mul_le_mul_of_nonneg_left hL hweight, ?_⟩
      simpa only [mul_left_comm ((1 + s)⁻¹)] using mul_le_mul_of_nonneg_left hU hweight
    | succ j hj =>
      obtain ⟨hB, hL, hU⟩ := ih (j + 1)
      obtain ⟨hB', hL', hU'⟩ := hj
      have hU'' := hU'.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hr (show m + j ≤ m + (j + 1) by omega)) hB')
      rw [unitDepthPart_succ, unitDepthPart_succ]
      exact ⟨add_nonneg hB hB', add_le_add hL hL',
        by simpa only [mul_add] using add_le_add hU hU''⟩

/-- The positive Taylor remainder decreases with depth with an explicit relative bound. -/
theorem depthRemainder_compare {a b s : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hs : 0 ≤ s) (m j : ℕ) :
    0 ≤ depthRemainder m j b s ∧ depthRemainder m j b s ≤ depthRemainder m j a s ∧
      depthRemainder m j a s ≤ (b / a) ^ (m + j) * depthRemainder m j b s := by
  exact unitDepthPart_compare ha hab hs m 2 j

/-- The depth comparison transfers to the half-line remainder masses. -/
theorem depthRemainderMass_compare {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (m j : ℕ) :
    let J := depthRemainderMass m (j + 1)
    0 ≤ J b ∧ J b ≤ J a ∧ J a ≤ (b / a) ^ (m + j + 1) * J b := by
  dsimp only
  have hb : 0 < b := ha.trans_le hab
  let scale := (b / a) ^ (m + (j + 1))
  let weight : ℝ := 4 / Real.pi
  let Ra (u : ℝ) := depthRemainder m (j + 1) a (u ^ 2)
  let Rb (u : ℝ) := depthRemainder m (j + 1) b (u ^ 2)
  have hRa : IntegrableOn Ra (Ioi 0) := integrable_depthRemainder m j ha
  have hRb : IntegrableOn Rb (Ioi 0) := integrable_depthRemainder m j hb
  have hR (u : ℝ) : 0 ≤ Rb u ∧ Rb u ≤ Ra u ∧ Ra u ≤ scale * Rb u :=
    depthRemainder_compare ha hab (sq_nonneg u) m (j + 1)
  have hweight : 0 ≤ weight := by positivity
  have hlo := setIntegral_mono_on hRb hRa measurableSet_Ioi (fun u _ => (hR u).2.1)
  have hhi := setIntegral_mono_on hRa (hRb.const_mul scale) measurableSet_Ioi
    (fun u _ => (hR u).2.2)
  rw [integral_const_mul] at hhi
  change 0 ≤ weight * (∫ u in Ioi 0, Rb u) ∧
    weight * (∫ u in Ioi 0, Rb u) ≤ weight * (∫ u in Ioi 0, Ra u) ∧
    weight * (∫ u in Ioi 0, Ra u) ≤ _ * (weight * (∫ u in Ioi 0, Rb u))
  refine ⟨mul_nonneg hweight (setIntegral_nonneg measurableSet_Ioi fun u _ => (hR u).1),
    mul_le_mul_of_nonneg_left hlo hweight, ?_⟩
  rw [show m + j + 1 = m + (j + 1) by omega, ← show scale = (b / a) ^ (m + (j + 1)) by rfl]
  simpa only [mul_left_comm weight] using mul_le_mul_of_nonneg_left hhi hweight


private theorem relative_bound_to_lipschitz (f : ℝ → ℝ) (n : ℕ)
    {lo hi : ℝ} (hlo : 0 < lo)
    (hf : ∀ {x y : ℝ}, 0 < x → x ≤ y → 0 ≤ f y ∧ f y ≤ f x ∧
      f x ≤ (y / x) ^ n * f y) :
    ∀ {a b : ℝ}, a ∈ Icc lo hi → b ∈ Icc lo hi →
      |f a - f b| ≤ ((n : ℝ) * (hi / lo) ^ n * f lo / lo) * |a - b| := by
  have hordered {a b : ℝ} (ha : a ∈ Icc lo hi) (hb : b ∈ Icc lo hi) (hab : a ≤ b) :
      f a - f b ≤ ((n : ℝ) * (hi / lo) ^ n * f lo / lo) * (b - a) := by
    have ha0 : 0 < a := hlo.trans_le ha.1
    obtain ⟨hB, _, hU⟩ := hf ha0 hab
    have hbase : f b ≤ f lo := (hf hlo hb.1).2.1
    have hr : 1 ≤ b / a := (one_le_div ha0).mpr hab
    have hR : 1 ≤ hi / lo := (one_le_div hlo).mpr (ha.1.trans ha.2)
    have hrR : b / a ≤ hi / lo := calc
      b / a ≤ hi / a := div_le_div_of_nonneg_right hb.2 ha0.le
      _ ≤ hi / lo := div_le_div_of_nonneg_left
        (hlo.le.trans (ha.1.trans ha.2)) hlo ha.1
    have hsum : (∑ i ∈ Finset.range n, (b / a) ^ i) ≤ (n : ℝ) * (hi / lo) ^ n := by
      calc
        _ ≤ ∑ _i ∈ Finset.range n, (hi / lo) ^ n :=
          Finset.sum_le_sum fun i hi' =>
            (pow_le_pow_left₀ (zero_le_one.trans hr) hrR i).trans
              (pow_le_pow_right₀ hR (Finset.mem_range.mp hi').le)
        _ = _ := by simp
    have hdiff : b / a - 1 ≤ (b - a) / lo := by
      rw [div_sub_one ha0.ne']
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr hab) hlo ha.1
    have hfactor : (b / a) ^ n - 1 ≤ ((n : ℝ) * (hi / lo) ^ n) * ((b - a) / lo) := by
      rw [← geom_sum_mul]
      exact mul_le_mul hsum hdiff (sub_nonneg.mpr hr) (by positivity)
    calc
      _ ≤ ((b / a) ^ n - 1) * f b := by linarith only [hU]
      _ ≤ ((n : ℝ) * (hi / lo) ^ n * ((b - a) / lo)) * f lo :=
        mul_le_mul hfactor hbase hB (by positivity)
      _ = _ := by ring
  intro a b ha hb
  rcases le_total a b with hab | hba
  · rw [abs_of_nonneg (sub_nonneg.mpr (hf (hlo.trans_le ha.1) hab).2.1),
      abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
    exact hordered ha hb hab
  · rw [abs_sub_comm (f a) (f b), abs_sub_comm a b,
      abs_of_nonneg (sub_nonneg.mpr (hf (hlo.trans_le hb.1) hba).2.1),
      abs_of_nonpos (sub_nonpos.mpr hba), neg_sub]
    exact hordered hb ha hba

/-- The remainder has a uniform depth modulus on each closed positive interval. -/
theorem depthRemainder_depth_lipschitz (m j : ℕ) {lo hi s : ℝ}
    (hlo : 0 < lo) (hs : 0 ≤ s) {a b : ℝ} (ha : a ∈ Icc lo hi) (hb : b ∈ Icc lo hi) :
    let R (x : ℝ) := depthRemainder m j x s
    |R a - R b| ≤ (((m + j : ℕ) : ℝ) * (hi / lo) ^ (m + j) * R lo / lo) * |a - b| := by
  exact relative_bound_to_lipschitz (fun x => depthRemainder m j x s) (m + j) hlo
    (fun h₁ h₂ => depthRemainder_compare h₁ h₂ hs m j) ha hb

/-- The half-line remainder mass has a uniform depth modulus on each closed positive interval. -/
theorem depthRemainderMass_depth_lipschitz (m j : ℕ) {lo hi : ℝ}
    (hlo : 0 < lo) {a b : ℝ} (ha : a ∈ Icc lo hi) (hb : b ∈ Icc lo hi) :
    let J := depthRemainderMass m (j + 1)
    |J a - J b| ≤ (((m + j + 1 : ℕ) : ℝ) * (hi / lo) ^ (m + j + 1) * J lo / lo) * |a - b| := by
  exact relative_bound_to_lipschitz (depthRemainderMass m (j + 1)) (m + j + 1) hlo
    (fun h₁ h₂ => depthRemainderMass_compare h₁ h₂ m j) ha hb

end D5.S3.Analytic.ShiftedXiPoisson.NymanDepthRemainderComparison
