/- GID: D5/S3/Analytic/ShiftedXiPoisson/NymanDepthRemainderComparison
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/NymanDepthRemainderComparison
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Compare the signed resolvent remainders at different positive depths. -/

import D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapMovingDepth
import Mathlib.Algebra.Ring.GeomSum

/-! Relative bounds and uniform Lipschitz estimates for the mixed-rate remainders. -/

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
    {lo : ℝ} (hlo : 0 < lo)
    (hf : ∀ {x y : ℝ}, 0 < x → x ≤ y → 0 ≤ f y ∧ f y ≤ f x ∧
      f x ≤ (y / x) ^ n * f y) :
    ∀ {a b : ℝ}, lo ≤ a → lo ≤ b →
      |f a - f b| ≤ ((n : ℝ) * f lo / lo) * |a - b| := by
  have hordered {a b : ℝ} (ha : lo ≤ a) (hab : a ≤ b) :
      f a - f b ≤ ((n : ℝ) * f lo / lo) * (b - a) := by
    have ha0 : 0 < a := hlo.trans_le ha
    have hb0 : 0 < b := ha0.trans_le hab
    obtain ⟨_, _, hbound⟩ := hf ha0 hab
    have hA : 0 ≤ f a := (hf ha0 le_rfl).1
    let r := a / b
    have hr0 : 0 ≤ r := div_nonneg ha0.le hb0.le
    have hr1 : r ≤ 1 := (div_le_one hb0).mpr hab
    have hscale : r ^ n * f a ≤ f b := calc
      _ ≤ r ^ n * ((b / a) ^ n * f b) :=
        mul_le_mul_of_nonneg_left hbound (pow_nonneg hr0 _)
      _ = f b := by
        rw [← mul_assoc, ← mul_pow]
        have hcancel : r * (b / a) = 1 := by
          dsimp only [r]
          field_simp
        simp [hcancel]
    have hsum : (∑ i ∈ Finset.range n, r ^ i) ≤ (n : ℝ) := by
      calc
        _ ≤ ∑ _i ∈ Finset.range n, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => pow_le_one₀ hr0 hr1
        _ = _ := by simp
    have hdiff : 1 - r ≤ (b - a) / lo := by
      dsimp only [r]
      rw [show 1 - a / b = (b - a) / b by field_simp]
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr hab) hlo (ha.trans hab)
    have hfactor : 1 - r ^ n ≤ (n : ℝ) * ((b - a) / lo) := by
      have heq : 1 - r ^ n = (∑ i ∈ Finset.range n, r ^ i) * (1 - r) := by
        linear_combination geom_sum_mul r n
      rw [heq]
      exact mul_le_mul hsum hdiff (sub_nonneg.mpr hr1) (Nat.cast_nonneg _)
    calc
      _ ≤ (1 - r ^ n) * f a := by linarith only [hscale]
      _ ≤ ((n : ℝ) * ((b - a) / lo)) * f lo :=
        mul_le_mul hfactor (hf hlo ha).2.1 hA (by positivity)
      _ = _ := by ring
  intro a b ha hb
  rcases le_total a b with hab | hba
  · rw [abs_of_nonneg (sub_nonneg.mpr (hf (hlo.trans_le ha) hab).2.1),
      abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
    exact hordered ha hab
  · rw [abs_sub_comm (f a) (f b), abs_sub_comm a b,
      abs_of_nonneg (sub_nonneg.mpr (hf (hlo.trans_le hb) hba).2.1),
      abs_of_nonpos (sub_nonpos.mpr hba), neg_sub]
    exact hordered hb hba

/-- The remainder has a uniform depth modulus on every ray bounded away from zero. -/
theorem depthRemainder_depth_lipschitz (m j : ℕ) {lo s : ℝ}
    (hlo : 0 < lo) (hs : 0 ≤ s) {a b : ℝ} (ha : lo ≤ a) (hb : lo ≤ b) :
    let R (x : ℝ) := depthRemainder m j x s
    |R a - R b| ≤ (((m + j : ℕ) : ℝ) * R lo / lo) * |a - b| := by
  exact relative_bound_to_lipschitz (fun x => depthRemainder m j x s) (m + j) hlo
    (fun h₁ h₂ => depthRemainder_compare h₁ h₂ hs m j) ha hb

/-- The half-line remainder mass has a uniform depth modulus on every ray bounded away from zero. -/
theorem depthRemainderMass_depth_lipschitz (m j : ℕ) {lo : ℝ}
    (hlo : 0 < lo) {a b : ℝ} (ha : lo ≤ a) (hb : lo ≤ b) :
    let J := depthRemainderMass m (j + 1)
    |J a - J b| ≤ (((m + j + 1 : ℕ) : ℝ) * J lo / lo) * |a - b| := by
  exact relative_bound_to_lipschitz (depthRemainderMass m (j + 1)) (m + j + 1) hlo
    (fun h₁ h₂ => depthRemainderMass_compare h₁ h₂ m j) ha hb

end D5.S3.Analytic.ShiftedXiPoisson.NymanDepthRemainderComparison
