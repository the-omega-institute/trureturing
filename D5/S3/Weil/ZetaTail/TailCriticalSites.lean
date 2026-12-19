/- GID: D5/S3/Weil/ZetaTail/TailCriticalSites
   generality: I
   mirror-B: D5/B/S3/Weil/ZetaTail/TailCriticalSites
   mirror-E: none(waiver:noncomputational-measure-construction)
   anchors: []
   utility: none
   digest: The critical logarithmic readout uses a quadratic factor in the number of bands. -/

import D5.S3.Weil.ZetaTail.TailAdaptiveSites

/-! At the critical exponent, use the same error allowance in each logarithmic band. -/

namespace D5.S3.Weil.ZetaTail.TailCriticalSites

open Filter Finset MeasureTheory Set
open D5.S3.Weil.ZetaTail.PositiveOrdinateLaw
open D5.S3.Weil.ZetaTail.TailAnchorDistortion
open D5.S3.Weil.ZetaTail.TailAdaptiveSites (reference_moment_upper)
open D5.S3.Weil.ZetaTail.TailOrdinateBandGrid (construct_ordinate_band_grid)
open D5.S3.Weil.ZeroData.ActualReciprocalSquareBounds (firstLiMass firstLiMass_pos)

private theorem critical_budget_totals {b : ℕ → ℝ} {Y : ℝ} {J : ℕ} (hY : 1 ≤ Y)
    (hBand : ∀ j < J, 1 ≤ b j ∧ b j ≤ Y) :
    let d := fun j => b j / (Y * ((J : ℝ) + 1))
    (∀ j < J, 0 < d j ∧ d j ≤ 1) ∧
      (↑(∑ j ∈ range J, ⌈b j / d j⌉₊) : ℝ) ≤ 2 * Y * ((J : ℝ) + 1) ^ 2 ∧
      (∑ j ∈ range J, d j / b j) ≤ 1 / Y := by
  dsimp only
  let M := (J : ℝ) + 1
  let d (j : ℕ) := b j / (Y * M)
  have hJ : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  have hM : 1 ≤ M := by dsimp [M]; linarith
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  have hDen : 0 < Y * M := mul_pos hY0 hM0
  have hd (j : ℕ) (hj : j < J) : 0 < d j ∧ d j ≤ 1 := by
    have hbj := hBand j hj
    refine ⟨div_pos (zero_lt_one.trans_le hbj.1) hDen, (div_le_one hDen).mpr ?_⟩
    exact hbj.2.trans (le_mul_of_one_le_right hY0.le hM)
  refine ⟨hd, ?_, ?_⟩
  · push_cast
    calc
      _ ≤ ∑ j ∈ range J, (2 * (Y * M)) := by
        apply Finset.sum_le_sum
        intro j hj
        have hb := zero_lt_one.trans_le (hBand j (mem_range.mp hj)).1
        have heq : b j / d j = Y * M := by dsimp [d]; field_simp [hb.ne', hDen.ne']
        rw [heq]
        have hone : 1 ≤ Y * M := hY.trans (le_mul_of_one_le_right hY0.le hM)
        linarith [Nat.ceil_lt_add_one hDen.le]
      _ = (J : ℝ) * (2 * (Y * M)) := by simp
      _ ≤ 2 * Y * ((J : ℝ) + 1) ^ 2 := by
        change (J : ℝ) * (2 * (Y * M)) ≤ 2 * Y * M ^ 2
        simpa only [pow_two, mul_left_comm, mul_comm, mul_assoc] using
          mul_le_mul_of_nonneg_right (show (J : ℝ) ≤ M by dsimp [M]; linarith)
            (show 0 ≤ 2 * (Y * M) by positivity)
  · calc
      _ = ∑ j ∈ range J, 1 / (Y * M) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hb := zero_lt_one.trans_le (hBand j (mem_range.mp hj)).1
        change (b j / (Y * M)) / b j = 1 / (Y * M)
        field_simp [hb.ne', hDen.ne']
      _ = (J : ℝ) / (Y * M) := by simp [div_eq_mul_inv]
      _ ≤ M / (Y * M) :=
        div_le_div_of_nonneg_right (by dsimp [M]; linarith) hDen.le
      _ = 1 / Y := by field_simp [hY0.ne', hM0.ne']

private theorem critical_terminal_height {b Y : ℝ} (hb : 0 < b) (hY : b ≤ Y) :
    let J := ⌈Real.log (Y / b) / Real.log 2⌉₊
    Y ≤ b * (2 : ℝ) ^ J ∧ b * (2 : ℝ) ^ J ≤ 2 * Y ∧
      ∀ j < J, b * (2 : ℝ) ^ j < Y := by
  dsimp only
  let J := ⌈Real.log (Y / b) / Real.log 2⌉₊
  let t := Real.log (Y / b) / Real.log 2
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hY0 := hb.trans_le hY
  have hRatio : 0 < Y / b := div_pos hY0 hb
  have hcompare (j : ℕ) : Real.exp ((j : ℝ) * Real.log 2) = (2 : ℝ) ^ j := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hterminal : Y ≤ b * (2 : ℝ) ^ J := by
    have hj := (div_le_iff₀ hl2).mp (Nat.le_ceil t)
    have h := Real.exp_le_exp.mpr hj
    rw [hcompare, Real.exp_log hRatio] at h
    simpa only [mul_comm] using (div_le_iff₀ hb).mp h
  have hBefore (j : ℕ) (hj : j < J) : b * (2 : ℝ) ^ j < Y := by
    have hj' : (j : ℝ) < t := Nat.lt_ceil.mp hj
    have h := Real.exp_lt_exp.mpr ((lt_div_iff₀ hl2).mp hj')
    rw [hcompare, Real.exp_log hRatio] at h
    simpa only [mul_comm] using (lt_div_iff₀ hb).mp h
  refine ⟨hterminal, ?_, hBefore⟩
  change b * (2 : ℝ) ^ J ≤ 2 * Y
  rcases eq_or_ne J 0 with hzero | hzero
  · rw [hzero, pow_zero, mul_one]
    linarith
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hzero
    have h := hBefore k (by omega)
    rw [hk, pow_succ, ← mul_assoc]
    linarith

open Classical in
private theorem construct_critical_grid {μ : Measure ℝ} {s H Y A B : ℝ}
    (hs : s = 3) (hH : 0 < H) (hsH : s ≤ Real.log H)
    (hY : Real.log H ≤ Y) (hA : 0 < A) (hB : 0 < B)
    (S : Set ℝ) (hS : ∀ᵐ x ∂μ, x ∈ S)
    (hMoment : ∀ t ≥ H, let F := fun x : ℝ => x / Real.log x ^ s
      IntegrableOn F (Ioi t) μ ∧ (∫ x in Ioi t, F x ∂μ) ≤ A * Real.log t ^ (2 - s))
    (hAnchor : ∀ t ≥ H, let F := fun x : ℝ => x / Real.log x ^ s
      ∃ v ∈ S ∩ Ioi t, (∫ x in Ioi t, |F x - F v| ∂μ) ≤ B * Real.log t ^ (2 - s)) :
    let J := ⌈Real.log (Y / Real.log H) / Real.log 2⌉₊
    let F := fun x : ℝ => x / Real.log x ^ s
    ∃ (Q : ℝ → ℝ) (sites : Finset ℝ), Measurable Q ∧
      (∀ x, Q x ∈ sites) ∧ (∀ x ∈ sites, x ∈ S ∩ Ioi H) ∧
      (sites.card : ℝ) ≤ 2 * Y * ((J : ℝ) + 1)^2 + 1 ∧
      (∫ x in Ioi H, |F x - F (Q x)| ∂μ) ≤ (2 * A + B) / Y := by
  dsimp only
  let J := ⌈Real.log (Y / Real.log H) / Real.log 2⌉₊
  let b (j : ℕ) := Real.log H * (2 : ℝ) ^ j
  let d (j : ℕ) := b j / (Y * ((J : ℝ) + 1))
  have hH1 : 1 ≤ Real.log H := by linarith
  have hH0 := zero_lt_one.trans_le hH1
  have hY0 := hH0.trans_le hY
  obtain ⟨hJY, _, hbands⟩ := critical_terminal_height hH0 hY
  have hb (j : ℕ) : 1 ≤ b j := hH1.trans
    (le_mul_of_one_le_right hH0.le (one_le_pow₀ (by norm_num)))
  obtain ⟨hd, hcount, hsum⟩ := critical_budget_totals (b := b) (J := J) (hH1.trans hY)
    (fun j hj => ⟨hb j, (hbands j hj).le⟩)
  obtain ⟨Q, sites, hQ, hvalues, hallowed, hcard, hcost⟩ :=
    construct_ordinate_band_grid J d (by linarith) hH hsH hd S hS hMoment hAnchor
  have hcard0 : sites.card ≤ (∑ j ∈ range J, ⌈b j / d j⌉₊) + 1 := hcard
  have hcard' : (sites.card : ℝ) ≤ (↑(∑ j ∈ range J, ⌈b j / d j⌉₊) : ℝ) + 1 := by
    exact_mod_cast hcard0
  have hp (u : ℝ) (hu : 0 ≤ u) : u ^ (2 - s) = u⁻¹ := by
    rw [show 2 - s = -(1 : ℝ) by linarith, Real.rpow_neg hu, Real.rpow_one]
  have hcentr : (∑ j ∈ range J, d j * b j ^ (2 - s)) ≤ 1 / Y := by
    have heq : (∑ j ∈ range J, d j * b j ^ (2 - s)) = ∑ j ∈ range J, d j / b j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hp _ (zero_le_one.trans (hb j)), div_eq_mul_inv]
    rw [heq]
    exact hsum
  have hout : b J ^ (2 - s) ≤ 1 / Y := by
    rw [hp _ (zero_le_one.trans (hb J)), one_div]
    exact inv_anti₀ hY0 hJY
  refine ⟨Q, sites, hQ, hvalues, hallowed, hcard'.trans (add_le_add_left hcount 1), ?_⟩
  calc
    _ ≤ _ := hcost
    _ ≤ (2 * A) * (1 / Y) + B * (1 / Y) :=
      add_le_add (mul_le_mul_of_nonneg_left hcentr (by positivity))
        (mul_le_mul_of_nonneg_left hout hB.le)
    _ = _ := by ring

/-- The critical readout admits an allowed finite grid with inverse-height error. -/
theorem referenceLaw_tail_critical_sites_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Set ℝ), (∀ᵐ x ∂referenceLaw, x ∈ S) →
      ∀ᶠ H : ℝ in atTop,
        ∀ Y : ℝ, Real.log H ≤ Y →
          let F := fun x : ℝ => x / Real.log x ^ (3 : ℝ)
          let J := ⌈Real.log (Y / Real.log H) / Real.log 2⌉₊
          ∃ (Q : ℝ → ℝ) (sites : Finset ℝ), Measurable Q ∧
            (∀ x, Q x ∈ sites) ∧ (∀ x ∈ sites, x ∈ S ∩ Ioi H) ∧
            (sites.card : ℝ) ≤ C * Y * ((J : ℝ) + 1)^2 + 1 ∧
            (∫ x in Ioi H, |F x - F (Q x)| ∂referenceLaw) ≤ C / Y := by
  let s : ℝ := 3
  have hs : 2 < s := by norm_num [s]
  obtain ⟨A, T₀, hA, _, hMoment⟩ := reference_moment_upper hs
  let E := 5 / (Real.pi * firstLiMass)
  let B := A + E
  let C := max 2 (2 * A + B)
  have hE : 0 < E := by dsimp [E]; positivity [firstLiMass_pos]
  have hB : 0 < B := add_pos hA hE
  have hC : 0 < C := (by norm_num : (0 : ℝ) < 2).trans_le (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro S hS
  obtain ⟨U, hU⟩ := eventually_atTop.mp (referenceLaw_tail_anchor_bounds s hs S hS)
  filter_upwards [eventually_ge_atTop T₀, eventually_ge_atTop U,
    eventually_ge_atTop (Real.exp s)] with H hTH hUH hExp
  intro Y hY
  dsimp only
  have hH := (Real.exp_pos s).trans_le hExp
  have hsH : s ≤ Real.log H := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos s) hExp
  have hAnch (t : ℝ) (ht : H ≤ t) :
      let F := fun x : ℝ => x / Real.log x ^ s
      ∃ v ∈ S ∩ Ioi t,
        (∫ x in Ioi t, |F x - F v| ∂referenceLaw) ≤ B * Real.log t ^ (2 - s) := by
    dsimp only
    obtain ⟨v, hv, hvCost⟩ := (hU t (hUH.trans ht)).2
    have hl : 1 ≤ Real.log t := (by linarith : 1 ≤ s).trans
      (hsH.trans (Real.log_le_log hH ht))
    have hp : Real.log t ^ (1 - s) ≤ Real.log t ^ (2 - s) :=
      Real.rpow_le_rpow_of_exponent_le hl (by linarith)
    refine ⟨v, ⟨hv.1, hv.2.1⟩, hvCost.trans ?_⟩
    calc
      _ ≤ A * Real.log t ^ (2 - s) + E * Real.log t ^ (2 - s) :=
        add_le_add (hMoment t (hTH.trans ht)).2 (mul_le_mul_of_nonneg_left hp hE.le)
      _ = _ := by simp [B, add_mul]
  obtain ⟨Q, sites, hQ, hvalues, hallowed, hcard, hcost⟩ :=
    construct_critical_grid (s := s) rfl hH hsH hY hA hB S hS
      (fun t ht => hMoment t (hTH.trans ht)) hAnch
  have hY0 : 0 ≤ Y := by linarith [hsH.trans hY]
  refine ⟨Q, sites, hQ, hvalues, hallowed, hcard.trans ?_, hcost.trans ?_⟩
  · have hCk : 2 ≤ C := le_max_left _ _
    gcongr
  · exact div_le_div_of_nonneg_right (le_max_right _ _) hY0

end D5.S3.Weil.ZetaTail.TailCriticalSites
