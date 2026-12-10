/- GID: D5/S1/Dynamics/Recurrence/VasilyevCyclesAndDivergence
   generality: I
   mirror-B: D5/B/S1/Dynamics/Recurrence/VasilyevCyclesAndDivergence
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: One positive-integer set has infinitely many cycles and an orbit tending to infinity. -/

import D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.Arithmetic
import D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.Avoidance
import D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.Cycles

/-! Vasilyev's Question 7.3. The same upper convergent yields a return window and bounds the
number of starts in that window whose walks meet the all-up orbit of one. -/

set_option autoImplicit false

namespace D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence

open D5.S1.Dynamics.Recurrence.VasilyevForceDivergenceRefutation
open Function

private theorem count_margin {δ s E l h : ℝ} (hδ : 0 < δ)
    (hsmall : δ ≤ 1 / 1000000) (hsδ : s * δ ≤ (1001 / 1000) * Real.log upFactor)
    (hsE : s * E ≤ 1001 / 1000) (hlh : l ≤ h) (hL : 2 < startLower / δ)
    (hwidth : (h - l) * Real.log upFactor ≤
      (startUpper / δ - startLower / δ + 2) / (startLower / δ - 1)) :
    s * (h - l) + s * E + 5 < (15 / 16) * (startUpper / δ - startLower / δ) := by
  have hden : 0 < startLower / δ - 1 := by linarith only [hL]
  have hscale : (startUpper / δ - startLower / δ + 2) / (startLower / δ - 1) =
      (1 / 100 + 2 * δ) / (27 / 25 - δ) := by
    have hden' : 0 < (27 / 25 : ℝ) - δ := by linarith only [hsmall]
    apply (div_eq_div_iff hden.ne' hden'.ne').mpr
    field_simp [hδ.ne']
    ring
  have hlength : (s * (h - l)) * δ ≤
      (1001 / 1000) * (1 / 100 + 2 * δ) / (27 / 25 - δ) := by
    calc
      (s * (h - l)) * δ = (s * δ) * (h - l) := by ring
      _ ≤ ((1001 / 1000) * Real.log upFactor) * (h - l) :=
        mul_le_mul_of_nonneg_right hsδ (sub_nonneg.mpr hlh)
      _ = (1001 / 1000) * ((h - l) * Real.log upFactor) := by ring
      _ ≤ _ := by
        rw [hscale] at hwidth
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hwidth (by norm_num)
  have herror := mul_le_mul_of_nonneg_right hsE hδ.le
  have htarget : ((15 / 16) * (startUpper / δ - startLower / δ)) * δ =
      (15 / 1600 : ℝ) := by
    field_simp [hδ.ne']
    ring
  apply lt_of_mul_lt_mul_right _ hδ.le
  rw [htarget, add_mul, add_mul]
  linarith only [hlength, herror, hδ, preregistered_numeric_margin hδ hsmall]

/-- One upper convergent with the reviewed scale bounds supplies a return
above the threshold, with both runs disjoint from the all-up orbit of 1. -/
private theorem avoiding_return_of_scale_bounds (B : ℕ) (c : UpperConvergent)
    (hr : 4 ≤ c.r) (hsmall : c.deficit ≤ 1 / 1000000)
    (hsδ : (c.s : ℝ) * c.deficit ≤ (1001 / 1000) * Real.log upFactor)
    (hsE : (c.s : ℝ) * ((c.s : ℝ) * rotationTheta - c.r) ≤ 1001 / 1000)
    (hE : 0 ≤ (c.s : ℝ) * rotationTheta - c.r)
    (hL : max (B : ℝ) 2 < startLower / c.deficit)
    (hLH : startLower / c.deficit ≤ startUpper / c.deficit)
    (hgap : startUpper / c.deficit < upFactor * (startLower / c.deficit - 1)) :
    Nonempty (AvoidingReturn B) := by
  classical
  let δ := c.deficit
  let L := startLower / δ
  let H := startUpper / δ
  have hδ : 0 < δ := c.deficit_pos_le.1
  have hB : (B : ℝ) < L := (le_max_left _ _).trans_lt hL
  have hL2 : 2 < L := (le_max_right _ _).trans_lt hL
  have hH : 0 < H := by linarith only [hL2, hLH]
  have hUpGap : H < upFactor * L := by
    apply hgap.trans
    exact mul_lt_mul_of_pos_left (by linarith) (by norm_num)
  obtain ⟨i₀, _, _, hlh, hwidth, hwindow⟩ := moving_logarithmic_window hH hLH hgap
  let Y : ℝ := (U^[i₀] 1 : ℕ)
  let l := Real.log ((L - 1) / (Y + 1)) / Real.log upFactor
  let h := Real.log (H / Y) / Real.log upFactor
  change l ≤ h at hlh
  have eligible (x : ℤ) (hx : x ∈ eligibleStarts L H) :
      (x.toNat : ℤ) = x ∧ L ≤ (x.toNat : ℝ) ∧ (x.toNat : ℝ) ≤ H ∧ ¬ 16 ∣ x.toNat := by
    obtain ⟨hxlo, hxhi, hxnd⟩ := mem_eligibleStarts.mp hx
    have hxR : 0 ≤ (x : ℝ) := by linarith only [hxlo, hL2]
    have hx0 : 0 ≤ x := by exact_mod_cast hxR
    have hxZ : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hx0
    have hxN : (x.toNat : ℝ) = (x : ℝ) := by exact_mod_cast hxZ
    refine ⟨hxZ, hxN ▸ hxlo, hxN ▸ hxhi, ?_⟩
    intro hd
    apply hxnd
    rw [← hxZ]
    exact_mod_cast hd
  have positive {n : ℕ} (hn : L ≤ (n : ℝ)) : 0 < n := by
    have : 0 < (n : ℝ) := by linarith only [hn, hL2]
    exact_mod_cast this
  have returns (x : ℤ) (hx : x ∈ eligibleStarts L H) :
      D^[c.s] (U^[c.r] x.toNat) = x.toNat := by
    obtain ⟨_, hlo, hhi, hnd⟩ := eligible x hx
    exact candidate_returns hr (positive hlo) hnd hδ hsmall rfl hlo hhi
  let upBad (x : ℤ) := x.toNat ∈ allUp
  let downBad (x : ℤ) := ∃ j ≤ c.s, D^[j] (U^[c.r] x.toNat) ∈ allUp
  let charges (x k : ℤ) := ∃ a : ℕ, (a : ℤ) = k ∧ ∃ y ∈ allUp, D^[a] y = x.toNat
  have hup : ∀ x ∈ eligibleStarts L H, ∀ y ∈ eligibleStarts L H, upBad x → upBad y → x = y := by
    intro x hx y hy hxb hyb
    obtain ⟨hxZ, hxlo, hxhi, _⟩ := eligible x hx
    obtain ⟨hyZ, hylo, hyhi, _⟩ := eligible y hy
    have he := allUp_unique_of_ratio hUpGap hxb hyb hxlo hxhi hylo hyhi
    rw [← hxZ, ← hyZ, he]
  have hcharge : ∀ x ∈ eligibleStarts L H, downBad x →
      ∃ k ∈ insert (c.s : ℤ) (rotationHits c.s rotationTheta l h), charges x k := by
    intro x hx
    rintro ⟨j, hj, hy⟩
    let k := c.s - j
    let y := D^[j] (U^[c.r] x.toNat)
    have hhit : D^[k] y = x.toNat := by
      dsimp only [y]
      rw [← iterate_add_apply, Nat.sub_add_cancel hj]
      exact returns x hx
    refine ⟨(k : ℤ), ?_, k, rfl, y, hy, hhit⟩
    by_cases he : k = c.s
    · rw [he]
      exact Finset.mem_insert_self _ _
    · have hks : k < c.s := lt_of_le_of_ne (Nat.sub_le _ _) he
      obtain ⟨i, hi⟩ := hy
      obtain ⟨_, hxlo, hxhi, _⟩ := eligible x hx
      change U^[i] 1 = y at hi
      rw [← hi] at hhit
      obtain ⟨_, _, _, hlo, hhi⟩ := hwindow i k x.toNat hxlo hxhi hhit
      apply Finset.mem_insert_of_mem
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Ico.mpr ⟨by exact_mod_cast Nat.zero_le k, by exact_mod_cast hks⟩,
        ((i - i₀ : ℕ) : ℤ), ?_⟩
      push_cast
      exact ⟨hlo, hhi⟩
  have hunique : ∀ x ∈ eligibleStarts L H, ∀ y ∈ eligibleStarts L H,
      ∀ k, charges x k → charges y k → x = y := by
    intro x hx y hy k
    rintro ⟨a, ha, hxa⟩ ⟨b, hb, hyb⟩
    have hab : a = b := by exact_mod_cast ha.trans hb.symm
    subst b
    obtain ⟨hxZ, hxlo, hxhi, _⟩ := eligible x hx
    obtain ⟨hyZ, hylo, hyhi, _⟩ := eligible y hy
    have he := down_charge_unique hgap (positive hxlo) (positive hylo)
      hxlo hxhi hylo hyhi hxa hyb
    rw [← hxZ, ← hyZ, he]
  have hstrict := count_margin hδ hsmall hsδ hsE hlh hL2 hwidth
  have hs : (0 : ℤ) < c.s := by exact_mod_cast c.s_pos
  obtain ⟨x, hx, hxu, hxd⟩ := eligible_survives hLH hs c.bezout hlh
    (by simpa only [Int.cast_natCast] using hE)
    (by simpa only [Int.cast_natCast] using hstrict) upBad downBad hup charges hcharge hunique
  obtain ⟨_, hxlo, _, _⟩ := eligible x hx
  refine ⟨⟨x.toNat, c.r, c.s, ?_, ?_, c.r_pos, c.s_pos, returns x hx, ?_, ?_⟩⟩
  · exact_mod_cast hB.trans_le hxlo
  · exact_mod_cast (hL2.le.trans hxlo)
  · intro i _ hm
    exact hxu (allUp_of_iterate_mem i (positive hxlo) hm)
  · intro j hj hm
    exact hxd ⟨j, hj, hm⟩

/-- The full dynamical conclusion from one convergent at each threshold. -/
private theorem question73_of_scale_bounds
    (hscale : ∀ B : ℕ, ∃ c : UpperConvergent,
      4 ≤ c.r ∧ c.deficit ≤ 1 / 1000000 ∧
      (c.s : ℝ) * c.deficit ≤ (1001 / 1000) * Real.log upFactor ∧
      (c.s : ℝ) * ((c.s : ℝ) * rotationTheta - c.r) ≤ 1001 / 1000 ∧
      0 ≤ (c.s : ℝ) * rotationTheta - c.r ∧
      max (B : ℝ) 2 < startLower / c.deficit ∧
      startLower / c.deficit ≤ startUpper / c.deficit ∧
      startUpper / c.deficit < upFactor * (startLower / c.deficit - 1)) :
    Question73 := by
  apply question73_of_avoiding_returns
  intro B
  obtain ⟨c, hr, hsmall, hsδ, hsE, hE, hL, hLH, hgap⟩ := hscale B
  exact avoiding_return_of_scale_bounds B c hr hsmall hsδ hsE hE hL hLH hgap

open D5.S1.Dynamics.Recurrence.VasilyevForceDivergenceRefutation
open Filter Function

/-- For every threshold, a sufficiently large upper convergent gives the
start interval and both error bounds used by the finite avoidance count. -/
private theorem exists_upperConvergent_with_scale_bounds (B : ℕ) :
    ∃ c : UpperConvergent,
      4 ≤ c.r ∧ c.deficit ≤ 1 / 1000000 ∧
      (c.s : ℝ) * c.deficit ≤ (1001 / 1000) * Real.log upFactor ∧
      (c.s : ℝ) * ((c.s : ℝ) * rotationTheta - c.r) ≤ 1001 / 1000 ∧
      0 ≤ (c.s : ℝ) * rotationTheta - c.r ∧
      max (B : ℝ) 2 < startLower / c.deficit ∧
      startLower / c.deficit ≤ startUpper / c.deficit ∧
      startUpper / c.deficit < upFactor * (startLower / c.deficit - 1) := by
  let M := max (2000 : ℝ) (max (1000000 * Real.log 2)
    (max (1000 * rotationTheta) ((B : ℝ) * Real.log 2 / startLower)))
  obtain ⟨N, hN⟩ := exists_nat_gt M
  obtain ⟨c, hc⟩ := exists_upperConvergent N
  let r : ℝ := c.r
  let s : ℝ := c.s
  let α := rotationAlpha
  let δ := c.deficit
  have hrM : M < r := hN.trans_le (by
    change (N : ℝ) ≤ (c.r : ℝ)
    exact_mod_cast hc)
  have hrLarge : 2000 < r := (le_max_left _ _).trans_lt hrM
  have hr4 : 4 ≤ c.r := by
    have hr4R : (4 : ℝ) ≤ (c.r : ℝ) := by linarith only [hrLarge]
    exact_mod_cast hr4R
  have hr : 0 < r := by linarith only [hrLarge]
  have ha : 0 < α := (by norm_num : (0 : ℝ) < 1 / 2).trans half_lt_rotationAlpha
  have hlogα : α * Real.log 2 = Real.log upFactor :=
    div_mul_cancel₀ _ log_two_pos.ne'
  have hθ : rotationTheta = 1 / α := by
    change rotationTheta = 1 / rotationAlpha
    rw [rotationTheta, rotationAlpha, one_div_div]
  obtain ⟨hδ, hδup⟩ := c.deficit_pos_le
  change 0 < δ at hδ
  change δ ≤ Real.log 2 / r at hδup
  have hδsmall : δ ≤ 1 / 1000000 := by
    have hrδ : 1000000 * Real.log 2 < r :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hrM
    apply hδup.trans
    apply (div_le_iff₀ hr).mpr
    linarith only [hrδ]
  have hlog : Real.log 2 / r ≤ (1 / 1000) * Real.log upFactor := by
    have hrlog : 1000 * rotationTheta < r :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans_lt hrM
    rw [rotationTheta, ← mul_div_assoc] at hrlog
    have := (div_lt_iff₀ log_up_pos).mp hrlog
    apply (div_le_iff₀ hr).mpr
    linarith only [this]
  have hB : (B : ℝ) * δ < startLower := by
    have hrB : (B : ℝ) * Real.log 2 / startLower < r :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans_lt hrM
    have hstart : 0 < startLower := by norm_num
    have hmul := (div_lt_iff₀ hstart).mp hrB
    apply (mul_le_mul_of_nonneg_left hδup (Nat.cast_nonneg B)).trans_lt
    rw [← mul_div_assoc]
    exact (div_lt_iff₀ hr).mpr (by simpa only [mul_comm] using hmul)
  have hePos : 0 < s - r * α := c.error_pos
  have heLe : s - r * α ≤ 1 / r := c.error_le
  have hsLe : s ≤ r * α + 1 := by
    have heOne : 1 / r ≤ 1 := (div_le_iff₀ hr).mpr (by linarith only [hrLarge])
    linarith only [heLe, heOne]
  have hrα : 1000 ≤ r * α := by
    have hmul := mul_le_mul_of_nonneg_left half_lt_rotationAlpha.le hr.le
    change r * (1 / 2) ≤ r * α at hmul
    linarith only [hrLarge, hmul]
  have hsδ : s * δ ≤ (1001 / 1000) * Real.log upFactor := by
    calc
      s * δ ≤ (r * α + 1) * (Real.log 2 / r) :=
        mul_le_mul hsLe hδup hδ.le (by positivity)
      _ = Real.log upFactor + Real.log 2 / r := by
        rw [add_mul, one_mul, ← mul_div_assoc]
        rw [mul_assoc r, hlogα, mul_comm r, mul_div_cancel_right₀ _ hr.ne']
      _ ≤ _ := by linarith only [hlog]
  have hE : s * rotationTheta - r = (s - r * α) / α := by
    rw [hθ]
    field_simp [ha.ne']
  have hE0 : 0 ≤ s * rotationTheta - r := by
    rw [hE]
    exact div_nonneg hePos.le ha.le
  have hsE : s * (s * rotationTheta - r) ≤ 1001 / 1000 := by
    rw [hE, ← mul_div_assoc]
    calc
      s * (s - r * α) / α ≤ (r * α + 1) * (1 / r) / α :=
        div_le_div_of_nonneg_right (mul_le_mul hsLe heLe hePos.le (by positivity)) ha.le
      _ = 1 + 1 / (r * α) := by
        field_simp [hr.ne', ha.ne']
      _ ≤ _ := by
        have hinv : 1 / (r * α) ≤ (1 / 1000 : ℝ) :=
          (div_le_iff₀ (mul_pos hr ha)).mpr (by linarith only [hrα])
        linarith only [hinv]
  have hL : startLower / δ = 27 / (25 * δ) := by rw [div_mul_eq_div_div]
  have hH : startUpper / δ = 109 / (100 * δ) := by rw [div_mul_eq_div_div]
  obtain ⟨_, _, _, _, _, hlarge, hLH, hgap⟩ :=
    VasilyevScale.derived_scale_estimates hδ hδsmall hsδ hsE hE0 hL hH hB
  exact ⟨c, hr4, hδsmall, hsδ, hsE, hE0, hlarge, hLH, hgap⟩

/-- A single subset of the positive integers gives divergence from 1 and
infinitely many distinct positive periodic orbits for Vasilyev's map. -/
theorem vasilyev_question73 : Question73 :=
  question73_of_scale_bounds exists_upperConvergent_with_scale_bounds

end D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence
