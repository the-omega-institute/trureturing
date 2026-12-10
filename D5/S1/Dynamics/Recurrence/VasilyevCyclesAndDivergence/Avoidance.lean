/- GID: D5/S1/Dynamics/Recurrence/VasilyevCyclesAndDivergence/Avoidance
   generality: I
   mirror-B: D5/B/S1/Dynamics/Recurrence/VasilyevCyclesAndDivergence/Avoidance
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Logarithmic windows and charge uniqueness bound the number of starts that hit the all-up orbit. -/

import D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.Arithmetic

/-! A finite count excludes starts whose up or down segment meets the all-up orbit of one. -/

set_option autoImplicit false

namespace D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence

open D5.S1.Dynamics.Recurrence.VasilyevForceDivergenceRefutation
open Function
open scoped Function

theorem allUp_of_iterate_mem (j : ℕ) {n : ℕ} (hn : 0 < n)
    (hm : U^[j] n ∈ allUp) : n ∈ allUp := by
  obtain ⟨i, hi⟩ := hm
  change U^[i] 1 = U^[j] n at hi
  have hij : j ≤ i := by
    by_contra h
    have hp : 0 < j - i := by omega
    have hg := up_iterate_ge hn (j - i)
    have he : U^[i] (U^[j - i] n) = U^[i] 1 := by
      rw [← iterate_add_apply, show i + (j - i) = j by omega]
      exact hi.symm
    have hf := (up_strictMono.injective.iterate i) he
    omega
  refine ⟨i - j, up_strictMono.injective.iterate j ?_⟩
  rw [← iterate_add_apply, show j + (i - j) = i by omega]
  exact hi

private theorem allUp_gap {i j : ℕ} (hij : i < j) :
    upFactor * (U^[i] 1 : ℝ) ≤ (U^[j] 1 : ℝ) := by
  have hp : 1 ≤ j - i := by omega
  have hpow : upFactor ≤ upFactor ^ (j - i) := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : 1 ≤ upFactor) hp
  have hb := (up_iterate_bounds (U^[i] 1) (j - i)).1
  rw [← iterate_add_apply, show j - i + i = j by omega] at hb
  exact (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)).trans hb

/-- One all-up vertex fits in any interval whose upper endpoint is less than
three halves of the lower endpoint. -/
theorem allUp_unique_of_ratio {l h : ℝ} (hgap : h < upFactor * l)
    {x y : ℕ} (hx : x ∈ allUp) (hy : y ∈ allUp)
    (hxl : l ≤ (x : ℝ)) (hxh : (x : ℝ) ≤ h)
    (hyl : l ≤ (y : ℝ)) (hyh : (y : ℝ) ≤ h) : x = y := by
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  rcases lt_trichotomy i j with hij | hij | hji
  · exfalso
    have hg := allUp_gap hij
    exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hxl (by norm_num : 0 ≤ upFactor)).trans
      (hg.trans hyh))) hgap
  · rw [hij]
  · exfalso
    have hg := allUp_gap hji
    exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hyl (by norm_num : 0 ≤ upFactor)).trans
      (hg.trans hxh))) hgap

/-- The final finite subtraction, phrased using candidate starts and the
set of down-step indices that account for them. -/
theorem eligible_survives {L H θ l h : ℝ} {r s u v : ℤ}
    (hLH : L ≤ H) (hs : 0 < s) (hb : u * r + v * s = 1)
    (hlh : l ≤ h) (hE : 0 ≤ (s : ℝ) * θ - r)
    (hstrict : (s : ℝ) * (h - l) + (s : ℝ) * ((s : ℝ) * θ - r) + 5 <
      (15 / 16 : ℝ) * (H - L))
    (upBad downBad : ℤ → Prop)
    (hup : ∀ x ∈ eligibleStarts L H, ∀ y ∈ eligibleStarts L H, upBad x → upBad y → x = y)
    (charges : ℤ → ℤ → Prop)
    (hcharge : ∀ x ∈ eligibleStarts L H, downBad x →
      ∃ k ∈ insert s (rotationHits s θ l h), charges x k)
    (hunique : ∀ x ∈ eligibleStarts L H, ∀ y ∈ eligibleStarts L H,
      ∀ k, charges x k → charges y k → x = y) :
    ∃ x ∈ eligibleStarts L H, ¬ upBad x ∧ ¬ downBad x := by
  classical
  let starts := eligibleStarts L H
  let A := starts.filter upBad
  let B := starts.filter downBad
  let K := insert s (rotationHits s θ l h)
  have hA : A.card ≤ 1 := Finset.card_le_one_iff.mpr (by
    intro x y hx hy
    obtain ⟨hxs, hxb⟩ := Finset.mem_filter.mp hx
    obtain ⟨hys, hyb⟩ := Finset.mem_filter.mp hy
    exact hup x hxs y hys hxb hyb)
  have hit (x : ℤ) (hx : x ∈ B) : ∃ k ∈ K, charges x k := by
    obtain ⟨hxs, hxb⟩ := Finset.mem_filter.mp hx
    exact hcharge x hxs hxb
  let k (x : ℤ) : ℤ := if hx : x ∈ B then Classical.choose (hit x hx) else 0
  have hk (x : ℤ) (hx : x ∈ B) : k x ∈ K ∧ charges x (k x) := by
    simpa only [k, dite_eq_left hx] using Classical.choose_spec (hit x hx)
  have hB : B.card ≤ K.card := Finset.card_le_card_of_injOn k
    (fun x hx => (hk x hx).1) (by
      intro x hx y hy he
      exact hunique x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 (k x)
        (hk x hx).2 (he.symm ▸ (hk y hy).2))
  have hK : K.card ≤ (rotationHits s θ l h).card + 1 :=
    Finset.card_insert_le _ _
  by_contra hno
  have hsub : starts ⊆ A ∪ B := by
    intro x hx
    by_cases hxa : upBad x
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, hxa⟩)
    · have hxb : downBad x := by
        by_contra hxb
        exact hno ⟨x, hx, hxa, hxb⟩
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, hxb⟩)
  have hbig := (Finset.card_le_card hsub).trans (Finset.card_union_le A B)
  have htot : starts.card ≤ (rotationHits s θ l h).card + 2 := by omega
  have hcast : (starts.card : ℝ) ≤ (rotationHits s θ l h).card + 2 := by
    exact_mod_cast htot
  linarith only [hcast, card_translated_rotation_window hs hb hlh hE,
    card_eligible_starts_lower hLH, hstrict]

theorem preregistered_numeric_margin {δ : ℝ} (_hδ : 0 < δ)
    (hsmall : δ ≤ 1 / 1000000) :
    (1001 / 1000 : ℝ) * (1 / 100 + 2 * δ) / (27 / 25 - δ) + 7 * δ <
      15 / 1600 := by
  have hd : 0 < (27 / 25 : ℝ) - 1 / 1000000 := by norm_num
  have hd' : 0 < (27 / 25 : ℝ) - δ := by linarith only [hd, hsmall]
  have hm : (1001 / 1000 : ℝ) * (1 / 100 + 2 * δ) ≤
      (1001 / 1000 : ℝ) * (1 / 100 + 2 * (1 / 1000000)) := by
    linarith only [hsmall]
  have hn : 0 ≤ (1001 / 1000 : ℝ) * (1 / 100 + 2 * (1 / 1000000)) := by norm_num
  have hcmp := (div_le_div_of_nonneg_right hm hd'.le).trans
    (div_le_div_of_nonneg_left hn hd (by linarith only [hsmall]))
  have hend : (1001 / 1000 : ℝ) * (1 / 100 + 2 * (1 / 1000000)) /
      (27 / 25 - 1 / 1000000) + 7 * (1 / 1000000) < 15 / 1600 := by norm_num
  linarith only [hcmp, hend, hsmall]

/-- A given number of remaining down steps can charge at most one eligible start. -/
theorem down_charge_unique {L H : ℝ} (hgap : H < upFactor * (L - 1)) {k n m : ℕ}
    (hn : 0 < n) (hm : 0 < m)
    (hnlo : L ≤ (n : ℝ)) (hnhi : (n : ℝ) ≤ H)
    (hmlo : L ≤ (m : ℝ)) (hmhi : (m : ℝ) ≤ H)
    (hx : ∃ x ∈ allUp, D^[k] x = n) (hy : ∃ y ∈ allUp, D^[k] y = m) : n = m := by
  obtain ⟨x, hx, hxn⟩ := hx
  obtain ⟨y, hy, hym⟩ := hy
  have pos {z : ℕ} (hz : z ∈ allUp) : 0 < z := by
    obtain ⟨i, rfl⟩ := hz
    change 0 < U^[i] 1
    have hbound := up_iterate_ge Nat.zero_lt_one i
    omega
  have window {z a : ℕ} (hz : z ∈ allUp) (ha : 0 < a) (he : D^[k] z = a)
      (hlo : L ≤ (a : ℝ)) (hhi : (a : ℝ) ≤ H) :
      (2 : ℝ) ^ k * (L - 1) ≤ (z : ℝ) ∧ (z : ℝ) ≤ (2 : ℝ) ^ k * H := by
    obtain ⟨hl, hh⟩ := (down_iterate_window (pos hz) ha k).mp he
    have hp : 0 ≤ (2 : ℝ) ^ k := by positivity
    have hc : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one]
    have hlR : (2 : ℝ) ^ k * ((a - 1 : ℕ) : ℝ) < (z : ℝ) := by exact_mod_cast hl
    have hhR : (z : ℝ) ≤ (2 : ℝ) ^ k * (a : ℝ) := by exact_mod_cast hh
    rw [hc] at hlR
    exact ⟨(mul_le_mul_of_nonneg_left (sub_le_sub_right hlo 1) hp).trans hlR.le,
      hhR.trans (mul_le_mul_of_nonneg_left hhi hp)⟩
  obtain ⟨hxl, hxh⟩ := window hx hn hxn hnlo hnhi
  obtain ⟨hyl, hyh⟩ := window hy hm hym hmlo hmhi
  have hgap' : (2 : ℝ) ^ k * H < upFactor * ((2 : ℝ) ^ k * (L - 1)) := by
    calc
      _ < (2 : ℝ) ^ k * (upFactor * (L - 1)) := mul_lt_mul_of_pos_left hgap (by positivity)
      _ = _ := by ring
  have hxy := allUp_unique_of_ratio hgap' hx hy hxl hxh hyl hyh
  exact hxn.symm.trans (hxy.symm ▸ hym)

open D5.S1.Dynamics.Recurrence.VasilyevForceDivergenceRefutation
open Function

/-- The first all-up orbit point above `L - 1` anchors a single logarithmic
window for every remaining down length. -/
theorem moving_logarithmic_window {L H : ℝ}
    (hH : 0 < H) (hLH : L ≤ H) (hgap : H < upFactor * (L - 1)) :
    ∃ i₀ : ℕ,
      let Y : ℝ := (U^[i₀] 1 : ℕ)
      let l := Real.log ((L - 1) / (Y + 1)) / Real.log upFactor
      let h := Real.log (H / Y) / Real.log upFactor
      L - 1 < Y ∧ (∀ j < i₀, (U^[j] 1 : ℝ) ≤ L - 1) ∧
      l ≤ h ∧ (h - l) * Real.log upFactor ≤ (H - L + 2) / (L - 1) ∧
      ∀ (i k n : ℕ), L ≤ (n : ℝ) → (n : ℝ) ≤ H → D^[k] (U^[i] 1) = n →
        i₀ ≤ i ∧ (2 : ℝ) ^ k * (L - 1) < (U^[i] 1 : ℝ) ∧
        (U^[i] 1 : ℝ) ≤ (2 : ℝ) ^ k * H ∧
        l ≤ ((i - i₀ : ℕ) : ℝ) - (k : ℝ) * rotationTheta ∧
        ((i - i₀ : ℕ) : ℝ) - (k : ℝ) * rotationTheta ≤ h := by
  have hA : 0 < L - 1 := by
    have hs : 0 < upFactor * (L - 1) := hH.trans hgap
    norm_num [upFactor] at hs
    linarith only [hs]
  have hex : ∃ i : ℕ, L - 1 < (U^[i] 1 : ℝ) := by
    obtain ⟨i, hi⟩ := exists_nat_gt (L - 1)
    have hg := up_iterate_ge (x := 1) Nat.one_pos i
    have hib : i ≤ U^[i] 1 := by omega
    exact ⟨i, hi.trans_le (by exact_mod_cast hib)⟩
  classical
  let i₀ := Nat.find hex
  let Y : ℝ := (U^[i₀] 1 : ℕ)
  have hY : L - 1 < Y := Nat.find_spec hex
  have hYpos : 0 < Y := hA.trans hY
  have hY1 : 0 < Y + 1 := by linarith only [hYpos]
  let l := Real.log ((L - 1) / (Y + 1)) / Real.log upFactor
  let h := Real.log (H / Y) / Real.log upFactor
  have hlogs := Real.log_div hA.ne' hY1.ne'
  have hlogh := Real.log_div hH.ne' hYpos.ne'
  have hordered : l ≤ h := by
    apply div_le_div_of_nonneg_right _ log_up_pos.le
    rw [hlogs, hlogh]
    have ha := Real.log_le_log hA (show L - 1 ≤ H by linarith only [hLH])
    have hb := Real.log_le_log hYpos (show Y ≤ Y + 1 by linarith)
    linarith only [ha, hb]
  have hwidth : (h - l) * Real.log upFactor ≤ (H - L + 2) / (L - 1) := by
    dsimp only [h, l]
    rw [← sub_div, div_mul_cancel₀ _ log_up_pos.ne', hlogh, hlogs]
    have ha := Real.log_le_sub_one_of_pos (div_pos hH hA)
    have hb := Real.log_le_sub_one_of_pos (div_pos hY1 hYpos)
    rw [Real.log_div hH.ne' hA.ne'] at ha
    rw [Real.log_div hY1.ne' hYpos.ne', add_div, div_self hYpos.ne'] at hb
    have hc := one_div_le_one_div_of_le hA hY.le
    rw [show H - L + 2 = H - (L - 1) + 1 by ring, add_div, sub_div, div_self hA.ne']
    linarith only [ha, hb, hc]
  refine ⟨i₀, hY, ?_, hordered, hwidth, ?_⟩
  · intro j hj
    exact le_of_not_gt (Nat.find_min hex hj)
  intro i k n hnL hnH hhit
  let y := U^[i] 1
  have hy : 0 < y := by
    have := up_iterate_ge (x := 1) Nat.one_pos i
    change 1 + i ≤ y at this
    omega
  have hn : 0 < n := by
    have hnR : 0 < (n : ℝ) := by linarith only [hnL, hA]
    exact_mod_cast hnR
  obtain ⟨hloNat, hhiNat⟩ := (down_iterate_window hy hn k).mp hhit
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  have hloR : (2 : ℝ) ^ k * ((n : ℝ) - 1) < (y : ℝ) := by
    rw [← hcast]
    exact_mod_cast hloNat
  have hhiR : (y : ℝ) ≤ (2 : ℝ) ^ k * (n : ℝ) := by exact_mod_cast hhiNat
  have hp : 0 < (2 : ℝ) ^ k := by positivity
  have hlo : (2 : ℝ) ^ k * (L - 1) < (y : ℝ) :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_right hnL 1) hp.le).trans_lt hloR
  have hhi : (y : ℝ) ≤ (2 : ℝ) ^ k * H :=
    hhiR.trans (mul_le_mul_of_nonneg_left hnH hp.le)
  have hpOne : 1 ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hi : i₀ ≤ i :=
    Nat.find_min' hex ((le_mul_of_one_le_left hA.le hpOne).trans_lt hlo)
  let m := i - i₀
  have hyEq : y = U^[m] (U^[i₀] 1) := by
    dsimp only [y, m]
    rw [← iterate_add_apply, Nat.sub_add_cancel hi]
  obtain ⟨huLo, huHi⟩ := up_iterate_bounds (U^[i₀] 1) m
  have huLo : upFactor ^ m * Y ≤ (y : ℝ) := by rw [hyEq]; exact huLo
  have huHi : (y : ℝ) + 1 ≤ upFactor ^ m * (Y + 1) := by rw [hyEq]; exact huHi
  have hpow : 0 < upFactor ^ m := pow_pos (by norm_num) _
  have hleft := Real.log_lt_log (mul_pos hp hA)
    (hlo.trans_le ((le_add_of_nonneg_right zero_le_one).trans huHi))
  have hright := Real.log_le_log (mul_pos hpow hYpos) (huLo.trans hhi)
  rw [Real.log_mul hp.ne' hA.ne', Real.log_mul hpow.ne' hY1.ne',
    Real.log_pow, Real.log_pow] at hleft
  rw [Real.log_mul hpow.ne' hYpos.ne', Real.log_mul hp.ne' hH.ne',
    Real.log_pow, Real.log_pow] at hright
  have hnormalize :
      ((m : ℝ) - (k : ℝ) * rotationTheta) * Real.log upFactor =
        (m : ℝ) * Real.log upFactor - (k : ℝ) * Real.log 2 := by
    rw [rotationTheta, sub_mul, mul_assoc (k : ℝ), div_mul_cancel₀ _ log_up_pos.ne']
  refine ⟨hi, hlo, hhi, ?_, ?_⟩
  · apply (div_le_iff₀ log_up_pos).mpr
    rw [hlogs, hnormalize]
    linarith only [hleft]
  · apply (le_div_iff₀ log_up_pos).mpr
    rw [hlogh, hnormalize]
    linarith only [hright]

end D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence
