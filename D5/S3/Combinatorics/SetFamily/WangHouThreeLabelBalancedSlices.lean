/- GID: D5/S3/Combinatorics/SetFamily/WangHouThreeLabelBalancedSlices
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SetFamily/WangHouThreeLabelBalancedSlices
   mirror-E: none(waiver:general-structural-theorem)
   anchors: []
   utility: none
   digest: At critical total width, the full balanced slices give the sharp product. -/

import D5.S3.Combinatorics.SetFamily.WangHouThreeLabelSlices

/-!
# Optimal slices at critical total width

With deficit allowance `d`, total width `3 * d` is optimal only for three
equal widths, a clipped central level, and the full slice of the actual box.
-/

set_option autoImplicit false

open scoped BigOperators

namespace D5.S3.Combinatorics.SetFamily.WangHouThreeLabelBalancedSlices

open WangHouThreeLabelSlices

/-- The floor of the center, clipped by the total multiplicity. -/
def bestLevel (k d : ℕ) : ℕ := min k (3 * d / 2)

/-- The ceiling of the center, clipped by the total multiplicity. -/
def otherBestLevel (k d : ℕ) : ℕ := min k ((3 * d + 1) / 2)

def bestSize (k d : ℕ) : ℕ :=
  let m := bestLevel k d
  (m + 2).choose 2 - 3 * (m - d + 1).choose 2

theorem best_level_range {k d : ℕ} (hd : d ≤ k) :
    d ≤ bestLevel k d ∧ bestLevel k d ≤ 2 * d := by
  unfold bestLevel
  omega

private theorem nearest_level {k d s : ℕ} (hs : s ≤ k) :
    (2 * (bestLevel k d : ℤ) - 3 * d) ^ 2 ≤ (2 * (s : ℤ) - 3 * d) ^ 2 ∧
      ((2 * (s : ℤ) - 3 * d) ^ 2 = (2 * (bestLevel k d : ℤ) - 3 * d) ^ 2 ↔
        s = bestLevel k d ∨ s = otherBestLevel k d) := by
  let a : ℤ := 2 * (bestLevel k d : ℤ) - 3 * d
  let b : ℤ := 2 * (s : ℤ) - 3 * d
  change a ^ 2 ≤ b ^ 2 ∧ (b ^ 2 = a ^ 2 ↔ s = bestLevel k d ∨ s = otherBestLevel k d)
  have hdiff (h : b ≤ a) : a ^ 2 ≤ b ^ 2 := by
    have ha : 0 ≤ -a := by dsimp [a, bestLevel]; omega
    have hb : -a ≤ -b := by omega
    have hm := mul_self_le_mul_self ha hb
    simpa only [pow_two, neg_mul_neg] using hm
  constructor
  · by_cases h : b ≤ a
    · exact hdiff h
    · have ha : 0 ≤ -a := by dsimp [a, bestLevel]; omega
      have hb : -a ≤ b := by
        simp only [a, b, bestLevel] at h ⊢
        omega
      have hm := mul_self_le_mul_self ha hb
      simpa only [pow_two, neg_mul_neg] using hm
  · rw [sq_eq_sq_iff_eq_or_eq_neg]
    dsimp [a, b, bestLevel, otherBestLevel]
    omega

theorem card_bestSlice {k d : ℕ} (hd : d ≤ k) :
    (boxSlice (bestLevel k d) (fun _ => 0) (fun _ => d)).card = bestSize k d := by
  obtain ⟨hlo, hhi⟩ := best_level_range hd
  have h := card_zeroBasedSlice_add (w := fun _ => d) (fun _ => hlo)
    (fun _ _ _ => by omega)
  simp only [Fin.sum_univ_three] at h
  dsimp only [bestSize]
  omega

theorem bestSize_quadratic {k d : ℕ} (hd : d ≤ k) :
    12 * (bestSize k d : ℤ) =
      (3 * (d : ℤ) + 3) ^ 2 + 3 - 3 * (2 * (bestLevel k d : ℤ) - 3 * d) ^ 2 := by
  obtain ⟨hlo, hhi⟩ := best_level_range hd
  have h := card_zeroBasedSlice_quadratic (w := fun _ => d) (fun _ => hlo)
    (fun _ _ _ => by omega)
  rw [← card_bestSlice hd]
  simp only [Fin.sum_univ_three, Nat.cast_add, widthPenalty, sub_self, zero_pow (by decide : 2 ≠ 0),
    add_zero, mul_zero, sub_zero] at h
  nlinarith only [h]

/-- At the critical total width, the optimal slice size is sharp. Equality
requires the full box slice, balanced widths, and a closest feasible level. -/
theorem card_le_bestSize_of_width_sum {k d : ℕ} (hd : d ≤ k) {A : Finset M}
    (hA : A.Nonempty) (hk : IsKFamily k A) (hW : ∑ i, width A hA i = 3 * d) :
    A.card ≤ bestSize k d ∧
      (A.card = bestSize k d ↔
        A = boxSlice k (lower A hA) (upper A hA) ∧
        (∀ i, width A hA i = d) ∧
        (level k A hA = bestLevel k d ∨ level k A hA = otherBestLevel k d)) := by
  have hc := actual_card_quadratic hA hk
  rw [hW, Nat.cast_mul, Nat.cast_ofNat] at hc
  have hb := bestSize_quadratic hd
  have hsub := subset_boxSlice hA hk
  have hcard := Finset.card_le_card hsub
  have hcardZ : (A.card : ℤ) ≤ (boxSlice k (lower A hA) (upper A hA)).card := by
    exact_mod_cast hcard
  have hp := widthPenalty_nonneg (width A hA)
  obtain ⟨hsq, hlevels⟩ := nearest_level (d := d) (s := level k A hA) (Nat.sub_le _ _)
  have hbound : (A.card : ℤ) ≤ bestSize k d := by linarith only [hc, hb, hcardZ, hp, hsq]
  refine ⟨by exact_mod_cast hbound, ?_⟩
  constructor
  · intro h
    have heq : (A.card : ℤ) = bestSize k d := by exact_mod_cast h
    have hfullZ : ((boxSlice k (lower A hA) (upper A hA)).card : ℤ) ≤ A.card := by
      linarith only [hc, hb, heq, hp, hsq]
    have hP0 : widthPenalty (width A hA) = 0 := by
      linarith only [hc, hb, heq, hp, hsq, hcardZ]
    have hS0 : (2 * (level k A hA : ℤ) - 3 * d) ^ 2 =
        (2 * (bestLevel k d : ℤ) - 3 * d) ^ 2 := by
      linarith only [hc, hb, heq, hp, hsq, hcardZ]
    refine ⟨Finset.eq_of_subset_of_card_le hsub (by exact_mod_cast hfullZ), ?_, hlevels.mp hS0⟩
    let w := width A hA
    have hp01 : (w 0 : ℤ) - w 1 = 0 := by
      by_contra hne
      exact (show False by
        unfold widthPenalty at hP0
        nlinarith only [hP0, sq_pos_of_ne_zero hne,
          sq_nonneg ((w 0 : ℤ) - w 2), sq_nonneg ((w 1 : ℤ) - w 2)])
    have hp02 : (w 0 : ℤ) - w 2 = 0 := by
      by_contra hne
      exact (show False by
        unfold widthPenalty at hP0
        nlinarith only [hP0, sq_pos_of_ne_zero hne,
          sq_nonneg ((w 0 : ℤ) - w 1), sq_nonneg ((w 1 : ℤ) - w 2)])
    have hw : w 0 + w 1 + w 2 = 3 * d := by simpa only [Fin.sum_univ_three] using hW
    intro i
    change w i = d
    rcases fin3_cases i with rfl | rfl | rfl <;> omega
  · rintro ⟨hfull, hw, hs⟩
    have hP0 : widthPenalty (width A hA) = 0 := by simp [widthPenalty, hw]
    have hS0 := hlevels.mpr hs
    have hEq : ((boxSlice k (lower A hA) (upper A hA)).card : ℤ) = bestSize k d := by
      linarith only [hc, hb, hP0, hS0]
    have hn : (boxSlice k (lower A hA) (upper A hA)).card = bestSize k d := by exact_mod_cast hEq
    calc
      A.card = (boxSlice k (lower A hA) (upper A hA)).card := congrArg Finset.card hfull
      _ = bestSize k d := hn

/-- Every box with all widths d and either optimal translated level attains
the proposed size and is cross-intersecting with itself. -/
theorem balanced_slice_attains {k t : ℕ} (htk : t ≤ k) (lo : Fin 3 → ℕ)
    (hlo : ∑ i, lo i ≤ k)
    (hlevel : k - ∑ i, lo i = bestLevel k (k - t) ∨
      k - ∑ i, lo i = otherBestLevel k (k - t)) :
    let d := k - t
    let S := boxSlice k lo (fun i => lo i + d)
    IsKFamily k S ∧ CrossIntersects t S S ∧ S.card = bestSize k d := by
  let d := k - t
  let s := k - ∑ i, lo i
  let S := boxSlice k lo (fun i => lo i + d)
  change IsKFamily k S ∧ CrossIntersects t S S ∧ S.card = bestSize k d
  have hS : IsKFamily k S := fun _ hm => (mem_boxSlice.mp hm).1
  refine ⟨hS, ?_, ?_⟩
  · intro x hx y hy
    apply (intersection_ge_iff htk (hS x hx) (hS y hy)).mpr
    intro i
    have hxi := (mem_boxSlice.mp hx).2 i
    have hyi := (mem_boxSlice.mp hy).2 i
    dsimp [d] at hxi hyi
    omega
  · have hd : d ≤ k := Nat.sub_le _ _
    have hsr : d ≤ s ∧ s ≤ 2 * d := by
      rcases hlevel with h | h
      · rw [show s = bestLevel k d from h]
        exact best_level_range hd
      · rw [show s = otherBestLevel k d from h]
        unfold otherBestLevel
        omega
    have hcard : S.card = (boxSlice s (fun _ => 0) (fun _ => d)).card := by
      unfold S
      rw [card_boxSlice_translate hlo (fun i => Nat.le_add_right (lo i) d)]
      simp [s]
    have hc := card_zeroBasedSlice_quadratic (s := s) (w := fun _ => d)
      (fun _ => hsr.1) (fun _ _ _ => by omega)
    simp only [Fin.sum_univ_three, Nat.cast_add, widthPenalty, sub_self,
      zero_pow (by decide : 2 ≠ 0), add_zero, mul_zero, sub_zero] at hc
    have hb := bestSize_quadratic hd
    have hlevels := (nearest_level (s := s) (d := d) (Nat.sub_le _ _)).2.mpr hlevel
    rw [hcard]
    have heq : ((boxSlice s (fun _ => 0) (fun _ => d)).card : ℤ) = bestSize k d := by
      nlinarith only [hc, hb, hlevels]
    exact_mod_cast heq

theorem exists_sharp_pair {k t : ℕ} (htk : t ≤ k) :
    ∃ A : Finset M, IsKFamily k A ∧ CrossIntersects t A A ∧
      A.card * A.card = (bestSize k (k - t)) ^ 2 := by
  let m := bestLevel k (k - t)
  let lo : Fin 3 → ℕ := fun i => if i = 0 then k - m else 0
  have hm : m ≤ k := min_le_left _ _
  have hsum : ∑ i, lo i = k - m := by simp [lo]
  have hs : k - ∑ i, lo i = m := by rw [hsum]; omega
  obtain ⟨hk, hcross, hcard⟩ := balanced_slice_attains htk lo
    (by rw [hsum]; exact Nat.sub_le _ _) (Or.inl hs)
  exact ⟨_, hk, hcross, by rw [hcard, pow_two]⟩


/-- Conditional on both width sums being critical, the sharp product and
all its equality cases follow from the actual slice counts. -/
theorem critical_width_product {k t : ℕ} (htk : t ≤ k) {A B : Finset M}
    (hA : A.Nonempty) (hB : B.Nonempty) (hkA : IsKFamily k A) (hkB : IsKFamily k B)
    (hcross : CrossIntersects t A B)
    (hWA : ∑ i, width A hA i = 3 * (k - t))
    (hWB : ∑ i, width B hB i = 3 * (k - t)) :
    A.card * B.card ≤ (bestSize k (k - t)) ^ 2 ∧
      (A.card * B.card = (bestSize k (k - t)) ^ 2 ↔
        ∃ lo : Fin 3 → ℕ, (∑ i, lo i) ≤ k ∧
          (k - ∑ i, lo i = bestLevel k (k - t) ∨ k - ∑ i, lo i = otherBestLevel k (k - t)) ∧
          A = boxSlice k lo (fun i => lo i + (k - t)) ∧
          B = boxSlice k lo (fun i => lo i + (k - t))) := by
  obtain ⟨ha, hEqA⟩ := card_le_bestSize_of_width_sum (Nat.sub_le _ _) hA hkA hWA
  obtain ⟨hb, hEqB⟩ := card_le_bestSize_of_width_sum (Nat.sub_le _ _) hB hkB hWB
  have hpos := hA.card_pos.trans_le ha
  refine ⟨by simpa only [pow_two] using Nat.mul_le_mul ha hb, ⟨?_, ?_⟩⟩
  · intro h
    rw [pow_two] at h
    have hea : A.card = bestSize k (k - t) := by
      by_contra hne
      exact (ne_of_lt ((Nat.mul_le_mul_left A.card hb).trans_lt
        (Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne ha hne) hpos))) h
    have heb : B.card = bestSize k (k - t) := by
      by_contra hne
      exact (ne_of_lt ((Nat.mul_le_mul_right B.card ha).trans_lt
        (Nat.mul_lt_mul_of_pos_left (lt_of_le_of_ne hb hne) hpos))) h
    obtain ⟨hfullA, hwA, hsA⟩ := hEqA.mp hea
    obtain ⟨hfullB, hwB, _⟩ := hEqB.mp heb
    have huA (i : Fin 3) : upper A hA i = lower A hA i + (k - t) := by
      have h := width_add_lower hA i
      rw [hwA i, Nat.add_comm] at h
      exact h.symm
    have huB (i : Fin 3) : upper B hB i = lower B hB i + (k - t) := by
      have h := width_add_lower hB i
      rw [hwB i, Nat.add_comm] at h
      exact h.symm
    have hL : lower B hB = lower A hA := by
      funext i
      have hends := (cross_iff_actual_endpoints htk hA hB hkA hkB).mp hcross i
      rw [huA, huB] at hends
      omega
    have hlow := sum_lower_le hA hkA
    refine ⟨lower A hA, hlow, hsA, ?_, ?_⟩
    · simpa only [show upper A hA = _ from funext huA] using hfullA
    · rw [hfullB, show upper B hB = _ from funext huB, hL]
  · rintro ⟨lo, hlo, hlevel, rfl, rfl⟩
    rw [(balanced_slice_attains htk lo hlo hlevel).2.2, pow_two]

end D5.S3.Combinatorics.SetFamily.WangHouThreeLabelBalancedSlices
