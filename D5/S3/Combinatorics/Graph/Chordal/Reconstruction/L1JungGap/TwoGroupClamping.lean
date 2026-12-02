/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/L1JungGap/TwoGroupClamping
   generality: G
   mirror-B: none(waiver:covered-by-l1-jung-exact-and-cube-gap-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Signed contact slack controls two-group distance comparisons in real ell-one. -/

import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.LpHullGap.SignProjection

/-! # Comparing opposite-sign distances of two groups of contacts -/

namespace SimpleGraph.L1JungGap

open LpHullGap (CoordinateSpace cubeSign signDot coordinate_norm_rpow)
open Finset
open scoped BigOperators ENNReal

noncomputable section

local instance : Fact (1 ≤ ENNReal.ofReal (1 : ℝ)) := ⟨by simp⟩

variable {ι : Type*}

private def shore (b : ι → Bool) (sign : Bool) (A : Finset ι) : Finset ι :=
  A.filter fun i => b i = sign

private def opposed (x : ι → ℝ) (b : ι → Bool) (i j : ι) : ℝ :=
  if b i = b j then 0 else |x i - x j|

private def loss (x : ι → ℝ) (b : ι → Bool) (i j : ι) : ℝ :=
  max (cubeSign (b i) * (x j - x i)) 0

private def difference (x : ι → ℝ) (A B : Finset ι) : ℝ :=
  ∑ i ∈ A, ∑ j ∈ B, (x i - x j)

private def violations (x : ι → ℝ) (A B : Finset ι) : ℝ :=
  ∑ i ∈ A, ∑ j ∈ B, max (x j - x i) 0

private theorem sum_shores {M : Type*} [AddCommMonoid M]
    (b : ι → Bool) (A : Finset ι) (f : ι → M) :
    (∑ i ∈ shore b true A, f i) + ∑ i ∈ shore b false A, f i = ∑ i ∈ A, f i := by
  simpa only [shore, Bool.not_eq_true] using
    (Finset.sum_filter_add_sum_filter_not A (fun i => b i = true) f)

private theorem card_shores (b : ι → Bool) (A : Finset ι) :
    (shore b true A).card + (shore b false A).card = A.card := by
  simpa only [shore, Bool.not_eq_true] using
    (Finset.card_filter_add_card_filter_not (s := A) (fun i => b i = true))

private theorem split_double_sum {M : Type*} [AddCommMonoid M]
    (b : ι → Bool) (A B : Finset ι) (f : ι → ι → M) :
    (∑ i ∈ A, ∑ j ∈ B, f i j) =
      (∑ i ∈ shore b true A, ∑ j ∈ shore b true B, f i j) +
      (∑ i ∈ shore b true A, ∑ j ∈ shore b false B, f i j) +
      (∑ i ∈ shore b false A, ∑ j ∈ shore b true B, f i j) +
      (∑ i ∈ shore b false A, ∑ j ∈ shore b false B, f i j) := by
  rw [← sum_shores b A (fun i => ∑ j ∈ B, f i j)]
  simp_rw [← sum_shores b B (f _), Finset.sum_add_distrib]
  ac_rfl

private theorem positive_of_mem_shore (x : ι → ℝ) (b : ι → Bool)
    (hx : ∀ i, 0 ≤ cubeSign (b i) * x i) {A : Finset ι} {i : ι}
    (hi : i ∈ shore b true A) : 0 ≤ x i := by
  simpa [cubeSign, (Finset.mem_filter.mp hi).2] using hx i

private theorem negative_of_mem_shore (x : ι → ℝ) (b : ι → Bool)
    (hx : ∀ i, 0 ≤ cubeSign (b i) * x i) {A : Finset ι} {i : ι}
    (hi : i ∈ shore b false A) : x i ≤ 0 := by
  simpa [cubeSign, (Finset.mem_filter.mp hi).2] using hx i

private theorem difference_nonneg (x : ι → ℝ) (b : ι → Bool)
    (hx : ∀ i, 0 ≤ cubeSign (b i) * x i) (A B : Finset ι) :
    0 ≤ difference x (shore b true A) (shore b false B) :=
  Finset.sum_nonneg fun _ hi => Finset.sum_nonneg fun _ hj =>
    sub_nonneg.mpr ((negative_of_mem_shore x b hx hj).trans (positive_of_mem_shore x b hx hi))

private theorem opposed_sum (x : ι → ℝ) (b : ι → Bool)
    (hx : ∀ i, 0 ≤ cubeSign (b i) * x i) (A B : Finset ι) :
    (∑ i ∈ A, ∑ j ∈ B, opposed x b i j) =
      difference x (shore b true A) (shore b false B) +
      difference x (shore b true B) (shore b false A) := by
  rw [split_double_sum b A B, difference, difference,
    Finset.sum_comm (s := shore b true B)]
  have same (c : Bool) : ∑ i ∈ shore b c A, ∑ j ∈ shore b c B, opposed x b i j = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro j hj
    simp [opposed, (Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2]
  rw [same true, same false, zero_add, add_zero]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    simp [opposed, (Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2,
      abs_of_nonneg (sub_nonneg.mpr ((negative_of_mem_shore x b hx hj).trans
        (positive_of_mem_shore x b hx hi)))]
  · apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [opposed, ite_eq_right (by rw [(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2]; decide),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ((negative_of_mem_shore x b hx hi).trans
        (positive_of_mem_shore x b hx hj)))]

private theorem loss_sum (x : ι → ℝ) (b : ι → Bool)
    (hx : ∀ i, 0 ≤ cubeSign (b i) * x i) (A B : Finset ι) :
    (∑ i ∈ A, ∑ j ∈ B, loss x b i j) =
      violations x (shore b true A) (shore b true B) +
      violations (-x) (shore b false A) (shore b false B) := by
  rw [split_double_sum b A B]
  have positive_negative :
      ∑ i ∈ shore b true A, ∑ j ∈ shore b false B, loss x b i j = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro j hj
    simp [loss, cubeSign, (Finset.mem_filter.mp hi).2,
      max_eq_right (sub_nonpos.mpr ((negative_of_mem_shore x b hx hj).trans
        (positive_of_mem_shore x b hx hi)))]
  have negative_positive :
      ∑ i ∈ shore b false A, ∑ j ∈ shore b true B, loss x b i j = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro j hj
    have h : x i ≤ x j := (negative_of_mem_shore x b hx hi).trans
      (positive_of_mem_shore x b hx hj)
    simp [loss, cubeSign, (Finset.mem_filter.mp hi).2, h]
  rw [positive_negative, negative_positive, add_zero, add_zero]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j _
    simp [loss, cubeSign, (Finset.mem_filter.mp hi).2]
  · apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j _
    simp [loss, cubeSign, (Finset.mem_filter.mp hi).2]
    ring_nf

private theorem difference_eq (x : ι → ℝ) (A B : Finset ι) :
    difference x A B = (B.card : ℝ) * (∑ i ∈ A, x i) -
      (A.card : ℝ) * ∑ i ∈ B, x i := by
  simp [difference, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum]

private theorem difference_swap_neg (x : ι → ℝ) (A B : Finset ι) :
    difference (-x) B A = difference x A B := by
  simp only [difference_eq, Pi.neg_apply, Finset.sum_neg_distrib, mul_neg]
  ring

private theorem comparison_of_violations (x : ι → ℝ) (P Q N : Finset ι) :
    (Q.card : ℝ) * difference x P N ≤
      (P.card : ℝ) * difference x Q N + (N.card : ℝ) * violations x Q P := by
  have hsum := Finset.sum_le_sum (s := Q) fun i _ => Finset.sum_le_sum (s := P) fun j _ =>
    le_max_left (x j - x i) 0
  have hd : (∑ i ∈ Q, ∑ j ∈ P, (x j - x i)) = -difference x Q P := by
    rw [difference, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hd] at hsum
  change -difference x Q P ≤ violations x Q P at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg N.card : (0 : ℝ) ≤ _)
  simp only [difference_eq] at hmul ⊢
  linarith

private theorem comparison_with_factor (x : ι → ℝ) (P Q N : Finset ι) {M : ℝ}
    (hp : 0 < (P.card : ℝ)) (hfactor : (N.card : ℝ) ≤ M * P.card) :
    (Q.card : ℝ) / P.card * difference x P N ≤
      difference x Q N + M * violations x Q P := by
  have hloss : 0 ≤ violations x Q P :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _
  apply (le_of_mul_le_mul_right _ hp)
  have h := comparison_of_violations x P Q N
  calc
    ((Q.card : ℝ) / P.card * difference x P N) * P.card =
        (Q.card : ℝ) * difference x P N := by field_simp
    _ ≤ (P.card : ℝ) * difference x Q N + (N.card : ℝ) * violations x Q P := h
    _ ≤ (difference x Q N + M * violations x Q P) * P.card := by
      have hc := mul_le_mul_of_nonneg_right hfactor hloss
      nlinarith only [hc]

private theorem coordinate_comparison (x : ι → ℝ) (b : ι → Bool)
    (hx : ∀ i, 0 ≤ cubeSign (b i) * x i) (A B : Finset ι) {ρ : ℝ}
    (hcompare :
      let p := (shore b true A).card
      let k := (shore b false A).card
      0 < p → 0 < k →
      ρ * p * k ≤ (p : ℝ) * (shore b false B).card + (k : ℝ) * (shore b true B).card) :
    ρ * difference x (shore b true A) (shore b false A) ≤
      (∑ i ∈ B, ∑ j ∈ A, opposed x b i j) +
        ((A.card : ℝ) - 1) * (∑ i ∈ B, ∑ j ∈ A, loss x b i j) := by
  let P := shore b true A
  let N := shore b false A
  let Q := shore b true B
  let M := shore b false B
  rw [opposed_sum x b hx, loss_sum x b hx]
  change ρ * difference x P N ≤ difference x Q N + difference x P M +
    ((A.card : ℝ) - 1) * (violations x Q P + violations (-x) M N)
  have hnonneg₁ := difference_nonneg x b hx B A
  have hnonneg₂ := difference_nonneg x b hx A B
  have hnonneg₃ : 0 ≤ violations x Q P + violations (-x) M N :=
    add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _)
  by_cases hA : A = ∅
  · subst A
    simp [P, N, shore, difference, violations]
  have hm : 0 ≤ (A.card : ℝ) - 1 := by
    have hcard := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hA)
    have hcast : (0 : ℝ) < A.card := Nat.cast_pos.mpr hcard
    exact sub_nonneg.mpr (by exact_mod_cast hcard)
  have hzero (he : difference x P N = 0) : ρ * difference x P N ≤
      difference x Q N + difference x P M +
        ((A.card : ℝ) - 1) * (violations x Q P + violations (-x) M N) := by
    rw [he, mul_zero]
    exact add_nonneg (add_nonneg hnonneg₁ hnonneg₂) (mul_nonneg hm hnonneg₃)
  by_cases hP : P.Nonempty
  · by_cases hN : N.Nonempty
    · have hp := Finset.card_pos.mpr hP
      have hk := Finset.card_pos.mpr hN
      have hp' : (1 : ℝ) ≤ P.card := by exact_mod_cast hp
      have hk' : (1 : ℝ) ≤ N.card := by exact_mod_cast hk
      have hcard : (P.card : ℝ) + N.card = A.card := by
        exact_mod_cast card_shores b A
      have hkcoef : (N.card : ℝ) ≤ ((A.card : ℝ) - 1) * P.card := by
        nlinarith only [hcard, hp', hk', mul_nonneg hm (sub_nonneg.mpr hp')]
      have hpcoef : (P.card : ℝ) ≤ ((A.card : ℝ) - 1) * N.card := by
        nlinarith only [hcard, hp', hk', mul_nonneg hm (sub_nonneg.mpr hk')]
      have hq := comparison_with_factor x P Q N (Nat.cast_pos.mpr hp) hkcoef
      have hM := comparison_with_factor (-x) N M P (Nat.cast_pos.mpr hk) hpcoef
      rw [difference_swap_neg x P N, difference_swap_neg x P M] at hM
      have hc : ρ * (P.card : ℝ) * N.card ≤ (P.card : ℝ) * M.card + (N.card : ℝ) * Q.card :=
        hcompare hp hk
      have hr : ρ ≤ (Q.card : ℝ) / P.card + M.card / N.card := by
        apply le_of_mul_le_mul_right _ (mul_pos (Nat.cast_pos.mpr hp) (Nat.cast_pos.mpr hk) :
          0 < (P.card : ℝ) * N.card)
        convert hc using 1
        · ring
        · field_simp
          ring
      have ht := mul_le_mul_of_nonneg_right hr (difference_nonneg x b hx A A)
      rw [add_mul] at ht
      linarith only [ht, hq, hM]
    · exact hzero (by simp [difference, Finset.not_nonempty_iff_eq_empty.mp hN])
  · exact hzero (by simp [difference, Finset.not_nonempty_iff_eq_empty.mp hP])

private theorem coordinate_loss_eq (x : ι → ℝ) (b : ι → Bool) (i j : ι) :
    |x i - x j| - cubeSign (b i) * (x i - x j) = 2 * loss x b i j := by
  cases h : b i <;> by_cases hh : x i ≤ x j
  · simp [loss, cubeSign, h, abs_of_nonpos (sub_nonpos.mpr hh), hh]
  · have hh' : x j ≤ x i := (le_of_lt (lt_of_not_ge hh))
    simp [loss, cubeSign, h, abs_of_nonneg (sub_nonneg.mpr hh'),
      max_eq_left (sub_nonneg.mpr hh')]
    ring
  · simp [loss, cubeSign, h, abs_of_nonpos (sub_nonpos.mpr hh), max_eq_left (sub_nonneg.mpr hh)]
    ring
  · have hh' : x j ≤ x i := (le_of_lt (lt_of_not_ge hh))
    simp [loss, cubeSign, h, abs_of_nonneg (sub_nonneg.mpr hh'), max_eq_right (sub_nonpos.mpr hh')]

private theorem distance_split (x : ι → ℝ) (b : ι → Bool)
    (hx : ∀ i, 0 ≤ cubeSign (b i) * x i) (i j : ι) :
    |x i - x j| = opposed x b i j + loss x b i j + loss x b j i := by
  have hi := coordinate_loss_eq x b i j
  have hj := coordinate_loss_eq x b j i
  rw [abs_sub_comm (x j) (x i)] at hj
  by_cases hb : b i = b j
  · simp only [opposed, hb, ite_eq_left] at ⊢
    rw [hb] at hi
    nlinarith only [hi, hj]
  · rw [opposed, ite_eq_right hb]
    cases hs : b i <;> cases ht : b j
    · simp [hs, ht] at hb
    · have hi' : x i ≤ 0 := by simpa [cubeSign, hs] using hx i
      have hj' : 0 ≤ x j := by simpa [cubeSign, ht] using hx j
      simp [loss, cubeSign, hs, ht, hi'.trans hj']
    · have hi' : 0 ≤ x i := by simpa [cubeSign, hs] using hx i
      have hj' : x j ≤ 0 := by simpa [cubeSign, ht] using hx j
      simp [loss, cubeSign, hs, ht, hj'.trans hi']
    · simp [hs, ht] at hb

variable {d : ℕ}

private theorem norm_coord_sum (y z : CoordinateSpace 1 d) :
    ‖y - z‖ = ∑ l : Fin d, |y l - z l| := by
  simpa only [Real.rpow_one, PiLp.sub_apply] using
    coordinate_norm_rpow (p := 1) (by norm_num) (y - z)

private theorem slack_eq (y : ι → CoordinateSpace 1 d) (s : ι → Fin d → Bool) (i j : ι) :
    1 - signDot (s i) (fun l => y i l - y j l) =
      (1 - ‖y i - y j‖) + 2 * ∑ l : Fin d, loss (fun a => y a l) (fun a => s a l) i j := by
  have h := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin d))) rfl (fun l _ =>
    coordinate_loss_eq (fun a => y a l) (fun a => s a l) i j)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  rw [norm_coord_sum, signDot]
  linarith only [h]

variable [Fintype ι] [DecidableEq ι]

private theorem slack_sums (y : ι → CoordinateSpace 1 d) (s : ι → Fin d → Bool)
    (α ε : ι → ℝ) {t : ℝ} (ht : 0 < t) (hα : ∀ i, t ≤ α i)
    (hdiam : ∀ i j, ‖y i - y j‖ ≤ 1)
    (hslack : ∀ j, ∑ i ∈ Finset.univ.erase j,
      α i * (1 - signDot (s i) (fun l => y i l - y j l)) = ε j) (j : ι) :
    (∑ i : ι, ((if i = j then 0 else 1 - ‖y i - y j‖) +
      2 * ∑ l : Fin d, loss (fun a => y a l) (fun a => s a l) i j)) ≤ ε j / t := by
  let f (i : ι) := (if i = j then 0 else 1 - ‖y i - y j‖) +
    2 * ∑ l : Fin d, loss (fun a => y a l) (fun a => s a l) i j
  have hf : ∀ i, 0 ≤ f i := fun i => add_nonneg
    (by by_cases hi : i = j <;> simp [hi, sub_nonneg.mpr (hdiam i j)])
    (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => le_max_right _ _))
  change ∑ i, f i ≤ ε j / t
  have hdiag : f j = 0 := by simp [f, loss]
  apply (le_div_iff₀ ht).mpr
  rw [← Finset.sum_erase Finset.univ hdiag, Finset.sum_mul, ← hslack j]
  apply Finset.sum_le_sum
  intro i hi
  have he := slack_eq y s i j
  have hne := (Finset.mem_erase.mp hi).1
  have hp := mul_le_mul_of_nonneg_left (hα i) (hf i)
  simpa only [f, ite_eq_right hne, he, mul_comm] using hp

private def cloudOpp (y : ι → CoordinateSpace 1 d) (s : ι → Fin d → Bool) (i j : ι) : ℝ :=
  ∑ l : Fin d, opposed (fun a => y a l) (fun a => s a l) i j

private def cloudLoss (y : ι → CoordinateSpace 1 d) (s : ι → Fin d → Bool) (i j : ι) : ℝ :=
  ∑ l : Fin d, loss (fun a => y a l) (fun a => s a l) i j

private def cloudGap (y : ι → CoordinateSpace 1 d) (i j : ι) : ℝ :=
  if i = j then 0 else 1 - ‖y i - y j‖

omit [Fintype ι] [DecidableEq ι] in
private theorem cloudOpp_le_norm (y : ι → CoordinateSpace 1 d) (s : ι → Fin d → Bool) (i j : ι) :
    cloudOpp y s i j ≤ ‖y i - y j‖ := by
  rw [norm_coord_sum]
  apply Finset.sum_le_sum
  intro l _
  unfold opposed
  split
  · exact abs_nonneg _
  · rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem cloudLoss_nonneg (y : ι → CoordinateSpace 1 d) (s : ι → Fin d → Bool) (i j : ι) :
    0 ≤ cloudLoss y s i j :=
  Finset.sum_nonneg fun _ _ => le_max_right _ _

omit [Fintype ι] [DecidableEq ι] in
private theorem cloud_pair_split (y : ι → CoordinateSpace 1 d) (s : ι → Fin d → Bool)
    (hsign : ∀ i l, 0 ≤ cubeSign (s i l) * y i l) (i j : ι) :
    ‖y i - y j‖ = cloudOpp y s i j + cloudLoss y s i j + cloudLoss y s j i := by
  rw [norm_coord_sum, cloudOpp, cloudLoss, cloudLoss, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => distance_split (fun a => y a l) (fun a => s a l)
    (fun a => hsign a l) i j

omit [Fintype ι] in
private theorem gap_sum (y : ι → CoordinateSpace 1 d) (A : Finset ι) {j : ι} (hj : j ∈ A) :
    (∑ i ∈ A, cloudGap y i j) = (A.card : ℝ) - 1 - ∑ i ∈ A, ‖y i - y j‖ := by
  rw [← Finset.sum_erase A (f := fun i => cloudGap y i j) (show cloudGap y j j = 0 by simp [cloudGap]),
    ← Finset.sum_erase A (f := fun i => ‖y i - y j‖) (show ‖y j - y j‖ = 0 by simp)]
  have he : ∑ i ∈ A.erase j, cloudGap y i j =
      ∑ i ∈ A.erase j, (1 - ‖y i - y j‖) := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [cloudGap, (Finset.mem_erase.mp hi).1]
  rw [he, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_erase_of_mem hj, Nat.cast_sub (Finset.card_pos.mpr ⟨j, hj⟩)]
  norm_num

private theorem group_distances (y : ι → CoordinateSpace 1 d) (s : ι → Fin d → Bool)
    (hsign : ∀ i l, 0 ≤ cubeSign (s i l) * y i l)
    (hdiam : ∀ i j, ‖y i - y j‖ ≤ 1) (A : Finset ι) (ε : ι → ℝ) {t : ℝ}
    (hslack : ∀ j, (∑ i : ι, (cloudGap y i j + 2 * cloudLoss y s i j)) ≤ ε j / t) :
    (A.card : ℝ) * ((A.card : ℝ) - 1) / 2 - (∑ j ∈ A, ε j) / (2 * t) ≤
      (∑ i ∈ A, ∑ j ∈ A, cloudOpp y s i j) / 2 := by
  have hgap : ∑ j ∈ A, ∑ i ∈ A, cloudGap y i j =
      (A.card : ℝ) * ((A.card : ℝ) - 1) - ∑ j ∈ A, ∑ i ∈ A, ‖y i - y j‖ := by
    rw [← nsmul_eq_mul, ← Finset.sum_const (s := A) ((A.card : ℝ) - 1), ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j hj => gap_sum y A hj
  have hdist : (∑ j ∈ A, ∑ i ∈ A, ‖y i - y j‖) =
      (∑ j ∈ A, ∑ i ∈ A, cloudOpp y s i j) +
        2 * ∑ j ∈ A, ∑ i ∈ A, cloudLoss y s i j := by
    simp_rw [cloud_pair_split y s hsign, Finset.sum_add_distrib]
    rw [← Finset.sum_comm (s := A) (t := A) (f := fun i j => cloudLoss y s i j), two_mul]
    ring
  have hsum : ∑ j ∈ A, ∑ i ∈ A, (cloudGap y i j + 2 * cloudLoss y s i j) ≤
      ∑ j ∈ A, ε j / t := by
    apply Finset.sum_le_sum
    intro j _
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) ?_).trans (hslack j)
    intro i _ _
    have hg : 0 ≤ cloudGap y i j := by
      unfold cloudGap
      split
      · exact le_rfl
      · exact sub_nonneg.mpr (hdiam i j)
    exact add_nonneg hg (mul_nonneg (by norm_num) (cloudLoss_nonneg y s i j))
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [hgap, hdist, ← Finset.sum_div, Finset.sum_comm (s := A) (t := A)
    (f := fun j i => cloudOpp y s i j)] at hsum
  have hhalf : (∑ j ∈ A, ε j) / (2 * t) = ((∑ j ∈ A, ε j) / t) / 2 := by
    rw [div_div, mul_comm t 2]
  rw [hhalf]
  linarith only [hsum]

/-- Contact deficits bound the loss in comparing opposite-sign distances within a
group to those from the group to its complement. The true shore has size `h`
in each coordinate. -/
theorem two_group_clamping {h : ℕ}
    (y : ι → CoordinateSpace 1 d) (s : ι → Fin d → Bool) (α ε : ι → ℝ)
    (A : Finset ι) {t ρ : ℝ}
    (hcard : Fintype.card ι = 2 * h + 1)
    (hshore : ∀ l, (Finset.univ.filter (fun i => s i l = true)).card = h)
    (hsign : ∀ i l, 0 ≤ cubeSign (s i l) * y i l)
    (hdiam : ∀ i j, ‖y i - y j‖ ≤ 1)
    (ht : 0 < t) (hα : ∀ i, t ≤ α i)
    (hslack : ∀ j, ∑ i ∈ Finset.univ.erase j,
      α i * (1 - signDot (s i) (fun l => y i l - y j l)) = ε j)
    (hρ : 0 ≤ ρ)
    (hcompare : ∀ l,
      let k := ((A.filter fun i => s i l = false).card : ℝ)
      let m := (A.card : ℝ)
      0 < k → k < m →
      ρ * k * (m - k) ≤ (m - k) * ((h : ℝ) + 1 - k) + k * ((h : ℝ) - m + k)) :
    let m := (A.card : ℝ)
    let E := ∑ i ∈ A, ε i
    m * (2 * (h : ℝ) + 1 - m) ≥
      ρ * (m * (m - 1) / 2 - E / (2 * t)) - (m - 1) * (E / (2 * t)) := by
  let B := Finset.univ \ A
  let m := (A.card : ℝ)
  let E := ∑ i ∈ A, ε i
  change ρ * (m * (m - 1) / 2 - E / (2 * t)) - (m - 1) * (E / (2 * t)) ≤
    m * (2 * (h : ℝ) + 1 - m)
  by_cases hm : A.Nonempty
  · have hm₁ : 1 ≤ m := by
      change (1 : ℝ) ≤ A.card
      exact_mod_cast (show 1 ≤ A.card from Finset.card_pos.mpr hm)
    have hB : (B.card : ℝ) = 2 * (h : ℝ) + 1 - m := by
      have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
      simp only [Finset.card_univ, hcard] at h
      apply eq_sub_of_add_eq
      dsimp [B, m]
      exact_mod_cast h
    have hslack' : ∀ j, (∑ i : ι, (cloudGap y i j + 2 * cloudLoss y s i j)) ≤ ε j / t :=
      slack_sums y s α ε ht hα hdiam hslack
    have hinside := group_distances y s hsign hdiam A ε hslack'
    have hcross : (∑ i ∈ B, ∑ j ∈ A, cloudOpp y s i j) ≤ m * B.card := by
      calc
        _ ≤ ∑ _i ∈ B, ∑ _j ∈ A, (1 : ℝ) := Finset.sum_le_sum fun i _ =>
          Finset.sum_le_sum fun j _ => (cloudOpp_le_norm y s i j).trans (hdiam i j)
        _ = _ := by simp [m, nsmul_eq_mul, mul_comm]
    have hloss : (∑ i ∈ B, ∑ j ∈ A, cloudLoss y s i j) ≤ E / (2 * t) := by
      have hsum : ∑ j ∈ A, ∑ i ∈ B, 2 * cloudLoss y s i j ≤ ∑ j ∈ A, ε j / t := by
        apply Finset.sum_le_sum
        intro j _
        refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B) ?_).trans ?_
        · intro i _ _
          exact mul_nonneg (by norm_num) (cloudLoss_nonneg y s i j)
        refine (Finset.sum_le_sum fun i _ => le_add_of_nonneg_left ?_).trans (hslack' j)
        unfold cloudGap
        split
        · exact le_rfl
        · exact sub_nonneg.mpr (hdiam i j)
      simp_rw [← Finset.mul_sum] at hsum
      rw [← Finset.sum_div, Finset.sum_comm (s := A) (t := B)] at hsum
      change 2 * (∑ i ∈ B, ∑ j ∈ A, cloudLoss y s i j) ≤ E / t at hsum
      rw [show E / (2 * t) = (E / t) / 2 by rw [div_div, mul_comm t 2]]
      linarith only [hsum]
    have hcoordinate (l : Fin d) :
        ρ * difference (fun i => y i l) (shore (fun i => s i l) true A)
            (shore (fun i => s i l) false A) ≤
          (∑ i ∈ B, ∑ j ∈ A, opposed (fun i => y i l) (fun i => s i l) i j) +
            (m - 1) * (∑ i ∈ B, ∑ j ∈ A, loss (fun i => y i l) (fun i => s i l) i j) := by
      let b (i : ι) := s i l
      apply coordinate_comparison (fun i => y i l) b (fun i => hsign i l) A B
      intro p k hp hk
      have hA : (p : ℝ) + k = m := by
        dsimp [p, k, m]
        exact_mod_cast card_shores b A
      have hT : (shore b true (Finset.univ : Finset ι)).card = h := hshore l
      have hF : (shore b false (Finset.univ : Finset ι)).card = h + 1 := by
        have h := card_shores b (Finset.univ : Finset ι)
        rw [hT, Finset.card_univ, hcard] at h
        omega
      have hshoreB (c : Bool) : (shore b c B).card + (shore b c A).card =
          (shore b c (Finset.univ : Finset ι)).card := by
        have he : shore b c B = shore b c Finset.univ \ shore b c A := by
          ext i
          simp [shore, B, and_comm]
          tauto
        rw [he]
        exact Finset.card_sdiff_add_card_eq_card
          (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
      have hQ : (shore b true B).card + p = h := (hshoreB true).trans hT
      have hM : (shore b false B).card + k = h + 1 := (hshoreB false).trans hF
      have hQ' : (shore b true B).card + (p : ℝ) = h := by exact_mod_cast hQ
      have hM' : (shore b false B).card + (k : ℝ) = (h : ℝ) + 1 := by exact_mod_cast hM
      have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr hp
      have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have heq : (p : ℝ) = m - k := by linarith only [hA]
      have hkm : (k : ℝ) < m := by linarith only [hA, hp']
      have hc := hcompare l hk' hkm
      change ρ * (k : ℝ) * (m - k) ≤
        (m - k) * ((h : ℝ) + 1 - k) + k * ((h : ℝ) - m + k) at hc
      rw [show (shore b true B).card = (h : ℝ) - m + k by linarith only [hA, hQ'],
        show (shore b false B).card = (h : ℝ) + 1 - k by linarith only [hM'], heq]
      simpa only [mul_assoc, mul_comm, mul_left_comm] using hc
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin d))) fun l _ => hcoordinate l
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have hsum_opp (C D : Finset ι) :
        (∑ l : Fin d, ∑ i ∈ C, ∑ j ∈ D,
          opposed (fun i => y i l) (fun i => s i l) i j) =
          ∑ i ∈ C, ∑ j ∈ D, cloudOpp y s i j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    have hsum_loss :
        (∑ l : Fin d, ∑ i ∈ B, ∑ j ∈ A, loss (fun i => y i l) (fun i => s i l) i j) =
          ∑ i ∈ B, ∑ j ∈ A, cloudLoss y s i j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    have hdiff :
        (∑ l : Fin d, difference (fun i => y i l) (shore (fun i => s i l) true A)
          (shore (fun i => s i l) false A)) =
          (∑ i ∈ A, ∑ j ∈ A, cloudOpp y s i j) / 2 := by
      rw [← hsum_opp A A]
      simp_rw [opposed_sum _ _ (fun i => hsign i _), Finset.sum_add_distrib]
      ring
    rw [hdiff, hsum_opp B A, hsum_loss] at hsum
    have hi := mul_le_mul_of_nonneg_left hinside hρ
    have hl := mul_le_mul_of_nonneg_left hloss (sub_nonneg.mpr hm₁)
    rw [hB] at hcross
    linarith only [hi, hl, hsum, hcross]
  · have hA : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hm
    simp [m, E, hA]

end
end SimpleGraph.L1JungGap
