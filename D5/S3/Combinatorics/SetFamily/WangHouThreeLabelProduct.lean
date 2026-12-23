/- GID: D5/S3/Combinatorics/SetFamily/WangHouThreeLabelProduct
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SetFamily/WangHouThreeLabelProduct
   mirror-E: none(waiver:general-structural-theorem)
   anchors: []
   utility: none
   digest: The sharp three-label product is attained precisely by common balanced slices. -/

import D5.S3.Combinatorics.SetFamily.WangHouThreeLabelBalancedSlices

/-!
# The exact Wang–Hou product for three labels

For three labels, a strict width comparison reduces the interior optimizer
classification to the critical width case. The two endpoint thresholds
follow from the full universe and common singleton families.
-/

set_option autoImplicit false

open scoped BigOperators

namespace D5.S3.Combinatorics.SetFamily.WangHouThreeLabelProduct

open WangHouThreeLabelSlices WangHouThreeLabelBalancedSlices

/-- For t = k the nonempty feasible pairs are exactly common singletons. -/
theorem top_threshold_iff {k : ℕ} {A B : Finset M} (hA : A.Nonempty) (hB : B.Nonempty)
    (hkA : IsKFamily k A) (hkB : IsKFamily k B) :
    CrossIntersects k A B ↔ ∃ x, x.card = k ∧ A = {x} ∧ B = {x} := by
  constructor
  · intro h
    have eq_of_cross {x y : M} (hx : x ∈ A) (hy : y ∈ B) : x = y := by
      have hcount := (intersection_ge_iff le_rfl (hkA x hx) (hkB y hy)).mp (h x hx y hy)
      apply Multiset.ext'
      intro i
      have hi := hcount i
      omega
    obtain ⟨x, hx⟩ := hA
    obtain ⟨y, hy⟩ := hB
    have hxy := eq_of_cross hx hy
    refine ⟨x, hkA x hx, ?_, ?_⟩
    · ext z
      simp only [Finset.mem_singleton]
      exact ⟨fun hz => (eq_of_cross hz hy).trans hxy.symm, fun hz => hz.symm ▸ hx⟩
    · ext z
      simp only [Finset.mem_singleton]
      exact ⟨fun hz => (eq_of_cross hx hz).symm, fun hz => hz.symm ▸ (hxy ▸ hy)⟩
  · rintro ⟨x, hx, rfl, rfl⟩ a ha b hb
    obtain rfl := Finset.mem_singleton.mp ha
    obtain rfl := Finset.mem_singleton.mp hb
    exact (intersection_ge_iff le_rfl hx hx).mpr (fun _ => by simp)

theorem top_threshold_product {k : ℕ} {A B : Finset M} (hkA : IsKFamily k A)
    (hkB : IsKFamily k B) (h : CrossIntersects k A B) :
    A.card * B.card ≤ 1 ∧
      (A.card * B.card = 1 ↔ ∃ x, x.card = k ∧ A = {x} ∧ B = {x}) := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  rcases B.eq_empty_or_nonempty with rfl | hB
  · simp
  obtain ⟨x, hx, rfl, rfl⟩ := (top_threshold_iff hA hB hkA hkB).mp h
  simp [hx]

/-- For t = 0 the product is maximal exactly for two full universes. -/
theorem zero_threshold_product {k : ℕ} {A B : Finset M} (hkA : IsKFamily k A)
    (hkB : IsKFamily k B) :
    A.card * B.card ≤ ((k + 2).choose 2) ^ 2 ∧
      (A.card * B.card = ((k + 2).choose 2) ^ 2 ↔
        A = uniformUniverse k ∧ B = uniformUniverse k) := by
  let U := uniformUniverse k
  have hU : U.card = (k + 2).choose 2 := card_uniformUniverse k
  have hp : 0 < U.card := by
    rw [hU]
    exact Nat.choose_pos (by omega)
  have hsA : A ⊆ U := fun a ha => mem_uniformUniverse.mpr (hkA a ha)
  have hsB : B ⊆ U := fun b hb => mem_uniformUniverse.mpr (hkB b hb)
  have hcA := Finset.card_le_card hsA
  have hcB := Finset.card_le_card hsB
  rw [← hU, pow_two]
  refine ⟨Nat.mul_le_mul hcA hcB, ⟨?_, ?_⟩⟩
  · intro h
    refine ⟨Finset.eq_of_subset_of_card_le hsA ?_, Finset.eq_of_subset_of_card_le hsB ?_⟩
    · by_contra! hlt
      have hstrict := (Nat.mul_le_mul_left A.card hcB).trans_lt
        (Nat.mul_lt_mul_of_pos_right hlt hp)
      exact (ne_of_lt hstrict) h
    · by_contra! hlt
      have hstrict := (Nat.mul_le_mul_right B.card hcA).trans_lt
        (Nat.mul_lt_mul_of_pos_left hlt hp)
      exact (ne_of_lt hstrict) h
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem bestSize_zero (k : ℕ) : bestSize k 0 = 1 := by
  simp [bestSize, bestLevel]

private theorem bestSize_self (k : ℕ) : bestSize k k = (k + 2).choose 2 := by
  have h : bestLevel k k = k := by unfold bestLevel; omega
  simp [bestSize, h]

-- The argument of these polynomials is twice the total width. The factor
-- 48 clears denominators both at integer widths and at their midpoints.
private def widthQuadratic (x : ℤ) : ℤ := (x + 6) ^ 2 + 12

private def clippedQuadratic (k x : ℤ) : ℤ :=
  widthQuadratic x - 3 * (max (x - 4 * k) 0) ^ 2

private theorem widthQuadratic_pos (x : ℤ) : 0 < widthQuadratic x := by
  unfold widthQuadratic
  have h := sq_nonneg (x + 6)
  omega

private theorem widthQuadratic_lt {x y : ℤ} (hx : 0 ≤ x) (hxy : x < y) :
    widthQuadratic x < widthQuadratic y := by
  unfold widthQuadratic
  have h := mul_pos (show 0 < y - x by omega) (show 0 < y + x + 12 by omega)
  nlinarith only [h]

private theorem widthQuadratic_le {x y : ℤ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    widthQuadratic x ≤ widthQuadratic y :=
  hxy.eq_or_lt.elim (fun h => h ▸ le_rfl) (fun h => (widthQuadratic_lt hx h).le)

private theorem unclipped {k x : ℤ} (h : x ≤ 4 * k) :
    clippedQuadratic k x = widthQuadratic x := by
  simp [clippedQuadratic, max_eq_right (show x - 4 * k ≤ 0 by omega)]

private theorem clipped {k x : ℤ} (h : 4 * k ≤ x) :
    clippedQuadratic k x = widthQuadratic x - 3 * (x - 4 * k) ^ 2 := by
  rw [clippedQuadratic, max_eq_left (show 0 ≤ x - 4 * k by omega)]

private theorem clippedQuadratic_le_widthQuadratic (k x : ℤ) :
    clippedQuadratic k x ≤ widthQuadratic x := by
  unfold clippedQuadratic
  nlinarith only [sq_nonneg (max (x - 4 * k) 0)]

private theorem clippedQuadratic_lt {k x y : ℤ} (_hk : 0 ≤ k)
    (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 6 * k) :
    clippedQuadratic k x < clippedQuadratic k y := by
  have hi {a b : ℤ} (ha : 4 * k ≤ a) (hab : a < b) (hb : b ≤ 6 * k) :
      clippedQuadratic k a < clippedQuadratic k b := by
    rw [clipped ha, clipped (ha.trans hab.le)]
    unfold widthQuadratic
    have h := mul_pos (show 0 < b - a by omega)
      (show 0 < 12 + 24 * k - 2 * (a + b) by omega)
    nlinarith only [h]
  by_cases hxc : 4 * k ≤ x
  · exact hi hxc hxy hy
  by_cases hyc : y ≤ 4 * k
  · rw [unclipped (by omega : x ≤ 4 * k), unclipped hyc]
    exact widthQuadratic_lt hx hxy
  · calc
      clippedQuadratic k x < clippedQuadratic k (4 * k) := by
        rw [unclipped (by omega : x ≤ 4 * k), unclipped le_rfl]
        exact widthQuadratic_lt hx (by omega)
      _ < clippedQuadratic k y := hi le_rfl (by omega) hy

private theorem clippedQuadratic_pos {k x : ℤ} (hk : 0 ≤ k)
    (hx : 0 ≤ x) (hmax : x ≤ 6 * k) : 0 < clippedQuadratic k x := by
  have h0 : 0 < clippedQuadratic k 0 := by
    rw [unclipped (by omega : 0 ≤ 4 * k)]
    exact widthQuadratic_pos _
  rcases hx.eq_or_lt with h | h
  · simpa only [← h] using h0
  · exact h0.trans (clippedQuadratic_lt hk le_rfl h hmax)

-- At a fixed midpoint, the unclipped product decreases with the radius.
private theorem widthQuadratic_product_lt {m q r : ℤ} (hq : 0 ≤ q)
    (hqr : q < r) (hr : r ≤ m) :
    widthQuadratic (m - r) * widthQuadratic (m + r) <
      widthQuadratic (m - q) * widthQuadratic (m + q) := by
  have hm : 0 ≤ m := by omega
  have hr2 := mul_self_le_mul_self (show 0 ≤ r by omega) hr
  have hq2 := mul_self_le_mul_self hq (show q ≤ m by omega)
  have hfactor : 0 < 2 * (m + 6) ^ 2 - 24 - q ^ 2 - r ^ 2 := by
    nlinarith only [hm, hr2, hq2]
  have hpos := mul_pos (mul_pos (sub_pos.mpr hqr) (show 0 < r + q by omega)) hfactor
  unfold widthQuadratic
  nlinarith only [hpos]

-- On the clipped side, the ratio of the clipped to the unclipped value decreases.
private theorem clipped_ratio_le {k x y : ℤ} (hk : 0 ≤ k)
    (hx : 4 * k ≤ x) (hxy : x ≤ y) :
    clippedQuadratic k y * widthQuadratic x ≤ clippedQuadratic k x * widthQuadratic y := by
  have hy := hx.trans hxy
  have ha : 0 ≤ (x - 4 * k) * (y + 6) :=
    mul_nonneg (by omega) (by omega)
  have hab : (x - 4 * k) * (y + 6) ≤ (y - 4 * k) * (x + 6) := by
    have h := mul_nonneg (show 0 ≤ y - x by omega) (show 0 ≤ 4 * k + 6 by omega)
    nlinarith only [h]
  have hprod := mul_self_le_mul_self ha hab
  have hs := mul_self_le_mul_self (show 0 ≤ x - 4 * k by omega)
    (show x - 4 * k ≤ y - 4 * k by omega)
  rw [clipped hy, clipped hx]
  unfold widthQuadratic
  nlinarith only [hprod, hs]

private theorem clipped_product_at_midpoint {k m r : ℤ} (hk : 0 ≤ k)
    (hr : 0 < r) (hlo : r ≤ m) (hhi : m + r ≤ 6 * k) :
    clippedQuadratic k (m - r) * clippedQuadratic k (m + r) <
      clippedQuadratic k m ^ 2 := by
  have quadratic_side {q : ℤ} (hq : 0 < q) (ha : 4 * k ≤ m - q)
      (hb : m + q ≤ 6 * k) :
      clippedQuadratic k (m - q) * clippedQuadratic k (m + q) <
        clippedQuadratic k m ^ 2 := by
    let a := clippedQuadratic k (m - q)
    let b := clippedQuadratic k (m + q)
    let c := clippedQuadratic k m
    have hac : a + b = 2 * c - 4 * q ^ 2 := by
      dsimp [a, b, c]
      rw [clipped ha, clipped (by omega : 4 * k ≤ m + q), clipped (by omega : 4 * k ≤ m)]
      unfold widthQuadratic
      ring
    have hsum : a + b < 2 * c := by nlinarith only [hac, sq_pos_of_pos hq]
    have hn : 0 ≤ a + b := add_nonneg
      (clippedQuadratic_pos hk (by omega) (by omega)).le
      (clippedQuadratic_pos hk (by omega) hb).le
    have hsq := mul_self_lt_mul_self hn hsum
    change a * b < c ^ 2
    nlinarith only [hsq, sq_nonneg (a - b)]
  by_cases hm : m ≤ 4 * k
  · rw [unclipped hm, pow_two]
    have hmid := widthQuadratic_product_lt (m := m) (q := 0) le_rfl hr hlo
    simp only [sub_zero, add_zero] at hmid
    exact
      (mul_le_mul (clippedQuadratic_le_widthQuadratic k (m - r))
        (clippedQuadratic_le_widthQuadratic k (m + r))
        (clippedQuadratic_pos hk (by omega) hhi).le (widthQuadratic_pos _).le).trans_lt hmid
  by_cases hw : 4 * k ≤ m - r
  · exact quadratic_side hr hw hhi
  let q := m - 4 * k
  have hq : 0 < q := by dsimp [q]; omega
  have hqr : q < r := by dsimp [q]; omega
  have hleft : m - q = 4 * k := by dsimp [q]; omega
  have hright : 4 * k ≤ m + q := by omega
  have hbase := quadratic_side hq hleft.ge (by omega : m + q ≤ 6 * k)
  suffices hmove : clippedQuadratic k (m - r) * clippedQuadratic k (m + r) <
      clippedQuadratic k (m - q) * clippedQuadratic k (m + q) from hmove.trans hbase
  rw [unclipped (by omega : m - r ≤ 4 * k), unclipped hleft.le]
  have hscaled :
      (widthQuadratic (m - r) * clippedQuadratic k (m + r)) * widthQuadratic (m + q) <
        (widthQuadratic (m - q) * clippedQuadratic k (m + q)) * widthQuadratic (m + q) := by
    calc
      _ = widthQuadratic (m - r) * (clippedQuadratic k (m + r) * widthQuadratic (m + q)) :=
        mul_assoc _ _ _
      _ ≤ widthQuadratic (m - r) * (clippedQuadratic k (m + q) * widthQuadratic (m + r)) :=
        mul_le_mul_of_nonneg_left (clipped_ratio_le hk hright (by omega))
          (widthQuadratic_pos _).le
      _ = (widthQuadratic (m - r) * widthQuadratic (m + r)) * clippedQuadratic k (m + q) := by
        ring
      _ < (widthQuadratic (m - q) * widthQuadratic (m + q)) * clippedQuadratic k (m + q) :=
        mul_lt_mul_of_pos_right (widthQuadratic_product_lt hq.le hqr hlo)
          (clippedQuadratic_pos hk (by omega) (by omega))
      _ = _ := by ring
  exact lt_of_mul_lt_mul_right hscaled (widthQuadratic_pos (m + q)).le

private theorem clipped_product_lt {k W V M : ℤ} (hk : 0 ≤ k)
    (hW : 0 ≤ W) (hWV : W ≤ V) (hV : V ≤ 3 * k) (hM : M ≤ 3 * k)
    (hbudget : W + V ≤ 2 * M) (hne : W < V ∨ W + V < 2 * M) :
    clippedQuadratic k (2 * W) * clippedQuadratic k (2 * V) <
      clippedQuadratic k (2 * M) ^ 2 := by
  have hnonneg : 0 ≤ W + V := by omega
  by_cases h : W < V
  · have hprod := clipped_product_at_midpoint (m := W + V) (r := V - W)
      hk (by omega) (by omega) (by omega)
    rw [show W + V - (V - W) = 2 * W by omega, show W + V + (V - W) = 2 * V by omega] at hprod
    apply hprod.trans_le
    rcases hbudget.eq_or_lt with heq | hlt
    · rw [heq]
    · simp only [pow_two]
      exact mul_self_le_mul_self (clippedQuadratic_pos hk hnonneg (by omega)).le
        (clippedQuadratic_lt hk hnonneg hlt (by omega)).le
  · have hw : V = W := by omega
    subst V
    rw [pow_two]
    exact mul_self_lt_mul_self (clippedQuadratic_pos hk (by omega) (by omega)).le
      (clippedQuadratic_lt hk (by omega) (by omega) (by omega))

private theorem widthPenalty_ge_two {w : Fin 3 → ℕ} (h : ¬ 3 ∣ ∑ i, w i) :
    2 ≤ widthPenalty w := by
  have hdiff : w 0 ≠ w 1 ∨ w 0 ≠ w 2 := by
    by_contra! heq
    apply h
    rw [Fin.sum_univ_three]
    exact ⟨w 0, by omega⟩
  have hsq {a b : ℕ} (hne : a ≠ b) : 1 ≤ ((a : ℤ) - b) ^ 2 := by
    have hz : (a : ℤ) - b ≠ 0 := by omega
    have hp := sq_pos_of_ne_zero hz
    omega
  unfold widthPenalty
  by_cases h01 : w 0 = w 1
  · have h02 := hdiff.resolve_left (not_not_intro h01)
    have h12 : w 1 ≠ w 2 := h01 ▸ h02
    linarith only [hsq h02, hsq h12, sq_nonneg ((w 0 : ℤ) - w 1)]
  · by_cases h02 : w 0 = w 2
    · have h12 : w 1 ≠ w 2 := by omega
      linarith only [hsq h01, hsq h12, sq_nonneg ((w 0 : ℤ) - w 2)]
    · linarith only [hsq h01, hsq h02, sq_nonneg ((w 1 : ℤ) - w 2)]

private theorem total_width_le {k : ℕ} {A : Finset M}
    (hA : A.Nonempty) (hk : IsKFamily k A) :
    ∑ i, width A hA i ≤ 3 * k := by
  have hw := (actual_slice_range hA hk).1
  have hs : level k A hA ≤ k := Nat.sub_le _ _
  rw [Fin.sum_univ_three]
  have h0 := hw 0
  have h1 := hw 1
  have h2 := hw 2
  omega

private theorem actual_card_scaled {k : ℕ} {A : Finset M}
    (hA : A.Nonempty) (hk : IsKFamily k A) :
    let W : ℤ := (∑ i, width A hA i : ℕ)
    48 * (A.card : ℤ) ≤ widthQuadratic (2 * W) -
      12 * (2 * (level k A hA : ℤ) - W) ^ 2 - 8 * widthPenalty (width A hA) := by
  have hcard : (A.card : ℤ) ≤ (boxSlice k (lower A hA) (upper A hA)).card := by
    exact_mod_cast Finset.card_le_card (subset_boxSlice hA hk)
  have hquad := actual_card_quadratic hA hk
  dsimp only at hquad ⊢
  unfold widthQuadratic
  nlinarith only [hcard, hquad]

private theorem actual_card_le_clipped {k : ℕ} {A : Finset M}
    (hA : A.Nonempty) (hk : IsKFamily k A) :
    48 * (A.card : ℤ) ≤ clippedQuadratic k (2 * ((∑ i, width A hA i : ℕ) : ℤ)) := by
  let W : ℤ := (∑ i, width A hA i : ℕ)
  let s : ℤ := level k A hA
  have hs : s ≤ k := by
    dsimp only [s]
    exact_mod_cast (show level k A hA ≤ k from Nat.sub_le _ _)
  have hcard : 48 * (A.card : ℤ) ≤ widthQuadratic (2 * W) -
      12 * (2 * s - W) ^ 2 - 8 * widthPenalty (width A hA) := actual_card_scaled hA hk
  have hp := widthPenalty_nonneg (width A hA)
  change _ ≤ clippedQuadratic k (2 * W)
  by_cases h : W ≤ 2 * (k : ℤ)
  · rw [unclipped (by omega : 2 * W ≤ 4 * (k : ℤ))]
    linarith only [hcard, hp, sq_nonneg (2 * s - W)]
  · rw [clipped (by omega : 4 * (k : ℤ) ≤ 2 * W)]
    have hsq := mul_self_le_mul_self (show 0 ≤ W - 2 * (k : ℤ) by omega)
      (show W - 2 * (k : ℤ) ≤ W - 2 * s by omega)
    nlinarith only [hcard, hp, hsq]

private theorem actual_card_le_unclipped {k : ℕ} {A : Finset M}
    (hA : A.Nonempty) (hk : IsKFamily k A) :
    48 * (A.card : ℤ) ≤ widthQuadratic (2 * ((∑ i, width A hA i : ℕ) : ℤ)) :=
  (actual_card_le_clipped hA hk).trans (clippedQuadratic_le_widthQuadratic _ _)

private theorem actual_card_le_unbalanced {k : ℕ} {A : Finset M}
    (hA : A.Nonempty) (hk : IsKFamily k A) (h : ¬ 3 ∣ ∑ i, width A hA i) :
    48 * (A.card : ℤ) ≤ widthQuadratic (2 * ((∑ i, width A hA i : ℕ) : ℤ)) - 16 := by
  have hc := actual_card_scaled hA hk
  dsimp only at hc
  linarith only [hc, widthPenalty_ge_two h, sq_nonneg (2 * (level k A hA : ℤ) -
    ((∑ i, width A hA i : ℕ) : ℤ))]

private theorem ordered_noncritical_width_product {k d : ℕ} (hd : d ≤ k) (hdpos : 0 < d)
    {A B : Finset M} (hA : A.Nonempty) (hB : B.Nonempty)
    (hkA : IsKFamily k A) (hkB : IsKFamily k B)
    (hbudget : (∑ i, width A hA i) + (∑ i, width B hB i) ≤ 6 * d)
    (hne : ((∑ i, width A hA i), (∑ i, width B hB i)) ≠ (3 * d, 3 * d))
    (horder : (∑ i, width A hA i) ≤ ∑ i, width B hB i) :
    A.card * B.card < bestSize k d ^ 2 := by
  let W : ℤ := (∑ i, width A hA i : ℕ)
  let V : ℤ := (∑ i, width B hB i : ℕ)
  let center : ℤ := 3 * (d : ℤ)
  let L : ℤ := center + 3
  have hW : 0 ≤ W := Int.natCast_nonneg _
  have hV : 0 ≤ V := Int.natCast_nonneg _
  have hWV : W ≤ V := by
    dsimp only [W, V]
    exact_mod_cast horder
  have hVmax : V ≤ 3 * (k : ℤ) := by
    dsimp only [V]
    exact_mod_cast total_width_le hB hkB
  have hMmax : center ≤ 3 * (k : ℤ) := by dsimp [center]; omega
  have hsum : W + V ≤ 2 * center := by dsimp [W, V, center]; omega
  have hdiff : W < V ∨ W + V < 2 * center := by
    by_contra! h
    apply hne
    apply Prod.ext <;> dsimp [W, V, center] at h ⊢ <;> omega
  have hbest : 48 * (bestSize k d : ℤ) =
      4 * L ^ 2 + 12 - 12 * (2 * (bestLevel k d : ℤ) - center) ^ 2 := by
    have hb := bestSize_quadratic hd
    dsimp [L, center]
    linarith only [hb]
  have compare {a b : ℤ} (ha : 48 * (A.card : ℤ) ≤ a)
      (hb : 48 * (B.card : ℤ) ≤ b) (hp : a * b < (48 * (bestSize k d : ℤ)) ^ 2) :
      A.card * B.card < bestSize k d ^ 2 := by
    have ha0 : 0 ≤ 48 * (A.card : ℤ) := by positivity
    have hz := (mul_le_mul ha hb (by positivity) (ha0.trans ha)).trans_lt hp
    have hcast : (A.card : ℤ) * (B.card : ℤ) < (bestSize k d : ℤ) ^ 2 := by
      nlinarith only [hz]
    exact_mod_cast hcast
  by_cases hclip : 2 * (k : ℤ) ≤ center
  · have hlevel : bestLevel k d = k := by dsimp [bestLevel, center] at hclip ⊢; omega
    have heq : clippedQuadratic k (2 * center) = 48 * (bestSize k d : ℤ) := by
      rw [clipped (by omega : 4 * (k : ℤ) ≤ 2 * center), widthQuadratic]
      rw [hlevel] at hbest
      dsimp [L] at hbest
      nlinarith only [hbest]
    apply compare (actual_card_le_clipped hA hkA) (actual_card_le_clipped hB hkB)
    rw [← heq]
    exact clipped_product_lt (Int.natCast_nonneg _) hW hWV hVmax hMmax hsum hdiff
  by_cases heven : center % 2 = 0
  · have hlevel : 2 * (bestLevel k d : ℤ) = center := by
      dsimp [bestLevel, center] at heven hclip ⊢
      omega
    have heq : clippedQuadratic k (2 * center) = 48 * (bestSize k d : ℤ) := by
      rw [unclipped (by omega : 2 * center ≤ 4 * (k : ℤ)), widthQuadratic]
      dsimp [L] at hbest
      nlinarith only [hbest, hlevel]
    apply compare (actual_card_le_clipped hA hkA) (actual_card_le_clipped hB hkB)
    rw [← heq]
    exact clipped_product_lt (Int.natCast_nonneg _) hW hWV hVmax hMmax hsum hdiff
  have hlevel : 2 * (bestLevel k d : ℤ) - center = -1 := by
    dsimp [bestLevel, center] at heven hclip ⊢
    omega
  have hsize : 48 * (bestSize k d : ℤ) = 4 * L ^ 2 := by
    rw [hlevel] at hbest
    linarith only [hbest]
  have hL : 6 ≤ L := by dsimp [L, center]; omega
  let r := center - W
  have hr : 1 ≤ r := by dsimp [r]; omega
  have hrmax : r ≤ center := by dsimp [r]; omega
  have hvbound : V ≤ center + r := by dsimp [r]; omega
  by_cases hnear : r = 1
  · have hw : W = center - 1 := by dsimp [r] at hnear; omega
    have hleft : ¬ 3 ∣ ∑ i, width A hA i := by
      rintro ⟨n, hn⟩
      dsimp [W, center] at hw
      omega
    have ha : 48 * (A.card : ℤ) ≤ 4 * (L ^ 2 - 2 * L) := by
      have hc := actual_card_le_unbalanced hA hkA hleft
      change _ ≤ widthQuadratic (2 * W) - 16 at hc
      rw [hw, widthQuadratic] at hc
      dsimp [L]
      nlinarith only [hc]
    have hb : 48 * (B.card : ℤ) ≤ 4 * (L ^ 2 + 2 * L) := by
      by_cases hv : V ≤ center
      · have hc := (actual_card_le_unclipped hB hkB).trans
          (widthQuadratic_le (by omega : 0 ≤ 2 * V) (by omega : 2 * V ≤ 2 * center))
        unfold widthQuadratic at hc
        dsimp [L] at hL ⊢
        nlinarith only [hc, hL]
      · have hv' : V = center + 1 := by omega
        have hright : ¬ 3 ∣ ∑ i, width B hB i := by
          rintro ⟨n, hn⟩
          dsimp [V, center] at hv'
          omega
        have hc := actual_card_le_unbalanced hB hkB hright
        change _ ≤ widthQuadratic (2 * V) - 16 at hc
        rw [hv', widthQuadratic] at hc
        dsimp [L]
        nlinarith only [hc]
    apply compare ha hb
    rw [hsize]
    nlinarith only [sq_pos_of_pos (show 0 < L by omega)]
  · have ha : 48 * (A.card : ℤ) ≤ widthQuadratic (2 * center - 2 * r) := by
      have hc := actual_card_le_unclipped hA hkA
      change _ ≤ widthQuadratic (2 * W) at hc
      rwa [show 2 * W = 2 * center - 2 * r by dsimp [r]; omega] at hc
    have hb : 48 * (B.card : ℤ) ≤ widthQuadratic (2 * center + 2 * r) :=
      (actual_card_le_unclipped hB hkB).trans
        (widthQuadratic_le (by omega : 0 ≤ 2 * V) (by omega : 2 * V ≤ 2 * center + 2 * r))
    have hprod : widthQuadratic (2 * center - 2 * r) * widthQuadratic (2 * center + 2 * r) ≤
        widthQuadratic (2 * center - 4) * widthQuadratic (2 * center + 4) := by
      by_cases hr' : r = 2
      · rw [hr', show (2 : ℤ) * 2 = 4 by decide]
      · exact (widthQuadratic_product_lt (by omega : (0 : ℤ) ≤ 4)
          (by omega : 4 < 2 * r) (by omega : 2 * r ≤ 2 * center)).le
    apply compare ha hb (hprod.trans_lt ?_)
    rw [hsize]
    have hsq := mul_self_le_mul_self (by decide : (0 : ℤ) ≤ 6) hL
    dsimp [L] at hsq ⊢
    unfold widthQuadratic
    nlinarith only [hsq]

/-- For a positive deficit allowance, the width budget gives a strict product
bound if the two actual width sums differ from the critical pair. -/
theorem strict_width_product {k t : ℕ} (htk : t < k)
    {A B : Finset M} (hA : A.Nonempty) (hB : B.Nonempty)
    (hkA : IsKFamily k A) (hkB : IsKFamily k B)
    (hbudget : (∑ i, width A hA i) + (∑ i, width B hB i) ≤ 6 * (k - t))
    (hne : ((∑ i, width A hA i), (∑ i, width B hB i)) ≠ (3 * (k - t), 3 * (k - t))) :
    A.card * B.card < bestSize k (k - t) ^ 2 := by
  have hd := Nat.sub_le k t
  have hdpos : 0 < k - t := by omega
  rcases le_total (∑ i, width A hA i) (∑ i, width B hB i) with h | h
  · exact ordered_noncritical_width_product hd hdpos hA hB hkA hkB hbudget hne h
  · rw [Nat.mul_comm]
    apply ordered_noncritical_width_product hd hdpos hB hA hkB hkA (by omega) _ h
    intro heq
    exact hne (congrArg Prod.swap heq)

private theorem bestSize_pos {k d : ℕ} (hd : d ≤ k) : 0 < bestSize k d := by
  let m := bestLevel k d
  obtain ⟨hlo, hhi⟩ := best_level_range hd
  let f : Fin 3 → ℕ := fun i => if i = 0 then d else if i = 1 then m - d else 0
  have hsum : (∑ i, f i) = m := by
    simp [Fin.sum_univ_three, f]
    change d ≤ m at hlo
    omega
  have hcap (i : Fin 3) : f i ≤ d := by
    have hcapMiddle : m - d ≤ d := by
      change m ≤ 2 * d at hhi
      omega
    rcases fin3_cases i with rfl | rfl | rfl <;> simp [f, hcapMiddle]
  rw [← card_bestSlice hd]
  exact Finset.card_pos.mpr ⟨ofCounts f, mem_boxSlice.mpr
    ⟨(card_ofCounts f).trans hsum, fun i => ⟨Nat.zero_le _, by simpa using hcap i⟩⟩⟩

/-- The product bound and all equality cases, including the two endpoint
thresholds and pairs with an empty family. -/
theorem three_label_product {k t : ℕ} (htk : t ≤ k) {A B : Finset M}
    (hkA : IsKFamily k A) (hkB : IsKFamily k B) (hcross : CrossIntersects t A B) :
    A.card * B.card ≤ bestSize k (k - t) ^ 2 ∧
      (A.card * B.card = bestSize k (k - t) ^ 2 ↔
        ∃ lo : Fin 3 → ℕ, (∑ i, lo i) ≤ k ∧
          (k - ∑ i, lo i = bestLevel k (k - t) ∨ k - ∑ i, lo i = otherBestLevel k (k - t)) ∧
          A = boxSlice k lo (fun i => lo i + (k - t)) ∧
          B = boxSlice k lo (fun i => lo i + (k - t))) := by
  suffices hforward : A.card * B.card ≤ bestSize k (k - t) ^ 2 ∧
      (A.card * B.card = bestSize k (k - t) ^ 2 →
        ∃ lo : Fin 3 → ℕ, (∑ i, lo i) ≤ k ∧
          (k - ∑ i, lo i = bestLevel k (k - t) ∨ k - ∑ i, lo i = otherBestLevel k (k - t)) ∧
          A = boxSlice k lo (fun i => lo i + (k - t)) ∧
          B = boxSlice k lo (fun i => lo i + (k - t))) by
    refine ⟨hforward.1, hforward.2, ?_⟩
    rintro ⟨lo, hlo, hlevel, rfl, rfl⟩
    rw [(balanced_slice_attains htk lo hlo hlevel).2.2, pow_two]
  by_cases ht : t = 0
  · subst t
    rw [Nat.sub_zero, bestSize_self]
    obtain ⟨hbound, heq⟩ := zero_threshold_product hkA hkB
    refine ⟨hbound, fun h => ?_⟩
    obtain ⟨rfl, rfl⟩ := heq.mp h
    have hbox : boxSlice k (fun _ => 0) (fun _ => k) = uniformUniverse k := by
      ext m
      rw [mem_boxSlice, mem_uniformUniverse]
      refine ⟨And.left, fun hm => ⟨hm, fun i => ⟨Nat.zero_le _, ?_⟩⟩⟩
      simpa only [hm] using Multiset.count_le_card i m
    exact ⟨fun _ => 0, by simp, Or.inl (by simp [bestLevel]; omega),
      by simpa using hbox.symm, by simpa using hbox.symm⟩
  by_cases htop : t = k
  · subst t
    simp only [Nat.sub_self, bestSize_zero, one_pow]
    obtain ⟨hbound, heq⟩ := top_threshold_product hkA hkB hcross
    refine ⟨hbound, fun h => ?_⟩
    obtain ⟨x, hx, rfl, rfl⟩ := heq.mp h
    let lo := x.count
    have hsum : (∑ i, lo i) = k := (card_eq_sum x).symm.trans hx
    have hbox : boxSlice k lo (fun i => lo i + 0) = {x} := by
      ext m
      rw [mem_boxSlice, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hcounts⟩
        apply Multiset.ext'
        intro i
        exact Nat.le_antisymm (by simpa only [Nat.add_zero] using (hcounts i).2) (hcounts i).1
      · rintro rfl
        exact ⟨hx, fun _ => by simp [lo]⟩
    exact ⟨lo, hsum.le, Or.inl (by simp [hsum, bestLevel]), hbox.symm, hbox.symm⟩
  have hpos : 0 < bestSize k (k - t) ^ 2 := pow_pos (bestSize_pos (Nat.sub_le _ _)) _
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp [hpos.ne]
  rcases B.eq_empty_or_nonempty with rfl | hB
  · simp [hpos.ne]
  by_cases hwidth : ((∑ i, width A hA i), (∑ i, width B hB i)) = (3 * (k - t), 3 * (k - t))
  · obtain ⟨hb, heq⟩ := critical_width_product htk hA hB hkA hkB hcross
      (congrArg Prod.fst hwidth) (congrArg Prod.snd hwidth)
    exact ⟨hb, heq.mp⟩
  · have hlt := strict_width_product (lt_of_le_of_ne htk htop)
      hA hB hkA hkB (width_budget htk hA hB hkA hkB hcross) hwidth
    exact ⟨hlt.le, fun h => (hlt.ne h).elim⟩

/-- The greatest feasible product is attained for every threshold from zero to k. -/
theorem three_label_maximum {k t : ℕ} (htk : t ≤ k) :
    IsGreatest {p : ℕ | ∃ A B : Finset M, IsKFamily k A ∧ IsKFamily k B ∧
      CrossIntersects t A B ∧ p = A.card * B.card} (bestSize k (k - t) ^ 2) := by
  obtain ⟨A, hA, hcross, heq⟩ := exists_sharp_pair htk
  refine ⟨⟨A, A, hA, hA, hcross, heq.symm⟩, ?_⟩
  rintro _ ⟨A, B, hA, hB, hcross, rfl⟩
  exact (three_label_product htk hA hB hcross).1

end D5.S3.Combinatorics.SetFamily.WangHouThreeLabelProduct
