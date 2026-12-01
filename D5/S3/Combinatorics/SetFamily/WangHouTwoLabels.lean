/- GID: D5/S3/Combinatorics/SetFamily/WangHouTwoLabels
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SetFamily/WangHouTwoLabels
   mirror-E: none(waiver:general-structural-theorem)
   anchors: []
   utility: none
   digest: For two labels the sharp cross-intersecting multiset product is the squared interval size, with every equality case classified. -/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Data.Multiset.Replicate
import Mathlib.Data.Multiset.UnionInter
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

/-!
# The two-label case of Wang–Hou Problem 5.4

Families are finsets of ordinary multisets over `Fin 2`. The size of a
multiset intersection counts each label with the smaller of its two multiplicities.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.SetFamily.WangHouTwoLabels

/-- Every member of the family has total multiplicity `k`. -/
def IsKFamily (k : ℕ) (A : Finset (Multiset (Fin 2))) : Prop :=
  ∀ m ∈ A, m.card = k

/-- Each pair of members across the families has intersection size at least `t`. -/
def CrossIntersects (t : ℕ) (A B : Finset (Multiset (Fin 2))) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, t ≤ (x ∩ y).card

/-- With `a ≤ k`, this is the `k`-multiset with `a` copies of label zero. -/
def multisetAt (k a : ℕ) : Multiset (Fin 2) :=
  Multiset.replicate a 0 + Multiset.replicate (k - a) 1

/-- All multisets whose zero multiplicity ranges from `lo` through `hi`,
where `hi ≤ k`. -/
def intervalFamily (k lo hi : ℕ) : Finset (Multiset (Fin 2)) :=
  (Finset.Icc lo hi).image (multisetAt k)

private theorem card_eq_counts (m : Multiset (Fin 2)) :
    m.card = m.count 0 + m.count 1 := by
  rw [← Multiset.sum_count_eq_card (s := Finset.univ) (fun a _ => Finset.mem_univ a),
    Fin.sum_univ_two]

@[simp] private theorem count_zero_multisetAt (k a : ℕ) :
    (multisetAt k a).count 0 = a := by
  simp [multisetAt, Multiset.count_replicate]

private theorem card_multisetAt {k a : ℕ} (ha : a ≤ k) :
    (multisetAt k a).card = k := by
  simpa [multisetAt] using Nat.add_sub_of_le ha

/-- At fixed total multiplicity the zero count determines the entire multiset. -/
private theorem multisetAt_count_zero {k : ℕ} {m : Multiset (Fin 2)} (hm : m.card = k) :
    multisetAt k (m.count 0) = m := by
  have hcounts := card_eq_counts m
  have hone : k - m.count 0 = m.count 1 := by omega
  apply Multiset.ext'
  intro a
  have ha : a = 0 ∨ a = 1 := by
    have ha_lt := a.isLt
    rcases a with ⟨a, _⟩
    change a < 2 at ha_lt
    have : a = 0 ∨ a = 1 := by omega
    rcases this with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  rcases ha with rfl | rfl
  · exact count_zero_multisetAt k _
  · simp [multisetAt, Multiset.count_replicate, hone]

/-- The cross-intersection condition is a bound on the difference of the zero counts. -/
private theorem intersection_iff_counts {k t : ℕ} (htk : t ≤ k)
    {x y : Multiset (Fin 2)} (hx : x.card = k) (hy : y.card = k) :
    t ≤ (x ∩ y).card ↔ x.count 0 ≤ y.count 0 + (k - t) ∧
      y.count 0 ≤ x.count 0 + (k - t) := by
  have hxCounts := card_eq_counts x
  have hyCounts := card_eq_counts y
  rw [card_eq_counts (x ∩ y), Multiset.count_inter, Multiset.count_inter]
  rcases le_total (x.count 0) (y.count 0) with h | h
  · have hOne : y.count 1 ≤ x.count 1 := by omega
    rw [min_eq_left h, min_eq_right hOne]
    omega
  · have hOne : x.count 1 ≤ y.count 1 := by omega
    rw [min_eq_right h, min_eq_left hOne]
    omega

private theorem count_image_card {k : ℕ} {A : Finset (Multiset (Fin 2))}
    (hA : IsKFamily k A) : (A.image (Multiset.count 0)).card = A.card := by
  apply Finset.card_image_of_injOn
  intro x hx y hy hxy
  rw [← multisetAt_count_zero (hA x hx), ← multisetAt_count_zero (hA y hy), hxy]

private theorem image_counts_reconstruct {k : ℕ} {A : Finset (Multiset (Fin 2))}
    (hA : IsKFamily k A) : (A.image (Multiset.count 0)).image (multisetAt k) = A := by
  ext m
  constructor
  · intro hm
    obtain ⟨_, ha, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    rwa [multisetAt_count_zero (hA x hx)]
  · intro hm
    exact Finset.mem_image.mpr
      ⟨m.count 0, Finset.mem_image.mpr ⟨m, hm, rfl⟩, multisetAt_count_zero (hA m hm)⟩

private theorem product_le_square {a b c : ℕ} (h : a + b ≤ 2 * c) :
    a * b ≤ c ^ 2 ∧ (a * b = c ^ 2 → a = c ∧ b = c) := by
  have hsum : (a + b) ^ 2 ≤ (2 * c) ^ 2 := by
    simpa only [pow_two] using Nat.mul_le_mul h h
  have hsquares : ((a : ℤ) + b) ^ 2 ≤ (2 * (c : ℤ)) ^ 2 := by
    exact_mod_cast hsum
  have hbound : (a : ℤ) * b ≤ (c : ℤ) ^ 2 := by
    nlinarith only [hsquares, sq_nonneg ((a : ℤ) - b)]
  refine ⟨by exact_mod_cast hbound, ?_⟩
  intro heq
  have heqInt : (a : ℤ) * b = (c : ℤ) ^ 2 := by exact_mod_cast heq
  have hab : a = b := by
    by_contra hne
    have hneInt : (a : ℤ) - b ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
    nlinarith only [hsquares, heqInt, sq_pos_of_ne_zero hneInt]
  subst b
  have hpow : a ^ 2 = c ^ 2 := by simpa only [pow_two] using heq
  have hac := Nat.pow_left_injective (n := 2) (by decide) hpow
  exact ⟨hac, hac⟩

private theorem count_product_bound {d : ℕ} {A B : Finset ℕ}
    (h : ∀ a ∈ A, ∀ b ∈ B, a ≤ b + d ∧ b ≤ a + d) :
    A.card * B.card ≤ (d + 1) ^ 2 ∧
      (A.card * B.card = (d + 1) ^ 2 →
        ∃ lo : ℕ, A = Finset.Icc lo (lo + d) ∧ B = Finset.Icc lo (lo + d)) := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp [pow_two]
  rcases B.eq_empty_or_nonempty with rfl | hB
  · simp [pow_two]
  have hull (S : Finset ℕ) (hS : S.Nonempty) :
      S ⊆ Finset.Icc (S.min' hS) (S.max' hS) :=
    fun a ha => Finset.mem_Icc.mpr ⟨S.min'_le a ha, S.le_max' a ha⟩
  have hminMaxA := A.min'_le_max' hA
  have hminMaxB := B.min'_le_max' hB
  have hsizeA : A.card ≤ A.max' hA + 1 - A.min' hA := by
    simpa only [Nat.card_Icc] using Finset.card_le_card (hull A hA)
  have hsizeB : B.card ≤ B.max' hB + 1 - B.min' hB := by
    simpa only [Nat.card_Icc] using Finset.card_le_card (hull B hB)
  have hmaxA := (h _ (A.max'_mem hA) _ (B.min'_mem hB)).1
  have hmaxB := (h _ (A.min'_mem hA) _ (B.max'_mem hB)).2
  have hsum : A.card + B.card ≤ 2 * (d + 1) := by omega
  obtain ⟨hbound, hEq⟩ := product_le_square hsum
  refine ⟨hbound, ?_⟩
  intro heq
  obtain ⟨hcA, hcB⟩ := hEq heq
  have hsameMin : B.min' hB = A.min' hA := by omega
  have hmaxA' : A.max' hA = A.min' hA + d := by omega
  have hmaxB' : B.max' hB = B.min' hB + d := by omega
  have hfullA : A = Finset.Icc (A.min' hA) (A.max' hA) := by
    apply Finset.eq_of_subset_of_card_le (hull A hA)
    rw [Nat.card_Icc]
    omega
  have hfullB : B = Finset.Icc (B.min' hB) (B.max' hB) := by
    apply Finset.eq_of_subset_of_card_le (hull B hB)
    rw [Nat.card_Icc]
    omega
  exact ⟨A.min' hA, by simpa only [hmaxA'] using hfullA,
    by simpa only [hmaxB', hsameMin] using hfullB⟩

/-- Every interval of zero counts of width `k-t` inside `[0,k]` attains the product. -/
private theorem interval_attains {k t lo : ℕ} (htk : t ≤ k) (hhi : lo + (k - t) ≤ k) :
    IsKFamily k (intervalFamily k lo (lo + (k - t))) ∧
    CrossIntersects t (intervalFamily k lo (lo + (k - t)))
      (intervalFamily k lo (lo + (k - t))) ∧
    (intervalFamily k lo (lo + (k - t))).card ^ 2 = (k - t + 1) ^ 2 := by
  have hK : IsKFamily k (intervalFamily k lo (lo + (k - t))) := by
    intro m hm
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hm
    exact card_multisetAt ((Finset.mem_Icc.mp ha).2.trans hhi)
  refine ⟨hK, ?_, ?_⟩
  · intro x hx y hy
    apply (intersection_iff_counts htk (hK x hx) (hK y hy)).2
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨haLo, haHi⟩ := Finset.mem_Icc.mp ha
    obtain ⟨hbLo, hbHi⟩ := Finset.mem_Icc.mp hb
    simp only [count_zero_multisetAt]
    omega
  · have hInj : Function.Injective (multisetAt k) := by
      intro a b hab
      simpa only [count_zero_multisetAt] using congrArg (Multiset.count 0) hab
    have hcard : (intervalFamily k lo (lo + (k - t))).card = k - t + 1 := by
      rw [intervalFamily, Finset.card_image_of_injective _ hInj, Nat.card_Icc]
      omega
    rw [hcard]

/-- The sharp product bound and the characterization of all equality cases. -/
theorem card_product_le_and_eq_iff {k t : ℕ} (htk : t ≤ k)
    {A B : Finset (Multiset (Fin 2))} (hA : IsKFamily k A) (hB : IsKFamily k B)
    (hCross : CrossIntersects t A B) :
    A.card * B.card ≤ (k - t + 1) ^ 2 ∧
      (A.card * B.card = (k - t + 1) ^ 2 ↔
        ∃ lo : ℕ, lo + (k - t) ≤ k ∧ A = intervalFamily k lo (lo + (k - t)) ∧
          B = intervalFamily k lo (lo + (k - t))) := by
  have hCounts : ∀ a ∈ A.image (Multiset.count 0), ∀ b ∈ B.image (Multiset.count 0),
      a ≤ b + (k - t) ∧ b ≤ a + (k - t) := by
    intro a ha b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    exact (intersection_iff_counts htk (hA x hx) (hB y hy)).1 (hCross x hx y hy)
  obtain ⟨hbound, hEq⟩ := count_product_bound hCounts
  rw [count_image_card hA, count_image_card hB] at hbound hEq
  refine ⟨hbound, ⟨?_, ?_⟩⟩
  · intro heq
    obtain ⟨lo, ha, hb⟩ := hEq heq
    have hEnd : lo + (k - t) ∈ A.image (Multiset.count 0) := by
      rw [ha]
      exact Finset.mem_Icc.mpr ⟨Nat.le_add_right _ _, le_rfl⟩
    obtain ⟨x, hx, hxEnd⟩ := Finset.mem_image.mp hEnd
    have hlo : lo + (k - t) ≤ k := by
      rw [← hxEnd, ← hA x hx]
      exact Multiset.count_le_card _ _
    have hIntervalA := image_counts_reconstruct hA
    have hIntervalB := image_counts_reconstruct hB
    rw [ha] at hIntervalA
    rw [hb] at hIntervalB
    exact ⟨lo, hlo, hIntervalA.symm, hIntervalB.symm⟩
  · rintro ⟨lo, hlo, rfl, rfl⟩
    simpa only [pow_two] using (interval_attains htk hlo).2.2

/-- For two labels, the greatest attainable product is `(k - t + 1)^2`.
The interval of zero counts from `0` through `k-t` realizes it. -/
theorem isGreatest_card_product {k t : ℕ} (htk : t ≤ k) :
    IsGreatest
      {p : ℕ | ∃ A B : Finset (Multiset (Fin 2)),
        IsKFamily k A ∧ IsKFamily k B ∧ CrossIntersects t A B ∧ p = A.card * B.card}
      ((k - t + 1) ^ 2) := by
  constructor
  · have hhi : 0 + (k - t) ≤ k := by omega
    obtain ⟨hK, hCross, hcard⟩ := interval_attains htk hhi
    exact ⟨_, _, hK, hK, hCross, by simpa only [pow_two] using hcard.symm⟩
  · rintro p ⟨A, B, hA, hB, hCross, rfl⟩
    exact (card_product_le_and_eq_iff htk hA hB hCross).1

end D5.S3.Combinatorics.SetFamily.WangHouTwoLabels
