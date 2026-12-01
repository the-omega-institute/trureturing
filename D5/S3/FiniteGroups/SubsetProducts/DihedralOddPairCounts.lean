/- GID: D5/S3/FiniteGroups/SubsetProducts/DihedralOddPairCounts
   generality: I
   mirror-B: D5/B/S3/FiniteGroups/SubsetProducts/DihedralOddPairCounts
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact size-two product-versus-right-quotient counts for odd dihedral groups. -/

import D5.S3.FiniteGroups.SubsetProducts.DicyclicSubsetParityRefutation
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Tactic.Abel

/-! Exact two-element comparison counts from request 913, note Lemma 5.
Mandal–Neetu, arXiv:2602.09073v1, Question 6.3 motivates the parity application.
-/

noncomputable section

namespace D5.S3.FiniteGroups.SubsetProducts.DihedralOddPairCounts

open DihedralGroup DicyclicSubsetParityRefutation Finset
attribute [local instance] Classical.propDecidable

private theorem image_pair_product {G H : Type*} [DecidableEq G] [DecidableEq H]
    (a b : G) (f : G × G → H) :
    (({a, b} : Finset G) ×ˢ {a, b}).image f = {f (a, a), f (a, b), f (b, a), f (b, b)} := by
  ext x
  simp only [mem_image, Prod.exists, mem_product, mem_insert, mem_singleton]
  constructor
  · rintro ⟨u, v, ⟨rfl | rfl, rfl | rfl⟩, rfl⟩ <;> simp
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨a, a, ⟨Or.inl rfl, Or.inl rfl⟩, rfl⟩
    · exact ⟨a, b, ⟨Or.inl rfl, Or.inr rfl⟩, rfl⟩
    · exact ⟨b, a, ⟨Or.inr rfl, Or.inl rfl⟩, rfl⟩
    · exact ⟨b, b, ⟨Or.inr rfl, Or.inr rfl⟩, rfl⟩

private theorem productSet_pair {G : Type*} [Group G] [DecidableEq G] (a b : G) :
    productSet {a, b} = {a * a, a * b, b * a, b * b} :=
  image_pair_product a b (fun xy => xy.1 * xy.2)

private theorem rightQuotientSet_pair {G : Type*} [Group G] [DecidableEq G] (a b : G) :
    rightQuotientSet {a, b} = {1, a * b⁻¹, b * a⁻¹} := by
  unfold rightQuotientSet
  rw [product_eq_sprod, image_pair_product]
  ext x
  simp only [mul_inv_cancel, mem_insert, mem_singleton]
  tauto

variable {q : ℕ}

private theorem double_injective (hq : Odd q) :
    Function.Injective (fun i : ZMod q => i + i) := by
  have htwo : IsUnit (2 : ZMod q) := by
    have hnd : ¬ 2 ∣ q := fun h => Nat.not_even_iff_odd.mpr hq (even_iff_two_dvd.mpr h)
    simpa only [Nat.cast_ofNat] using ZMod.isUnit_prime_of_not_dvd Nat.prime_two hnd
  intro i j hij
  apply htwo.mul_left_cancel
  simpa only [two_mul] using hij

private theorem rotation_pair (hq : Odd q) {i j : ZMod q} (hij : i ≠ j) :
    (productSet {r i, r j}).card = 3 ∧ (rightQuotientSet {r i, r j}).card = 3 := by
  have hsum : i + i ≠ i + j := fun h => hij (add_left_cancel h)
  have hsum' : i + j ≠ j + j := fun h => hij (add_right_cancel h)
  have hdouble : i + i ≠ j + j := fun h => hij (double_injective hq h)
  have hdiff : i + -j ≠ j + -i := by
    intro h
    apply hdouble
    calc
      i + i = (i + -j) + (i + j) := by abel
      _ = (j + -i) + (i + j) := congrArg (· + (i + j)) h
      _ = j + j := by abel
  have hzero : 0 ≠ i + -j := by
    simpa [eq_comm, ← sub_eq_add_neg] using (sub_ne_zero.mpr hij)
  have hzero' : 0 ≠ j + -i := by
    simpa [eq_comm, ← sub_eq_add_neg] using (sub_ne_zero.mpr hij.symm)
  rw [productSet_pair, rightQuotientSet_pair]
  simp [← r_zero, add_comm j i, hsum, hsum', hdouble, hdiff, hzero, hzero']

private theorem reflection_pair (hq : Odd q) {i j : ZMod q} (hij : i ≠ j) :
    (productSet {sr i, sr j}).card = 3 ∧ (rightQuotientSet {sr i, sr j}).card = 3 := by
  have hdiff : j - i ≠ i - j := by
    intro h
    apply hij.symm (double_injective hq ?_)
    calc
      j + j = (j - i) + (i + j) := by abel
      _ = (i - j) + (i + j) := congrArg (· + (i + j)) h
      _ = i + i := by abel
  have hzero : j - i ≠ 0 := sub_ne_zero.mpr hij.symm
  have hzero' : i - j ≠ 0 := sub_ne_zero.mpr hij
  rw [productSet_pair, rightQuotientSet_pair]
  simp [← r_zero, hdiff, hzero, hzero', Ne.symm hzero, Ne.symm hzero']

private theorem mixed_pair (hq : Odd q) (i j : ZMod q) :
    (productSet {r i, sr j}).card = (if i = 0 then 2 else 4) ∧
      (rightQuotientSet {r i, sr j}).card = 2 := by
  rw [productSet_pair, rightQuotientSet_pair]
  by_cases hi : i = 0
  · simp [hi, ← r_zero]
  · have hdouble : i + i ≠ 0 := by
      intro h
      exact hi (double_injective hq (by simpa using h))
    have hdiff : j - i ≠ j + i := by
      intro h
      apply hdouble
      calc
        i + i = (j + i) - (j - i) := by abel
        _ = 0 := by rw [← h, sub_self]
    simp [← r_zero, ← sub_eq_add_neg, hi, hdouble, hdiff]

private def mixedEmbedding : ZMod q × ZMod q ↪ Finset (DihedralGroup q) where
  toFun p := {r p.1, sr p.2}
  inj' := by
    rintro ⟨i, j⟩ ⟨k, l⟩ h
    change ({r i, sr j} : Finset (DihedralGroup q)) = {r k, sr l} at h
    have hr : r i ∈ ({r k, sr l} : Finset (DihedralGroup q)) := h ▸ mem_insert_self _ _
    have hs : sr j ∈ ({r k, sr l} : Finset (DihedralGroup q)) := h ▸ mem_insert_of_mem (mem_singleton_self _)
    exact Prod.ext (by simpa using hr) (by simpa using hs)

private theorem pair_classes (hq : Odd q) (A : Finset (DihedralGroup q))
    (hA : A.card = 2) :
    ((rightQuotientSet A).card < (productSet A).card ↔
      ∃ i j : ZMod q, i ≠ 0 ∧ A = {r i, sr j}) ∧
    (rightQuotientSet A).card ≤ (productSet A).card := by
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hA
  have hm (i j : ZMod q) :
      ((rightQuotientSet {r i, sr j}).card < (productSet {r i, sr j}).card ↔
        ∃ k l : ZMod q, k ≠ 0 ∧ ({r i, sr j} : Finset (DihedralGroup q)) = {r k, sr l}) ∧
      (rightQuotientSet {r i, sr j}).card ≤ (productSet {r i, sr j}).card := by
    obtain ⟨hp, hd⟩ := mixed_pair hq i j
    rw [hp, hd]
    have heq (k l : ZMod q) (h : ({r i, sr j} : Finset (DihedralGroup q)) = {r k, sr l}) :
        i = k := congrArg Prod.fst (mixedEmbedding.inj' (a₁ := (i, j)) (a₂ := (k, l)) h)
    by_cases hi : i = 0
    · simp only [hi, ite_true, lt_self_iff_false, le_refl, and_true, false_iff]
      rintro ⟨k, l, hk, h⟩
      exact hk ((heq k l (by simpa only [hi] using h)).symm.trans hi)
    · rw [ite_eq_right hi]
      exact ⟨⟨fun _ => ⟨i, j, hi, rfl⟩, fun _ => by decide⟩, by decide⟩
  cases a with
  | r i =>
    cases b with
    | r j =>
      obtain ⟨hp, hd⟩ := rotation_pair hq (fun h => hab (congrArg r h))
      rw [hp, hd]
      simp only [lt_self_iff_false, le_refl, and_true, false_iff]
      rintro ⟨k, l, _, h⟩
      have hm : sr l ∈ ({r i, r j} : Finset (DihedralGroup q)) :=
        h.symm ▸ mem_insert_of_mem (mem_singleton_self _)
      simp at hm
    | sr j => exact hm i j
  | sr i =>
    cases b with
    | r j => simpa only [pair_comm] using hm j i
    | sr j =>
      obtain ⟨hp, hd⟩ := reflection_pair hq (fun h => hab (congrArg sr h))
      rw [hp, hd]
      simp only [lt_self_iff_false, le_refl, and_true, false_iff]
      rintro ⟨k, l, _, h⟩
      have hm : r k ∈ ({sr i, sr j} : Finset (DihedralGroup q)) :=
        h.symm ▸ mem_insert_self _ _
      simp at hm

private theorem sumDominantCount_two [NeZero q] (hq : Odd q) :
    sumDominantCount (DihedralGroup q) 2 = q * (q - 1) := by
  have hfilter :
      ((univ : Finset (DihedralGroup q)).powersetCard 2 |>.filter fun A =>
        (rightQuotientSet A).card < (productSet A).card) =
      (((univ : Finset (ZMod q)).erase 0) ×ˢ (univ : Finset (ZMod q))).map mixedEmbedding := by
    ext A
    simp only [mem_filter, mem_powersetCard_univ, mem_map, Prod.exists, mem_product,
      mem_erase, mem_univ, and_true]
    constructor
    · rintro ⟨hA, hlt⟩
      obtain ⟨i, j, hi, rfl⟩ := (pair_classes hq A hA).1.mp hlt
      exact ⟨i, j, hi, rfl⟩
    · rintro ⟨i, j, hi, rfl⟩
      change ({r i, sr j} : Finset (DihedralGroup q)).card = 2 ∧ _
      have hA : ({r i, sr j} : Finset (DihedralGroup q)).card = 2 :=
        card_pair_eq_two_iff.mpr (by simp)
      exact ⟨hA, (pair_classes hq _ hA).1.mpr ⟨i, j, hi, rfl⟩⟩
  rw [sumDominantCount, hfilter, card_map, card_product, card_erase_of_mem (mem_univ _)]
  simp [ZMod.card, Nat.mul_comm]

/-- Among two-element subsets of a dihedral group with odd rotation order, the strict
product class has size q(q − 1), the strict quotient class is empty, and q² are balanced. -/
theorem dihedral_odd_pair_counts (q : ℕ) (hq : Odd q) :
    letI : NeZero q := ⟨by rw [Nat.odd_iff] at hq; omega⟩
    (sumDominantCount (DihedralGroup q) 2, differenceDominantCount (DihedralGroup q) 2,
      balancedCount (DihedralGroup q) 2) = (q * (q - 1), 0, q ^ 2) := by
  let _ : NeZero q := ⟨by rw [Nat.odd_iff] at hq; omega⟩
  let pairs := (univ : Finset (DihedralGroup q)).powersetCard 2
  have hle (A : Finset (DihedralGroup q)) (hA : A ∈ pairs) :
      (rightQuotientSet A).card ≤ (productSet A).card :=
    (pair_classes hq A (mem_powersetCard_univ.mp hA)).2
  have hD : differenceDominantCount (DihedralGroup q) 2 = 0 := by
    apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    intro A hA
    exact not_lt.mpr (hle A hA)
  have hbalance :
      (pairs.filter fun A => ¬ (rightQuotientSet A).card < (productSet A).card) =
      pairs.filter fun A => (productSet A).card = (rightQuotientSet A).card := by
    ext A
    simp only [mem_filter]
    exact and_congr_right (fun hA => ⟨fun h => le_antisymm (not_lt.mp h) (hle A hA),
      fun h => not_lt.mpr h.le⟩)
  have hpartition := card_filter_add_card_filter_not
    (s := pairs) (fun A => (rightQuotientSet A).card < (productSet A).card)
  rw [hbalance] at hpartition
  change sumDominantCount (DihedralGroup q) 2 + balancedCount (DihedralGroup q) 2 =
    pairs.card at hpartition
  have htotal : pairs.card = q * (q - 1) + q ^ 2 := by
    have hpos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
    have hmul : (2 * q - 1) = (q - 1) + q := by omega
    calc
      pairs.card = ((2 * q) * (2 * q - 1)) / 2 := by
        simp [pairs, card_powersetCard, DihedralGroup.card, Nat.choose_two_right]
      _ = q * (2 * q - 1) := by rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
      _ = q * (q - 1) + q ^ 2 := by rw [hmul, Nat.mul_add, pow_two]
  rw [htotal, sumDominantCount_two hq] at hpartition
  exact Prod.ext (sumDominantCount_two hq)
    (Prod.ext hD (Nat.add_left_cancel hpartition))

end D5.S3.FiniteGroups.SubsetProducts.DihedralOddPairCounts
