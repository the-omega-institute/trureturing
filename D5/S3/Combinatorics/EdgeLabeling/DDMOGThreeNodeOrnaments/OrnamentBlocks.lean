/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments/OrnamentBlocks
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:helper-for-open-problem-resolution)
   anchors: []
   utility: none
   digest: Shifted blocks realizing three- and four-node triangle and quadrilateral families. -/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments
import Mathlib.Data.Vector.Basic

/-! Shifted blocks of directed cycles with equal signed label sums. -/

set_option autoImplicit false
set_option warningAsError true

open Finset
open scoped BigOperators

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.OrnamentBlocks

private def appendRowsEquiv (p q L : ℕ) :
    Fin (p + q) × Fin L ≃ (Fin p × Fin L) ⊕ (Fin q × Fin L) :=
  (Equiv.prodCongr finSumFinEquiv.symm (Equiv.refl _)).trans
    (Equiv.sumProdDistrib _ _ _)

private theorem appendRowsEquiv_symm_inl {p q L : ℕ} (v : Fin p × Fin L) :
    (appendRowsEquiv p q L).symm (Sum.inl v) = (Fin.castAdd q v.1, v.2) := by
  rcases v with ⟨i, j⟩
  rfl

private theorem appendRowsEquiv_symm_inr {p q L : ℕ} (v : Fin q × Fin L) :
    (appendRowsEquiv p q L).symm (Sum.inr v) = (Fin.natAdd p v.1, v.2) := by
  rcases v with ⟨i, j⟩
  rfl

/-- Keep the first block's labels and shift the second by the size of the first. -/
private def shiftedAppend {p q L : ℕ} (a : Fin p × Fin L ≃ Fin (p * L))
    (b : Fin q × Fin L ≃ Fin (q * L)) : Fin (p + q) × Fin L ≃ Fin ((p + q) * L) :=
  ((appendRowsEquiv p q L).trans (Equiv.sumCongr a b)).trans
    (finSumFinEquiv.trans (finCongr (Nat.add_mul p q L).symm))

@[simp] private theorem shiftedAppend_val_left {p q L : ℕ} (a : Fin p × Fin L ≃ Fin (p * L))
    (b : Fin q × Fin L ≃ Fin (q * L)) (i : Fin p) (j : Fin L) :
    (shiftedAppend a b (Fin.castAdd q i, j)).val = (a (i, j)).val := by
  rw [← appendRowsEquiv_symm_inl (q := q) (i, j)]
  simp [shiftedAppend]

@[simp] private theorem shiftedAppend_val_right {p q L : ℕ} (a : Fin p × Fin L ≃ Fin (p * L))
    (b : Fin q × Fin L ≃ Fin (q * L)) (i : Fin q) (j : Fin L) :
    (shiftedAppend a b (Fin.natAdd p i, j)).val = p * L + (b (i, j)).val := by
  rw [← appendRowsEquiv_symm_inr (p := p) (i, j)]
  simp [shiftedAppend]

@[simp] private theorem rowWeight_shiftedAppend_left {p q L : ℕ} (a : Fin p × Fin L ≃ Fin (p * L))
    (b : Fin q × Fin L ≃ Fin (q * L)) (v : Fin p × Fin L) :
    rowWeight (shiftedAppend a b) (Fin.castAdd q v.1, v.2) = rowWeight a v := by
  simp [rowWeight, cycleWeight]

@[simp] private theorem rowWeight_shiftedAppend_right {p q L : ℕ} (a : Fin p × Fin L ≃ Fin (p * L))
    (b : Fin q × Fin L ≃ Fin (q * L)) (v : Fin q × Fin L) :
    rowWeight (shiftedAppend a b) (Fin.natAdd p v.1, v.2) = rowWeight b v := by
  simp [rowWeight, cycleWeight]

/-- The attachment labels of the combined blocks are their union. -/
private theorem magnitudes_shiftedAppend {p q L : ℕ} (a : Fin p × Fin L ≃ Fin (p * L))
    (b : Fin q × Fin L ≃ Fin (q * L)) :
    magnitudes (rowWeight (shiftedAppend a b)) =
      magnitudes (rowWeight a) ∪ magnitudes (rowWeight b) := by
  ext k
  simp only [magnitudes, mem_image, mem_univ, true_and, mem_union]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨w, rfl⟩ := (appendRowsEquiv p q L).symm.surjective v
    rcases w with w | w
    · exact Or.inl ⟨w, by simpa only [appendRowsEquiv_symm_inl,
        rowWeight_shiftedAppend_left] using hv⟩
    · exact Or.inr ⟨w, by simpa only [appendRowsEquiv_symm_inr,
        rowWeight_shiftedAppend_right] using hv⟩
  · rintro (⟨v, hv⟩ | ⟨v, hv⟩)
    · exact ⟨(Fin.castAdd q v.1, v.2), by simpa only [rowWeight_shiftedAppend_left] using hv⟩
    · exact ⟨(Fin.natAdd p v.1, v.2), by simpa only [rowWeight_shiftedAppend_right] using hv⟩

private theorem sum_shiftedAppend {p q L : ℕ} (f : Fin (p + q) × Fin L → ℕ) :
    ∑ v, f v =
      (∑ v : Fin p × Fin L, f (Fin.castAdd q v.1, v.2)) +
      (∑ v : Fin q × Fin L, f (Fin.natAdd p v.1, v.2)) := by
  simpa only [Fintype.sum_sum_type, appendRowsEquiv_symm_inl, appendRowsEquiv_symm_inr] using
    ((appendRowsEquiv p q L).symm.sum_comp f).symm

private def weightSum {α : Type*} [Fintype α] (w : α → ℤ) (k : ℤ) (f : α → ℕ) : ℕ :=
  ∑ v, if w v = k then f v else 0

private theorem balanced_iff_weightSum {α : Type*} [Fintype α] {m n : ℕ}
    (e : α ≃ Fin m) (w : α → ℤ) :
    Balanced n e w ↔ ∀ k : ℕ, weightSum w k (label n e) = weightSum w (-k : ℤ) (label n e) := by
  rw [balanced_iff_baseContribution_zero]
  simp only [baseContribution, sub_eq_zero, Int.ofNat_inj, positive, negative,
    sum_filter, weightSum]

private theorem weightSum_shiftedAppend {p q L : ℕ} (a : Fin p × Fin L ≃ Fin (p * L))
    (b : Fin q × Fin L ≃ Fin (q * L)) (n : ℕ) (k : ℤ) :
    weightSum (rowWeight (shiftedAppend a b)) k (label n (shiftedAppend a b)) =
      weightSum (rowWeight a) k (label n a) + weightSum (rowWeight b) k (label (n + p * L) b) := by
  simp only [weightSum, sum_shiftedAppend, rowWeight_shiftedAppend_left,
    rowWeight_shiftedAppend_right, label, shiftedAppend_val_left, shiftedAppend_val_right,
    Nat.add_assoc]

/-- A block balanced at the shifted base order can be appended at the upper end. -/
private theorem balanced_shiftedAppend {n p q L : ℕ} {a : Fin p × Fin L ≃ Fin (p * L)}
    {b : Fin q × Fin L ≃ Fin (q * L)}
    (ha : Balanced n a (rowWeight a)) (hb : Balanced (n + p * L) b (rowWeight b)) :
    Balanced n (shiftedAppend a b) (rowWeight (shiftedAppend a b)) := by
  rw [balanced_iff_weightSum] at ha hb ⊢
  intro k
  rw [weightSum_shiftedAppend, weightSum_shiftedAppend, ha k, hb k]

/-- Equal sign counts and equal sums of one-based offsets imply balance at every base order. -/
theorem balanced_of_sign_counts {α : Type*} [Fintype α] {m : ℕ}
    {e : α ≃ Fin m} {w : α → ℤ}
    (counts : ∀ k ∈ magnitudes w, (positive w k).card = (negative w k).card)
    (offsets : Balanced 0 e w) (n : ℕ) : Balanced n e w := by
  intro k hk
  simp only [label, Nat.add_assoc, sum_add_distrib, sum_const, nsmul_eq_mul]
  have hoff := offsets k hk
  simp only [label, Nat.zero_add, sum_add_distrib, sum_const, nsmul_eq_mul] at hoff
  rw [counts k hk] at hoff ⊢
  rw [hoff]

/-- Read a permutation of the zero-based offsets in row order. -/
noncomputable def table {p L : ℕ} (data : Vector (Fin (p * L)) (p * L))
    (inj : Function.Injective data.get) : Fin p × Fin L ≃ Fin (p * L) :=
  finProdFinEquiv.trans (Equiv.ofBijective data.get
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj, rfl⟩))

private noncomputable def triangleFour : Fin 4 × Fin 3 ≃ Fin (4 * 3) :=
  table #v[0, 1, 3,  2, 5, 4,  6, 9, 7,  8, 10, 11] (by decide)

private noncomputable def triangleSeven : Fin 7 × Fin 3 ≃ Fin (7 * 3) :=
  table #v[0, 1, 2,  3, 4, 5,  6, 7, 9,  8, 11, 10,  12, 14, 13,  15, 18, 16,  17, 19, 20]
    (by decide)

private noncomputable def triangleNine : Fin 9 × Fin 3 ≃ Fin (9 * 3) :=
  table #v[0, 1, 2,  3, 4, 5,  6, 7, 8,  9, 11, 10,  12, 14, 13,
    15, 16, 18,  17, 20, 19,  21, 24, 22,  23, 25, 26] (by decide)

private noncomputable def quadrilateralTwo : Fin 2 × Fin 4 ≃ Fin (2 * 4) :=
  table #v[0, 1, 2, 3,  4, 6, 5, 7] (by decide)

def HasMagnitudes (n p L : ℕ) (s : Finset ℕ) : Prop :=
  ∃ e : Fin p × Fin L ≃ Fin (p * L), Balanced n e (rowWeight e) ∧ magnitudes (rowWeight e) = s

private theorem HasMagnitudes.append {n p q L : ℕ} {s t : Finset ℕ}
    (ha : HasMagnitudes n p L s) (hb : HasMagnitudes (n + p * L) q L t) :
    HasMagnitudes n (p + q) L (s ∪ t) := by
  obtain ⟨a, hba, hsa⟩ := ha
  obtain ⟨b, hbb, hsb⟩ := hb
  exact ⟨shiftedAppend a b, balanced_shiftedAppend hba hbb,
    by rw [magnitudes_shiftedAppend, hsa, hsb]⟩

theorem HasMagnitudes.append_repeat {n p q L : ℕ} {s t : Finset ℕ}
    (seed : HasMagnitudes n p L s) (block : ∀ m, HasMagnitudes m q L t) (ht : t ⊆ s)
    (k : ℕ) : HasMagnitudes n (p + q * k) L s := by
  induction k with
  | zero => simpa using seed
  | succ k ih =>
    have h := ih.append (block (n + (p + q * k) * L))
    rw [Finset.union_eq_left.mpr ht] at h
    simpa only [Nat.mul_succ, Nat.add_assoc] using h

private theorem HasMagnitudes.threeAttachments {n p L : ℕ} (hn : 3 ≤ n)
    (h : HasMagnitudes n p L {1, 2, 3}) :
    ∃ e : Fin p × Fin L ≃ Fin (p * L), ThreeAttachments n e (rowWeight e) := by
  obtain ⟨e, hb, hs⟩ := h
  refine ⟨e, ?_, hb, ?_⟩
  · intro v
    have hv : (rowWeight e v).natAbs ∈ magnitudes (rowWeight e) :=
      mem_image.mpr ⟨v, mem_univ _, rfl⟩
    rw [hs] at hv
    simp only [mem_insert, mem_singleton] at hv
    omega
  · rw [hs]
    decide

private theorem triangleFour_valid (n : ℕ) : HasMagnitudes n 4 3 {1, 2, 3} := by
  refine ⟨triangleFour, balanced_of_sign_counts ?_ ?_ n, by decide⟩
  · decide
  · unfold Balanced
    decide

private theorem triangleSeven_valid : HasMagnitudes 7 7 3 {1, 2, 3} := by
  refine ⟨triangleSeven, ?_, by decide⟩
  unfold Balanced
  decide

private theorem triangleNine_valid : HasMagnitudes 10 9 3 {1, 2, 3} := by
  refine ⟨triangleNine, ?_, by decide⟩
  unfold Balanced
  decide

theorem quadrilateralTwo_valid (n : ℕ) : HasMagnitudes n 2 4 {1, 2} := by
  refine ⟨quadrilateralTwo, balanced_of_sign_counts ?_ ?_ n, by decide⟩
  · decide
  · unfold Balanced
    decide

private theorem quadrilateralThree_valid (n : ℕ) : HasMagnitudes n 3 4 {1, 2, 3} := by
  refine ⟨threeOffset, balanced_of_sign_counts ?_ ?_ n, by decide⟩
  · decide
  · unfold Balanced
    decide

private theorem triangles_four_mul (n k : ℕ) (hn : 3 ≤ n) :
    ∃ e : Fin (4 + 4 * k) × Fin 3 ≃ Fin ((4 + 4 * k) * 3),
      ThreeAttachments n e (rowWeight e) :=
  ((triangleFour_valid n).append_repeat triangleFour_valid
    (Finset.Subset.rfl) k).threeAttachments hn

private theorem triangles_seven_add_four_mul (k : ℕ) :
    ∃ e : Fin (7 + 4 * k) × Fin 3 ≃ Fin ((7 + 4 * k) * 3),
      ThreeAttachments 7 e (rowWeight e) :=
  (triangleSeven_valid.append_repeat triangleFour_valid (Finset.Subset.rfl) k).threeAttachments
    (by decide)

private theorem triangles_nine_add_four_mul (k : ℕ) :
    ∃ e : Fin (9 + 4 * k) × Fin 3 ≃ Fin ((9 + 4 * k) * 3),
      ThreeAttachments 10 e (rowWeight e) :=
  (triangleNine_valid.append_repeat triangleFour_valid (Finset.Subset.rfl) k).threeAttachments
    (by decide)

/-- All positive multiples of four and all odd counts at least seven admit triangles. -/
theorem triangles_upper_family {p : ℕ} (hpos : 0 < p)
    (hp : 4 ∣ p ∨ Odd p ∧ 7 ≤ p) :
    ∃ n, 3 ≤ n ∧ ∃ e : Fin p × Fin 3 ≃ Fin (p * 3), ThreeAttachments n e (rowWeight e) := by
  rcases hp with ⟨k, rfl⟩ | ⟨⟨k, hk⟩, hp⟩
  · have he : 4 * k = 4 + 4 * (k - 1) := by omega
    rw [he]
    exact ⟨3, by decide, triangles_four_mul 3 (k - 1) (by decide)⟩
  · by_cases hr : p % 4 = 3
    · have he : p = 7 + 4 * ((p - 7) / 4) := by omega
      obtain ⟨j, rfl⟩ : ∃ j : ℕ, p = 7 + 4 * j := ⟨_, he⟩
      exact ⟨7, by decide, triangles_seven_add_four_mul j⟩
    · have he : p = 9 + 4 * ((p - 9) / 4) := by omega
      obtain ⟨j, rfl⟩ : ∃ j : ℕ, p = 9 + 4 * j := ⟨_, he⟩
      exact ⟨10, by decide, triangles_nine_add_four_mul j⟩

private theorem quadrilateralTwo_subset : ({1, 2} : Finset ℕ) ⊆ {1, 2, 3} := by decide

private theorem quadrilateralSix_valid (n : ℕ) : HasMagnitudes n 6 4 {1, 2, 3} := by
  have h := (quadrilateralThree_valid n).append (quadrilateralThree_valid (n + 3 * 4))
  simpa only [Finset.union_self] using h

/-- Five quadrilaterals and every count from six onward work at every base order at least three. -/
theorem quadrilaterals_upper_family {p n : ℕ} (hn : 3 ≤ n) (hp : p = 5 ∨ 6 ≤ p) :
    ∃ e : Fin p × Fin 4 ≃ Fin (p * 4), ThreeAttachments n e (rowWeight e) := by
  by_cases hr : p % 2 = 1
  · have he : p = 3 + 2 * ((p - 3) / 2) := by omega
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, p = 3 + 2 * j := ⟨_, he⟩
    exact ((quadrilateralThree_valid n).append_repeat quadrilateralTwo_valid
      quadrilateralTwo_subset j).threeAttachments hn
  · have he : p = 6 + 2 * ((p - 6) / 2) := by omega
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, p = 6 + 2 * j := ⟨_, he⟩
    exact ((quadrilateralSix_valid n).append_repeat quadrilateralTwo_valid
      quadrilateralTwo_subset j).threeAttachments hn

private theorem quadrilateralOne_valid (n : ℕ) : HasMagnitudes n 1 4 {1} := by
  let e := table (p := 1) (L := 4) #v[0, 2, 1, 3] (by decide)
  refine ⟨e, balanced_of_sign_counts ?_ ?_ n, by decide⟩
  · decide
  · unfold Balanced
    decide

private theorem quadrilateralFour_valid (n : ℕ) : HasMagnitudes n 4 4 {1, 2, 3, 4} := by
  let e := table (p := 4) (L := 4)
    #v[0, 1, 2, 3,  4, 6, 5, 7,  8, 9, 11, 13,  10, 12, 14, 15] (by decide)
  refine ⟨e, balanced_of_sign_counts ?_ ?_ n, by decide⟩
  · decide
  · unfold Balanced
    decide

/-- Four quadrilaterals followed by single quadrilaterals give every larger count. -/
theorem fourNode_quadrilaterals {n p : ℕ} (hp : 4 ≤ p) :
    HasMagnitudes n p 4 {1, 2, 3, 4} := by
  have h := (quadrilateralFour_valid n).append_repeat quadrilateralOne_valid (by decide) (p - 4)
  rwa [Nat.one_mul, Nat.add_sub_of_le hp] at h

private theorem triangleFour_even_valid (n : ℕ) : HasMagnitudes n 4 3 {2, 4} := by
  let e := table (p := 4) (L := 3)
    #v[0, 2, 4,  1, 5, 3,  6, 10, 8,  7, 9, 11] (by decide)
  refine ⟨e, balanced_of_sign_counts ?_ ?_ n, by decide⟩
  · decide
  · unfold Balanced
    decide

private theorem triangleEight_fourNode_valid (n : ℕ) : HasMagnitudes n 8 3 {1, 2, 3, 4} := by
  have h := (triangleFour_valid n).append (triangleFour_even_valid (n + 4 * 3))
  rwa [show ({1, 2, 3} : Finset ℕ) ∪ {2, 4} = {1, 2, 3, 4} by decide] at h

private theorem triangleSeven_fourNode_valid : HasMagnitudes 7 7 3 {1, 2, 3, 4} := by
  let e := table (p := 7) (L := 3)
    #v[0, 1, 2,  3, 4, 5,  6, 9, 10,  7, 11, 8,  12, 14, 13,  15, 19, 18,  16, 17, 20]
    (by decide)
  refine ⟨e, ?_, by decide⟩
  unfold Balanced
  decide

private theorem triangleNine_fourNode_valid : HasMagnitudes 4 9 3 {1, 2, 3, 4} := by
  let e := table (p := 9) (L := 3)
    #v[0, 1, 2,  3, 4, 5,  6, 8, 7,  9, 10, 11,  12, 14, 13,
      15, 16, 19,  17, 21, 18,  20, 24, 23,  22, 25, 26] (by decide)
  refine ⟨e, ?_, by decide⟩
  unfold Balanced
  decide

/-- A multiple of four at least eight uses two four-triangle blocks, then repeats
the block of support `{1, 2, 3}`. -/
theorem fourNode_triangles_multiple {n p : ℕ} (hp : 8 ≤ p) (hmod : p % 4 = 0) :
    HasMagnitudes n p 3 {1, 2, 3, 4} := by
  have he : p = 8 + 4 * ((p - 8) / 4) := by omega
  rw [he]
  exact (triangleEight_fourNode_valid n).append_repeat triangleFour_valid (by decide) _

/-- The odd seeds balance at orders seven and four, respectively. Further
four-triangle blocks preserve balance and the four magnitudes. -/
theorem fourNode_triangles_odd {p : ℕ} (hp : 7 ≤ p) (hodd : p % 2 = 1) :
    HasMagnitudes (if p % 4 = 3 then 7 else 4) p 3 {1, 2, 3, 4} := by
  by_cases hmod : p % 4 = 3
  · have he : p = 7 + 4 * ((p - 7) / 4) := by omega
    simp only [ite_eq_left hmod]
    rw [he]
    exact triangleSeven_fourNode_valid.append_repeat triangleFour_valid (by decide) _
  · have he : p = 9 + 4 * ((p - 9) / 4) := by omega
    simp only [ite_eq_right hmod]
    rw [he]
    exact triangleNine_fourNode_valid.append_repeat triangleFour_valid (by decide) _

end D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.OrnamentBlocks
