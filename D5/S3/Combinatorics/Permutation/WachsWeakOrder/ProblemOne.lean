/- GID: D5/S3/Combinatorics/Permutation/WachsWeakOrder/ProblemOne
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutation/WachsWeakOrder/ProblemOne
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Brenti and Sentinelli Problem 1 on one-based Wachs permutations. -/

import D5.S3.Combinatorics.Permutation.WachsWeakOrder.Lattice
import Mathlib.Algebra.Order.AbsoluteValue.Int
import Mathlib.Data.Fintype.Prod
import Mathlib.GroupTheory.Perm.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! The one-based Wachs set and left weak order of Brenti and Sentinelli,
arXiv:2212.04932v1, §§2, 5, and 6. -/

namespace D5.S3.Combinatorics.Permutation.WachsWeakOrder.Paper

open D5.S3.Combinatorics.Permutation.WachsWeakOrder

section Length

variable {α : Type*} [Fintype α] [LinearOrder α]

/-- The ordered pairs of positions in the article's inversion count. -/
def inversions (w : Equiv.Perm α) : Finset (α × α) :=
  Finset.univ.filter fun p => p.1 < p.2 ∧ w p.2 < w p.1

@[simp] theorem mem_inversions {w : Equiv.Perm α} {p : α × α} :
    p ∈ inversions w ↔ p.1 < p.2 ∧ w p.2 < w p.1 := by
  simp [inversions]

/-- Coxeter length in type A as given in §2 of the article. -/
def length (w : Equiv.Perm α) : ℕ := (inversions w).card

/-- Left weak comparison: the factor that takes `u` to `v` multiplies on the left. -/
def PaperLeftWeakLE (u v : Equiv.Perm α) : Prop :=
  length (v * u⁻¹) + length u = length v

end Length

/-- The article's set `[n] = {1, …, n}`. -/
abbrev Label (n : ℕ) := {i : ℕ // i ∈ Set.Icc 1 n}

def labelEquiv (n : ℕ) : Fin n ≃ Label n where
  toFun i := ⟨i.val + 1, by
    have hi := i.isLt
    change 1 ≤ i.val + 1 ∧ i.val + 1 ≤ n
    omega⟩
  invFun i := ⟨i.val - 1, by
    have hi : 1 ≤ i.val ∧ i.val ≤ n := i.property
    omega⟩
  left_inv i := Fin.ext (by simp)
  right_inv i := Subtype.ext (by
    have hi : 1 ≤ i.val ∧ i.val ≤ n := i.property
    change i.val - 1 + 1 = i.val
    omega)

instance labelFintype (n : ℕ) : Fintype (Label n) :=
  Fintype.ofEquiv (Fin n) (labelEquiv n)

@[simp] theorem label_lt {n : ℕ} (i j : Fin n) :
    labelEquiv n i < labelEquiv n j ↔ i < j := by
  change i.val + 1 < j.val + 1 ↔ i.val < j.val
  omega

/-- The three-branch involution `i ↦ i*` in §2. -/
def paperStar {n : ℕ} (i : Label n) : Label n :=
  ⟨if i.val % 2 = 0 then i.val - 1
    else if i.val + 1 ≤ n then i.val + 1
    else n, by
    have hi : 1 ≤ i.val ∧ i.val ≤ n := i.property
    change 1 ≤ _ ∧ _ ≤ n
    split_ifs <;> omega⟩

/-- The literal inverse-image distance condition over `i ∈ [n−1]`. -/
def PaperIsWachs {n : ℕ} (w : Equiv.Perm (Label n)) : Prop :=
  ∀ i : Label n, i.val < n →
    |((w.symm i).val : ℤ) - (w.symm (paperStar i)).val| ≤ 1

theorem label_mate {m : ℕ} (i : Pos m) :
    labelEquiv (2 * m + 1) (mate i) = paperStar (labelEquiv (2 * m + 1) i) := by
  apply Subtype.ext
  have hi := i.isLt
  by_cases hlast : i = last m
  · subst i
    simp [mate, paperStar, labelEquiv, last]
  · have hne : i.val ≠ 2 * m := fun h => hlast (Fin.ext h)
    rw [mate, dite_eq_right hlast]
    by_cases he : i.val % 2 = 0
    · rw [ite_eq_left he]
      change i.val + 1 + 1 =
        (if (i.val + 1) % 2 = 0 then i.val + 1 - 1
         else if i.val + 1 + 1 ≤ 2 * m + 1 then i.val + 1 + 1 else 2 * m + 1)
      split_ifs <;> omega
    · rw [ite_eq_right he]
      change i.val - 1 + 1 =
        (if (i.val + 1) % 2 = 0 then i.val + 1 - 1
         else if i.val + 1 + 1 ≤ 2 * m + 1 then i.val + 1 + 1 else 2 * m + 1)
      split_ifs <;> omega

private theorem distance_iff_adjacent {m : ℕ} {i j : Pos m} (h : i ≠ j) :
    |((labelEquiv (2 * m + 1) i).val : ℤ) - (labelEquiv (2 * m + 1) j).val| ≤ 1 ↔
      Adjacent i j := by
  have hne : i.val ≠ j.val := fun e => h (Fin.ext e)
  rw [abs_le]
  change (-1 ≤ (↑(i.val + 1) : ℤ) - ↑(j.val + 1) ∧
    (↑(i.val + 1) : ℤ) - ↑(j.val + 1) ≤ 1) ↔ _
  unfold Adjacent
  omega

private theorem label_below_last {m : ℕ} (i : Pos m) :
    (labelEquiv (2 * m + 1) i).val < 2 * m + 1 ↔ i ≠ last m := by
  have hi := i.isLt
  change i.val + 1 < 2 * m + 1 ↔ _
  rw [ne_eq, Fin.ext_iff]
  change _ ↔ ¬ i.val = 2 * m
  omega

private theorem permCongr_symm_apply_label {n : ℕ} (w : Equiv.Perm (Fin n)) (i : Fin n) :
    ((labelEquiv n).permCongr w).symm (labelEquiv n i) = labelEquiv n (w.symm i) := by
  change labelEquiv n (w.symm ((labelEquiv n).symm (labelEquiv n i))) = _
  rw [Equiv.symm_apply_apply]

/-- Conjugation by `i ↦ i+1` identifies the compiled and literal Wachs predicates. -/
theorem isWachs_iff_paper {m : ℕ} (w : Perm m) :
    IsWachs w ↔ PaperIsWachs ((labelEquiv (2 * m + 1)).permCongr w) := by
  have compare (i : Pos m) (hi : i ≠ last m) :
      |((((labelEquiv (2 * m + 1)).permCongr w).symm
          (labelEquiv (2 * m + 1) i)).val : ℤ) -
        (((labelEquiv (2 * m + 1)).permCongr w).symm
          (paperStar (labelEquiv (2 * m + 1) i))).val| ≤ 1 ↔
          Adjacent (w.symm i) (w.symm (mate i)) := by
    rw [← label_mate]
    simp only [permCongr_symm_apply_label]
    exact distance_iff_adjacent (fun h => by
      have hadj := mate_adjacent hi
      have he : i.val = (mate i).val := congrArg Fin.val (w.symm.injective h)
      unfold Adjacent at hadj
      omega)
  constructor
  · intro hw x hx
    obtain ⟨i, rfl⟩ := (labelEquiv (2 * m + 1)).surjective x
    exact (compare i ((label_below_last i).mp hx)).mpr (hw i ((label_below_last i).mp hx))
  · intro hw i hi
    exact (compare i hi).mp (hw _ ((label_below_last i).mpr hi))

private theorem length_permCongr {n : ℕ} (w : Equiv.Perm (Fin n)) :
    length ((labelEquiv n).permCongr w) = inversionLength w := by
  classical
  change (inversions _).card = (D5.S3.Combinatorics.Permutation.WachsWeakOrder.inversions w).card
  refine Finset.card_nbij' (fun p => ((labelEquiv n).symm p.1, (labelEquiv n).symm p.2))
    (fun p => (labelEquiv n p.1, labelEquiv n p.2)) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ h
    obtain ⟨i, rfl⟩ := (labelEquiv n).surjective a
    obtain ⟨j, rfl⟩ := (labelEquiv n).surjective b
    simpa [Inv] using h
  · rintro ⟨i, j⟩ h
    simpa [Inv] using h
  · rintro ⟨a, b⟩ _
    simp
  · rintro ⟨i, j⟩ _
    simp

theorem leftWeakLE_iff_paper {n : ℕ} (u v : Equiv.Perm (Fin n)) :
    LeftWeakLE u v ↔
      PaperLeftWeakLE ((labelEquiv n).permCongr u) ((labelEquiv n).permCongr v) := by
  have hrel : (labelEquiv n).permCongr v * ((labelEquiv n).permCongr u)⁻¹ =
      (labelEquiv n).permCongr (v * u⁻¹) := by
    apply Equiv.ext
    intro i
    change labelEquiv n (v ((labelEquiv n).symm (((labelEquiv n).permCongr u).symm i))) =
      labelEquiv n (v (u.symm ((labelEquiv n).symm i)))
    rfl
  rw [PaperLeftWeakLE, hrel, length_permCongr, length_permCongr, length_permCongr]
  exact leftWeakLE_iff_length u v

/-- The Wachs set in the article, with one-based positions and values. -/
def PaperWachs (n : ℕ) := {w : Equiv.Perm (Label n) // PaperIsWachs w}

instance {n : ℕ} : LE (PaperWachs n) :=
  ⟨fun u v => PaperLeftWeakLE u.val v.val⟩

/-- The compiled odd Wachs order is the induced order in Problem 1. -/
def paperWachsOrderIso (m : ℕ) : OddWachs m ≃o PaperWachs (2 * m + 1) where
  toEquiv := ((labelEquiv (2 * m + 1)).permCongr).subtypeEquiv isWachs_iff_paper
  map_rel_iff' := leftWeakLE_iff_paper _ _ |>.symm

instance (m : ℕ) : PartialOrder (PaperWachs (2 * m + 1)) where
  le_refl u := (paperWachsOrderIso m).symm.map_rel_iff.mp (le_refl ((paperWachsOrderIso m).symm u))
  le_trans u v w huv hvw := by
    let e := (paperWachsOrderIso m).symm
    exact e.map_rel_iff.mp (le_trans (e.map_rel_iff.mpr huv) (e.map_rel_iff.mpr hvw))
  le_antisymm u v huv hvu := by
    let e := (paperWachsOrderIso m).symm
    exact e.injective (le_antisymm (e.map_rel_iff.mpr huv) (e.map_rel_iff.mpr hvu))

/-- Brenti and Sentinelli's Problem 1 holds in every odd degree, including degree one. -/
theorem problem_one (m : ℕ) (u v : PaperWachs (2 * m + 1)) :
    (∃ j, IsLUB ({u, v} : Set (PaperWachs (2 * m + 1))) j) ∧
    (∃ k, IsGLB ({u, v} : Set (PaperWachs (2 * m + 1))) k) := by
  let e := paperWachsOrderIso m
  refine ⟨⟨e (e.symm u ⊔ e.symm v), ?_⟩, ⟨e (e.symm u ⊓ e.symm v), ?_⟩⟩
  · constructor
    · intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hx
      · exact e.symm.map_rel_iff.mp (by simp)
      · rw [Set.mem_singleton_iff.mp hx]
        exact e.symm.map_rel_iff.mp (by simp)
    · intro x hx
      apply e.symm.map_rel_iff.mp
      simpa using sup_le (e.symm.map_rel_iff.mpr (hx (Set.mem_insert _ _)))
        (e.symm.map_rel_iff.mpr (hx (Set.mem_insert_of_mem _ rfl)))
  · constructor
    · intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hx
      · exact e.symm.map_rel_iff.mp (by simp)
      · rw [Set.mem_singleton_iff.mp hx]
        exact e.symm.map_rel_iff.mp (by simp)
    · intro x hx
      apply e.symm.map_rel_iff.mp
      simpa using le_inf (e.symm.map_rel_iff.mpr (hx (Set.mem_insert _ _)))
        (e.symm.map_rel_iff.mpr (hx (Set.mem_insert_of_mem _ rfl)))

end D5.S3.Combinatorics.Permutation.WachsWeakOrder.Paper
