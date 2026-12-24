/- GID: D5/S3/Combinatorics/Permutation/LinFu/Permutations/Avoidance
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutation/LinFu/Permutations/Avoidance
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Data.Finset.Sort, mathlib/module/Mathlib.Data.List.Perm.Basic, mathlib/module/Mathlib.Data.List.Range]
   utility: none
   digest: The 23-1-4 avoiders are standard lists with no adjacent 23 in a forbidden occurrence. -/

import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Range

/-! The 23-1-4 avoiders are standard lists with no adjacent 23 in a forbidden occurrence. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Permutation.LinFu

def read (w : List ℕ) (i : ℕ) : ℕ := w[i]?.getD 0

def Avoid2314 (w : List ℕ) : Prop :=
  ∀ i j k : ℕ, i + 1 < j → j < k → k < w.length →
    ¬ (read w j < read w i ∧ read w i < read w (i + 1) ∧ read w (i + 1) < read w k)

def AscentsAbove (t : ℕ) (w : List ℕ) : Prop :=
  ∀ i : ℕ, i + 1 < w.length → read w i < read w (i + 1) → t < read w (i + 1)

def Splice (L R : List ℕ) : List ℕ := L ++ 1 :: R

@[simp] theorem length_splice (L R : List ℕ) :
    (Splice L R).length = L.length + 1 + R.length := by simp [Splice]; omega

theorem read_mem {w : List ℕ} {i : ℕ} (hi : i < w.length) : read w i ∈ w := by
  simp [read, List.getElem?_eq_getElem hi]

theorem read_map (f : ℕ → ℕ) {w : List ℕ} {i : ℕ} (hi : i < w.length) :
    read (w.map f) i = f (read w i) := by
  simp [read, List.getElem?_eq_getElem hi]

theorem read_splice_left {L R : List ℕ} {i : ℕ} (hi : i < L.length) :
    read (Splice L R) i = read L i := by
  simp [read, Splice, List.getElem?_append_left hi]

@[simp] theorem read_splice_min (L R : List ℕ) : read (Splice L R) L.length = 1 := by
  simp [read, Splice]

@[simp] theorem read_splice_right (L R : List ℕ) (i : ℕ) :
    read (Splice L R) (L.length + 1 + i) = read R i := by
  have h : L.length + 1 + i - L.length = i + 1 := by omega
  simp [read, Splice, List.getElem?_append_right (show L.length ≤ L.length + 1 + i by omega), h]

theorem read_splice_right' {L R : List ℕ} {i : ℕ} (hi : L.length < i) :
    read (Splice L R) i = read R (i - (L.length + 1)) := by
  conv_lhs => rw [show i = L.length + 1 + (i - (L.length + 1)) by omega]
  exact read_splice_right L R _

/-- Each right label is below every adjacent ascent top in the left word. -/
def ShuffleBound (L R : List ℕ) : Prop :=
  ∀ x ∈ R, AscentsAbove x L

/-- The only new obstruction consists of a left ascent and a larger right label,
with the minimum used as the third entry. -/
theorem avoid_splice_iff {L R : List ℕ} (hL : ∀ x ∈ L, 1 < x) (hR : ∀ x ∈ R, 1 < x)
    (hd : L.Disjoint R) :
    Avoid2314 (Splice L R) ↔ Avoid2314 L ∧ Avoid2314 R ∧ ShuffleBound L R := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro i j k hij hjk hk hp
      apply h i j k hij hjk (by simp; omega)
      simpa only [read_splice_left hk, read_splice_left (show j < L.length by omega),
        read_splice_left (show i < L.length by omega),
        read_splice_left (show i + 1 < L.length by omega)] using hp
    · intro i j k hij hjk hk hp
      apply h (L.length + 1 + i) (L.length + 1 + j) (L.length + 1 + k)
        (by omega) (by omega) (by simp; omega)
      rw [show L.length + 1 + i + 1 = L.length + 1 + (i + 1) by omega]
      simpa only [read_splice_right] using hp
    · intro x hx i hi ha
      have hne : read L (i + 1) ≠ x := by
        intro he
        exact (List.disjoint_left.mp hd (read_mem hi)) (he ▸ hx)
      by_contra! hle
      obtain ⟨k, hk, he⟩ := List.mem_iff_getElem.mp hx
      have hr : read R k = x := by simpa [read, List.getElem?_eq_getElem hk] using he
      apply h i L.length (L.length + 1 + k) hi (by omega) (by simp; omega)
      rw [read_splice_min, read_splice_left hi,
        read_splice_left (show i < L.length by omega), read_splice_right, hr]
      exact ⟨hL _ (read_mem (by omega)), ha, lt_of_le_of_ne hle hne⟩
  · rintro ⟨al, ar, hb⟩ i j k hij hjk hk ⟨hji, hai, hik⟩
    rw [length_splice] at hk
    rcases lt_trichotomy (i + 1) L.length with hi | hi | hi
    · rw [read_splice_left (show i < L.length by omega)] at hji hai
      rw [read_splice_left hi] at hai hik
      rcases lt_trichotomy k L.length with hkl | hkl | hkl
      · rw [read_splice_left (show j < L.length by omega)] at hji
        rw [read_splice_left hkl] at hik
        exact al i j k hij hjk hkl ⟨hji, hai, hik⟩
      · rw [hkl, read_splice_min] at hik
        exact (not_lt_of_gt (hL _ (read_mem hi))) hik
      · rw [read_splice_right' hkl] at hik
        exact (not_lt_of_gt (hb _ (read_mem (by omega)) i hi hai)) hik
    · rw [hi, read_splice_min, read_splice_left (show i < L.length by omega)] at hai
      exact (not_lt_of_gt (hL _ (read_mem (by omega)))) hai
    · by_cases he : i = L.length
      · rw [he, read_splice_min, read_splice_right' (show L.length < j by omega)] at hji
        exact (not_lt_of_gt (hR _ (read_mem (by omega)))) hji
      · have hir : L.length < i := by omega
        rw [read_splice_right' (show L.length < j by omega), read_splice_right' hir] at hji
        rw [read_splice_right' hir, read_splice_right' hi] at hai
        rw [read_splice_right' hi, read_splice_right' (show L.length < k by omega)] at hik
        have hs : i + 1 - (L.length + 1) = i - (L.length + 1) + 1 := by omega
        rw [hs] at hai hik
        exact ar (i - (L.length + 1)) (j - (L.length + 1)) (k - (L.length + 1))
          (by omega) (by omega) (by omega) ⟨hji, hai, hik⟩

theorem avoid_map_iff {f : ℕ → ℕ} {w : List ℕ}
    (hf : ∀ x ∈ w, ∀ y ∈ w, f x < f y ↔ x < y) :
    Avoid2314 (w.map f) ↔ Avoid2314 w := by
  have shift (i j : ℕ) (hi : i < w.length) (hj : j < w.length) :
      read (w.map f) i < read (w.map f) j ↔ read w i < read w j := by
    rw [read_map f hi, read_map f hj, hf _ (read_mem hi) _ (read_mem hj)]
  simp only [Avoid2314, List.length_map]
  exact forall_congr' fun i => forall_congr' fun j => forall_congr' fun k => by
    constructor <;> intro h hij hjk hk hp
    · apply h hij hjk hk
      exact ⟨(shift j i (by omega) (by omega)).mpr hp.1,
        (shift i (i + 1) (by omega) (by omega)).mpr hp.2.1,
        (shift (i + 1) k (by omega) hk).mpr hp.2.2⟩
    · apply h hij hjk hk
      exact ⟨(shift j i (by omega) (by omega)).mp hp.1,
        (shift i (i + 1) (by omega) (by omega)).mp hp.2.1,
        (shift (i + 1) k (by omega) hk).mp hp.2.2⟩

end D5.S3.Combinatorics.Permutation.LinFu
