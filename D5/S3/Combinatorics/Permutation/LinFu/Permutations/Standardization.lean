/- GID: D5/S3/Combinatorics/Permutation/LinFu/Permutations/Standardization
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutation/LinFu/Permutations/Standardization
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Data.Finset.Dedup]
   utility: none
   digest: Ranking a distinct list preserves the exact 23-1-4 avoidance relation. -/

import D5.S3.Combinatorics.Permutation.LinFu.Permutations.Avoidance
import Mathlib.Data.Finset.Dedup

/-! Ranking a distinct list preserves the exact 23-1-4 avoidance relation. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Permutation.LinFu

def alphabet (n : ℕ) : List ℕ := List.range' 1 n

@[simp] theorem mem_alphabet {n x : ℕ} : x ∈ alphabet n ↔ 0 < x ∧ x ≤ n := by
  simp only [alphabet, List.mem_range', Nat.one_mul]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · intro hx
    exact ⟨x - 1, by omega, by omega⟩

private theorem alphabet_nodup (n : ℕ) : (alphabet n).Nodup := List.nodup_range'

abbrev OnLabels (s : Finset ℕ) := { w : List ℕ // w.Perm s.sort }

abbrev Standard (n : ℕ) := { w : List ℕ // w.Perm (alphabet n) }

abbrev Avoiders (n : ℕ) := { w : Standard n // Avoid2314 w.val }

theorem onLabels_mem {s : Finset ℕ} (w : OnLabels s) {x : ℕ} : x ∈ w.val ↔ x ∈ s :=
  w.property.mem_iff.trans (s.mem_sort _)

theorem onLabels_nodup {s : Finset ℕ} (w : OnLabels s) : w.val.Nodup :=
  w.property.nodup_iff.mpr (s.sort_nodup _)

@[simp] theorem onLabels_toFinset {s : Finset ℕ} (w : OnLabels s) : w.val.toFinset = s := by
  ext x
  simpa using (onLabels_mem w (x := x))

def onOwnLabels (w : List ℕ) (hn : w.Nodup) : OnLabels w.toFinset :=
  ⟨w, (List.perm_ext_iff_of_nodup hn (Finset.sort_nodup ..)).mpr (by simp)⟩

def rank (s : Finset ℕ) (x : ℕ) : ℕ :=
  if hx : x ∈ s then ((s.orderIsoOfFin rfl).symm ⟨x, hx⟩).val + 1 else 0

def label (s : Finset ℕ) (r : ℕ) : ℕ :=
  if hr : 0 < r ∧ r ≤ s.card then s.orderEmbOfFin rfl ⟨r - 1, by omega⟩ else 0

theorem rank_bounds {s : Finset ℕ} {x : ℕ} (hx : x ∈ s) : 0 < rank s x ∧ rank s x ≤ s.card := by
  rw [rank, dite_eq_left hx]
  have := ((s.orderIsoOfFin rfl).symm ⟨x, hx⟩).isLt
  omega

theorem label_mem {s : Finset ℕ} {r : ℕ} (hr : 0 < r ∧ r ≤ s.card) : label s r ∈ s := by
  rw [label, dite_eq_left hr]
  exact s.orderEmbOfFin_mem rfl _

theorem label_rank {s : Finset ℕ} {x : ℕ} (hx : x ∈ s) : label s (rank s x) = x := by
  have he : rank s x = ((s.orderIsoOfFin rfl).symm ⟨x, hx⟩).val + 1 := dite_eq_left hx
  rw [label, dite_eq_left (rank_bounds hx)]
  simp only [he]
  let e := s.orderIsoOfFin (k := s.card) rfl
  have hi : (⟨(e.symm ⟨x, hx⟩).val + 1 - 1, by omega⟩ : Fin s.card) = e.symm ⟨x, hx⟩ := by
    apply Fin.ext
    simp
  change (e ⟨(e.symm ⟨x, hx⟩).val + 1 - 1, _⟩).val = x
  rw [hi, e.apply_symm_apply]

theorem rank_label {s : Finset ℕ} {r : ℕ} (hr : 0 < r ∧ r ≤ s.card) : rank s (label s r) = r := by
  have he : label s r = s.orderEmbOfFin rfl ⟨r - 1, by omega⟩ := dite_eq_left hr
  rw [rank, dite_eq_left (label_mem hr)]
  simp only [he]
  let e := s.orderIsoOfFin (k := s.card) rfl
  change (e.symm (e ⟨r - 1, _⟩)).val + 1 = r
  rw [e.symm_apply_apply]
  change r - 1 + 1 = r
  omega

theorem rank_lt {s : Finset ℕ} {x y : ℕ} (hx : x ∈ s) (hy : y ∈ s) :
    rank s x < rank s y ↔ x < y := by
  rw [rank, dite_eq_left hx, rank, dite_eq_left hy, Nat.add_lt_add_iff_right]
  exact (s.orderIsoOfFin (k := s.card) rfl).symm.lt_iff_lt

theorem label_lt {s : Finset ℕ} {r t : ℕ} (hr : 0 < r ∧ r ≤ s.card) (ht : 0 < t ∧ t ≤ s.card) :
    label s r < label s t ↔ r < t := by
  rw [← rank_lt (label_mem hr) (label_mem ht), rank_label hr, rank_label ht]

def standardize {s : Finset ℕ} (w : OnLabels s) : Standard s.card :=
  ⟨w.val.map (rank s), by
    apply (List.perm_ext_iff_of_nodup ?_ (alphabet_nodup _)).mpr
    · intro r
      rw [List.mem_map, mem_alphabet]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact rank_bounds (onLabels_mem w |>.mp hx)
      · intro hr
        exact ⟨label s r, (onLabels_mem w).mpr (label_mem hr), rank_label hr⟩
    · apply (onLabels_nodup w).map_on
      intro x hx y hy e
      rw [← label_rank ((onLabels_mem w).mp hx), ← label_rank ((onLabels_mem w).mp hy), e]⟩

def restore (s : Finset ℕ) (w : Standard s.card) : OnLabels s :=
  ⟨w.val.map (label s), by
    have mem (r : ℕ) : r ∈ w.val ↔ 0 < r ∧ r ≤ s.card :=
      w.property.mem_iff.trans mem_alphabet
    apply (List.perm_ext_iff_of_nodup ?_ (s.sort_nodup _)).mpr
    · intro x
      rw [List.mem_map, s.mem_sort]
      constructor
      · rintro ⟨r, hr, rfl⟩
        exact label_mem ((mem _).mp hr)
      · intro hx
        exact ⟨rank s x, (mem _).mpr (rank_bounds hx), label_rank hx⟩
    · apply (w.property.nodup_iff.mpr (alphabet_nodup _)).map_on
      intro r hr t ht e
      rw [← rank_label ((mem _).mp hr), ← rank_label ((mem _).mp ht), e]⟩

@[simp] theorem restore_standardize {s : Finset ℕ} (w : OnLabels s) :
    restore s (standardize w) = w := by
  apply Subtype.ext
  change (w.val.map (rank s)).map (label s) = w.val
  rw [List.map_map]
  conv_rhs => rw [← List.map_id w.val]
  exact List.map_congr_left fun x hx => label_rank ((onLabels_mem w).mp hx)

@[simp] theorem standardize_restore (s : Finset ℕ) (w : Standard s.card) :
    standardize (restore s w) = w := by
  apply Subtype.ext
  change (w.val.map (label s)).map (rank s) = w.val
  rw [List.map_map]
  conv_rhs => rw [← List.map_id w.val]
  exact List.map_congr_left fun r hr => rank_label (mem_alphabet.mp (w.property.mem_iff.mp hr))

theorem avoid_standardize_iff {s : Finset ℕ} (w : OnLabels s) :
    Avoid2314 (standardize w).val ↔ Avoid2314 w.val :=
  avoid_map_iff fun _ hx _ hy => rank_lt ((onLabels_mem w).mp hx) ((onLabels_mem w).mp hy)

end D5.S3.Combinatorics.Permutation.LinFu
