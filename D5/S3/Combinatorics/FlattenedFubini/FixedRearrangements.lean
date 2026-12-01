/- GID: D5/S3/Combinatorics/FlattenedFubini/FixedRearrangements
   generality: G
   mirror-B: D5/B/S3/Combinatorics/FlattenedFubini/FixedRearrangements
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: [mathlib/module/Mathlib.Data.List.SplitBy]
   utility: none
   digest: Fixed-content coefficients compare the four flattening classes at the same run bidegree. -/

import D5.S3.Combinatorics.FlattenedFubini.RunTransfer
import Mathlib.Data.Fintype.Perm

/-!
# Fixed-content rearrangements

This is the joint strict-run and weak-run refinement in question (7) of Barrese, Elder,
Harris and Simpson, *Enumerating flat Fubini rankings*. The distinct value words are
counted at the same content and bidegree when passing between comparable classes.
-/

namespace D5.S3.Combinatorics.FlattenedFubini.FixedRearrangements

open Finset
open scoped BigOperators

open D5.S3.Combinatorics.FlattenedFubini.RunTransfer

variable {m : ℕ}

/-- The fixed-content fibre with both run statistics specified. -/
abbrev FixedWords (f : Fin m → ℕ) (c d : OrderMode) (s t : ℕ) :=
  {w : List (Fin m) // (∀ x, w.count x = f x) ∧ Flattened c d w ∧
    (runs .strict w).length = s ∧ (runs .weak w).length = t}

def contentSize (f : Fin m → ℕ) : ℕ := ∑ x, f x

instance (f : Fin m → ℕ) (c d : OrderMode) (s t : ℕ) :
    Finite (FixedWords f c d s t) := by
  let := finite_length_words (Fin m) (contentSize f)
  refine Finite.of_injective (fun w : FixedWords f c d s t =>
    (⟨w.val, by rw [length_eq_sum_count]; exact Finset.sum_congr rfl (fun x _ => w.property.1 x)⟩ :
      {w : List (Fin m) // w.length = contentSize f})) ?_
  intro w v h
  exact Subtype.ext (congrArg (fun z : {w : List (Fin m) // w.length = contentSize f} => z.val) h)

def nativeCount (c : OrderMode) (s t : ℕ) : ℕ :=
  match c with
  | .strict => s
  | .weak => t

private theorem native_count {f : Fin m → ℕ} {c d : OrderMode} {s t : ℕ}
    (w : FixedWords f c d s t) :
    (runs c w.val).length = nativeCount c s t := by
  cases c
  · exact w.property.2.2.1
  · exact w.property.2.2.2

private abbrev WordAt (f : Fin m → ℕ) (c d : OrderMode) (s t k : ℕ) :=
  {w : FixedWords f c d s t // (runs c w.val).length = k}

/-- The term with exactly `k` rows. For a positive `k` the finite sum is the
coefficient of `uv · 1ᵀ T^(k-1) L`: each tail entry is bounded by the total
content, and exponents from the rows and transitions add. The zero term
records the empty word. -/
def transferTerm (f : Fin m → ℕ) (c d : OrderMode) (s t : ℕ) : ℕ → ℕ
  | 0 => if (∀ x, f x = 0) ∧ s = 0 ∧ t = 0 then 1 else 0
  | r + 1 => ∑ a : Leaders m (r + 1), ∑ qs : Rows m (contentSize f) (r + 1),
      if (∀ x, pathContent a qs x = f x) ∧
        1 + pathDegree c .strict a qs = s ∧ 1 + pathDegree c .weak a qs = t then
        ∏ i, weight c d a qs i
      else 0

private theorem transferTerm_eq_card (f : Fin m → ℕ) (c d : OrderMode) (s t k : ℕ) :
    transferTerm f c d s t k = Nat.card (WordAt f c d s t k) := by
  classical
  cases k with
  | zero =>
    have he (w : WordAt f c d s t 0) : w.val.val = [] := by
      have h := List.length_eq_zero_iff.mp w.property
      exact ((maximal_runs_iff c w.val.val []).mp h).1
    by_cases h : (∀ x, f x = 0) ∧ s = 0 ∧ t = 0
    · obtain ⟨hf, rfl, rfl⟩ := h
      have e : WordAt f c d 0 0 0 ≃ Unit :=
        ⟨fun _ => (), fun _ => ⟨⟨[], by simp [hf, Flattened, runs]⟩, by simp [runs]⟩,
          fun w => Subtype.ext (Subtype.ext (he w).symm), fun _ => rfl⟩
      simp [transferTerm, hf, Nat.card_congr e]
    · have : IsEmpty (WordAt f c d s t 0) := ⟨fun w => h ⟨
        fun x => by simpa [he w] using (w.val.property.1 x).symm,
        by simpa [he w, runs] using w.val.property.2.2.1.symm,
        by simpa [he w, runs] using w.val.property.2.2.2.symm⟩⟩
      simp [transferTerm, h]
  | succ k =>
    rw [transferTerm]
    have hf := pathCoeff_eq_card c d
      (fun w : List (Fin m) => (∀ x, w.count x = f x) ∧
        (runs .strict w).length = s ∧ (runs .weak w).length = t)
      (fun (a : Leaders m (k + 1)) (qs : Rows m (contentSize f) (k + 1)) =>
        (∀ x, pathContent a qs x = f x) ∧
        1 + pathDegree c .strict a qs = s ∧ 1 + pathDegree c .weak a qs = t)
      (fun _ _ => inferInstance)
      (fun w h => by
        rw [length_eq_sum_count]
        exact le_of_eq (Finset.sum_congr rfl (fun x _ => h.1 x)))
      (fun a qs h => by
        simp only [block_content, path_degree_eq c d .strict _ _ h,
          path_degree_eq c d .weak _ _ h])
    rw [hf]
    exact Nat.card_congr
      ⟨fun w => ⟨⟨w.val, w.property.1.1, w.property.2.1, w.property.1.2⟩,
        w.property.2.2⟩,
       fun w => ⟨w.val.val, ⟨w.val.property.1, w.val.property.2.2⟩,
         w.val.property.2.1, w.property⟩,
       fun _ => rfl, fun _ => rfl⟩

theorem transferTerm_eq_zero_of_contentSize_lt (f : Fin m → ℕ) (c d : OrderMode)
    (s t k : ℕ) (hk : contentSize f < k) : transferTerm f c d s t k = 0 := by
  have : IsEmpty (WordAt f c d s t k) := ⟨fun w => by
    have he : w.val.val.length = contentSize f := by
      rw [length_eq_sum_count]
      exact Finset.sum_congr rfl (fun x _ => w.val.property.1 x)
    have hb := run_count_le_length c w.val.val
    rw [he, w.property] at hb
    exact (not_le_of_gt hk) hb⟩
  simp [transferTerm_eq_card]

/-- Length truncation of the transfer series. A term with `k` nonempty
rows has total content degree at least `k`. -/
def fixedCoeff (f : Fin m → ℕ) (c d : OrderMode) (s t : ℕ) : ℕ :=
  ∑ k ∈ range (contentSize f + 1), transferTerm f c d s t k

/-- Each coefficient counts distinct value words with the specified content,
flattening convention and both run statistics. The result allows every
content on every finite ordered alphabet `Fin m`. -/
theorem fixedCoeff_eq_card (f : Fin m → ℕ) (c d : OrderMode) (s t : ℕ) :
    fixedCoeff f c d s t = Nat.card (FixedWords f c d s t) := by
  classical
  have hn (w : FixedWords f c d s t) : nativeCount c s t ≤ contentSize f := by
    rw [← native_count w, ← show w.val.length = contentSize f by
      rw [length_eq_sum_count]; exact Finset.sum_congr rfl (fun x _ => w.property.1 x)]
    exact run_count_le_length c w.val
  have hz (b : ℕ) (hb : b ≠ nativeCount c s t) : transferTerm f c d s t b = 0 := by
    have : IsEmpty (WordAt f c d s t b) :=
      ⟨fun w => hb (w.property.symm.trans (native_count w.val))⟩
    simp [transferTerm_eq_card]
  unfold fixedCoeff
  rw [Finset.sum_eq_single (nativeCount c s t) (fun b _ => hz b)]
  · rw [transferTerm_eq_card]
    exact Nat.card_congr ⟨Subtype.val, fun w => ⟨w, native_count w⟩,
      fun _ => rfl, fun _ => rfl⟩
  · intro h
    have : IsEmpty (WordAt f c d s t (nativeCount c s t)) :=
      ⟨fun w => h (Finset.mem_range.mpr (by have hw := hn w.val; omega))⟩
    simp [transferTerm_eq_card]
/-- The actual words newly admitted by passing from `(c,d)` to `(c',d')`. -/
abbrev AddedWords (f : Fin m → ℕ) (c d c' d' : OrderMode) (s t : ℕ) :=
  {w : FixedWords f c' d' s t // ¬Flattened c d w.val}

theorem fixedCoeff_sub_eq_card_added (f : Fin m → ℕ) (c d c' d' : OrderMode) (s t : ℕ)
    (hc : Relaxes c c') (hd : Relaxes d d') :
    fixedCoeff f c' d' s t - fixedCoeff f c d s t = Nat.card (AddedWords f c d c' d' s t) := by
  classical
  let W := FixedWords f c' d' s t
  let p : W → Prop := fun w => Flattened c d w.val
  let : Fintype W := Fintype.ofFinite W
  let : Fintype (FixedWords f c d s t) := Fintype.ofFinite _
  have es : FixedWords f c d s t ≃ {w : W // p w} := by
    refine ⟨fun w => ⟨⟨w.val, w.property.1, mem_of_relaxes hc hd w.property.2.1,
      w.property.2.2⟩, w.property.2.1⟩,
      fun w => ⟨w.val.val, w.val.property.1, w.property, w.val.property.2.2⟩, ?_, ?_⟩
    · intro w
      rfl
    · intro w
      rfl
  rw [fixedCoeff_eq_card, fixedCoeff_eq_card, Nat.card_congr es]
  change Nat.card W - Nat.card {w : W // p w} = Nat.card {w : W // ¬p w}
  simp only [Nat.card_eq_fintype_card]
  exact (Fintype.card_subtype_compl p).symm

/-- The strict/strict class is contained in each of the four classes,
and its complement there is counted at the same two run counts. -/
theorem added_from_strict (f : Fin m → ℕ) (c d : OrderMode) (s t : ℕ) :
    fixedCoeff f c d s t - fixedCoeff f .strict .strict s t =
      Nat.card (AddedWords f .strict .strict c d s t) :=
  fixedCoeff_sub_eq_card_added f .strict .strict c d s t (Or.inr rfl) (Or.inr rfl)

/-- Distinguishing the copies of each letter is a product of independent
permutations of its occurrence indices in a value word. -/
abbrev CopyAssignments (f : Fin m → ℕ) := ∀ x, Equiv.Perm (Fin (f x))

theorem labelled_count (f : Fin m → ℕ) (c d : OrderMode) (s t : ℕ) :
    Nat.card (FixedWords f c d s t × CopyAssignments f) =
      fixedCoeff f c d s t * ∏ x, (f x).factorial := by
  rw [Nat.card_prod, ← fixedCoeff_eq_card, Nat.card_pi]
  congr 1
  apply Finset.prod_congr rfl
  intro x _
  simp only [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]

/-- A single admissible content gives strict inclusions on all four edges of
the inclusion diagram and witnesses the incomparability of its middle classes.
The labels `0,1,2` represent the competition ranks `1,2,4`. -/
theorem four_classes_distinct :
    let f : Fin 3 → ℕ := fun i => i.val + 1
    let ss : List (Fin 3) := [0, 1, 2, 1, 2, 2]
    let sw : List (Fin 3) := [0, 2, 1, 2, 1, 2]
    let ws : List (Fin 3) := [0, 1, 2, 2, 1, 2]
    let ww : List (Fin 3) := [0, 2, 1, 2, 2, 1]
    (∀ x, ss.count x = f x ∧ sw.count x = f x ∧ ws.count x = f x ∧ ww.count x = f x) ∧
    Flattened .strict .strict ss ∧
    (Flattened .strict .weak sw ∧ ¬Flattened .weak .strict sw) ∧
    (Flattened .weak .strict ws ∧ ¬Flattened .strict .weak ws) ∧
    (Flattened .weak .weak ww ∧ ¬Flattened .strict .weak ww ∧ ¬Flattened .weak .strict ww) := by
  decide


end D5.S3.Combinatorics.FlattenedFubini.FixedRearrangements
