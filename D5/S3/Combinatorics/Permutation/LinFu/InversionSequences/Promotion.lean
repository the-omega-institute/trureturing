/- GID: D5/S3/Combinatorics/Permutation/LinFu/InversionSequences/Promotion
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutation/LinFu/InversionSequences/Promotion
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A Callan slot operation records which zero positions are raised during left growth. -/

import D5.S3.Combinatorics.Permutation.LinFu.Callan.Streams
import D5.S3.Combinatorics.Permutation.LinFu.InversionSequences.Avoidance

/-! A Callan slot operation records which zero positions are raised during left growth. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Permutation.LinFu.Callan.Inversion110

open scoped List

/-- A promotion pattern is read only at old zero positions. At an internal step,
the first promoted zero is followed by all kept zeros, then by the rightmost
promotions. The slot counts from the right among the possible first promotions. -/
def promotionMask (k : Nat) (a : Op) : List Nat :=
  if a.degree = 0 then List.replicate (k - 1) 0
  else List.replicate (k - a.slot) 0 ++
    [1] ++ List.replicate (a.slot - 1) 0 ++ List.replicate (a.degree - 1) 1

def promotionOp (ms : List Nat) : Op :=
  ⟨ms.count 0 + 1 - ms.findIdx (· == 1), ms.count 1⟩

theorem low_mem {xs : List Nat} {a : Nat} (h : a ∈ low xs) : a ≤ 1 := by
  simpa [low] using (List.mem_filter.mp h).2

private theorem eq_zeros_ones {ms : List Nat}
    (hb : ∀ a ∈ ms, a ≤ 1) (h : ¬ [1, 0] <+ ms) :
    ∃ p q, ms = List.replicate p 0 ++ List.replicate q 1 := by
  induction ms with
  | nil => exact ⟨0, 0, rfl⟩
  | cons a ms ih =>
    have hat := hb a (by simp)
    have ht : ∀ a ∈ ms, a ≤ 1 := fun a ha => hb a (by simp [ha])
    have hv : ¬ [1, 0] <+ ms := fun hs => h (hs.cons _)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hat with rfl | rfl
    · obtain ⟨p, q, rfl⟩ := ih ht hv
      exact ⟨p + 1, q, rfl⟩
    · have hz : 0 ∉ ms := fun hz =>
        h ((List.singleton_sublist.mpr hz).cons_cons 1)
      have he : ms = List.replicate ms.length 1 := by
        apply List.eq_replicate_of_mem
        intro b hm
        have hb := ht b hm
        have hne : b ≠ 0 := fun h => hz (h ▸ hm)
        omega
      exact ⟨0, ms.length + 1, by simp [List.replicate_succ, ← he]⟩

private theorem promotion_blocks {ms : List Nat}
    (hb : ∀ a ∈ ms, a ≤ 1) (h : ¬ [1, 1, 0] <+ ms) :
    (∃ p, ms = List.replicate p 0) ∨
    ∃ p q r, ms = List.replicate p 0 ++
      [1] ++ List.replicate q 0 ++ List.replicate r 1 := by
  induction ms with
  | nil => exact Or.inl ⟨0, rfl⟩
  | cons a ms ih =>
    have hat := hb a (by simp)
    have ht : ∀ a ∈ ms, a ≤ 1 := fun a ha => hb a (by simp [ha])
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hat with rfl | rfl
    · rcases ih ht (fun hs => h (hs.cons 0)) with ⟨p, rfl⟩ | ⟨p, q, r, rfl⟩
      · exact Or.inl ⟨p + 1, rfl⟩
      · exact Or.inr ⟨p + 1, q, r, rfl⟩
    · obtain ⟨q, r, rfl⟩ := eq_zeros_ones ht (fun hs => h (hs.cons_cons 1))
      exact Or.inr ⟨0, q, r, rfl⟩

private theorem findIdx_one_zeros (p : Nat) (ms : List Nat) :
    (List.replicate p 0 ++ ms).findIdx (· == 1) = p + ms.findIdx (· == 1) := by
  induction p with
  | zero => simp
  | succ p ih => simp [List.replicate_succ, List.findIdx_cons, ih]; omega

@[simp] private theorem promotionOp_all_zeros (p : Nat) :
    promotionOp (List.replicate p 0) = F := by
  have h : (List.replicate p 0).findIdx (· == 1) = p := by
    simpa using findIdx_one_zeros p []
  simp [promotionOp, F, h, List.count_replicate]

@[simp] private theorem promotionOp_blocks (p q r : Nat) :
    promotionOp (List.replicate p 0 ++ [1] ++ List.replicate q 0 ++ List.replicate r 1) =
      ⟨q + 1, r + 1⟩ := by
  have h : (List.replicate p 0 ++ (1 :: (List.replicate q 0 ++
      List.replicate r 1))).findIdx (· == 1) = p := by
    rw [findIdx_one_zeros]
    rfl
  simp [promotionOp, h, List.count_append, List.count_replicate]
  omega

theorem mask_promotionOp {ms : List Nat}
    (hb : ∀ a ∈ ms, a ≤ 1) (h : ¬ [1, 1, 0] <+ ms) :
    promotionMask (ms.count 0 + 1) (promotionOp ms) = ms := by
  rcases promotion_blocks hb h with ⟨p, rfl⟩ | ⟨p, q, r, rfl⟩
  · simp [promotionMask, F]
  · rw [promotionOp_blocks]
    have hcount : (List.replicate p 0 ++ [1] ++ List.replicate q 0 ++
        List.replicate r 1).count 0 = p + q := by
      simp [List.count_append, List.count_replicate]
    rw [hcount, promotionMask]
    have he : p + q + 1 - (q + 1) = p := by omega
    simp [he]

private theorem sublist_zeros {ys : List Nat} {p : Nat}
    (h : ys <+ List.replicate p 0) : ∀ a ∈ ys, a = 0 := by
  intro a ha
  exact (List.mem_replicate.mp (h.subset ha)).2

private theorem not_sublist_one_zero (q r : Nat) :
    ¬ [1, 0] <+ List.replicate q 0 ++ List.replicate r 1 := by
  induction q with
  | zero =>
    intro h
    have h0 : 0 ∈ List.replicate r 1 := h.subset (by simp)
    simpa using (List.mem_replicate.mp h0).2
  | succ q ih => simpa [List.replicate_succ, List.cons_sublist_cons'] using ih

private theorem not_sublist_blocks (p q r : Nat) :
    ¬ [1, 1, 0] <+ List.replicate p 0 ++ [1] ++
      List.replicate q 0 ++ List.replicate r 1 := by
  induction p with
  | zero =>
    intro h
    apply not_sublist_one_zero q r
    exact List.cons_sublist_cons.mp h
  | succ p ih =>
    simpa [List.replicate_succ, List.cons_sublist_cons'] using ih

theorem promotionMask_le_one (k : Nat) (a : Op) :
    ∀ b ∈ promotionMask k a, b ≤ 1 := by
  intro b hb
  unfold promotionMask at hb
  split at hb <;> simp_all
  omega

private theorem promotionMask_avoids (k : Nat) (a : Op) :
    ¬ [1, 1, 0] <+ promotionMask k a := by
  unfold promotionMask
  split
  · intro h
    have hz := sublist_zeros h 1 (by simp)
    contradiction
  · exact not_sublist_blocks _ _ _

theorem promotionOp_fits (ms : List Nat) (hb : ∀ a ∈ ms, a ≤ 1)
    (h : ¬ [1, 1, 0] <+ ms) :
    Fits ((ms.count 0 + 1 : Nat) : Int) (promotionOp ms) := by
  rcases promotion_blocks hb h with ⟨p, rfl⟩ | ⟨p, q, r, rfl⟩
  · simp [Fits, F]; omega
  · rw [promotionOp_blocks]
    simp [Fits, List.count_append, List.count_replicate]; omega

theorem promotionOp_mask {a : Op} {k : Nat} (h : Fits (k : Int) a) :
    promotionOp (promotionMask k a) = a := by
  obtain ⟨s, d⟩ := a
  have hs : 1 ≤ s := h.1
  have hk : s ≤ k := by exact_mod_cast h.2.1
  by_cases hd : d = 0
  · subst d
    have hsf : s = 1 := h.2.2 rfl
    simp [promotionMask, F, hsf]
  · have hsa : s - 1 + 1 = s := by omega
    have hda : d - 1 + 1 = d := by omega
    rw [promotionMask, ite_eq_right hd, promotionOp_blocks, hsa, hda]

theorem promotionMask_length {a : Op} {k : Nat} (h : Fits (k : Int) a) :
    (promotionMask k a).length = k + a.degree - 1 := by
  have hs := h.1
  have hk : a.slot ≤ k := by exact_mod_cast h.2.1
  unfold promotionMask
  split <;> simp_all; omega

theorem promotionMask_count_zero {a : Op} {k : Nat} (h : Fits (k : Int) a) :
    (promotionMask k a).count 0 + 1 = k := by
  have hs := h.1
  have hk : a.slot ≤ k := by exact_mod_cast h.2.1
  unfold promotionMask
  split <;> simp [List.count_append, List.count_replicate] <;> omega

/-- Restore positive entries by incrementing, and old zeros by reading the mask. -/
def restore : List Nat → List Nat → List Nat
  | [], _ => []
  | 0 :: xs, ms => ms.headD 0 :: restore xs ms.tail
  | (a + 1) :: xs, ms => (a + 2) :: restore xs ms

@[simp] theorem restore_length (xs ms : List Nat) :
    (restore xs ms).length = xs.length := by
  induction xs generalizing ms with
  | nil => rfl
  | cons a xs ih => cases a <;> simp [restore, ih]

@[simp] theorem collapse_restore {xs ms : List Nat} (hb : ∀ a ∈ ms, a ≤ 1) :
    collapse (restore xs ms) = xs := by
  induction xs generalizing ms with
  | nil => rfl
  | cons a xs ih =>
    cases a with
    | zero =>
      have ht : ∀ a ∈ ms.tail, a ≤ 1 := fun a ha => hb a (List.mem_of_mem_tail ha)
      have hh : (ms.headD 0).pred = 0 := by
        cases ms with
        | nil => rfl
        | cons b ms =>
          have hp := hb b (by simp)
          simpa [Nat.pred_eq_sub_one] using (show b - 1 = 0 by omega)
      change (ms.headD 0).pred :: collapse (restore xs ms.tail) = 0 :: xs
      rw [hh, ih ht]
    | succ a => simpa [restore, collapse] using ih hb

@[simp] theorem low_cons (a : Nat) (xs : List Nat) :
    low (a :: xs) = if a ≤ 1 then a :: low xs else low xs := by
  by_cases h : a ≤ 1 <;> simp [low, h]

@[simp] theorem collapse_cons (a : Nat) (xs : List Nat) :
    collapse (a :: xs) = a.pred :: collapse xs := rfl

@[simp] theorem low_restore {xs ms : List Nat}
    (hlen : ms.length = xs.count 0) (hb : ∀ a ∈ ms, a ≤ 1) :
    low (restore xs ms) = ms := by
  induction xs generalizing ms with
  | nil =>
    have : ms = [] := by simpa using hlen
    subst ms
    rfl
  | cons a xs ih =>
    cases a with
    | zero =>
      cases ms with
      | nil => simp at hlen
      | cons b ms =>
        have hh := hb b (by simp)
        have ht : ∀ a ∈ ms, a ≤ 1 := fun a ha => hb a (by simp [ha])
        have hm : ms.length = xs.count 0 := by simpa using hlen
        change low (b :: restore xs ms) = b :: ms
        rw [low_cons, ite_eq_left hh, ih hm ht]
    | succ a =>
      have he : ¬ a + 2 ≤ 1 := by omega
      have hm : ms.length = xs.count 0 := by simpa using hlen
      change low ((a + 2) :: restore xs ms) = ms
      rw [low_cons, ite_eq_right he, ih hm hb]

theorem restore_collapse_low (ys : List Nat) : restore (collapse ys) (low ys) = ys := by
  induction ys with
  | nil => rfl
  | cons a ys ih =>
    rcases a with _ | _ | a
    · simpa only [collapse_cons, low_cons, ite_eq_left (by decide : 0 ≤ 1), Nat.pred_zero,
        restore, List.headD_cons, List.tail_cons, List.cons.injEq, true_and] using ih
    · simpa only [collapse_cons, low_cons, ite_eq_left (by decide : 1 ≤ 1),
        show Nat.pred 1 = 0 by rfl, restore, List.headD_cons, List.tail_cons,
        List.cons.injEq, true_and] using ih
    · have he : ¬ a.succ.succ ≤ 1 := by omega
      rw [collapse_cons, low_cons, ite_eq_right he]
      change (a + 2) :: restore (collapse ys) (low ys) = a.succ.succ :: ys
      rw [ih]

theorem low_length (ys : List Nat) : (low ys).length = (collapse ys).count 0 := by
  induction ys with
  | nil => rfl
  | cons a ys ih =>
    rcases a with _ | _ | a
    · simp [ih]
    · simp [ih]
    · have he : ¬ a.succ.succ ≤ 1 := by omega
      simp [he, ih]

theorem low_count_zero (ys : List Nat) : (low ys).count 0 = ys.count 0 := by
  induction ys with
  | nil => rfl
  | cons a ys ih =>
    by_cases h : a ≤ 1
    · simp [h, List.count_cons, ih]
    · have hz : a ≠ 0 := by omega
      simp [h, hz, ih]

theorem low_count_sum (ys : List Nat) :
    (low ys).count 0 + (low ys).count 1 = (low ys).length := by
  induction ys with
  | nil => rfl
  | cons a ys ih =>
    by_cases h : a ≤ 1
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with rfl | rfl <;>
        simp <;> omega
    · simpa [h] using ih

theorem restore_valid {xs : List Nat} {k : Nat} {a : Op}
    (hv : Valid xs) (hf : Fits (k : Int) a)
    (hw : xs.count 0 = k + a.degree - 1) :
    Valid (0 :: restore xs (promotionMask k a)) := by
  have hb := promotionMask_le_one k a
  have hm := low_restore ((promotionMask_length hf).trans hw.symm) hb
  rw [valid_cons_iff, collapse_restore hb, hm]
  exact ⟨rfl, hv, promotionMask_avoids k a⟩

end D5.S3.Combinatorics.Permutation.LinFu.Callan.Inversion110
