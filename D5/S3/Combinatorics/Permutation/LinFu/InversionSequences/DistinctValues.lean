/- GID: D5/S3/Combinatorics/Permutation/LinFu/InversionSequences/DistinctValues
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutation/LinFu/InversionSequences/DistinctValues
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Data.Finset.Card]
   utility: none
   digest: The stream records the distinct positive values and hence repetition counts. -/

import D5.S3.Combinatorics.Permutation.LinFu.InversionSequences.TreeEquivalence
import D5.S3.Combinatorics.Permutation.LinFu.Callan.TreeReadouts
import Mathlib.Data.Finset.Card

/-! The stream records the distinct positive values and hence repetition counts. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Permutation.LinFu.Callan.Inversion110

private theorem mem_succ_collapse {a : Nat} (ha : 0 < a) (ys : List Nat) :
    a ∈ collapse ys ↔ a + 1 ∈ ys := by
  simp only [collapse, List.mem_map, Nat.pred_eq_sub_one]
  constructor
  · rintro ⟨b, hb, he⟩
    have : b = a + 1 := by omega
    rwa [← this]
  · intro hm
    exact ⟨a + 1, hm, by omega⟩

private theorem valid_nonempty_zero {xs : List Nat} (hv : Valid xs) (hn : xs ≠ []) :
    0 ∈ xs := by
  cases xs with
  | nil => contradiction
  | cons a xs =>
    have ha := bounded_head_zero hv.1
    simp [ha]

private theorem leaf_promotionOp (ys : List Nat) (hm : ¬ List.Sublist [1, 1, 0] (low ys)) :
    isLeaf (promotionOp (low ys)) = decide (1 ∉ ys) := by
  apply Bool.eq_iff_iff.mpr
  simp only [isLeaf, decide_eq_true_eq]
  have hf := promotionOp_fits (low ys) (fun _ h => low_mem h) hm
  have hdeg : (promotionOp (low ys)).degree = 0 ↔ 1 ∉ ys := by
    change (low ys).count 1 = 0 ↔ _
    rw [List.count_eq_zero]
    simp [low]
  constructor
  · intro he
    exact hdeg.mp (congrArg Op.degree he)
  · intro h
    have hd := hdeg.mpr h
    have hs := hf.2.2 hd
    cases he : promotionOp (low ys) with
    | mk s d =>
      rw [he] at hs hd
      change s = 1 at hs
      change d = 0 at hd
      subst s d
      rfl

def repeatCountFrom (seen : Finset Nat) : List Nat → Nat
  | [] => 0
  | a :: xs => (if a ∈ seen then 1 else 0) + repeatCountFrom (insert a seen) xs

/-- Count positions whose value occurred at an earlier position. -/
def repeatCount (xs : List Nat) : Nat := repeatCountFrom ∅ xs

private theorem repeatCountFrom_card (seen : Finset Nat) (xs : List Nat) :
    repeatCountFrom seen xs + (seen ∪ xs.toFinset).card = seen.card + xs.length := by
  induction xs generalizing seen with
  | nil => simp [repeatCountFrom]
  | cons a xs ih =>
    have hu : insert a seen ∪ xs.toFinset = seen ∪ (a :: xs).toFinset := by
      ext b
      simp
    specialize ih (insert a seen)
    rw [hu] at ih
    by_cases ha : a ∈ seen
    · have hi : insert a seen = seen := Finset.insert_eq_of_mem ha
      rw [hi] at ih
      simp only [repeatCountFrom, ha, ite_true, hi, List.length_cons]
      omega
    · rw [Finset.card_insert_of_notMem ha] at ih
      simp only [repeatCountFrom, ha, ite_false, Nat.zero_add, List.length_cons]
      omega

private theorem repeatCount_card (xs : List Nat) :
    repeatCount xs + xs.toFinset.card = xs.length := by
  simpa [repeatCount] using repeatCountFrom_card ∅ xs

private theorem card_values_cons (ys : List Nat) (h0 : 0 ∈ collapse ys) :
    (0 :: ys).toFinset.card = (collapse ys).toFinset.card + (if 1 ∈ ys then 1 else 0) := by
  let s := (collapse ys).toFinset.erase 0
  let t := s.image Nat.succ
  have hs : (collapse ys).toFinset = insert 0 s := by
    exact (Finset.insert_erase (List.mem_toFinset.mpr h0)).symm
  have hmem : ∀ a : Nat, a + 2 ∈ t ↔ a + 2 ∈ ys := by
    intro a
    have hm := mem_succ_collapse (a := a + 1) (by omega) ys
    change _ ↔ a + 1 + 1 ∈ ys
    rw [← hm]
    simp [t, s]
  have h0t : 0 ∉ t := by simp [t]
  have h1t : 1 ∉ t := by simp [t, s]
  have hct : t.card = s.card := Finset.card_image_of_injective _ Nat.succ_injective
  have h0s : 0 ∉ s := by simp [s]
  have hv : (0 :: ys).toFinset = insert 0 (if 1 ∈ ys then insert 1 t else t) := by
    ext a
    rcases a with _ | _ | a
    · simp
    · by_cases h : 1 ∈ ys <;> simp [h, h1t]
    · change (a + 2) ∈ (0 :: ys).toFinset ↔
        (a + 2) ∈ insert 0 (if 1 ∈ ys then insert 1 t else t)
      have ha1 : a + 2 ≠ 1 := by omega
      by_cases h : 1 ∈ ys <;> simp [h, ha1, hmem]
  rw [hv, hs, Finset.card_insert_of_notMem h0s]
  by_cases h1 : 1 ∈ ys
  · have he : 0 ∉ insert 1 t := by simp [h0t]
    rw [ite_eq_left h1, ite_eq_left h1, Finset.card_insert_of_notMem he,
      Finset.card_insert_of_notMem h1t, hct]
  · rw [ite_eq_right h1, ite_eq_right h1, Finset.card_insert_of_notMem h0t, hct]

private theorem repeatCount_step (ys : List Nat) (hv : Valid (collapse ys)) :
    repeatCount (0 :: ys) = repeatCount (collapse ys) +
      (if ys ≠ [] ∧ 1 ∉ ys then 1 else 0) := by
  by_cases hys : ys = []
  · subst ys
    rfl
  · have hne : collapse ys ≠ [] := by simpa [collapse] using hys
    have h0 := valid_nonempty_zero hv hne
    have hcard := card_values_cons ys h0
    have hl := repeatCount_card (0 :: ys)
    have hr := repeatCount_card (collapse ys)
    have hc : (collapse ys).length = ys.length := List.length_map _
    rw [hcard, List.length_cons] at hl
    rw [hc] at hr
    by_cases h : 1 ∈ ys <;> simp only [h, hys, ne_eq, not_false_eq_true, true_and, not_true_eq_false,
      and_false, ite_false, ite_true] at * <;> omega

private theorem repeatCount_encode (xs : List Nat) (hv : Valid xs) :
    repeatCount xs = leaves (encodeOps xs) - 1 := by
  cases hxs : xs with
  | nil => rw [encodeOps]; rfl
  | cons a ys =>
    rw [hxs] at hv
    obtain ⟨rfl, ht, hm⟩ := valid_cons_iff.mp hv
    have hl := leaf_promotionOp ys hm
    have hl' : promotionOp (low ys) = F ↔ 1 ∉ ys := by
      have hh := congrArg (· = true) hl
      simpa [isLeaf] using hh
    rw [repeatCount_step _ ht, repeatCount_encode (collapse ys) ht, encodeOps]
    by_cases hys : ys = []
    · simp [hys, collapse, encodeOps, leaves, low, promotionOp, F]
    · have hne : encodeOps (collapse ys) ≠ [] := by
        intro he
        have hh := (encodeOps_spec (collapse ys) ht).2
        rw [he] at hh
        apply hys
        apply List.length_eq_zero_iff.mp
        simpa [collapse] using hh.symm
      have hlegal := (encodeOps_spec (collapse ys) ht).1
      have hp : 0 < leaves (encodeOps (collapse ys)) :=
        List.count_pos_iff.mpr (List.mem_of_getLast? (trace_last_leaf hne hlegal.1 hlegal.2))
      by_cases h1 : 1 ∈ ys
      · have hf : promotionOp (low ys) ≠ F := fun he => (hl'.mp he) h1
        simp [h1, leaves, hf]
      · have hf := hl'.mpr h1
        simp only [hys, h1, ne_eq, not_false_eq_true, and_true, ite_true, hf, leaves,
          List.count_cons_self]
        unfold leaves at hp
        omega
termination_by xs.length
decreasing_by simp [collapse, hxs]

theorem treeEquiv_repeatCount {n : Nat} (x : Sequences n) :
    (treeEquiv n x).1.leafLabels.length - 1 = repeatCount x.1 := by
  rw [repeatCount_encode x.1 x.2.1]
  exact streamToTree_ell (toStream x)

end D5.S3.Combinatorics.Permutation.LinFu.Callan.Inversion110
