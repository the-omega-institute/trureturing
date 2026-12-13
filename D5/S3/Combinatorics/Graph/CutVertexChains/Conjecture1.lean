/- GID: D5/S3/Combinatorics/Graph/CutVertexChains/Conjecture1
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/CutVertexChains/Conjecture1
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: The fixed-cut minimum of connected induced sets and all equality cases. -/

import D5.S3.Combinatorics.Graph.BlockIncidence
import D5.S3.Combinatorics.Graph.Brooks.General
import D5.S3.Combinatorics.Graph.LinearForests.TreePathCuts
import D5.S3.Combinatorics.Graph.MarkedConnected.Conjecture51
import D5.S3.Combinatorics.Graph.UnicyclicMinimization.AttachmentCoordinates
import D5.S3.Combinatorics.Graph.UnicyclicMinimization.CycleCount
import D5.S3.Combinatorics.Graph.UnicyclicMinimization.GluingCounts
import D5.S3.Combinatorics.Graph.UnicyclicMinimization.PathConcentration
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Basic.Finite.Sum
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Alghafri–Dossou-Olory Conjecture 1

Strict comparisons of rooted attachment counts force a minimizing graph to
be a chain. Minimization over all finite connected graphs then gives the
least chain score and classifies all equality cases.
-/

namespace D5.S3.Combinatorics.Graph.CutVertexChains

open UnicyclicMinimization

private def triangular (p : ℚ) : ℚ := p * (p + 1) / 2

/-- The two-leaf fork has one fewer root-avoiding set than the
triangular count. -/
private def penalty (p : ℕ) : ℚ := if p = 2 then 1 else 0

private def armRooted (l p : ℕ) : ℚ := l + 1 + triangular p

private def armAvoiding (l p : ℕ) : ℚ :=
  triangular l + (l + 1) * triangular p - penalty p

private theorem mass_le_triangular (p : ℕ) : (p : ℚ) ≤ triangular p := by
  cases p with
  | zero => norm_num [triangular]
  | succ p =>
    push_cast
    dsimp [triangular]
    have h : (0 : ℚ) ≤ p := Nat.cast_nonneg _
    nlinarith only [mul_nonneg h h, h]

/-- Lemma 17 of Alghafri–Dossou-Olory (arXiv:2612.00029v1).
The parts are block orders minus one. -/
private def bundleScore (R : ℚ) (parts : List ℕ) : ℚ :=
  (parts.map fun p : ℕ => triangular (p : ℚ)).sum +
    R * (parts.map fun p : ℕ => 1 + triangular (p : ℚ)).prod

private theorem bundleScore_perm {R : ℚ} {xs ys : List ℕ} (h : xs.Perm ys) :
    bundleScore R xs = bundleScore R ys := by
  unfold bundleScore
  rw [(h.map (fun p : ℕ => triangular (p : ℚ))).sum_eq,
    (h.map (fun p : ℕ => 1 + triangular (p : ℚ))).prod_eq]

private theorem one_le_bundle_product (parts : List ℕ) :
    1 ≤ (parts.map fun p : ℕ => 1 + triangular (p : ℚ)).prod := by
  induction parts with
  | nil => simp
  | cons p parts ih =>
    simp only [List.map_cons, List.prod_cons]
    have hp : 0 ≤ triangular (p : ℚ) := (Nat.cast_nonneg p).trans (mass_le_triangular p)
    exact one_le_mul_of_one_le_of_one_le (by linarith) ih

private theorem bundle_merge_of_factor {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (R : ℚ) (parts : List ℕ)
    (hfactor : 1 < R * (parts.map fun p : ℕ => 1 + triangular (p : ℚ)).prod *
      (((x : ℚ) + 1) * ((y : ℚ) + 1) / 4 - 1)) :
    bundleScore R ((x + y) :: parts) < bundleScore R (x :: y :: parts) := by
  have hdiff :
      bundleScore R (x :: y :: parts) - bundleScore R ((x + y) :: parts) =
        ((x : ℚ) * y) * (R * (parts.map fun p : ℕ => 1 + triangular (p : ℚ)).prod *
          (((x : ℚ) + 1) * ((y : ℚ) + 1) / 4 - 1) - 1) := by
    simp only [bundleScore, List.map_cons, List.sum_cons, List.prod_cons, Nat.cast_add,
      triangular]
    ring
  have hx0 : 0 < (x : ℚ) := by exact_mod_cast (show 0 < x by omega)
  have hy0 : 0 < (y : ℚ) := by exact_mod_cast (show 0 < y by omega)
  apply sub_pos.mp
  rw [hdiff]
  exact mul_pos (mul_pos hx0 hy0) (sub_pos.mpr hfactor)

private theorem bundle_merge {x y : ℕ} (hx : 2 ≤ x) (hy : 1 ≤ y)
    {R : ℚ} (hR : 2 < R) (parts : List ℕ) :
    bundleScore R ((x + y) :: parts) < bundleScore R (x :: y :: parts) := by
  have hx' : (2 : ℚ) ≤ x := by exact_mod_cast hx
  have hy' : (1 : ℚ) ≤ y := by exact_mod_cast hy
  have hxy : (6 : ℚ) ≤ ((x : ℚ) + 1) * ((y : ℚ) + 1) := by
    have h := mul_le_mul (show (3 : ℚ) ≤ x + 1 by linarith)
      (show (2 : ℚ) ≤ y + 1 by linarith) (by norm_num) (by linarith)
    linarith only [h]
  let P := (parts.map fun p : ℕ => 1 + triangular (p : ℚ)).prod
  have hP : 1 ≤ P := one_le_bundle_product parts
  have hRP : 2 < R * P := by
    have h := mul_le_mul_of_nonneg_left hP (show 0 ≤ R by linarith)
    linarith only [h, hR]
  apply bundle_merge_of_factor (by omega) hy R parts
  have h := mul_le_mul_of_nonneg_left
    (show (1 : ℚ) / 2 ≤ ((x : ℚ) + 1) * ((y : ℚ) + 1) / 4 - 1 by linarith)
    (show 0 ≤ R * P by linarith)
  linarith only [h, hRP]

private theorem bundle_singleton_le_of_cons {R : ℚ} (hR : 2 < R)
    (parts : List ℕ) (hparts : ∀ p ∈ parts, 1 ≤ p) (x : ℕ) (hx : 2 ≤ x) :
    bundleScore R [x + parts.sum] ≤ bundleScore R (x :: parts) ∧
      (parts ≠ [] → bundleScore R [x + parts.sum] < bundleScore R (x :: parts)) := by
  induction parts generalizing x with
  | nil => simp
  | cons y parts ih =>
    have hy := hparts y (by simp)
    have htail (p : ℕ) (hp : p ∈ parts) := hparts p (List.mem_cons_of_mem _ hp)
    have hle := (ih htail (x + y) (by omega)).1
    have hs := hle.trans_lt (bundle_merge hx hy hR parts)
    rw [List.sum_cons, ← Nat.add_assoc]
    exact ⟨hs.le, fun _ => hs⟩

private theorem unit_bundle_score (R : ℚ) (m : ℕ) :
    bundleScore R (List.replicate m 1) = m + R * 2 ^ m := by
  norm_num [bundleScore, triangular, List.map_replicate, List.prod_replicate]

private theorem bundle_partition_cases {R : ℚ} (hR : 2 < R) (parts : List ℕ)
    (hparts : ∀ p ∈ parts, 1 ≤ p) :
    parts = List.replicate parts.sum 1 ∨ parts = [parts.sum] ∨
      bundleScore R [parts.sum] < bundleScore R parts := by
  by_cases hall : ∀ p ∈ parts, p = 1
  · left
    have hrep := List.eq_replicate_length.mpr hall
    have hsum : parts.sum = parts.length := by
      calc
        parts.sum = (List.replicate parts.length 1).sum := congrArg List.sum hrep
        _ = parts.length := by simp
    exact hsum ▸ hrep
  · push Not at hall
    obtain ⟨x, hx, hx1⟩ := hall
    have hx2 : 2 ≤ x := by have := hparts x hx; omega
    let rest := parts.erase x
    have hperm : parts.Perm (x :: rest) := List.perm_cons_erase hx
    have hsum : parts.sum = x + rest.sum := hperm.sum_eq
    have htail (p : ℕ) (hp : p ∈ rest) :=
      hparts p (hperm.mem_iff.mpr (List.mem_cons_of_mem _ hp))
    by_cases he : rest = []
    · right
      left
      rw [he, List.sum_nil, Nat.add_zero] at hsum
      exact hsum ▸ List.perm_singleton.mp (he ▸ hperm)
    · right
      right
      rw [hsum, bundleScore_perm hperm]
      exact (bundle_singleton_le_of_cons hR rest htail x hx2).2 he

private theorem two_mul_le_two_pow (m : ℕ) (hm : 1 ≤ m) : 2 * (m : ℚ) ≤ 2 ^ m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hz : m = 0
    · subst m
      norm_num
    · have h := ih (by omega)
      have hm' : (1 : ℚ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
      push_cast
      rw [pow_succ]
      linarith only [h, hm']

private theorem bundle_unit_gap {R : ℚ} (hR : 3 ≤ R) (m : ℕ) (hm : 3 ≤ m) :
    (R - 3 ≤ R * (2 ^ m - 1 - triangular m) - (triangular m - m)) ∧
    (4 ≤ m → R - 3 < R * (2 ^ m - 1 - triangular m) - (triangular m - m)) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases he : m = 2
    · subst m
      constructor
      · norm_num [triangular]
      · omega
    · have hm3 : 3 ≤ m := by omega
      have hm' : (3 : ℚ) ≤ m := by exact_mod_cast hm3
      have hpow := two_mul_le_two_pow m (by omega)
      have hstep : (m : ℚ) < R * (2 ^ m - (m + 1)) := by
        have hmono := mul_le_mul_of_nonneg_left
          (show (m : ℚ) - 1 ≤ 2 ^ m - (m + 1) by linarith only [hpow])
          (show 0 ≤ R by linarith only [hR])
        have hpos := mul_nonneg (show 0 ≤ R - 3 by linarith only [hR])
          (show 0 ≤ (m : ℚ) - 1 by linarith only [hm'])
        linarith only [hmono, hpos, hm']
      have hdiff : R * (2 ^ (m + 1) - 1 - triangular (m + 1 : ℕ)) -
          (triangular (m + 1 : ℕ) - (m + 1 : ℕ)) =
          (R * (2 ^ m - 1 - triangular m) - (triangular m - m)) +
            (R * (2 ^ m - (m + 1)) - m) := by
        simp only [pow_succ, Nat.cast_add, Nat.cast_one, triangular]
        ring
      have hbase := (ih hm3).1
      rw [hdiff]
      have hgt : R - 3 < _ := lt_add_of_le_of_pos hbase (sub_pos.mpr hstep)
      exact ⟨hgt.le, fun _ => hgt⟩

/-- The normalized block sizes of the flower of mass `m`. -/
private def gadgetParts (m : ℕ) : List ℕ := if m = 2 then [1, 1] else [m]

/-- Exact partition minimum in Lemma 17(c), including the tie at radius
three and mass three. -/
private theorem bundle_normalization {R : ℚ} (hR : 3 ≤ R) (parts : List ℕ)
    (hparts : ∀ p ∈ parts, 1 ≤ p) (hm : 1 ≤ parts.sum) :
    bundleScore R (gadgetParts parts.sum) ≤ bundleScore R parts ∧
      (bundleScore R parts = bundleScore R (gadgetParts parts.sum) ↔
        parts = gadgetParts parts.sum ∨
          (R = 3 ∧ parts.sum = 3 ∧ parts = [1, 1, 1])) := by
  let m := parts.sum
  have hunits : bundleScore R (List.replicate m 1) -
      bundleScore R [m] = R * (2 ^ m - 1 - triangular m) - (triangular m - m) := by
    rw [unit_bundle_score]
    simp only [bundleScore, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      List.prod_cons, List.prod_nil]
    ring
  have hmin : bundleScore R (gadgetParts m) ≤ bundleScore R [m] := by
    by_cases h2 : m = 2
    · rw [h2]
      norm_num [gadgetParts, bundleScore, triangular]
    · simp [gadgetParts, h2]
  rcases bundle_partition_cases (show 2 < R by linarith) parts hparts with hu | hs | hlarge
  · change parts = List.replicate m 1 at hu
    have hnorm (hm3 : 3 ≤ m) : gadgetParts m = [m] := by
      simp [gadgetParts, show m ≠ 2 by omega]
    have hneq (hm3 : 3 ≤ m) : parts ≠ gadgetParts m := by
      rw [hu, hnorm hm3]
      intro h
      have := congrArg List.length h
      simp at this
      omega
    change 1 ≤ m at hm
    change bundleScore R (gadgetParts m) ≤ bundleScore R parts ∧
      (bundleScore R parts = bundleScore R (gadgetParts m) ↔ parts = gadgetParts m ∨
      (R = 3 ∧ m = 3 ∧ parts = [1, 1, 1]))
    by_cases hsmall : m ≤ 2
    · have he : parts = gadgetParts m := by
        rw [hu]
        rcases (show m = 1 ∨ m = 2 by omega) with h | h <;> rw [h] <;> rfl
      exact ⟨le_of_eq (congrArg (bundleScore R) he).symm, by simp [he]⟩
    · have hm3 : 3 ≤ m := by omega
      have hbound := bundle_unit_gap hR m hm3
      have hdiff : bundleScore R parts - bundleScore R (gadgetParts m) =
          R * (2 ^ m - 1 - triangular m) - (triangular m - m) := by
        rw [hnorm hm3, hu, hunits]
      refine ⟨sub_nonneg.mp (by rw [hdiff]; linarith only [hbound.1, hR]), ?_⟩
      rw [← sub_eq_zero, hdiff, or_iff_right (hneq hm3)]
      constructor
      · intro he
        have hR3 : R = 3 := by linarith only [he, hbound.1, hR]
        have hmEq : m = 3 := by
          by_contra hne
          have h := hbound.2 (by omega)
          linarith only [h, he, hR]
        exact ⟨hR3, hmEq, by simpa [hmEq] using hu⟩
      · rintro ⟨rfl, hmEq, _⟩
        norm_num [hmEq, triangular]
  · change parts = [m] at hs
    change bundleScore R (gadgetParts m) ≤ bundleScore R parts ∧
      (bundleScore R parts = bundleScore R (gadgetParts m) ↔ parts = gadgetParts m ∨
      (R = 3 ∧ m = 3 ∧ parts = [1, 1, 1]))
    rw [hs]
    refine ⟨hmin, ?_⟩
    by_cases h2 : m = 2
    · rw [h2]
      norm_num [bundleScore, gadgetParts, triangular]
    · simp [gadgetParts, h2]
  · have hstrict := hmin.trans_lt hlarge
    refine ⟨hstrict.le, iff_of_false hstrict.ne' ?_⟩
    rintro (he | ⟨hR3, hm3, he⟩)
    · exact hstrict.ne' (congrArg (bundleScore R) he)
    · have heq : bundleScore R parts = bundleScore R [m] := by
        rw [he, hR3, show m = 3 from hm3]
        norm_num [bundleScore, triangular]
      exact hlarge.ne' heq

/-- The minimizing partitions in the one-cut case of §4. -/
private def oneCutParts (m : ℕ) : List ℕ :=
  if m ≤ 4 then List.replicate m 1 else [1, m - 1]

private theorem one_cut_two_part_step {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    bundleScore 1 [a - 1, b + 1] < bundleScore 1 [a, b] := by
  have ha' : (2 : ℚ) ≤ a := by exact_mod_cast ha
  have hab' : (a : ℚ) ≤ b := by exact_mod_cast hab
  have hprod := mul_le_mul ha' (show (3 : ℚ) ≤ (b : ℚ) + 1 by linarith)
    (by norm_num) (by linarith)
  apply sub_pos.mp
  have hdiff : bundleScore 1 [a, b] - bundleScore 1 [a - 1, b + 1] =
      ((b : ℚ) - a + 1) * ((a : ℚ) * (b + 1) / 2 - 2) := by
    simp [bundleScore, triangular, Nat.cast_sub (show 1 ≤ a by omega)]
    ring
  rw [hdiff]
  exact mul_pos (by linarith) (by linarith)

private theorem one_cut_two_part {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    bundleScore 1 [1, a + b - 1] ≤ bundleScore 1 [a, b] ∧
      (1 < a → bundleScore 1 [1, a + b - 1] < bundleScore 1 [a, b]) := by
  induction a generalizing b with
  | zero => omega
  | succ a ih =>
    by_cases h : a = 0
    · subst a
      have he : 1 + b - 1 = b := by omega
      simp [he]
    · have hle := (ih (b := b + 1) (by omega) (by omega)).1
      have he : a + (b + 1) - 1 = a + 1 + b - 1 := by omega
      rw [he] at hle
      have hs := one_cut_two_part_step (a := a + 1) (b := b) (by omega) hab
      rw [Nat.add_sub_cancel] at hs
      exact ⟨(hle.trans_lt hs).le, fun _ => hle.trans_lt hs⟩

private theorem one_cut_two_part_score (q : ℕ) :
    bundleScore 1 [1, q] = 3 + 3 * triangular q := by
  norm_num [bundleScore, triangular]
  ring

private theorem one_cut_units_gap (m : ℕ) (hm : 5 ≤ m) :
    bundleScore 1 [1, m - 1] < bundleScore 1 (List.replicate m 1) := by
  have hpow (k : ℕ) (hk : 5 ≤ k) : 3 * (k : ℚ) ≤ 2 ^ k := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases he : k = 4
      · subst k
        norm_num
      · have h := ih (by omega)
        have hk' : (5 : ℚ) ≤ k := by exact_mod_cast (show 5 ≤ k by omega)
        push_cast
        rw [pow_succ]
        linarith
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases he : m = 4
    · subst m
      norm_num [one_cut_two_part_score, unit_bundle_score, bundleScore, triangular]
    · have hm5 : 5 ≤ m := by omega
      have h := ih hm5
      have hs : triangular (m : ℚ) - triangular ((m - 1 : ℕ) : ℚ) = m := by
        rw [Nat.cast_sub (show 1 ≤ m by omega)]
        simp [triangular]
        ring
      rw [one_cut_two_part_score, unit_bundle_score, one_mul] at h ⊢
      push_cast
      simp only [pow_succ]
      linarith only [h, hs, hpow m hm5]

private theorem one_cut_candidate_bounds {m : ℕ} (hm : 2 ≤ m) :
    (bundleScore 1 (oneCutParts m) ≤ bundleScore 1 (List.replicate m 1) ∧
      (bundleScore 1 (List.replicate m 1) = bundleScore 1 (oneCutParts m) →
        List.replicate m 1 = oneCutParts m)) ∧
    (bundleScore 1 (oneCutParts m) ≤ bundleScore 1 [1, m - 1] ∧
      (bundleScore 1 [1, m - 1] = bundleScore 1 (oneCutParts m) →
        [1, m - 1] = oneCutParts m)) := by
  by_cases h : m ≤ 4
  · rcases (show m = 2 ∨ m = 3 ∨ m = 4 by omega) with rfl | rfl | rfl <;>
      norm_num [oneCutParts, bundleScore, triangular]
  · simp only [oneCutParts, ite_eq_right h]
    have hs := one_cut_units_gap m (by omega)
    exact ⟨⟨hs.le, fun e => (hs.ne' e).elim⟩, le_rfl, id⟩

private theorem one_cut_merge {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hxy : 8 ≤ (x + 1) * (y + 1)) {z : ℕ} (hz : 1 ≤ z) (zs : List ℕ) :
    bundleScore 1 ((x + y) :: z :: zs) < bundleScore 1 (x :: y :: z :: zs) := by
  apply bundle_merge_of_factor hx hy
  simp only [one_mul, List.map_cons, List.prod_cons]
  have hxy' : (8 : ℚ) ≤ ((x : ℚ) + 1) * ((y : ℚ) + 1) := by exact_mod_cast hxy
  have ht : 2 ≤ 1 + triangular (z : ℚ) := by
    have h : (1 : ℚ) ≤ z := by exact_mod_cast hz
    linarith only [h, mass_le_triangular z]
  have hP := one_le_bundle_product zs
  have h := one_le_mul_of_one_le_of_one_le hP
    (show 1 ≤ ((x : ℚ) + 1) * ((y : ℚ) + 1) / 4 - 1 by linarith)
  rw [mul_assoc]
  exact lt_of_lt_of_le (by norm_num : (1 : ℚ) < 2)
    (by simpa only [mul_one] using
      mul_le_mul ht h (by norm_num : (0 : ℚ) ≤ 1) (by linarith only [ht]))

/-- The partition minimum for the actual flower score at coefficient one.
The length constraint keeps the unique cut vertex. -/
private theorem one_cut_bundle_normalization (parts : List ℕ)
    (hparts : ∀ x ∈ parts, 1 ≤ x) (hlen : 2 ≤ parts.length) :
    bundleScore 1 (oneCutParts parts.sum) ≤ bundleScore 1 parts ∧
      (bundleScore 1 parts = bundleScore 1 (oneCutParts parts.sum) ↔
        parts.Perm (oneCutParts parts.sum)) := by
  suffices forward :
      bundleScore 1 (oneCutParts parts.sum) ≤ bundleScore 1 parts ∧
        (bundleScore 1 parts = bundleScore 1 (oneCutParts parts.sum) →
          parts.Perm (oneCutParts parts.sum)) from
    ⟨forward.1, ⟨forward.2, bundleScore_perm⟩⟩
  induction hs : parts.length using Nat.strong_induction_on generalizing parts with
  | h size ih =>
    have hmass : 2 ≤ parts.sum := hlen.trans (by
      clear hs ih size hlen
      induction parts with
      | nil => simp
      | cons x xs ih =>
        have hx := hparts x (by simp)
        have hs := ih (fun y hy => hparts y (by simp [hy]))
        simp only [List.length_cons, List.sum_cons]
        omega)
    have candidates := one_cut_candidate_bounds hmass
    by_cases htwo : parts.length = 2
    · obtain ⟨a, b, rfl⟩ : ∃ a b, parts = [a, b] := by
        rcases parts with _ | ⟨a, _ | ⟨b, _ | ⟨z, zs⟩⟩⟩
        · simp at htwo
        · simp at htwo
        · exact ⟨a, b, rfl⟩
        · simp at htwo
      have ha := hparts a (by simp)
      have hb := hparts b (by simp)
      have two (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) :
          bundleScore 1 (oneCutParts (a + b)) ≤ bundleScore 1 [a, b] ∧
            (bundleScore 1 [a, b] = bundleScore 1 (oneCutParts (a + b)) →
              [a, b].Perm (oneCutParts (a + b))) := by
        have hc := (one_cut_candidate_bounds (m := a + b) (by omega)).2
        have hp := one_cut_two_part ha hab
        refine ⟨hc.1.trans hp.1, fun he => ?_⟩
        have ha1 : a = 1 := by
          by_contra hn
          exact (hc.1.trans_lt (hp.2 (by omega))).ne' he
        subst a
        have hsum : 1 + b - 1 = b := by omega
        rw [hsum] at hc
        rw [hc.2 he]
      simp only [List.sum_cons, List.sum_nil, Nat.add_zero]
      by_cases hab : a ≤ b
      · exact two a b ha hab
      · have hp : [a, b].Perm [b, a] := List.Perm.swap b a []
        rw [bundleScore_perm hp, Nat.add_comm a b]
        exact ⟨(two b a hb (by omega)).1, fun h => hp.trans ((two b a hb (by omega)).2 h)⟩
    · by_cases hall : ∀ a ∈ parts, a = 1
      · have hr := List.eq_replicate_length.mpr hall
        have hsum : parts.sum = parts.length := by
          calc
            parts.sum = (List.replicate parts.length 1).sum := congrArg List.sum hr
            _ = parts.length := by simp
        have hp : parts = List.replicate parts.sum 1 := hsum ▸ hr
        rw [hp] at ⊢
        simp only [List.sum_replicate, smul_eq_mul, mul_one]
        exact ⟨candidates.1.1, fun he => List.Perm.of_eq (candidates.1.2 he)⟩
      · push Not at hall
        obtain ⟨x, hx, hxne⟩ := hall
        have hx2 : 2 ≤ x := by have := hparts x hx; omega
        let rest := parts.erase x
        have hperm : parts.Perm (x :: rest) := List.perm_cons_erase hx
        have hrest : 2 ≤ rest.length := by
          have hl := hperm.length_eq
          simp only [List.length_cons] at hl
          omega
        have hrpos (y : ℕ) (hy : y ∈ rest) : 1 ≤ y :=
          hparts y (hperm.mem_iff.mpr (List.mem_cons_of_mem _ hy))
        have improve {y : ℕ} {ys : List ℕ} (hp : rest.Perm (y :: ys))
            (hfactor : 8 ≤ (x + 1) * (y + 1)) :
            bundleScore 1 (oneCutParts parts.sum) < bundleScore 1 parts := by
          have hl := hp.length_eq
          rcases ys with _ | ⟨z, zs⟩
          · simp at hl
            omega
          · have hy := hrpos y (hp.mem_iff.mpr (by simp))
            have hz := hrpos z (hp.mem_iff.mpr (by simp))
            have htotal := hperm.trans (hp.cons x)
            have hsum : parts.sum = ((x + y) :: z :: zs).sum := by
              simpa [Nat.add_assoc] using htotal.sum_eq
            have hnext (a : ℕ) (ha : a ∈ (x + y) :: z :: zs) : 1 ≤ a := by
              rcases List.mem_cons.mp ha with rfl | ht
              · omega
              · exact hparts a (htotal.mem_iff.mpr (by simp [ht]))
            have hlength := htotal.length_eq
            simp only [List.length_cons] at hlength
            have hle := ih (((x + y) :: z :: zs).length) (by simp; omega)
              ((x + y) :: z :: zs) hnext (by simp) rfl
            rw [hsum, bundleScore_perm htotal]
            exact hle.1.trans_lt (one_cut_merge (by omega) hy hfactor hz zs)
        have hstrict : bundleScore 1 (oneCutParts parts.sum) < bundleScore 1 parts := by
          by_cases hx3 : 3 ≤ x
          · rcases hr : rest with _ | ⟨y, ys⟩
            · simp [hr] at hrest
            · have hy := hrpos y (by simp [hr])
              apply improve (List.Perm.of_eq hr)
              exact le_trans (by decide : 8 ≤ 4 * 2) (Nat.mul_le_mul (by omega) (by omega))
          · by_cases hother : ∃ y ∈ rest, 2 ≤ y
            · obtain ⟨y, hy, hy2⟩ := hother
              apply improve (List.perm_cons_erase hy)
              exact le_trans (by decide : 8 ≤ 3 * 3) (Nat.mul_le_mul (by omega) (by omega))
            · have hu : ∀ y ∈ rest, y = 1 := fun y hy => by
                have := hrpos y hy
                have hn : ¬ 2 ≤ y := fun h => hother ⟨y, hy, h⟩
                omega
              have hr := List.eq_replicate_length.mpr hu
              have hxEq : x = 2 := by omega
              have hsum : parts.sum = rest.length + 2 := by
                have he := hperm.sum_eq
                rw [hr, hxEq] at he
                simpa [Nat.add_comm] using he
              have hgap : bundleScore 1 (List.replicate parts.sum 1) <
                  bundleScore 1 parts := by
                rw [unit_bundle_score, hsum, bundleScore_perm hperm, hxEq]
                conv_rhs => rw [hr]
                norm_num [bundleScore, triangular, pow_add, List.map_replicate, List.prod_replicate]
                linarith
              exact candidates.1.1.trans_lt hgap
        exact ⟨hstrict.le, fun he => (hstrict.ne' he).elim⟩

private theorem three_halves_mass_le_triangular {p : ℕ} (hp : 2 ≤ p) :
    3 * (p : ℚ) / 2 ≤ triangular p := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℚ) ≤ p := Nat.cast_nonneg _
  dsimp [triangular]
  nlinarith only [mul_nonneg hp0 (sub_nonneg.mpr hp')]

private theorem penalty_bounds (p : ℕ) : 0 ≤ penalty p ∧ penalty p ≤ 1 := by
  unfold penalty
  split <;> norm_num

private theorem merge_branches {u v p q : ℕ} {R : ℚ}
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hR : 3 ≤ R) (hRp : triangular p ≤ R - 1) (hRq : triangular q ≤ R - 1) :
    R * armRooted (u + v) (p + q) + armAvoiding (u + v) (p + q) <
      R * armRooted u p * armRooted v q + armAvoiding u p + armAvoiding v q := by
  have hu' : (1 : ℚ) ≤ u := by exact_mod_cast hu
  have hv' : (1 : ℚ) ≤ v := by exact_mod_cast hv
  have hp' : (1 : ℚ) ≤ p := by exact_mod_cast hp
  have hq' : (1 : ℚ) ≤ q := by exact_mod_cast hq
  have hu0 : (0 : ℚ) ≤ u := by positivity
  have hv0 : (0 : ℚ) ≤ v := by positivity
  have hp0 : (0 : ℚ) ≤ p := by positivity
  have hq0 : (0 : ℚ) ≤ q := by positivity
  have hR0 : 0 ≤ R := by linarith
  have hR1 : 0 ≤ R - 1 := by linarith
  have hpx := mass_le_triangular p
  have hqy := mass_le_triangular q
  let x := triangular (p : ℚ)
  let y := triangular (q : ℚ)
  change (p : ℚ) ≤ x at hpx
  change (q : ℚ) ≤ y at hqy
  change x ≤ R - 1 at hRp
  change y ≤ R - 1 at hRq
  have hx0 : 0 ≤ x := hp0.trans hpx
  have hy0 : 0 ≤ y := hq0.trans hqy
  have hpq : (p : ℚ) * q ≤ x * y := mul_le_mul hpx hqy hq0 hx0
  have huPay : 0 ≤ (u : ℚ) * ((R - 1) * y - (p : ℚ) * q) :=
    mul_nonneg hu0 (sub_nonneg.mpr (hpq.trans (mul_le_mul_of_nonneg_right hRp hy0)))
  have hvPay : 0 ≤ (v : ℚ) * ((R - 1) * x - (p : ℚ) * q) := by
    apply mul_nonneg hv0
    rw [mul_comm (R - 1) x]
    exact sub_nonneg.mpr (hpq.trans (mul_le_mul_of_nonneg_left hRq hx0))
  have huv : (1 : ℚ) ≤ (u : ℚ) * v := by
    simpa using mul_le_mul hu' hv' (show (0 : ℚ) ≤ 1 by norm_num) hu0
  have hUV : 2 ≤ (R - 1) * ((u : ℚ) * v) := by
    have h := mul_le_mul_of_nonneg_left huv hR1
    linarith
  have hdiff :
      (R * armRooted u p * armRooted v q + armAvoiding u p + armAvoiding v q) -
        (R * armRooted (u + v) (p + q) + armAvoiding (u + v) (p + q)) =
      (R - 1) * ((u : ℚ) * v) +
        u * ((R - 1) * y - (p : ℚ) * q) + v * ((R - 1) * x - (p : ℚ) * q) +
        R * (x * y) - (1 + R) * ((p : ℚ) * q) -
        penalty p - penalty q + penalty (p + q) := by
    dsimp [armRooted, armAvoiding, x, y, triangular]
    push_cast
    ring
  apply sub_pos.mp
  rw [hdiff]
  by_cases hsmall : p = 1 ∧ q = 1
  · obtain ⟨rfl, rfl⟩ := hsmall
    norm_num [x, y, triangular, penalty] at *
    linarith only [hUV, huPay, hvPay]
  · have hxy : 3 * ((p : ℚ) * q) / 2 ≤ x * y := by
      by_cases hp2 : 2 ≤ p
      · have h := mul_le_mul (three_halves_mass_le_triangular hp2) hqy hq0 hx0
        linarith only [h]
      · have hq2 : 2 ≤ q := by omega
        have h := mul_le_mul hpx (three_halves_mass_le_triangular hq2)
          (by linarith only [hq0]) hx0
        linarith only [h]
    have hRest : 0 < R * (x * y) - (1 + R) * ((p : ℚ) * q) := by
      have h₁ := mul_le_mul_of_nonneg_left hxy hR0
      have h₂ := mul_pos (show 0 < R / 2 - 1 by linarith)
        (show 0 < (p : ℚ) * q by positivity)
      linarith only [h₁, h₂]
    linarith only [hUV, huPay, hvPay, hRest, (penalty_bounds p).2,
      (penalty_bounds q).2, (penalty_bounds (p + q)).1]

private theorem move_internal_gadget {l p d : ℕ} {R : ℚ}
    (hl : 1 ≤ l) (hp : 1 ≤ p) (hd : 1 ≤ d)
    (hR : 3 ≤ R) (hRp : triangular p ≤ R - 1) :
    R * armRooted l (p + d) + armAvoiding l (p + d) <
      R * armRooted l p * armRooted 0 d + armAvoiding l p + armAvoiding 0 d := by
  have hl' : (1 : ℚ) ≤ l := by exact_mod_cast hl
  have hd' : (1 : ℚ) ≤ d := by exact_mod_cast hd
  have hl0 : (0 : ℚ) ≤ l := by positivity
  have hd0 : (0 : ℚ) ≤ d := by positivity
  have hR0 : 0 ≤ R := by linarith
  let x := triangular (p : ℚ)
  let a : ℚ := (p : ℚ) + 1
  let A : ℚ := R * ((l : ℚ) + x) - l
  let B : ℚ := (R - a) * ((l : ℚ) + 1) + R * (x - a) + 1
  have hx : 1 ≤ x := (by exact_mod_cast hp : (1 : ℚ) ≤ p).trans (mass_le_triangular p)
  have hA : 5 ≤ A := by
    have h₁ := mul_nonneg (show 0 ≤ R - 1 by linarith) (sub_nonneg.mpr hl')
    have h₂ := mul_le_mul hR hx (by norm_num : (0 : ℚ) ≤ 1) hR0
    dsimp [A]
    linarith only [h₁, h₂, hR]
  have hBlarge (hp2 : 2 ≤ p) : 3 ≤ B := by
    have hp2' : (2 : ℚ) ≤ p := by exact_mod_cast hp2
    have hxlarge : a ≤ x := by
      have h := three_halves_mass_le_triangular hp2
      change _ ≤ x at h
      dsimp [a]
      linarith only [h, hp2']
    change x ≤ R - 1 at hRp
    have h₁ := mul_le_mul (show 1 ≤ R - a by linarith) (show 2 ≤ (l : ℚ) + 1 by linarith)
      (by norm_num : (0 : ℚ) ≤ 2) (by linarith : 0 ≤ R - a)
    have h₂ := mul_nonneg hR0 (sub_nonneg.mpr hxlarge)
    dsimp [B]
    linarith only [h₁, h₂]
  have hB : 0 ≤ B := by
    by_cases hp1 : p = 1
    · have h := mul_le_mul (show 1 ≤ R - 2 by linarith) hl'
        (by norm_num : (0 : ℚ) ≤ 1) (by linarith : 0 ≤ R - 2)
      simp only [B, a, x, hp1, Nat.cast_one]
      norm_num [triangular]
      linarith only [h]
    · have h := hBlarge (by omega)
      linarith
  have hdiff :
      (R * armRooted l p * armRooted 0 d + armAvoiding l p + armAvoiding 0 d) -
        (R * armRooted l (p + d) + armAvoiding l (p + d)) =
      triangular ((d : ℚ) - 1) * A + d * B - penalty p - penalty d + penalty (p + d) := by
    dsimp [A, B, a, x, armRooted, armAvoiding, triangular]
    push_cast
    ring
  apply sub_pos.mp
  rw [hdiff]
  by_cases hd1 : d = 1
  · by_cases hp1 : p = 1
    · subst d
      subst p
      norm_num [triangular, penalty]
      linarith only [hB]
    · have h := hBlarge (by omega)
      subst d
      norm_num [triangular, show penalty 1 = 0 by decide] at ⊢
      linarith only [h, (penalty_bounds p).2, (penalty_bounds (p + 1)).1]
  · have hd2 : 2 ≤ d := by omega
    have hd2' : (2 : ℚ) ≤ d := by exact_mod_cast hd2
    have hchoose : 1 ≤ triangular ((d : ℚ) - 1) := by
      have h := mul_le_mul (show 1 ≤ (d : ℚ) - 1 by linarith) hd2'
        (by norm_num : (0 : ℚ) ≤ 2) (by linarith : 0 ≤ (d : ℚ) - 1)
      dsimp [triangular]
      linarith only [h]
    have h₁ := mul_le_mul hchoose hA (by norm_num : (0 : ℚ) ≤ 5)
      (show 0 ≤ triangular ((d : ℚ) - 1) by linarith)
    have h₂ := mul_nonneg hd0 hB
    linarith only [h₁, h₂, (penalty_bounds p).2, (penalty_bounds d).2,
      (penalty_bounds (p + d)).1]

private abbrev Arm := ℕ × ℕ

private def armLength (a : Arm) : ℚ := a.1
private def armMass (a : Arm) : ℚ := a.2
private def armTriangle (a : Arm) : ℚ := triangular (armMass a)
private def armExcess (a : Arm) : ℚ := armTriangle a + armLength a

private def total (f : Arm → ℚ) : List Arm → ℚ
  | [] => 0
  | a :: rest => f a + total f rest

private def pairs (f : Arm → ℚ) : List Arm → ℚ
  | [] => 0
  | a :: rest => f a * total f rest + pairs f rest

private def subsets (f : Arm → ℚ) : List Arm → ℚ
  | [] => 1
  | a :: rest => (1 + f a) * subsets f rest

private def higher (f : Arm → ℚ) (arms : List Arm) : ℚ :=
  subsets f arms - 1 - total f arms - pairs f arms

private theorem total_mono {f g : Arm → ℚ} {arms : List Arm}
    (h : ∀ a ∈ arms, f a ≤ g a) : total f arms ≤ total g arms := by
  induction arms with
  | nil => rfl
  | cons a rest ih =>
    exact add_le_add (h a List.mem_cons_self) (ih fun b hb => h b (List.mem_cons_of_mem a hb))

private theorem total_zero (arms : List Arm) : total (fun _ => 0) arms = 0 := by
  induction arms <;> simp_all [total]

private theorem total_nonneg {f : Arm → ℚ} {arms : List Arm}
    (h : ∀ a ∈ arms, 0 ≤ f a) : 0 ≤ total f arms := by
  simpa only [total_zero] using total_mono h

private theorem total_add (f g : Arm → ℚ) (arms : List Arm) :
    total (fun a => f a + g a) arms = total f arms + total g arms := by
  induction arms with
  | nil => simp [total]
  | cons a rest ih => simp only [total, ih]; ring

private theorem pairs_mono {f g : Arm → ℚ} {arms : List Arm}
    (hf : ∀ a ∈ arms, 0 ≤ f a) (h : ∀ a ∈ arms, f a ≤ g a) :
    pairs f arms ≤ pairs g arms := by
  induction arms with
  | nil => rfl
  | cons a rest ih =>
    apply add_le_add _ (ih (fun b hb => hf b (List.mem_cons_of_mem a hb))
      (fun b hb => h b (List.mem_cons_of_mem a hb)))
    exact mul_le_mul (h a List.mem_cons_self)
      (total_mono fun b hb => h b (List.mem_cons_of_mem a hb))
      (total_nonneg fun b hb => hf b (List.mem_cons_of_mem a hb))
      ((hf a List.mem_cons_self).trans (h a List.mem_cons_self))

private theorem pairs_nonneg {f : Arm → ℚ} {arms : List Arm}
    (h : ∀ a ∈ arms, 0 ≤ f a) : 0 ≤ pairs f arms := by
  induction arms with
  | nil => rfl
  | cons a rest ih =>
    exact add_nonneg (mul_nonneg (h a List.mem_cons_self)
      (total_nonneg fun b hb => h b (List.mem_cons_of_mem a hb)))
      (ih fun b hb => h b (List.mem_cons_of_mem a hb))

private theorem higher_nonneg {f : Arm → ℚ} {arms : List Arm}
    (hf : ∀ a ∈ arms, 0 ≤ f a) : 0 ≤ higher f arms := by
  induction arms with
  | nil => norm_num [higher, subsets, total, pairs]
  | cons a rest ih =>
    have htail : ∀ b ∈ rest, 0 ≤ f b := fun b hb => hf b (List.mem_cons_of_mem a hb)
    have hp := pairs_nonneg htail
    have hh := ih htail
    have h : higher f (a :: rest) =
        higher f rest + f a * (subsets f rest - 1 - total f rest) := by
      simp only [higher, subsets, total, pairs]
      ring
    rw [h]
    exact add_nonneg hh (mul_nonneg (hf a List.mem_cons_self) (by
      dsimp [higher] at hh
      linarith only [hh, hp]))

private theorem triangular_total_mass (t : ℚ) (arms : List Arm) :
    triangular (t + total armMass arms) =
      triangular t + total armTriangle arms + t * total armMass arms + pairs armMass arms := by
  induction arms generalizing t with
  | nil => simp [total, pairs]
  | cons a rest ih =>
    rw [total, ← add_assoc, ih]
    simp only [total, pairs, armTriangle, triangular]
    ring

private def totalMass (arms : List Arm) : ℕ := (arms.map Prod.snd).sum

private theorem totalMass_cast (arms : List Arm) : (totalMass arms : ℚ) = total armMass arms := by
  induction arms with
  | nil => rfl
  | cons a rest ih =>
    simp only [totalMass, List.map_cons, List.sum_cons, Nat.cast_add] at ih ⊢
    rw [ih]
    rfl

private def blockLower (m t : ℕ) (R Q : ℚ) (arms : List Arm) : ℚ :=
  let X := triangular ((t : ℚ) + m)
  let A₀ := R + (R + 1) * X
  let A₁ := 1 + X + (R - 1) * Q
  let A₂ := Q + R - 1
  total (fun a => armAvoiding a.1 a.2) arms + A₀ + A₁ * total armExcess arms +
    A₂ * pairs armExcess arms + R * higher armExcess arms

private def blockReplacement (m t : ℕ) (R : ℚ) (arms : List Arm) : ℚ :=
  let D := (m : ℚ) + total armLength arms
  let P := triangular ((t : ℚ) + total armMass arms)
  triangular D + R * (D + 1) + (D + 1 + R) * P - penalty (t + totalMass arms)

private def blockDifference (m t : ℕ) (R Q : ℚ) (arms : List Arm) : ℚ :=
  blockLower m t R Q arms - blockReplacement m t R arms

private theorem block_mass_step {m t p : ℕ} {R Q : ℚ} {arms : List Arm}
    (hm : 1 ≤ m) (hmt : 2 ≤ m + t) (hQ : (m : ℚ) + t ≤ Q) (hR : 2 ≤ R)
    (hp : 1 ≤ p) (harms : ∀ a ∈ arms, a.1 = 0) :
    blockDifference m t R Q ((0, p) :: arms) ≤ blockDifference m t R Q ((0, p + 1) :: arms) := by
  have hm' : (1 : ℚ) ≤ m := by exact_mod_cast hm
  have hp' : (1 : ℚ) ≤ p := by exact_mod_cast hp
  have ht : (0 : ℚ) ≤ t := by positivity
  let X := triangular ((t : ℚ) + m)
  let A₂ := Q + R - 1
  let C := (m : ℚ) + 1 + R
  let B := X - m + (R - 1) * (Q - 1)
  let a : ℚ := (p : ℚ) + 1
  have hC : 0 ≤ C := by dsimp [C]; linarith
  have hA₂ : 0 ≤ A₂ := by dsimp [A₂]; linarith
  have ha : 2 ≤ a := by dsimp [a]; linarith
  have hlength : total armLength arms = 0 := by
    have h : ∀ b ∈ arms, armLength b = 0 := by
      intro b hb
      simp [armLength, harms b hb]
    exact le_antisymm (by simpa only [total_zero] using total_mono (fun b hb => (h b hb).le))
      (total_nonneg fun b hb => (h b hb).ge)
  have hmass : 0 ≤ total armMass arms := total_nonneg fun _ _ => Nat.cast_nonneg _
  have htri : total armMass arms ≤ total armExcess arms :=
    total_mono fun b _ =>
      (mass_le_triangular b.2).trans (le_add_of_nonneg_right (Nat.cast_nonneg b.1))
  have hmassPay : C * total armMass arms ≤ (a * A₂) * total armExcess arms := by
    have h₁ := mul_le_mul_of_nonneg_right ha hA₂
    have h₂ : C ≤ a * A₂ := by dsimp [C, A₂] at *; linarith only [h₁, hm', ht, hQ, hR]
    exact mul_le_mul h₂ htri hmass (hC.trans h₂)
  have hE : 0 ≤ subsets armExcess arms - 1 - total armExcess arms := by
    have hnonneg : ∀ b ∈ arms, 0 ≤ armExcess b := fun b _ =>
      (Nat.cast_nonneg b.2).trans ((mass_le_triangular b.2).trans
        (le_add_of_nonneg_right (Nat.cast_nonneg b.1)))
    have h₁ := pairs_nonneg hnonneg
    have h₂ := higher_nonneg hnonneg
    dsimp [higher] at h₂
    linarith only [h₁, h₂]
  have hhighPay : 0 ≤ R * a * (subsets armExcess arms - 1 - total armExcess arms) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) hE
  have hmargin : 2 ≤ 2 * (X - m) - ((m : ℚ) + 1) * t := by
    have h₁ := mul_nonneg (show 0 ≤ (m : ℚ) - 1 by linarith) ht
    have h₂ : 0 ≤ triangular (t : ℚ) := (Nat.cast_nonneg t).trans (mass_le_triangular t)
    have h₃ : 2 ≤ (m : ℚ) * ((m : ℚ) - 1) + 2 * triangular (t : ℚ) := by
      by_cases hm2 : 2 ≤ m
      · have hm2' : (2 : ℚ) ≤ m := by exact_mod_cast hm2
        have h := mul_le_mul hm2' (show 1 ≤ (m : ℚ) - 1 by linarith)
          (by norm_num : (0 : ℚ) ≤ 1) (by linarith : 0 ≤ (m : ℚ))
        linarith only [h, h₂]
      · have ht1 : 1 ≤ t := by omega
        have ht1' : (1 : ℚ) ≤ t := by exact_mod_cast ht1
        have h := mass_le_triangular t
        have hm0 := mul_nonneg (Nat.cast_nonneg (α := ℚ) m)
          (show 0 ≤ (m : ℚ) - 1 by linarith)
        linarith only [h, ht1', hm0]
    dsimp [X, triangular] at *
    linarith only [h₁, h₃]
  have houtside : R * (t : ℚ) ≤ 2 * (R - 1) * (Q - 1) := by
    apply mul_le_mul _ _ ht (by linarith)
    · linarith
    · linarith
  have hB : 2 ≤ 2 * B - C * t := by
    dsimp [B, C]
    linarith only [hmargin, houtside]
  have hhead : 2 ≤ a * B - C * t := by
    have hb0 : 0 ≤ B := by linarith only [hB, mul_nonneg hC ht]
    have h := mul_le_mul_of_nonneg_right ha hb0
    linarith only [h, hB]
  have hdiff :
      blockDifference m t R Q ((0, p + 1) :: arms) -
        blockDifference m t R Q ((0, p) :: arms) =
      a * B - C * t + (a * A₂ * total armExcess arms - C * total armMass arms) +
        R * a * (subsets armExcess arms - 1 - total armExcess arms) +
        penalty p - penalty (p + 1) +
        penalty (t + totalMass ((0, p + 1) :: arms)) -
        penalty (t + totalMass ((0, p) :: arms)) := by
    simp only [blockDifference, blockLower, blockReplacement, higher, pairs, subsets, total,
      armExcess, armTriangle, armLength, armMass, armAvoiding,
      Nat.cast_zero, Nat.cast_add, Nat.cast_one, hlength]
    dsimp [a, B, C, A₂, X, triangular]
    ring
  apply sub_nonneg.mp
  rw [hdiff]
  linarith only [hhead, hmassPay, hhighPay, (penalty_bounds p).1,
    (penalty_bounds (p + 1)).2, (penalty_bounds (t + totalMass ((0, p + 1) :: arms))).1,
    (penalty_bounds (t + totalMass ((0, p) :: arms))).2]

private theorem block_length_step {m t l p : ℕ} {R Q : ℚ} {arms : List Arm}
    (hm : 1 ≤ m) (hQ : (m : ℚ) + t ≤ Q) (hR : 2 ≤ R) (hRp : triangular p ≤ R - 1) :
    blockDifference m t R Q ((l, p) :: arms) ≤ blockDifference m t R Q ((l + 1, p) :: arms) := by
  have hm' : (1 : ℚ) ≤ m := by exact_mod_cast hm
  have ht : (0 : ℚ) ≤ t := by positivity
  have hp : (0 : ℚ) ≤ p := by positivity
  let X := triangular ((t : ℚ) + m)
  let A₂ := Q + R - 1
  have hconst : 0 ≤ X - m - triangular (t : ℚ) := by
    have h₁ := mass_le_triangular m
    have h₂ := mul_nonneg ht (Nat.cast_nonneg (α := ℚ) m)
    dsimp [X, triangular] at *
    linarith only [h₁, h₂]
  have hlocal : (t : ℚ) * p ≤ (R - 1) * (Q - 1) := by
    rw [mul_comm (t : ℚ) (p : ℚ)]
    exact mul_le_mul ((mass_le_triangular p).trans hRp) (by linarith) ht (by linarith)
  have hA₂ : 0 ≤ A₂ - 1 := by dsimp [A₂]; linarith
  have hmass : 0 ≤ total armMass arms := total_nonneg fun _ _ => Nat.cast_nonneg _
  have htriangle : total armMass arms ≤ total armTriangle arms :=
    total_mono fun a _ => mass_le_triangular a.2
  have hcross : ((t : ℚ) + p) * total armMass arms ≤ (A₂ - 1) * total armTriangle arms := by
    have h := (mass_le_triangular p).trans hRp
    apply mul_le_mul _ htriangle hmass hA₂
    dsimp [A₂]
    linarith only [hm', hQ, h]
  have hlengthPay : 0 ≤ (A₂ - 1) * total armLength arms :=
    mul_nonneg hA₂ (total_nonneg fun _ _ => Nat.cast_nonneg _)
  have hexcess : ∀ a ∈ arms, armMass a ≤ armExcess a := fun a _ =>
    (mass_le_triangular a.2).trans (le_add_of_nonneg_right (Nat.cast_nonneg a.1))
  have hpair : pairs armMass arms ≤ R * (subsets armExcess arms - 1 - total armExcess arms) := by
    have hnonneg : ∀ a ∈ arms, 0 ≤ armMass a := fun _ _ => Nat.cast_nonneg _
    have h₁ := pairs_nonneg hnonneg
    have h₂ := pairs_mono hnonneg hexcess
    have h₃ := higher_nonneg fun a ha => (hnonneg a ha).trans (hexcess a ha)
    dsimp [higher] at h₃
    have hle : pairs armMass arms ≤ subsets armExcess arms - 1 - total armExcess arms := by
      linarith only [h₂, h₃]
    have h := mul_le_mul (show (1 : ℚ) ≤ R by linarith) hle h₁ (by linarith)
    simpa only [one_mul] using h
  have hnew :=
    triangular_total_mass ((t : ℚ) + p) arms
  have htriangleHead :
      triangular ((t : ℚ) + p) = triangular (t : ℚ) + triangular (p : ℚ) + (t : ℚ) * p := by
    unfold triangular
    ring
  rw [htriangleHead] at hnew
  have hdiff :
      blockDifference m t R Q ((l + 1, p) :: arms) -
        blockDifference m t R Q ((l, p) :: arms) =
      X - m - triangular (t : ℚ) + ((R - 1) * (Q - 1) - (t : ℚ) * p) +
        ((A₂ - 1) * total armTriangle arms - ((t : ℚ) + p) * total armMass arms) +
        (A₂ - 1) * total armLength arms +
        (R * (subsets armExcess arms - 1 - total armExcess arms) - pairs armMass arms) := by
    have hpen : totalMass ((l + 1, p) :: arms) = totalMass ((l, p) :: arms) := rfl
    simp only [blockDifference, blockLower, blockReplacement, higher, pairs, subsets, total,
      armExcess, armTriangle, armLength, armMass, armAvoiding,
      Nat.cast_add, Nat.cast_one, hpen]
    rw [← add_assoc (t : ℚ) (p : ℚ), hnew, show
      total armExcess arms = total armTriangle arms + total armLength arms from total_add _ _ _]
    dsimp [X, A₂, triangular]
    ring
  apply sub_nonneg.mp
  rw [hdiff]
  linarith only [hconst, hlocal, hcross, hlengthPay, hpair]

private theorem total_perm (f : Arm → ℚ) {xs ys : List Arm} (h : xs.Perm ys) :
    total f xs = total f ys := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [total, ih]
  | swap => simp only [total]; ring
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem pairs_perm (f : Arm → ℚ) {xs ys : List Arm} (h : xs.Perm ys) :
    pairs f xs = pairs f ys := by
  induction h with
  | nil => rfl
  | cons a h ih => simp only [pairs, total_perm f h, ih]
  | swap => simp only [pairs, total]; ring
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem subsets_perm (f : Arm → ℚ) {xs ys : List Arm} (h : xs.Perm ys) :
    subsets f xs = subsets f ys := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [subsets, ih]
  | swap => simp only [subsets]; ring
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem blockDifference_perm (m t : ℕ) (R Q : ℚ) {xs ys : List Arm}
    (h : xs.Perm ys) : blockDifference m t R Q xs = blockDifference m t R Q ys := by
  have hmass : totalMass xs = totalMass ys := by
    apply Nat.cast_injective (R := ℚ)
    simpa only [totalMass_cast] using total_perm armMass h
  simp only [blockDifference, blockLower, blockReplacement, higher, total_perm _ h,
    pairs_perm _ h, subsets_perm _ h, hmass]

/-- Replace the entries in order, moving the current entry to the head to
apply the one-arm estimate. The front records the replacements already made. -/
private theorem replace_arms {α : Type*} (score : List Arm → ℚ)
    (hperm : ∀ {xs ys}, List.Perm xs ys → score xs = score ys)
    (valid : Arm → Prop) (f g : α → Arm) (xs : List α) (front : List Arm)
    (hprefix : ∀ a ∈ front, valid a)
    (hvalid : ∀ i ∈ xs, valid (f i) ∧ valid (g i))
    (hhead : ∀ i ∈ xs, ∀ tail, (∀ a ∈ tail, valid a) →
      score (f i :: tail) ≤ score (g i :: tail)) :
    score (front ++ xs.map f) ≤ score (front ++ xs.map g) := by
  induction xs generalizing front with
  | nil => rfl
  | cons i xs ih =>
    have htail : ∀ a ∈ front ++ xs.map f, valid a := by
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact hprefix a ha
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
        exact (hvalid j (List.mem_cons_of_mem i hj)).1
    simp only [List.map_cons]
    calc
      score (front ++ f i :: xs.map f) = score (f i :: (front ++ xs.map f)) :=
        hperm List.perm_middle
      _ ≤ score (g i :: (front ++ xs.map f)) := hhead i List.mem_cons_self _ htail
      _ = score ((front ++ [g i]) ++ xs.map f) := by
        rw [List.append_assoc]
        exact hperm List.perm_middle.symm
      _ ≤ score ((front ++ [g i]) ++ xs.map g) := by
        apply ih
        · intro a ha
          rcases List.mem_append.mp ha with ha | ha
          · exact hprefix a ha
          · obtain rfl := List.mem_singleton.mp ha
            exact (hvalid i List.mem_cons_self).2
        · exact fun j hj => hvalid j (List.mem_cons_of_mem i hj)
        · exact fun j hj => hhead j (List.mem_cons_of_mem i hj)
      _ = score (front ++ g i :: xs.map g) := by rw [List.append_assoc]; rfl

private theorem block_base {m t : ℕ} {R Q : ℚ}
    (hm : 1 ≤ m) (hmt : 2 ≤ m + t) (hQ : (m : ℚ) + t ≤ Q) (hR : 2 ≤ R) :
    0 < blockDifference m t R Q (List.replicate m (0, 1)) := by
  have hone (n : ℕ) (f : Arm → ℚ) :
      total f (List.replicate n (0, 1)) = (n : ℚ) * f (0, 1) := by
    induction n with
    | zero => simp [total]
    | succ n ih => simp only [List.replicate_succ, total, ih, Nat.cast_succ]; ring
  have hpair (n : ℕ) : pairs armExcess (List.replicate n (0, 1)) = triangular ((n : ℚ) - 1) := by
    induction n with
    | zero => norm_num [pairs, triangular]
    | succ n ih =>
      simp only [List.replicate_succ, pairs, ih, hone, Nat.cast_succ]
      norm_num [armExcess, armTriangle, armMass, armLength, triangular]
      ring
  have hn : (1 : ℚ) ≤ m := by exact_mod_cast hm
  have hmt' : (2 : ℚ) ≤ (m : ℚ) + t := by exact_mod_cast hmt
  have hh : 0 ≤ higher armExcess (List.replicate m (0, 1)) :=
    higher_nonneg fun a _ => (Nat.cast_nonneg a.2).trans
      ((mass_le_triangular a.2).trans (le_add_of_nonneg_right (Nat.cast_nonneg a.1)))
  have hterm : 0 < (m : ℚ) * ((R - 1) * (Q - 1)) :=
    mul_pos (by linarith) (mul_pos (by linarith) (by linarith))
  have hpairTerm : 0 ≤ (Q + R - 2) * triangular ((m : ℚ) - 1) := by
    apply mul_nonneg (by linarith)
    unfold triangular
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
  have hhighTerm : 0 ≤ R * higher armExcess (List.replicate m (0, 1)) :=
    mul_nonneg (by linarith) hh
  have hdiff :
      blockDifference m t R Q (List.replicate m (0, 1)) =
      (m : ℚ) * ((R - 1) * (Q - 1)) + (Q + R - 2) * triangular ((m : ℚ) - 1) +
        R * higher armExcess (List.replicate m (0, 1)) +
        penalty (t + totalMass (List.replicate m (0, 1))) := by
    simp only [blockDifference, blockLower, blockReplacement, hpair, hone]
    norm_num [armAvoiding, armLength, armMass, armExcess, armTriangle, triangular, penalty]
    ring
  rw [hdiff]
  linarith only [hterm, hpairTerm, hhighTerm,
    (penalty_bounds (t + totalMass (List.replicate m (0, 1)))).1]

private theorem block_comparison {t : ℕ} {R Q : ℚ} (arms : List Arm)
    (hm : 1 ≤ arms.length) (hmt : 2 ≤ arms.length + t)
    (hQ : (arms.length : ℚ) + t ≤ Q) (hR : 2 ≤ R)
    (hchild : ∀ a ∈ arms, 1 ≤ a.2 ∧ triangular (a.2 : ℚ) ≤ R - 1) :
    blockReplacement arms.length t R arms < blockLower arms.length t R Q arms := by
  let m := arms.length
  let score := blockDifference m t R Q
  let base : Arm → Arm := fun _ => (0, 1)
  let zeroLength : Arm → Arm := fun a => (0, a.2)
  have hperm : ∀ {xs ys}, List.Perm xs ys → score xs = score ys :=
    fun h => blockDifference_perm m t R Q h
  have h₀ : 0 < score (arms.map base) := by
    have hmap : arms.map base = List.replicate m (0, 1) := by
      dsimp [base, m]
      induction arms <;> simp_all [List.replicate_succ]
    rw [hmap]
    exact block_base hm hmt hQ hR
  have h₁ : score (arms.map base) ≤ score (arms.map zeroLength) := by
    simpa only [List.nil_append] using
      replace_arms score hperm (fun a => a.1 = 0) base zeroLength arms []
        (by simp) (fun _ _ => ⟨rfl, rfl⟩) (by
          intro i hi tail ht
          have hp := (hchild i hi).1
          change score ((0, 1) :: tail) ≤ score ((0, i.2) :: tail)
          generalize i.2 = p at hp ⊢
          clear hi i
          induction p, hp using Nat.le_induction with
          | base => rfl
          | succ p hp ih =>
            exact ih.trans (block_mass_step hm hmt hQ hR hp ht))
  have h₂ : score (arms.map zeroLength) ≤ score arms := by
    have h : score ([] ++ arms.map zeroLength) ≤ score ([] ++ arms.map id) :=
      replace_arms score hperm (fun _ => True) zeroLength id arms []
        (by simp) (fun _ _ => ⟨trivial, trivial⟩) (by
          intro i hi tail _
          have hp := (hchild i hi).2
          obtain ⟨l, p⟩ := i
          change score ((0, p) :: tail) ≤ score ((l, p) :: tail)
          clear hi
          change triangular (p : ℚ) ≤ R - 1 at hp
          induction l with
          | zero => rfl
          | succ l ih =>
            exact ih.trans (block_length_step hm hQ hR hp))
    simpa only [List.nil_append, List.map_id] using h
  exact sub_pos.mp ((h₀.trans_le h₁).trans_le h₂)

/-- The paper's two-mark lower bound for a block of order `n + 1`. -/
private def twoMarkBound (n : ℕ) : ℕ := 1 + n * n / 4

private theorem le_twoMarkBound (n : ℕ) : n ≤ twoMarkBound n := by
  obtain _ | _ | n := n
  · decide
  · decide
  · have h : (n + 1) * 4 ≤ (n + 2) * (n + 2) := by nlinarith
    have hdiv := (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr h
    change n + 2 ≤ twoMarkBound (n + 2)
    unfold twoMarkBound
    omega

private structure HasArmCounts {V : Type*} (G : SimpleGraph V) (r : V) (l p : ℕ) : Prop where
  rooted : (rootedCount G r : ℚ) = armRooted l p
  avoiding : (connectedSetsCard G (fun S => r ∉ S) : ℚ) = armAvoiding l p

/-- At a cut with two attached pieces, the second piece is either a branch
or a gadget already at the cut. The remainder of the graph is shared. -/
private theorem cut_replacement_count
    {W A B C Y X X' : Type*} [Finite Y] [Finite X] [Finite X']
    (outside : SimpleGraph W) (first : SimpleGraph A) (second : SimpleGraph B)
    (replacement : SimpleGraph C)
    (inner : OnePoint W A Y) (old : OnePoint Y B X) (new : OnePoint W C X')
    (hOld : old.a = inner.left inner.a) (hNew : new.a = inner.a)
    {u v p q : ℕ} (hu : 1 ≤ u) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hfirst : HasArmCounts first inner.b u p) (hsecond : HasArmCounts second old.b v q)
    (hreplacement : HasArmCounts replacement new.b (u + v) (p + q))
    (hR : 3 ≤ (rootedCount outside inner.a : ℚ))
    (hRp : triangular (p : ℚ) ≤ (rootedCount outside inner.a : ℚ) - 1)
    (hRq : v ≠ 0 → triangular (q : ℚ) ≤ (rootedCount outside inner.a : ℚ) - 1) :
    connectedSetCount (new.graph outside replacement) <
      connectedSetCount (old.graph (inner.graph outside first) second) := by
  let R : ℚ := rootedCount outside inner.a
  have hwithRoot := inner.rootedCount_root outside first
  have hwithoutRoot :
      connectedSetsCard (inner.graph outside first) (fun S => old.a ∉ S) =
        connectedSetsCard outside (fun S => inner.a ∉ S) +
          connectedSetsCard first (fun S => inner.b ∉ S) := by
    have hsplit := connectedSetsCard_partition (inner.graph outside first) (fun _ => True)
      (fun S => inner.left inner.a ∈ S)
    rw [← connectedSetCount_eq, inner.connectedSetCount_graph outside first] at hsplit
    have h₁ : connectedSetsCard (inner.graph outside first)
        (fun S => True ∧ inner.left inner.a ∈ S) =
          rootedCount (inner.graph outside first) (inner.left inner.a) :=
      connectedSetsCard_congr (fun _ => by simp)
    have h₂ : connectedSetsCard (inner.graph outside first)
        (fun S => True ∧ inner.left inner.a ∉ S) =
          connectedSetsCard (inner.graph outside first) (fun S => old.a ∉ S) :=
      connectedSetsCard_congr (fun _ => by rw [hOld, true_and])
    rw [h₁, h₂, hwithRoot] at hsplit
    omega
  have hOldCount := old.connectedSetCount_graph (inner.graph outside first) second
  rw [hwithoutRoot, hOld, hwithRoot] at hOldCount
  rw [hOldCount, new.connectedSetCount_graph outside replacement, hNew]
  apply (Nat.cast_lt (α := ℚ)).mp
  push_cast
  rw [hfirst.rooted, hfirst.avoiding, hsecond.rooted, hsecond.avoiding,
    hreplacement.rooted, hreplacement.avoiding]
  change R * armRooted (u + v) (p + q) + _ + armAvoiding (u + v) (p + q) <
    R * armRooted u p * armRooted v q + (_ + armAvoiding u p) + armAvoiding v q
  by_cases hv : v = 0
  · subst v
    simp only [Nat.add_zero]
    have h := move_internal_gadget hu hp hq hR hRp
    linarith only [h]
  · have h := merge_branches hu (by omega : 1 ≤ v) hp hq hR hRp (hRq hv)
    linarith only [h]

/-- A one-point block replacement strictly decreases the total once the old
block's marked-set expansion supplies the lower bound. -/
private theorem block_replacement_count
    {W B C X X' : Type*} [Finite X] [Finite X']
    (outside : SimpleGraph W) (blockWithArms : SimpleGraph B) (replacement : SimpleGraph C)
    (old : OnePoint W B X) (new : OnePoint W C X') (hRoot : new.a = old.a)
    (arms : List Arm) {t : ℕ} (hm : 1 ≤ arms.length) (hmt : 2 ≤ arms.length + t)
    (hR : 2 ≤ (rootedCount outside old.a : ℚ))
    (hchild : ∀ a ∈ arms, 1 ≤ a.2 ∧
      triangular (a.2 : ℚ) ≤ (rootedCount outside old.a : ℚ) - 1)
    (hcounts : HasArmCounts replacement new.b
      (arms.length + (arms.map Prod.fst).sum) (t + totalMass arms))
    (hbound : blockLower arms.length t (rootedCount outside old.a)
        (twoMarkBound (arms.length + t)) arms ≤
      (rootedCount outside old.a : ℚ) * (rootedCount blockWithArms old.b : ℚ) +
        (connectedSetsCard blockWithArms (fun S => old.b ∉ S) : ℚ)) :
    connectedSetCount (new.graph outside replacement) <
      connectedSetCount (old.graph outside blockWithArms) := by
  have hQ : (arms.length : ℚ) + t ≤ (twoMarkBound (arms.length + t) : ℚ) := by
    exact_mod_cast le_twoMarkBound (arms.length + t)
  have h := (block_comparison arms hm hmt hQ hR hchild).trans_le hbound
  have hlens : ((arms.map Prod.fst).sum : ℚ) = total armLength arms := by
    clear h hbound hcounts hR hchild hm hmt hQ
    induction arms with
    | nil => rfl
    | cons a rest ih =>
      simpa only [List.map_cons, List.sum_cons, Nat.cast_add, total, armLength] using
        congrArg ((a.1 : ℚ) + ·) ih
  simp only [blockReplacement] at h
  rw [new.connectedSetCount_graph outside replacement,
    old.connectedSetCount_graph outside blockWithArms, hRoot]
  apply (Nat.cast_lt (α := ℚ)).mp
  push_cast
  rw [hcounts.rooted, hcounts.avoiding]
  simp only [armRooted, armAvoiding, Nat.cast_add, hlens, totalMass_cast]
  linarith only [h]

open Finset SimpleGraph

private theorem connectedSetCount_split {V : Type*} [Finite V] (G : SimpleGraph V) (r : V) :
    connectedSetCount G = rootedCount G r + connectedSetsCard G (fun S => r ∉ S) := by
  rw [connectedSetCount_eq, connectedSetsCard_partition _ _ (fun S => r ∈ S)]
  congr 1 <;> apply connectedSetsCard_congr <;> simp

private theorem rootedCount_eq_score {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : V) : rootedCount G r = Score.rooted G 1 r := by
  unfold Score.rooted
  simp only [Pi.one_apply, Finset.prod_const_one, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  exact (Equiv.subtypeEquiv Fintype.finsetEquivSet (fun S => by
    change S ∈ (Score.supports G).filter (fun S => r ∈ S) ↔
      (G.induce (S : Set V)).Connected ∧ r ∈ (S : Set V)
    simp [Finset.mem_filter])).symm

private theorem layerWeights_one {V : Type*} (l : ℕ) :
    Score.layerWeights (1 : V → ℕ) l = 1 := by
  induction l with
  | zero => rfl
  | succ l ih =>
    change Score.extend (Score.layerWeights _ l) 1 = _
    rw [ih]
    funext a
    cases a <;> rfl

/-- Extending a rooted gadget at its root puts the new root at the outer end of
the path. This also covers the zero-length arm at a block mark. -/
private theorem extendPath_hasArmCounts {V : Type*} [Finite V]
    {G : SimpleGraph V} {r : V} {p : ℕ} (hG : HasArmCounts G r 0 p) (l : ℕ) :
    HasArmCounts (Score.extendPath G r l) (Score.tip r l) l p := by
  classical
  let := Fintype.ofFinite V
  have hrooted :
      rootedCount (Score.extendPath G r l) (Score.tip r l) = rootedCount G r + l := by
    rw [rootedCount_eq_score, rootedCount_eq_score G r,
      ← layerWeights_one (V := V) l, Score.rooted_extendPath]
  have hcount : connectedSetCount (Score.extendPath G r l) =
      connectedSetCount G + l * (1 + rootedCount G r) + l.choose 2 := by
    rw [← Score.weighted_one, ← layerWeights_one (V := V) l, Score.weighted_extendPath,
      Score.weighted_one, ← rootedCount_eq_score, Finset.sum_range_id, ← Nat.choose_two_right]
  have hgRoot := hG.rooted
  have hgAvoid := hG.avoiding
  have hrootCast := congrArg (fun n : ℕ => (n : ℚ)) hrooted
  rw [Nat.cast_add, hgRoot] at hrootCast
  have hchoose : (l.choose 2 : ℚ) = triangular (l : ℚ) - l := by
    rw [Nat.cast_choose_two]
    unfold triangular
    ring
  refine ⟨?_, ?_⟩
  · rw [hrootCast]
    simp only [armRooted, Nat.cast_zero]
    ring
  · rw [connectedSetCount_split G r,
      connectedSetCount_split (Score.extendPath G r l) (Score.tip r l)] at hcount
    have hcountCast := congrArg (fun n : ℕ => (n : ℚ)) hcount
    push_cast at hcountCast
    rw [hrootCast, hgRoot, hgAvoid, hchoose] at hcountCast
    simp only [armRooted, armAvoiding, Nat.cast_zero] at hcountCast ⊢
    rw [show triangular (0 : ℚ) = 0 by norm_num [triangular]] at hcountCast
    linarith only [hcountCast]

private theorem card_pos_of_connectedSet {V : Type*} [Finite V] {G : SimpleGraph V}
    {P : Set V → Prop} {S : Set V} (hc : (G.induce S).Connected) (hP : P S) :
    0 < connectedSetsCard G P := by
  have : Nonempty (ConnectedSets G P) := ⟨⟨S, hc, hP⟩⟩
  exact Nat.card_pos

/-- A connected outside piece carrying a leaf gadget at a different seam
has at least the gadget's rooted count plus the singleton at the interface. -/
private theorem outside_rooted_lower_bound {V A X : Type*}
    [Finite V] [Finite X] (p : OnePoint V A X)
    {core : SimpleGraph V} (gadget : SimpleGraph A) (hcore : core.Connected)
    {r : V} (hr : r ≠ p.a) :
    rootedCount gadget p.b + 1 ≤ rootedCount (p.graph core gadget) (p.left r) := by
  rw [p.rootedCount_left core gadget]
  obtain ⟨path, _⟩ := hcore.exists_isPath r p.a
  have hboth : 1 ≤ connectedSetsCard core (fun S => r ∈ S ∧ p.a ∈ S) :=
    card_pos_of_connectedSet path.connected_induce_support
      ⟨path.start_mem_support, path.end_mem_support⟩
  have hsingle : (core.induce ({r} : Set V)).Connected := by
    apply (connected_iff_exists_forall_reachable (G := _)).mpr
    refine ⟨⟨r, rfl⟩, fun ⟨v, hv⟩ => ?_⟩
    obtain rfl : v = r := hv
    exact Reachable.rfl
  have hone : 1 ≤ connectedSetsCard core (fun S => r ∈ S ∧ p.a ∉ S) :=
    card_pos_of_connectedSet hsingle (by simp [Ne.symm hr])
  simpa only [one_mul] using
    Nat.add_le_add (Nat.mul_le_mul_right (rootedCount gadget p.b) hboth) hone

private def expandMarks {V : Type*} (f : List V → ℚ) : List (V × Arm) → ℚ
  | [] => f []
  | (v, a) :: rest =>
    expandMarks f rest + armExcess a * expandMarks (fun S => f (v :: S)) rest

private noncomputable def withMarks {V : Type*} (G : SimpleGraph V)
    (P : Set V → Prop) (marks : List V) : ℚ :=
  connectedSetsCard G (fun S => P S ∧ ∀ v ∈ marks, v ∈ S)

private theorem expandMarks_add {V : Type*} (f g : List V → ℚ) (b : ℚ)
    (arms : List (V × Arm)) :
    expandMarks (fun S => f S + b * g S) arms =
      expandMarks f arms + b * expandMarks g arms := by
  induction arms generalizing f g with
  | nil => rfl
  | cons a rest ih =>
    obtain ⟨v, a⟩ := a
    simp only [expandMarks, ih]
    ring

private theorem expandMarks_congr {V : Type*} {f g : List V → ℚ}
    (arms : List (V × Arm)) (h : ∀ marks, f marks = g marks) :
    expandMarks f arms = expandMarks g arms :=
  congrArg (fun f => expandMarks f arms) (funext h)

private theorem expandMarks_mono {V : Type*} {f g : List V → ℚ}
    (arms : List (V × Arm)) (h : ∀ marks, marks.Sublist (arms.map Prod.fst) → f marks ≤ g marks) :
    expandMarks f arms ≤ expandMarks g arms := by
  induction arms generalizing f g with
  | nil => exact h [] List.Sublist.slnil
  | cons a rest ih =>
    obtain ⟨v, a⟩ := a
    have ha : 0 ≤ armExcess a :=
      (Nat.cast_nonneg a.2).trans ((mass_le_triangular a.2).trans
        (le_add_of_nonneg_right (Nat.cast_nonneg a.1)))
    exact add_le_add (ih fun marks hm => h marks (hm.cons v))
      (mul_le_mul_of_nonneg_left (ih fun marks hm => h (v :: marks) (hm.cons_cons v)) ha)

universe u

/-- A finite sequence of one-point attachments, at images of vertices of the
same original block. Entries record the original mark and the arm parameters. -/
private inductive ArmAttachments {V : Type u} (G : SimpleGraph V) :
    {X : Type u} → SimpleGraph X → (V ↪ X) → List (V × Arm) → Prop
  | base : ArmAttachments G G (Function.Embedding.refl V) []
  | add {X A Y : Type u} [Finite X] [Finite A] [Finite Y]
      {H : SimpleGraph X} {K : SimpleGraph A} {i : V ↪ X} {rest : List (V × Arm)}
      (previous : ArmAttachments G H i rest)
      (p : OnePoint X A Y) {v : V} {a : Arm} (hr : p.a = i v)
      (counts : HasArmCounts K p.b a.1 a.2) :
      ArmAttachments G (p.graph H K) (i.trans p.left) ((v, a) :: rest)

private theorem arm_rooted_excess (a : Arm) : armRooted a.1 a.2 = 1 + armExcess a := by
  unfold armRooted armExcess armTriangle armMass armLength
  ring

private theorem ArmAttachments.counts {V X : Type u} [Finite V]
    {G : SimpleGraph V} {H : SimpleGraph X} {i : V ↪ X} {arms : List (V × Arm)}
    (h : ArmAttachments G H i arms) :
    (∀ P : Set V → Prop, (∀ S, P S → S.Nonempty) →
      (connectedSetsCard H (fun S => P (i ⁻¹' S)) : ℚ) = expandMarks (withMarks G P) arms) ∧
    (connectedSetCount H : ℚ) = total (fun a => armAvoiding a.1 a.2) (arms.map Prod.snd) +
      expandMarks (withMarks G Set.Nonempty) arms := by
  induction h with
  | base =>
    constructor
    · intro P _
      simp only [expandMarks, withMarks]
      congr 1
      apply connectedSetsCard_congr
      intro S
      change P S ↔ _
      simp
    · simp only [List.map_nil, total, zero_add, expandMarks, withMarks, connectedSetCount_eq]
      congr 1
      apply Nat.card_congr
      apply Equiv.subtypeEquiv (Equiv.refl _)
      intro S
      change ((G.induce S).Connected ∧ True) ↔
        ((G.induce S).Connected ∧ S.Nonempty ∧ (∀ v ∈ ([] : List V), v ∈ S))
      exact ⟨fun h => ⟨h.1, Set.nonempty_coe_sort.mp h.1.nonempty, by simp⟩,
        fun h => ⟨h.1, trivial⟩⟩
  | @add X A Y _ _ _ H K i rest previous p v a hr ha ih =>
    have hroot : (rootedCount K p.b : ℚ) = 1 + armExcess a :=
      ha.rooted.trans (arm_rooted_excess a)
    have unify (P : Set V → Prop) :
        withMarks G (fun S => P S ∧ v ∈ S) =
          fun marks => withMarks G P (v :: marks) := by
      funext marks
      unfold withMarks
      congr 1
      apply connectedSetsCard_congr
      intro S
      simp [List.mem_cons, or_imp, forall_and, and_assoc]
    have hmarked (P : Set V → Prop) (hP : ∀ S, P S → S.Nonempty) :
        (connectedSetsCard (p.graph H K) (fun S => P ((i.trans p.left) ⁻¹' S)) : ℚ) =
          expandMarks (withMarks G P) ((v, a) :: rest) := by
      have glue := p.card_with_left H K (fun S => P (i ⁻¹' S)) (by
        rintro S hS
        obtain ⟨z, hz⟩ := hP _ hS
        exact ⟨i z, hz⟩)
      have split := connectedSetsCard_partition H (fun S => P (i ⁻¹' S)) (fun S => p.a ∈ S)
      have first :
          connectedSetsCard H (fun S => P (i ⁻¹' S) ∧ p.a ∈ S) =
            connectedSetsCard H (fun S => P (i ⁻¹' S) ∧ v ∈ i ⁻¹' S) := by
        apply connectedSetsCard_congr
        simp [hr]
      rw [first] at glue split
      have hg := congrArg (fun n : ℕ => (n : ℚ)) glue
      have hs := congrArg (fun n : ℕ => (n : ℚ)) split
      push_cast at hg hs
      rw [hroot] at hg
      rw [ih.1 (fun S => P S ∧ v ∈ S) (fun S h => hP S h.1), unify] at hg hs
      rw [ih.1 P hP] at hs
      change (connectedSetsCard (p.graph H K) (fun S => P (i ⁻¹' (p.left ⁻¹' S))) : ℚ) = _
      simp only [expandMarks]
      linarith only [hg, hs]
    refine ⟨hmarked, ?_⟩
    have hR := rootedCount_pos K p.b
    have hcnt := p.connectedSetCount_attach H K
    have hc := congrArg (fun n : ℕ => (n : ℚ)) hcnt
    push_cast [Nat.cast_sub (show 1 ≤ rootedCount K p.b from hR)] at hc
    have hone : rootedCount H p.a =
        connectedSetsCard H (fun S => (i ⁻¹' S).Nonempty ∧ v ∈ i ⁻¹' S) := by
      unfold rootedCount
      apply connectedSetsCard_congr
      intro S
      rw [hr]
      constructor
      · intro hv
        exact ⟨⟨v, hv⟩, hv⟩
      · exact And.right
    rw [ih.2, hone, ih.1 (fun S => S.Nonempty ∧ v ∈ S) (fun _ h => h.1), unify,
      ha.avoiding, hroot] at hc
    simp only [List.map_cons, total, expandMarks]
    linarith only [hc]

private def coefficient (A₀ A₁ A₂ R : ℚ) : ℕ → ℚ
  | 0 => A₀
  | 1 => A₁
  | 2 => A₂
  | _ + 3 => R

private theorem expandMarks_coefficient {V : Type*} (arms : List (V × Arm)) (A₀ A₁ A₂ R : ℚ) :
    expandMarks (fun marks => coefficient A₀ A₁ A₂ R marks.length) arms =
      let params := arms.map Prod.snd
      A₀ + A₁ * total armExcess params + A₂ * pairs armExcess params +
        R * higher armExcess params := by
  induction arms generalizing A₀ A₁ A₂ with
  | nil => simp [expandMarks, total, pairs, higher, subsets, coefficient]
  | cons a rest ih =>
    obtain ⟨v, a⟩ := a
    have hd : (fun marks : List V => coefficient A₀ A₁ A₂ R (v :: marks).length) =
        fun marks => coefficient A₁ A₂ R R marks.length := by
      funext marks
      change coefficient A₀ A₁ A₂ R (marks.length + 1) = _
      obtain _ | _ | _ | n := marks.length <;> rfl
    simp only [expandMarks, hd, ih, List.map_cons, total, pairs, higher, subsets]
    ring

private theorem withMarks_nonempty {V : Type*} (G : SimpleGraph V) (r : V) (marks : List V) :
    withMarks G (fun S => r ∈ S) marks = withMarks G Set.Nonempty (r :: marks) := by
  unfold withMarks
  congr 1
  apply connectedSetsCard_congr
  intro S
  constructor
  · rintro ⟨hr, h⟩
    exact ⟨⟨r, hr⟩, fun v hv => (List.mem_cons.mp hv).elim (fun he => he ▸ hr) (h v)⟩
  · rintro ⟨_, h⟩
    exact ⟨h r List.mem_cons_self, fun v hv => h v (List.mem_cons_of_mem r hv)⟩

/-- From the zero-, one-, and two-mark block bounds and connectedness of the
full block, the marked expansion supplies exactly the numerical lower bound
used by the replacement. -/
private theorem block_replacement_of_attachments
    {V B : Type u} {W C X X' : Type*} [Finite V] [Finite B] [Finite X] [Finite X']
    (core : SimpleGraph V) (outside : SimpleGraph W) (withArms : SimpleGraph B)
    (replacement : SimpleGraph C)
    (old : OnePoint W B X) (new : OnePoint W C X') (hRoot : new.a = old.a)
    (embed : V ↪ B) (r : V) (hor : old.b = embed r)
    (arms : List (V × Arm)) (hattach : ArmAttachments core withArms embed arms)
    (t : ℕ) (hm : 1 ≤ arms.length) (hmt : 2 ≤ arms.length + t)
    (hdistinct : (r :: arms.map Prod.fst).Nodup)
    (hconn : core.Connected)
    (hzero : 1 + 2 * triangular ((t : ℚ) + arms.length) ≤ withMarks core Set.Nonempty [])
    (hone : ∀ v, 1 + triangular ((t : ℚ) + arms.length) ≤ withMarks core Set.Nonempty [v])
    (htwo : ∀ v w, v ≠ w → (twoMarkBound (arms.length + t) : ℚ) ≤
      withMarks core Set.Nonempty [v, w])
    (hR : 2 ≤ (rootedCount outside old.a : ℚ))
    (hchild : ∀ a ∈ arms.map Prod.snd, 1 ≤ a.2 ∧
      triangular (a.2 : ℚ) ≤ (rootedCount outside old.a : ℚ) - 1)
    (hcounts : HasArmCounts replacement new.b
      (arms.length + ((arms.map Prod.snd).map Prod.fst).sum) (t + totalMass (arms.map Prod.snd))) :
    connectedSetCount (new.graph outside replacement) <
      connectedSetCount (old.graph outside withArms) := by
  let m := arms.length
  let R : ℚ := rootedCount outside old.a
  let Q : ℚ := twoMarkBound (m + t)
  let T := triangular ((t : ℚ) + m)
  have hR' : 0 ≤ R - 1 := by linarith only [hR]
  have hfull (marks : List V) : 1 ≤ withMarks core Set.Nonempty marks := by
    unfold withMarks
    exact_mod_cast (card_pos_of_connectedSet (core.induceUnivIso.connected_iff.mpr hconn)
      (by
        obtain ⟨v⟩ := hconn.nonempty
        exact ⟨⟨v, Set.mem_univ v⟩, fun _ _ => Set.mem_univ _⟩) :
      1 ≤ connectedSetsCard core (fun S => S.Nonempty ∧ ∀ v ∈ marks, v ∈ S))
  have hweight : expandMarks (fun marks => coefficient (R + (R + 1) * T)
      (1 + T + (R - 1) * Q) (Q + R - 1) R marks.length) arms ≤
      expandMarks (fun marks => withMarks core Set.Nonempty marks +
        (R - 1) * withMarks core Set.Nonempty (r :: marks)) arms := by
    apply expandMarks_mono
    intro marks hsub
    have hnodup := (hsub.cons_cons r).nodup hdistinct
    cases marks with
    | nil =>
      have h := mul_le_mul_of_nonneg_left (hone r) hR'
      simp only [List.length_nil, coefficient]
      linarith only [hzero, h]
    | cons v marks =>
      cases marks with
      | nil =>
        have hne : r ≠ v := by simpa using (List.nodup_cons.mp hnodup).1
        have h := mul_le_mul_of_nonneg_left (htwo r v hne) hR'
        exact add_le_add (hone v) h
      | cons w marks =>
        cases marks with
        | nil =>
          have hne : v ≠ w := by
            simpa using (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).1
          have h := mul_le_mul_of_nonneg_left (hfull [r, v, w]) hR'
          simp only [List.length_cons, List.length_nil, coefficient]
          linarith only [htwo v w hne, h]
        | cons z marks =>
          have h := mul_le_mul_of_nonneg_left (hfull (r :: v :: w :: z :: marks)) hR'
          simp only [List.length_cons, coefficient]
          linarith only [hfull (v :: w :: z :: marks), h]
  rw [expandMarks_coefficient, expandMarks_add] at hweight
  have hcountsH := hattach.counts
  have hmarkH : (rootedCount withArms old.b : ℚ) =
      expandMarks (fun marks => withMarks core Set.Nonempty (r :: marks)) arms := by
    rw [hor]
    exact (hcountsH.1 (fun S => r ∈ S) (fun S hr => ⟨r, hr⟩)).trans
      (expandMarks_congr arms (withMarks_nonempty core r))
  have htotalH := hcountsH.2
  have hsplit := connectedSetCount_split withArms old.b
  have hbound : blockLower (arms.map Prod.snd).length t R Q (arms.map Prod.snd) ≤
      R * (rootedCount withArms old.b : ℚ) +
        (connectedSetsCard withArms (fun S => old.b ∉ S) : ℚ) := by
    have hs := congrArg (fun n : ℕ => (n : ℚ)) hsplit
    push_cast at hs
    simp only [blockLower, List.length_map]
    change total (fun a => armAvoiding a.1 a.2) (arms.map Prod.snd) + (R + (R + 1) * T) +
      (1 + T + (R - 1) * Q) * total armExcess (arms.map Prod.snd) +
      (Q + R - 1) * pairs armExcess (arms.map Prod.snd) +
      R * higher armExcess (arms.map Prod.snd) ≤ _
    rw [hmarkH] at hs ⊢
    linarith only [hweight, htotalH, hs]
  exact block_replacement_count outside withArms replacement old new hRoot
    (arms.map Prod.snd)
    (by simpa using hm) (by simpa using hmt) hR hchild (by simpa using hcounts)
    (by simpa only [List.length_map] using hbound)

private theorem connectedSetsCard_avoiding {V : Type*} (G : SimpleGraph V) (r : V) :
    connectedSetsCard G (fun S => r ∉ S) = connectedSetCount (G.induce ({r}ᶜ : Set V)) := by
  let U := ({r}ᶜ : Set V)
  have hc (S : Set U) :
      ((G.induce U).induce S).Connected ↔
        (G.induce (Subtype.val '' S)).Connected :=
    (show (G.induce U).induce S ≃g G.induce (Subtype.val '' S) from
      { toEquiv := Equiv.Set.image Subtype.val S Subtype.val_injective
        map_rel_iff' := Iff.rfl }).connected_iff
  have himage (S : Set V) (hr : r ∉ S) :
      Subtype.val '' ((Subtype.val : U → V) ⁻¹' S) = S := by
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact hv
    · intro hx
      exact ⟨⟨x, fun h => hr ((show x = r from h) ▸ hx)⟩, hx, rfl⟩
  apply Nat.card_congr
  refine
    { toFun := fun ⟨S, hg, hr⟩ =>
        ⟨Subtype.val ⁻¹' S, (hc _).mpr ((himage S hr).symm ▸ hg)⟩
      invFun := fun ⟨S, hg⟩ =>
        ⟨Subtype.val '' S, (hc S).mp hg, fun ⟨v, _, hv⟩ => v.property hv⟩
      left_inv := fun x => Subtype.ext (himage x.val x.property.2)
      right_inv := fun S => Subtype.ext (Set.preimage_image_eq _ Subtype.val_injective) }

private theorem rootedCount_ge_card {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (r : V) : Nat.card V ≤ rootedCount G r := by
  classical
  let := Fintype.ofFinite V
  have hsize (n : ℕ) (hn : n < Fintype.card V) :
      ∃ S : Finset V, S.card = n + 1 ∧ (G.induce (S : Set V)).Connected ∧ r ∈ S := by
    induction n with
    | zero =>
      refine ⟨{r}, card_singleton r, ?_, mem_singleton_self r⟩
      apply (connected_iff_exists_forall_reachable (G := _)).mpr
      refine ⟨⟨r, by simp⟩, fun ⟨v, hv⟩ => ?_⟩
      obtain rfl : v = r := by simpa using hv
      exact Reachable.rfl
    | succ n ih =>
      obtain ⟨S, hcard, hconn, hr⟩ := ih (by omega)
      have hnS : S ≠ univ := by
        intro h
        rw [h, card_univ] at hcard
        omega
      have hproper : ∃ w, w ∉ S := by simpa [eq_univ_iff_forall] using hnS
      obtain ⟨w, hw⟩ := hproper
      obtain ⟨walk⟩ := hG r w
      obtain ⟨⟨⟨x, y⟩, hxy⟩, _, hx, hy⟩ :=
        walk.exists_boundary_dart (S : Set V) hr hw
      refine ⟨insert y S, by rw [card_insert_of_notMem hy, hcard], ?_, mem_insert_of_mem hr⟩
      let e : G.induce (S : Set V) →g G.induce (↑(insert y S) : Set V) :=
        ⟨fun v => ⟨v.val, mem_insert_of_mem v.property⟩, fun h => h⟩
      apply (connected_iff_exists_forall_reachable (G := _)).mpr
      refine ⟨e ⟨x, hx⟩, fun ⟨v, hv⟩ => ?_⟩
      rcases mem_insert.mp hv with rfl | hv
      · exact Adj.reachable hxy
      · exact (hconn ⟨x, hx⟩ ⟨v, hv⟩).map e
  choose S hcard hconn hr using fun i : Fin (Fintype.card V) => hsize i.val i.isLt
  let f (i : Fin (Fintype.card V)) : ConnectedSets G (fun A => r ∈ A) :=
    ⟨(S i : Set V), hconn i, hr i⟩
  have hfin := Nat.card_le_card_of_injective f (by
    intro i j he
    have he' : S i = S j := Finset.coe_injective (congrArg Subtype.val he)
    apply Fin.ext
    have hv := (hcard i).symm.trans ((congrArg Finset.card he').trans (hcard j))
    omega)
  simpa only [Nat.card_fin, Nat.card_eq_fintype_card (α := V), rootedCount, connectedSetsCard]
    using hfin

private theorem connectedSetCount_lower {V : Type u} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) : triangular (Nat.card V : ℚ) ≤ (connectedSetCount G : ℚ) := by
  suffices h : ∀ n, ∀ (V : Type u) [Finite V] (G : SimpleGraph V),
      Nat.card V = n → G.Connected → triangular (n : ℚ) ≤ (connectedSetCount G : ℚ) by
    exact h (Nat.card V) V G rfl hG
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ G hn hG
    obtain ⟨root⟩ := hG.nonempty
    by_cases hnt : Nontrivial V
    · letI := hnt
      obtain ⟨r, hr⟩ := hG.exists_connected_induce_compl_singleton_of_finite_nontrivial
      have hcard : ({r}ᶜ : Set V).ncard + 1 = n := by
        simpa only [Set.ncard_singleton, hn] using Set.ncard_compl_add_ncard ({r} : Set V)
      have hlow := ih ({r}ᶜ : Set V).ncard (by omega) _ (G.induce ({r}ᶜ : Set V)) rfl hr
      have hroot : (n : ℚ) ≤ (rootedCount G r : ℚ) := by
        exact_mod_cast (hn ▸ rootedCount_ge_card hG r)
      rw [connectedSetCount_split G r, connectedSetsCard_avoiding]
      push_cast
      have hcardQ : (({r}ᶜ : Set V).ncard : ℚ) + 1 = n := by
        exact_mod_cast hcard
      rw [← hcardQ] at hroot ⊢
      dsimp [triangular] at hlow ⊢
      linarith only [hlow, hroot]
    · let _ : Subsingleton V := not_nontrivial_iff_subsingleton.mp hnt
      let _ : Nonempty V := ⟨root⟩
      have hn1 : n = 1 := hn.symm.trans (Nat.card_unique (α := V))
      have hroot : (1 : ℚ) ≤ (rootedCount G root : ℚ) := by exact_mod_cast rootedCount_pos G root
      rw [hn1, connectedSetCount_split G root]
      push_cast
      norm_num [triangular]
      exact hroot.trans (le_add_of_nonneg_right (by positivity))

private theorem withMarks_eq_markedCount {V : Type*} [Fintype V] (G : SimpleGraph V)
    (marks : List V) [DecidableEq V] :
    withMarks G Set.Nonempty marks = (MarkedConnected.markedCount G marks.toFinset : ℚ) := by
  unfold withMarks MarkedConnected.markedCount connectedSetsCard
  congr 1
  apply Nat.card_congr
  apply Equiv.subtypeEquiv Fintype.finsetEquivSet.symm
  intro S
  have he : (↑(Fintype.finsetEquivSet.symm S) : Set V) = S :=
    Fintype.finsetEquivSet.apply_symm_apply S
  change ((G.induce S).Connected ∧ S.Nonempty ∧ ∀ v ∈ marks, v ∈ S) ↔
    marks.toFinset ⊆ Fintype.finsetEquivSet.symm S ∧
      (G.induce (↑(Fintype.finsetEquivSet.symm S) : Set V)).Connected
  have hmarks : marks.toFinset ⊆ Fintype.finsetEquivSet.symm S ↔
      ∀ v ∈ marks, v ∈ S := by
    constructor
    · intro h v hv
      rw [← he]
      exact h (List.mem_toFinset.mpr hv)
    · intro h v hv
      change v ∈ (↑(Fintype.finsetEquivSet.symm S) : Set V)
      rw [he]
      exact h v (List.mem_toFinset.mp hv)
  rw [he, hmarks]
  exact ⟨fun h => ⟨h.2.2, h.1⟩, fun h => ⟨h.2, Set.nonempty_coe_sort.mp h.2.nonempty, h.1⟩⟩

private theorem gapMinimum_one (n : ℕ) :
    MarkedConnected.gapMinimum 1 n = (n + 1).choose 2 := by
  unfold MarkedConnected.gapMinimum
  have hn : {cost : ℕ | ∃ g : Fin 1 → ℕ, (∑ i, g i) = n ∧
      (∑ i, (g i + 1).choose 2) = cost}.Nonempty := by
    exact ⟨(n + 1).choose 2, fun _ => n, by simp, by simp⟩
  obtain ⟨g, hg, hc⟩ := Nat.sInf_mem hn
  change (∑ i, g i) = n at hg
  change (∑ i, (g i + 1).choose 2) = MarkedConnected.gapMinimum 1 n at hc
  simp only [Fin.sum_univ_one] at hg hc
  exact hc.symm.trans (by rw [hg])

private theorem gapMinimum_two_lower (n : ℕ) :
    (n + 1) * (n + 1) / 4 ≤ MarkedConnected.gapMinimum 2 n := by
  unfold MarkedConnected.gapMinimum
  have hn : {cost : ℕ | ∃ g : Fin 2 → ℕ, (∑ i, g i) = n ∧
      (∑ i, (g i + 1).choose 2) = cost}.Nonempty := by
    exact ⟨_, ![n, 0], by simp [Fin.sum_univ_two], rfl⟩
  obtain ⟨g, hg, hc⟩ := Nat.sInf_mem hn
  change (∑ i, g i) = n at hg
  change (∑ i, (g i + 1).choose 2) = MarkedConnected.gapMinimum 2 n at hc
  change _ ≤ MarkedConnected.gapMinimum 2 n
  simp only [Fin.sum_univ_two] at hg hc
  rw [← hc]
  let a := g 0
  let b := g 1
  have h : (a + b + 1) * (a + b + 1) ≤
      4 * ((a + 1).choose 2 + (b + 1).choose 2) + 1 := by
    have hq : ((a : ℚ) + b + 1) * ((a : ℚ) + b + 1) ≤
        4 * (((a + 1).choose 2 : ℕ) + ((b + 1).choose 2 : ℕ) : ℚ) + 1 := by
      simp only [Nat.cast_add, Nat.cast_choose_two, Nat.cast_one]
      linarith only [sq_nonneg ((a : ℚ) - b)]
    exact_mod_cast hq
  change a + b = n at hg
  rw [hg] at h
  change (n + 1) * (n + 1) / 4 ≤ (a + 1).choose 2 + (b + 1).choose 2
  omega

private theorem withMarks_singleton {V : Type*} (G : SimpleGraph V) (v : V) :
    withMarks G Set.Nonempty [v] = (rootedCount G v : ℚ) := by
  unfold withMarks rootedCount
  congr 1
  apply connectedSetsCard_congr
  intro S
  simp only [List.mem_singleton, forall_eq]
  exact ⟨And.right, fun hv => ⟨⟨v, hv⟩, hv⟩⟩

private theorem withMarks_empty {V : Type*} (G : SimpleGraph V) :
  withMarks G Set.Nonempty [] = (connectedSetCount G : ℚ) := by
  unfold withMarks
  rw [connectedSetCount_eq]
  congr 1
  apply Nat.card_congr
  apply Equiv.subtypeEquiv (Equiv.refl _)
  intro S
  change ((G.induce S).Connected ∧ S.Nonempty ∧ (∀ v ∈ ([] : List V), v ∈ S)) ↔
    ((G.induce S).Connected ∧ True)
  exact ⟨fun h => ⟨h.1, trivial⟩,
    fun h => ⟨h.1, Set.nonempty_coe_sort.mp h.1.nonempty, by simp⟩⟩

private theorem block_bounds {V : Type*} [Finite V] (G : SimpleGraph V) (n : ℕ)
    (hn : 2 ≤ n) (hcard : Nat.card V = n + 1)
    (hG : G.Connected) (hdel : ∀ v : V, (G.induce ({v}ᶜ : Set V)).Connected) :
    (1 + 2 * triangular (n : ℚ) ≤ withMarks G Set.Nonempty []) ∧
      (∀ v, 1 + triangular (n : ℚ) ≤ withMarks G Set.Nonempty [v]) ∧
      (∀ v w, v ≠ w → (twoMarkBound n : ℚ) ≤ withMarks G Set.Nonempty [v, w]) := by
  classical
  let := Fintype.ofFinite V
  have hcard' : Fintype.card V = n + 1 := (Nat.card_eq_fintype_card (α := V)).symm.trans hcard
  have horder : 3 ≤ Fintype.card V := by omega
  have hone (v : V) : 1 + triangular (n : ℚ) ≤ withMarks G Set.Nonempty [v] := by
    have h := MarkedConnected.conjecture51 G ({v} : Finset V) horder hG hdel (by simp)
    rw [card_singleton, hcard', Nat.add_sub_cancel, gapMinimum_one] at h
    rw [withMarks_eq_markedCount]
    have h' := (Nat.cast_le (α := ℚ)).mpr h
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_choose_two, add_sub_cancel_right,
      List.toFinset_cons, List.toFinset_nil, insert_empty_eq, triangular, mul_comm] using h'
  have htwo (v w : V) (hne : v ≠ w) :
      (twoMarkBound n : ℚ) ≤ withMarks G Set.Nonempty [v, w] := by
    have h := MarkedConnected.conjecture51 G ({v, w} : Finset V) horder hG hdel (by simp)
    have hcard₂ : ({v, w} : Finset V).card = 2 := card_pair hne
    rw [hcard₂, hcard'] at h
    have hlower := gapMinimum_two_lower (n + 1 - 2)
    have hn' : n + 1 - 2 + 1 = n := by omega
    rw [hn'] at hlower
    rw [withMarks_eq_markedCount]
    exact_mod_cast (show twoMarkBound n ≤ MarkedConnected.markedCount G [v, w].toFinset by
      simpa only [twoMarkBound, List.toFinset_cons, List.toFinset_nil, insert_empty_eq] using
        (Nat.add_le_add_left hlower 1).trans h)
  refine ⟨?_, hone, htwo⟩
  obtain ⟨v⟩ := hG.nonempty
  have havoid := connectedSetCount_lower (hdel v)
  have hdcard : Nat.card (({v}ᶜ : Set V) : Type _) = n := by
    have h := Set.ncard_compl_add_ncard ({v} : Set V)
    simp only [Set.ncard_singleton, hcard] at h
    exact Nat.add_right_cancel h
  rw [hdcard, ← connectedSetsCard_avoiding] at havoid
  have h₁ := hone v
  rw [withMarks_singleton] at h₁
  rw [withMarks_empty, connectedSetCount_split G v, Nat.cast_add]
  linarith only [h₁, havoid]

/-- The comparison for an actual two-connected block with the specified
one-point child-arm attachments and an outside piece at the parent mark. -/
private theorem replace_two_connected_block
    {V B : Type u} {W C X X' : Type*} [Finite V] [Finite B] [Finite X] [Finite X']
    (core : SimpleGraph V) (outside : SimpleGraph W) (withArms : SimpleGraph B)
    (replacement : SimpleGraph C)
    (old : OnePoint W B X) (new : OnePoint W C X') (hRoot : new.a = old.a)
    (embed : V ↪ B) (r : V) (hor : old.b = embed r)
    (arms : List (V × Arm)) (hattach : ArmAttachments core withArms embed arms)
    (t : ℕ) (hm : 1 ≤ arms.length) (hmt : 2 ≤ arms.length + t)
    (hdistinct : (r :: arms.map Prod.fst).Nodup)
    (hcard : Nat.card V = arms.length + t + 1)
    (hconn : core.Connected)
    (hdel : ∀ v : V, (core.induce ({v}ᶜ : Set V)).Connected)
    (hR : 2 ≤ (rootedCount outside old.a : ℚ))
    (hchild : ∀ a ∈ arms.map Prod.snd, 1 ≤ a.2 ∧
      triangular (a.2 : ℚ) ≤ (rootedCount outside old.a : ℚ) - 1)
    (hcounts : HasArmCounts replacement new.b
      (arms.length + ((arms.map Prod.snd).map Prod.fst).sum) (t + totalMass (arms.map Prod.snd))) :
    connectedSetCount (new.graph outside replacement) <
      connectedSetCount (old.graph outside withArms) := by
  obtain ⟨hzero, hone, htwo⟩ := block_bounds core (arms.length + t) hmt hcard hconn hdel
  rw [Nat.cast_add, add_comm (arms.length : ℚ)] at hzero hone
  exact block_replacement_of_attachments core outside withArms replacement old new hRoot embed r hor
    arms hattach t hm hmt hdistinct hconn hzero hone htwo hR hchild hcounts

private theorem connected_cycle_compl {m : ℕ} {S : Set (Fin (m + 3))}
    (hS : ((cycleGraph (m + 3)).induce S).Connected) (hproper : S ≠ Set.univ) :
    ((cycleGraph (m + 3)).induce Sᶜ).Connected := by
  classical
  let e : Finset (Fin (m + 3)) ≃ Set (Fin (m + 3)) := Fintype.finsetEquivSet
  let s := e.symm S
  have hs : (s : Set (Fin (m + 3))) = S := by
    change e s = S
    exact e.apply_symm_apply S
  have hm : s ∈ Score.cyclicSupports m := by
    rw [← Score.connectedSupports_eq_cyclicSupports, Score.mem_connectedSupports, hs]
    exact hS
  rw [Score.cyclicSupports, Finset.mem_insert] at hm
  rcases hm with hm | hm
  · exact (hproper (by rw [← hs, hm]; exact coe_univ)).elim
  · obtain ⟨⟨a, b⟩, _, he⟩ := Finset.mem_image.mp hm
    have hb := b.isLt
    let length : Fin (m + 3) := ⟨b.val + 1, by omega⟩
    let newLast : Fin (m + 2) := ⟨m + 1 - b.val, by omega⟩
    have heq : (Score.cyclicInterval (length + a) newLast : Set (Fin (m + 3))) = Sᶜ := by
      rw [← hs, ← he]
      ext v
      simp only [Finset.mem_coe, Set.mem_compl_iff, Score.mem_cyclicInterval]
      rw [add_comm length a, ← sub_sub]
      have hz := (v - a).isLt
      by_cases hle : length ≤ v - a
      · have hlev : b.val + 1 ≤ (v - a).val := hle
        rw [Fin.coe_sub_iff_le.mpr hle]
        change (v - a).val - (b.val + 1) ≤ m + 1 - b.val ↔ _
        omega
      · have hlt : (v - a).val < b.val + 1 := lt_of_not_ge hle
        have hsum : m + 3 - length.val + (v - a).val < m + 3 := by
          change m + 3 - (b.val + 1) + (v - a).val < m + 3
          omega
        rw [Fin.val_sub, Nat.mod_eq_of_lt hsum]
        change m + 3 - (b.val + 1) + (v - a).val ≤ m + 1 - b.val ↔ _
        omega
    rw [← heq, ← Score.mem_connectedSupports, Score.connectedSupports_eq_cyclicSupports]
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(length + a, newLast), mem_univ _, rfl⟩)

private theorem count_cycle_hasArmCounts (m : ℕ) :
    HasArmCounts (cycleGraph (m + 4)) 0 0 (m + 3) := by
  let G := cycleGraph (m + 4)
  let r : Fin (m + 4) := 0
  let Strict := ConnectedSets G (fun S => r ∈ S ∧ S ≠ Set.univ)
  let Avoid := ConnectedSets G (fun S => r ∉ S)
  have e : Strict ≃ Avoid :=
    { toFun := fun S => ⟨S.valᶜ, connected_cycle_compl S.property.1 S.property.2.2,
        by simpa only [Set.mem_compl_iff, not_not] using S.property.2.1⟩
      invFun := fun S => ⟨S.valᶜ,
        connected_cycle_compl S.property.1 (fun he => S.property.2 (he ▸ Set.mem_univ r)), by
          refine ⟨S.property.2, fun he => ?_⟩
          obtain ⟨v, hv⟩ := Set.nonempty_coe_sort.mp S.property.1.nonempty
          have hv' : v ∈ S.valᶜ := by rw [he]; trivial
          exact hv' hv⟩
      left_inv := fun S => Subtype.ext (compl_compl S.val)
      right_inv := fun S => Subtype.ext (compl_compl S.val) }
  have hequal : connectedSetsCard G (fun S => r ∈ S ∧ S ≠ Set.univ) =
      connectedSetsCard G (fun S => r ∉ S) := Nat.card_congr e
  have hwhole : connectedSetsCard G (fun S => r ∈ S ∧ ¬ S ≠ Set.univ) = 1 := by
    have : Nonempty (ConnectedSets G (fun S => r ∈ S ∧ ¬ S ≠ Set.univ)) :=
      ⟨⟨Set.univ, G.induceUnivIso.connected_iff.mpr connected_cycleGraph_add_one, by simp⟩⟩
    have : Subsingleton (ConnectedSets G (fun S => r ∈ S ∧ ¬ S ≠ Set.univ)) :=
      ⟨fun S T => Subtype.ext ((not_not.mp S.property.2.2).trans
        (not_not.mp T.property.2.2).symm)⟩
    exact Nat.card_unique
  have hpartition := connectedSetsCard_partition G (fun S => r ∈ S) (fun S => S ≠ Set.univ)
  rw [hequal, hwhole, ← rootedCount] at hpartition
  have htotal : connectedSetCount G = (m + 4) * (m + 3) + 1 :=
    Score.connectedSetCount_cycle (m + 1)
  rw [connectedSetCount_split G r] at htotal
  have hpartitionQ := congrArg (fun x : ℕ => (x : ℚ)) hpartition
  have htotalQ := congrArg (fun x : ℕ => (x : ℚ)) htotal
  push_cast at hpartitionQ htotalQ
  constructor
  · change (rootedCount G r : ℚ) = _
    simp only [armRooted, Nat.cast_zero, zero_add, Nat.cast_add, Nat.cast_ofNat, triangular]
    linarith only [hpartitionQ, htotalQ]
  · change (connectedSetsCard G (fun S => r ∉ S) : ℚ) = _
    have hpen : penalty (m + 3) = 0 := by simp [penalty, show m + 3 ≠ 2 by omega]
    simp only [armAvoiding, hpen, Nat.cast_zero, zero_add, one_mul, sub_zero,
      Nat.cast_add, Nat.cast_ofNat, triangular, zero_mul, zero_div]
    linarith only [hpartitionQ, htotalQ]

private def edge : SimpleGraph (Option PUnit.{1}) :=
  Score.addLeaf (⊥ : SimpleGraph PUnit.{1}) PUnit.unit

private def forkGlue : OnePoint (Option PUnit.{1}) (Option PUnit.{1}) (Option Bool) where
  left := ⟨Option.map (fun _ => false), by rintro (_ | ⟨⟩) (_ | ⟨⟩) <;> simp⟩
  right := ⟨Option.map (fun _ => true), by rintro (_ | ⟨⟩) (_ | ⟨⟩) <;> simp⟩
  a := none
  b := none
  identify := by
    intro x y
    change Option.map (fun _ => false) x = Option.map (fun _ => true) y ↔
      x = none ∧ y = none
    cases x <;> cases y <;> simp
  cover := by
    rintro (_ | _ | _)
    · exact Or.inl ⟨none, rfl⟩
    · exact Or.inl ⟨some PUnit.unit, rfl⟩
    · exact Or.inr ⟨some PUnit.unit, rfl⟩

private theorem count_singleton_hasArmCounts :
    HasArmCounts (⊥ : SimpleGraph PUnit.{1}) PUnit.unit 0 0 := by
  have hsingle : ((⊥ : SimpleGraph PUnit.{1}).induce (Set.univ : Set PUnit.{1})).Connected := by
    apply (connected_iff_exists_forall_reachable (G := _)).mpr
    refine ⟨⟨PUnit.unit, trivial⟩, fun v => ?_⟩
    have : v = ⟨PUnit.unit, trivial⟩ := Subsingleton.elim _ _
    rw [this]
  have h₁ : rootedCount (⊥ : SimpleGraph PUnit.{1}) PUnit.unit = 1 := by
    let K := ConnectedSets (⊥ : SimpleGraph PUnit.{1}) (fun S => PUnit.unit ∈ S)
    have : Nonempty K := ⟨⟨Set.univ, hsingle, trivial⟩⟩
    have : Subsingleton K := ⟨fun x y => Subtype.ext (by
      ext v
      cases v
      exact ⟨fun _ => y.property.2, fun _ => x.property.2⟩)⟩
    exact Nat.card_unique
  have h₂ : connectedSetsCard (⊥ : SimpleGraph PUnit.{1}) (fun S => PUnit.unit ∉ S) = 0 := by
    let K := ConnectedSets (⊥ : SimpleGraph PUnit.{1}) (fun S => PUnit.unit ∉ S)
    have : IsEmpty K := ⟨fun S => by
      obtain ⟨⟨⟨⟩, h⟩⟩ := S.property.1.nonempty
      exact S.property.2 h⟩
    exact Nat.card_eq_zero.mpr (Or.inl inferInstance)
  exact ⟨by rw [h₁]; norm_num [armRooted, triangular],
    by rw [h₂]; norm_num [armAvoiding, triangular, penalty]⟩

private theorem count_edge_hasArmCounts : HasArmCounts edge none 0 1 := by
  have h := extendPath_hasArmCounts count_singleton_hasArmCounts 1
  change HasArmCounts edge none 1 0 at h
  exact ⟨by simpa [armRooted, triangular] using h.rooted,
    by simpa [armAvoiding, triangular, penalty] using h.avoiding⟩

private theorem count_fork_hasArmCounts : HasArmCounts (forkGlue.graph edge edge) none 0 2 := by
  have hcount := forkGlue.connectedSetCount_graph edge edge
  have hroot := forkGlue.rootedCount_root edge edge
  have hpartition := connectedSetCount_split (forkGlue.graph edge edge) none
  change rootedCount (forkGlue.graph edge edge) none = rootedCount edge none * rootedCount edge none
    at hroot
  have hrootEdge : rootedCount edge none = 2 := by
    have h := count_edge_hasArmCounts.rooted
    norm_num [armRooted, triangular] at h
    exact_mod_cast h
  have havoidingEdge : connectedSetsCard edge (fun S => none ∉ S) = 1 := by
    exact_mod_cast (show (connectedSetsCard edge (fun S => none ∉ S) : ℚ) = 1 by
      simpa [armAvoiding, triangular, penalty] using count_edge_hasArmCounts.avoiding)
  change connectedSetCount (forkGlue.graph edge edge) =
    rootedCount edge none * rootedCount edge none +
      connectedSetsCard edge (fun S => none ∉ S) +
      connectedSetsCard edge (fun S => none ∉ S) at hcount
  rw [hrootEdge] at hroot
  rw [hrootEdge, havoidingEdge] at hcount
  have havoiding : connectedSetsCard (forkGlue.graph edge edge) (fun S => none ∉ S) = 2 := by
    omega
  exact ⟨by rw [hroot]; norm_num [armRooted, triangular],
    by rw [havoiding]; norm_num [armAvoiding, triangular, penalty]⟩

private def GadgetVertex : ℕ → Type
  | 0 => PUnit.{1}
  | 1 => Option PUnit.{1}
  | 2 => Option Bool
  | n + 3 => Fin (n + 4)

private instance gadgetVertexFinite (p : ℕ) : Finite (GadgetVertex p) := by
  obtain _ | _ | _ | p := p <;> unfold GadgetVertex <;> infer_instance

private def gadget : (p : ℕ) → SimpleGraph (GadgetVertex p)
  | 0 => ⊥
  | 1 => edge
  | 2 => forkGlue.graph edge edge
  | n + 3 => cycleGraph (n + 4)

private def gadgetRoot : (p : ℕ) → GadgetVertex p
  | 0 => PUnit.unit
  | 1 => none
  | 2 => none
  | n + 3 => (0 : Fin (n + 4))

private theorem gadget_hasArmCounts : ∀ p, HasArmCounts (gadget p) (gadgetRoot p) 0 p
  | 0 => count_singleton_hasArmCounts
  | 1 => count_edge_hasArmCounts
  | 2 => count_fork_hasArmCounts
  | n + 3 => count_cycle_hasArmCounts n

private theorem gadget_bundle_score (R : ℚ) (m : ℕ) :
    bundleScore R (gadgetParts m) = armAvoiding 0 m + R * armRooted 0 m := by
  by_cases h2 : m = 2
  · subst m
    norm_num [gadgetParts, bundleScore, armAvoiding, armRooted, penalty, triangular]
  · simp [gadgetParts, h2, bundleScore, armAvoiding, armRooted, penalty, triangular]

private theorem flower_block_count_bounds {V : Type*} [Finite V] {G : SimpleGraph V}
    {B : Set V} (hB : IsInducedBlock G B) (r : B) :
    let m := Nat.card B - 1
    triangular (m : ℚ) ≤ (connectedSetsCard (G.induce B) (fun S => r ∉ S) : ℚ) ∧
      1 + triangular (m : ℚ) ≤ (rootedCount (G.induce B) r : ℚ) := by
  dsimp only
  let m := Nat.card B - 1
  have hsize := hB.card
  have hcard : Nat.card B = m + 1 := (Nat.sub_add_cancel (by omega)).symm
  have hdel : Nat.card (({r}ᶜ : Set B) : Type _) = m := by
    have h := Set.ncard_compl_add_ncard ({r} : Set B)
    simp only [Set.ncard_singleton, hcard] at h
    exact Nat.add_right_cancel h
  constructor
  · rw [connectedSetsCard_avoiding]
    simpa only [hdel] using connectedSetCount_lower (hB.delete_connected r)
  · by_cases hm : 2 ≤ m
    · have h := (block_bounds (G.induce B) m hm hcard hB.connected hB.delete_connected).2.1 r
      rwa [withMarks_singleton] at h
    · have hm1 : m = 1 := by omega
      have h := rootedCount_ge_card hB.connected r
      rw [hcard, hm1] at h
      change 1 + triangular (m : ℚ) ≤ _
      rw [hm1]
      norm_num [triangular]
      exact_mod_cast h

private theorem connectedSetCount_strict_mono {V : Type*} [Finite V] {H G : SimpleGraph V}
    (h : H < G) : connectedSetCount H < connectedSetCount G := by
  classical
  rw [connectedSetCount_eq, connectedSetCount_eq]
  let f (S : ConnectedSets H (fun _ => True)) : ConnectedSets G (fun _ => True) :=
    ⟨S.val, S.property.1.mono (fun _ _ hadj => h.le hadj), trivial⟩
  have hf : Function.Injective f := by
    intro a b he
    apply Subtype.ext
    exact congrArg (fun z : ConnectedSets G (fun _ => True) => z.val) he
  have hnot : ¬ G ≤ H := not_le_of_gt h
  change ¬ ∀ v w, G.Adj v w → H.Adj v w at hnot
  push Not at hnot
  obtain ⟨v, w, hvw, hmiss⟩ := hnot
  let S : Set V := {v, w}
  let a : S := ⟨v, by simp [S]⟩
  let b : S := ⟨w, by simp [S]⟩
  have hab : a ≠ b := fun he => hvw.ne (congrArg Subtype.val he)
  have hcases (x : S) : x = a ∨ x = b := by
    rcases (Set.mem_insert_iff.mp x.property : x.val = v ∨ x.val ∈ {w}) with hx | hx
    · exact Or.inl (Subtype.ext hx)
    · exact Or.inr (Subtype.ext hx)
  have hc : (G.induce S).Connected := by
    apply (connected_iff_exists_forall_reachable (G := _)).mpr
    refine ⟨a, fun x => ?_⟩
    rcases hcases x with rfl | rfl
    · exact Reachable.rfl
    · exact Adj.reachable hvw
  have hn : ¬ (H.induce S).Connected := by
    have he : H.induce S = ⊥ := by
      ext x y
      rcases hcases x with rfl | rfl <;> rcases hcases y with rfl | rfl
      · exact ⟨fun h => h.ne rfl, False.elim⟩
      · exact ⟨hmiss, False.elim⟩
      · exact ⟨fun h => hmiss h.symm, False.elim⟩
      · exact ⟨fun h => h.ne rfl, False.elim⟩
    intro hconn
    rw [he] at hconn
    exact hab (reachable_bot.mp (hconn a b))
  let x : ConnectedSets G (fun _ => True) := ⟨S, hc, trivial⟩
  have hx : x ∉ Set.range f := by
    rintro ⟨T, he⟩
    have hTS : T.val = S := congrArg
      (fun z : ConnectedSets G (fun _ => True) => z.val) he
    exact hn (hTS ▸ T.property.1)
  let := Fintype.ofFinite (ConnectedSets H (fun _ => True))
  let := Fintype.ofFinite (ConnectedSets G (fun _ => True))
  unfold connectedSetsCard
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_injective_of_notMem f hf hx

private theorem isTree_of_connectedSetCount_eq {V : Type u} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected)
    (he : (connectedSetCount G : ℚ) = triangular (Nat.card V : ℚ)) : G.IsTree := by
  obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
  rcases hTG.lt_or_eq with hlt | rfl
  · have hh : (connectedSetCount T : ℚ) < connectedSetCount G := by
      exact_mod_cast connectedSetCount_strict_mono hlt
    exact False.elim ((not_lt_of_ge (he ▸ connectedSetCount_lower hT.connected)) hh)
  · exact hT

/-- At equality both block counts are minimal. Every vertex deletion is then
a tree, so an induced block of order at least three is a cycle. -/
private theorem flower_block_eq_cycle {V : Type u} [Finite V] {G : SimpleGraph V}
    {B : Set V} (hB : IsInducedBlock G B) (r : B) (hsize : 3 ≤ Nat.card B)
    (hA : (connectedSetsCard (G.induce B) (fun S => r ∉ S) : ℚ) =
      triangular ((Nat.card B - 1 : ℕ) : ℚ))
    (hH : (rootedCount (G.induce B) r : ℚ) =
      1 + triangular ((Nat.card B - 1 : ℕ) : ℚ)) :
    Nonempty (cycleGraph (Nat.card B) ≃g G.induce B) := by
  classical
  let H := G.induce B
  let := Fintype.ofFinite B
  let n := Nat.card B
  let m := n - 1
  have hn : Fintype.card B = n := Nat.card_eq_fintype_card.symm
  have htotal : (connectedSetCount H : ℚ) = 1 + 2 * triangular (m : ℚ) := by
    rw [connectedSetCount_split H r, Nat.cast_add]
    change (rootedCount (G.induce B) r : ℚ) + _ = _
    linarith only [hA, hH]
  have hdel (v : B) : (H.induce ({v}ᶜ : Set B)).IsTree := by
    have hh := flower_block_count_bounds hB v
    change triangular (m : ℚ) ≤ _ ∧ 1 + triangular (m : ℚ) ≤ _ at hh
    have ht := htotal
    rw [connectedSetCount_split H v, Nat.cast_add] at ht
    have hav : (connectedSetsCard H (fun S => v ∉ S) : ℚ) = triangular (m : ℚ) := by
      linarith only [hh.1, hh.2, ht]
    rw [connectedSetsCard_avoiding] at hav
    have hm' : Nat.card (({v}ᶜ : Set B) : Type u) = m := by
      have h := Set.ncard_compl_add_ncard ({v} : Set B)
      simp only [Set.ncard_singleton] at h
      change Nat.card (({v}ᶜ : Set B) : Type u) + 1 = n at h
      omega
    exact isTree_of_connectedSetCount_eq (hB.delete_connected v) (by rw [hm']; exact hav)
  let e := H.edgeFinset.card
  have hdegrees (v : B) : e = H.degree v + (n - 2) := by
    let := Fintype.ofFinite ({v}ᶜ : Set B)
    have h := (hdel v).card_edgeFinset
    have hcompl := H.card_edgeFinset_induce_compl_singleton v
    simp only [edgeFinset, ← Set.ncard_eq_toFinset_card'] at h hcompl
    rw [hcompl] at h
    have hrem := H.card_edgeFinset_deleteIncidenceSet v
    simp only [edgeFinset, ← Set.ncard_eq_toFinset_card'] at hrem
    rw [hrem] at h
    have hc := Set.ncard_compl_add_ncard ({v} : Set B)
    simp only [Set.ncard_singleton] at hc
    have hc' : Fintype.card (({v}ᶜ : Set B) : Type u) + 1 = n := by
      rw [← Nat.card_eq_fintype_card]
      exact hc
    have hle := H.degree_le_card_edgeFinset (v := v)
    simp only [edgeFinset, ← Set.ncard_eq_toFinset_card'] at hle
    change H.edgeFinset.card = _
    simp only [edgeFinset, ← Set.ncard_eq_toFinset_card']
    omega
  let d := H.degree r
  have hdeg (v : B) : H.degree v = d := by
    have h₁ := hdegrees v
    have h₂ := hdegrees r
    change _ = H.degree r
    omega
  have hsum := H.sum_degrees_eq_twice_card_edges
  simp only [hdeg, Finset.sum_const, Finset.card_univ, smul_eq_mul, hn] at hsum
  change n * d = 2 * e at hsum
  have hsumQ : (n : ℚ) * d = 2 * e := by exact_mod_cast hsum
  have he := hdegrees r
  have he' : e + 2 = d + n := by
    change 3 ≤ n at hsize
    change e = d + (n - 2) at he
    omega
  have heQ : (e : ℚ) + 2 = d + n := by exact_mod_cast he'
  have hmul : ((n : ℚ) - 2) * ((d : ℚ) - 2) = 0 := by
    nlinarith only [hsumQ, heQ]
  have hnQ : (3 : ℚ) ≤ n := by exact_mod_cast hsize
  have hdQ : (d : ℚ) = 2 := by
    rcases mul_eq_zero.mp hmul with h | h <;> linarith only [h, hnQ]
  have hd : d = 2 := by exact_mod_cast hdQ
  have h2 (v : B) : H.degree v = 2 := (hdeg v).trans hd
  have hmax : H.maxDegree ≤ 2 := H.maxDegree_le_of_forall_degree_le 2 (fun v => (h2 v).le)
  have hnt : ¬ H.IsAcyclic := by
    intro ha
    have ht : H.IsTree := ⟨hB.connected, ha⟩
    have heq := ht.card_edgeFinset
    rw [hn] at heq
    change e + 1 = n at heq
    omega
  unfold IsAcyclic at hnt
  push Not at hnt
  obtain ⟨v, p, hp⟩ := hnt
  obtain ⟨iso⟩ := cycle_iso_of_connected_degree_le_two H hB.connected hmax p hp
  have hlen : p.length = Nat.card B := by
    simpa only [Nat.card_fin] using Nat.card_congr iso.toEquiv
  exact hlen ▸ ⟨iso⟩

private noncomputable def flowerParts {V : Type*} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) (r : V) [Fintype {i // D.IsLeafAt r i}] : List ℕ :=
  (Finset.univ : Finset {i // D.IsLeafAt r i}).toList.map fun i => Nat.card (D.bag i.val) - 1

private noncomputable def flowerScore {V : Type*} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) (r : V) (R : ℚ) : ℚ :=
  let root : D.flower r := ⟨r, Set.mem_insert _ _⟩
  (connectedSetsCard (G.induce (D.flower r)) (fun S => root ∉ S) : ℚ) +
    R * (rootedCount (G.induce (D.flower r)) root : ℚ)

private theorem flowerParts_spec {V : Type*} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) {r : V} (hr : InTwoBags D.bag r) [Fintype {i // D.IsLeafAt r i}] :
    (flowerParts D r).sum = Nat.card (D.flower r) - 1 ∧
      ∀ p ∈ flowerParts D r, 1 ≤ p := by
  have counts := (D.flower_counts hr).1
  refine ⟨?_, ?_⟩
  · rw [counts, Nat.add_sub_cancel]
    exact Finset.sum_map_toList _ _
  · intro p hp
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    have := (D.block i.val).card
    omega

/-- The rooted score dominates its partition score at every positive coefficient. -/
private theorem induced_flower_bundle {V : Type*} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) {r : V} (hr : InTwoBags D.bag r)
    [Fintype {i // D.IsLeafAt r i}] {R : ℚ} (hR : 0 < R) :
    let I := {i // D.IsLeafAt r i}
    let blockMass (i : I) := Nat.card (D.bag i.val) - 1
    let parts := flowerParts D r
    let score := flowerScore D r R
    bundleScore R parts ≤ score ∧
      (score = bundleScore R parts ↔
        ∀ i : I,
          (connectedSetsCard (G.induce (D.bag i.val))
            (fun S => ⟨r, i.property.1⟩ ∉ S) : ℚ) = triangular (blockMass i : ℚ) ∧
          (rootedCount (G.induce (D.bag i.val)) ⟨r, i.property.1⟩ : ℚ) =
            1 + triangular (blockMass i : ℚ)) ∧
      (score = bundleScore R parts →
        ∀ i : I, Nat.card (D.bag i.val) = 2 ∨
          Nonempty (cycleGraph (Nat.card (D.bag i.val)) ≃g G.induce (D.bag i.val))) := by
  classical
  dsimp only
  let I := {i // D.IsLeafAt r i}
  let b (i : I) := Nat.card (D.bag i.val) - 1
  let P := flowerParts D r
  let t (i : I) := triangular (b i : ℚ)
  let root : D.flower r := ⟨r, Set.mem_insert _ _⟩
  let a (i : I) : ℚ := connectedSetsCard (G.induce (D.bag i.val))
    (fun S => ⟨r, i.property.1⟩ ∉ S)
  let h (i : I) : ℚ := rootedCount (G.induce (D.bag i.val)) ⟨r, i.property.1⟩
  have c := D.flower_counts hr
  dsimp only at c
  have ht (i : I) := flower_block_count_bounds (D.block i.val) ⟨r, i.property.1⟩
  have htA (i : I) : t i ≤ a i := (ht i).1
  have htH (i : I) : 1 + t i ≤ h i := (ht i).2
  have hpos (i : I) : 0 < 1 + t i := by
    have hh := mass_le_triangular (b i)
    have hn := Nat.cast_nonneg (α := ℚ) (b i)
    change 0 < 1 + triangular (b i : ℚ)
    linarith only [hh, hn]
  have hsum : ∑ i, t i ≤ ∑ i, a i := Finset.sum_le_sum (fun i _ => htA i)
  have hprod : ∏ i, (1 + t i) ≤ ∏ i, h i :=
    Finset.prod_le_prod₀ (fun i _ => (hpos i).le) (fun i _ => htH i)
  have hscore : bundleScore R P = (∑ i, t i) + R * ∏ i, (1 + t i) := by
    simp only [P, flowerParts, bundleScore, List.map_map, Finset.sum_map_toList,
      Finset.prod_map_toList]
    rfl
  let score := flowerScore D r R
  have hscore_eq : score = (∑ i, a i) + R * ∏ i, h i := by
    change (connectedSetsCard (G.induce (D.flower r)) (fun S => root ∉ S) : ℚ) +
      R * (rootedCount (G.induce (D.flower r)) root : ℚ) = _
    rw [c.2.1, c.2.2]
    push_cast
    rfl
  have hbound : bundleScore R P ≤ score := by
    rw [hscore, hscore_eq]
    exact add_le_add hsum (mul_le_mul_of_nonneg_left hprod hR.le)
  have heq : score = bundleScore R P ↔ ∀ i, a i = t i ∧ h i = 1 + t i := by
    rw [hscore, hscore_eq]
    constructor
    · intro he
      have hsum_eq : ∑ i, a i = ∑ i, t i := by
        linarith only [hsum, he, mul_le_mul_of_nonneg_left hprod hR.le]
      have hp_eq : ∏ i, h i = ∏ i, (1 + t i) := by
        apply le_antisymm _ hprod
        by_contra hn
        have hp := mul_lt_mul_of_pos_left (lt_of_not_ge hn) hR
        linarith only [hp, he, hsum_eq]
      intro i
      constructor
      · apply le_antisymm _ (htA i)
        by_contra hn
        have hs := Finset.sum_lt_sum (fun j _ => htA j) ⟨i, Finset.mem_univ _, lt_of_not_ge hn⟩
        exact hs.ne hsum_eq.symm
      · apply le_antisymm _ (htH i)
        by_contra hn
        have hp := Finset.prod_lt_prod₀ (fun j _ => hpos j) (fun j _ => htH j)
          ⟨i, Finset.mem_univ _, lt_of_not_ge hn⟩
        exact hp.ne hp_eq.symm
    · intro hcounts
      have ha : a = t := funext fun i => (hcounts i).1
      have hh : h = fun i => 1 + t i := funext fun i => (hcounts i).2
      rw [ha, hh]
  refine ⟨hbound, heq, ?_⟩
  intro he i
  have htight := heq.mp he i
  by_cases hi : Nat.card (D.bag i.val) = 2
  · exact Or.inl hi
  · have hs := (D.block i.val).card
    have hsize : 3 ≤ Nat.card (D.bag i.val) := by omega
    exact Or.inr (flower_block_eq_cycle (D.block i.val) ⟨r, i.property.1⟩
      hsize htight.1 htight.2)

/-- Lemma 17 for the induced flower, with exact equality in the block counts
and partition. The block-count equality is expressed numerically. -/
private theorem induced_flower_score {V : Type*} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) {r : V} (hr : InTwoBags D.bag r)
    [Fintype {i // D.IsLeafAt r i}] (hleaf : ∃ i, D.IsLeafAt r i) {R : ℚ} (hR : 3 ≤ R) :
    let I := {i // D.IsLeafAt r i}
    let blockMass (i : I) := Nat.card (D.bag i.val) - 1
    let parts := (Finset.univ : Finset I).toList.map blockMass
    let m := Nat.card (D.flower r) - 1
    let root : D.flower r := ⟨r, Set.mem_insert _ _⟩
    let score := (connectedSetsCard (G.induce (D.flower r)) (fun S => root ∉ S) : ℚ) +
      R * (rootedCount (G.induce (D.flower r)) root : ℚ)
    armAvoiding 0 m + R * armRooted 0 m ≤ score ∧
      (score = armAvoiding 0 m + R * armRooted 0 m ↔
        (parts = gadgetParts m ∨ (R = 3 ∧ m = 3 ∧ parts = [1, 1, 1])) ∧
          ∀ i : I,
            (connectedSetsCard (G.induce (D.bag i.val))
              (fun S => ⟨r, i.property.1⟩ ∉ S) : ℚ) = triangular (blockMass i : ℚ) ∧
            (rootedCount (G.induce (D.bag i.val)) ⟨r, i.property.1⟩ : ℚ) =
              1 + triangular (blockMass i : ℚ)) ∧
      (score = armAvoiding 0 m + R * armRooted 0 m →
        ∀ i : I, Nat.card (D.bag i.val) = 2 ∨
          Nonempty (cycleGraph (Nat.card (D.bag i.val)) ≃g G.induce (D.bag i.val))) := by
  dsimp only
  let P := flowerParts D r
  let m := Nat.card (D.flower r) - 1
  let target := armAvoiding 0 m + R * armRooted 0 m
  let score := flowerScore D r R
  have ⟨hm, hparts⟩ := flowerParts_spec D hr
  have hmpos : 1 ≤ P.sum := by
    obtain ⟨i, hi⟩ := hleaf
    simp only [P, flowerParts, Finset.sum_map_toList]
    exact (show 1 ≤ Nat.card (D.bag i) - 1 by have := (D.block i).card; omega).trans
      (Finset.single_le_sum (f := fun j : {i // D.IsLeafAt r i} => Nat.card (D.bag j.val) - 1)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨i, hi⟩))
  have hnorm := bundle_normalization hR P hparts hmpos
  change P.sum = m at hm
  rw [hm, gadget_bundle_score] at hnorm
  have hbundle := induced_flower_bundle D hr (show 0 < R by linarith)
  dsimp only at hbundle
  have tight (he : score = target) : score = bundleScore R P :=
    le_antisymm (he.le.trans hnorm.1) hbundle.1
  refine ⟨hnorm.1.trans hbundle.1, ?_, fun he => hbundle.2.2 (tight he)⟩
  constructor
  · intro he
    exact ⟨hnorm.2.mp ((tight he).symm.trans he), hbundle.2.1.mp (tight he)⟩
  · rintro ⟨hP, hcounts⟩
    exact (hbundle.2.1.mpr hcounts).trans (hnorm.2.mpr hP)

private theorem gadget_path_hasArmCounts (p l : ℕ) :
    HasArmCounts (Score.extendPath (gadget p) (gadgetRoot p) l) (Score.tip (gadgetRoot p) l) l p :=
  extendPath_hasArmCounts (gadget_hasArmCounts p) l

private abbrev GadgetPathVertex (p l : ℕ) := Score.Layer (GadgetVertex p) l

private instance gadgetPathFinite (p l : ℕ) : Finite (GadgetPathVertex p l) := by
  let := Fintype.ofFinite (GadgetVertex p)
  exact Finite.of_fintype (Score.Layer (GadgetVertex p) l)

private def gadgetPath (p l : ℕ) : SimpleGraph (GadgetPathVertex p l) :=
  Score.extendPath (gadget p) (gadgetRoot p) l

private def gadgetPathRoot (p l : ℕ) : GadgetPathVertex p l :=
  Score.tip (gadgetRoot p) l

private theorem gadgetPath_card (p l : ℕ) : Nat.card (GadgetPathVertex p l) = p + l + 1 := by
  let := Fintype.ofFinite (GadgetVertex p)
  have hc : Nat.card (GadgetVertex p) = p + 1 := by
    obtain _ | _ | _ | p := p
    · change Nat.card PUnit.{1} = 1
      exact Nat.card_unique
    · change Nat.card (Option PUnit.{1}) = 2
      simp [Nat.card_eq_fintype_card]
    · change Nat.card (Option Bool) = 3
      simp [Nat.card_eq_fintype_card]
    · change Nat.card (Fin (p + 4)) = p + 1 + 1 + 1 + 1
      simp [Nat.add_assoc]
  rw [Nat.card_eq_fintype_card, Score.card_layer, ← Nat.card_eq_fintype_card, hc]
  omega

private theorem onePoint_card {A B X : Type*} [Finite A] [Finite B] (p : OnePoint A B X) :
    Nat.card X + 1 = Nat.card A + Nat.card B := by
  classical
  let e : A ⊕ (({p.b}ᶜ : Set B) : Type _) → X :=
    Sum.elim p.left (fun b => p.right b.val)
  have hi : Function.Injective e := by
    intro x y h
    cases x with
    | inl a =>
      cases y with
      | inl a' => exact congrArg Sum.inl (p.left.injective h)
      | inr b => exact False.elim (b.property ((p.identify a b.val).mp h).2)
    | inr b =>
      cases y with
      | inl a => exact False.elim (b.property ((p.identify a b.val).mp h.symm).2)
      | inr b' => exact congrArg Sum.inr (Subtype.ext (p.right.injective h))
  have hs : Function.Surjective e := by
    intro x
    rcases p.cover x with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact ⟨Sum.inl a, rfl⟩
    · by_cases hb : b = p.b
      · subst b
        exact ⟨Sum.inl p.a, p.root_eq⟩
      · exact ⟨Sum.inr ⟨b, hb⟩, rfl⟩
  have h := Nat.card_congr (Equiv.ofBijective e ⟨hi, hs⟩)
  rw [Nat.card_sum, Nat.card_coe_set_eq] at h
  have hcomp := Set.ncard_compl_add_ncard ({p.b} : Set B)
  rw [Set.ncard_singleton] at hcomp
  omega

private abbrev CutAway {V : Type*} (G : SimpleGraph V) (r : V) :=
  {v : V // Score.IsCut G v ∧ v ≠ r}

private theorem card_cut_or_root {V : Type*} [Finite V] (G : SimpleGraph V) (r : V) :
    Nat.card {v // Score.IsCut G v ∨ v = r} = Nat.card (CutAway G r) + 1 := by
  classical
  let f : CutAway G r ⊕ PUnit.{1} → {v // Score.IsCut G v ∨ v = r}
    | Sum.inl v => ⟨v.val, Or.inl v.property.1⟩
    | Sum.inr _ => ⟨r, Or.inr rfl⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      have hv := congrArg Subtype.val h
      rcases x with x | ⟨⟩ <;> rcases y with y | ⟨⟩
      · exact congrArg Sum.inl (Subtype.ext hv)
      · exact False.elim (x.property.2 hv)
      · exact False.elim (y.property.2 hv.symm)
      · rfl
    · intro x
      by_cases hr : x.val = r
      · exact ⟨Sum.inr PUnit.unit, Subtype.ext hr.symm⟩
      · exact ⟨Sum.inl ⟨x.val, x.property.resolve_right hr, hr⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_sum, Nat.card_unique (α := PUnit.{1})]

private theorem cutCount_eq_away_add_one {V : Type*} [Finite V] (G : SimpleGraph V) (r : V)
    (hr : Score.IsCut G r) : cutCount G = Nat.card (CutAway G r) + 1 := by
  rw [← card_cut_or_root G r]
  apply Nat.card_congr
  apply Equiv.subtypeEquiv (Equiv.refl _)
  intro v
  change Score.IsCut G v ↔ Score.IsCut G v ∨ v = r
  exact ⟨Or.inl, fun hv => hv.elim id fun he => he ▸ hr⟩

private theorem onePoint_cutAway {A B X : Type*} [Finite A] [Finite B]
    [Nontrivial A] [Nontrivial B]
    (p : OnePoint A B X) {G : SimpleGraph A} {H : SimpleGraph B}
    (hG : G.Connected) (hH : H.Connected) :
    Nat.card (CutAway (p.graph G H) (p.left p.a)) =
      Nat.card (CutAway G p.a) + Nat.card (CutAway H p.b) := by
  have leftCut (a : A) (ha : a ≠ p.a) :
      Score.IsCut (p.graph G H) (p.left a) ↔ Score.IsCut G a := by
    simpa only [Score.IsCut, ha, or_false] using p.cut_left_iff G H hH a
  have rightCut (b : B) (hb : b ≠ p.b) :
      Score.IsCut (p.graph G H) (p.right b) ↔ Score.IsCut H b := by
    have h := p.swap.cut_left_iff H G hG b
    rw [p.swap_graph] at h
    simpa only [Score.IsCut, OnePoint.swap, hb, or_false] using h
  let f : CutAway G p.a ⊕ CutAway H p.b → CutAway (p.graph G H) (p.left p.a)
    | Sum.inl a => ⟨p.left a.val, (leftCut a.val a.property.2).mpr a.property.1,
        fun he => a.property.2 (p.left.injective he)⟩
    | Sum.inr b => ⟨p.right b.val, (rightCut b.val b.property.2).mpr b.property.1,
        fun he => b.property.2 ((p.identify p.a b.val).mp he.symm).2⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      have hh := congrArg Subtype.val h
      rcases x with x | x <;> rcases y with y | y
      · exact congrArg Sum.inl (Subtype.ext (p.left.injective hh))
      · exact False.elim (y.property.2 ((p.identify x.val y.val).mp hh).2)
      · exact False.elim (x.property.2 ((p.identify y.val x.val).mp hh.symm).2)
      · exact congrArg Sum.inr (Subtype.ext (p.right.injective hh))
    · rintro ⟨x, hx, hne⟩
      rcases p.cover x with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · have ha : a ≠ p.a := fun h => hne (congrArg p.left h)
        exact ⟨Sum.inl ⟨a, (leftCut a ha).mp hx, ha⟩, rfl⟩
      · have hb : b ≠ p.b := fun h => hne ((congrArg p.right h).trans p.root_eq.symm)
        exact ⟨Sum.inr ⟨b, (rightCut b hb).mp hx, hb⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_sum]

private theorem gadgetPath_nontrivial {p : ℕ} (hp : 1 ≤ p) (l : ℕ) :
    Nontrivial (GadgetPathVertex p l) := by
  classical
  let := Fintype.ofFinite (GadgetPathVertex p l)
  apply Fintype.one_lt_card_iff_nontrivial.mp
  rw [← Nat.card_eq_fintype_card, gadgetPath_card]
  omega

private theorem singleton_connected {V : Type*} [Subsingleton V] (G : SimpleGraph V) (r : V) :
    G.Connected := by
  apply (connected_iff_exists_forall_reachable (G := _)).mpr
  exact ⟨r, fun v => (Subsingleton.elim r v) ▸ Reachable.rfl⟩

private theorem edge_connected : edge.Connected :=
  Score.addLeaf_connected _ _ (singleton_connected _ PUnit.unit)

private theorem edge_not_cut (v : Option PUnit.{1}) : ¬ Score.IsCut edge v := by
  cases v with
  | none => exact Score.addLeaf_isCut_none _ _ (singleton_connected _ PUnit.unit)
  | some v =>
    cases v
    apply not_not_intro
    apply (connected_iff_exists_forall_reachable (G := _)).mpr
    refine ⟨⟨none, by simp⟩, ?_⟩
    rintro ⟨_ | ⟨⟩, h⟩
    · exact Reachable.rfl
    · exact (h rfl).elim

private theorem gadget_connected : ∀ p, (gadget p).Connected
  | 0 => show (⊥ : SimpleGraph PUnit.{1}).Connected from singleton_connected _ PUnit.unit
  | 1 => edge_connected
  | 2 => forkGlue.connected edge edge edge_connected edge_connected
  | _ + 3 => connected_cycleGraph_add_one

private theorem gadget_not_cut_away (p : ℕ) (v : GadgetVertex p) (hv : v ≠ gadgetRoot p) :
    ¬ Score.IsCut (gadget p) v := by
  obtain _ | _ | _ | p := p
  · change PUnit.{1} at v
    cases v
    exact (hv rfl).elim
  · exact edge_not_cut v
  · change Option Bool at v
    match v with
    | none => exact (hv rfl).elim
    | some false =>
      have h := forkGlue.cut_left_iff edge edge edge_connected (some PUnit.unit)
      exact fun hc => (h.mp hc).elim (edge_not_cut _) (by simp [forkGlue])
    | some true =>
      have h := forkGlue.swap.cut_left_iff edge edge edge_connected (some PUnit.unit)
      rw [forkGlue.swap_graph] at h
      exact fun hc => (h.mp hc).elim (edge_not_cut _) (by simp [OnePoint.swap, forkGlue])
  · exact Score.cycle_not_cut (p + 1) v

private theorem gadgetPath_cutAway {p : ℕ} (hp : 1 ≤ p) (l : ℕ) :
    Nat.card (CutAway (gadgetPath p l) (gadgetPathRoot p l)) = l := by
  induction l with
  | zero =>
    have : IsEmpty (CutAway (gadgetPath p 0) (gadgetPathRoot p 0)) :=
      ⟨fun ⟨v, hc, hv⟩ => gadget_not_cut_away p v hv hc⟩
    exact Nat.card_eq_zero.mpr (Or.inl inferInstance)
  | succ l ih =>
    have : Nontrivial (GadgetPathVertex p l) := gadgetPath_nontrivial hp l
    let f : {v : GadgetPathVertex p l //
        Score.IsCut (gadgetPath p l) v ∨ v = gadgetPathRoot p l} →
        CutAway (gadgetPath p (l + 1)) (gadgetPathRoot p (l + 1)) :=
      fun v => ⟨some v.val, (Score.addLeaf_isCut_some (gadgetPath p l)
        (gadgetPathRoot p l) v.val).mpr v.property, by simp [gadgetPathRoot, Score.tip]⟩
    have hf : Function.Bijective f := by
      constructor
      · intro x y h
        exact Subtype.ext (Option.some.inj (congrArg Subtype.val h))
      · rintro ⟨_ | v, hcut, hne⟩
        · exact (hne rfl).elim
        · exact ⟨⟨v, (Score.addLeaf_isCut_some (gadgetPath p l)
            (gadgetPathRoot p l) v).mp hcut⟩, rfl⟩
    rw [← Nat.card_congr (Equiv.ofBijective f hf), card_cut_or_root, ih]

/-- The chain arm formed by merging two arms, or moving a gadget at the seam,
preserves order and cut count and has fewer connected sets after gluing. -/
private theorem replace_gadget_paths_at_cut
    {W X Y X' : Type*} [Finite W] [Finite X] [Finite Y] [Finite X'] [Nontrivial W]
    (outside : SimpleGraph W) (hOutside : outside.Connected) {u v p q : ℕ}
    (inner : OnePoint W (GadgetPathVertex p u) Y)
    (old : OnePoint Y (GadgetPathVertex q v) X)
    (new : OnePoint W (GadgetPathVertex (p + q) (u + v)) X')
    (hOld : old.a = inner.left inner.a) (hNew : new.a = inner.a)
    (hFirst : inner.b = gadgetPathRoot p u) (hSecond : old.b = gadgetPathRoot q v)
    (hReplacement : new.b = gadgetPathRoot (p + q) (u + v))
    (hu : 1 ≤ u) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hR : 3 ≤ (rootedCount outside inner.a : ℚ))
    (hRp : triangular (p : ℚ) ≤ (rootedCount outside inner.a : ℚ) - 1)
    (hRq : v ≠ 0 → triangular (q : ℚ) ≤ (rootedCount outside inner.a : ℚ) - 1) :
    Nat.card X' = Nat.card X ∧
      cutCount (new.graph outside (gadgetPath (p + q) (u + v))) =
        cutCount (old.graph (inner.graph outside (gadgetPath p u)) (gadgetPath q v)) ∧
      connectedSetCount (new.graph outside (gadgetPath (p + q) (u + v))) <
        connectedSetCount (old.graph (inner.graph outside (gadgetPath p u)) (gadgetPath q v)) := by
  constructor
  · have h₁ := onePoint_card inner
    have h₂ := onePoint_card old
    have h₃ := onePoint_card new
    simp only [gadgetPath_card] at h₁ h₂ h₃
    omega
  · refine And.intro ?_ ?_
    · have : Nontrivial (GadgetPathVertex p u) := gadgetPath_nontrivial hp u
      have : Nontrivial (GadgetPathVertex q v) := gadgetPath_nontrivial hq v
      have : Nontrivial (GadgetPathVertex (p + q) (u + v)) :=
        gadgetPath_nontrivial (by omega) (u + v)
      have : Nontrivial Y := inner.left.injective.nontrivial
      have hFirstC : (gadgetPath p u).Connected :=
        Score.extendPath_connected (gadget_connected p) _ _
      have hSecondC : (gadgetPath q v).Connected :=
        Score.extendPath_connected (gadget_connected q) _ _
      have hNewC : (gadgetPath (p + q) (u + v)).Connected :=
        Score.extendPath_connected (gadget_connected (p + q)) _ _
      rw [cutCount_eq_away_add_one _ _ (new.not_connected_delete_root _ _),
        cutCount_eq_away_add_one _ _ (old.not_connected_delete_root _ _),
        onePoint_cutAway new hOutside hNewC,
        onePoint_cutAway old (inner.connected _ _ hOutside hFirstC) hSecondC,
        hOld, onePoint_cutAway inner hOutside hFirstC, hNew, hFirst, hSecond, hReplacement,
        gadgetPath_cutAway hp, gadgetPath_cutAway hq, gadgetPath_cutAway (by omega : 1 ≤ p + q)]
      omega
    · exact cut_replacement_count outside (gadgetPath p u) (gadgetPath q v)
        (gadgetPath (p + q) (u + v)) inner old new hOld hNew hu hp hq
        (hFirst.symm ▸ gadget_path_hasArmCounts p u)
        (hSecond.symm ▸ gadget_path_hasArmCounts q v)
        (hReplacement.symm ▸ gadget_path_hasArmCounts (p + q) (u + v)) hR hRp hRq

private noncomputable def joinAt {A B : Type*} (a : A) (b : B) :
    OnePoint A B (A ⊕ {v : B // v ≠ b}) := by
  classical
  let f (v : B) : A ⊕ {v : B // v ≠ b} :=
    if h : v = b then Sum.inl a else Sum.inr ⟨v, h⟩
  refine ⟨⟨Sum.inl, Sum.inl_injective⟩, ⟨f, ?_⟩, a, b, ?_, ?_⟩
  · intro x y h
    by_cases hx : x = b
    · by_cases hy : y = b
      · exact hx.trans hy.symm
      · exact False.elim (by simpa [f, hx, hy] using h)
    · by_cases hy : y = b
      · exact False.elim (by simpa [f, hx, hy] using h)
      · simpa only [f, dif_neg hx, dif_neg hy, Sum.inr.injEq, Subtype.mk.injEq] using h
  · intro x y
    change Sum.inl x = f y ↔ x = a ∧ y = b
    by_cases hy : y = b <;> simp [f, hy]
  · rintro (x | ⟨y, hy⟩)
    · exact Or.inl ⟨x, rfl⟩
    · exact Or.inr ⟨y, by simp [f, hy]⟩

private theorem flower_mem_not_cut {V : Type*} {G : SimpleGraph V}
    (D : BlockIncidence G) {r v : V} (hr : InTwoBags D.bag r)
    (hv : v ∈ D.flower r) (hne : v ≠ r) : ¬ InTwoBags D.bag v := by
  obtain ⟨i, hi, hvi⟩ := (Set.mem_insert_iff.mp hv).resolve_left hne
  exact fun hc => hi.2 ⟨r, v, hne.symm, hi.1, hvi, hr, hc⟩

private abbrev coreGraph {V : Type*} {G : SimpleGraph V} (D : BlockIncidence G) :=
  (incidenceGraph D.bag).induce D.coreNodes

private def coreCut {V : Type*} {G : SimpleGraph V} (D : BlockIncidence G)
    (v : V) (hv : InTwoBags D.bag v) : D.coreNodes := ⟨.inl v, hv⟩

private theorem coreLeaf_cut {V : Type*} {G : SimpleGraph V} (D : BlockIncidence G)
    (x : D.coreNodes) (hx : OneJoinedPathTrees.degree (coreGraph D) x = 1) :
    ∃ v, x.val = Sum.inl v ∧ InTwoBags D.bag v ∧ ∃ i, D.IsLeafAt v i := by
  obtain ⟨y, hy⟩ := Set.ncard_eq_one.mp hx
  have hunique {z : D.coreNodes} (hz : (coreGraph D).Adj x z) : z = y :=
    Set.mem_singleton_iff.mp (hy ▸ (show z ∈ (coreGraph D).neighborSet x from hz))
  rcases x with ⟨v | i, h⟩
  · refine ⟨v, rfl, h, ?_⟩
    obtain ⟨j, k, hjk, hvj, hvk⟩ := h
    by_cases hj : D.IsInnerBlock j
    · refine ⟨k, hvk, fun hk => hjk ?_⟩
      exact Sum.inr.inj (congrArg Subtype.val
        ((hunique (z := ⟨.inr j, hj⟩) hvj).trans (hunique (z := ⟨.inr k, hk⟩) hvk).symm))
    · exact ⟨j, hvj, hj⟩
  · obtain ⟨v, w, hvw, hvi, hwi, hv, hw⟩ := h
    exact False.elim (hvw (Sum.inl.inj (congrArg Subtype.val
      ((hunique (z := coreCut D v hv) hvi).trans (hunique (z := coreCut D w hw) hwi).symm))))

private theorem core_flowers {V : Type*} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) {r : V} (hr : InTwoBags D.bag r) (hc : 2 ≤ cutCount G) :
    (∀ v, InTwoBags D.bag v → ∃ i, v ∈ D.bag i ∧ D.IsInnerBlock i) ∧
      ∃ z, z ≠ r ∧ InTwoBags D.bag z ∧ ∃ i, D.IsLeafAt z i := by
  classical
  let C := {v : V // Score.IsCut G v}
  let rC : C := ⟨r, (D.cut_iff r).mpr hr⟩
  let : Nontrivial C := Finite.one_lt_card_iff_nontrivial.mp (show 1 < Nat.card C from hc)
  obtain ⟨s, hs⟩ := exists_ne rC
  let : Finite D.Index := D.finiteIndex
  let T := (incidenceGraph D.bag).induce D.coreNodes
  let := Fintype.ofFinite D.coreNodes
  let : DecidableRel T.Adj := Classical.decRel _
  let : Finite T.edgeSet := Subtype.finite
  let vNode (v : V) (hv : InTwoBags D.bag v) : D.coreNodes := ⟨Sum.inl v, hv⟩
  let iNode (i : D.Index) (hi : D.IsInnerBlock i) : D.coreNodes := ⟨Sum.inr i, hi⟩
  have htree : T.IsTree := D.core_isTree hr
  let : Nontrivial D.coreNodes :=
    ⟨⟨vNode r hr, vNode s.val ((D.cut_iff _).mp s.property),
      fun e => hs (Subtype.ext (Sum.inl.inj (congrArg Subtype.val e)).symm)⟩⟩
  refine ⟨fun v hv => ?_, ?_⟩
  · obtain ⟨⟨w | i, hi⟩, ha⟩ := htree.connected.preconnected.exists_adj_of_nontrivial (vNode v hv)
    · exact ha.elim
    · exact ⟨i, ha, hi⟩
  · obtain ⟨x, y, hxy, hx, hy⟩ := htree.exists_ne_and_degree_eq_one
    obtain ⟨v, hv, hvc, hvf⟩ := coreLeaf_cut D x
      (by simpa only [OneJoinedPathTrees.degree, SimpleGraph.ncard_neighborSet] using hx)
    obtain ⟨w, hw, hwc, hwf⟩ := coreLeaf_cut D y
      (by simpa only [OneJoinedPathTrees.degree, SimpleGraph.ncard_neighborSet] using hy)
    by_cases hvr : v = r
    · exact ⟨w, fun hwr => hxy (Subtype.ext (hv.trans
        ((congrArg Sum.inl (hvr.trans hwr.symm)).trans hw.symm))), hwc, hwf⟩
    · exact ⟨v, hvr, hvc, hvf⟩

/-- The actual retained graph contains every cut vertex and a noncut vertex in
a flower at a different core leaf. Its rooted count is at least its order. -/
private theorem retained_rooted_ge_cutCount_add_one {V : Type*} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) (hG : G.Connected) {r : V}
    (hr : InTwoBags D.bag r) (hc : 2 ≤ cutCount G) :
    cutCount G + 1 ≤ rootedCount (G.induce (D.flowerOutside r)) ⟨r, Set.mem_insert _ _⟩ := by
  classical
  let C := {v : V // Score.IsCut G v}
  obtain ⟨hinner, z, hzr, hz, hzf⟩ := core_flowers D hr hc
  let zSep := D.flowerSeparation hG hz (hinner z hz) hzf
  let : Nontrivial (D.flower z) := zSep.flower_nontrivial
  obtain ⟨a, ha⟩ := exists_ne (⟨z, Set.mem_insert _ _⟩ : D.flower z)
  have haz : a.val ≠ z := fun e => ha (Subtype.ext e)
  have hanc := flower_mem_not_cut D hz a.property haz
  have har : a.val ≠ r := fun e => hanc (e.symm ▸ hr)
  have houtside : a.val ∈ D.flowerOutside r := by
    apply Set.mem_insert_of_mem
    intro haf
    obtain ⟨i, hi, hai⟩ := (Set.mem_insert_iff.mp haf).resolve_left har
    obtain ⟨j, hj, haj⟩ := (Set.mem_insert_iff.mp a.property).resolve_left haz
    have hij : i = j := by
      by_contra h
      exact hanc ⟨i, j, h, hai, haj⟩
    exact hi.2 ⟨r, z, hzr.symm, hi.1, hij ▸ hj.1, hr, hz⟩
  let A := D.flowerOutside r
  let f : Option C → A
    | none => ⟨a.val, houtside⟩
    | some v => ⟨v.val, by
        by_cases e : v.val = r
        · exact e.symm ▸ Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (fun hv =>
            flower_mem_not_cut D hr hv e ((D.cut_iff _).mp v.property))⟩
  have hf : Function.Injective f := by
    intro x y he
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some y => exact (hanc ((congrArg Subtype.val he).symm ▸ (D.cut_iff _).mp y.property)).elim
    | some x =>
      cases y with
      | none => exact (hanc ((congrArg Subtype.val he) ▸ (D.cut_iff _).mp x.property)).elim
      | some y => exact congrArg some (Subtype.ext (congrArg (fun a : A => a.val) he))
  have hcard := Nat.card_le_card_of_injective f hf
  rw [Finite.card_option] at hcard
  have hA : (G.induce A).Connected := by
    by_cases hleaf : ∃ i, D.IsLeafAt r i
    · exact (D.flowerSeparation hG hr (hinner r hr) hleaf).outside_connected
    · have he : A = Set.univ := by
        ext v
        refine ⟨fun _ => Set.mem_univ _, fun _ => ?_⟩
        by_cases hvr : v = r
        · exact hvr.symm ▸ Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (fun hv => by
            obtain ⟨i, hi, _⟩ := (Set.mem_insert_iff.mp hv).resolve_left hvr
            exact hleaf ⟨i, hi⟩)
      rw [he]
      exact G.induceUnivIso.connected_iff.mpr hG
  exact hcard.trans (rootedCount_ge_card hA _)

private theorem gadget_eq_star_of_small {m : ℕ} (hm : 1 ≤ m) (hm' : m ≤ 2) :
    gadget m = starGraph (gadgetRoot m) := by
  have h : m = 1 ∨ m = 2 := by omega
  rcases h with rfl | rfl
  · change edge = starGraph (none : Option PUnit.{1})
    ext x y
    rcases x with _ | ⟨⟩ <;> rcases y with _ | ⟨⟩ <;>
      simp [edge, Score.addLeaf]
  · change forkGlue.graph edge edge = starGraph (none : Option Bool)
    have mappedAdj (b : Bool) (f : Option PUnit.{1} ↪ Option Bool)
        (hn : f none = none) (hs : f (some PUnit.unit) = some b) (x y : Option Bool) :
        (edge.map f).Adj x y ↔
          (x = none ∧ y = some b) ∨ (x = some b ∧ y = none) := by
      rw [SimpleGraph.map_adj]
      constructor
      · rintro ⟨(_ | ⟨⟩), (_ | ⟨⟩), h, hx, hy⟩
        · exact h.elim
        · exact Or.inl ⟨hx.symm.trans hn, hy.symm.trans hs⟩
        · exact Or.inr ⟨hx.symm.trans hs, hy.symm.trans hn⟩
        · exact h.elim
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨none, some PUnit.unit, rfl, hn, hs⟩
        · exact ⟨some PUnit.unit, none, rfl, hs, hn⟩
    ext x y
    change (edge.map forkGlue.left).Adj x y ∨ (edge.map forkGlue.right).Adj x y ↔ _
    rw [mappedAdj false _ rfl rfl, mappedAdj true _ rfl rfl]
    rcases x with _ | (_ | _) <;> rcases y with _ | (_ | _) <;> simp

private theorem cycle_iso_gadget_at_root {F : Type*} {H : SimpleGraph F} (root : F)
    {m : ℕ} (hm : 3 ≤ m) (hcycle : Nonempty (cycleGraph (m + 1) ≃g H)) :
    ∃ e : H ≃g gadget m, e root = gadgetRoot m := by
  obtain _ | _ | _ | m := m
  all_goals try omega
  obtain ⟨e⟩ := hcycle
  let a := e.symm root
  let rot : cycleGraph (m + 4) ≃g cycleGraph (m + 4) :=
    { toEquiv := Equiv.addRight a
      map_rel_iff' := by
        intro x y
        change (cycleGraph (m + 4)).Adj (x + a) (y + a) ↔ _
        simp [cycleGraph_adj, add_sub_add_right_eq_sub] }
  have he : (rot.trans e) 0 = root := by
    change e (0 + a) = root
    rw [zero_add]
    exact RelIso.apply_symm_apply e root
  exact ⟨(rot.trans e).symm, (rot.trans e).symm_apply_eq.mpr he.symm⟩

/-- Outside the coefficient-three tie at mass three, equality identifies
the induced flower with the standard rooted gadget. -/
private theorem flower_iso_gadget_of_equality {V : Type*} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) {r : V} (hr : InTwoBags D.bag r)
    (hF : (G.induce (D.flower r)).Connected) (hleaf : ∃ i, D.IsLeafAt r i)
    {R : ℚ} (hR : 3 ≤ R) (hnoTie : ¬ (R = 3 ∧ Nat.card (D.flower r) - 1 = 3))
    (heq :
      let m := Nat.card (D.flower r) - 1
      let root : D.flower r := ⟨r, Set.mem_insert _ _⟩
      (connectedSetsCard (G.induce (D.flower r)) (fun S => root ∉ S) : ℚ) +
        R * (rootedCount (G.induce (D.flower r)) root : ℚ) =
        armAvoiding 0 m + R * armRooted 0 m) :
    let m := Nat.card (D.flower r) - 1
    ∃ e : G.induce (D.flower r) ≃g gadget m, e ⟨r, Set.mem_insert _ _⟩ = gadgetRoot m := by
  classical
  let : Finite D.Index := D.finiteIndex
  let I := {i // D.IsLeafAt r i}
  let := Fintype.ofFinite I
  let P := (Finset.univ : Finset I).toList.map fun i => Nat.card (D.bag i.val) - 1
  let F := D.flower r
  let H := G.induce F
  let root : F := ⟨r, Set.mem_insert _ _⟩
  let m := Nat.card F - 1
  change ∃ e : H ≃g gadget m, e root = gadgetRoot m
  obtain ⟨j, hj⟩ := hleaf
  let i : I := ⟨j, hj⟩
  have hsub (i : I) : D.bag i.val ⊆ F :=
    fun _ hv => Set.mem_insert_of_mem _ ⟨i.val, i.property, hv⟩
  have hnt : Nontrivial F := by
    let : Nontrivial (D.bag i.val) :=
      Finite.one_lt_card_iff_nontrivial.mp (D.block i.val).card
    exact (Set.inclusion_injective (hsub i)).nontrivial
  have hcard : Nat.card F = m + 1 := by
    have h := Finite.one_lt_card (α := F)
    dsimp only [m]
    omega
  have hm : 1 ≤ m := by
    have h := Finite.one_lt_card (α := F)
    omega
  have hscore := induced_flower_score D hr ⟨j, hj⟩ hR
  have hP : P = gadgetParts m :=
    ((hscore.2.1.mp heq).1).resolve_right (fun h => hnoTie ⟨h.1, h.2.1⟩)
  by_cases hm' : m ≤ 2
  · have hcards (k : I) : Nat.card (D.bag k.val) = 2 := by
      have hmem : Nat.card (D.bag k.val) - 1 ∈ P :=
        List.mem_map.mpr ⟨k, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩
      rw [hP] at hmem
      have hcases : m = 1 ∨ m = 2 := by omega
      have hmass : Nat.card (D.bag k.val) - 1 = 1 := by
        rcases hcases with h | h <;> simpa [gadgetParts, h] using hmem
      have hsize := (D.block k.val).card
      omega
    have noLeafEdge {x y : F} (hx : x ≠ root) (hy : y ≠ root) : ¬ H.Adj x y := by
      intro hxy
      have hxr : x.val ≠ r := fun e => hx (Subtype.ext e)
      have hyr : y.val ≠ r := fun e => hy (Subtype.ext e)
      obtain ⟨k, hk, hxk⟩ := (Set.mem_insert_iff.mp x.property).resolve_left hxr
      obtain ⟨l, hxl, hyl⟩ := D.cover_edge (show G.Adj x.val y.val from hxy)
      have hlk : l = k := by
        by_contra h
        exact flower_mem_not_cut D hr x.property hxr ⟨l, k, h, hxl, hxk⟩
      obtain ⟨_, _, only⟩ :=
        (Nat.card_eq_two_iff' (⟨r, hk.1⟩ : D.bag k)).mp (hcards ⟨k, hk⟩)
      have ex := only ⟨x.val, hxk⟩ (fun e => hxr (congrArg Subtype.val e))
      have ey := only ⟨y.val, hlk ▸ hyl⟩ (fun e => hyr (congrArg Subtype.val e))
      exact hxy.ne (Subtype.ext (congrArg (fun v : D.bag k => v.val) (ex.trans ey.symm)))
    have adjRoot (x : F) (hx : x ≠ root) : H.Adj x root := by
      obtain ⟨y, hxy⟩ := hF.preconnected.exists_adj_of_nontrivial x
      by_cases hy : y = root
      · exact hy ▸ hxy
      · exact (noLeafEdge hx hy hxy).elim
    have hstar : H = starGraph root := by
      ext x y
      rw [starGraph_adj]
      refine ⟨fun h => ⟨h.ne, ?_⟩, ?_⟩
      · by_contra hn
        exact noLeafEdge (fun hx => hn (Or.inl hx)) (fun hy => hn (Or.inr hy)) h
      · rintro ⟨hne, hx | hy⟩
        · exact hx.symm ▸ (adjRoot y (hx ▸ hne.symm)).symm
        · exact hy.symm ▸ adjRoot x (hy ▸ hne)
    have hsize : Nat.card (GadgetVertex m) = m + 1 := by
      simpa only [Nat.add_zero] using gadgetPath_card m 0
    obtain ⟨e⟩ := Finite.card_eq.mp (hcard.trans hsize.symm)
    let f := e.trans (Equiv.swap (e root) (gadgetRoot m))
    have hf : f root = gadgetRoot m := by simp [f]
    refine ⟨{ toEquiv := f, map_rel_iff' := ?_ }, hf⟩
    intro x y
    change (gadget m).Adj (f x) (f y) ↔ H.Adj x y
    rw [gadget_eq_star_of_small hm hm', hstar, ← hf]
    simp only [starGraph_adj, f.injective.eq_iff, ne_eq]
  · have hP' : P = [m] := by simpa [gadgetParts, show m ≠ 2 by omega] using hP
    have hlen : Fintype.card I = 1 := by
      simpa [P] using congrArg List.length hP'
    let : Subsingleton I := Fintype.card_le_one_iff_subsingleton.mp hlen.le
    have hset : F = D.bag i.val := by
      ext v
      refine ⟨fun hv => ?_, fun hv => hsub i hv⟩
      rcases Set.mem_insert_iff.mp hv with h | ⟨k, hk, hvk⟩
      · exact h.symm ▸ i.property.1
      · exact congrArg Subtype.val (Subsingleton.elim (⟨k, hk⟩ : I) i) ▸ hvk
    have hcycle : Nonempty (cycleGraph (Nat.card F) ≃g H) := by
      have ht := hscore.2.2 heq i
      have hne : Nat.card (D.bag i.val) ≠ 2 := by
        rw [← hset, hcard]
        omega
      change Nonempty (cycleGraph (Nat.card F) ≃g G.induce F)
      rw [hset]
      exact ht.resolve_left hne
    have hlarge : 3 ≤ m := by omega
    have hc : Nonempty (cycleGraph (m + 1) ≃g H) := by rw [← hcard]; exact hcycle
    exact cycle_iso_gadget_at_root root hlarge hc

/-- Substituting the normalized gadget preserves order and cut count and weakly
decreases the number of connected sets. Above coefficient three, a tie
forces a rooted isomorphism to the original flower. -/
private theorem replace_induced_flower {V : Type*} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) (hG : G.Connected) {r : V} (hr : InTwoBags D.bag r)
    (hinner : ∃ i, r ∈ D.bag i ∧ D.IsInnerBlock i) (hleaf : ∃ i, D.IsLeafAt r i)
    (hR : 3 ≤ rootedCount (G.induce (D.flowerOutside r)) ⟨r, Set.mem_insert _ _⟩) :
    let sep := D.flowerSeparation hG hr hinner hleaf
    let m := Nat.card (D.flower r) - 1
    let Q := D.flowerOutside r ⊕ {v : GadgetVertex m // v ≠ gadgetRoot m}
    let H : SimpleGraph Q := (joinAt sep.onePoint.a (gadgetRoot m)).graph
      (G.induce (D.flowerOutside r)) (gadget m)
    H.Connected ∧ Nat.card Q = Nat.card V ∧ cutCount H = cutCount G ∧
      connectedSetCount H ≤ connectedSetCount G ∧
      (3 < rootedCount (G.induce (D.flowerOutside r)) ⟨r, Set.mem_insert _ _⟩ →
        connectedSetCount H = connectedSetCount G →
        ∃ e : G.induce (D.flower r) ≃g gadget m,
          e ⟨r, Set.mem_insert _ _⟩ = gadgetRoot m) := by
  classical
  dsimp only
  let sep := D.flowerSeparation hG hr hinner hleaf
  let A := D.flowerOutside r
  let F := D.flower r
  let W := G.induce A
  let K := G.induce F
  let m := Nat.card F - 1
  let Q := A ⊕ {v : GadgetVertex m // v ≠ gadgetRoot m}
  let seam := joinAt sep.onePoint.a (gadgetRoot m)
  let H : SimpleGraph Q := seam.graph W (gadget m)
  let : Finite D.Index := D.finiteIndex
  let := Fintype.ofFinite {i // D.IsLeafAt r i}
  let := Fintype.ofFinite A
  let := Fintype.ofFinite {v : GadgetVertex m // v ≠ gadgetRoot m}
  let : Finite Q := Finite.of_fintype _
  let : Nontrivial A := sep.outside_nontrivial
  let : Nontrivial F := sep.flower_nontrivial
  have hFcard : 2 ≤ Nat.card F := Finite.one_lt_card
  have hm : 1 ≤ m := by
    change 1 ≤ Nat.card F - 1
    omega
  have hFmass : m + 1 = Nat.card F := Nat.sub_add_cancel (by omega)
  let : Nontrivial (GadgetVertex m) := gadgetPath_nontrivial hm 0
  have hsize : Nat.card (GadgetVertex m) = m + 1 := by
    simpa only [Nat.add_zero] using gadgetPath_card m 0
  have hK : K.Connected := sep.flower_connected
  have hW : W.Connected := sep.outside_connected
  change H.Connected ∧ Nat.card Q = Nat.card V ∧ cutCount H = cutCount G ∧ _
  refine ⟨seam.connected W (gadget m) hW (gadget_connected m), ?_, ?_, ?_⟩
  · have hOld := onePoint_card sep.onePoint
    have hNew := onePoint_card seam
    change Nat.card V + 1 = Nat.card A + Nat.card F at hOld
    change Nat.card Q + 1 = Nat.card A + Nat.card (GadgetVertex m) at hNew
    rw [hsize, hFmass] at hNew
    omega
  · have hOld : cutCount G = Nat.card (CutAway W sep.onePoint.a) +
        Nat.card (CutAway K sep.onePoint.b) + 1 := by
      refine (congrArg cutCount sep.graph_eq).trans ?_
      rw [cutCount_eq_away_add_one _ _
        (sep.onePoint.not_connected_delete_root _ _), onePoint_cutAway sep.onePoint hW hK]
    have hnew : cutCount H = Nat.card (CutAway W sep.onePoint.a) +
        Nat.card (CutAway (gadget m) (gadgetRoot m)) + 1 := by
      change cutCount (seam.graph W (gadget m)) = _
      rw [cutCount_eq_away_add_one _ _ (seam.not_connected_delete_root _ _),
        onePoint_cutAway seam hW (gadget_connected m)]
      rfl
    have hOldZero : Nat.card (CutAway K sep.onePoint.b) = 0 := by
      apply Nat.card_eq_zero.mpr
      exact Or.inl ⟨fun v => v.property.1 (sep.delete_flower_other v.val v.property.2)⟩
    have hNewZero : Nat.card (CutAway (gadget m) (gadgetRoot m)) = 0 :=
      gadgetPath_cutAway hm 0
    rw [hOld, hnew, hOldZero, hNewZero]
  · have hrootA : (⟨r, Set.mem_insert _ _⟩ : A) = sep.onePoint.a := by
      apply Subtype.ext
      exact sep.root.symm
    have hrootF : (⟨r, Set.mem_insert _ _⟩ : F) = sep.onePoint.b :=
      Subtype.ext sep.flowerRoot.symm
    rw [hrootA] at hR
    have hR' : (3 : ℚ) ≤ rootedCount W sep.onePoint.a := by exact_mod_cast hR
    have h := (induced_flower_score D hr hleaf hR').1
    change armAvoiding 0 m + (rootedCount W sep.onePoint.a : ℚ) * armRooted 0 m ≤
      (connectedSetsCard K (fun S => (⟨r, Set.mem_insert _ _⟩ : F) ∉ S) : ℚ) +
        (rootedCount W sep.onePoint.a : ℚ) *
          (rootedCount K (⟨r, Set.mem_insert _ _⟩ : F) : ℚ) at h
    rw [hrootF] at h
    have hg := gadget_hasArmCounts m
    have hdiff : (connectedSetCount G : ℚ) - (connectedSetCount H : ℚ) =
        ((connectedSetsCard K (fun S => sep.onePoint.b ∉ S) : ℚ) +
          (rootedCount W sep.onePoint.a : ℚ) * (rootedCount K sep.onePoint.b : ℚ)) -
        (armAvoiding 0 m + (rootedCount W sep.onePoint.a : ℚ) * armRooted 0 m) := by
      have hnew : connectedSetCount H = _ := seam.connectedSetCount_graph W (gadget m)
      rw [congrArg connectedSetCount sep.graph_eq, sep.onePoint.connectedSetCount_graph, hnew]
      push_cast
      change _ - ((rootedCount W sep.onePoint.a : ℚ) *
          (rootedCount (gadget m) (gadgetRoot m) : ℚ) +
          (connectedSetsCard W (fun S => sep.onePoint.a ∉ S) : ℚ) +
          (connectedSetsCard (gadget m) (fun S => gadgetRoot m ∉ S) : ℚ)) = _
      rw [hg.rooted, hg.avoiding]
      ring
    constructor
    · apply (Nat.cast_le (α := ℚ)).mp
      change (connectedSetCount H : ℚ) ≤ (connectedSetCount G : ℚ)
      linarith only [h, hdiff]
    · intro hstrict heq
      rw [hrootA] at hstrict
      have hstrictQ : (3 : ℚ) < rootedCount W sep.onePoint.a := by exact_mod_cast hstrict
      apply flower_iso_gadget_of_equality D hr hK hleaf hstrictQ.le
        (fun h => hstrictQ.ne h.1.symm)
      dsimp only
      rw [hrootF]
      have heqQ := congrArg (fun n : ℕ => (n : ℚ)) heq
      change (connectedSetCount H : ℚ) = (connectedSetCount G : ℚ) at heqQ
      linarith only [heqQ, hdiff]

/-- Every flower of a minimizer with at least three cut vertices is the
normalized gadget of its mass, with the cut vertex identified as its root. -/
private theorem minimizer_flower_iso {V : Type u} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) (hG : G.Connected) (hc : 3 ≤ cutCount G)
    (hmin : ∀ (W : Type u) [Finite W] (H : SimpleGraph W), H.Connected →
      Nat.card W = Nat.card V → cutCount H = cutCount G →
      connectedSetCount G ≤ connectedSetCount H)
    {r : V} (hr : Score.IsCut G r) :
    let m := Nat.card (D.flower r) - 1
    ∃ e : G.induce (D.flower r) ≃g gadget m,
      e ⟨r, Set.mem_insert _ _⟩ = gadgetRoot m := by
  classical
  have hr' := (D.cut_iff r).mp hr
  by_cases hleaf : ∃ i, D.IsLeafAt r i
  · have hc' : 2 ≤ cutCount G := by omega
    have hinner := (core_flowers D hr' hc').1 r hr'
    have hbound := retained_rooted_ge_cutCount_add_one D hG hr' hc'
    have hstrict : 3 < rootedCount (G.induce (D.flowerOutside r))
        ⟨r, Set.mem_insert _ _⟩ := by omega
    have h := replace_induced_flower D hG hr' hinner hleaf hstrict.le
    exact h.2.2.2.2 hstrict (le_antisymm h.2.2.2.1 (hmin _ _ h.1 h.2.1 h.2.2.1))
  · let F := D.flower r
    let root : F := ⟨r, Set.mem_insert _ _⟩
    have hall (v : F) : v = root := by
      apply Subtype.ext
      rcases Set.mem_insert_iff.mp v.property with h | ⟨i, hi, _⟩
      · exact h
      · exact (hleaf ⟨i, hi⟩).elim
    let : Subsingleton F := ⟨fun a b => (hall a).trans (hall b).symm⟩
    let : Nonempty F := ⟨root⟩
    have hm : Nat.card F - 1 = 0 := by rw [Nat.card_unique]
    change ∃ e : G.induce F ≃g gadget (Nat.card F - 1), e root = gadgetRoot _
    rw [hm]
    let e : F ≃ PUnit.{1} :=
      { toFun := fun _ => PUnit.unit
        invFun := fun _ => root
        left_inv := fun x => (hall x).symm
        right_inv := fun x => Subsingleton.elim _ x }
    exact ⟨{ toEquiv := e
             map_rel_iff' := fun {x y} => ⟨False.elim, fun h => h.ne (Subsingleton.elim x y)⟩ },
      rfl⟩

open scoped Sym2

private noncomputable def flowerMass {V : Type*} {G : SimpleGraph V}
    (D : BlockIncidence G) (v : V) : ℕ :=
  Nat.card (D.flower v) - 1

/-- An obstruction to a chain is a large inner block, a branching cut, or
an internal cut supporting a leaf block. -/
private def badCoreNode {V : Type*} {G : SimpleGraph V} (D : BlockIncidence G)
    (x : D.coreNodes) : Prop :=
  match x.val with
  | .inl v => 3 ≤ OneJoinedPathTrees.degree (coreGraph D) x ∨
      (2 ≤ OneJoinedPathTrees.degree (coreGraph D) x ∧ ∃ i, D.IsLeafAt v i)
  | .inr i => 3 ≤ Nat.card (D.bag i)

private theorem coreBlock_degree_le_card {V : Type*} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) (i : D.Index) (hi : D.IsInnerBlock i) :
    OneJoinedPathTrees.degree (coreGraph D) ⟨.inr i, hi⟩ ≤ Nat.card (D.bag i) := by
  let f : (coreGraph D).neighborSet ⟨.inr i, hi⟩ → D.bag i := fun
    | ⟨⟨.inl v, _⟩, hv⟩ => ⟨v, hv⟩
    | ⟨⟨.inr _, _⟩, hv⟩ => hv.elim
  rw [OneJoinedPathTrees.degree, Set.ncard_def]
  apply Nat.card_le_card_of_injective f
  rintro ⟨⟨v | j, hv⟩, ha⟩ ⟨⟨w | k, hw⟩, hb⟩ he
  · exact Subtype.ext (Subtype.ext (congrArg Sum.inl (congrArg Subtype.val he)))
  · exact hb.elim
  · exact ha.elim
  · exact ha.elim

private theorem goodCoreNode_degree_le_two {V : Type*} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) {x : D.coreNodes} (hx : ¬ badCoreNode D x) :
    OneJoinedPathTrees.degree (coreGraph D) x ≤ 2 := by
  rcases x with ⟨v | i, h⟩
  · change ¬ (3 ≤ OneJoinedPathTrees.degree (coreGraph D) ⟨.inl v, h⟩ ∨ _) at hx
    exact Nat.le_of_lt_succ (Nat.lt_of_not_ge (fun hd => hx (Or.inl hd)))
  · change ¬ 3 ≤ Nat.card (D.bag i) at hx
    exact (coreBlock_degree_le_card D i h).trans (by omega)

private theorem flowerMass_pos_of_leaf {V : Type*} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) {v : V} {i : D.Index} (hi : D.IsLeafAt v i) :
    1 ≤ flowerMass D v := by
  have hsub : D.bag i ⊆ D.flower v := fun w hw =>
    Set.mem_insert_of_mem _ ⟨i, hi, hw⟩
  have hcard := Nat.card_le_card_of_injective (Set.inclusion hsub) (Set.inclusion_injective hsub)
  have hblock := (D.block i).card
  unfold flowerMass
  omega

private theorem largest_core_leaf {V : Type*} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) (hc : 2 ≤ cutCount G) :
    ∃ (r : V) (hr : InTwoBags D.bag r),
      OneJoinedPathTrees.degree (coreGraph D) (coreCut D r hr) = 1 ∧
      1 ≤ flowerMass D r ∧
      ∀ (v : V) (hv : InTwoBags D.bag v),
        OneJoinedPathTrees.degree (coreGraph D) (coreCut D v hv) = 1 →
        flowerMass D v ≤ flowerMass D r := by
  classical
  let C := {v : V // Score.IsCut G v}
  let : Nontrivial C := Finite.one_lt_card_iff_nontrivial.mp (show 1 < Nat.card C from hc)
  obtain ⟨a, b, hab⟩ := exists_pair_ne C
  let f (v : C) := coreCut D v.val ((D.cut_iff _).mp v.property)
  have hf : Function.Injective f := by
    intro v w h
    exact Subtype.ext (Sum.inl.inj (congrArg Subtype.val h))
  let : Nontrivial D.coreNodes := ⟨⟨f a, f b, fun h => hab (hf h)⟩⟩
  let : Finite D.Index := D.finiteIndex
  let := Fintype.ofFinite D.coreNodes
  let := Fintype.ofFinite C
  let : DecidableRel (coreGraph D).Adj := Classical.decRel _
  let : Finite (coreGraph D).edgeSet := Subtype.finite
  have hT := D.core_isTree ((D.cut_iff _).mp a.property)
  obtain ⟨x, y, hxy, hx, hy⟩ := hT.exists_ne_and_degree_eq_one
  have hx' : OneJoinedPathTrees.degree (coreGraph D) x = 1 := by
    simpa only [OneJoinedPathTrees.degree, SimpleGraph.ncard_neighborSet] using hx
  obtain ⟨u, hu, huc, _⟩ := coreLeaf_cut D x hx'
  have hux : f ⟨u, (D.cut_iff u).mpr huc⟩ = x := Subtype.ext hu.symm
  let leaves := Finset.univ.filter (fun v : C =>
    OneJoinedPathTrees.degree (coreGraph D) (f v) = 1)
  have hleaves : leaves.Nonempty :=
    ⟨⟨u, (D.cut_iff u).mpr huc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hux ▸ hx'⟩⟩
  obtain ⟨r, hr, hrmax⟩ := leaves.exists_max_image (fun v => flowerMass D v.val) hleaves
  have hrdeg := (Finset.mem_filter.mp hr).2
  obtain ⟨v, hv, _, i, hi⟩ := coreLeaf_cut D (f r) hrdeg
  have he : r.val = v := Sum.inl.inj hv
  have hmass : 1 ≤ flowerMass D r.val := he.symm ▸ flowerMass_pos_of_leaf D hi
  refine ⟨r.val, (D.cut_iff _).mp r.property, hrdeg, hmass, fun w hw hwdeg => ?_⟩
  exact hrmax ⟨w, (D.cut_iff w).mpr hw⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwdeg⟩)

private theorem two_vertex_bag_eq_pair {V : Type*} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) {i : D.Index} {v w : V}
    (hcard : Nat.card (D.bag i) = 2) (hv : v ∈ D.bag i) (hw : w ∈ D.bag i) (hne : v ≠ w) :
    D.bag i = {v, w} := by
  symm
  apply Set.eq_of_subset_of_ncard_le _ _ (Set.toFinite _)
  · intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact hv
    · exact (Set.mem_singleton_iff.mp hx).symm ▸ hw
  · rw [Set.ncard_pair hne]
    exact hcard.le

private theorem bridge_of_two_vertex_block {V : Type*} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) {i : D.Index} {v w : V}
    (hcard : Nat.card (D.bag i) = 2) (hv : v ∈ D.bag i) (hw : w ∈ D.bag i) (hne : v ≠ w) :
    G.Adj v w ∧ G.IsBridge s(v, w) := by
  have hbag := two_vertex_bag_eq_pair D hcard hv hw hne
  have ha : G.Adj v w := by
    let a : D.bag i := ⟨v, hv⟩
    let b : D.bag i := ⟨w, hw⟩
    let : Nontrivial (D.bag i) := ⟨⟨a, b, fun e => hne (congrArg Subtype.val e)⟩⟩
    obtain ⟨x, hx⟩ := (D.block i).connected.preconnected.exists_adj_of_nontrivial a
    have hax : G.Adj v x.val := hx
    have hmem : x.val ∈ ({v, w} : Set V) :=
      Eq.mp (congrArg (fun S : Set V => x.val ∈ S) hbag) x.property
    have hxmem : x.val = v ∨ x.val = w :=
      Set.mem_insert_iff.mp hmem
    rwa [hxmem.resolve_left hax.ne.symm] at hax
  let T := incidenceGraph D.bag
  have he : T.Adj (.inl v) (.inr i) := hv
  have hb := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp D.isTree.isAcyclic he
  let split := BridgeSplit.ofBridge he hb
  have hwout : Sum.inl w ∉ split.side := by
    intro h
    have hwi : T.Adj (.inl w) (.inr i) := hw
    exact hne (Sum.inl.inj ((split.cross h split.target).mp hwi).1).symm
  refine ⟨ha, SimpleGraph.isBridge_iff.mpr (fun h => hwout ?_)⟩
  have hstay : ∀ ⦃a b : V⦄, (G.deleteEdges {s(v, w)}).Adj a b →
      Sum.inl a ∈ split.side → Sum.inl b ∈ split.side := by
    intro a b hab has
    obtain ⟨hab, hdeleted⟩ := SimpleGraph.deleteEdges_adj.mp hab
    obtain ⟨j, haj, hbj⟩ := D.cover_edge hab
    by_contra hbs
    by_cases hjs : Sum.inr j ∈ split.side
    · have hjb : T.Adj (.inr j) (.inl b) := hbj
      exact Sum.inr_ne_inl ((split.cross hjs hbs).mp hjb).1
    · have haj' : T.Adj (.inl a) (.inr j) := haj
      obtain ⟨eav, eji⟩ := (split.cross has hjs).mp haj'
      have eav : a = v := Sum.inl.inj eav
      have hbi : b ∈ D.bag i := Sum.inr.inj eji ▸ hbj
      rw [hbag, Set.mem_insert_iff, Set.mem_singleton_iff] at hbi
      have ebw := hbi.resolve_left (by simpa only [eav] using hab.ne.symm)
      exact hdeleted (by simp only [eav, ebw, Set.mem_singleton_iff])
  have stays {a : V} (h : (G.deleteEdges {s(v, w)}).Reachable v a) :
      Sum.inl a ∈ split.side := by
    have hwalk := (SimpleGraph.reachable_iff_reflTransGen _ _).mp h
    clear h
    induction hwalk with
    | refl => exact split.source
    | tail _ hlast ih => exact hstay hlast ih
  exact stays h

/-- The vertices on the child side of a core edge, after deleting that edge. -/
private def coreSector {V : Type*} {G : SimpleGraph V} (D : BlockIncidence G)
    (b c : D.coreNodes) : Set D.coreNodes :=
  {x | ((coreGraph D).deleteEdges {s(b, c)}).Reachable c x}

private theorem dist_lt_of_mem_bridge_sector {W : Type*} {T : SimpleGraph W}
    (hT : T.IsTree) {r b c x : W} (hbc : T.Adj b c) (hout : T.dist r b < T.dist r c)
    (hx : (T.deleteEdges {s(b, c)}).Reachable c x) : T.dist r b < T.dist r x := by
  classical
  let H := T.deleteEdges {s(b, c)}
  have hb : ¬ H.Reachable b c :=
    SimpleGraph.isBridge_iff.mp
      (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hbc)
  have hroot : ¬ H.Reachable r c := by
    intro hrc
    obtain ⟨p, _, hp⟩ := hT.connected.exists_path_of_dist r b
    have he := p.mem_edges_of_not_reachable_deleteEdges (fun h => hb (h.symm.trans hrc))
    have hm := p.snd_mem_support_of_mem_edges he
    have hle := (SimpleGraph.dist_le (p.takeUntil c hm)).trans (p.length_takeUntil_le_length hm)
    omega
  have hcross : ¬ H.Reachable r x := fun h => hroot (h.trans hx.symm)
  obtain ⟨p, _, hp⟩ := hT.connected.exists_path_of_dist r x
  have he := p.mem_edges_of_not_reachable_deleteEdges hcross
  have hm := p.snd_mem_support_of_mem_edges he
  have hle := (SimpleGraph.dist_le (p.takeUntil c hm)).trans (p.length_takeUntil_le_length hm)
  omega

private structure CoreSectorPath {V : Type*} {G : SimpleGraph V} (D : BlockIncidence G)
    (b c : D.coreNodes) : Prop where
  good : ∀ x ∈ coreSector D b c, ¬ badCoreNode D x
  bridges : ∀ i (hi : D.IsInnerBlock i), (⟨.inr i, hi⟩ : D.coreNodes) ∈ coreSector D b c →
    ∃ v w : V, v ≠ w ∧ InTwoBags D.bag v ∧ InTwoBags D.bag w ∧
      D.bag i = {v, w} ∧ G.Adj v w ∧ G.IsBridge s(v, w)
  entry_degree : OneJoinedPathTrees.degree ((coreGraph D).induce (coreSector D b c))
    ⟨c, SimpleGraph.Reachable.rfl⟩ ≤ 1
  path : ∃ n, Nonempty (SimpleGraph.pathGraph (n + 1) ≃g (coreGraph D).induce (coreSector D b c))

/-- A sector beyond a deepest obstruction is a path. Every inner block
in it is a bridge, and its internal cuts carry no flower. -/
private theorem deepest_core_sector {V : Type*} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) {r b c : D.coreNodes} (hT : (coreGraph D).IsTree)
    (hmax : ∀ x, badCoreNode D x → (coreGraph D).dist r x ≤ (coreGraph D).dist r b)
    (hbc : (coreGraph D).Adj b c) (hout : (coreGraph D).dist r b < (coreGraph D).dist r c) :
    CoreSectorPath D b c := by
  let : Finite D.Index := D.finiteIndex
  have hb := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hbc
  have hgood (x : D.coreNodes) (hx : x ∈ coreSector D b c) : ¬ badCoreNode D x :=
    fun hbad => (not_lt_of_ge (hmax x hbad)) (dist_lt_of_mem_bridge_sector hT hbc hout hx)
  refine ⟨hgood, fun i hi hx => ?_, ?_, ?_⟩
  · have hl := (D.block i).card
    have hu : ¬ 3 ≤ Nat.card (D.bag i) := hgood _ hx
    have hcard : Nat.card (D.bag i) = 2 := by omega
    obtain ⟨v, w, hne, hv, hw, hvc, hwc⟩ := hi
    exact ⟨v, w, hne, hvc, hwc, two_vertex_bag_eq_pair D hcard hv hw hne,
      bridge_of_two_vertex_block D hcard hv hw hne⟩
  · let x : coreSector D b c := ⟨c, SimpleGraph.Reachable.rfl⟩
    have hnot : b ∉ coreSector D b c :=
      fun h => (SimpleGraph.isBridge_iff.mp hb) h.symm
    have hle :
        OneJoinedPathTrees.degree ((coreGraph D).induce (coreSector D b c)) x ≤
          ((coreGraph D).neighborSet c \ {b}).ncard :=
      Set.ncard_le_ncard_of_injOn Subtype.val
        (fun y hy => ⟨hy, fun he => hnot
          ((congrArg (fun z => z ∈ coreSector D b c) (Set.mem_singleton_iff.mp he)).mp y.property)⟩)
        Subtype.val_injective.injOn
    have hcard := Set.ncard_sdiff_singleton_add_one
      (show b ∈ (coreGraph D).neighborSet c from hbc.symm)
    have hc := goodCoreNode_degree_le_two D (hgood c x.property)
    change ((coreGraph D).neighborSet c).ncard ≤ 2 at hc
    change OneJoinedPathTrees.degree ((coreGraph D).induce (coreSector D b c)) x ≤ 1
    omega
  · apply OneJoinedPathTrees.path_of_degree_le_two
    · refine ⟨?_, hT.isAcyclic.induce _⟩
      unfold coreSector
      rw [← BridgeSplit.ofBridge_compl_eq hT.connected hbc hb]
      exact (BridgeSplit.ofBridge_connected hT.connected hbc hb).2
    · intro x
      refine le_trans ?_ (goodCoreNode_degree_le_two D (hgood x.val x.property))
      exact Set.ncard_le_ncard_of_injOn Subtype.val (fun _ h => h) Subtype.val_injective.injOn

private abbrev actualCuts {V : Type*} {G : SimpleGraph V} (D : BlockIncidence G) : Set V :=
  {v | InTwoBags D.bag v}

/-- If all inner blocks are bridges, adjacency between actual cuts is
represented by incidence with a common inner block. -/
private theorem actualCut_adj_iff {V : Type*} [Finite V] {G : SimpleGraph V} (D : BlockIncidence G)
    (hsmall : ∀ i, D.IsInnerBlock i → Nat.card (D.bag i) = 2) {a b : actualCuts D} :
    (G.induce (actualCuts D)).Adj a b ↔ a ≠ b ∧ ∃ i, a.val ∈ D.bag i ∧ b.val ∈ D.bag i := by
  refine ⟨fun h => ⟨h.ne, D.cover_edge h⟩, ?_⟩
  rintro ⟨hne, i, ha, hb⟩
  have hv : a.val ≠ b.val := fun h => hne (Subtype.ext h)
  exact (bridge_of_two_vertex_block D
    (hsmall i ⟨a.val, b.val, hv, ha, hb, a.property, b.property⟩) ha hb hv).1

private theorem actualCut_degree_eq_core {V : Type*} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) (hsmall : ∀ i, D.IsInnerBlock i → Nat.card (D.bag i) = 2)
    (a : actualCuts D) :
    OneJoinedPathTrees.degree (G.induce (actualCuts D)) a =
      OneJoinedPathTrees.degree (coreGraph D) (coreCut D a.val a.property) := by
  classical
  let : Finite D.Index := D.finiteIndex
  let H := G.induce (actualCuts D)
  let A := H.neighborSet a
  let B := (coreGraph D).neighborSet (coreCut D a.val a.property)
  have inBag (b : A) := (actualCut_adj_iff D hsmall).mp b.property
  choose i hi using fun b : A => (inBag b).2
  have hne (b : A) : a.val ≠ b.val.val := fun e => (inBag b).1 (Subtype.ext e)
  have inner (b : A) : D.IsInnerBlock (i b) :=
    ⟨a.val, b.val.val, hne b, (hi b).1, (hi b).2, a.property, b.val.property⟩
  let f (b : A) : B := ⟨⟨.inr (i b), inner b⟩, (hi b).1⟩
  have hf : Function.Injective f := by
    intro b c he
    have hic : i b = i c := Sum.inr.inj (congrArg (fun x : B => x.val.val) he)
    have hbag := two_vertex_bag_eq_pair D (hsmall _ (inner b)) (hi b).1 (hi b).2 (hne b)
    have hc : c.val.val ∈ ({a.val, b.val.val} : Set V) := hbag ▸ hic.symm ▸ (hi c).2
    have hcb : c.val.val = b.val.val :=
      (Set.mem_insert_iff.mp hc).resolve_left (hne c).symm
    exact Subtype.ext (Subtype.ext hcb.symm)
  have hsurj : Function.Surjective f := by
    rintro ⟨⟨v | j, hj⟩, ha⟩
    · exact ha.elim
    · obtain ⟨v, w, hvw, hv, hw, hvc, hwc⟩ := hj
      have other : ∃ b : actualCuts D, a.val ≠ b.val ∧ b.val ∈ D.bag j := by
        by_cases hav : a.val = v
        · exact ⟨⟨w, hwc⟩, hav.trans_ne hvw, hw⟩
        · exact ⟨⟨v, hvc⟩, hav, hv⟩
      obtain ⟨b, hab, hb⟩ := other
      have hadj : H.Adj a b :=
        (actualCut_adj_iff D hsmall).mpr ⟨fun e => hab (congrArg Subtype.val e), j, ha, hb⟩
      let b' : A := ⟨b, hadj⟩
      have he := D.eq_index_of_mem_pair hab (hi b').1 (hi b').2 ha hb
      exact ⟨b', Subtype.ext (Subtype.ext (congrArg Sum.inr he))⟩
  change Nat.card A = Nat.card B
  exact Nat.card_congr (Equiv.ofBijective f ⟨hf, hsurj⟩)

/-- With only bridge inner blocks, connectivity of the incidence tree descends
to the induced graph on the actual cut vertices. -/
private theorem actualCut_connected {V : Type*} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) (hsmall : ∀ i, D.IsInnerBlock i → Nat.card (D.bag i) = 2)
    (a : actualCuts D) : (G.induce (actualCuts D)).Connected := by
  let H := G.induce (actualCuts D)
  let T := coreGraph D
  let r := coreCut D a.val a.property
  have hT := D.core_isTree a.property
  let P (x : D.coreNodes) : Prop :=
    match x with
    | ⟨.inl w, hw⟩ => H.Reachable a ⟨w, hw⟩
    | ⟨.inr i, _⟩ => ∀ w : actualCuts D, w.val ∈ D.bag i → H.Reachable a w
  have step {x y : D.coreNodes} (h : T.Adj x y) (hx : P x) : P y := by
    rcases x with ⟨v | i, hv⟩ <;> rcases y with ⟨w | j, hw⟩
    · exact h.elim
    · intro b hb
      let v' : actualCuts D := ⟨v, hv⟩
      by_cases hbv : v' = b
      · exact hbv ▸ hx
      · exact (show H.Reachable a v' from hx).trans
          ((actualCut_adj_iff D hsmall).mpr ⟨hbv, j, h, hb⟩).reachable
    · exact hx ⟨w, hw⟩ h
    · exact h.elim
  have reach (b : actualCuts D) : H.Reachable a b := by
    have all {x : D.coreNodes} (h : T.Reachable r x) : P x := by
      have hwalk := (SimpleGraph.reachable_iff_reflTransGen _ _).mp h
      clear h
      induction hwalk with
      | refl => exact SimpleGraph.Reachable.rfl
      | tail _ he ih => exact step he ih
    exact all (hT.connected r (coreCut D b.val b.property))
  exact { preconnected := fun b c => (reach b).symm.trans (reach c), nonempty := ⟨a⟩ }

private theorem innerBlock_card_of_no_bad {V : Type*} {G : SimpleGraph V}
    (D : BlockIncidence G) (hgood : ∀ x, ¬ badCoreNode D x) (i : D.Index)
    (hi : D.IsInnerBlock i) : Nat.card (D.bag i) = 2 := by
  have lo := (D.block i).card
  have up : ¬ 3 ≤ Nat.card (D.bag i) := hgood ⟨.inr i, hi⟩
  omega

/-- In the absence of an obstruction, the induced graph on the original cut
vertices is a standard path with exactly the cut count as its order. -/
private theorem actualCut_path_of_no_bad {V : Type*} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) (a : actualCuts D) (hgood : ∀ x, ¬ badCoreNode D x) :
    Nonempty (SimpleGraph.pathGraph (cutCount G) ≃g G.induce (actualCuts D)) := by
  have hsmall := innerBlock_card_of_no_bad D hgood
  have htree : (G.induce (actualCuts D)).IsTree := by
    refine ⟨actualCut_connected D hsmall a, SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mpr ?_⟩
    intro x y hxy
    obtain ⟨hne, i, hx, hy⟩ := (actualCut_adj_iff D hsmall).mp hxy
    have hv : x.val ≠ y.val := fun e => hne (Subtype.ext e)
    have hi : D.IsInnerBlock i := ⟨x.val, y.val, hv, hx, hy, x.property, y.property⟩
    exact bridge_induce (bridge_of_two_vertex_block D (hsmall i hi) hx hy hv).2
  obtain ⟨n, ⟨e⟩⟩ := OneJoinedPathTrees.path_of_degree_le_two htree (fun x =>
    (actualCut_degree_eq_core D hsmall x).trans_le (goodCoreNode_degree_le_two D (hgood _)))
  let ec : (actualCuts D) ≃ {v : V // Score.IsCut G v} :=
    Equiv.subtypeEquivRight fun v => (D.cut_iff v).symm
  have he := Nat.card_congr (e.toEquiv.trans ec)
  rw [Nat.card_fin] at he
  change n + 1 = cutCount G at he
  exact ⟨he ▸ e⟩

private theorem path_degree_one_iff {n : ℕ} (hn : 2 ≤ n) (x : Fin n) :
    OneJoinedPathTrees.degree (SimpleGraph.pathGraph n) x = 1 ↔ x.val = 0 ∨ x.val + 1 = n := by
  classical
  let H := SimpleGraph.pathGraph n
  change (H.neighborSet x).ncard = 1 ↔ _
  rw [Set.ncard_eq_one]
  constructor
  · rintro ⟨y, hy⟩
    by_contra h
    have hlo : 0 < x.val := by omega
    have hup : x.val + 1 < n := by omega
    let a : Fin n := ⟨x.val - 1, by omega⟩
    let b : Fin n := ⟨x.val + 1, hup⟩
    have ha : a ∈ H.neighborSet x :=
      SimpleGraph.pathGraph_adj.mpr (Or.inr (show a.val + 1 = x.val by
        dsimp [a]
        omega))
    have hb : b ∈ H.neighborSet x := SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)
    have he := (Set.mem_singleton_iff.mp (hy ▸ ha)).trans
      (Set.mem_singleton_iff.mp (hy ▸ hb)).symm
    have hv := congrArg Fin.val he
    dsimp [a, b] at hv
    omega
  · rintro (hx | hx)
    · let y : Fin n := ⟨1, by omega⟩
      refine ⟨y, Set.ext fun z => ?_⟩
      change H.Adj x z ↔ z ∈ ({y} : Set (Fin n))
      rw [SimpleGraph.pathGraph_adj, Set.mem_singleton_iff, ← Fin.val_inj]
      dsimp [y]
      omega
    · let y : Fin n := ⟨x.val - 1, by omega⟩
      refine ⟨y, Set.ext fun z => ?_⟩
      change H.Adj x z ↔ z ∈ ({y} : Set (Fin n))
      rw [SimpleGraph.pathGraph_adj, Set.mem_singleton_iff, ← Fin.val_inj]
      dsimp [y]
      omega

private theorem block_contains_cut {V : Type*} {G : SimpleGraph V} (D : BlockIncidence G)
    (hG : G.Connected) (a : actualCuts D) (i : D.Index) :
    ∃ v : actualCuts D, v.val ∈ D.bag i := by
  obtain ⟨v⟩ := (D.block i).connected.nonempty
  by_contra h
  have stay {v w : V} (hv : v ∈ D.bag i) (hvw : G.Adj v w) : w ∈ D.bag i := by
    obtain ⟨j, hvj, hwj⟩ := D.cover_edge hvw
    by_cases e : i = j
    · exact e.symm ▸ hwj
    · exact (h ⟨⟨v, i, j, e, hv, hvj⟩, hv⟩).elim
  have all {w : V} (reach : Relation.ReflTransGen G.Adj v.val w) : w ∈ D.bag i := by
    induction reach with
    | refl => exact v.property
    | tail _ e ih => exact stay ih e
  exact h ⟨a, all ((SimpleGraph.reachable_iff_reflTransGen _ _).mp (hG v.val a.val))⟩

private structure EndpointFlowerCover {V : Type*} {G : SimpleGraph V} (D : BlockIncidence G)
    (a b : actualCuts D) : Prop where
  left_mass : 1 ≤ flowerMass D a.val
  right_mass : 1 ≤ flowerMass D b.val
  left_seam : D.flower a.val ∩ actualCuts D = {a.val}
  right_seam : D.flower b.val ∩ actualCuts D = {b.val}
  disjoint : Disjoint (D.flower a.val) (D.flower b.val)
  vertices : ∀ v : V, v ∈ actualCuts D ∨ v ∈ D.flower a.val ∨ v ∈ D.flower b.val
  edges : ∀ ⦃v w : V⦄, G.Adj v w →
    (v ∈ actualCuts D ∧ w ∈ actualCuts D) ∨
      (v ∈ D.flower a.val ∧ w ∈ D.flower a.val) ∨
      (v ∈ D.flower b.val ∧ w ∈ D.flower b.val)

/-- The induced cut path and the two endpoint flowers cover the graph.
Each flower meets the path precisely at its root. -/
private theorem no_bad_endpoint_cover {V : Type*} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) (hG : G.Connected) (hc : 2 ≤ cutCount G)
    (hgood : ∀ x, ¬ badCoreNode D x)
    (e : SimpleGraph.pathGraph (cutCount G) ≃g G.induce (actualCuts D)) :
    EndpointFlowerCover D (e ⟨0, by omega⟩) (e ⟨cutCount G - 1, by omega⟩) := by
  let first : Fin (cutCount G) := ⟨0, by omega⟩
  let last : Fin (cutCount G) := ⟨cutCount G - 1, by omega⟩
  let a := e first
  let b := e last
  have hsmall := innerBlock_card_of_no_bad D hgood
  have deg_at (j : Fin (cutCount G)) :
      OneJoinedPathTrees.degree (coreGraph D) (coreCut D (e j).val (e j).property) =
        OneJoinedPathTrees.degree (SimpleGraph.pathGraph (cutCount G)) j :=
    (actualCut_degree_eq_core D hsmall (e j)).symm.trans (OneJoinedPathTrees.degree_iso _ e j)
  have hmass (j : Fin (cutCount G)) (hj : j.val = 0 ∨ j.val + 1 = cutCount G) :
      1 ≤ flowerMass D (e j).val := by
    have hd := (deg_at j).trans ((path_degree_one_iff hc j).mpr hj)
    obtain ⟨v, hv, _, i, hi⟩ := coreLeaf_cut D _ hd
    have he : (e j).val = v := Sum.inl.inj hv
    exact he.symm ▸ flowerMass_pos_of_leaf D hi
  have hab : a.val ≠ b.val := by
    intro he
    have h := congrArg Fin.val (e.injective (Subtype.ext he))
    change 0 = cutCount G - 1 at h
    omega
  have seam (r : actualCuts D) : D.flower r.val ∩ actualCuts D = {r.val} := by
    ext v
    refine ⟨fun ⟨hf, hcut⟩ => Set.mem_singleton_iff.mpr ?_, ?_⟩
    · by_contra h
      exact flower_mem_not_cut D r.property hf h hcut
    · intro h
      obtain rfl := Set.mem_singleton_iff.mp h
      exact ⟨Set.mem_insert _ _, r.property⟩
  have hdis : Disjoint (D.flower a.val) (D.flower b.val) := by
    rw [Set.disjoint_left]
    intro v hva hvb
    have hna : v ≠ a.val := fun h => flower_mem_not_cut D b.property hvb
      (h.trans_ne hab) (h.symm ▸ a.property)
    have hnb : v ≠ b.val := fun h => flower_mem_not_cut D a.property hva
      (h.trans_ne hab.symm) (h.symm ▸ b.property)
    obtain ⟨i, hi, hvi⟩ := (Set.mem_insert_iff.mp hva).resolve_left hna
    obtain ⟨j, hj, hvj⟩ := (Set.mem_insert_iff.mp hvb).resolve_left hnb
    have hij : i = j := by
      by_contra h
      exact flower_mem_not_cut D a.property hva hna ⟨i, j, h, hvi, hvj⟩
    exact hi.2 ⟨a.val, b.val, hab, hi.1, hij ▸ hj.1, a.property, b.property⟩
  have edges ⦃v w : V⦄ (hvw : G.Adj v w) :
      (v ∈ actualCuts D ∧ w ∈ actualCuts D) ∨
        (v ∈ D.flower a.val ∧ w ∈ D.flower a.val) ∨
        (v ∈ D.flower b.val ∧ w ∈ D.flower b.val) := by
    obtain ⟨i, hvi, hwi⟩ := D.cover_edge hvw
    by_cases hi : D.IsInnerBlock i
    · have hcard := hsmall i hi
      obtain ⟨x, y, hxy, hx, hy, hxc, hyc⟩ := hi
      have hs := two_vertex_bag_eq_pair D hcard hx hy hxy
      have all {z : V} (hz : z ∈ D.bag i) : z ∈ actualCuts D := by
        rcases Set.mem_insert_iff.mp (hs ▸ hz) with h | h
        · exact h.symm ▸ hxc
        · exact (Set.mem_singleton_iff.mp h).symm ▸ hyc
      exact Or.inl ⟨all hvi, all hwi⟩
    · obtain ⟨r, hr⟩ := block_contains_cut D hG a i
      have hleaf : D.IsLeafAt r.val i := ⟨hr, hi⟩
      let j := e.symm r
      have hej : e j = r := e.apply_symm_apply r
      have hlt : OneJoinedPathTrees.degree (coreGraph D) (coreCut D r.val r.property) < 2 := by
        apply Nat.lt_of_not_ge
        intro hd
        exact hgood (coreCut D r.val r.property) (Or.inr ⟨hd, i, hleaf⟩)
      have hpos : 0 < OneJoinedPathTrees.degree (coreGraph D) (coreCut D r.val r.property) := by
        obtain ⟨k, hk, hki⟩ := (core_flowers D r.property hc).1 r.val r.property
        let : Finite D.Index := D.finiteIndex
        exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨⟨.inr k, hki⟩, hk⟩
      have hd : OneJoinedPathTrees.degree (coreGraph D) (coreCut D r.val r.property) = 1 := by omega
      have hdeg := (deg_at j).symm.trans (by simpa only [hej] using hd)
      have inFlower {z : V} (hz : z ∈ D.bag i) : z ∈ D.flower r.val :=
        Set.mem_insert_of_mem _ ⟨i, hleaf, hz⟩
      rcases (path_degree_one_iff hc j).mp hdeg with hj | hj
      · have hja : j = first := Fin.ext hj
        have har : a = r := (congrArg e hja.symm).trans hej
        exact Or.inr (Or.inl (by rw [har]; exact ⟨inFlower hvi, inFlower hwi⟩))
      · have hjb : j = last := Fin.ext (show j.val = cutCount G - 1 by omega)
        have hbr : b = r := (congrArg e hjb.symm).trans hej
        exact Or.inr (Or.inr (by rw [hbr]; exact ⟨inFlower hvi, inFlower hwi⟩))
  let : Nontrivial V := ⟨⟨a.val, b.val, hab⟩⟩
  have vertices (v : V) : v ∈ actualCuts D ∨ v ∈ D.flower a.val ∨ v ∈ D.flower b.val := by
    obtain ⟨w, hvw⟩ := hG.preconnected.exists_adj_of_nontrivial v
    rcases edges hvw with h | h | h
    · exact Or.inl h.1
    · exact Or.inr (Or.inl h.1)
    · exact Or.inr (Or.inr h.1)
  exact ⟨hmass first (Or.inl rfl), hmass last (Or.inr (by dsimp [last]; omega)),
    seam a, seam b, hdis, vertices, edges⟩

/-- The minimizer's core can be rooted at a leaf of largest endpoint mass.
At a deepest obstruction, every outward sector is a path of bridges.
In the obstruction-free case, the induced graph on the cuts is a path. -/
private theorem minimizer_rooted_core_dichotomy {V : Type u} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) (hG : G.Connected) (hc : 3 ≤ cutCount G)
    (hmin : ∀ (W : Type u) [Finite W] (H : SimpleGraph W), H.Connected →
      Nat.card W = Nat.card V → cutCount H = cutCount G →
      connectedSetCount G ≤ connectedSetCount H) :
    ∃ r : actualCuts D,
      let root := coreCut D r.val r.property
      OneJoinedPathTrees.degree (coreGraph D) root = 1 ∧
      1 ≤ flowerMass D r.val ∧
      (∀ v : actualCuts D,
        OneJoinedPathTrees.degree (coreGraph D) (coreCut D v.val v.property) = 1 →
        flowerMass D v.val ≤ flowerMass D r.val) ∧
      (∀ v : actualCuts D, ∃ e : G.induce (D.flower v.val) ≃g gadget (flowerMass D v.val),
        e ⟨v.val, Set.mem_insert _ _⟩ = gadgetRoot (flowerMass D v.val)) ∧
      ((∀ x, ¬ badCoreNode D x) ∧
        (∃ e : SimpleGraph.pathGraph (cutCount G) ≃g G.induce (actualCuts D),
          EndpointFlowerCover D (e ⟨0, by omega⟩) (e ⟨cutCount G - 1, by omega⟩)) ∨
        ∃ b : D.coreNodes, badCoreNode D b ∧
          (∀ x, badCoreNode D x → (coreGraph D).dist root x ≤ (coreGraph D).dist root b) ∧
          ∀ c, (coreGraph D).Adj b c → (coreGraph D).dist root b < (coreGraph D).dist root c →
            CoreSectorPath D b c) := by
  classical
  obtain ⟨r, hr, hdeg, hmass, hleaf⟩ := largest_core_leaf D (by omega)
  let root := coreCut D r hr
  have hT := D.core_isTree hr
  refine ⟨⟨r, hr⟩, hdeg, hmass, fun v => hleaf v.val v.property, ?_, ?_⟩
  · intro v
    exact minimizer_flower_iso D hG hc hmin ((D.cut_iff _).mpr v.property)
  · let : Finite D.Index := D.finiteIndex
    let := Fintype.ofFinite D.coreNodes
    let bad := Finset.univ.filter (badCoreNode D)
    by_cases hbad : bad.Nonempty
    · obtain ⟨b, hb, hmax⟩ := bad.exists_max_image ((coreGraph D).dist root) hbad
      have hbmax x (hx : badCoreNode D x) : (coreGraph D).dist root x ≤
          (coreGraph D).dist root b :=
        hmax x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
      exact Or.inr ⟨b, (Finset.mem_filter.mp hb).2, hbmax,
        fun c hbc hout => deepest_core_sector D hT hbmax hbc hout⟩
    · have hgood x (hx : badCoreNode D x) : False :=
        hbad ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
      obtain ⟨e⟩ := actualCut_path_of_no_bad D ⟨r, hr⟩ hgood
      exact Or.inl ⟨hgood, e, no_bad_endpoint_cover D hG (by omega) hgood e⟩

private noncomputable def onePointMap {A B X A' B' X' : Type*}
    (p : OnePoint A B X) (q : OnePoint A' B' X') (e : A ≃ A') (f : B ≃ B')
    (x : X) : X' := by
  classical
  exact if hx : x ∈ Set.range p.left then q.left (e hx.choose)
    else q.right (f ((p.cover x).resolve_left hx).choose)

private theorem onePointMap_left {A B X A' B' X' : Type*}
    (p : OnePoint A B X) (q : OnePoint A' B' X') (e : A ≃ A') (f : B ≃ B')
    (a : A) : onePointMap p q e f (p.left a) = q.left (e a) := by
  unfold onePointMap
  rw [dite_eq_left (show p.left a ∈ Set.range p.left from ⟨a, rfl⟩)]
  congr 2
  exact p.left.injective (Exists.choose_spec (p := fun a' => p.left a' = p.left a) ⟨a, rfl⟩)

private theorem onePointMap_right {A B X A' B' X' : Type*}
    (p : OnePoint A B X) (q : OnePoint A' B' X') (e : A ≃ A') (f : B ≃ B')
    (he : e p.a = q.a) (hf : f p.b = q.b)
    (b : B) : onePointMap p q e f (p.right b) = q.right (f b) := by
  unfold onePointMap
  split
  next h =>
    obtain ⟨ha, hb⟩ := (p.identify h.choose b).mp h.choose_spec
    rw [ha, hb, he, hf, q.root_eq]
  next h =>
    exact congrArg (q.right ∘ f) (p.right.injective ((p.cover _).resolve_left h).choose_spec)

/-- Root-preserving isomorphisms of the pieces assemble across a one-point gluing. -/
private noncomputable def onePointIso {A B X A' B' X' : Type*}
    (p : OnePoint A B X) (q : OnePoint A' B' X')
    {H : SimpleGraph A} {K : SimpleGraph B} {H' : SimpleGraph A'} {K' : SimpleGraph B'}
    (e : H ≃g H') (f : K ≃g K') (he : e p.a = q.a) (hf : f p.b = q.b) :
    p.graph H K ≃g q.graph H' K' := by
  let g := onePointMap p q e.toEquiv f.toEquiv
  let h := onePointMap q p e.toEquiv.symm f.toEquiv.symm
  have ge (a : A) : g (p.left a) = q.left (e a) :=
    onePointMap_left p q e.toEquiv f.toEquiv a
  have gf (b : B) : g (p.right b) = q.right (f b) :=
    onePointMap_right p q e.toEquiv f.toEquiv he hf b
  have he' (a : A') : h (q.left a) = p.left (e.symm a) :=
    onePointMap_left q p e.toEquiv.symm f.toEquiv.symm a
  have hf' (b : B') : h (q.right b) = p.right (f.symm b) :=
    onePointMap_right q p e.toEquiv.symm f.toEquiv.symm
      (e.symm_apply_eq.mpr he.symm) (f.symm_apply_eq.mpr hf.symm) b
  have hleft : Function.LeftInverse h g := by
    intro x
    rcases p.cover x with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · change h (g (p.left a)) = _
      rw [ge, he', RelIso.symm_apply_apply]
    · change h (g (p.right b)) = _
      rw [gf, hf', RelIso.symm_apply_apply]
  have hright : Function.RightInverse h g := by
    intro x
    rcases q.cover x with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · change g (h (q.left a)) = _
      rw [he', ge, RelIso.apply_symm_apply]
    · change g (h (q.right b)) = _
      rw [hf', gf, RelIso.apply_symm_apply]
  refine ⟨⟨g, h, hleft, hright⟩, ?_⟩
  intro x y
  change (q.graph H' K').Adj (g x) (g y) ↔ (p.graph H K).Adj x y
  simp only [OnePoint.graph, SimpleGraph.sup_adj, SimpleGraph.map_adj]
  constructor
  · rintro (⟨a, b, hab, hx, hy⟩ | ⟨a, b, hab, hx, hy⟩)
    · exact Or.inl ⟨e.symm a, e.symm b, e.symm.map_rel_iff.mpr hab,
        (he' a).symm.trans ((congrArg h hx).trans (hleft x)),
        (he' b).symm.trans ((congrArg h hy).trans (hleft y))⟩
    · exact Or.inr ⟨f.symm a, f.symm b, f.symm.map_rel_iff.mpr hab,
        (hf' a).symm.trans ((congrArg h hx).trans (hleft x)),
        (hf' b).symm.trans ((congrArg h hy).trans (hleft y))⟩
  · rintro (⟨a, b, hab, hx, hy⟩ | ⟨a, b, hab, hx, hy⟩)
    · exact Or.inl ⟨e a, e b, e.map_rel_iff.mpr hab,
        (ge a).symm.trans (congrArg g hx), (ge b).symm.trans (congrArg g hy)⟩
    · exact Or.inr ⟨f a, f b, f.map_rel_iff.mpr hab,
        (gf a).symm.trans (congrArg g hx), (gf b).symm.trans (congrArg g hy)⟩

private theorem onePointIso_left {A B X A' B' X' : Type*}
    (p : OnePoint A B X) (q : OnePoint A' B' X')
    {H : SimpleGraph A} {K : SimpleGraph B} {H' : SimpleGraph A'} {K' : SimpleGraph B'}
    (e : H ≃g H') (f : K ≃g K') (he : e p.a = q.a) (hf : f p.b = q.b) (a : A) :
    onePointIso p q e f he hf (p.left a) = q.left (e a) :=
  onePointMap_left p q e.toEquiv f.toEquiv a

private theorem isCut_congr_iso {A B : Type*} {H : SimpleGraph A} {K : SimpleGraph B}
    (e : H ≃g K) (a : A) : Score.IsCut H a ↔ Score.IsCut K (e a) := by
  have h : Set.BijOn e ({a} : Set A) {e a} :=
    ⟨by simp [Set.MapsTo], e.injective.injOn, by simp [Set.SurjOn]⟩
  exact not_congr (e.induce (h.compl e.bijective)).connected_iff

private theorem extendPath_wedge {B : Type*} (K : SimpleGraph B) (r : B) (l : ℕ) :
    ∃ p : OnePoint (Fin (l + 1)) B (Score.Layer B l),
      p.a = Fin.last l ∧ p.b = r ∧ p.left 0 = Score.tip r l ∧
      p.graph (pathGraph (l + 1)) K = Score.extendPath K r l := by
  induction l with
  | zero =>
    let p : OnePoint (Fin 1) B B :=
      { left := ⟨fun _ => r, fun _ _ _ => Subsingleton.elim _ _⟩
        right := Function.Embedding.refl _
        a := 0
        b := r
        identify := fun i b => by
          have hi : i = 0 := Subsingleton.elim _ _
          change r = b ↔ i = 0 ∧ b = r
          simp [hi, eq_comm]
        cover := fun b => Or.inr ⟨b, rfl⟩ }
    refine ⟨p, rfl, rfl, rfl, ?_⟩
    ext x y
    rw [OnePoint.graph, sup_adj, map_adj, map_adj]
    exact ⟨fun h => h.elim (fun ⟨i, j, h, _, _⟩ =>
      (h.ne (Fin.ext (by have hi := i.isLt; have hj := j.isLt; omega))).elim)
      (fun ⟨_, _, h, hx, hy⟩ => hx ▸ hy ▸ h), fun h => Or.inr ⟨x, y, h, rfl, rfl⟩⟩
  | succ l ih =>
    obtain ⟨p, hpa, hpb, htip, hp⟩ := ih
    let f : Fin (l + 2) → Option (Score.Layer B l) :=
      Fin.cases none (fun i => some (p.left i))
    have fzero : f 0 = none := Fin.cases_zero ..
    have fsucc (i : Fin (l + 1)) : f i.succ = some (p.left i) := Fin.cases_succ ..
    have hlast : (Fin.last l).succ = Fin.last (l + 1) := Fin.ext rfl
    let q : OnePoint (Fin (l + 2)) B (Option (Score.Layer B l)) :=
      { left := ⟨f, by
          intro i j
          refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
          · intro _
            rfl
          · simp [fzero, fsucc]
          · simp [fzero, fsucc]
          · simp [fsucc, p.left.injective.eq_iff]⟩
        right := ⟨fun b => some (p.right b), fun _ _ h => p.right.injective (Option.some.inj h)⟩
        a := Fin.last (l + 1)
        b := r
        identify := fun i b => by
          refine Fin.cases ?_ (fun j => ?_) i
          · change none = some (p.right b) ↔ (0 : Fin (l + 2)) = Fin.last (l + 1) ∧ b = r
            simp
          · change f j.succ = some (p.right b) ↔ j.succ = Fin.last (l + 1) ∧ b = r
            rw [fsucc, Option.some.injEq, p.identify, hpa, hpb, ← hlast, Fin.succ_inj]
        cover := fun x => by
          cases x with
          | none => exact Or.inl ⟨0, fzero⟩
          | some x =>
            rcases p.cover x with ⟨a, ha⟩ | ⟨b, hb⟩
            · exact Or.inl ⟨a.succ, (fsucc a).trans (congrArg some ha)⟩
            · exact Or.inr ⟨b, congrArg some hb⟩ }
    have hnext (i j : Fin (l + 1)) :
        (pathGraph (l + 2)).Adj i.succ j.succ ↔ (pathGraph (l + 1)).Adj i j := by
      simp only [pathGraph_adj, Fin.val_succ]
      omega
    have hfirst (i : Fin (l + 1)) : (pathGraph (l + 2)).Adj 0 i.succ ↔ i = 0 := by
      simp only [pathGraph_adj, Fin.val_succ, Fin.val_zero, Fin.ext_iff]
      omega
    refine ⟨q, rfl, rfl, rfl, ?_⟩
    ext x y
    change (q.graph (pathGraph (l + 2)) K).Adj x y ↔
      (Score.addLeaf (Score.extendPath K r l) (Score.tip r l)).Adj x y
    rw [← hp, ← htip]
    constructor
    · rintro (h | h)
      · obtain ⟨i, j, hij, rfl, rfl⟩ := (map_adj _ _ _ _).mp h
        change (Score.addLeaf _ (p.left 0)).Adj (f i) (f j)
        revert hij
        refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
        · exact fun h => (h.ne rfl).elim
        · intro h
          rw [fzero, fsucc, (hfirst _).mp h]
          rfl
        · intro h
          rw [fzero, fsucc, (hfirst _).mp h.symm]
          rfl
        · simp only [fsucc]
          exact fun h => Or.inl (map_adj_apply.mpr ((hnext _ _).mp h))
      · obtain ⟨a, b, hab, rfl, rfl⟩ := (map_adj _ _ _ _).mp h
        exact Or.inr (map_adj_apply.mpr hab)
    · cases x with
      | none =>
        cases y with
        | none => exact False.elim
        | some y =>
          intro h
          change y = p.left 0 at h
          subst y
          exact Or.inl ((map_adj _ _ _ _).mpr
            ⟨0, (0 : Fin (l + 1)).succ, (hfirst _).mpr rfl, fzero, fsucc 0⟩)
      | some x =>
        cases y with
        | none =>
          intro h
          change x = p.left 0 at h
          subst x
          exact Or.inl ((map_adj _ _ _ _).mpr
            ⟨(0 : Fin (l + 1)).succ, 0, ((hfirst _).mpr rfl).symm, fsucc 0, fzero⟩)
        | some y =>
          rintro (h | h)
          · obtain ⟨i, j, hij, rfl, rfl⟩ := (map_adj _ _ _ _).mp h
            exact Or.inl ((map_adj _ _ _ _).mpr
              ⟨i.succ, j.succ, (hnext _ _).mpr hij, fsucc _, fsucc _⟩)
          · obtain ⟨a, b, hab, rfl, rfl⟩ := (map_adj _ _ _ _).mp h
            exact Or.inr (map_adj_apply.mpr hab)

/-- An outward core sector consists of the actual cut path
and the normalized flower of its terminal cut. The entry cut stays at the tip. -/
private theorem outward_sector_gadgetPath_aux {V : Type*} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) (hG : G.Connected) {x : V} (hx : InTwoBags D.bag x)
    {i : D.Index} (hi : D.IsInnerBlock i) (hxi : x ∈ D.bag i)
    {b c : D.coreNodes}
    (hends : (b.val = .inl x ∧ c.val = .inr i) ∨ (b.val = .inr i ∧ c.val = .inl x))
    (hsector : CoreSectorPath D b c)
    (hFlowers : ∀ v : actualCuts D,
      ∃ e : G.induce (D.flower v.val) ≃g gadget (flowerMass D v.val),
        e ⟨v.val, Set.mem_insert _ _⟩ = gadgetRoot (flowerMass D v.val)) :
    ∃ (t : V) (ht : InTwoBags D.bag t) (l : ℕ),
      OneJoinedPathTrees.degree (coreGraph D) (coreCut D t ht) = 1 ∧
      (c.val = .inr i → 1 ≤ l) ∧ 1 ≤ flowerMass D t ∧
      Nat.card (D.sectorVertices x i c.val) = flowerMass D t + l + 1 ∧
      Nat.card (CutAway (G.induce (D.sectorVertices x i c.val)) ⟨x, Set.mem_insert _ _⟩) = l ∧
      ∃ e : G.induce (D.sectorVertices x i c.val) ≃g gadgetPath (flowerMass D t) l,
        e ⟨x, Set.mem_insert _ _⟩ = gadgetPathRoot (flowerMass D t) l := by
  classical
  let : Finite D.Index := D.finiteIndex
  have hbc : (coreGraph D).Adj b c := by
    change (incidenceGraph D.bag).Adj b.val c.val
    rcases hends with ⟨hb, hc⟩ | ⟨hb, hc⟩ <;> rw [hb, hc] <;> exact hxi
  obtain ⟨n, ⟨a⟩⟩ := hsector.path
  obtain ⟨e, he⟩ := BlockIncidence.exists_path_iso_at_zero a hsector.entry_degree
  have bridges (j : D.Index) (hj : D.IsInnerBlock j)
      (h : (⟨.inr j, hj⟩ : D.coreNodes) ∈ D.outwardCore b c) :
      ∃ v w, InTwoBags D.bag v ∧ InTwoBags D.bag w ∧ D.bag j = {v, w} ∧ G.Adj v w := by
    obtain ⟨v, w, _, hv, hw, hbag, hed, _⟩ := hsector.bridges j hj h
    exact ⟨v, w, hv, hw, hbag, hed⟩
  have noLeaf ⦃v : V⦄ (hv : InTwoBags D.bag v)
      (hm : coreCut D v hv ∈ D.outwardCore b c) ⦃a a' : D.coreNodes⦄ (hne : a ≠ a')
      (ha : (coreGraph D).Adj (coreCut D v hv) a)
      (ha' : (coreGraph D).Adj (coreCut D v hv) a') (j : D.Index) : ¬ D.IsLeafAt v j := by
    intro hj
    apply hsector.good _ hm
    refine Or.inr ⟨?_, j, hj⟩
    rw [← (Set.ncard_pair_eq_two_iff.mpr hne)]
    exact Set.ncard_le_ncard (Set.insert_subset_iff.mpr ⟨ha, Set.singleton_subset_iff.mpr ha'⟩)
  obtain ⟨t, l, f, p, hentry, hlast, hpt, htcore, ⟨j, hj⟩, hleft, hright, hgraph⟩ :=
    D.outwardCore_project hG hx hi hxi hends e
      (congrArg Subtype.val he) bridges noLeaf
  let z := (e (Fin.last n)).val
  have ht : InTwoBags D.bag t := by
    have hz := z.property
    change z.val = .inl t at htcore
    rwa [htcore] at hz
  have htz : coreCut D t ht = z := Subtype.ext htcore.symm
  have hdeg : OneJoinedPathTrees.degree (coreGraph D) (coreCut D t ht) = 1 := by
    have hgood : ¬ badCoreNode D (coreCut D t ht) :=
      hsector.good _ (htz.symm ▸ (e (Fin.last n)).property)
    have hlt : ¬ 2 ≤ OneJoinedPathTrees.degree (coreGraph D) (coreCut D t ht) :=
      fun h => hgood (Or.inr ⟨h, j, hj⟩)
    let : Nontrivial D.coreNodes := ⟨⟨b, c, hbc.ne⟩⟩
    obtain ⟨w, hw⟩ := (D.core_isTree hx).connected.preconnected.exists_adj_of_nontrivial
      (coreCut D t ht)
    have hpos : 0 < OneJoinedPathTrees.degree (coreGraph D) (coreCut D t ht) :=
      (Set.ncard_pos (s := (coreGraph D).neighborSet (coreCut D t ht))).mpr ⟨w, hw⟩
    omega
  have hl (hc : c.val = .inr i) : 1 ≤ l := by
    have hb : b.val = .inl x :=
      (hends.resolve_right fun h => Sum.inr_ne_inl (hc.symm.trans h.2)).1
    have htx : t ≠ x := by
      intro h
      have hbz : b = z := Subtype.ext (hb.trans (htcore.trans (congrArg Sum.inl h)).symm)
      have hreach : ((coreGraph D).deleteEdges {s(b, c)}).Reachable c b := by
        have hz : ((coreGraph D).deleteEdges {s(b, c)}).Reachable c z := (e (Fin.last n)).property
        rwa [← hbz] at hz
      exact (SimpleGraph.isBridge_iff.mp (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp
        (D.core_isTree hx).isAcyclic hbc)) hreach.symm
    by_contra h
    have heq : (0 : Fin (l + 1)) = Fin.last l := Fin.ext (by simp; omega)
    have hpa := congrArg Subtype.val p.root_eq
    rw [hleft, hpt, ← hlast, ← heq, hentry] at hpa
    exact htx hpa.symm
  obtain ⟨g, hg⟩ := hFlowers ⟨t, ht⟩
  let m := flowerMass D t
  obtain ⟨q, hqa, hqb, hzero, hq⟩ := extendPath_wedge (gadget m) (gadgetRoot m) l
  have hpb : g p.b = q.b := by
    rw [hqb, ← hg]
    apply congrArg g
    apply Subtype.ext
    exact (hright p.b).symm.trans hpt
  have hpa : f.symm p.a = q.a := by rw [hqa, ← hlast, f.symm_apply_apply]
  let iso := onePointIso p q f.symm g hpa hpb
  have hm := flowerMass_pos_of_leaf D hj
  let iso' : G.induce (D.sectorVertices x i c.val) ≃g gadgetPath m l :=
    { toEquiv := iso.toEquiv
      map_rel_iff' := by
        intro v w
        change (gadgetPath m l).Adj (iso v) (iso w) ↔
          (G.induce (D.sectorVertices x i c.val)).Adj v w
        rw [← show q.graph (pathGraph (l + 1)) (gadget m) = gadgetPath m l from hq, hgraph]
        exact iso.map_rel_iff }
  have hroot : (⟨x, Set.mem_insert _ _⟩ : D.sectorVertices x i c.val) = p.left (f 0) :=
    Subtype.ext ((hleft _).trans hentry).symm
  let entry : D.sectorVertices x i c.val := ⟨x, Set.mem_insert _ _⟩
  have htip : iso' entry = gadgetPathRoot m l :=
    (congrArg iso hroot).trans ((onePointIso_left p q f.symm g hpa hpb _).trans
      ((congrArg q.left (f.symm_apply_apply _)).trans hzero))
  have hc : Nat.card (CutAway (G.induce (D.sectorVertices x i c.val)) entry) =
      Nat.card (CutAway (gadgetPath m l) (gadgetPathRoot m l)) := by
    apply Nat.card_congr
    refine Equiv.subtypeEquiv iso'.toEquiv fun a => ?_
    change (Score.IsCut (G.induce (D.sectorVertices x i c.val)) a ∧ a ≠ entry) ↔
      (Score.IsCut (gadgetPath m l) (iso' a) ∧ iso' a ≠ gadgetPathRoot m l)
    rw [← htip, iso'.injective.ne_iff]
    exact and_congr_left' (isCut_congr_iso iso' a)
  exact ⟨t, ht, l, hdeg, hl, hm, (Nat.card_congr iso'.toEquiv).trans (gadgetPath_card m l),
    hc.trans (gadgetPath_cutAway hm l), iso', htip⟩

/-- An outward sector at a deepest bad cut consists of the actual cut path
and the normalized flower of its terminal cut. The entry cut stays at the tip. -/
private theorem outward_sector_gadgetPath {V : Type*} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) (hG : G.Connected) {x : V} (hx : InTwoBags D.bag x)
    {i : D.Index} (hi : D.IsInnerBlock i) (hxi : x ∈ D.bag i)
    (hsector : CoreSectorPath D (coreCut D x hx) ⟨.inr i, hi⟩)
    (hFlowers : ∀ v : actualCuts D,
      ∃ e : G.induce (D.flower v.val) ≃g gadget (flowerMass D v.val),
        e ⟨v.val, Set.mem_insert _ _⟩ = gadgetRoot (flowerMass D v.val)) :
    ∃ (t : V) (ht : InTwoBags D.bag t) (l : ℕ),
      OneJoinedPathTrees.degree (coreGraph D) (coreCut D t ht) = 1 ∧
      1 ≤ l ∧ 1 ≤ flowerMass D t ∧
      Nat.card (D.blockSide x i) = flowerMass D t + l + 1 ∧
      Nat.card (CutAway (G.induce (D.blockSide x i)) ⟨x, Set.mem_insert _ _⟩) = l ∧
      ∃ e : G.induce (D.blockSide x i) ≃g gadgetPath (flowerMass D t) l,
        e ⟨x, Set.mem_insert _ _⟩ = gadgetPathRoot (flowerMass D t) l := by
  obtain ⟨t, ht, l, hdeg, hl, hm, hcard, hcut, e, he⟩ :=
    outward_sector_gadgetPath_aux D hG hx hi hxi (Or.inl ⟨rfl, rfl⟩) hsector hFlowers
  exact ⟨t, ht, l, hdeg, hl rfl, hm, hcard, hcut, e, he⟩

private theorem rootedCount_congr_iso {A B : Type*} {H : SimpleGraph A} {K : SimpleGraph B}
    (e : H ≃g K) (a : A) : rootedCount H a = rootedCount K (e a) := by
  unfold rootedCount connectedSetsCard
  apply Nat.card_congr
  refine Equiv.subtypeEquiv e.toEquiv.setCongr fun S => ?_
  have h : Set.BijOn e S (e.toEquiv.setCongr S) := e.toEquiv.bijOn_image
  exact and_congr (e.induce h).connected_iff (by
    change a ∈ S ↔ e a ∈ e '' S
    exact ⟨fun ha => ⟨a, ha, rfl⟩, fun ⟨b, hb, he⟩ => e.injective he ▸ hb⟩)

private theorem connected_left_of_glued {A B X : Type*} (p : OnePoint A B X)
    {H : SimpleGraph A} {K : SimpleGraph B} (h : (p.graph H K).Connected) : H.Connected := by
  have hs := p.connected_left H K ((p.graph H K).induceUnivIso.connected_iff.mpr h)
    ⟨p.a, Set.mem_univ _⟩
  rw [Set.preimage_univ] at hs
  exact H.induceUnivIso.connected_iff.mp hs

/-- Restrict an induced gluing to a vertex set containing its whole right piece. -/
private theorem restrict_induced_gluing {V : Type*} {G : SimpleGraph V} {A B S : Set V}
    (p : OnePoint A B V) (hl : ∀ a, p.left a = a.val) (hr : ∀ b, p.right b = b.val)
    (hG : G = p.graph (G.induce A) (G.induce B)) (hBS : B ⊆ S) :
    ∃ q : OnePoint (↑(A ∩ S : Set V)) B S,
      q.a.val = p.a.val ∧ q.b = p.b ∧ (∀ a, (q.left a).val = a.val) ∧
      G.induce S = q.graph (G.induce (A ∩ S)) (G.induce B) := by
  have haS : p.a.val ∈ S := by
    rw [← hl p.a, p.root_eq, hr]
    exact hBS p.b.property
  have hAS : A ∩ S ⊆ S := fun _ hv => hv.2
  let q : OnePoint (↑(A ∩ S : Set V)) B S :=
    { left := ⟨Set.inclusion hAS, Set.inclusion_injective _⟩
      right := ⟨Set.inclusion hBS, Set.inclusion_injective _⟩
      a := ⟨p.a.val, p.a.property, haS⟩
      b := p.b
      identify a b := by
        change Set.inclusion hAS a = Set.inclusion hBS b ↔
          a = (⟨p.a.val, p.a.property, haS⟩ : ↑(A ∩ S : Set V)) ∧ b = p.b
        have hi := p.identify (⟨a.val, a.property.1⟩ : A) b
        rw [hl, hr] at hi
        exact Subtype.ext_iff.trans (hi.trans (and_congr_left' (by simp only [Subtype.ext_iff])))
      cover v := by
        rcases p.cover v.val with ⟨a, ha⟩ | ⟨b, hb⟩
        · rw [hl] at ha
          exact Or.inl ⟨⟨v.val, ha ▸ a.property, v.property⟩, rfl⟩
        · rw [hr] at hb
          exact Or.inr ⟨b, Subtype.ext hb⟩ }
  refine ⟨q, rfl, rfl, fun _ => rfl, ?_⟩
  ext v w
  change G.Adj v.val w.val ↔ (q.graph (G.induce (A ∩ S)) (G.induce B)).Adj v w
  simp only [OnePoint.graph, sup_adj, map_adj]
  constructor
  · intro h
    have h' : (p.graph (G.induce A) (G.induce B)).Adj v.val w.val := hG ▸ h
    simp only [OnePoint.graph, sup_adj, map_adj] at h'
    rcases h' with ⟨a, b, hab, ha, hb⟩ | ⟨a, b, hab, ha, hb⟩
    · rw [hl] at ha hb
      have hab' : G.Adj a.val b.val := hab
      exact Or.inl ⟨⟨v.val, ha ▸ a.property, v.property⟩,
        ⟨w.val, hb ▸ b.property, w.property⟩, by
          change G.Adj v.val w.val
          rwa [← ha, ← hb], rfl, rfl⟩
    · rw [hr] at ha hb
      exact Or.inr ⟨a, b, hab, Subtype.ext ha, Subtype.ext hb⟩
  · rintro (⟨a, b, hab, rfl, rfl⟩ | ⟨a, b, hab, rfl, rfl⟩) <;> exact hab

private theorem strict_replace_of_rooted_arms {V W A B Y : Type u}
    [Finite V] [Finite W] [Finite A] [Finite B] [Finite Y] [Nontrivial W]
    {G : SimpleGraph V} (outside : SimpleGraph W) (hOutside : outside.Connected)
    {first : SimpleGraph A} {second : SimpleGraph B} {l k p q : ℕ}
    (inner : OnePoint W A Y) (outer : OnePoint Y B V)
    (hroot : outer.a = inner.left inner.a)
    (hG : G = outer.graph (inner.graph outside first) second)
    (e : first ≃g gadgetPath p l) (f : second ≃g gadgetPath q k)
    (he : e inner.b = gadgetPathRoot p l) (hf : f outer.b = gadgetPathRoot q k)
    (hl : 1 ≤ l) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hR : 3 ≤ (rootedCount outside inner.a : ℚ))
    (hRp : triangular (p : ℚ) ≤ (rootedCount outside inner.a : ℚ) - 1)
    (hRq : k ≠ 0 → triangular (q : ℚ) ≤ (rootedCount outside inner.a : ℚ) - 1) :
    ∃ (X : Type u) (_ : Finite X) (H : SimpleGraph X),
      H.Connected ∧ Nat.card X = Nat.card V ∧ cutCount H = cutCount G ∧
      connectedSetCount H < connectedSetCount G := by
  let i := joinAt inner.a (gadgetPathRoot p l)
  let o := joinAt (i.left i.a) (gadgetPathRoot q k)
  let n := joinAt inner.a (gadgetPathRoot (p + q) (l + k))
  let e' := onePointIso inner i (Iso.refl (G := outside)) e rfl he
  have he' : e' outer.a = o.a := by
    rw [hroot]
    exact onePointIso_left inner i (Iso.refl (G := outside)) e rfl he inner.a
  let f' := onePointIso outer o e' f he' hf
  let H := n.graph outside (gadgetPath (p + q) (l + k))
  have hc : H.Connected :=
    n.connected _ _ hOutside (Score.extendPath_connected (gadget_connected _) _ _)
  obtain ⟨hn, hk, hs⟩ := replace_gadget_paths_at_cut outside hOutside i o n
    rfl rfl rfl rfl rfl hl hp hq hR hRp hRq
  refine ⟨_, inferInstance, H, hc, hn.trans (Nat.card_congr f'.toEquiv).symm, ?_, ?_⟩
  · rw [hG]
    have hcount : cutCount (outer.graph (inner.graph outside first) second) =
        cutCount (o.graph (i.graph outside (gadgetPath p l)) (gadgetPath q k)) :=
      Nat.card_congr (Equiv.subtypeEquiv f'.toEquiv (isCut_congr_iso f'))
    exact hk.trans hcount.symm
  · rw [hG]
    exact hs.trans_eq (connectedSetCount_iso f').symm

private theorem flower_subset_vertexSide {V : Type*} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) (hG : G.Connected) {x r : V} (hx : InTwoBags D.bag x)
    {i : D.Index} (hi : D.IsInnerBlock i) (hxi : x ∈ D.bag i)
    (hr : r ∈ D.vertexSide x i) : D.flower r ⊆ D.vertexSide x i := by
  let p := D.edgeSeparation hG hxi ((D.cut_iff x).mpr hx)
  intro v hv
  rcases Set.mem_insert_iff.mp hv with rfl | ⟨j, hj, hvj⟩
  · exact hr
  have he : (D.deleteIncidenceEdge x i).Adj (.inl r) (.inr j) := by
    apply deleteEdges_adj.mpr
    refine ⟨hj.1, fun h => ?_⟩
    rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp h) with h | h
    · exact hj.2 (Sum.inr.inj h.2 ▸ hi)
    · cases h.1
  exact p.vertex_bag_subset (hr.trans he.reachable) hvj

private theorem terminal_flower_retained {V : Type*} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) (hG : G.Connected) {x r : V}
    (hx : InTwoBags D.bag x) (hr : InTwoBags D.bag r)
    {i : D.Index} (hi : D.IsInnerBlock i) (hxi : x ∈ D.bag i)
    (hout : (coreGraph D).dist (coreCut D r hr) (coreCut D x hx) <
      (coreGraph D).dist (coreCut D r hr) ⟨.inr i, hi⟩) :
    D.flower r ⊆ D.vertexSide x i := by
  let b := coreCut D x hx
  let c : D.coreNodes := ⟨.inr i, hi⟩
  let root := coreCut D r hr
  have hT := D.core_isTree hx
  have hbc : (coreGraph D).Adj b c := hxi
  have hb := isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hbc
  have hn : ¬ ((coreGraph D).deleteEdges {s(b, c)}).Reachable c root := by
    intro h
    have hh := dist_lt_of_mem_bridge_sector hT hbc hout h
    rw [dist_self] at hh
    omega
  have hc : ((coreGraph D).deleteEdges {s(b, c)}).Reachable b root := by
    by_contra h
    exact hn ((Set.ext_iff.mp (BridgeSplit.ofBridge_compl_eq hT.connected hbc hb) root).mp h)
  exact flower_subset_vertexSide D hG hx hi hxi
    ((D.core_delete_reachable_iff hx hi hxi b root).mp hc)

/-- Connected sets through the actual outside root can follow a path to the
retained terminal flower. The singleton at the outside root supplies an extra set. -/
private theorem retained_rooted_ge_terminal {V : Type*} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) (hG : G.Connected) {S : Set V} (hS : (G.induce S).Connected)
    (x : S) (hxc : InTwoBags D.bag x.val) {r : V} (hr : InTwoBags D.bag r) (hxr : x.val ≠ r)
    (hInner : ∃ i, r ∈ D.bag i ∧ D.IsInnerBlock i) (hLeaf : ∃ i, D.IsLeafAt r i)
    (hsub : D.flower r ⊆ S)
    (e : G.induce (D.flower r) ≃g gadget (flowerMass D r))
    (he : e ⟨r, Set.mem_insert _ _⟩ = gadgetRoot (flowerMass D r)) :
    2 + triangular (flowerMass D r : ℚ) ≤ (rootedCount (G.induce S) x : ℚ) := by
  let p := D.flowerSeparation hG hr hInner hLeaf
  obtain ⟨q, hqa, hqb, hleft, hgraph⟩ :=
    restrict_induced_gluing p.onePoint (fun _ => rfl) (fun _ => rfl) p.graph_eq hsub
  have hxF : x.val ∉ D.flower r := fun h => flower_mem_not_cut D hr h hxr hxc
  let a : ↑(D.flowerOutside r ∩ S : Set V) :=
    ⟨x.val, Set.mem_insert_of_mem _ hxF, x.property⟩
  have ha : a ≠ q.a := fun h => hxr ((congrArg Subtype.val h).trans
    (hqa.trans (show p.onePoint.a.val = r from rfl)))
  have hx : q.left a = x := Subtype.ext (hleft a)
  have hconn := connected_left_of_glued q (hgraph ▸ hS)
  have hbound := outside_rooted_lower_bound q (G.induce (D.flower r)) hconn ha
  rw [hx, ← hgraph, hqb, rootedCount_congr_iso e, show e p.onePoint.b = _ from he] at hbound
  have hcast :
      (rootedCount (gadget (flowerMass D r)) (gadgetRoot (flowerMass D r)) : ℚ) + 1 ≤
        (rootedCount (G.induce S) x : ℚ) := by exact_mod_cast hbound
  rw [(gadget_hasArmCounts (flowerMass D r)).rooted] at hcast
  simp only [armRooted, Nat.cast_zero, zero_add] at hcast
  linarith only [hcast]

private theorem outward_neighbor_of_ne_first {W : Type*} {T : SimpleGraph W}
    (hT : T.IsTree) {r b c : W} {p : T.Walk b r} (hp : p.IsPath)
    (hbc : T.Adj b c) (hne : c ≠ p.snd) : T.dist r b < T.dist r c := by
  rcases hT.dist_eq_dist_add_one_of_adj r hbc with h | h
  · have hnear : T.dist r c < T.dist r b := by omega
    have hn : ¬ (T.deleteEdges {s(c, b)}).Reachable b r := by
      intro hbr
      have hh := dist_lt_of_mem_bridge_sector hT hbc.symm hnear hbr
      rw [dist_self] at hh
      omega
    have he := p.mem_edges_of_not_reachable_deleteEdges hn
    rw [Sym2.eq_swap] at he
    exact (hne (hp.eq_snd_of_mem_edges he)).elim
  · omega

private theorem replace_at_cut_of_retained_flower
    {V B Y : Type u} [Finite V] [Finite B] [Finite Y] {G : SimpleGraph V}
    (D : BlockIncidence G) (hG : G.Connected) {S : Set V}
    {x r : V} (hx : InTwoBags D.bag x) (hr : InTwoBags D.bag r) (hxr : x ≠ r)
    (hInner : ∃ i, r ∈ D.bag i ∧ D.IsInnerBlock i) (hLeaf : ∃ i, D.IsLeafAt r i)
    (hsub : D.flower r ⊆ S) (hm : 1 ≤ flowerMass D r)
    (g : G.induce (D.flower r) ≃g gadget (flowerMass D r))
    (hg : g ⟨r, Set.mem_insert _ _⟩ = gadgetRoot (flowerMass D r))
    {i : D.Index} {second : SimpleGraph B} {l k p q : ℕ}
    (inner : OnePoint S (D.blockSide x i) Y) (outer : OnePoint Y B V)
    (hroot : outer.a = inner.left inner.a) (hentry : inner.a.val = x)
    (hgraph : G = outer.graph (inner.graph (G.induce S) (G.induce (D.blockSide x i))) second)
    (e : G.induce (D.blockSide x i) ≃g gadgetPath p l) (f : second ≃g gadgetPath q k)
    (he : e inner.b = gadgetPathRoot p l) (hf : f outer.b = gadgetPathRoot q k)
    (hl : 1 ≤ l) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hpm : p ≤ flowerMass D r) (hqm : k ≠ 0 → q ≤ flowerMass D r) :
    ∃ (X : Type u) (_ : Finite X) (H : SimpleGraph X),
      H.Connected ∧ Nat.card X = Nat.card V ∧ cutCount H = cutCount G ∧
      connectedSetCount H < connectedSetCount G := by
  have hS := connected_left_of_glued inner (connected_left_of_glued outer (hgraph ▸ hG))
  have hrS : r ∈ S := hsub (Set.mem_insert _ _)
  have : Nontrivial S := ⟨⟨inner.a, ⟨r, hrS⟩, fun h => hxr (hentry.symm.trans
    (congrArg Subtype.val h))⟩⟩
  have hcut : InTwoBags D.bag inner.a.val := by simpa only [hentry] using hx
  have hne : inner.a.val ≠ r := by simpa only [hentry] using hxr
  have hbound := retained_rooted_ge_terminal D hG hS inner.a hcut hr hne hInner hLeaf hsub g hg
  have hR : 3 ≤ (rootedCount (G.induce S) inner.a : ℚ) := by
    have hm' : (1 : ℚ) ≤ (flowerMass D r : ℚ) := by exact_mod_cast hm
    linarith only [hbound, hm', mass_le_triangular (flowerMass D r)]
  have hmono (m : ℕ) (hle : m ≤ flowerMass D r) :
      triangular (m : ℚ) ≤ (rootedCount (G.induce S) inner.a : ℚ) - 1 := by
    have hle' : (m : ℚ) ≤ (flowerMass D r : ℚ) := by exact_mod_cast hle
    have ht : triangular (m : ℚ) ≤ triangular (flowerMass D r : ℚ) := by
      unfold triangular
      gcongr
    linarith only [hbound, ht]
  exact strict_replace_of_rooted_arms (G.induce S) hS inner outer hroot hgraph
    e f he hf hl hp hq hR (hmono p hpm) (fun h => hmono q (hqm h))

/-- A deepest bad cut admits a strict replacement in its original order and
cut-count class. The retained coefficient comes from the largest terminal flower. -/
private theorem deepest_bad_cut_strict_replacement {V : Type u} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) (hG : G.Connected) (hc : 2 ≤ cutCount G)
    {r x : V} (hr : InTwoBags D.bag r) (hx : InTwoBags D.bag x)
    (hrdeg : OneJoinedPathTrees.degree (coreGraph D) (coreCut D r hr) = 1)
    (hm : 1 ≤ flowerMass D r)
    (hLargest : ∀ v (hv : InTwoBags D.bag v),
      OneJoinedPathTrees.degree (coreGraph D) (coreCut D v hv) = 1 →
      flowerMass D v ≤ flowerMass D r)
    (hFlowers : ∀ v : actualCuts D,
      ∃ e : G.induce (D.flower v.val) ≃g gadget (flowerMass D v.val),
        e ⟨v.val, Set.mem_insert _ _⟩ = gadgetRoot (flowerMass D v.val))
    (hbad : badCoreNode D (coreCut D x hx))
    (hmax : ∀ y, badCoreNode D y → (coreGraph D).dist (coreCut D r hr) y ≤
      (coreGraph D).dist (coreCut D r hr) (coreCut D x hx)) :
    ∃ (X : Type u) (_ : Finite X) (H : SimpleGraph X),
      H.Connected ∧ Nat.card X = Nat.card V ∧ cutCount H = cutCount G ∧
      connectedSetCount H < connectedSetCount G := by
  classical
  let : Finite D.Index := D.finiteIndex
  let T := coreGraph D
  let b := coreCut D x hx
  let root := coreCut D r hr
  have hT := D.core_isTree hr
  change 3 ≤ OneJoinedPathTrees.degree T b ∨
    (2 ≤ OneJoinedPathTrees.degree T b ∧ ∃ i, D.IsLeafAt x i) at hbad
  have hdeg : 2 ≤ OneJoinedPathTrees.degree T b :=
    hbad.elim (fun h => by omega) And.left
  have hbr : b ≠ root := fun h => by
    rw [h, show OneJoinedPathTrees.degree T root = 1 from hrdeg] at hdeg
    omega
  have hxr : x ≠ r := fun h => hbr (Subtype.ext (congrArg Sum.inl h))
  have hinner := (core_flowers D hr hc).1
  obtain ⟨v, hv, _, hrLeaf⟩ := coreLeaf_cut D root hrdeg
  have hrLeaf' : ∃ i, D.IsLeafAt r i :=
    (show r = v from Sum.inl.inj hv).symm ▸ hrLeaf
  obtain ⟨g, hg⟩ := hFlowers ⟨r, hr⟩
  obtain ⟨path, hpath⟩ := hT.connected.exists_isPath b root
  let children := T.neighborSet b \ {path.snd}
  have hchildren : children.ncard + 1 = OneJoinedPathTrees.degree T b :=
    Set.ncard_sdiff_singleton_add_one (path.adj_snd (Walk.not_nil_of_ne hbr))
  have arm (c : T.neighborSet b) (hne : c.val ≠ path.snd) :
      ∃ (i : D.Index) (_ : D.IsInnerBlock i), c.val.val = .inr i ∧ x ∈ D.bag i ∧
        D.flower r ⊆ D.vertexSide x i ∧
        ∃ (l p : ℕ), 1 ≤ l ∧ 1 ≤ p ∧ p ≤ flowerMass D r ∧
          ∃ e : G.induce (D.blockSide x i) ≃g gadgetPath p l,
            e ⟨x, Set.mem_insert _ _⟩ = gadgetPathRoot p l := by
    have ha : T.Adj b c.val := c.property
    have hout := outward_neighbor_of_ne_first hT hpath ha hne
    rcases c with ⟨⟨w | i, hi⟩, hxi⟩
    · exact False.elim hxi
    obtain ⟨t, ht, l, hdeg', hl, hp, _, _, e, he⟩ :=
      outward_sector_gadgetPath D hG hx hi hxi
        (deepest_core_sector D hT hmax hxi hout) hFlowers
    exact ⟨i, hi, rfl, hxi, terminal_flower_retained D hG hx hr hi hxi hout, l, flowerMass D t,
      hl, hp, hLargest t ht hdeg', e, he⟩
  obtain ⟨c, hc⟩ := (Set.ncard_pos (s := children)).mp (by omega)
  obtain ⟨i, hi, hic, hxi, hRi, l, p, hl, hp, hpm, e, he⟩ :=
    arm ⟨c, hc.1⟩ (fun he => hc.2 (Set.mem_singleton_iff.mpr he))
  rcases hbad with hbranch | ⟨_, hxLeaf⟩
  · obtain ⟨d, hd, hdc⟩ := Set.exists_ne_of_one_lt_ncard (show 1 < children.ncard by omega) c
    obtain ⟨j, _, hjd, hxj, hRj, k, q, _, hq, hqm, f, hf⟩ :=
      arm ⟨d, hd.1⟩ (fun he => hd.2 (Set.mem_singleton_iff.mpr he))
    have hij : i ≠ j := fun h => hdc (Subtype.ext (hjd.trans (h ▸ hic).symm))
    obtain ⟨inner, outer, hroot, hentry, hleft, hright, houterLeft, houterRight, hgraph⟩ :=
      D.two_blockSides_onePoint hG hx hxi hxj hij
    have hiRoot : inner.b = ⟨x, Set.mem_insert _ _⟩ := by
      apply Subtype.ext
      have hh := congrArg Subtype.val inner.root_eq
      rw [hleft, hright, hentry] at hh
      exact hh.symm
    have hoRoot : outer.b = ⟨x, Set.mem_insert _ _⟩ := by
      apply Subtype.ext
      exact (houterRight outer.b).symm.trans (outer.root_eq.symm.trans
        ((houterLeft outer.a).trans
          ((congrArg Subtype.val hroot).trans ((hleft inner.a).trans hentry))))
    exact replace_at_cut_of_retained_flower D hG (S := D.vertexSide x i ∩ D.vertexSide x j)
      hx hr hxr (hinner r hr) hrLeaf'
      (fun _ hv => ⟨hRi hv, hRj hv⟩) hm g hg inner outer hroot hentry hgraph
      e f (hiRoot.symm ▸ he) (hoRoot.symm ▸ hf) hl hp hq hpm (fun _ => hqm)
  · let s := D.edgeSeparation hG hxi ((D.cut_iff x).mpr hx)
    let F := D.flowerSeparation hG hx (hinner x hx) hxLeaf
    have hB : D.blockSide x i ⊆ D.flowerOutside x := by
      intro y hy
      by_cases h : y = x
      · exact h.symm ▸ Set.mem_insert _ _
      · apply Set.mem_insert_of_mem
        intro hyF
        have hv := flower_subset_vertexSide D hG hx hi hxi (Reachable.rfl) hyF
        exact h (Set.mem_singleton_iff.mp (s.overlap ▸
          (show y ∈ D.vertexSide x i ∩ D.blockSide x i from ⟨hv, hy⟩)))
    obtain ⟨inner, hentry, hbi, hleft, hgraph⟩ :=
      restrict_induced_gluing s.onePoint s.left_apply s.right_apply s.graph_eq hB
    have hentry' : inner.a.val = x := hentry.trans
      ((s.left_apply s.onePoint.a).symm.trans s.root)
    have hroot : F.onePoint.a = inner.left inner.a :=
      Subtype.ext ((show F.onePoint.a.val = x from rfl).trans ((hleft _).trans hentry').symm)
    have hRet : D.flower r ⊆ D.vertexSide x i ∩ D.flowerOutside x := by
      intro y hy
      refine ⟨hRi hy, Set.mem_insert_of_mem _ ?_⟩
      intro hyx
      have hyr : y ≠ r := fun h => flower_mem_not_cut D hx hyx
        (fun h' => hxr (h'.symm.trans h)) (h.symm ▸ hr)
      have hyx' : y ≠ x := fun h => flower_mem_not_cut D hr hy
        (fun h' => hxr (h.symm.trans h')) (h.symm ▸ hx)
      obtain ⟨a, ha, hya⟩ := (Set.mem_insert_iff.mp hy).resolve_left hyr
      obtain ⟨a', ha', hya'⟩ := (Set.mem_insert_iff.mp hyx).resolve_left hyx'
      have haa' : a = a' := by
        by_contra h
        exact flower_mem_not_cut D hr hy hyr ⟨a, a', h, hya, hya'⟩
      exact ha.2 ⟨r, x, hxr.symm, ha.1, haa'.symm ▸ ha'.1, hr, hx⟩
    obtain ⟨f, hf⟩ := hFlowers ⟨x, hx⟩
    obtain ⟨j, hj⟩ := hxLeaf
    have hb : inner.b.val = x := by
      rw [hbi, ← s.right_apply, ← s.onePoint.root_eq, s.root]
    have hg' : G = F.onePoint.graph
        (inner.graph (G.induce (D.vertexSide x i ∩ D.flowerOutside x))
          (G.induce (D.blockSide x i))) (G.induce (D.flower x)) := F.graph_eq.trans
        (congrArg (fun H => F.onePoint.graph H (G.induce (D.flower x))) hgraph)
    exact replace_at_cut_of_retained_flower D hG hx hr hxr (hinner r hr) hrLeaf' (k := 0)
      hRet hm g hg inner F.onePoint hroot hentry' hg' e f
      ((Subtype.ext hb : inner.b = ⟨x, Set.mem_insert _ _⟩).symm ▸ he)
      hf hl hp (flowerMass_pos_of_leaf D hj) hpm (fun h => (h rfl).elim)

/-- In a minimizer, the deepest obstruction to an endpoint-flower chain
must be an inner block of order at least three. -/
private theorem minimizer_core_path_or_deepest_bad_block
    {V : Type u} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) (hG : G.Connected) (hc : 3 ≤ cutCount G)
    (hmin : ∀ (W : Type u) [Finite W] (H : SimpleGraph W), H.Connected →
      Nat.card W = Nat.card V → cutCount H = cutCount G →
      connectedSetCount G ≤ connectedSetCount H) :
    ∃ r : actualCuts D,
      let root := coreCut D r.val r.property
      OneJoinedPathTrees.degree (coreGraph D) root = 1 ∧
      1 ≤ flowerMass D r.val ∧
      (∀ v : actualCuts D,
        OneJoinedPathTrees.degree (coreGraph D) (coreCut D v.val v.property) = 1 →
        flowerMass D v.val ≤ flowerMass D r.val) ∧
      (∀ v : actualCuts D, ∃ e : G.induce (D.flower v.val) ≃g gadget (flowerMass D v.val),
        e ⟨v.val, Set.mem_insert _ _⟩ = gadgetRoot (flowerMass D v.val)) ∧
      ((∀ x, ¬ badCoreNode D x) ∧
        (∃ e : pathGraph (cutCount G) ≃g G.induce (actualCuts D),
          EndpointFlowerCover D (e ⟨0, by omega⟩) (e ⟨cutCount G - 1, by omega⟩)) ∨
        ∃ (i : D.Index) (hi : D.IsInnerBlock i),
          let b : D.coreNodes := ⟨.inr i, hi⟩
          3 ≤ Nat.card (D.bag i) ∧
          (∀ x, badCoreNode D x → (coreGraph D).dist root x ≤ (coreGraph D).dist root b) ∧
          ∀ c, (coreGraph D).Adj b c → (coreGraph D).dist root b < (coreGraph D).dist root c →
            CoreSectorPath D b c) := by
  obtain ⟨r, hr, hm, hLargest, hFlowers, hgood | ⟨⟨x | i, h⟩, hb, hmax, hout⟩⟩ :=
    minimizer_rooted_core_dichotomy D hG hc hmin
  · exact ⟨r, hr, hm, hLargest, hFlowers, Or.inl hgood⟩
  · obtain ⟨W, hW, H, hH, hn, hk, hlt⟩ :=
      deepest_bad_cut_strict_replacement D hG (by omega) r.property h hr hm
        (fun v hv => hLargest ⟨v, hv⟩) hFlowers hb hmax
    exact False.elim ((hmin W H hH hn hk).not_gt hlt)
  · exact ⟨r, hr, hm, hLargest, hFlowers, Or.inr ⟨i, h, hb, hmax, hout⟩⟩

private theorem hasArmCounts_of_rootedIso {V : Type*} [Finite V] {G : SimpleGraph V}
    {r : V} {l p : ℕ} (e : G ≃g gadgetPath p l) (he : e r = gadgetPathRoot p l) :
    HasArmCounts G r l p := by
  have hr := (rootedCount_congr_iso e r).trans
    (congrArg (rootedCount (gadgetPath p l)) he)
  have ha := connectedSetCount_iso e
  have h₁ := connectedSetCount_split G r
  have h₂ := connectedSetCount_split (gadgetPath p l) (gadgetPathRoot p l)
  have hc : connectedSetsCard G (fun S => r ∉ S) =
      connectedSetsCard (gadgetPath p l) (fun S => gadgetPathRoot p l ∉ S) := by omega
  exact ⟨by rw [hr]; exact (gadget_path_hasArmCounts p l).rooted,
    by rw [hc]; exact (gadget_path_hasArmCounts p l).avoiding⟩

private theorem cutCount_eq_cutAway_of_not_cut {V : Type*} [Finite V] (G : SimpleGraph V)
    (r : V) (hr : ¬ Score.IsCut G r) : cutCount G = Nat.card (CutAway G r) := by
  apply Nat.card_congr
  exact Equiv.subtypeEquiv (Equiv.refl _) fun v =>
    ⟨fun hv => ⟨hv, fun he => hr (he ▸ hv)⟩, And.left⟩

private def blockArmVertices {V : Type*} {G : SimpleGraph V}
    (D : BlockIncidence G) (i : D.Index) : List (D.bag i × Arm) → Set V
  | [] => D.bag i
  | a :: rest => blockArmVertices D i rest ∪ D.vertexSide a.1.val i

private theorem mem_blockArmVertices {V : Type*} {G : SimpleGraph V}
    {D : BlockIncidence G} {i : D.Index} {arms : List (D.bag i × Arm)} {v : V} :
    v ∈ blockArmVertices D i arms ↔
      v ∈ D.bag i ∨ ∃ a ∈ arms, v ∈ D.vertexSide a.1.val i := by
  induction arms with
  | nil => simp [blockArmVertices]
  | cons a rest ih =>
    simp only [blockArmVertices, Set.mem_union, ih, List.mem_cons]
    constructor
    · rintro ((hv | ⟨b, hb, hv⟩) | hv)
      · exact Or.inl hv
      · exact Or.inr ⟨b, Or.inr hb, hv⟩
      · exact Or.inr ⟨a, Or.inl rfl, hv⟩
    · rintro (hv | ⟨b, rfl | hb, hv⟩)
      · exact Or.inl (Or.inl hv)
      · exact Or.inr hv
      · exact Or.inl (Or.inr ⟨b, hb, hv⟩)

/-- Attach the child sides as induced subgraphs, keeping the central bag
inclusion and tracking the cut predicate at every possible attachment mark. -/
private theorem attach_block_arms {V : Type u} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) (hG : G.Connected) (i : D.Index)
    (arms : List (D.bag i × Arm)) (hmarks : (arms.map Prod.fst).Nodup)
    (hdata : ∀ a ∈ arms, InTwoBags D.bag a.1.val ∧
      1 ≤ a.2.2 ∧
      ∃ e : G.induce (D.vertexSide a.1.val i) ≃g gadgetPath a.2.2 a.2.1,
        e ⟨a.1.val, Reachable.rfl⟩ = gadgetPathRoot a.2.2 a.2.1) :
    let S := blockArmVertices D i arms
    let embed : D.bag i ↪ S := ⟨Set.inclusion (fun _ hv =>
      mem_blockArmVertices.mpr (Or.inl hv)), Set.inclusion_injective _⟩
    ArmAttachments (G.induce (D.bag i)) (G.induce S) embed arms ∧
      (G.induce S).Connected ∧
      Nat.card S = Nat.card (D.bag i) + ((arms.map Prod.snd).map fun a => a.1 + a.2).sum ∧
      cutCount (G.induce S) = ((arms.map Prod.snd).map fun a => a.1 + 1).sum ∧
      ∀ v, Score.IsCut (G.induce S) (embed v) ↔ v ∈ arms.map Prod.fst := by
  classical
  induction arms with
  | nil =>
    have hn (v : D.bag i) : ¬ Score.IsCut (G.induce (D.bag i)) v :=
      fun h => h ((D.block i).delete_connected v)
    have hEmpty : IsEmpty {v // Score.IsCut (G.induce (D.bag i)) v} := ⟨fun v => hn v v.property⟩
    exact ⟨ArmAttachments.base, (D.block i).connected, by simp [blockArmVertices],
      Finite.card_eq_zero_iff.mpr hEmpty, fun v => by
        change Score.IsCut (G.induce (D.bag i)) v ↔ v ∈ ([] : List (D.bag i))
        simpa using hn v⟩
  | cons a rest ih =>
    obtain ⟨hnew, hnodup⟩ := List.nodup_cons.mp hmarks
    obtain ⟨hcut, hp, e, he⟩ := hdata a List.mem_cons_self
    obtain ⟨hattach, hC, hcard, hcount, hmarksRest⟩ :=
      ih hnodup (fun b hb => hdata b (List.mem_cons_of_mem a hb))
    let P := blockArmVertices D i rest
    let B := D.vertexSide a.1.val i
    let A := D.blockSide a.1.val i
    let S := P ∪ B
    let sep := D.edgeSeparation hG a.1.property ((D.cut_iff _).mpr hcut)
    have hPA : P ⊆ A := by
      intro v hv
      rcases mem_blockArmVertices.mp hv with hv | ⟨b, hb, hv⟩
      · exact sep.block_bag_subset Reachable.rfl hv
      · have hne : a.1.val ≠ b.1.val := fun h =>
          hnew (List.mem_map.mpr ⟨b, hb, Subtype.ext h.symm⟩)
        exact (D.vertexSide_subset_blockSide_diff a.1.property b.1.property hne hv).1
    have hAP : A ∩ S = P := by
      ext v
      constructor
      · rintro ⟨hvA, hvP | hvB⟩
        · exact hvP
        · have hr := sep.overlap ▸ (show v ∈ B ∩ A from ⟨hvB, hvA⟩)
          exact mem_blockArmVertices.mpr (Or.inl (Set.mem_singleton_iff.mp hr ▸ a.1.property))
      · exact fun h => ⟨hPA h, Or.inl h⟩
    obtain ⟨q, hqa, hqb, hleft, hgraph⟩ : ∃ q : OnePoint P B S,
        q.a.val = sep.onePoint.b.val ∧ q.b = sep.onePoint.a ∧
        (∀ v, (q.left v).val = v.val) ∧ G.induce S = q.graph (G.induce P) (G.induce B) := by
      rw [← hAP]
      exact restrict_induced_gluing sep.onePoint.swap sep.right_apply sep.left_apply
        (sep.graph_eq.trans (sep.onePoint.swap_graph _ _).symm) Set.subset_union_right
    let j : D.bag i ↪ P := ⟨Set.inclusion (fun _ hv =>
      mem_blockArmVertices.mpr (Or.inl hv)), Set.inclusion_injective _⟩
    have hroot : q.a = j a.1 := by
      apply Subtype.ext
      exact hqa.trans (by
        rw [← sep.right_apply, ← sep.onePoint.root_eq]
        exact sep.root)
    have ha : sep.onePoint.a.val = a.1.val := (sep.left_apply _).symm.trans sep.root
    have htip : e q.b = gadgetPathRoot a.2.2 a.2.1 := by
      rw [hqb]
      exact (congrArg e (Subtype.ext ha)).trans he
    have hAcounts := hasArmCounts_of_rootedIso e htip
    have hBcard := (Nat.card_congr e.toEquiv).trans (gadgetPath_card a.2.2 a.2.1)
    have hBcut : Nat.card (CutAway (G.induce B) q.b) = a.2.1 := by
      rw [← gadgetPath_cutAway hp a.2.1]
      apply Nat.card_congr
      exact Equiv.subtypeEquiv e.toEquiv fun v => by
        change (Score.IsCut (G.induce B) v ∧ v ≠ q.b) ↔
          (Score.IsCut (gadgetPath a.2.2 a.2.1) (e v) ∧ e v ≠ gadgetPathRoot a.2.2 a.2.1)
        rw [← htip, e.injective.ne_iff]
        exact and_congr_left' (isCut_congr_iso e v)
    let : Nontrivial (D.bag i) := Finite.one_lt_card_iff_nontrivial.mp (D.block i).card
    let : Nontrivial P := j.injective.nontrivial
    let : Nontrivial B := sep.vertex_nontrivial
    let embed : D.bag i ↪ S := ⟨Set.inclusion (fun _ hv =>
      (mem_blockArmVertices (arms := a :: rest)).mpr (Or.inl hv)), Set.inclusion_injective _⟩
    have hembed : j.trans q.left = embed :=
      Function.Embedding.ext fun v => Subtype.ext (hleft (j v))
    refine ⟨?_, hgraph ▸ q.connected _ _ hC sep.vertex_connected, ?_, ?_, ?_⟩
    · change ArmAttachments _ (G.induce S) embed _
      rw [hgraph, ← hembed]
      exact ArmAttachments.add hattach q hroot hAcounts
    · have h := onePoint_card q
      change Nat.card P = _ at hcard
      change Nat.card B = _ at hBcard
      rw [hcard, hBcard] at h
      simp only [List.map_cons, List.sum_cons]
      change Nat.card S = _
      omega
    · change cutCount (G.induce S) = _
      have hn : ¬ Score.IsCut (G.induce P) q.a := by
        rw [hroot]
        exact fun h => hnew ((hmarksRest a.1).mp h)
      rw [hgraph, cutCount_eq_away_add_one _ _ (q.not_connected_delete_root _ _),
        onePoint_cutAway q hC sep.vertex_connected, hBcut,
        ← cutCount_eq_cutAway_of_not_cut _ _ hn]
      change cutCount (G.induce P) = _ at hcount
      rw [hcount]
      simp only [List.map_cons, List.sum_cons]
      omega
    · intro v
      change Score.IsCut (G.induce S) (embed v) ↔ _
      rw [← hembed, hgraph]
      change Score.IsCut (q.graph (G.induce P) (G.induce B)) (q.left (j v)) ↔ _
      rw [Score.IsCut, q.cut_left_iff _ _ sep.vertex_connected, hroot, j.injective.eq_iff]
      exact (or_comm.trans (or_congr Iff.rfl (hmarksRest v))).trans List.mem_cons.symm

set_option maxHeartbeats 500000 in
/-- The deepest large inner block can be replaced in the original connected
graph without changing the order or cut count. -/
private theorem deepest_bad_block_strict_replacement {V : Type u} [Finite V]
    {G : SimpleGraph V} (D : BlockIncidence G) (hG : G.Connected) (hc : 3 ≤ cutCount G)
    {r : V} (hr : InTwoBags D.bag r)
    (hrdeg : OneJoinedPathTrees.degree (coreGraph D) (coreCut D r hr) = 1)
    (hm : 1 ≤ flowerMass D r)
    (hLargest : ∀ v (hv : InTwoBags D.bag v),
      OneJoinedPathTrees.degree (coreGraph D) (coreCut D v hv) = 1 →
      flowerMass D v ≤ flowerMass D r)
    (hFlowers : ∀ v : actualCuts D,
      ∃ e : G.induce (D.flower v.val) ≃g gadget (flowerMass D v.val),
        e ⟨v.val, Set.mem_insert _ _⟩ = gadgetRoot (flowerMass D v.val))
    {i : D.Index} (hi : D.IsInnerBlock i) (hlarge : 3 ≤ Nat.card (D.bag i))
    (hmax : ∀ z, badCoreNode D z → (coreGraph D).dist (coreCut D r hr) z ≤
      (coreGraph D).dist (coreCut D r hr) ⟨.inr i, hi⟩) :
    ∃ (X : Type u) (_ : Finite X) (H : SimpleGraph X),
      H.Connected ∧ Nat.card X = Nat.card V ∧ cutCount H = cutCount G ∧
      connectedSetCount H < connectedSetCount G := by
  classical
  let : Finite D.Index := D.finiteIndex
  let T := coreGraph D
  let b : D.coreNodes := ⟨.inr i, hi⟩
  let root := coreCut D r hr
  have hT := D.core_isTree hr
  have hbr : b ≠ root := fun h => Sum.inr_ne_inl (congrArg Subtype.val h)
  obtain ⟨path, hpath, hlen⟩ := hT.connected.exists_path_of_dist b root
  have hnil := Walk.not_nil_of_ne hbr (p := path)
  have hAdj := path.adj_snd hnil
  obtain ⟨x, hx, hxi, hparent⟩ : ∃ (x : V) (hx : InTwoBags D.bag x),
      x ∈ D.bag i ∧ path.snd = coreCut D x hx := by
    rcases h : path.snd with ⟨y | j, hy⟩
    · rw [h] at hAdj
      exact ⟨y, hy, hAdj, rfl⟩
    · rw [h] at hAdj
      exact hAdj.elim
  let sep := D.edgeSeparation hG hxi ((D.cut_iff _).mpr hx)
  let W := D.vertexSide x i
  let B := D.blockSide x i
  let mark : D.bag i := ⟨x, hxi⟩
  let Children := {v : D.bag i // InTwoBags D.bag v.val ∧ v ≠ mark}
  have hchild (v : Children) :
      ∃ l p : ℕ, 1 ≤ p ∧ p ≤ flowerMass D r ∧
        ∃ e : G.induce (D.vertexSide v.val.val i) ≃g gadgetPath p l,
          e ⟨v.val.val, Reachable.rfl⟩ = gadgetPathRoot p l := by
    let c := coreCut D v.val.val v.property.1
    have hadj : T.Adj b c := v.val.property
    have hne : c ≠ path.snd := by
      rw [hparent]
      exact fun h => v.property.2 (Subtype.ext (Sum.inl.inj (congrArg Subtype.val h)))
    have hout := outward_neighbor_of_ne_first hT hpath hadj hne
    have hsector := deepest_core_sector D hT hmax hadj hout
    obtain ⟨t, ht, l, hdeg, _, hp, _, _, e, he⟩ :=
      outward_sector_gadgetPath_aux D hG v.property.1 hi v.val.property
        (b := b) (c := c) (Or.inr ⟨rfl, rfl⟩) hsector hFlowers
    have hIso : ∃ f : G.induce (D.sectorVertices v.val.val i (.inl v.val.val)) ≃g
        gadgetPath (flowerMass D t) l,
        ∀ a, a.val = v.val.val → f a = gadgetPathRoot (flowerMass D t) l :=
      ⟨e, fun a ha => (congrArg e (Subtype.ext ha)).trans he⟩
    rw [D.sectorVertices_cut_eq_vertexSide] at hIso
    obtain ⟨f, hf⟩ := hIso
    exact ⟨l, flowerMass D t, hp, hLargest t ht hdeg, f, hf _ rfl⟩
  choose l p hpos hmass e he using hchild
  let := Fintype.ofFinite Children
  let children : List Children := (Finset.univ : Finset Children).toList
  let entry (v : Children) : D.bag i × Arm := (v.val, l v, p v)
  let arms := children.map entry
  have hmem (v : Children) : v ∈ children := Finset.mem_toList.mpr (Finset.mem_univ _)
  have hmarkmap : arms.map Prod.fst = children.map Subtype.val := List.map_map
  have hmarks : (mark :: arms.map Prod.fst).Nodup := by
    rw [List.nodup_cons, hmarkmap]
    refine ⟨?_, Finset.nodup_toList _ |>.map Subtype.val_injective⟩
    intro h
    obtain ⟨v, _, hv⟩ := List.mem_map.mp h
    exact v.property.2 hv
  have hdata (a : D.bag i × Arm) (ha : a ∈ arms) :
      InTwoBags D.bag a.1.val ∧ 1 ≤ a.2.2 ∧
      ∃ e : G.induce (D.vertexSide a.1.val i) ≃g gadgetPath a.2.2 a.2.1,
        e ⟨a.1.val, Reachable.rfl⟩ = gadgetPathRoot a.2.2 a.2.1 := by
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp ha
    exact ⟨v.property.1, hpos v, e v, he v⟩
  have hS : blockArmVertices D i arms = B := by
    change _ = D.blockSide x i
    rw [D.blockSide_eq_bag_union_vertexSides hG hx hxi]
    ext v
    rw [mem_blockArmVertices]
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨a, ha, hv⟩
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp ha
      exact ⟨c.val.val, c.val.property, c.property.1,
        fun h => c.property.2 (Subtype.ext h), hv⟩
    · rintro ⟨y, hyi, hy, hyx, hv⟩
      let c : Children := ⟨⟨y, hyi⟩, hy, fun h => hyx (congrArg Subtype.val h)⟩
      exact ⟨entry c, List.mem_map.mpr ⟨c, hmem c, rfl⟩, hv⟩
  have hBundle : ∃ embed : D.bag i ↪ B,
      ArmAttachments (G.induce (D.bag i)) (G.induce B) embed arms ∧
        (∀ v, (embed v).val = v.val) ∧
        (G.induce B).Connected ∧
        Nat.card B = Nat.card (D.bag i) + ((arms.map Prod.snd).map fun a => a.1 + a.2).sum ∧
        cutCount (G.induce B) = ((arms.map Prod.snd).map fun a => a.1 + 1).sum ∧
        ∀ v, Score.IsCut (G.induce B) (embed v) ↔ v ∈ arms.map Prod.fst := by
    rw [← hS]
    obtain ⟨hattach, hBconn, hBcard, hBcut, hBmarks⟩ :=
      attach_block_arms D hG i arms (List.nodup_cons.mp hmarks).2 hdata
    exact ⟨_, hattach, fun _ => rfl, hBconn, hBcard, hBcut, hBmarks⟩
  obtain ⟨embed, hattach, hEmbed, hBconn, hBcard, hBcut, hBmarks⟩ := hBundle
  let old := sep.onePoint
  have hOld : old.b = embed mark := by
    apply Subtype.ext
    rw [hEmbed]
    change old.b.val = x
    rw [← sep.right_apply, ← old.root_eq]
    exact sep.root
  have hnold : ¬ Score.IsCut (G.induce B) old.b := by
    rw [hOld, hBmarks]
    exact (List.nodup_cons.mp hmarks).1
  have hdist : T.dist root (coreCut D x hx) < T.dist root b := by
    have hle : T.dist root (coreCut D x hx) ≤ path.tail.length :=
      (show T.dist root (coreCut D x hx) = T.dist path.snd root by rw [hparent, dist_comm]).le.trans
        (dist_le path.tail)
    have hadd := path.length_tail_add_one hnil
    change path.length = T.dist b root at hlen
    rw [dist_comm] at hlen
    omega
  have hRet := terminal_flower_retained D hG hx hr hi hxi hdist
  have hInner := (core_flowers D hr (by omega)).1 r hr
  obtain ⟨z, hz, _, hLeaf⟩ := coreLeaf_cut D root hrdeg
  have hLeaf' : ∃ j, D.IsLeafAt r j := (Sum.inl.inj hz).symm ▸ hLeaf
  obtain ⟨g, hg⟩ := hFlowers ⟨r, hr⟩
  have ha : old.a.val = x := (sep.left_apply _).symm.trans sep.root
  have hR : 1 + triangular (flowerMass D r : ℚ) ≤ (rootedCount (G.induce W) old.a : ℚ) := by
    by_cases hxr : x = r
    · let fsep := D.flowerSeparation hG hr hInner hLeaf'
      obtain ⟨q, hqa, hqb, hleft, hgraph⟩ :=
        restrict_induced_gluing fsep.onePoint (fun _ => rfl) (fun _ => rfl) fsep.graph_eq hRet
      have hroot : old.a = q.right q.b := by
        apply Subtype.ext
        rw [← q.root_eq, hleft, hqa]
        exact ha.trans hxr
      rw [hroot, ← q.root_eq, hgraph, q.rootedCount_root, Nat.cast_mul]
      have hge : (1 : ℚ) ≤ rootedCount (G.induce (D.flowerOutside r ∩ W)) q.a := by
        exact_mod_cast rootedCount_pos _ _
      have hright : (rootedCount (G.induce (D.flower r)) q.b : ℚ) =
          1 + triangular (flowerMass D r : ℚ) := by
        rw [hqb, rootedCount_congr_iso g, show g fsep.onePoint.b = _ from hg,
          (gadget_hasArmCounts _).rooted]
        simp [armRooted]
      rw [hright]
      exact le_mul_of_one_le_left
        (by linarith only [mass_le_triangular (flowerMass D r), Nat.cast_nonneg (α := ℚ) (flowerMass D r)]) hge
    · have h := retained_rooted_ge_terminal D hG sep.vertex_connected old.a
        (ha.symm ▸ hx) hr (ha.symm ▸ hxr) hInner hLeaf' hRet g hg
      linarith only [h]
  have hRtwo : 2 ≤ (rootedCount (G.induce W) old.a : ℚ) := by
    have hm' : (1 : ℚ) ≤ flowerMass D r := by exact_mod_cast hm
    linarith only [hR, hm', mass_le_triangular (flowerMass D r)]
  have hchildBound (a : Arm) (ha : a ∈ arms.map Prod.snd) :
      1 ≤ a.2 ∧ triangular (a.2 : ℚ) ≤ (rootedCount (G.induce W) old.a : ℚ) - 1 := by
    obtain ⟨b, hb, hba⟩ := List.mem_map.mp ha
    obtain ⟨v, _, hvb⟩ := List.mem_map.mp hb
    rw [← hba, ← hvb]
    have hle : (p v : ℚ) ≤ flowerMass D r := by exact_mod_cast hmass v
    have ht : triangular (p v : ℚ) ≤ triangular (flowerMass D r : ℚ) := by
      unfold triangular
      gcongr
    exact ⟨hpos v, by dsimp [entry]; linarith only [hR, ht]⟩
  have hnonempty : 1 ≤ arms.length := by
    obtain ⟨v, w, hne, hvi, hwi, hv, hw⟩ := hi
    have h : ∃ v : D.bag i, InTwoBags D.bag v.val ∧ v ≠ mark := by
      by_cases he : v = x
      · exact ⟨⟨w, hwi⟩, hw, fun h => hne (he.trans (congrArg Subtype.val h).symm)⟩
      · exact ⟨⟨v, hvi⟩, hv, fun h => he (congrArg Subtype.val h)⟩
    obtain ⟨v, hv⟩ := h
    exact List.length_pos_of_mem (List.mem_map.mpr ⟨⟨v, hv⟩, hmem _, rfl⟩)
  have hle : (mark :: arms.map Prod.fst).length ≤ Nat.card (D.bag i) := by
    let := Fintype.ofFinite (D.bag i)
    rw [Nat.card_eq_fintype_card, ← List.toFinset_card_of_nodup hmarks]
    exact Finset.card_le_univ _
  let extra := Nat.card (D.bag i) - (arms.length + 1)
  have hcoreCard : Nat.card (D.bag i) = arms.length + extra + 1 := by
    simp only [List.length_cons, List.length_map] at hle
    change Nat.card (D.bag i) = arms.length + (Nat.card (D.bag i) - (arms.length + 1)) + 1
    rw [add_comm arms.length, add_assoc, Nat.sub_add_cancel hle]
  let len := arms.length + ((arms.map Prod.snd).map Prod.fst).sum
  let mass := extra + totalMass (arms.map Prod.snd)
  have hmassPos : 1 ≤ mass := by
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil (arms.map Prod.snd)
      (show arms.map Prod.snd ≠ [] from fun h => by
        have := congrArg List.length h
        simp only [List.length_map, List.length_nil] at this
        omega)
    have hb := (hchildBound a ha).1
    have hle := List.le_sum_of_mem (List.mem_map.mpr ⟨a, ha, rfl⟩ :
      a.2 ∈ (arms.map Prod.snd).map Prod.snd)
    exact Nat.le_trans (hb.trans hle) (Nat.le_add_left _ _)
  let K := gadgetPath mass len
  let seam := joinAt old.a (gadgetPathRoot mass len)
  let X := W ⊕ {v : GadgetPathVertex mass len // v ≠ gadgetPathRoot mass len}
  let H : SimpleGraph X := seam.graph (G.induce W) K
  let : Finite X := inferInstanceAs (Finite (W ⊕ {v : GadgetPathVertex mass len //
    v ≠ gadgetPathRoot mass len}))
  let : Nontrivial W := sep.vertex_nontrivial
  let : Nontrivial B := sep.block_nontrivial
  let : Nontrivial (GadgetPathVertex mass len) := gadgetPath_nontrivial hmassPos len
  have hK : K.Connected := Score.extendPath_connected (gadget_connected mass) _ _
  have hsum (a : List Arm) :
      (a.map (fun v => v.1 + v.2)).sum = (a.map Prod.fst).sum + totalMass a ∧
      (a.map (fun v => v.1 + 1)).sum = a.length + (a.map Prod.fst).sum := by
    induction a with
    | nil => simp [totalMass]
    | cons v a ih =>
      simp only [totalMass, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
      omega
  have hcard : Nat.card B = Nat.card (GadgetPathVertex mass len) := by
    rw [hBcard, (hsum _).1, hcoreCard, gadgetPath_card]
    dsimp [mass, len]
    omega
  have hcnt : cutCount (G.induce B) = len := by
    rw [hBcut, (hsum _).2, List.length_map]
  refine ⟨X, inferInstance, H, seam.connected _ _ sep.vertex_connected hK, ?_, ?_, ?_⟩
  · have hold : Nat.card V + 1 = Nat.card W + Nat.card B := onePoint_card old
    have hnew : Nat.card X + 1 = Nat.card W + Nat.card (GadgetPathVertex mass len) :=
      onePoint_card seam
    omega
  · have hcut : cutCount H = Nat.card (CutAway (G.induce W) old.a) + len + 1 := by
      change cutCount (seam.graph (G.induce W) K) = _
      rw [cutCount_eq_away_add_one _ _ (seam.not_connected_delete_root _ _),
        onePoint_cutAway seam sep.vertex_connected hK]
      exact congrArg (fun n => Nat.card (CutAway (G.induce W) old.a) + n + 1)
        (gadgetPath_cutAway hmassPos len)
    have hold := congrArg cutCount sep.graph_eq
    change cutCount G = cutCount (old.graph (G.induce W) (G.induce B)) at hold
    rw [cutCount_eq_away_add_one _ _ (old.not_connected_delete_root _ _),
      onePoint_cutAway old sep.vertex_connected hBconn,
      ← cutCount_eq_cutAway_of_not_cut _ _ hnold, hcnt] at hold
    exact hcut.trans hold.symm
  · have hmt : 2 ≤ arms.length + extra := by omega
    exact (replace_two_connected_block (G.induce (D.bag i)) (G.induce W)
      (G.induce B) K old seam rfl embed mark hOld arms hattach extra hnonempty
      hmt hmarks hcoreCard (D.block i).connected (D.block i).delete_connected
      hRtwo hchildBound (gadget_path_hasArmCounts mass len)).trans_eq
        (congrArg connectedSetCount sep.graph_eq).symm

/-- With at least three cuts, a minimizer has a cut path with flowers at its endpoints. -/
private theorem minimizer_core_path_with_endpoint_flowers
    {V : Type u} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) (hG : G.Connected) (hc : 3 ≤ cutCount G)
    (hmin : ∀ (W : Type u) [Finite W] (H : SimpleGraph W), H.Connected →
      Nat.card W = Nat.card V → cutCount H = cutCount G →
      connectedSetCount G ≤ connectedSetCount H) :
    ∃ r : actualCuts D,
      let root := coreCut D r.val r.property
      OneJoinedPathTrees.degree (coreGraph D) root = 1 ∧
      1 ≤ flowerMass D r.val ∧
      (∀ v : actualCuts D,
        OneJoinedPathTrees.degree (coreGraph D) (coreCut D v.val v.property) = 1 →
        flowerMass D v.val ≤ flowerMass D r.val) ∧
      (∀ v : actualCuts D, ∃ e : G.induce (D.flower v.val) ≃g gadget (flowerMass D v.val),
        e ⟨v.val, Set.mem_insert _ _⟩ = gadgetRoot (flowerMass D v.val)) ∧
      (∀ x, ¬ badCoreNode D x) ∧
      ∃ e : pathGraph (cutCount G) ≃g G.induce (actualCuts D),
        EndpointFlowerCover D (e ⟨0, by omega⟩) (e ⟨cutCount G - 1, by omega⟩) := by
  obtain ⟨r, hr, hm, hLargest, hFlowers, hgood | ⟨i, hi, hbad, hmax, _⟩⟩ :=
    minimizer_core_path_or_deepest_bad_block D hG hc hmin
  · exact ⟨r, hr, hm, hLargest, hFlowers, hgood⟩
  · obtain ⟨W, _, H, hH, hn, hk, hlt⟩ :=
      deepest_bad_block_strict_replacement D hG hc r.property hr hm
        (fun v hv => hLargest ⟨v, hv⟩) hFlowers hi hbad hmax
    exact False.elim ((hmin W H hH hn hk).not_gt hlt)

abbrev ChainVertex (p l q : ℕ) :=
  GadgetPathVertex p l ⊕ {v : GadgetVertex q // v ≠ gadgetRoot q}

/-- The source's `Ch(p + 1, l + 1, q + 1)`. The two rooted end gadgets are
an edge for mass one, two pendant edges for mass two, and a cycle otherwise.
The joining path has `l` edges, so for `l = 0` the two roots coincide. -/
noncomputable def chain (p l q : ℕ) : SimpleGraph (ChainVertex p l q) :=
  (joinAt (gadgetPathRoot p l) (gadgetRoot q)).graph (gadgetPath p l) (gadget q)

/-- Gluing the far gadget onto an arm gives the paper's chain with parameters
`(p + 1, l + 1, q + 1)`, including the case of one shared cut vertex. -/
private theorem chain_parameters {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (l : ℕ) :
    (chain p l q).Connected ∧ Nat.card (ChainVertex p l q) = p + l + q + 1 ∧
      cutCount (chain p l q) = l + 1 ∧
      (connectedSetCount (chain p l q) : ℚ) =
        (l.choose 2 : ℚ) + 2 * l + 1 + ((l : ℚ) + 2) * (triangular p + triangular q) +
          triangular p * triangular q - penalty p - penalty q := by
  classical
  let seam := joinAt (gadgetPathRoot p l) (gadgetRoot q)
  let := Fintype.ofFinite (GadgetPathVertex p l)
  let := Fintype.ofFinite (GadgetVertex q)
  have : Finite (GadgetPathVertex p l ⊕ {v : GadgetVertex q // v ≠ gadgetRoot q}) :=
    Finite.of_fintype _
  have hA : (gadgetPath p l).Connected := Score.extendPath_connected (gadget_connected p) _ _
  have hB := gadget_connected q
  have : Nontrivial (GadgetPathVertex p l) := gadgetPath_nontrivial hp l
  have : Nontrivial (GadgetVertex q) := gadgetPath_nontrivial hq 0
  have hcut : Nat.card (CutAway (gadget q) (gadgetRoot q)) = 0 := by
    exact gadgetPath_cutAway hq 0
  refine ⟨seam.connected _ _ hA hB, ?_, ?_, ?_⟩
  · have h : Nat.card (ChainVertex p l q) + 1 =
        Nat.card (GadgetPathVertex p l) + Nat.card (GadgetVertex q) := onePoint_card seam
    have hP := gadgetPath_card p l
    have hqcard : Nat.card (GadgetVertex q) = q + 0 + 1 := gadgetPath_card q 0
    rw [hP, hqcard] at h
    omega
  · change cutCount (seam.graph (gadgetPath p l) (gadget q)) = l + 1
    rw [cutCount_eq_away_add_one _ _ (seam.not_connected_delete_root _ _),
      onePoint_cutAway seam hA hB]
    change Nat.card (CutAway (gadgetPath p l) (gadgetPathRoot p l)) +
      Nat.card (CutAway (gadget q) (gadgetRoot q)) + 1 = l + 1
    rw [gadgetPath_cutAway hp, hcut, Nat.add_zero]
  · have h₁ : HasArmCounts (gadgetPath p l) (gadgetPathRoot p l) l p :=
      gadget_path_hasArmCounts p l
    have h₂ := gadget_hasArmCounts q
    change (connectedSetCount (seam.graph (gadgetPath p l) (gadget q)) : ℚ) = _
    rw [seam.connectedSetCount_graph]
    push_cast
    change (rootedCount (gadgetPath p l) (gadgetPathRoot p l) : ℚ) *
        (rootedCount (gadget q) (gadgetRoot q) : ℚ) +
        (connectedSetsCard (gadgetPath p l) (fun S => gadgetPathRoot p l ∉ S) : ℚ) +
        (connectedSetsCard (gadget q) (fun S => gadgetRoot q ∉ S) : ℚ) = _
    rw [h₁.rooted, h₁.avoiding, h₂.rooted, h₂.avoiding, Nat.cast_choose_two]
    simp only [armRooted, armAvoiding, Nat.cast_zero, zero_add, triangular]
    ring

open AttachmentPath (layerEquiv layerEquiv_old fresh extendPath_adj_old
  extendPath_adj_fresh_old extendPath_adj_fresh_fresh tip_succ_eq)

/-- Coordinates for a path attached to a rooted graph in an ambient vertex type. -/
private theorem extendPath_embedding {A X : Type*} (H : SimpleGraph A) (r : A) (l : ℕ)
    (f : A ↪ X) (s : Fin (l + 1) ↪ X) (hroot : f r = s 0)
    (hseam : ∀ a i, f a = s i → i = 0) :
    ∃ k : Score.Layer A l ↪ X,
      k (Score.tip r l) = s (Fin.last l) ∧
      Set.range k = Set.range f ∪ Set.range s ∧
      (Score.extendPath H r l).map k = H.map f ⊔ (SimpleGraph.pathGraph (l + 1)).map s := by
  let coord := layerEquiv A l
  let g : A ⊕ Fin l → X := Sum.elim f (fun i => s i.succ)
  have hg : Function.Injective g := by
    intro x y h
    rcases x with a | i <;> rcases y with b | j
    · exact congrArg Sum.inl (f.injective h)
    · exact (Fin.succ_ne_zero _ (hseam a j.succ h)).elim
    · exact (Fin.succ_ne_zero _ (hseam b i.succ h.symm)).elim
    · exact congrArg Sum.inr (Fin.succ_injective _ (s.injective h))
  let k : Score.Layer A l ↪ X := ⟨g ∘ coord.symm, hg.comp coord.symm.injective⟩
  have old (a : A) : k (Score.old l a) = f a := by
    rw [← layerEquiv_old]
    change g (coord.symm (coord (.inl a))) = f a
    rw [coord.symm_apply_apply]
    rfl
  have new (i : Fin l) : k (fresh i) = s i.succ := by
    change g (coord.symm (coord (.inr i))) = s i.succ
    rw [coord.symm_apply_apply]
    rfl
  refine ⟨k, ?_, ?_, ?_⟩
  · cases l with
    | zero => exact hroot
    | succ n =>
      rw [tip_succ_eq, new]
      rfl
  · ext v
    refine ⟨?_, ?_⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨a | i, rfl⟩ := coord.surjective x
      · exact Or.inl ⟨a, by simpa only [coord, layerEquiv_old] using (old a).symm⟩
      · exact Or.inr ⟨i.succ, new i |>.symm⟩
    · rintro (⟨a, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨_, old a⟩
      · refine Fin.cases ?_ (fun j => ?_) i
        · exact ⟨_, (old r).trans hroot⟩
        · exact ⟨_, new j⟩
  · ext v w
    simp only [SimpleGraph.sup_adj, SimpleGraph.map_adj]
    have cross (i : Fin l) (a : A)
        (h : (Score.extendPath H r l).Adj (fresh i) (Score.old l a)) :
        (SimpleGraph.pathGraph (l + 1)).Adj i.succ 0 ∧ a = r := by
      obtain ⟨hi, ha⟩ := (extendPath_adj_fresh_old H r l i a).mp h
      exact ⟨SimpleGraph.pathGraph_adj.mpr (Or.inr (by simpa using hi)), ha⟩
    have cross' (i : Fin l) (h : (SimpleGraph.pathGraph (l + 1)).Adj i.succ 0) :
        (Score.extendPath H r l).Adj (fresh i) (Score.old l r) := by
      apply (extendPath_adj_fresh_old H r l i r).mpr
      have hi := SimpleGraph.pathGraph_adj.mp h
      simp only [Fin.val_succ, Fin.val_zero] at hi
      exact ⟨by omega, rfl⟩
    constructor
    · rintro ⟨x, y, h, rfl, rfl⟩
      obtain ⟨a | i, rfl⟩ := coord.surjective x <;>
        obtain ⟨b | j, rfl⟩ := coord.surjective y <;>
        simp only [coord, layerEquiv_old] at h ⊢
      · exact Or.inl ⟨a, b, (extendPath_adj_old H r l a b).mp h,
          (old a).symm, (old b).symm⟩
      · obtain ⟨hj, ha⟩ := cross j a h.symm
        exact Or.inr ⟨0, j.succ, hj.symm, ((old a).trans ((congrArg f ha).trans hroot)).symm,
          (new j).symm⟩
      · obtain ⟨hi, hb⟩ := cross i b h
        exact Or.inr ⟨i.succ, 0, hi, (new i).symm,
          ((old b).trans ((congrArg f hb).trans hroot)).symm⟩
      · have hij := (extendPath_adj_fresh_fresh H r l i j).mp h
        exact Or.inr ⟨i.succ, j.succ, SimpleGraph.pathGraph_adj.mpr (by
          simp only [Fin.val_succ]
          omega), (new i).symm, (new j).symm⟩
    · rintro (⟨a, b, h, rfl, rfl⟩ | ⟨i, j, h, rfl, rfl⟩)
      · exact ⟨_, _, (extendPath_adj_old H r l a b).mpr h, old a, old b⟩
      · revert h
        refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
        · exact fun h => (h.ne rfl).elim
        · exact fun h => ⟨_, _, (cross' j h.symm).symm, (old r).trans hroot, new j⟩
        · exact fun h => ⟨_, _, cross' i h, new i, (old r).trans hroot⟩
        · intro h
          have hij := SimpleGraph.pathGraph_adj.mp h
          simp only [Fin.val_succ] at hij
          exact ⟨_, _, (extendPath_adj_fresh_fresh H r l i j).mpr (by omega), new i, new j⟩


/-- The one-point gluing is realized by pieces whose images cover the ambient
graph and intersect at the specified root. -/
private theorem joinAt_iso_of_cover {A B X : Type*} {H : SimpleGraph A}
    {K : SimpleGraph B} {G : SimpleGraph X} (a : A) (b : B)
    (f : A ↪ X) (g : B ↪ X) (hroot : f a = g b)
    (hseam : ∀ x y, f x = g y → x = a ∧ y = b)
    (hcover : ∀ v, v ∈ Set.range f ∪ Set.range g)
    (hedges : G = H.map f ⊔ K.map g) :
    Nonempty ((joinAt a b).graph H K ≃g G) := by
  classical
  let j := joinAt a b
  let k : A ⊕ {y : B // y ≠ b} → X := Sum.elim f (fun y => g y.val)
  have hl (x : A) : k (j.left x) = f x := rfl
  have hr (y : B) : k (j.right y) = g y := by
    by_cases hy : y = b
    · subst y
      simpa [j, joinAt, k] using hroot
    · simp [j, joinAt, k, hy]
  have hk : Function.Bijective k := by
    constructor
    · intro x y h
      rcases x with x | x <;> rcases y with y | y
      · exact congrArg Sum.inl (f.injective h)
      · exact (y.property (hseam _ _ h).2).elim
      · exact (x.property (hseam _ _ h.symm).2).elim
      · exact congrArg Sum.inr (Subtype.ext (g.injective h))
    · intro v
      rcases hcover v with ⟨x, hx⟩ | ⟨y, hy⟩
      · exact ⟨j.left x, (hl x).trans hx⟩
      · exact ⟨j.right y, (hr y).trans hy⟩
  refine ⟨{ toEquiv := Equiv.ofBijective k hk, map_rel_iff' := ?_ }⟩
  intro u v
  change G.Adj (k u) (k v) ↔ (j.graph H K).Adj u v
  rw [hedges, OnePoint.graph]
  simp only [SimpleGraph.sup_adj, SimpleGraph.map_adj, ← hl, ← hr, hk.1.eq_iff]

/-- The three induced pieces with their exact seams realize the literal chain. -/
private theorem chain_iso_of_endpoint_cover {V : Type*} {G : SimpleGraph V}
    (D : BlockIncidence G) {p q l : ℕ}
    (e : SimpleGraph.pathGraph (l + 1) ≃g G.induce (actualCuts D))
    (hcover : EndpointFlowerCover D (e 0) (e (Fin.last l)))
    (el : gadget p ≃g G.induce (D.flower (e 0).val))
    (er : gadget q ≃g G.induce (D.flower (e (Fin.last l)).val))
    (hl : (el (gadgetRoot p)).val = (e 0).val)
    (hr : (er (gadgetRoot q)).val = (e (Fin.last l)).val) :
    Nonempty (chain p l q ≃g G) := by
  let L := D.flower (e 0).val
  let R := D.flower (e (Fin.last l)).val
  let C := actualCuts D
  let f : GadgetVertex p ↪ V := el.toEquiv.toEmbedding.trans (Function.Embedding.subtype _)
  let g : GadgetVertex q ↪ V := er.toEquiv.toEmbedding.trans (Function.Embedding.subtype _)
  let s : Fin (l + 1) ↪ V := e.toEquiv.toEmbedding.trans (Function.Embedding.subtype _)
  have leftSeam (x : GadgetVertex p) (i : Fin (l + 1)) (h : f x = s i) : i = 0 := by
    have hm : s i ∈ L ∩ C := ⟨h ▸ (el x).property, (e i).property⟩
    rw [hcover.left_seam] at hm
    exact e.injective (Subtype.ext (Set.mem_singleton_iff.mp hm))
  obtain ⟨k, htip, hk, hpath⟩ := extendPath_embedding (gadget p) (gadgetRoot p) l f s hl leftSeam
  have rightSeam (x : GadgetPathVertex p l) (y : GadgetVertex q) (h : k x = g y) :
      x = gadgetPathRoot p l ∧ y = gadgetRoot q := by
    have hm : g y ∈ Set.range f ∪ Set.range s := hk ▸ ⟨x, h⟩
    rcases hm with ⟨z, hz⟩ | ⟨i, hi⟩
    · have hL : f z ∈ L := (el z).property
      have hR : g y ∈ R := (er y).property
      exact (Set.disjoint_left.mp hcover.disjoint (hz ▸ hL) hR).elim
    · have hiC : s i ∈ C := (e i).property
      have hy : g y ∈ R ∩ C := ⟨(er y).property, hi ▸ hiC⟩
      rw [hcover.right_seam] at hy
      have he : g y = s (Fin.last l) := Set.mem_singleton_iff.mp hy
      exact ⟨k.injective (h.trans (he.trans htip.symm)), g.injective (he.trans hr.symm)⟩
  have ranges {A : Type} {H : SimpleGraph A} {T : Set V} (i : H ≃g G.induce T) :
      Set.range (i.toEquiv.toEmbedding.trans (Function.Embedding.subtype _)) = T := by
    ext v
    exact ⟨fun ⟨x, hx⟩ => hx ▸ (i x).property,
      fun hv => ⟨i.symm ⟨v, hv⟩, congrArg Subtype.val (i.apply_symm_apply ⟨v, hv⟩)⟩⟩
  have maps {A : Type} {H : SimpleGraph A} {T : Set V} (i : H ≃g G.induce T)
      (v w : V) :
      (H.map (i.toEquiv.toEmbedding.trans (Function.Embedding.subtype _))).Adj v w ↔
        G.Adj v w ∧ v ∈ T ∧ w ∈ T := by
    rw [SimpleGraph.map_adj]
    constructor
    · rintro ⟨x, y, hadj, rfl, rfl⟩
      exact ⟨i.map_rel_iff.mpr hadj, (i x).property, (i y).property⟩
    · rintro ⟨hadj, hv, hw⟩
      exact ⟨i.symm ⟨v, hv⟩, i.symm ⟨w, hw⟩, i.symm.map_rel_iff.mpr hadj,
        congrArg Subtype.val (i.apply_symm_apply ⟨v, hv⟩),
        congrArg Subtype.val (i.apply_symm_apply ⟨w, hw⟩)⟩
  apply joinAt_iso_of_cover (gadgetPathRoot p l) (gadgetRoot q) k g
    (htip.trans hr.symm) rightSeam
  · intro v
    simp only [hk, f, g, s, ranges el, ranges e, ranges er]
    rcases hcover.vertices v with hc | hL | hR
    · exact Or.inl (Or.inr hc)
    · exact Or.inl (Or.inl hL)
    · exact Or.inr hR
  · change G = (Score.extendPath (gadget p) (gadgetRoot p) l).map k ⊔ (gadget q).map g
    rw [hpath]
    ext v w
    simp only [f, g, s, SimpleGraph.sup_adj, maps el, maps e, maps er]
    constructor
    · intro h
      rcases hcover.edges h with hc | hL | hR
      · exact Or.inl (Or.inr ⟨h, hc⟩)
      · exact Or.inl (Or.inl ⟨h, hL⟩)
      · exact Or.inr ⟨h, hR⟩
    · rintro ((h | h) | h) <;> exact h.1

/-- Reversing the cut path exchanges the two endpoint flowers. -/
private def reverseCutPath (n : ℕ) : SimpleGraph.pathGraph n ≃g SimpleGraph.pathGraph n where
  toEquiv := Fin.revPerm
  map_rel_iff' {i j} := by
    change (SimpleGraph.pathGraph n).Adj i.rev j.rev ↔ (SimpleGraph.pathGraph n).Adj i j
    rw [SimpleGraph.pathGraph_adj, SimpleGraph.pathGraph_adj, Fin.val_rev, Fin.val_rev]
    have := i.isLt
    have := j.isLt
    omega

private theorem ordered_chain_of_endpoint_cover {V : Type*} {G : SimpleGraph V}
    (D : BlockIncidence G) {l : ℕ}
    (e : SimpleGraph.pathGraph (l + 1) ≃g G.induce (actualCuts D))
    (hcover : EndpointFlowerCover D (e 0) (e (Fin.last l)))
    (hflowers : ∀ v : actualCuts D, ∃ f : G.induce (D.flower v.val) ≃g gadget (flowerMass D v.val),
      f ⟨v.val, Set.mem_insert _ _⟩ = gadgetRoot (flowerMass D v.val)) :
    ∃ p q, 1 ≤ p ∧ p ≤ q ∧ Nonempty (G ≃g chain p l q) := by
  have glue (s : SimpleGraph.pathGraph (l + 1) ≃g G.induce (actualCuts D))
      (hs : EndpointFlowerCover D (s 0) (s (Fin.last l)))
      (hle : flowerMass D (s 0).val ≤ flowerMass D (s (Fin.last l)).val) :
      ∃ p q, 1 ≤ p ∧ p ≤ q ∧ Nonempty (G ≃g chain p l q) := by
    obtain ⟨f, hf⟩ := hflowers (s 0)
    obtain ⟨g, hg⟩ := hflowers (s (Fin.last l))
    obtain ⟨i⟩ := chain_iso_of_endpoint_cover D s hs f.symm g.symm
      (congrArg Subtype.val ((f.symm_apply_eq).mpr hf.symm))
      (congrArg Subtype.val ((g.symm_apply_eq).mpr hg.symm))
    exact ⟨_, _, hs.left_mass, hle, ⟨i.symm⟩⟩
  by_cases h : flowerMass D (e 0).val ≤ flowerMass D (e (Fin.last l)).val
  · exact glue e hcover h
  · let s := (reverseCutPath (l + 1)).trans e
    have h0 : s 0 = e (Fin.last l) := rfl
    have hlast : s (Fin.last l) = e 0 := by
      change e (Fin.last l).rev = e 0
      rw [Fin.rev_last]
    apply glue s
    · rw [h0, hlast]
      refine ⟨hcover.right_mass, hcover.left_mass, hcover.right_seam, hcover.left_seam,
        hcover.disjoint.symm, ?_, ?_⟩
      · intro v
        exact (hcover.vertices v).imp_right Or.symm
      · intro v w hvw
        exact (hcover.edges hvw).imp_right Or.symm
    · rw [h0, hlast]
      exact Nat.le_of_lt (Nat.lt_of_not_ge h)

/-- A minimizer with at least three cuts and no bad core node is an ordered
chain of the same order and cut count. -/
private theorem minimizer_chain_of_no_bad {V : Type u} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) (hG : G.Connected) (hc : 3 ≤ cutCount G)
    (hmin : ∀ (W : Type u) [Finite W] (H : SimpleGraph W), H.Connected →
      Nat.card W = Nat.card V → cutCount H = cutCount G →
      connectedSetCount G ≤ connectedSetCount H)
    (hgood : ∀ x, ¬ badCoreNode D x) :
    ∃ p q, 1 ≤ p ∧ p ≤ q ∧ p + q + cutCount G = Nat.card V ∧
      cutCount (chain p (cutCount G - 1) q) = cutCount G ∧
      Nonempty (G ≃g chain p (cutCount G - 1) q) := by
  obtain ⟨_, _, _, _, hflowers, hcore⟩ := minimizer_rooted_core_dichotomy D hG hc hmin
  obtain ⟨_, e, hcover⟩ | ⟨b, hb, _⟩ := hcore
  · have glue (n : ℕ) (hn : 2 ≤ n)
        (s : SimpleGraph.pathGraph n ≃g G.induce (actualCuts D))
        (hs : EndpointFlowerCover D (s ⟨0, by omega⟩) (s ⟨n - 1, by omega⟩)) :
        ∃ p q, 1 ≤ p ∧ p ≤ q ∧ Nonempty (G ≃g chain p (n - 1) q) := by
      cases n with
      | zero => omega
      | succ l =>
        simpa only [Nat.succ_sub_one] using ordered_chain_of_endpoint_cover D s hs hflowers
    obtain ⟨p, q, hp, hpq, ⟨i⟩⟩ := glue (cutCount G) (by omega) e hcover
    have horder := (chain_parameters hp (hp.trans hpq) (cutCount G - 1)).2.1
    have hcard := Nat.card_congr i.toEquiv
    exact ⟨p, q, hp, hpq, by omega, (Score.cutCount_iso i).symm, ⟨i⟩⟩
  · exact (hgood b hb).elim

/-- Scores of the paper's ordered chains, with gadget orders `p + 1` and `q + 1`. -/
def orderedChainScores (n c : ℕ) : Set ℕ :=
  {m | ∃ p q, 1 ≤ p ∧ p ≤ q ∧ p + q + c = n ∧
    connectedSetCount (chain p (c - 1) q) = m}

/-- For a minimizer with an obstruction-free core, the global minimum is the
least score among the ordered chains of the prescribed order and cut count. -/
private theorem chain_minimum_of_no_bad {V : Type u} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) (hG : G.Connected) (hc : 3 ≤ cutCount G)
    (hmin : ∀ (W : Type u) [Finite W] (H : SimpleGraph W), H.Connected →
      Nat.card W = Nat.card V → cutCount H = cutCount G →
      connectedSetCount G ≤ connectedSetCount H)
    (hgood : ∀ x, ¬ badCoreNode D x) :
    IsLeast (orderedChainScores (Nat.card V) (cutCount G)) (connectedSetCount G) := by
  obtain ⟨p, q, hp, hpq, hn, _, ⟨e⟩⟩ := minimizer_chain_of_no_bad D hG hc hmin hgood
  refine ⟨⟨p, q, hp, hpq, hn, (connectedSetCount_iso e).symm⟩, ?_⟩
  rintro _ ⟨a, b, ha, hab, hord, rfl⟩
  let l := cutCount G - 1
  let e := SimpleGraph.Iso.comap (Equiv.ulift : ULift.{u} (ChainVertex a l b) ≃ _)
    (chain a l b)
  obtain ⟨hconn, hcard, hcuts, _⟩ := chain_parameters ha (ha.trans hab) l
  rw [← connectedSetCount_iso e]
  apply hmin _ _ (e.connected_iff.mpr hconn)
  · rw [Nat.card_congr e.toEquiv, hcard]
    dsimp [l]
    omega
  · rw [Score.cutCount_iso e, hcuts]
    dsimp [l]
    omega

/-- Once a global minimum has a core free of bad nodes, the ordered chains
achieving the least chain score are exactly the globally minimizing chains. -/
private theorem chain_minimizer_iff_of_no_bad {V W : Type u} [Finite V] [Finite W]
    {G : SimpleGraph V} (D : BlockIncidence G) (hG : G.Connected) (hc : 3 ≤ cutCount G)
    (hmin : ∀ (X : Type u) [Finite X] (K : SimpleGraph X), K.Connected →
      Nat.card X = Nat.card V → cutCount K = cutCount G →
      connectedSetCount G ≤ connectedSetCount K)
    (hgood : ∀ x, ¬ badCoreNode D x)
    {H : SimpleGraph W} {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (horder : p + q + cutCount G = Nat.card V) (e : H ≃g chain p (cutCount G - 1) q) :
    (∀ (X : Type u) [Finite X] (K : SimpleGraph X), K.Connected →
      Nat.card X = Nat.card V → cutCount K = cutCount G →
      connectedSetCount H ≤ connectedSetCount K) ↔
    IsLeast (orderedChainScores (Nat.card V) (cutCount G)) (connectedSetCount H) := by
  have hleast := chain_minimum_of_no_bad D hG hc hmin hgood
  obtain ⟨hconn, hcard, hcuts, _⟩ := chain_parameters hp (hp.trans hpq) (cutCount G - 1)
  have hn := (Nat.card_congr e.toEquiv).trans hcard
  have hcut := (Score.cutCount_iso e).trans hcuts
  constructor
  · intro hminH
    have heq := le_antisymm (hminH V G hG rfl rfl)
      (hmin W H (e.connected_iff.mpr hconn) (by omega) (by omega))
    exact heq.symm ▸ hleast
  · intro hleastH X _ K hK hk hkc
    rw [hleastH.unique hleast]
    exact hmin X K hK hk hkc

private def oneCutLeft (n : ℕ) : ℕ := if n = 5 then 2 else 1

private def oneCutRight (n : ℕ) : ℕ := n - 1 - oneCutLeft n

private theorem one_cut_chain_parameters {n : ℕ} (hn : 3 ≤ n) :
    let p := oneCutLeft n
    let q := oneCutRight n
    (chain p 0 q).Connected ∧ Nat.card (ChainVertex p 0 q) = n ∧
      cutCount (chain p 0 q) = 1 ∧
      (connectedSetCount (chain p 0 q) : ℚ) = bundleScore 1 (oneCutParts (n - 1)) := by
  dsimp only
  have hp : 1 ≤ oneCutLeft n := by unfold oneCutLeft; split <;> decide
  have hq : 1 ≤ oneCutRight n := by unfold oneCutRight oneCutLeft; split <;> omega
  obtain ⟨hconn, hcard, hcut, hscore⟩ := chain_parameters hp hq 0
  refine ⟨hconn, hcard.trans ?_, hcut, hscore.trans ?_⟩
  · unfold oneCutRight oneCutLeft
    split <;> omega
  · by_cases hs : n ≤ 5
    · rcases (show n = 3 ∨ n = 4 ∨ n = 5 by omega) with rfl | rfl | rfl <;>
        norm_num [oneCutLeft, oneCutRight, oneCutParts, bundleScore, triangular, penalty]
    · have hL : oneCutLeft n = 1 := by simp [oneCutLeft, show n ≠ 5 by omega]
      have hR : oneCutRight n = n - 1 - 1 := by simp [oneCutRight, hL]
      simp only [hL, hR, oneCutParts, ite_eq_right (show ¬ n - 1 ≤ 4 by omega)]
      rw [one_cut_two_part_score]
      norm_num [penalty, show n - 1 - 1 ≠ 2 by omega, triangular]
      ring

private theorem starGraph_of_adj_to_center {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) (r : V) (h : ∀ ⦃v w⦄, G.Adj v w → v = r ∨ w = r) :
    G = starGraph r := by
  have root_adj (v : V) (hv : v ≠ r) : G.Adj v r := by
    let : Nontrivial V := ⟨v, r, hv⟩
    obtain ⟨w, hvw⟩ := hG.preconnected.exists_adj_of_nontrivial v
    exact (h hvw).resolve_left hv ▸ hvw
  ext v w
  rw [starGraph_adj]
  refine ⟨fun e => ⟨e.ne, h e⟩, ?_⟩
  rintro ⟨hne, rfl | rfl⟩
  · exact (root_adj w hne.symm).symm
  · exact root_adj v hne

private theorem small_gadget_chain_zero_star {p q : ℕ}
    (hp : 1 ≤ p) (hp' : p ≤ 2) (hq : 1 ≤ q) (hq' : q ≤ 2) :
    chain p 0 q = starGraph (Sum.inl (gadgetRoot p)) := by
  let j := joinAt (gadgetRoot p) (gadgetRoot q)
  change j.graph (gadget p) (gadget q) = _
  apply starGraph_of_adj_to_center (chain_parameters hp hq 0).1
  intro v w h
  change ((gadget p).map j.left).Adj v w ∨ ((gadget q).map j.right).Adj v w at h
  have hj : j.left j.a = Sum.inl (gadgetRoot p) := rfl
  rcases h with h | h
  · obtain ⟨v', w', hvw, rfl, rfl⟩ := (SimpleGraph.map_adj _ _ _ _).mp h
    rw [gadget_eq_star_of_small hp hp', starGraph_adj] at hvw
    rcases hvw.2 with h | h
    · exact Or.inl ((congrArg j.left h).trans hj)
    · exact Or.inr ((congrArg j.left h).trans hj)
  · obtain ⟨v', w', hvw, rfl, rfl⟩ := (SimpleGraph.map_adj _ _ _ _).mp h
    rw [gadget_eq_star_of_small hq hq', starGraph_adj] at hvw
    have hright : j.right j.b = Sum.inl (gadgetRoot p) := j.root_eq.symm.trans hj
    rcases hvw.2 with h | h
    · exact Or.inl ((congrArg j.right h).trans hright)
    · exact Or.inr ((congrArg j.right h).trans hright)

private theorem one_cut_flower_structure {V : Type*} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) (hG : G.Connected) (hc : cutCount G = 1) :
    ∃ r : V, InTwoBags D.bag r ∧ (∀ i, D.IsLeafAt r i) ∧ D.flower r = Set.univ := by
  classical
  let := Fintype.ofFinite (actualCuts D)
  have hs : Fintype.card (actualCuts D) = 1 := by
    rw [← Nat.card_eq_fintype_card, show Nat.card (actualCuts D) = cutCount G from
      Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) (fun v => (D.cut_iff v).symm)), hc]
  obtain ⟨r, hr⟩ := Fintype.card_eq_one_iff.mp hs
  have hall (i : D.Index) : D.IsLeafAt r.val i := by
    obtain ⟨v, hv⟩ := block_contains_cut D hG r i
    refine ⟨hr v ▸ hv, ?_⟩
    rintro ⟨v, w, hne, _, _, hv, hw⟩
    exact hne (congrArg Subtype.val ((hr ⟨v, hv⟩).trans (hr ⟨w, hw⟩).symm))
  refine ⟨r, r.property, hall, Set.eq_univ_of_forall ?_⟩
  intro v
  let : Nontrivial V := ⟨by
    obtain ⟨i, j, hne, hi, hj⟩ := r.property
    let : Nontrivial (D.bag i) := Finite.one_lt_card_iff_nontrivial.mp (D.block i).card
    obtain ⟨a, b, hne⟩ := exists_pair_ne (D.bag i)
    exact ⟨a, b, fun h => hne (Subtype.ext h)⟩⟩
  obtain ⟨w, hw⟩ := hG.preconnected.exists_adj_of_nontrivial v
  obtain ⟨i, hv, _⟩ := D.cover_edge hw
  exact Set.mem_insert_of_mem _ ⟨i, hall i, hv⟩

private theorem one_cut_large_iso {V : Type*} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) (hG : G.Connected) (r : V)
    (hblocks : ∀ i, D.IsLeafAt r i) [Fintype {i // D.IsLeafAt r i}]
    {q : ℕ} (hq : 4 ≤ q) (hparts : (flowerParts D r).Perm [1, q])
    (htight : ∀ i : {i // D.IsLeafAt r i}, Nat.card (D.bag i.val) = 2 ∨
      Nonempty (cycleGraph (Nat.card (D.bag i.val)) ≃g G.induce (D.bag i.val))) :
    Nonempty (G ≃g chain 1 0 q) := by
  classical
  let I := {i // D.IsLeafAt r i}
  obtain ⟨i, _, hi⟩ := List.mem_map.mp (hparts.mem_iff.mpr (by simp : 1 ∈ [1, q]))
  obtain ⟨j, _, hj⟩ := List.mem_map.mp (hparts.mem_iff.mpr (by simp : q ∈ [1, q]))
  change Nat.card (D.bag i.val) - 1 = 1 at hi
  change Nat.card (D.bag j.val) - 1 = q at hj
  have hic : Nat.card (D.bag i.val) = 2 := by omega
  have hjc : Nat.card (D.bag j.val) = q + 1 := by omega
  have hij : i ≠ j := fun h => by rw [h] at hi; omega
  have hlen : Nat.card I = 2 := by
    rw [Nat.card_eq_fintype_card]
    simpa [flowerParts] using hparts.length_eq
  have only (k : I) : k = i ∨ k = j := by
    obtain ⟨b, _, hb⟩ := (Nat.card_eq_two_iff' i).mp hlen
    by_cases hk : k = i
    · exact Or.inl hk
    · exact Or.inr ((hb k hk).trans (hb j hij.symm).symm)
  let B := D.bag i.val
  let C := D.bag j.val
  let a : B := ⟨r, i.property.1⟩
  let b : C := ⟨r, j.property.1⟩
  have hC := (htight j).resolve_left (by omega)
  rw [hjc] at hC
  obtain ⟨eC, heC⟩ := cycle_iso_gadget_at_root b (by omega : 3 ≤ q) hC
  have hB : G.induce B = starGraph a := by
    apply starGraph_of_adj_to_center (D.block i.val).connected a
    intro x y hxy
    by_contra hn
    obtain ⟨_, _, only⟩ := (Nat.card_eq_two_iff' a).mp hic
    exact hxy.ne ((only x (fun h => hn (Or.inl h))).trans
      (only y (fun h => hn (Or.inr h))).symm)
  have hE : Nat.card (GadgetVertex 1) = 2 := gadgetPath_card 1 0
  obtain ⟨e⟩ := Finite.card_eq.mp (hic.trans hE.symm)
  let f := e.trans (Equiv.swap (e a) (gadgetRoot 1))
  have hf : f a = gadgetRoot 1 := by simp [f]
  let eB : G.induce B ≃g gadget 1 :=
    { toEquiv := f
      map_rel_iff' := by
        intro x y
        change (gadget 1).Adj (f x) (f y) ↔ (G.induce B).Adj x y
        rw [gadget_eq_star_of_small (by decide) (by decide), hB, ← hf]
        simp only [starGraph_adj, f.injective.eq_iff, ne_eq] }
  let F := eB.symm.toEquiv.toEmbedding.trans (Function.Embedding.subtype B)
  let H := eC.symm.toEquiv.toEmbedding.trans (Function.Embedding.subtype C)
  have hF : F (gadgetRoot 1) = r := by
    change (eB.symm (gadgetRoot 1)).val = r
    rw [show eB.symm (gadgetRoot 1) = a from eB.symm_apply_eq.mpr hf.symm]
  have hH : H (gadgetRoot q) = r := by
    change (eC.symm (gadgetRoot q)).val = r
    rw [show eC.symm (gadgetRoot q) = b from eC.symm_apply_eq.mpr heC.symm]
  have in_bag {v w : V} (hvw : G.Adj v w) :
      (v ∈ B ∧ w ∈ B) ∨ (v ∈ C ∧ w ∈ C) := by
    obtain ⟨k, hv, hw⟩ := D.cover_edge hvw
    change (v ∈ D.bag i.val ∧ w ∈ D.bag i.val) ∨
      (v ∈ D.bag j.val ∧ w ∈ D.bag j.val)
    rcases only ⟨k, hblocks k⟩ with hk | hk
    · have he : k = i.val := congrArg Subtype.val hk
      exact Or.inl ⟨he ▸ hv, he ▸ hw⟩
    · have he : k = j.val := congrArg Subtype.val hk
      exact Or.inr ⟨he ▸ hv, he ▸ hw⟩
  have hcover (v : V) : v ∈ Set.range F ∪ Set.range H := by
    let : Nontrivial (GadgetVertex 1) := gadgetPath_nontrivial (by decide : 1 ≤ 1) 0
    let : Nontrivial V := F.injective.nontrivial
    obtain ⟨w, hw⟩ := hG.preconnected.exists_adj_of_nontrivial v
    rcases in_bag hw with ⟨hv, _⟩ | ⟨hv, _⟩
    · exact Or.inl ⟨eB ⟨v, hv⟩, congrArg Subtype.val (eB.symm_apply_apply _)⟩
    · exact Or.inr ⟨eC ⟨v, hv⟩, congrArg Subtype.val (eC.symm_apply_apply _)⟩
  have hseam (x : GadgetVertex 1) (y : GadgetVertex q) (hxy : F x = H y) :
      x = gadgetRoot 1 ∧ y = gadgetRoot q := by
    have hv : F x = r := by
      by_contra hn
      have he := D.eq_index_of_mem_pair hn (eB.symm x).property i.property.1
        (hxy.symm ▸ (eC.symm y).property) j.property.1
      exact hij (Subtype.ext he)
    exact ⟨F.injective (hv.trans hF.symm), H.injective (hxy.symm.trans (hv.trans hH.symm))⟩
  have hedges : G = (gadget 1).map F ⊔ (gadget q).map H := by
    ext v w
    simp only [SimpleGraph.sup_adj, SimpleGraph.map_adj]
    constructor
    · intro h
      rcases in_bag h with ⟨hv, hw⟩ | ⟨hv, hw⟩
      · exact Or.inl ⟨eB ⟨v, hv⟩, eB ⟨w, hw⟩, eB.map_rel_iff.mpr h,
          congrArg Subtype.val (eB.symm_apply_apply _),
          congrArg Subtype.val (eB.symm_apply_apply _)⟩
      · exact Or.inr ⟨eC ⟨v, hv⟩, eC ⟨w, hw⟩, eC.map_rel_iff.mpr h,
          congrArg Subtype.val (eC.symm_apply_apply _),
          congrArg Subtype.val (eC.symm_apply_apply _)⟩
    · rintro (⟨x, y, h, rfl, rfl⟩ | ⟨x, y, h, rfl, rfl⟩)
      · exact eB.symm.map_rel_iff.mpr h
      · exact eC.symm.map_rel_iff.mpr h
  obtain ⟨eG⟩ := joinAt_iso_of_cover _ _ F H (hF.trans hH.symm) hseam hcover hedges
  exact ⟨eG.symm⟩

/-- Section 4, one cut. The minimum is attained exactly by the indicated chain. -/
private theorem one_cut_minimum {V : Type u} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (hn : 3 ≤ Nat.card V) (hc : cutCount G = 1) :
    let n := Nat.card V
    bundleScore 1 (oneCutParts (n - 1)) ≤ (connectedSetCount G : ℚ) ∧
      ((connectedSetCount G : ℚ) = bundleScore 1 (oneCutParts (n - 1)) ↔
        Nonempty (G ≃g chain (oneCutLeft n) 0 (oneCutRight n))) := by
  classical
  dsimp only
  let n := Nat.card V
  obtain ⟨D⟩ := BlockIncidence.exists_blockIncidence hG (by omega : 2 ≤ Nat.card V)
  obtain ⟨r, hr, hblocks, hF⟩ := one_cut_flower_structure D hG hc
  let : Finite D.Index := D.finiteIndex
  let I := {i // D.IsLeafAt r i}
  let := Fintype.ofFinite I
  let P := flowerParts D r
  let eF : G.induce (D.flower r) ≃g G := hF.symm ▸ G.induceUnivIso
  have ⟨hmass, hparts⟩ := flowerParts_spec D hr
  rw [Nat.card_congr eF.toEquiv] at hmass
  have hlen : 2 ≤ P.length := by
    change 2 ≤ (flowerParts D r).length
    simp only [flowerParts, List.length_map, Finset.length_toList, Finset.card_univ]
    obtain ⟨i, j, hij, _, _⟩ := hr
    exact Fintype.one_lt_card_iff.mpr ⟨⟨i, hblocks i⟩, ⟨j, hblocks j⟩,
      fun h => hij (congrArg Subtype.val h)⟩
  have hnorm := one_cut_bundle_normalization P hparts hlen
  change P.sum = n - 1 at hmass
  rw [hmass] at hnorm
  have hb := induced_flower_bundle D hr (by norm_num : (0 : ℚ) < 1)
  dsimp only at hb
  have hscore : flowerScore D r 1 = (connectedSetCount G : ℚ) := by
    rw [← connectedSetCount_iso eF, connectedSetCount_split _ ⟨r, Set.mem_insert _ _⟩]
    push_cast
    simp [flowerScore, add_comm]
  rw [hscore] at hb
  refine ⟨hnorm.1.trans hb.1, ?_⟩
  constructor
  · intro he
    have htight := le_antisymm (he.le.trans hnorm.1) hb.1
    have hP := hnorm.2.mp (htight.symm.trans he)
    by_cases hs : n ≤ 5
    · have hP' : P.Perm (List.replicate (n - 1) 1) := by
        simpa [oneCutParts, show n - 1 ≤ 4 by omega] using hP
      have hcards (i : I) : Nat.card (D.bag i.val) = 2 := by
        have hmem : Nat.card (D.bag i.val) - 1 ∈ P :=
          List.mem_map.mpr ⟨i, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩
        have := List.eq_of_mem_replicate (hP'.mem_iff.mp hmem)
        omega
      have hg : G = starGraph r := by
        apply starGraph_of_adj_to_center hG r
        intro v w hvw
        obtain ⟨i, hv, hw⟩ := D.cover_edge hvw
        by_contra h
        have hrv : r ≠ v := fun he => h (Or.inl he.symm)
        have he := two_vertex_bag_eq_pair D (hcards ⟨i, hblocks i⟩) (hblocks i).1 hv hrv
        rw [he] at hw
        exact (Set.mem_insert_iff.mp hw).elim (fun hw => h (Or.inr hw))
          (fun hw => hvw.ne (Set.mem_singleton_iff.mp hw).symm)
      have hp : 1 ≤ oneCutLeft n ∧ oneCutLeft n ≤ 2 := by unfold oneCutLeft; split <;> decide
      have hq : 1 ≤ oneCutRight n ∧ oneCutRight n ≤ 2 := by
        unfold oneCutRight oneCutLeft
        split <;> omega
      have hstar := small_gadget_chain_zero_star hp.1 hp.2 hq.1 hq.2
      have hcard := (one_cut_chain_parameters hn).2.1
      obtain ⟨e⟩ := Finite.card_eq.mp hcard.symm
      let a : ChainVertex (oneCutLeft n) 0 (oneCutRight n) := Sum.inl (gadgetRoot (oneCutLeft n))
      let f := e.trans (Equiv.swap (e r) a)
      have hf : f r = a := by simp [f]
      refine ⟨{ toEquiv := f, map_rel_iff' := ?_ }⟩
      intro v w
      change (chain (oneCutLeft n) 0 (oneCutRight n)).Adj (f v) (f w) ↔ G.Adj v w
      rw [hg, hstar, ← show f r = Sum.inl (gadgetRoot (oneCutLeft n)) from hf]
      simp only [starGraph_adj, f.injective.eq_iff, ne_eq]
    · have hL : oneCutLeft n = 1 := by simp [oneCutLeft, show n ≠ 5 by omega]
      have hR : oneCutRight n = n - 1 - 1 := by simp [oneCutRight, hL]
      rw [hL, hR]
      exact one_cut_large_iso D hG r hblocks (by omega)
        (by simpa [oneCutParts, show ¬ n - 1 ≤ 4 by omega] using hP) (hb.2.2 htight)
  · rintro ⟨e⟩
    rw [connectedSetCount_iso e]
    exact (one_cut_chain_parameters hn).2.2.2

private def oneCutMinimumScore (n : ℕ) : ℕ :=
  if n = 3 then 6 else if n = 4 then 11 else if n = 5 then 20 else 3 * (n - 1).choose 2 + 3

private theorem one_cut_minimum_score {n : ℕ} (hn : 3 ≤ n) :
    bundleScore 1 (oneCutParts (n - 1)) = (oneCutMinimumScore n : ℚ) := by
  by_cases hs : n ≤ 5
  · rcases (show n = 3 ∨ n = 4 ∨ n = 5 by omega) with rfl | rfl | rfl <;>
      norm_num [oneCutMinimumScore, oneCutParts, bundleScore, triangular]
  · simp only [oneCutMinimumScore, ite_eq_right (show n ≠ 3 by omega),
      ite_eq_right (show n ≠ 4 by omega), ite_eq_right (show n ≠ 5 by omega),
      oneCutParts, ite_eq_right (show ¬ n - 1 ≤ 4 by omega)]
    rw [one_cut_two_part_score]
    push_cast [Nat.cast_choose_two, Nat.cast_sub (show 1 ≤ n - 1 by omega)]
    unfold triangular
    ring

/-- The one-cut minimum and all equality cases, using the paper's chain parameters. -/
private theorem one_cut_classification {V : Type u} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (hn : 3 ≤ Nat.card V) (hc : cutCount G = 1) :
    let n := Nat.card V
    oneCutMinimumScore n ≤ connectedSetCount G ∧
      (connectedSetCount G = oneCutMinimumScore n ↔
        Nonempty (G ≃g chain (oneCutLeft n) 0 (oneCutRight n))) := by
  have h := one_cut_minimum hG hn hc
  dsimp only at h ⊢
  rw [one_cut_minimum_score hn] at h
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

private theorem two_cut_chain_score {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (connectedSetCount (chain p 1 q) : ℚ) =
      3 + 3 * (triangular p + triangular q) + triangular p * triangular q -
        penalty p - penalty q := by
  have h := (chain_parameters hp hq 1).2.2.2
  norm_num at h
  exact h

private theorem two_cut_chain_step {p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q)
    (hm : 5 ≤ p + q) :
    connectedSetCount (chain (p - 1) 1 (q + 1)) < connectedSetCount (chain p 1 q) := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  have hq' : (3 : ℚ) ≤ q := by exact_mod_cast (show 3 ≤ q by omega)
  apply (Nat.cast_lt (α := ℚ)).mp
  rw [two_cut_chain_score (by omega) (by omega), two_cut_chain_score (by omega) (by omega)]
  apply sub_pos.mp
  have hdiff :
      (3 + 3 * (triangular (p : ℚ) + triangular (q : ℚ)) +
        triangular (p : ℚ) * triangular (q : ℚ) - penalty p - penalty q) -
      (3 + 3 * (triangular ((p - 1 : ℕ) : ℚ) + triangular ((q + 1 : ℕ) : ℚ)) +
        triangular ((p - 1 : ℕ) : ℚ) * triangular ((q + 1 : ℕ) : ℚ) -
        penalty (p - 1) - penalty (q + 1)) =
      ((q : ℚ) - p + 1) * ((p : ℚ) * (q + 1) / 2 - 3) -
        penalty p + penalty (p - 1) := by
    simp only [penalty, ite_eq_right (show q ≠ 2 by omega),
      ite_eq_right (show q + 1 ≠ 2 by omega), sub_zero,
      Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_one, Nat.cast_add, triangular]
    ring
  rw [hdiff]
  have hprod : (2 : ℚ) ≤ ((q : ℚ) - p + 1) * ((p : ℚ) * (q + 1) / 2 - 3) := by
    by_cases hp2 : p = 2
    · subst p
      norm_num
      have h := mul_le_mul (show (2 : ℚ) ≤ (q : ℚ) - 2 + 1 by linarith)
        (show (1 : ℚ) ≤ 2 * ((q : ℚ) + 1) / 2 - 3 by linarith) (by norm_num) (by linarith)
      linarith only [h]
    · have hp3 : (3 : ℚ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
      have h := mul_le_mul hp3 (show (4 : ℚ) ≤ (q : ℚ) + 1 by linarith)
        (by norm_num) (by linarith)
      have h' := mul_le_mul (show (1 : ℚ) ≤ (q : ℚ) - p + 1 by linarith)
        (show (3 : ℚ) ≤ (p : ℚ) * (q + 1) / 2 - 3 by linarith) (by norm_num) (by linarith)
      linarith only [h']
  linarith only [hprod, (penalty_bounds p).2, (penalty_bounds (p - 1)).1]

private theorem two_cut_chain_tadpole {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (hm : 5 ≤ p + q) :
    connectedSetCount (chain 1 1 (p + q - 1)) ≤ connectedSetCount (chain p 1 q) ∧
      (1 < p → connectedSetCount (chain 1 1 (p + q - 1)) < connectedSetCount (chain p 1 q)) := by
  induction p generalizing q with
  | zero => omega
  | succ p ih =>
    by_cases h : p = 0
    · subst p
      rw [show 0 + 1 + q - 1 = q by omega]
      simp
    · have hle := (ih (q := q + 1) (by omega) (by omega) (by omega)).1
      have he : p + (q + 1) - 1 = p + 1 + q - 1 := by omega
      rw [he] at hle
      have hs := two_cut_chain_step (p := p + 1) (q := q) (by omega) hpq hm
      rw [Nat.add_sub_cancel] at hs
      exact ⟨(hle.trans_lt hs).le, fun _ => hle.trans_lt hs⟩

/-- The unique ordered chain minimum for two cuts, including orders four through six. -/
private theorem two_cut_ordered_chain_minimum {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q) :
    let n := p + q + 1
    let a := oneCutLeft n
    let b := oneCutRight n
    connectedSetCount (chain a 1 b) ≤ connectedSetCount (chain p 1 q) ∧
      (connectedSetCount (chain p 1 q) = connectedSetCount (chain a 1 b) ↔ p = a ∧ q = b) := by
  dsimp only
  by_cases hm : 5 ≤ p + q
  · have ha : oneCutLeft (p + q + 1) = 1 := by
      simp [oneCutLeft, show p + q + 1 ≠ 5 by omega]
    have hb : oneCutRight (p + q + 1) = p + q - 1 := by simp [oneCutRight, ha]
    rw [ha, hb]
    have h := two_cut_chain_tadpole hp hpq hm
    refine ⟨h.1, ⟨fun he => ?_, fun ⟨he, he'⟩ => ?_⟩⟩
    · have hpa : p = 1 := by
        by_contra hn
        exact (h.2 (by omega)).ne' he
      exact ⟨hpa, by omega⟩
    · have hmass : p + q - 1 = q := by omega
      rw [hmass, he]
  · have hs : (p = 1 ∧ q = 1) ∨ (p = 1 ∧ q = 2) ∨ (p = 1 ∧ q = 3) ∨
        (p = 2 ∧ q = 2) := by omega
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [show oneCutLeft (1 + 1 + 1) = 1 by decide,
        show oneCutRight (1 + 1 + 1) = 1 by decide]
      simp
    · rw [show oneCutLeft (1 + 2 + 1) = 1 by decide,
        show oneCutRight (1 + 2 + 1) = 2 by decide]
      simp
    · rw [show oneCutLeft (1 + 3 + 1) = 2 by decide,
        show oneCutRight (1 + 3 + 1) = 2 by decide]
      have h₁ := two_cut_chain_score (by decide : 1 ≤ 1) (by decide : 1 ≤ 3)
      have h₂ := two_cut_chain_score (by decide : 1 ≤ 2) (by decide : 1 ≤ 2)
      have h : connectedSetCount (chain 2 1 2) < connectedSetCount (chain 1 1 3) := by
        apply (Nat.cast_lt (α := ℚ)).mp
        rw [h₁, h₂]
        norm_num [triangular, penalty]
      exact ⟨h.le, iff_of_false h.ne' (by decide)⟩
    · rw [show oneCutLeft (2 + 2 + 1) = 2 by decide,
        show oneCutRight (2 + 2 + 1) = 2 by decide]
      simp

/-- The two-mark expansion with the root-avoiding and rooted counts of each flower. -/
private def twoFlowerScore (A A₁ A₂ A₁₂ s₁ h₁ s₂ h₂ : ℚ) : ℚ :=
  s₁ + s₂ + A + (h₁ - 1) * A₁ + (h₂ - 1) * A₂ + (h₁ - 1) * (h₂ - 1) * A₁₂

/-- At two marked cuts the flowers can be normalized in succession. The
two conditional equality tests use their actual coefficients. -/
private theorem two_cut_normalize_flowers {V : Type*} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) {u v : V} (hu : InTwoBags D.bag u) (hv : InTwoBags D.bag v)
    (hLu : ∃ i, D.IsLeafAt u i) (hLv : ∃ i, D.IsLeafAt v i)
    {A A₁ A₂ A₁₂ : ℚ} (hA₁ : 2 ≤ A₁) (hA₂ : 2 ≤ A₂) (hA₁₂ : 1 ≤ A₁₂)
    (hHv : 2 ≤ rootedCount (G.induce (D.flower v)) ⟨v, Set.mem_insert _ _⟩) :
    let p := flowerMass D u
    let q := flowerMass D v
    let U := (⟨u, Set.mem_insert _ _⟩ : D.flower u)
    let V' := (⟨v, Set.mem_insert _ _⟩ : D.flower v)
    let s₁ : ℚ := connectedSetsCard (G.induce (D.flower u)) (fun S => U ∉ S)
    let h₁ : ℚ := rootedCount (G.induce (D.flower u)) U
    let s₂ : ℚ := connectedSetsCard (G.induce (D.flower v)) (fun S => V' ∉ S)
    let h₂ : ℚ := rootedCount (G.induce (D.flower v)) V'
    let R₁ := A₁ + (h₂ - 1) * A₁₂
    let R₂ := A₂ + (armRooted 0 p - 1) * A₁₂
    let target := twoFlowerScore A A₁ A₂ A₁₂
      (armAvoiding 0 p) (armRooted 0 p) (armAvoiding 0 q) (armRooted 0 q)
    let original := twoFlowerScore A A₁ A₂ A₁₂ s₁ h₁ s₂ h₂
    target ≤ original ∧ (original = target ↔
      flowerScore D u R₁ = armAvoiding 0 p + R₁ * armRooted 0 p ∧
      flowerScore D v R₂ = armAvoiding 0 q + R₂ * armRooted 0 q) := by
  classical
  dsimp only
  let : Finite D.Index := D.finiteIndex
  let := Fintype.ofFinite {i // D.IsLeafAt u i}
  let := Fintype.ofFinite {i // D.IsLeafAt v i}
  let p := flowerMass D u
  let q := flowerMass D v
  let U : D.flower u := ⟨u, Set.mem_insert _ _⟩
  let V' : D.flower v := ⟨v, Set.mem_insert _ _⟩
  let h₂ : ℚ := rootedCount (G.induce (D.flower v)) V'
  let R₁ := A₁ + (h₂ - 1) * A₁₂
  let R₂ := A₂ + (armRooted 0 p - 1) * A₁₂
  have hp : (1 : ℚ) ≤ p := by
    obtain ⟨i, hi⟩ := hLu
    exact_mod_cast flowerMass_pos_of_leaf D hi
  have hv' : (2 : ℚ) ≤ h₂ := by
    change (2 : ℚ) ≤ (rootedCount (G.induce (D.flower v)) V' : ℚ)
    exact_mod_cast hHv
  have hR₁ : 3 ≤ R₁ := by
    have h := mul_le_mul (show (1 : ℚ) ≤ h₂ - 1 by linarith) hA₁₂
      (by norm_num) (by linarith)
    dsimp [R₁]
    linarith only [h, hA₁]
  have hR₂ : 3 ≤ R₂ := by
    have hT : 1 ≤ triangular (p : ℚ) := hp.trans (mass_le_triangular p)
    have h := mul_le_mul hT hA₁₂ (by norm_num) (by linarith)
    simp only [R₂, armRooted, Nat.cast_zero, zero_add, add_sub_cancel_left]
    linarith only [h, hA₂]
  have hL := (induced_flower_score D hu hLu hR₁).1
  have hR := (induced_flower_score D hv hLv hR₂).1
  change armAvoiding 0 p + R₁ * armRooted 0 p ≤ flowerScore D u R₁ at hL
  change armAvoiding 0 q + R₂ * armRooted 0 q ≤ flowerScore D v R₂ at hR
  have hdiff :
      twoFlowerScore A A₁ A₂ A₁₂
          (connectedSetsCard (G.induce (D.flower u)) (fun S => U ∉ S))
          (rootedCount (G.induce (D.flower u)) U)
          (connectedSetsCard (G.induce (D.flower v)) (fun S => V' ∉ S)) h₂ -
        twoFlowerScore A A₁ A₂ A₁₂
          (armAvoiding 0 p) (armRooted 0 p) (armAvoiding 0 q) (armRooted 0 q) =
        (flowerScore D u R₁ - (armAvoiding 0 p + R₁ * armRooted 0 p)) +
        (flowerScore D v R₂ - (armAvoiding 0 q + R₂ * armRooted 0 q)) := by
    simp only [twoFlowerScore, flowerScore, U, V', R₁, R₂, h₂]
    ring
  refine ⟨sub_nonneg.mp ?_, ?_⟩
  · rw [hdiff]
    exact add_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr hR)
  · change _ = _ ↔
      flowerScore D u R₁ = armAvoiding 0 p + R₁ * armRooted 0 p ∧
      flowerScore D v R₂ = armAvoiding 0 q + R₂ * armRooted 0 q
    rw [← sub_eq_zero, hdiff]
    constructor
    · intro he
      have h₁ := (le_add_of_nonneg_right (a := flowerScore D u R₁ -
        (armAvoiding 0 p + R₁ * armRooted 0 p)) (sub_nonneg.mpr hR)).trans_eq he
      have h₂ := (le_add_of_nonneg_left (a := flowerScore D v R₂ -
        (armAvoiding 0 q + R₂ * armRooted 0 q)) (sub_nonneg.mpr hL)).trans_eq he
      exact ⟨le_antisymm (sub_nonpos.mp h₁) hL, le_antisymm (sub_nonpos.mp h₂) hR⟩
    · rintro ⟨h₁, h₂⟩
      rw [h₁, h₂, sub_self, sub_self, add_zero]

private theorem two_cut_bridge_gadget_score {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    twoFlowerScore 3 2 2 1 (armAvoiding 0 p) (armRooted 0 p) (armAvoiding 0 q) (armRooted 0 q) =
      (connectedSetCount (chain p 1 q) : ℚ) := by
  rw [two_cut_chain_score hp hq]
  simp only [twoFlowerScore, armAvoiding, armRooted, Nat.cast_zero, zero_add]
  unfold triangular
  ring

/-- Moving the noncut vertices of a larger central block into the smaller
end gadget strictly improves the normalized two-flower lower bound. -/
private theorem two_cut_large_block_comparison {p q t : ℕ}
    (hp : 1 ≤ p) (hpq : p ≤ q) (ht : 1 ≤ t) {A A₁ A₂ A₁₂ : ℚ}
    (hA : 1 + 2 * triangular ((t : ℚ) + 1) ≤ A)
    (hA₁ : 1 + triangular ((t : ℚ) + 1) ≤ A₁)
    (hA₂ : 1 + triangular ((t : ℚ) + 1) ≤ A₂)
    (hA₁₂ : (twoMarkBound (1 + t) : ℚ) ≤ A₁₂) :
    (connectedSetCount (chain (p + t) 1 q) : ℚ) <
      twoFlowerScore A A₁ A₂ A₁₂
        (armAvoiding 0 p) (armRooted 0 p) (armAvoiding 0 q) (armRooted 0 q) := by
  let R := armRooted 0 q
  let Q : ℚ := twoMarkBound (1 + t)
  have hp' : (1 : ℚ) ≤ p := by exact_mod_cast hp
  have hq' : (1 : ℚ) ≤ q := by exact_mod_cast hp.trans hpq
  have hTq := mass_le_triangular q
  have hR : 2 ≤ R := by
    simp only [R, armRooted, Nat.cast_zero, zero_add]
    linarith only [hq', hTq]
  have hTpq : triangular (p : ℚ) ≤ triangular (q : ℚ) := by
    have h : (p : ℚ) ≤ q := by exact_mod_cast hpq
    unfold triangular
    nlinarith only [mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ (q : ℚ) + p + 1 by linarith)]
  have hQ : ([(0, p)] : List Arm).length + (t : ℚ) ≤ Q := by
    have h := (Nat.cast_le (α := ℚ)).mpr (le_twoMarkBound (1 + t))
    push_cast at h ⊢
    exact h
  have hh := block_comparison (t := t) (R := R) (Q := Q) [(0, p)]
    (by simp) (by simp; omega) hQ hR (by
      intro a ha
      simp only [List.mem_singleton] at ha
      subst a
      refine ⟨hp, ?_⟩
      simp only [R, armRooted, Nat.cast_zero, zero_add, add_sub_cancel_left]
      exact hTpq)
  have hscore :
      blockReplacement 1 t R [(0, p)] + armAvoiding 0 q =
        (connectedSetCount (chain (p + t) 1 q) : ℚ) := by
    rw [two_cut_chain_score (by omega) (hp.trans hpq)]
    simp only [blockReplacement, totalMass, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Nat.add_zero, Nat.add_comm t p, R]
    norm_num [total, armLength, armMass, armRooted, armAvoiding, triangular]
    ring
  have hbound :
      blockLower 1 t R Q [(0, p)] + armAvoiding 0 q ≤
        twoFlowerScore A A₁ A₂ A₁₂
          (armAvoiding 0 p) (armRooted 0 p) (armAvoiding 0 q) (armRooted 0 q) := by
    let x := triangular (p : ℚ)
    let y := triangular (q : ℚ)
    have hx : 0 ≤ x := by linarith only [hp', mass_le_triangular p]
    have hy : 0 ≤ y := by linarith only [hq', hTq]
    have h₁ := mul_le_mul_of_nonneg_left hA₁ hx
    have h₂ := mul_le_mul_of_nonneg_left hA₂ hy
    have h₁₂ := mul_le_mul_of_nonneg_left hA₁₂ (mul_nonneg hx hy)
    norm_num [blockLower, total, pairs, higher, subsets, R, armRooted, twoFlowerScore,
      armExcess, armTriangle, armMass, armLength, Q] at ⊢
    dsimp [x, y] at h₁ h₂ h₁₂
    nlinarith only [hA, h₁, h₂, h₁₂]
  rw [← hscore]
  exact (add_lt_add_of_lt_of_le hh le_rfl).trans_le hbound

/-- The exact score of successive one-point attachments at the two marks. -/
private theorem two_cut_gluing_count
    {B F K X Y : Type*} [Finite B] [Finite F] [Finite K] [Finite X] [Finite Y]
    (H : SimpleGraph B) (L : SimpleGraph F) (R : SimpleGraph K)
    (p : OnePoint B F X) (q : OnePoint X K Y) (v : B) (hv : q.a = p.left v) :
    (connectedSetCount (q.graph (p.graph H L) R) : ℚ) =
      twoFlowerScore (connectedSetCount H) (rootedCount H p.a) (rootedCount H v)
        (connectedSetsCard H (fun S => v ∈ S ∧ p.a ∈ S))
        (connectedSetsCard L (fun S => p.b ∉ S)) (rootedCount L p.b)
        (connectedSetsCard R (fun S => q.b ∉ S)) (rootedCount R q.b) := by
  have hsplit := connectedSetsCard_partition H (fun S => v ∈ S) (fun S => p.a ∈ S)
  change rootedCount H v = _ at hsplit
  have hroot := p.rootedCount_left H L v
  have hfirst := p.connectedSetCount_attach H L
  have hsecond := q.connectedSetCount_attach (p.graph H L) R
  rw [hv, hroot, hfirst] at hsecond
  have hl : 1 ≤ rootedCount L p.b := rootedCount_pos L p.b
  have hr : 1 ≤ rootedCount R q.b := rootedCount_pos R q.b
  have he := congrArg (fun n : ℕ => (n : ℚ)) hsecond
  have hs := congrArg (fun n : ℕ => (n : ℚ)) hsplit
  push_cast [Nat.cast_sub hl, Nat.cast_sub hr] at he
  push_cast at hs
  rw [he, twoFlowerScore, hs]
  ring

/-- With a pendant edge opposite a three-vertex flower mass, the tied
flower value gives 30. The balanced chain of the same order has score 28. -/
private theorem two_cut_order_six_flower_tie {V : Type*} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) {r : V} (hr : InTwoBags D.bag r)
    (hleaf : ∃ i, D.IsLeafAt r i) (hm : flowerMass D r = 3) :
    (28 : ℚ) = connectedSetCount (chain 2 1 2) ∧
      (30 : ℚ) = connectedSetCount (chain 1 1 3) ∧ 30 ≤ 3 + flowerScore D r 3 ∧
      (3 + flowerScore D r 3 = 30 ↔ flowerScore D r 3 = 27) := by
  classical
  let : Finite D.Index := D.finiteIndex
  let := Fintype.ofFinite {i // D.IsLeafAt r i}
  have h := (induced_flower_score D hr hleaf (by norm_num : (3 : ℚ) ≤ 3)).1
  change armAvoiding 0 (flowerMass D r) + 3 * armRooted 0 (flowerMass D r) ≤
    flowerScore D r 3 at h
  rw [hm] at h
  norm_num [armAvoiding, armRooted, penalty, triangular] at h
  have hbalanced := two_cut_chain_score (by decide : 1 ≤ 2) (by decide : 1 ≤ 2)
  have hcycle := two_cut_chain_score (by decide : 1 ≤ 1) (by decide : 1 ≤ 3)
  norm_num [triangular, penalty] at hbalanced hcycle
  exact ⟨hbalanced.symm, hcycle.symm, by linarith only [h],
    ⟨fun he => by linarith only [he], fun he => by linarith only [he]⟩⟩

/-- The incidence core of a graph with two cuts has just one inner block.
Each cut has a leaf block, and the flowers can be ordered by mass. -/
private theorem two_cut_core {V : Type*} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) (hc : cutCount G = 2) :
    ∃ (a b : actualCuts D) (i : D.Index), a.val ≠ b.val ∧
      (∀ v : actualCuts D, v = a ∨ v = b) ∧
      a.val ∈ D.bag i ∧ b.val ∈ D.bag i ∧
      (∀ j, D.IsInnerBlock j ↔ j = i) ∧
      (∃ j, D.IsLeafAt a.val j) ∧ (∃ j, D.IsLeafAt b.val j) ∧
      flowerMass D a.val ≤ flowerMass D b.val := by
  let e : actualCuts D ≃ {v : V // Score.IsCut G v} :=
    Equiv.subtypeEquivRight fun v => (D.cut_iff v).symm
  have hcard : Nat.card (actualCuts D) = 2 := (Nat.card_congr e).trans hc
  obtain ⟨a, b, hab, hall⟩ := Nat.card_eq_two_iff.mp hcard
  have cuts (v : actualCuts D) : v = a ∨ v = b := by
    have hv : v ∈ ({a, b} : Set (actualCuts D)) := hall.symm ▸ Set.mem_univ v
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hv
  have both (j : D.Index) (hj : D.IsInnerBlock j) : a.val ∈ D.bag j ∧ b.val ∈ D.bag j := by
    obtain ⟨v, w, hvw, hv, hw, hvc, hwc⟩ := hj
    rcases cuts ⟨v, hvc⟩ with h | h <;> rcases cuts ⟨w, hwc⟩ with h' | h'
    · exact (hvw ((congrArg Subtype.val h).trans (congrArg Subtype.val h').symm)).elim
    · exact ⟨congrArg Subtype.val h ▸ hv, congrArg Subtype.val h' ▸ hw⟩
    · exact ⟨congrArg Subtype.val h' ▸ hw, congrArg Subtype.val h ▸ hv⟩
    · exact (hvw ((congrArg Subtype.val h).trans (congrArg Subtype.val h').symm)).elim
  obtain ⟨i, _, hi⟩ := (core_flowers D a.property hc.ge).1 a.val a.property
  obtain ⟨ha, hb⟩ := both i hi
  have hne : a.val ≠ b.val := fun h => hab (Subtype.ext h)
  have unique (j : D.Index) : D.IsInnerBlock j ↔ j = i :=
    ⟨fun hj => D.eq_index_of_mem_pair hne (both j hj).1 (both j hj).2 ha hb,
      fun h => h.symm ▸ hi⟩
  have leaf (v : actualCuts D) : ∃ j, D.IsLeafAt v.val j := by
    obtain ⟨j, k, hjk, hvj, hvk⟩ := v.property
    by_cases hj : D.IsInnerBlock j
    · exact ⟨k, hvk, fun hk => hjk (((unique j).mp hj).trans ((unique k).mp hk).symm)⟩
    · exact ⟨j, hvj, hj⟩
  by_cases hle : flowerMass D a.val ≤ flowerMass D b.val
  · exact ⟨a, b, i, hne, cuts, ha, hb, unique, leaf a, leaf b, hle⟩
  · exact ⟨b, a, i, hne.symm, fun v => (cuts v).symm, hb, ha, unique, leaf b, leaf a,
      Nat.le_of_lt (Nat.lt_of_not_ge hle)⟩

/-- The unique inner block and the two endpoint flowers give the exact
order and connected-set count by two one-point gluings. -/
private theorem two_cut_decomposition {V : Type*} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) (hG : G.Connected) {a b : actualCuts D} {i : D.Index}
    (hab : a.val ≠ b.val) (hcuts : ∀ v : actualCuts D, v = a ∨ v = b)
    (ha : a.val ∈ D.bag i) (hb : b.val ∈ D.bag i)
    (hinner : ∀ j, D.IsInnerBlock j ↔ j = i)
    (hla : ∃ j, D.IsLeafAt a.val j) (hlb : ∃ j, D.IsLeafAt b.val j) :
    let B := D.bag i
    let L := D.flower a.val
    let R := D.flower b.val
    let x : B := ⟨a.val, ha⟩
    let y : B := ⟨b.val, hb⟩
    let l : L := ⟨a.val, Set.mem_insert _ _⟩
    let r : R := ⟨b.val, Set.mem_insert _ _⟩
    (G.induce L).Connected ∧ (G.induce R).Connected ∧
      Nat.card V = Nat.card B + flowerMass D a.val + flowerMass D b.val ∧
      (connectedSetCount G : ℚ) =
        twoFlowerScore (connectedSetCount (G.induce B)) (rootedCount (G.induce B) x)
          (rootedCount (G.induce B) y)
          (connectedSetsCard (G.induce B) (fun S => y ∈ S ∧ x ∈ S))
          (connectedSetsCard (G.induce L) (fun S => l ∉ S)) (rootedCount (G.induce L) l)
          (connectedSetsCard (G.induce R) (fun S => r ∉ S)) (rootedCount (G.induce R) r) := by
  let B := D.bag i
  let L := D.flower a.val
  let R := D.flower b.val
  let X := D.flowerOutside b.val
  have hi := (hinner i).mpr rfl
  let leftSep := D.flowerSeparation hG a.property ⟨i, ha, hi⟩ hla
  let rightSep := D.flowerSeparation hG b.property ⟨i, hb, hi⟩ hlb
  have blockSeam (c : actualCuts D) {v : V} (hvB : v ∈ B) (hvF : v ∈ D.flower c.val) :
      v = c.val := by
    by_contra hne
    obtain ⟨j, hj, hvj⟩ := (Set.mem_insert_iff.mp hvF).resolve_left hne
    exact flower_mem_not_cut D c.property hvF hne
      ⟨i, j, fun e => hj.2 (e ▸ hi), hvB, hvj⟩
  have hdis : Disjoint L R := by
    rw [Set.disjoint_left]
    intro v hvL hvR
    have hna : v ≠ a.val := fun e =>
      flower_mem_not_cut D b.property hvR (e.trans_ne hab) (e.symm ▸ a.property)
    have hnb : v ≠ b.val := fun e =>
      flower_mem_not_cut D a.property hvL (e.trans_ne hab.symm) (e.symm ▸ b.property)
    obtain ⟨j, hj, hvj⟩ := (Set.mem_insert_iff.mp hvL).resolve_left hna
    obtain ⟨k, hk, hvk⟩ := (Set.mem_insert_iff.mp hvR).resolve_left hnb
    have he : j = k := by
      by_contra h
      exact flower_mem_not_cut D a.property hvL hna ⟨j, k, h, hvj, hvk⟩
    exact hj.2 ⟨a.val, b.val, hab, hj.1, he ▸ hk.1, a.property, b.property⟩
  have Bsub : B ⊆ X := by
    intro v hv
    by_cases h : v ∈ R
    · exact Set.mem_insert_iff.mpr (Or.inl (blockSeam b hv h))
    · exact Set.mem_insert_of_mem _ h
  have Lsub : L ⊆ X := fun _ hv => Set.mem_insert_of_mem _ (Set.disjoint_left.mp hdis hv)
  have edge_cover {v w : V} (h : G.Adj v w) :
      (v ∈ B ∧ w ∈ B) ∨ (v ∈ L ∧ w ∈ L) ∨ (v ∈ R ∧ w ∈ R) := by
    obtain ⟨j, hv, hw⟩ := D.cover_edge h
    by_cases hj : j = i
    · subst j
      exact Or.inl ⟨hv, hw⟩
    · obtain ⟨c, hc⟩ := block_contains_cut D hG a j
      have hleaf : D.IsLeafAt c.val j := ⟨hc, fun h => hj ((hinner j).mp h)⟩
      have hsub : D.bag j ⊆ D.flower c.val :=
        fun _ hz => Set.mem_insert_of_mem _ ⟨j, hleaf, hz⟩
      rcases hcuts c with rfl | rfl
      · exact Or.inr (Or.inl ⟨hsub hv, hsub hw⟩)
      · exact Or.inr (Or.inr ⟨hsub hv, hsub hw⟩)
  have outsideSeam {v : V} (hvX : v ∈ X) (hvR : v ∈ R) : v = b.val :=
    (Set.mem_insert_iff.mp hvX).resolve_right (not_not_intro hvR)
  have edge_X {v w : X} (h : (G.induce X).Adj v w) :
      (v.val ∈ B ∧ w.val ∈ B) ∨ (v.val ∈ L ∧ w.val ∈ L) := by
    rcases edge_cover h with hB | hL | hR
    · exact Or.inl hB
    · exact Or.inr hL
    · exact (h.ne (Subtype.ext ((outsideSeam v.property hR.1).trans
        (outsideSeam w.property hR.2).symm))).elim
  let p : OnePoint B L X :=
    { left := ⟨Set.inclusion Bsub, Set.inclusion_injective Bsub⟩
      right := ⟨Set.inclusion Lsub, Set.inclusion_injective Lsub⟩
      a := ⟨a.val, ha⟩
      b := ⟨a.val, Set.mem_insert _ _⟩
      identify := by
        intro x l
        constructor
        · intro h
          have hx : x.val = l.val := congrArg Subtype.val h
          have he := blockSeam a x.property (hx.symm ▸ l.property)
          exact ⟨Subtype.ext he, Subtype.ext (hx.symm.trans he)⟩
        · rintro ⟨rfl, rfl⟩
          exact Subtype.ext rfl
      cover := by
        intro v
        let : Nontrivial V := ⟨⟨a.val, b.val, hab⟩⟩
        obtain ⟨w, hw⟩ := hG.preconnected.exists_adj_of_nontrivial v.val
        rcases edge_cover hw with hB | hL | hR
        · exact Or.inl ⟨⟨v.val, hB.1⟩, Subtype.ext rfl⟩
        · exact Or.inr ⟨⟨v.val, hL.1⟩, Subtype.ext rfl⟩
        · have he := outsideSeam v.property hR.1
          exact Or.inl ⟨⟨v.val, he.symm ▸ hb⟩, Subtype.ext rfl⟩ }
  have first_graph : G.induce X = p.graph (G.induce B) (G.induce L) := by
    ext v w
    change G.Adj v.val w.val ↔ ((G.induce B).map p.left).Adj v w ∨
      ((G.induce L).map p.right).Adj v w
    rw [SimpleGraph.map_adj, SimpleGraph.map_adj]
    constructor
    · intro h
      rcases edge_X h with ⟨hv, hw⟩ | ⟨hv, hw⟩
      · exact Or.inl ⟨⟨v.val, hv⟩, ⟨w.val, hw⟩, h, Subtype.ext rfl, Subtype.ext rfl⟩
      · exact Or.inr ⟨⟨v.val, hv⟩, ⟨w.val, hw⟩, h, Subtype.ext rfl, Subtype.ext rfl⟩
    · rintro (⟨x, y, h, rfl, rfl⟩ | ⟨x, y, h, rfl, rfl⟩) <;> exact h
  let q := rightSep.onePoint
  let y : B := ⟨b.val, hb⟩
  have hy : q.a = p.left y := Subtype.ext rightSep.root
  have hr : q.b = ⟨b.val, Set.mem_insert _ _⟩ := Subtype.ext rightSep.flowerRoot
  have hL := flowerMass_pos_of_leaf D hla.choose_spec
  have hR := flowerMass_pos_of_leaf D hlb.choose_spec
  refine ⟨leftSep.flower_connected, rightSep.flower_connected, ?_, ?_⟩
  · have h₁ := onePoint_card p
    have h₂ := onePoint_card q
    change Nat.card V + 1 = Nat.card X + Nat.card R at h₂
    change 1 ≤ Nat.card L - 1 at hL
    change 1 ≤ Nat.card R - 1 at hR
    change Nat.card V = Nat.card B + (Nat.card L - 1) + (Nat.card R - 1)
    omega
  · have hg := rightSep.graph_eq
    change G = q.graph (G.induce X) (G.induce R) at hg
    rw [congrArg connectedSetCount hg, first_graph, two_cut_gluing_count _ _ _ p q y hy, hr]

/-- A two-cut core whose unique inner block is an edge has no bad core node. -/
private theorem two_cut_no_bad {V : Type*} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) {a b : actualCuts D} {i : D.Index}
    (hcuts : ∀ v : actualCuts D, v = a ∨ v = b)
    (ha : a.val ∈ D.bag i) (hb : b.val ∈ D.bag i)
    (hinner : ∀ j, D.IsInnerBlock j ↔ j = i)
    (hcard : Nat.card (D.bag i) = 2) :
    ∀ x, ¬ badCoreNode D x := by
  have hi := (hinner i).mpr rfl
  have degree (c : actualCuts D) :
      OneJoinedPathTrees.degree (coreGraph D) (coreCut D c.val c.property) = 1 := by
    have hci : c.val ∈ D.bag i := by
      rcases hcuts c with rfl | rfl
      · exact ha
      · exact hb
    refine Set.ncard_eq_one.mpr ⟨⟨.inr i, hi⟩, ?_⟩
    ext x
    rw [Set.mem_singleton_iff]
    constructor
    · intro hx
      rcases x with ⟨v | j, hj⟩
      · exact hx.elim
      · exact Subtype.ext (congrArg Sum.inr ((hinner j).mp hj))
    · rintro rfl
      exact hci
  rintro ⟨v | j, hj⟩
  · change ¬ (3 ≤ OneJoinedPathTrees.degree (coreGraph D) (coreCut D v hj) ∨
      (2 ≤ OneJoinedPathTrees.degree (coreGraph D) (coreCut D v hj) ∧ _))
    rw [degree ⟨v, hj⟩]
    omega
  · change ¬ 3 ≤ Nat.card (D.bag j)
    rw [(hinner j).mp hj, hcard]
    omega

private theorem two_cut_canonical_chain_le {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    let n := p + q + 1
    connectedSetCount (chain (oneCutLeft n) 1 (oneCutRight n)) ≤
      connectedSetCount (chain p 1 q) := by
  by_cases h : p ≤ q
  · exact (two_cut_ordered_chain_minimum hp h).1
  · dsimp only
    have he : connectedSetCount (chain p 1 q) = connectedSetCount (chain q 1 p) := by
      apply (Nat.cast_inj (R := ℚ)).mp
      rw [two_cut_chain_score hp hq, two_cut_chain_score hq hp]
      ring
    rw [he, Nat.add_comm p q]
    exact (two_cut_ordered_chain_minimum hq (by omega : q ≤ p)).1

/-- Theorem 25 of Alghafri–Dossou-Olory (arXiv:2612.00029v1).
At exactly two cuts, the minimum is attained by the unique ordered chain
with the prescribed optimal masses, and every equality case is that chain. -/
private theorem two_cut_classification {V : Type u} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) (hG : G.Connected) (hc : cutCount G = 2) :
    let n := Nat.card V - 1
    let p₀ := oneCutLeft n
    let q₀ := oneCutRight n
    1 ≤ p₀ ∧ p₀ ≤ q₀ ∧ p₀ + q₀ + 2 = Nat.card V ∧
      connectedSetCount (chain p₀ 1 q₀) ≤ connectedSetCount G ∧
      (connectedSetCount G = connectedSetCount (chain p₀ 1 q₀) ↔
        Nonempty (G ≃g chain p₀ 1 q₀)) := by
  classical
  dsimp only
  obtain ⟨a, b, i, hab, hcuts, ha, hb, hinner, hla, hlb, hle⟩ := two_cut_core D hc
  let B := D.bag i
  let H := G.induce B
  let x : B := ⟨a.val, ha⟩
  let y : B := ⟨b.val, hb⟩
  let L := D.flower a.val
  let R := D.flower b.val
  let l : L := ⟨a.val, Set.mem_insert _ _⟩
  let r : R := ⟨b.val, Set.mem_insert _ _⟩
  let p := flowerMass D a.val
  let q := flowerMass D b.val
  let n := Nat.card V - 1
  let p₀ := oneCutLeft n
  let q₀ := oneCutRight n
  let A : ℚ := connectedSetCount H
  let Ax : ℚ := rootedCount H x
  let Ay : ℚ := rootedCount H y
  let Axy : ℚ := connectedSetsCard H (fun S => y ∈ S ∧ x ∈ S)
  let target := twoFlowerScore A Ax Ay Axy
    (armAvoiding 0 p) (armRooted 0 p) (armAvoiding 0 q) (armRooted 0 q)
  obtain ⟨hLc, hRc, horder, hscore⟩ := two_cut_decomposition D hG hab hcuts ha hb hinner hla hlb
  have hbcard : 2 ≤ Nat.card B := (D.block i).card
  have hB := (D.block i).connected
  have hp : 1 ≤ p := flowerMass_pos_of_leaf D hla.choose_spec
  have hq : 1 ≤ q := flowerMass_pos_of_leaf D hlb.choose_spec
  have hpq : p ≤ q := hle
  change Nat.card V = Nat.card B + p + q at horder
  have hn : 3 ≤ n := by dsimp only [n]; omega
  have hp₀ : 1 ≤ p₀ := by dsimp [p₀, oneCutLeft]; split <;> omega
  have h₀ : p₀ ≤ q₀ ∧ p₀ + q₀ + 2 = Nat.card V := by
    simp only [q₀, p₀, oneCutRight, oneCutLeft]
    split <;> dsimp only [n] at * <;> omega
  have hA : 3 ≤ A := by
    have ht := connectedSetCount_lower hB
    have hcard : (2 : ℚ) ≤ Nat.card B := by exact_mod_cast hbcard
    have hprod := mul_nonneg (sub_nonneg.mpr hcard)
      (show (0 : ℚ) ≤ (Nat.card B : ℚ) + 3 by linarith)
    change triangular (Nat.card B : ℚ) ≤ A at ht
    unfold triangular at ht
    nlinarith only [ht, hprod]
  have hAx : 2 ≤ Ax := by
    change (2 : ℚ) ≤ (rootedCount H x : ℚ)
    exact_mod_cast hbcard.trans (rootedCount_ge_card hB x)
  have hAy : 2 ≤ Ay := by
    change (2 : ℚ) ≤ (rootedCount H y : ℚ)
    exact_mod_cast hbcard.trans (rootedCount_ge_card hB y)
  have hAxy : 1 ≤ Axy := by
    have : Nonempty (ConnectedSets H (fun S => y ∈ S ∧ x ∈ S)) :=
      ⟨⟨Set.univ, H.induceUnivIso.connected_iff.mpr hB, Set.mem_univ _, Set.mem_univ _⟩⟩
    change (1 : ℚ) ≤ (connectedSetsCard H (fun S => y ∈ S ∧ x ∈ S) : ℚ)
    exact_mod_cast (show 1 ≤ connectedSetsCard H (fun S => y ∈ S ∧ x ∈ S) from Nat.card_pos)
  have hRcount : q + 1 ≤ rootedCount (G.induce R) r := by
    have h := rootedCount_ge_card hRc r
    change Nat.card R ≤ rootedCount (G.induce R) r at h
    change 1 ≤ Nat.card R - 1 at hq
    change Nat.card R - 1 + 1 ≤ _
    omega
  have hnorm := two_cut_normalize_flowers D a.property b.property hla hlb (A := A) hAx hAy hAxy
    ((show 2 ≤ q + 1 by omega).trans hRcount)
  have htarget : target ≤ connectedSetCount G := hnorm.1.trans_eq hscore.symm
  refine ⟨hp₀, h₀.1, h₀.2, ?_⟩
  by_cases hcard : Nat.card B = 2
  · have hbnd : (connectedSetCount (chain p 1 q) : ℚ) ≤ target := by
      rw [← two_cut_bridge_gadget_score hp hq]
      have hp' : (1 : ℚ) ≤ p := by exact_mod_cast hp
      have hq' : (1 : ℚ) ≤ q := by exact_mod_cast hq
      have hx : 0 ≤ triangular (p : ℚ) := by linarith only [hp', mass_le_triangular p]
      have hy : 0 ≤ triangular (q : ℚ) := by linarith only [hq', mass_le_triangular q]
      have hl := mul_le_mul_of_nonneg_left hAx hx
      have hr := mul_le_mul_of_nonneg_left hAy hy
      have hlr := mul_le_mul_of_nonneg_left hAxy (mul_nonneg hx hy)
      norm_num [target, twoFlowerScore, armRooted]
      linarith only [hA, hl, hr, hlr]
    have hn' : p + q + 1 = n := by dsimp only [n]; omega
    have hmin := two_cut_ordered_chain_minimum hp hpq
    dsimp only at hmin
    rw [hn'] at hmin
    have hchain : connectedSetCount (chain p 1 q) ≤ connectedSetCount G := by
      exact_mod_cast hbnd.trans htarget
    refine ⟨hmin.1.trans hchain, ⟨?_, fun ⟨e⟩ => connectedSetCount_iso e⟩⟩
    intro he
    have hcEq : connectedSetCount (chain p 1 q) = connectedSetCount (chain p₀ 1 q₀) :=
      le_antisymm (hchain.trans_eq he) hmin.1
    have hparam := hmin.2.mp hcEq
    have hnoException : ¬ (p = 1 ∧ q = 3) := by
      rintro ⟨hp1, hq3⟩
      have h5 : n = 5 := by omega
      have h2 : p₀ = 2 := by simp [p₀, oneCutLeft, h5]
      omega
    have hCT : (connectedSetCount G : ℚ) = connectedSetCount (chain p 1 q) := by
      exact_mod_cast he.trans hcEq.symm
    have htEq : (connectedSetCount G : ℚ) = target :=
      le_antisymm (hCT.le.trans hbnd) htarget
    obtain ⟨hEqL, hEqR⟩ := hnorm.2.mp (hscore.symm.trans htEq)
    let R₁ := Ax + ((rootedCount (G.induce R) r : ℚ) - 1) * Axy
    let R₂ := Ay + (armRooted 0 p - 1) * Axy
    have hR₁ : 2 + (q : ℚ) ≤ R₁ := by
      have hq' : (q : ℚ) + 1 ≤ rootedCount (G.induce R) r := by exact_mod_cast hRcount
      have hle' : (q : ℚ) ≤ (rootedCount (G.induce R) r : ℚ) - 1 := by linarith
      have ht := mul_le_mul hle' hAxy (by norm_num) ((Nat.cast_nonneg q).trans hle')
      dsimp only [R₁]
      linarith only [ht, hAx]
    have hR₂ : 2 + (p : ℚ) ≤ R₂ := by
      have hpT := mass_le_triangular p
      have hT : (p : ℚ) ≤ armRooted 0 p - 1 := by simpa [armRooted] using hpT
      have ht := mul_le_mul hT hAxy (by norm_num) ((Nat.cast_nonneg p).trans hT)
      dsimp only [R₂]
      linarith only [ht, hAy]
    have hq' : (1 : ℚ) ≤ q := by exact_mod_cast hq
    have hp' : (1 : ℚ) ≤ p := by exact_mod_cast hp
    have hLiso := flower_iso_gadget_of_equality D a.property hLc hla
      (show 3 ≤ R₁ by linarith only [hq', hR₁])
      (by
        rintro ⟨hR, hm⟩
        change p = 3 at hm
        have hq' : (q : ℚ) ≤ 1 := by linarith only [hR, hR₁]
        have : q ≤ 1 := by exact_mod_cast hq'
        omega) hEqL
    have hRiso := flower_iso_gadget_of_equality D b.property hRc hlb
      (show 3 ≤ R₂ by linarith only [hp', hR₂])
      (by
        rintro ⟨hR, hm⟩
        change q = 3 at hm
        have hp' : (p : ℚ) ≤ 1 := by linarith only [hR, hR₂]
        have : p ≤ 1 := by exact_mod_cast hp'
        exact hnoException ⟨by omega, hm⟩) hEqR
    have hgood := two_cut_no_bad D hcuts ha hb hinner hcard
    have hflowers (c : actualCuts D) : ∃ f : G.induce (D.flower c.val) ≃g
        gadget (flowerMass D c.val),
        f ⟨c.val, Set.mem_insert _ _⟩ = gadgetRoot (flowerMass D c.val) := by
      rcases hcuts c with rfl | rfl
      · exact hLiso
      · exact hRiso
    obtain ⟨e⟩ := actualCut_path_of_no_bad D a hgood
    have hcover := no_bad_endpoint_cover D hG hc.ge hgood e
    have extract (c : ℕ) (h₂ : 2 ≤ c)
        (e' : SimpleGraph.pathGraph c ≃g G.induce (actualCuts D))
        (hcover' : EndpointFlowerCover D (e' ⟨0, by omega⟩) (e' ⟨c - 1, by omega⟩)) :
        ∃ j k, 1 ≤ j ∧ j ≤ k ∧ Nonempty (G ≃g chain j (c - 1) k) := by
      cases c with
      | zero => omega
      | succ d =>
        simpa only [Nat.succ_sub_one] using
          ordered_chain_of_endpoint_cover D e' hcover' hflowers
    obtain ⟨j, k, hj, hjk, ⟨f⟩⟩ := extract (cutCount G) hc.ge e hcover
    have f' : G ≃g chain j 1 k := (show cutCount G - 1 = 1 by omega) ▸ f
    have hcard' := (Nat.card_congr f'.toEquiv).trans (chain_parameters hj (hj.trans hjk) 1).2.1
    have hn'' : j + k + 1 = n := by dsimp only [n]; omega
    have hmin' := two_cut_ordered_chain_minimum hj hjk
    dsimp only at hmin'
    rw [hn''] at hmin'
    obtain ⟨hj', hk'⟩ := hmin'.2.mp ((connectedSetCount_iso f').symm.trans he)
    exact ⟨hj' ▸ hk' ▸ f'⟩
  · let t := Nat.card B - 2
    have ht : 1 ≤ t := by dsimp only [t]; omega
    have hsize : Nat.card B = 1 + t + 1 := by dsimp only [t]; omega
    obtain ⟨hzero, hone, htwo⟩ := block_bounds H (1 + t) (by omega) hsize hB
      (D.block i).delete_connected
    have hxy : withMarks H Set.Nonempty [y, x] = Axy := by
      unfold withMarks Axy
      congr 1
      apply connectedSetsCard_congr
      intro S
      refine ⟨fun hs => ⟨hs.2 y (by simp), hs.2 x (by simp)⟩, ?_⟩
      intro hs
      refine ⟨⟨y, hs.1⟩, ?_⟩
      intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact hs.1
      · exact hs.2
    have hstrict := two_cut_large_block_comparison (A := A) (A₁ := Ax) (A₂ := Ay)
      (A₁₂ := Axy) hp hpq ht
      (by rw [withMarks_empty] at hzero; push_cast at hzero; simpa only [add_comm] using hzero)
      (by have hx := hone x; rw [withMarks_singleton] at hx; push_cast at hx
          simpa only [add_comm] using hx)
      (by have hy := hone y; rw [withMarks_singleton] at hy; push_cast at hy
          simpa only [add_comm] using hy)
      (by rw [← hxy]; exact htwo y x (fun h => hab (congrArg Subtype.val h).symm))
    have hn' : p + t + q + 1 = n := by dsimp only [n]; omega
    have hle' := two_cut_canonical_chain_le (p := p + t) (by omega) hq
    dsimp only at hle'
    rw [hn'] at hle'
    have hlt := hle'.trans_lt (show connectedSetCount (chain (p + t) 1 q) <
      connectedSetCount G by exact_mod_cast hstrict.trans_le htarget)
    exact ⟨hlt.le, ⟨fun he => (hlt.ne he.symm).elim, fun ⟨e⟩ => connectedSetCount_iso e⟩⟩

/-- A global minimizer with exactly two cuts is an admissible ordered chain. -/
private theorem minimizer_chain_of_two_cuts {V : Type u} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (hc : cutCount G = 2)
    (hmin : ∀ (W : Type u) [Finite W] (H : SimpleGraph W), H.Connected →
      Nat.card W = Nat.card V → cutCount H = cutCount G →
      connectedSetCount G ≤ connectedSetCount H) :
    ∃ p q, 1 ≤ p ∧ p ≤ q ∧ p + q + cutCount G = Nat.card V ∧
      cutCount (chain p (cutCount G - 1) q) = cutCount G ∧
      Nonempty (G ≃g chain p (cutCount G - 1) q) := by
  have horder : cutCount G ≤ Nat.card V :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  obtain ⟨D⟩ := BlockIncidence.exists_blockIncidence hG (by omega : 2 ≤ Nat.card V)
  have h := two_cut_classification D hG hc
  dsimp only at h
  obtain ⟨hp, hpq, hn, hle, heq⟩ := h
  let p := oneCutLeft (Nat.card V - 1)
  let q := oneCutRight (Nat.card V - 1)
  obtain ⟨hconn, hcard, hcuts, _⟩ := chain_parameters hp (hp.trans hpq) 1
  let e := SimpleGraph.Iso.comap (Equiv.ulift : ULift.{u} (ChainVertex p 1 q) ≃ _)
    (chain p 1 q)
  have hcard' : Nat.card (ULift.{u} (ChainVertex p 1 q)) = Nat.card V := by
    rw [Nat.card_congr e.toEquiv, hcard]
    change p + q + 2 = Nat.card V at hn
    omega
  have hcuts' : cutCount _ = cutCount G := (Score.cutCount_iso e).trans (hcuts.trans hc.symm)
  have hle' := hmin _ _ (e.connected_iff.mpr hconn) hcard' hcuts'
  rw [connectedSetCount_iso e] at hle'
  obtain ⟨f⟩ := heq.mp (le_antisymm hle' hle)
  have hl : cutCount G - 1 = 1 := by omega
  refine ⟨p, q, hp, hpq, by rw [hc]; exact hn, ?_, ?_⟩
  · rw [hl]
    exact hcuts.trans hc.symm
  · rw [hl]
    exact ⟨f⟩

private theorem ordered_chain_admissible {n c p q : ℕ} (hc : 1 ≤ c)
    (hp : 1 ≤ p) (hpq : p ≤ q) (hn : p + q + c = n) :
    (chain p (c - 1) q).Connected ∧ Nat.card (ChainVertex p (c - 1) q) = n ∧
      cutCount (chain p (c - 1) q) = c := by
  obtain ⟨hconn, hcard, hcuts, _⟩ := chain_parameters hp (hp.trans hpq) (c - 1)
  exact ⟨hconn, by omega, by omega⟩

private theorem minimizer_is_ordered_chain {V : Type u} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (hn : 3 ≤ Nat.card V) (hc : 1 ≤ cutCount G)
    (hmin : ∀ (W : Type u) [Finite W] (H : SimpleGraph W), H.Connected →
      Nat.card W = Nat.card V → cutCount H = cutCount G →
      connectedSetCount G ≤ connectedSetCount H) :
    ∃ p q, 1 ≤ p ∧ p ≤ q ∧ p + q + cutCount G = Nat.card V ∧
      Nonempty (G ≃g chain p (cutCount G - 1) q) := by
  rcases (show cutCount G = 1 ∨ cutCount G = 2 ∨ 3 ≤ cutCount G by omega) with
    hc₁ | hc₂ | hc₃
  · let n := Nat.card V
    let p := oneCutLeft n
    let q := oneCutRight n
    obtain ⟨hconn, hcard, hcuts, hscore⟩ := one_cut_chain_parameters hn
    change (chain p 0 q).Connected at hconn
    change Nat.card (ChainVertex p 0 q) = n at hcard
    change cutCount (chain p 0 q) = 1 at hcuts
    change (connectedSetCount (chain p 0 q) : ℚ) = _ at hscore
    let e := SimpleGraph.Iso.comap (Equiv.ulift : ULift.{u} (ChainVertex p 0 q) ≃ _)
      (chain p 0 q)
    have hle := hmin _ _ (e.connected_iff.mpr hconn)
      ((Nat.card_congr e.toEquiv).trans hcard) ((Score.cutCount_iso e).trans (hcuts.trans hc₁.symm))
    rw [connectedSetCount_iso e] at hle
    have hcanonical : connectedSetCount (chain p 0 q) = oneCutMinimumScore n := by
      apply Nat.cast_injective (R := ℚ)
      exact hscore.trans (one_cut_minimum_score hn)
    rw [hcanonical] at hle
    obtain ⟨hlower, heq⟩ := one_cut_classification hG hn hc₁
    obtain ⟨f⟩ := heq.mp (le_antisymm hle hlower)
    have hp : 1 ≤ p := by unfold p oneCutLeft; split <;> decide
    have hpq : p ≤ q := by unfold p q oneCutRight oneCutLeft; split <;> omega
    have hsum := (chain_parameters hp (hp.trans hpq) 0).2.1
    refine ⟨p, q, hp, hpq, by omega, ?_⟩
    rw [show cutCount G - 1 = 0 by omega]
    exact ⟨f⟩
  · obtain ⟨p, q, hp, hpq, hsum, _, hiso⟩ := minimizer_chain_of_two_cuts hG hc₂ hmin
    exact ⟨p, q, hp, hpq, hsum, hiso⟩
  · obtain ⟨D⟩ := BlockIncidence.exists_blockIncidence hG (by omega : 2 ≤ Nat.card V)
    obtain ⟨_, _, _, _, _, hgood, _⟩ := minimizer_core_path_with_endpoint_flowers D hG hc₃ hmin
    obtain ⟨p, q, hp, hpq, hsum, _, hiso⟩ := minimizer_chain_of_no_bad D hG hc₃ hmin hgood
    exact ⟨p, q, hp, hpq, hsum, hiso⟩

/-- Scores of all finite simple connected graphs of order `n` with `c` cuts,
on carriers in universe `u`. -/
def connectedGraphScores (n c : ℕ) : Set ℕ :=
  {m | ∃ (V : Type u) (_ : Finite V) (G : SimpleGraph V), G.Connected ∧
    Nat.card V = n ∧ cutCount G = c ∧ connectedSetCount G = m}

/-- Alghafri–Dossou-Olory, arXiv:2612.00029v1, §1.2, Conjecture 1.
The least score of all graphs equals the attained least score of the ordered
chains. Equality holds precisely for graphs isomorphic to a chain attaining
that score. The endpoint orders in the source are `p + 1` and `q + 1`. -/
theorem conjecture_one {n c : ℕ} (hn : 3 ≤ n) (hc : 1 ≤ c) (hcn : c ≤ n - 2) :
    ∃ m, IsLeast (orderedChainScores n c) m ∧ IsLeast (connectedGraphScores.{u} n c) m ∧
      ∀ (V : Type u) [Finite V] (G : SimpleGraph V), G.Connected →
        Nat.card V = n → cutCount G = c →
        (connectedSetCount G = m ↔
          ∃ p q, 1 ≤ p ∧ p ≤ q ∧ p + q + c = n ∧
            connectedSetCount (chain p (c - 1) q) = m ∧
            Nonempty (G ≃g chain p (c - 1) q)) := by
  classical
  have chain_attainable {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q) (hs : p + q + c = n) :
      connectedSetCount (chain p (c - 1) q) ∈ connectedGraphScores.{u} n c := by
    let e := SimpleGraph.Iso.comap (Equiv.ulift : ULift.{u} (ChainVertex p (c - 1) q) ≃ _)
      (chain p (c - 1) q)
    obtain ⟨hconn, hcard, hcuts⟩ := ordered_chain_admissible hc hp hpq hs
    exact ⟨_, inferInstance, _, e.connected_iff.mpr hconn, (Nat.card_congr e.toEquiv).trans hcard,
      (Score.cutCount_iso e).trans hcuts, connectedSetCount_iso e⟩
  have hnonempty : ∃ k, k ∈ connectedGraphScores.{u} n c :=
    ⟨_, chain_attainable (p := 1) (q := n - c - 1) le_rfl (by omega) (by omega)⟩
  let m := Nat.find hnonempty
  have hleast : IsLeast (connectedGraphScores.{u} n c) m :=
    ⟨Nat.find_spec hnonempty, fun _ hk => Nat.find_min' hnonempty hk⟩
  have classify (V : Type u) [Finite V] (G : SimpleGraph V) (hG : G.Connected)
      (horder : Nat.card V = n) (hcuts : cutCount G = c) (hm : connectedSetCount G = m) :
      ∃ p q, 1 ≤ p ∧ p ≤ q ∧ p + q + c = n ∧
        connectedSetCount (chain p (c - 1) q) = m ∧
        Nonempty (G ≃g chain p (c - 1) q) := by
    have hmin (W : Type u) [Finite W] (H : SimpleGraph W) (hH : H.Connected)
        (hW : Nat.card W = Nat.card V) (hK : cutCount H = cutCount G) :
        connectedSetCount G ≤ connectedSetCount H := by
      rw [hm]
      exact hleast.2 ⟨W, inferInstance, H, hH, hW.trans horder, hK.trans hcuts, rfl⟩
    obtain ⟨p, q, hp, hpq, hsum, ⟨e⟩⟩ :=
      minimizer_is_ordered_chain hG (horder ▸ hn) (hcuts ▸ hc) hmin
    rw [hcuts] at hsum e
    exact ⟨p, q, hp, hpq, hsum.trans horder, (connectedSetCount_iso e).symm.trans hm, ⟨e⟩⟩
  refine ⟨m, ⟨?_, ?_⟩, hleast, ?_⟩
  · obtain ⟨V, _, G, hG, horder, hcuts, hm⟩ := hleast.1
    obtain ⟨p, q, hp, hpq, hs, he, _⟩ := classify V G hG horder hcuts hm
    exact ⟨p, q, hp, hpq, hs, he⟩
  · rintro _ ⟨p, q, hp, hpq, hs, rfl⟩
    exact hleast.2 (chain_attainable hp hpq hs)
  · intro V _ G hG horder hcuts
    exact ⟨classify V G hG horder hcuts, fun ⟨_, _, _, _, _, hm, ⟨e⟩⟩ =>
      (connectedSetCount_iso e).trans hm⟩

end D5.S3.Combinatorics.Graph.CutVertexChains
