/- GID: D5/S3/Combinatorics/Graph/CutVertexChains/BundleArithmetic
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Bundle scores and normalization of end masses. -/

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Bundle scores and normalization of end masses -/

namespace D5.S3.Combinatorics.Graph.CutVertexChains


namespace Implementation

def triangular (p : ℚ) : ℚ := p * (p + 1) / 2

/-- The two-leaf fork has one fewer root-avoiding set than the
triangular count. -/
def penalty (p : ℕ) : ℚ := if p = 2 then 1 else 0

def armRooted (l p : ℕ) : ℚ := l + 1 + triangular p

def armAvoiding (l p : ℕ) : ℚ :=
  triangular l + (l + 1) * triangular p - penalty p

theorem mass_le_triangular (p : ℕ) : (p : ℚ) ≤ triangular p := by
  cases p with
  | zero => norm_num [triangular]
  | succ p =>
    push_cast
    dsimp [triangular]
    have h : (0 : ℚ) ≤ p := Nat.cast_nonneg _
    nlinarith only [mul_nonneg h h, h]

/-- Lemma 17 of Alghafri–Dossou-Olory (arXiv:2612.00029v1).
The parts are block orders minus one. -/
def bundleScore (R : ℚ) (parts : List ℕ) : ℚ :=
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
def gadgetParts (m : ℕ) : List ℕ := if m = 2 then [1, 1] else [m]

/-- Exact partition minimum in Lemma 17(c), including the tie at radius
three and mass three. -/
theorem bundle_normalization {R : ℚ} (hR : 3 ≤ R) (parts : List ℕ)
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
def oneCutParts (m : ℕ) : List ℕ :=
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

theorem one_cut_two_part_score (q : ℕ) :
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
theorem one_cut_bundle_normalization (parts : List ℕ)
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

end Implementation

end D5.S3.Combinatorics.Graph.CutVertexChains
