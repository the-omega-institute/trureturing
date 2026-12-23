/- GID: D5/S3/Combinatorics/Permutation/SemiBaxter/Insertion
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutation/SemiBaxter/Insertion
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: [mathlib/module/Mathlib.Logic.Equiv.Fin.Basic, mathlib/module/Mathlib.Data.Finset.Sort, mathlib/module/Mathlib.Data.List.FinRange, mathlib/module/Mathlib.Order.Interval.Finset.Fin]
   utility: none
   digest: Maximum insertion and deletion for permutations avoiding 14-2-3. -/

import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.FinRange
import Mathlib.Order.Interval.Finset.Fin

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Permutation.SemiBaxter.Insertion

variable {n : ℕ}

/-- Four positions in the literal vincular pattern 14-2-3. Only the first two
positions must be consecutive. -/
def Occurrence (p : Equiv.Perm (Fin n)) (a b c d : Fin n) : Prop :=
  a.val + 1 = b.val ∧ b < c ∧ c < d ∧ p a < p c ∧ p c < p d ∧ p d < p b

def Contains1423 (p : Equiv.Perm (Fin n)) : Prop :=
  ∃ a b c d, Occurrence p a b c d

def Avoids1423 (p : Equiv.Perm (Fin n)) : Prop := ¬ Contains1423 p

/-- Entries to the right of x that exceed p x are strictly decreasing. -/
def Active (p : Equiv.Perm (Fin n)) (x : Fin n) : Prop :=
  ∀ c d : Fin n, x < c → c < d → p x < p c → p x < p d → p d < p c

/-- Insert the largest value at the specified zero-based gap. -/
def insertMax (p : Equiv.Perm (Fin n)) (gap : Fin (n + 1)) : Equiv.Perm (Fin (n + 1)) :=
  (finSuccEquiv' gap).trans ((Equiv.optionCongr p).trans (finSuccEquiv' (Fin.last n)).symm)

@[simp] private theorem insertMax_at (p : Equiv.Perm (Fin n)) (gap : Fin (n + 1)) :
    insertMax p gap gap = Fin.last n := by
  simp [insertMax]

@[simp] private theorem insertMax_old (p : Equiv.Perm (Fin n)) (gap : Fin (n + 1)) (i : Fin n) :
    insertMax p gap (gap.succAbove i) = (p i).castSucc := by
  simp [insertMax, Fin.succAbove_last]

private theorem lift_val (gap : Fin (n + 1)) (i : Fin n) :
    (gap.succAbove i).val = if i.val < gap.val then i.val else i.val + 1 := by
  by_cases h : i.val < gap.val
  · rw [ite_eq_left h, Fin.succAbove_of_castSucc_lt gap i h]
    rfl
  · rw [ite_eq_right h, Fin.succAbove_of_le_castSucc gap i (Nat.le_of_not_lt h)]
    rfl

theorem lift_lt_lift (gap : Fin (n + 1)) (i j : Fin n) :
    gap.succAbove i < gap.succAbove j ↔ i < j := by
  simp only [Fin.lt_def, lift_val]
  split_ifs <;> omega

private theorem lift_adj_iff (gap : Fin (n + 1)) (a b : Fin n) :
    (gap.succAbove a).val + 1 = (gap.succAbove b).val ↔
      a.val + 1 = b.val ∧ b.val ≠ gap.val := by
  rw [lift_val, lift_val]
  split_ifs <;> omega

theorem lift_before (gap : Fin (n + 1)) (i : Fin n) :
    gap.succAbove i < gap ↔ i.val < gap.val :=
  Fin.succAbove_lt_iff gap i

theorem lift_after (gap : Fin (n + 1)) (i : Fin n) :
    gap < gap.succAbove i ↔ gap.val ≤ i.val :=
  Fin.lt_succAbove_iff_le_castSucc gap i

private theorem lift_adj_gap (gap : Fin (n + 1)) (a : Fin n) :
    (gap.succAbove a).val + 1 = gap.val ↔ a.val + 1 = gap.val := by
  rw [lift_val]
  split_ifs <;> omega

/-- An occurrence witnessed by the new maximum is exactly an increasing pair
in the old suffix whose two entries exceed the entry just before the gap. -/
def ForbiddenGap (p : Equiv.Perm (Fin n)) (gap : Fin (n + 1)) : Prop :=
  ∃ a c d : Fin n, a.val + 1 = gap.val ∧ a < c ∧ c < d ∧ p a < p c ∧ p c < p d

private theorem occurrence_at_max_iff (p : Equiv.Perm (Fin n)) (gap : Fin (n + 1)) :
    (∃ a c d, Occurrence (insertMax p gap) a gap c d) ↔ ForbiddenGap p gap := by
  constructor
  · rintro ⟨a, c, d, hadj, hgc, hcd, hac, hvalcd, _⟩
    have hag : a < gap := by
      change a.val < gap.val
      omega
    obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq (ne_of_lt hag)
    obtain ⟨c, rfl⟩ := Fin.exists_succAbove_eq (ne_of_gt hgc)
    obtain ⟨d, rfl⟩ := Fin.exists_succAbove_eq (ne_of_gt (hgc.trans hcd))
    have ha := (lift_adj_gap gap a).mp hadj
    have hc := (lift_after gap c).mp hgc
    exact ⟨a, c, d, ha, by change a.val < c.val; omega,
      (lift_lt_lift gap c d).mp hcd, by simpa using hac, by simpa using hvalcd⟩
  · rintro ⟨a, c, d, ha, hac, hcd, hvac, hvcd⟩
    refine ⟨gap.succAbove a, gap.succAbove c, gap.succAbove d,
      (lift_adj_gap gap a).mpr ha, (lift_after gap c).mpr ?_,
      (lift_lt_lift gap c d).mpr hcd, ?_, ?_, ?_⟩
    · change a.val < c.val at hac
      omega
    · simpa using hvac
    · simpa using hvcd
    · simp

/-- Exact occurrence transport, including the case where the gap breaks an
old occurrence's adjacency. -/
private theorem contains_insertMax_iff (p : Equiv.Perm (Fin n)) (gap : Fin (n + 1)) :
    Contains1423 (insertMax p gap) ↔ Contains1423 p ∨ ForbiddenGap p gap := by
  constructor
  · rintro ⟨a, b, c, d, hadj, hbc, hcd, hac, hvcd, hvdb⟩
    by_cases hb : b = gap
    · subst b
      exact Or.inr ((occurrence_at_max_iff p gap).mp
        ⟨a, c, d, hadj, hbc, hcd, hac, hvcd, hvdb⟩)
    · have ha : a ≠ gap := by
        intro h
        subst a
        exact (not_lt_of_ge (Fin.le_last (insertMax p gap c)))
          (by simpa only [insertMax_at] using hac)
      have hc : c ≠ gap := by
        intro h
        subst c
        exact (not_lt_of_ge (Fin.le_last (insertMax p gap d)))
          (by simpa only [insertMax_at] using hvcd)
      have hd : d ≠ gap := by
        intro h
        subst d
        exact (not_lt_of_ge (Fin.le_last (insertMax p gap b)))
          (by simpa only [insertMax_at] using hvdb)
      obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq ha
      obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hb
      obtain ⟨c, rfl⟩ := Fin.exists_succAbove_eq hc
      obtain ⟨d, rfl⟩ := Fin.exists_succAbove_eq hd
      exact Or.inl ⟨a, b, c, d, ((lift_adj_iff gap a b).mp hadj).1,
        (lift_lt_lift gap b c).mp hbc, (lift_lt_lift gap c d).mp hcd,
        by simpa using hac, by simpa using hvcd, by simpa using hvdb⟩
  · rintro (⟨a, b, c, d, hadj, hbc, hcd, hac, hvcd, hvdb⟩ | hgap)
    · by_cases hb : b.val = gap.val
      · exact (fun ⟨x, z, w, h⟩ => ⟨x, gap, z, w, h⟩)
          ((occurrence_at_max_iff p gap).mpr
            ⟨a, c, d, hadj.trans hb, by
              change b.val < c.val at hbc
              change a.val < c.val
              omega, hcd, hac, hvcd⟩)
      · exact ⟨gap.succAbove a, gap.succAbove b, gap.succAbove c, gap.succAbove d,
          (lift_adj_iff gap a b).mpr ⟨hadj, hb⟩,
          (lift_lt_lift gap b c).mpr hbc, (lift_lt_lift gap c d).mpr hcd,
          by simpa using hac, by simpa using hvcd, by simpa using hvdb⟩
    · obtain ⟨a, c, d, h⟩ := (occurrence_at_max_iff p gap).mpr hgap
      exact ⟨a, gap, c, d, h⟩

private theorem value_ne (p : Equiv.Perm (Fin n)) {x y : Fin n} (h : x < y) :
    p x ≠ p y :=
  fun heq => (ne_of_lt h) (p.injective heq)

private theorem not_active_iff (p : Equiv.Perm (Fin n)) (a : Fin n) :
    ¬ Active p a ↔ ∃ c d, a < c ∧ c < d ∧ p a < p c ∧ p c < p d := by
  classical
  constructor
  · intro h
    unfold Active at h
    push Not at h
    obtain ⟨c, d, hac, hcd, hvac, _, hle⟩ := h
    exact ⟨c, d, hac, hcd, hvac, lt_of_le_of_ne hle (value_ne p hcd)⟩
  · rintro ⟨c, d, hac, hcd, hvac, hvcd⟩ hactive
    exact (not_lt_of_ge hvcd.le) (hactive c d hac hcd hvac (hvac.trans hvcd))

private theorem avoids_insertMax_front_iff (p : Equiv.Perm (Fin n)) :
    Avoids1423 (insertMax p 0) ↔ Avoids1423 p := by
  rw [Avoids1423, contains_insertMax_iff, not_or]
  have h : ¬ ForbiddenGap p (0 : Fin (n + 1)) := by
    rintro ⟨a, c, d, ha, _⟩
    simp at ha
  exact ⟨And.left, fun hp => ⟨hp, h⟩⟩

private theorem avoids_insertMax_after_iff (p : Equiv.Perm (Fin n)) (a : Fin n) :
    Avoids1423 (insertMax p a.succ) ↔ Avoids1423 p ∧ Active p a := by
  classical
  have hgap : ForbiddenGap p a.succ ↔ ¬ Active p a := by
    rw [not_active_iff]
    constructor
    · rintro ⟨x, c, d, h, hx, hcd, hvx, hvc⟩
      have heq : x = a := Fin.ext (by simpa using Nat.add_right_cancel h)
      subst x
      exact ⟨c, d, hx, hcd, hvx, hvc⟩
    · rintro ⟨c, d, h, hcd, hvx, hvc⟩
      exact ⟨a, c, d, rfl, h, hcd, hvx, hvc⟩
  rw [Avoids1423, contains_insertMax_iff, hgap, not_or, not_not]
  rfl

/-- Delete the unique position of the largest value, and restrict its image
to the remaining values. -/
def deleteMax (q : Equiv.Perm (Fin (n + 1))) : Equiv.Perm (Fin n) :=
  (finSuccAboveEquiv (q.symm (Fin.last n))).trans
    ((Equiv.subtypeEquiv q (fun _ => q.eq_symm_apply.not)).trans
      (finSuccAboveEquiv (Fin.last n)).symm)

@[simp] private theorem insertMax_deleteMax (q : Equiv.Perm (Fin (n + 1))) :
    insertMax (deleteMax q) (q.symm (Fin.last n)) = q := by
  let gap := q.symm (Fin.last n)
  apply Equiv.ext
  intro i
  refine Fin.succAboveCases gap ?_ (fun j => ?_) i
  · exact (insertMax_at _ gap).trans (q.apply_symm_apply _).symm
  · rw [insertMax_old]
    let x := (Equiv.subtypeEquiv q (p := fun i => i ≠ gap)
      (q := fun i => i ≠ Fin.last n) (fun _ => q.eq_symm_apply.not))
      (finSuccAboveEquiv gap j)
    change ((finSuccAboveEquiv (Fin.last n)).symm x).castSucc = x.val
    rw [finSuccAboveEquiv_symm_apply_last]
    exact Fin.ext rfl

private theorem avoids_deleteMax (q : Equiv.Perm (Fin (n + 1))) (h : Avoids1423 q) :
    Avoids1423 (deleteMax q) := by
  have hs := contains_insertMax_iff (deleteMax q) (q.symm (Fin.last n))
  rw [insertMax_deleteMax] at hs
  exact fun hp => h (hs.mpr (Or.inl hp))

/-- The old entry's activity survives iff it was active and there is no
greater old entry between it and the insertion. -/
private theorem active_insertMax_old_iff (p : Equiv.Perm (Fin n)) (gap : Fin (n + 1)) (x : Fin n) :
    Active (insertMax p gap) (gap.succAbove x) ↔
      Active p x ∧ ¬ ∃ y : Fin n, x < y ∧ y.val < gap.val ∧ p x < p y := by
  classical
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro c d hxc hcd hvxc hvxd
      have hold := h (gap.succAbove c) (gap.succAbove d)
        ((lift_lt_lift gap x c).mpr hxc) ((lift_lt_lift gap c d).mpr hcd)
        (by simpa using hvxc) (by simpa using hvxd)
      simpa using hold
    · rintro ⟨y, hxy, hyg, hvxy⟩
      have hy := (lift_before gap y).mpr hyg
      have hx := ((lift_lt_lift gap x y).mpr hxy).trans hy
      have hbad := h (gap.succAbove y) gap ((lift_lt_lift gap x y).mpr hxy) hy
        (by simpa using hvxy) (by simp)
      exact (not_lt_of_ge (Fin.le_last (insertMax p gap (gap.succAbove y))))
        (by simpa only [insertMax_at] using hbad)
  · rintro ⟨h, hbefore⟩
    rw [← not_not (a := Active (insertMax p gap) (gap.succAbove x)), not_active_iff]
    rintro ⟨c, d, hxc, hcd, hvxc, hvcd⟩
    have hc : c ≠ gap := by
      intro heq
      subst c
      exact (not_lt_of_ge (Fin.le_last (insertMax p gap d)))
        (by simpa only [insertMax_at] using hvcd)
    obtain ⟨c, rfl⟩ := Fin.exists_succAbove_eq hc
    by_cases hd : d = gap
    · subst d
      exact hbefore ⟨c, (lift_lt_lift gap x c).mp hxc, (lift_before gap c).mp hcd,
        by simpa using hvxc⟩
    · obtain ⟨d, rfl⟩ := Fin.exists_succAbove_eq hd
      exact ((not_active_iff p x).mpr ⟨c, d, (lift_lt_lift gap x c).mp hxc,
        (lift_lt_lift gap c d).mp hcd, by simpa using hvxc, by simpa using hvcd⟩) h

/-- Right-to-left maxima are positions whose values exceed all later values. -/
def RightMax (p : Equiv.Perm (Fin n)) (x : Fin n) : Prop :=
  ∀ y, x < y → p y < p x

theorem rightMax_active {p : Equiv.Perm (Fin n)} {x : Fin n} (h : RightMax p x) :
    Active p x :=
  fun c _ hxc _ hvxc _ => (not_lt_of_gt (h c hxc) hvxc).elim

theorem rightMax_insertMax_at (p : Equiv.Perm (Fin n)) (gap : Fin (n + 1)) :
    RightMax (insertMax p gap) gap := by
  intro y hy
  obtain ⟨y, rfl⟩ := Fin.exists_succAbove_eq (ne_of_gt hy)
  simp

theorem rightMax_insertMax_old_iff (p : Equiv.Perm (Fin n)) (gap : Fin (n + 1)) (x : Fin n) :
    RightMax (insertMax p gap) (gap.succAbove x) ↔ gap.val ≤ x.val ∧ RightMax p x := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · by_contra! hx
      have hy := h gap ((lift_before gap x).mpr hx)
      exact (not_lt_of_ge (Fin.le_last (insertMax p gap (gap.succAbove x))))
        (by simpa only [insertMax_at] using hy)
    · intro y hy
      simpa using h (gap.succAbove y) ((lift_lt_lift gap x y).mpr hy)
  · rintro ⟨hx, h⟩ y hy
    have hg := ((lift_after gap x).mpr hx).trans hy
    obtain ⟨y, rfl⟩ := Fin.exists_succAbove_eq (ne_of_gt hg)
    simpa using h y ((lift_lt_lift gap x y).mp hy)

theorem active_insertMax_at (p : Equiv.Perm (Fin n)) (gap : Fin (n + 1)) :
    Active (insertMax p gap) gap :=
  rightMax_active (rightMax_insertMax_at p gap)

/-- The block containing x ends at the first right-to-left maximum at or
after x. This uses positions of all entries of the permutation. -/
def BlockEnd (p : Equiv.Perm (Fin n)) (x r : Fin n) : Prop :=
  x ≤ r ∧ RightMax p r ∧ ∀ y, x ≤ y → y < r → ¬ RightMax p y

theorem blockEnd_unique {p : Equiv.Perm (Fin n)} {x r s : Fin n}
    (hr : BlockEnd p x r) (hs : BlockEnd p x s) : r = s := by
  rcases lt_trichotomy r s with h | h | h
  · exact (hs.2.2 r hr.1 h hr.2.1).elim
  · exact h
  · exact (hr.2.2 s hs.1 h hs.2.1).elim

/-- For an active entry that is not itself a right-to-left maximum, its
block end is its first strictly greater entry on the right. -/
private theorem active_blockEnd_first_greater {p : Equiv.Perm (Fin n)} {x r : Fin n}
    (hx : Active p x) (hr : BlockEnd p x r) (hxr : x < r) :
    p x < p r ∧ ∀ y, x < y → y < r → p y < p x := by
  classical
  have hgreater : ∃ j : ℕ, ∃ y : Fin n, y.val = j ∧ x < y ∧ p x < p y := by
    have h := hr.2.2 x le_rfl hxr
    unfold RightMax at h
    push Not at h
    obtain ⟨y, hxy, hval⟩ := h
    exact ⟨y.val, y, rfl, hxy, lt_of_le_of_ne hval (value_ne p hxy)⟩
  obtain ⟨s, hmin, hxs, hs⟩ := Nat.find_spec hgreater
  have hsmall (y : Fin n) (hxy : x < y) (hys : y < s) : p y < p x := by
    by_contra! hval
    have hgy := lt_of_le_of_ne hval (value_ne p hxy)
    have hle := Nat.find_min' hgreater ⟨y, rfl, hxy, hgy⟩
    change y.val < s.val at hys
    omega
  have hsmax : RightMax p s := by
    intro y hsy
    by_cases hy : p x < p y
    · exact hx s y hxs hsy hs hy
    · exact (le_of_not_gt hy).trans_lt hs
  have hend : BlockEnd p x s := by
    refine ⟨hxs.le, hsmax, ?_⟩
    intro y hxy hys hy
    have hval := hy s hys
    rcases eq_or_lt_of_le hxy with heq | hxy
    · subst y
      exact (not_lt_of_gt hs) hval
    · exact (not_lt_of_gt ((hsmall y hxy hys).trans hs)) hval
  rw [← blockEnd_unique hend hr]
  exact ⟨hs, hsmall⟩

/-- A previously active nonterminal remains active exactly when its old
block end is at or after the gap. Old block ends always stay active. -/
theorem active_insertMax_old_iff_blockEnd {p : Equiv.Perm (Fin n)} {x r : Fin n}
    (hr : BlockEnd p x r) (gap : Fin (n + 1)) :
    Active (insertMax p gap) (gap.succAbove x) ↔
      Active p x ∧ (x = r ∨ gap.val ≤ r.val) := by
  rw [active_insertMax_old_iff]
  refine and_congr_right (fun hx => ?_)
  by_cases heq : x = r
  · subst r
    constructor
    · exact fun _ => Or.inl rfl
    · rintro _ ⟨y, hxy, _, hval⟩
      exact (not_lt_of_gt (hr.2.1 y hxy)) hval
  · simp only [heq, false_or]
    have hxr := lt_of_le_of_ne hr.1 heq
    obtain ⟨hxrval, hfirst⟩ := active_blockEnd_first_greater hx hr hxr
    constructor
    · intro h
      exact le_of_not_gt (fun hrg => h ⟨r, hxr, hrg, hxrval⟩)
    · rintro h ⟨y, hxy, hyg, hval⟩
      exact (not_lt_of_gt (hfirst y hxy (Nat.lt_of_lt_of_le hyg h))) hval

theorem blockEnd_exists (p : Equiv.Perm (Fin n)) (x : Fin n) :
    ∃ r, BlockEnd p x r := by
  classical
  let ends := Finset.univ.filter fun r => x ≤ r ∧ RightMax p r
  have hlast : RightMax p ⟨n - 1, by have := x.isLt; omega⟩ := by
    intro y hy
    change n - 1 < y.val at hy
    have := y.isLt
    omega
  have hne : ends.Nonempty := by
    refine ⟨⟨n - 1, by have := x.isLt; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    exact ⟨by change x.val ≤ n - 1; have := x.isLt; omega, hlast⟩
  have hmin := (Finset.mem_filter.mp (ends.min'_mem hne)).2
  refine ⟨ends.min' hne, hmin.1, hmin.2, ?_⟩
  intro y hxy hy hright
  exact (not_lt_of_ge (ends.min'_le y
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy, hright⟩))) hy

theorem blockEnd_self {p : Equiv.Perm (Fin n)} {x : Fin n} (hx : RightMax p x) :
    BlockEnd p x x :=
  ⟨le_rfl, hx, fun _ hxy hy => (not_lt_of_ge hxy hy).elim⟩

theorem blockEnd_insertMax_at_iff (p : Equiv.Perm (Fin n)) (gap x : Fin (n + 1)) :
    BlockEnd (insertMax p gap) x gap ↔ x ≤ gap := by
  refine ⟨And.left, fun h => ⟨h, rightMax_insertMax_at p gap, ?_⟩⟩
  intro y _ hyg hy
  obtain ⟨y, rfl⟩ := Fin.exists_succAbove_eq (ne_of_lt hyg)
  exact (not_lt_of_ge ((rightMax_insertMax_old_iff p gap y).mp hy).1)
    ((lift_before gap y).mp hyg)

theorem blockEnd_insertMax_old_iff (p : Equiv.Perm (Fin n)) (gap : Fin (n + 1)) (x r : Fin n) :
    BlockEnd (insertMax p gap) (gap.succAbove x) (gap.succAbove r) ↔
      gap.val ≤ x.val ∧ BlockEnd p x r := by
  have hmono : StrictMono gap.succAbove := fun _ _ => (lift_lt_lift gap _ _).mpr
  constructor
  · intro hc
    have hrg := ((rightMax_insertMax_old_iff p gap r).mp hc.2.1).1
    have hxg : gap.val ≤ x.val := by
      by_contra! hxg
      exact hc.2.2 gap ((lift_before gap x).mpr hxg).le
        ((lift_after gap r).mpr hrg) (rightMax_insertMax_at p gap)
    refine ⟨hxg, (hmono.le_iff_le).mp hc.1,
      ((rightMax_insertMax_old_iff p gap r).mp hc.2.1).2, ?_⟩
    intro y hxy hyr hy
    exact hc.2.2 _ (hmono.monotone hxy) (hmono hyr)
      ((rightMax_insertMax_old_iff p gap y).mpr
        ⟨hxg.trans (show x.val ≤ y.val from hxy), hy⟩)
  · rintro ⟨hxg, hx⟩
    refine ⟨hmono.monotone hx.1, (rightMax_insertMax_old_iff p gap r).mpr
      ⟨hxg.trans (show x.val ≤ r.val from hx.1), hx.2.1⟩, ?_⟩
    intro y hxy hyr hy
    have hgy := ((lift_after gap x).mpr hxg).trans_le hxy
    obtain ⟨y, rfl⟩ := Fin.exists_succAbove_eq (ne_of_gt hgy)
    exact hx.2.2 y (hmono.le_iff_le.mp hxy) (hmono.lt_iff_lt.mp hyr)
      ((rightMax_insertMax_old_iff p gap y).mp hy).2

theorem active_insertMax_after_gap_iff (p : Equiv.Perm (Fin n)) (gap : Fin (n + 1))
    (x : Fin n) (hx : gap.val ≤ x.val) :
    Active (insertMax p gap) (gap.succAbove x) ↔ Active p x := by
  rw [active_insertMax_old_iff]
  refine ⟨And.left, fun ha => ⟨ha, ?_⟩⟩
  rintro ⟨y, hxy, hyg, _⟩
  change x.val < y.val at hxy
  omega

/-- The same permutation written with values 1 through n. -/
def word (p : Equiv.Perm (Fin n)) : List ℕ :=
  List.ofFn fun i => (p i).val + 1

private theorem word_perm_range (p : Equiv.Perm (Fin n)) :
    (word p).Perm (List.range' 1 n) := by
  have hnodup : (word p).Nodup := List.nodup_ofFn_ofInjective
    (fun _ _ h => p.injective (Fin.ext (Nat.add_right_cancel h)))
  rw [List.perm_ext_iff_of_nodup hnodup List.nodup_range']
  intro k
  simp only [word, List.mem_ofFn, List.mem_range'_1]
  constructor
  · rintro ⟨i, rfl⟩
    have := (p i).isLt
    omega
  · rintro ⟨hpos, hlt⟩
    let i : Fin n := ⟨k - 1, by omega⟩
    exact ⟨p.symm i, by rw [p.apply_symm_apply]; change k - 1 + 1 = k; omega⟩

/-- Literal 14-2-3 in a word, with the second entry forced to be at a+1. -/
def Literal1423 (w : List ℕ) : Prop :=
  ∃ (a c d : ℕ) (hac : a + 1 < c) (hcd : c < d) (hd : d < w.length),
    w[a]'(by omega) < w[c]'(by omega) ∧
      w[c]'(by omega) < w[d] ∧ w[d] < w[a + 1]'(by omega)

theorem literal_word_iff (p : Equiv.Perm (Fin n)) :
    Literal1423 (word p) ↔ Contains1423 p := by
  constructor
  · rintro ⟨a, c, d, hac, hcd, hd, hvac, hvcd, hvdb⟩
    have hd' : d < n := by simpa [word] using hd
    refine ⟨⟨a, by omega⟩, ⟨a + 1, by omega⟩, ⟨c, by omega⟩, ⟨d, hd'⟩,
      rfl, hac, hcd, ?_, ?_, ?_⟩
    · simpa only [word, List.getElem_ofFn, Nat.add_lt_add_iff_right, Fin.lt_def] using hvac
    · simpa only [word, List.getElem_ofFn, Nat.add_lt_add_iff_right, Fin.lt_def] using hvcd
    · simpa only [word, List.getElem_ofFn, Nat.add_lt_add_iff_right, Fin.lt_def] using hvdb
  · rintro ⟨a, b, c, d, hab, hbc, hcd, hvac, hvcd, hvdb⟩
    refine ⟨a.val, c.val, d.val, hab ▸ hbc, hcd, by simp [word], ?_, ?_, ?_⟩
    · simpa only [word, List.getElem_ofFn, Nat.add_lt_add_iff_right, Fin.lt_def] using hvac
    · simpa only [word, List.getElem_ofFn, Nat.add_lt_add_iff_right, Fin.lt_def] using hvcd
    · simpa only [word, List.getElem_ofFn, Nat.add_lt_add_iff_right, Fin.lt_def, hab] using hvdb

private theorem word_surjective {w : List ℕ} (hw : w.Perm (List.range' 1 n)) :
    ∃ p : Equiv.Perm (Fin n), word p = w := by
  have hlen : w.length = n := hw.length_eq.trans (by simp)
  have hval (i : Fin n) : 1 ≤ w[i.val]'(by omega) ∧ w[i.val]'(by omega) < 1 + n :=
    List.mem_range'_1.mp (hw.mem_iff.mp (List.getElem_mem (by omega)))
  let f (i : Fin n) : Fin n := ⟨w[i.val]'(by omega) - 1, by have := hval i; omega⟩
  have hf : Function.Injective f := by
    intro i j heq
    have hv := congrArg Fin.val heq
    change w[i.val]'(by omega) - 1 = w[j.val]'(by omega) - 1 at hv
    have hnodup := hw.nodup_iff.mpr List.nodup_range'
    apply Fin.ext
    apply List.Nodup.getElem_inj_iff hnodup |>.mp
    have hi := hval i
    have hj := hval j
    omega
  refine ⟨Equiv.ofBijective f ⟨hf, Finite.surjective_of_injective hf⟩, ?_⟩
  apply List.ext_getElem
  · simpa [word] using hlen.symm
  · intro i hi hit
    have hi' : i < n := by omega
    simp only [word, List.getElem_ofFn]
    change w[i]'hit - 1 + 1 = w[i]'hit
    have hpos : 1 ≤ w[i]'hit := (hval ⟨i, hi'⟩).1
    omega

private theorem word_getElem?_of_lt (p : Equiv.Perm (Fin n)) {i : ℕ} (hi : i < n) :
    (word p)[i]? = some ((p ⟨i, hi⟩).val + 1) := by
  rw [List.getElem?_eq_getElem (by simpa [word] using hi)]
  simp only [word, List.getElem_ofFn]

private theorem word_injective : Function.Injective (word (n := n)) := by
  intro p q he
  apply Equiv.ext
  intro i
  have hi := congrArg (fun w : List ℕ => w[i.val]?) he
  rw [word_getElem?_of_lt p i.isLt, word_getElem?_of_lt q i.isLt] at hi
  exact Fin.ext (Nat.add_right_cancel (Option.some.inj hi))

/-- The Fin permutation avoiders and the literal one-based word avoiders
are equivalent at every size. -/
noncomputable def literalAvoiderEquiv (n : ℕ) :
    {p : Equiv.Perm (Fin n) // Avoids1423 p} ≃
    {w : List ℕ // w.Perm (List.range' 1 n) ∧ ¬ Literal1423 w} := by
  refine Equiv.ofBijective (fun p => ⟨word p.val, word_perm_range p.val,
    fun h => p.property ((literal_word_iff p.val).mp h)⟩) ⟨?_, ?_⟩
  · intro p q he
    exact Subtype.ext (word_injective (congrArg Subtype.val he))
  · rintro ⟨w, hw, havoid⟩
    obtain ⟨p, rfl⟩ := word_surjective hw
    exact ⟨⟨p, fun h => havoid ((literal_word_iff p).mpr h)⟩, rfl⟩

/-- Active insertion sites are the front gap and the gaps after active
positions. -/
def LegalGap (p : Equiv.Perm (Fin n)) (gap : Fin (n + 1)) : Prop :=
  gap = 0 ∨ ∃ a : Fin n, gap = a.succ ∧ Active p a

theorem avoids_insertMax_iff (p : Equiv.Perm (Fin n)) (gap : Fin (n + 1)) :
    Avoids1423 (insertMax p gap) ↔ Avoids1423 p ∧ LegalGap p gap := by
  refine Fin.cases ?_ (fun a => ?_) gap
  · simp [avoids_insertMax_front_iff, LegalGap]
  · rw [avoids_insertMax_after_iff]
    simp [LegalGap]

@[simp] private theorem deleteMax_insertMax (p : Equiv.Perm (Fin n)) (gap : Fin (n + 1)) :
    deleteMax (insertMax p gap) = p := by
  let q := insertMax p gap
  have hg : q.symm (Fin.last n) = gap := q.symm_apply_eq.mpr (insertMax_at p gap).symm
  have he := insertMax_deleteMax q
  rw [hg] at he
  apply Equiv.ext
  intro i
  apply Fin.castSucc_injective _
  have h := congrArg (fun f : Equiv.Perm (Fin (n + 1)) => f (gap.succAbove i)) he
  simpa [q] using h

/-- Every avoider at the next level has a unique smaller avoider and legal
insertion gap. -/
def avoiderLevelEquiv (n : ℕ) :
    (Σ p : {p : Equiv.Perm (Fin n) // Avoids1423 p},
      {gap : Fin (n + 1) // LegalGap p.val gap}) ≃
    {q : Equiv.Perm (Fin (n + 1)) // Avoids1423 q} where
  toFun entry :=
    ⟨insertMax entry.1.val entry.2.val, (avoids_insertMax_iff _ _).mpr
      ⟨entry.1.property, entry.2.property⟩⟩
  invFun q :=
    ⟨⟨deleteMax q.val, avoids_deleteMax q.val q.property⟩,
      ⟨q.val.symm (Fin.last n), ((avoids_insertMax_iff _ _).mp
        (by simpa only [insertMax_deleteMax] using q.property)).2⟩⟩
  left_inv := by
    rintro ⟨⟨p, hp⟩, ⟨gap, hg⟩⟩
    have h : (insertMax p gap).symm (Fin.last n) = gap :=
      (insertMax p gap).symm_apply_eq.mpr (insertMax_at p gap).symm
    have lift_heq (u v : {p : Equiv.Perm (Fin n) // Avoids1423 p}) (he : u = v)
        (gu : {g : Fin (n + 1) // LegalGap u.val g})
        (gv : {g : Fin (n + 1) // LegalGap v.val g}) (hg' : gu.val = gv.val) :
        HEq gu gv := by
      subst v
      exact heq_of_eq (Subtype.ext hg')
    have hp' : (⟨deleteMax (insertMax p gap), avoids_deleteMax _ ((avoids_insertMax_iff p gap).mpr ⟨hp, hg⟩)⟩ :
        {p : Equiv.Perm (Fin n) // Avoids1423 p}) = ⟨p, hp⟩ :=
      Subtype.ext (deleteMax_insertMax p gap)
    exact Sigma.ext hp' (lift_heq _ _ hp' _ _ h)
  right_inv q := Subtype.ext (insertMax_deleteMax q.val)

end D5.S3.Combinatorics.Permutation.SemiBaxter.Insertion
