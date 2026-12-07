/- GID: D5/S3/Combinatorics/BigDescents/RemainingAvoidance
   generality: G
   mirror-B: none(waiver:covered-by-big-descent-distribution-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The exact frequencies for the eight remaining triples of forbidden patterns. -/

import D5.S3.Combinatorics.BigDescents.RemainingFibres
import Mathlib.Order.Interval.Set.Nat

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.BigDescents

open D5.S3.Combinatorics.Nonnesting

private theorem remainingV_right {n : ℕ} {l r : List ℕ}
    (hp : (l ++ 1 :: r).Perm (List.range' 1 n)) :
    (1 :: r).Pairwise (· < ·) ↔ r.Pairwise (· < ·) := by
  have hnd := hp.nodup_iff.mpr List.nodup_range'
  rw [List.pairwise_cons]
  refine ⟨And.right, fun hr => ⟨?_, hr⟩⟩
  intro a ha
  have hb := perm_mem_bounds hp a (by simp [ha])
  have hne := (List.pairwise_cons.mp (List.pairwise_append.mp hnd).2.1).1 a ha
  omega

/-- On a permutation, avoidance of 132 and 231 is equivalent to a decreasing
prefix up to the value 1 followed by an increasing suffix. -/
private theorem remainingV_iff {n : ℕ} {w : List ℕ} (hn : 0 < n)
    (hp : w.Perm (List.range' 1 n)) :
    (¬ NonnestingDefs.Occurs [1, 3, 2] w ∧ ¬ NonnestingDefs.Occurs [2, 3, 1] w) ↔
      ∃ l r : List ℕ, w = l ++ 1 :: r ∧ l.Pairwise (· > ·) ∧ r.Pairwise (· < ·) := by
  constructor
  · rintro ⟨h132, h231⟩
    have h1 : 1 ∈ w := hp.mem_iff.mpr (List.mem_range'_1.mpr (by omega))
    obtain ⟨l, r, rfl⟩ := List.append_of_mem h1
    have hnd := hp.nodup_iff.mpr List.nodup_range'
    have hndL := (List.pairwise_append.mp hnd).1
    have hndR := ((List.pairwise_append.mp hnd).2.1).of_cons
    have hb := perm_mem_bounds hp
    refine ⟨l, r, rfl, List.pairwise_of_forall_sublist ?_, List.pairwise_of_forall_sublist ?_⟩
    · intro a b hab
      have hne := hndL.forall_sublist hab
      by_contra hlt
      have ha := hb a (List.mem_append_left _ (hab.subset (by simp)))
      have hone : a ≠ 1 :=
        (List.pairwise_append.mp hnd).2.2 _ (hab.subset (by simp)) _ (by simp)
      apply h231
      exact occurs231.mpr ⟨1, a, b, by omega, by omega,
        hab.append (List.sublist_append_left [1] r)⟩
    · intro a b hab
      have hne := hndR.forall_sublist hab
      by_contra hlt
      have hb' := hb b (List.mem_append_right _ (List.mem_cons_of_mem _ (hab.subset (by simp))))
      have hone : 1 ≠ b := (List.pairwise_cons.mp (List.pairwise_append.mp hnd).2.1).1 _
        (hab.subset (by simp))
      apply h132
      exact occurs132.mpr ⟨1, b, a, by omega, by omega,
        List.sublist_append_of_sublist_right (hab.cons_cons 1)⟩
  · rintro ⟨l, r, rfl, hl, hr⟩
    have hr' := (remainingV_right hp).mpr hr
    have noPeak : ∀ a b c : ℕ, [a, b, c].Sublist (l ++ 1 :: r) → ¬ (a < b ∧ c < b) := by
      intro a b c hsub ⟨hab, hcb⟩
      rcases triple_split hsub with h | h | h | h
      · exact (Nat.lt_asymm hab (hl.forall_sublist (triple_pair_left h)))
      · exact (Nat.lt_asymm hab (hl.forall_sublist h.1))
      · exact (Nat.lt_asymm hcb (hr'.forall_sublist h.2))
      · exact (Nat.lt_asymm hcb (hr'.forall_sublist (triple_pair_right h)))
    exact ⟨fun h => by
      obtain ⟨a, b, c, hab, hbc, hs⟩ := occurs132.mp h
      exact noPeak a c b hs ⟨hab.trans hbc, hbc⟩,
      fun h => by
        obtain ⟨a, b, c, hab, hbc, hs⟩ := occurs231.mp h
        exact noPeak b c a hs ⟨hbc, hab.trans hbc⟩⟩

private theorem remainingV_sides {n : ℕ} {l r : List ℕ}
    (hp : (l ++ 1 :: r).Perm (List.range' 1 n)) :
    (l ++ [1]).Pairwise (· > ·) ↔ l.Pairwise (· > ·) := by
  have hnd := hp.nodup_iff.mpr List.nodup_range'
  have hbound := perm_mem_bounds hp
  simp only [List.pairwise_append, List.pairwise_singleton, true_and, List.mem_singleton,
    forall_eq]
  refine ⟨And.left, fun hl => ⟨hl, ?_⟩⟩
  intro a ha
  have hlo := hbound a (List.mem_append_left _ ha)
  have hne := (List.pairwise_append.mp hnd).2.2 a ha 1 (by simp)
  omega

private theorem remainingV_avoids123 {n : ℕ} {l r : List ℕ}
    (hp : (l ++ 1 :: r).Perm (List.range' 1 n))
    (hl : l.Pairwise (· > ·)) (hr : r.Pairwise (· < ·)) :
    (¬ NonnestingDefs.Occurs [1, 2, 3] (l ++ 1 :: r)) ↔ r.length ≤ 1 := by
  have hl' := (remainingV_sides hp).mpr hl
  have hr' := (remainingV_right hp).mpr hr
  constructor
  · intro hav
    cases r with
    | nil => simp
    | cons b r =>
      cases r with
      | nil => simp
      | cons c r =>
        exfalso
        apply hav
        refine occurs123.mpr ⟨1, b, c, hr'.forall_sublist ?_, hr.forall_sublist ?_, ?_⟩
        · exact List.sublist_append_left [1, b] (c :: r)
        · exact List.sublist_append_left [b, c] r
        · exact List.sublist_append_of_sublist_right (List.sublist_append_left [1,b,c] r)
  · intro hlen hocc
    obtain ⟨a, b, c, hab, hbc, hsub⟩ := occurs123.mp hocc
    have hsub' : [a, b, c].Sublist ((l ++ [1]) ++ r) := by simpa using hsub
    rcases triple_split hsub' with h | h | h | h
    · exact Nat.lt_asymm hab (hl'.forall_sublist (triple_pair_left h))
    · exact Nat.lt_asymm hab (hl'.forall_sublist h.1)
    · have := h.2.length_le
      simp at this
      omega
    · have := h.length_le
      simp at this
      omega

private theorem remainingV_avoids321 {n : ℕ} {l r : List ℕ}
    (hp : (l ++ 1 :: r).Perm (List.range' 1 n))
    (hl : l.Pairwise (· > ·)) (hr : r.Pairwise (· < ·)) :
    (¬ NonnestingDefs.Occurs [3, 2, 1] (l ++ 1 :: r)) ↔ l.length ≤ 1 := by
  have hl' := (remainingV_sides hp).mpr hl
  have hr' := (remainingV_right hp).mpr hr
  constructor
  · intro hav
    cases l with
    | nil => simp
    | cons c l =>
      cases l with
      | nil => simp
      | cons b l =>
        exfalso
        apply hav
        have hpair := List.sublist_append_left [c, b] l
        have hbpair : [b, 1].Sublist ((c :: b :: l) ++ [1]) :=
          (List.singleton_sublist.mpr (by simp : b ∈ c :: b :: l)).append (List.Sublist.refl [1])
        exact occurs321.mpr ⟨1, b, c, hl'.forall_sublist hbpair, hl.forall_sublist hpair,
          hpair.append (List.sublist_append_left [1] r)⟩
  · intro hlen hocc
    obtain ⟨a, b, c, hab, hbc, hsub⟩ := occurs321.mp hocc
    rcases triple_split hsub with h | h | h | h
    · have := h.length_le
      simp at this
      omega
    · have := h.1.length_le
      simp at this
      omega
    · exact Nat.lt_asymm hab (hr'.forall_sublist h.2)
    · exact Nat.lt_asymm hab (hr'.forall_sublist (triple_pair_right h))

private def rangeWithout (n a : ℕ) : List ℕ :=
  List.range' 1 (a - 1) ++ List.range' (a + 1) (n - a)

private theorem range_split {n a : ℕ} (ha : 1 ≤ a) (han : a ≤ n) :
    List.range' 1 n = List.range' 1 (a - 1) ++ a :: List.range' (a + 1) (n - a) := by
  have h := List.range'_append_1 (s := 1) (m := a - 1) (n := n - a + 1)
  rw [show 1 + (a - 1) = a by omega, show a - 1 + (n - a + 1) = n by omega,
    List.range'_succ] at h
  exact h.symm

private theorem cons_rangeWithout_perm {n a : ℕ} (ha : 1 ≤ a) (han : a ≤ n) :
    (a :: rangeWithout n a).Perm (List.range' 1 n) := by
  conv_rhs => rw [range_split ha han]
  exact List.perm_middle.symm

private theorem rangeWithout_increasing {n a : ℕ} (ha : 1 ≤ a) (han : a ≤ n) :
    (rangeWithout n a).Pairwise (· < ·) := by
  refine List.Pairwise.sublist ?_ (List.pairwise_lt_range' (s := 1) (n := n) 1)
  conv_rhs => rw [range_split ha han]
  exact (List.sublist_cons_self _ _).append_left _

private def v123Word (n a : ℕ) : List ℕ := (rangeWithout n a).reverse ++ [a]
private def v321Word (n a : ℕ) : List ℕ := a :: rangeWithout n a

private theorem v123Word_perm {n a : ℕ} (ha : 1 ≤ a) (han : a ≤ n) :
    (v123Word n a).Perm (List.range' 1 n) :=
  List.perm_append_comm.trans
    (((rangeWithout n a).reverse_perm.cons a).trans (cons_rangeWithout_perm ha han))

private theorem snoc_avoids {w : List ℕ} {x : ℕ} (hw : w.Pairwise (· > ·)) :
    ∀ p ∈ ([[1, 2, 3], [1, 3, 2], [2, 3, 1]] : List (List ℕ)),
      ¬ NonnestingDefs.Occurs p (w ++ [x]) := by
  have noRise : ∀ a b c : ℕ, [a, b, c].Sublist (w ++ [x]) → ¬ a < b := by
    intro a b c hs hab
    rcases triple_split hs with h | h | h | h
    · exact Nat.lt_asymm hab (hw.forall_sublist (triple_pair_left h))
    · exact Nat.lt_asymm hab (hw.forall_sublist h.1)
    · have := h.2.length_le
      simp at this
    · have := h.length_le
      simp at this
  intro p hp h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · obtain ⟨a, b, c, hab, _, hs⟩ := occurs123.mp h
    exact noRise a b c hs hab
  · obtain ⟨a, b, c, hab, hbc, hs⟩ := occurs132.mp h
    exact noRise a c b hs (hab.trans hbc)
  · obtain ⟨a, b, c, _, hbc, hs⟩ := occurs231.mp h
    exact noRise b c a hs hbc

private theorem cons_avoids {w : List ℕ} {x : ℕ} (hw : w.Pairwise (· < ·)) :
    ∀ p ∈ ([[3, 2, 1], [1, 3, 2], [2, 3, 1]] : List (List ℕ)),
      ¬ NonnestingDefs.Occurs p (x :: w) := by
  have noFall : ∀ a b c : ℕ, [a, b, c].Sublist ([x] ++ w) → ¬ c < b := by
    intro a b c hs hcb
    rcases triple_split hs with h | h | h | h
    · have := h.length_le
      simp at this
    · have := h.1.length_le
      simp at this
    · exact Nat.lt_asymm hcb (hw.forall_sublist h.2)
    · exact Nat.lt_asymm hcb (hw.forall_sublist (triple_pair_right h))
  intro p hp h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · obtain ⟨a, b, c, hab, _, hs⟩ := occurs321.mp h
    exact noFall c b a hs hab
  · obtain ⟨a, b, c, _, hbc, hs⟩ := occurs132.mp h
    exact noFall a c b hs hbc
  · obtain ⟨a, b, c, hab, hbc, hs⟩ := occurs231.mp h
    exact noFall b c a hs (hab.trans hbc)

private theorem v123Word_complete {n : ℕ} {w : List ℕ} (hn : 0 < n)
    (hp : w.Perm (List.range' 1 n))
    (hav : ∀ p ∈ ([[1, 2, 3], [1, 3, 2], [2, 3, 1]] : List (List ℕ)),
      ¬ NonnestingDefs.Occurs p w) :
    ∃ a ∈ Set.Icc 1 n, v123Word n a = w := by
  obtain ⟨l, r, rfl, hl, hr⟩ := (remainingV_iff hn hp).mp
    ⟨hav _ (by simp), hav _ (by simp)⟩
  have hlen := (remainingV_avoids123 hp hl hr).mp (hav _ (by simp))
  obtain ⟨front, a, he, hfront⟩ : ∃ front a, l ++ 1 :: r = front ++ [a] ∧
      front.Pairwise (· > ·) := by
    cases r with
    | nil => exact ⟨l, 1, rfl, hl⟩
    | cons a r =>
      have : r = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hlen; omega)
      subst r
      exact ⟨l ++ [1], a, by simp, (remainingV_sides hp).mpr hl⟩
  rw [he] at hp
  have ha := perm_mem_bounds hp a (by simp)
  refine ⟨a, ha, he.symm ▸ ?_⟩
  unfold v123Word
  have hperm := (List.perm_append_right_iff [a]).mp ((v123Word_perm ha.1 ha.2).trans hp.symm)
  have hdec : (rangeWithout n a).reverse.Pairwise (· > ·) :=
    List.pairwise_reverse.mpr (rangeWithout_increasing ha.1 ha.2)
  have heq := hperm.eq_of_pairwise (le := (· ≥ ·))
    (fun _ _ _ _ hab hba => Nat.le_antisymm hba hab)
    (hdec.imp (fun h => Nat.le_of_lt h)) (hfront.imp (fun h => Nat.le_of_lt h))
  rw [heq]

private theorem v321Word_complete {n : ℕ} {w : List ℕ} (hn : 0 < n)
    (hp : w.Perm (List.range' 1 n))
    (hav : ∀ p ∈ ([[3, 2, 1], [1, 3, 2], [2, 3, 1]] : List (List ℕ)),
      ¬ NonnestingDefs.Occurs p w) :
    ∃ a ∈ Set.Icc 1 n, v321Word n a = w := by
  obtain ⟨l, r, rfl, hl, hr⟩ := (remainingV_iff hn hp).mp
    ⟨hav _ (by simp), hav _ (by simp)⟩
  have hlen := (remainingV_avoids321 hp hl hr).mp (hav _ (by simp))
  obtain ⟨back, a, he, hback⟩ : ∃ back a, l ++ 1 :: r = a :: back ∧
      back.Pairwise (· < ·) := by
    cases l with
    | nil => exact ⟨r, 1, rfl, hr⟩
    | cons a l =>
      have : l = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hlen; omega)
      subst l
      exact ⟨1 :: r, a, rfl, (remainingV_right hp).mpr hr⟩
  rw [he] at hp
  have ha := perm_mem_bounds hp a (by simp)
  refine ⟨a, ha, he.symm ▸ ?_⟩
  unfold v321Word
  have hperm := ((cons_rangeWithout_perm ha.1 ha.2).trans hp.symm).cons_inv
  have heq := hperm.eq_of_pairwise (le := (· ≤ ·))
    (fun _ _ _ _ hab hba => Nat.le_antisymm hab hba)
    ((rangeWithout_increasing ha.1 ha.2).imp (fun h => Nat.le_of_lt h))
    (hback.imp (fun h => Nat.le_of_lt h))
  rw [heq]

private theorem bigDescents_v321Word {n a : ℕ} (hn : 2 ≤ n) (ha : 1 ≤ a) (han : a ≤ n) :
    bigDescents (v321Word n a) = if 2 < a then 1 else 0 := by
  have hsorted := rangeWithout_increasing ha han
  have h0 := bigDescents_lt_sorted hsorted
  by_cases hone : a = 1
  · subst a
    obtain ⟨m, hm⟩ : ∃ m, n - 1 = m + 1 := ⟨n - 2, by omega⟩
    have he : rangeWithout n 1 = 2 :: List.range' 3 m := by
      simp [rangeWithout, hm, List.range'_succ]
    unfold v321Word
    rw [he, bigDescents_cons_cons, ← he, h0]
    rfl
  · obtain ⟨m, hm⟩ : ∃ m, a - 1 = m + 1 := ⟨a - 2, by omega⟩
    have he : rangeWithout n a =
        1 :: (List.range' 2 m ++ List.range' (a + 1) (n - a)) := by
      simp [rangeWithout, hm, List.range'_succ]
    unfold v321Word
    rw [he, bigDescents_cons_cons, ← he, h0, Nat.zero_add]

private theorem bigDescents_reverse_without {n a : ℕ} (ha : 1 ≤ a) (han : a ≤ n) :
    bigDescents (rangeWithout n a).reverse = if 1 < a ∧ a < n then 1 else 0 := by
  by_cases h₁ : a = 1
  · subst a
    simpa [rangeWithout] using bigDescents_range_reverse 2 (n - 1)
  by_cases h₂ : a = n
  · subst a
    simpa [rangeWithout] using bigDescents_range_reverse 1 (n - 1)
  let low := List.range' 1 (a - 1)
  let high := List.range' (a + 1) (n - a)
  have hlow : low.reverse ≠ [] := by
    simp [low]; omega
  have hhigh : high.reverse ≠ [] := by
    simp [high]; omega
  have hlast : high.reverse.getLast hhigh = a + 1 := by simp [high]
  have hhead : low.reverse.head hlow = a - 1 := by
    simp [low]
  have he : low.reverse = (a - 1) :: low.reverse.tail := by
    exact hhead ▸ (List.cons_head_tail hlow).symm
  unfold rangeWithout
  rw [List.reverse_append]
  change bigDescents (high.reverse ++ low.reverse) = _
  conv_lhs => rw [he]
  rw [bigDescents_append_cons _ hhigh, hlast, ← he]
  have hh := bigDescents_range_reverse (a + 1) (n - a)
  have hl := bigDescents_range_reverse 1 (a - 1)
  change bigDescents high.reverse = 0 at hh
  change bigDescents low.reverse = 0 at hl
  rw [hh, hl, ite_eq_left (by omega), ite_eq_left (by omega)]

private theorem bigDescents_v123Word {n a : ℕ} (hn : 2 ≤ n) (ha : 1 ≤ a) (han : a ≤ n) :
    bigDescents (v123Word n a) = if 1 < a ∧ a < n then 1 else 0 := by
  have hlen : (rangeWithout n a).length = n - 1 := by
    simp [rangeWithout]; omega
  have hne : (rangeWithout n a).reverse ≠ [] := by
    intro h
    have hh := congrArg List.length h
    simp [hlen] at hh
    omega
  have hlast : (rangeWithout n a).reverse.getLast hne ≤ a + 1 := by
    rw [List.getLast_reverse]
    by_cases h : a = 1
    · subst a
      simp [rangeWithout]
    · obtain ⟨m, hm⟩ : ∃ m, a - 1 = m + 1 := ⟨a - 2, by omega⟩
      simp [rangeWithout, hm, List.range'_succ]
  unfold v123Word
  rw [bigDescents_append_cons _ hne, ite_eq_right (by omega), bigDescents_reverse_without ha han]
  rfl

private theorem remainingV123_ncard {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    (remainingFibre n k [[1, 2, 3], [1, 3, 2], [2, 3, 1]]).ncard =
      remainingFrequency n k := by
  rw [ncard_parametrized_fibre n k _ (v123Word n) (fun a => if 1 < a ∧ a < n then 1 else 0)
    (fun _ ha => v123Word_perm ha.1 ha.2)
    (fun _ ha => snoc_avoids (List.pairwise_reverse.mpr (rangeWithout_increasing ha.1 ha.2)))
    (fun _ ha => bigDescents_v123Word hn ha.1 ha.2)
    (fun {_ _} _ _ he => by
      have h := congrArg List.getLast? he
      simpa [v123Word, List.getLast?_append] using h)
    (fun _ => v123Word_complete (by omega))]
  exact ncard_weight_interior hn k

private theorem remainingV321_ncard {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    (remainingFibre n k [[3, 2, 1], [1, 3, 2], [2, 3, 1]]).ncard =
      remainingFrequency n k := by
  rw [ncard_parametrized_fibre n k _ (v321Word n) (fun a => if 2 < a then 1 else 0)
    (fun _ ha => cons_rangeWithout_perm ha.1 ha.2)
    (fun _ ha => cons_avoids (rangeWithout_increasing ha.1 ha.2))
    (fun _ ha => bigDescents_v321Word hn ha.1 ha.2)
    (fun {_ _} _ _ he => (List.cons.inj he).1)
    (fun _ => v321Word_complete (by omega))]
  exact ncard_weight_above_two hn k

private theorem letters_reverseComplement_basis (q s : List ℕ)
    (hq : q = [1, 2, 3] ∨ q = [3, 2, 1]) (hs : s = [2, 3, 1] ∨ s = [3, 1, 2]) :
    ∀ p ∈ [q, [1, 3, 2], s], NonnestingDefs.letters p = 3 ∧
      NonnestingDefs.letters (reverseComplement 3 p) = 3 ∧ ∀ a ∈ p, 1 ≤ a ∧ a ≤ 3 := by
  rcases hq with rfl | rfl <;> rcases hs with rfl | rfl <;>
    simp [NonnestingDefs.letters, reverseComplement]

private theorem remainingV123_reverseComplement_ncard {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    (remainingFibre n k [[1, 2, 3], [2, 1, 3], [3, 1, 2]]).ncard =
      remainingFrequency n k := by
  have h := remainingFibre_reverseComplement_ncard n k _
    (letters_reverseComplement_basis [1, 2, 3] [2, 3, 1] (Or.inl rfl) (Or.inl rfl))
  exact h.symm.trans (remainingV123_ncard hn k)

private theorem remainingV321_reverseComplement_ncard {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    (remainingFibre n k [[3, 2, 1], [2, 1, 3], [3, 1, 2]]).ncard =
      remainingFrequency n k := by
  have h := remainingFibre_reverseComplement_ncard n k _
    (letters_reverseComplement_basis [3, 2, 1] [2, 3, 1] (Or.inr rfl) (Or.inl rfl))
  exact h.symm.trans (remainingV321_ncard hn k)

private theorem triple_snoc {a b c x : ℕ} {w : List ℕ} (h : [a, b, c].Sublist (w ++ [x])) :
    [a, b, c].Sublist w ∨ ([a, b].Sublist w ∧ c = x) := by
  rcases triple_split h with h | h | h | h
  · exact Or.inl h
  · exact Or.inr ⟨h.1, by simpa using h.2⟩
  · have := h.2.length_le
    simp at this
  · have := h.length_le
    simp at this

private theorem pair_sublist_or_reverse {a b : ℕ} {w : List ℕ}
    (ha : a ∈ w) (hb : b ∈ w) (hne : a ≠ b) :
    [a, b].Sublist w ∨ [b, a].Sublist w := by
  induction w with
  | nil => simp at ha
  | cons x w ih =>
    rcases List.mem_cons.mp ha with he | haTail
    · subst x
      have hbTail := (List.mem_cons.mp hb).resolve_left hne.symm
      exact Or.inl ((List.singleton_sublist.mpr hbTail).cons_cons _)
    · rcases List.mem_cons.mp hb with he | hbTail
      · subst x
        have hsub : [a].Sublist w := List.singleton_sublist.mpr haTail
        exact Or.inr (hsub.cons_cons b)
      · exact (ih haTail hbTail).imp (fun h => h.cons _) (fun h => h.cons _)

/-- For a permutation, appending a value preserves avoidance of 132 and 312
precisely when the prefix avoids both and the appended value is an extremum. -/
private theorem remainingH_snoc_iff (w : List ℕ) (x : ℕ) (hnd : (w ++ [x]).Nodup) :
    (¬ NonnestingDefs.Occurs [1, 3, 2] (w ++ [x]) ∧
      ¬ NonnestingDefs.Occurs [3, 1, 2] (w ++ [x])) ↔
    (¬ NonnestingDefs.Occurs [1, 3, 2] w ∧ ¬ NonnestingDefs.Occurs [3, 1, 2] w) ∧
      ((∀ a ∈ w, a < x) ∨ ∀ a ∈ w, x < a) := by
  have hne : ∀ a ∈ w, a ≠ x := by
    intro a ha
    exact (List.pairwise_append.mp hnd).2.2 a ha x (by simp)
  constructor
  · rintro ⟨h132, h312⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro h
      obtain ⟨a, b, c, hab, hbc, hs⟩ := occurs132.mp h
      exact h132 (occurs132.mpr ⟨a, b, c, hab, hbc, List.sublist_append_of_sublist_left hs⟩)
    · rintro h
      obtain ⟨a, b, c, hab, hbc, hs⟩ := occurs312.mp h
      exact h312 (occurs312.mpr ⟨a, b, c, hab, hbc, List.sublist_append_of_sublist_left hs⟩)
    by_contra h
    push Not at h
    obtain ⟨⟨b, hb, hxb⟩, ⟨a, ha, hax⟩⟩ := h
    have hax' : a < x := by have := hne a ha; omega
    have hxb' : x < b := by have := hne b hb; omega
    have hpairs := pair_sublist_or_reverse ha hb (by omega : a ≠ b)
    rcases hpairs with h | h
    · exact h132 (occurs132.mpr ⟨a, x, b, hax', hxb', h.append (List.Sublist.refl [x])⟩)
    · exact h312 (occurs312.mpr ⟨a, x, b, hax', hxb', h.append (List.Sublist.refl [x])⟩)
  · rintro ⟨⟨h132, h312⟩, hside⟩
    have hnobetween : ∀ a b : ℕ, [a, b].Sublist w → ¬ (min a b < x ∧ x < max a b) := by
      intro a b hs hx
      have ha := hs.subset (by simp : a ∈ [a, b])
      have hb := hs.subset (by simp : b ∈ [a, b])
      rcases hside with h | h
      · have h1 := h a ha
        have h2 := h b hb
        omega
      · have h1 := h a ha
        have h2 := h b hb
        omega
    constructor
    · rintro h
      obtain ⟨a, b, c, hab, hbc, hs⟩ := occurs132.mp h
      rcases triple_snoc hs with hs | ⟨hpair, heq⟩
      · exact h132 (occurs132.mpr ⟨a, b, c, hab, hbc, hs⟩)
      · apply hnobetween a c hpair
        omega
    · rintro h
      obtain ⟨a, b, c, hab, hbc, hs⟩ := occurs312.mp h
      rcases triple_snoc hs with hs | ⟨hpair, heq⟩
      · exact h312 (occurs312.mpr ⟨a, b, c, hab, hbc, hs⟩)
      · apply hnobetween c a hpair
        omega

private def h321Word (n a : ℕ) : List ℕ :=
  List.range' 2 (a - 1) ++ 1 :: List.range' (a + 1) (n - a)

private theorem h321Word_perm {n a : ℕ} (ha : 1 ≤ a) (han : a ≤ n) :
    (h321Word n a).Perm (List.range' 1 n) := by
  unfold h321Word
  refine List.perm_middle.trans (List.Perm.of_eq ?_)
  have h := List.range'_append_1 (s := 2) (m := a - 1) (n := n - a)
  rw [show 2 + (a - 1) = a + 1 by omega, show a - 1 + (n - a) = n - 1 by omega] at h
  rw [h]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [List.range'_succ, Nat.add_sub_cancel]

private def avoidsH321 (w : List ℕ) : Prop :=
  ∀ p ∈ ([[3, 2, 1], [1, 3, 2], [3, 1, 2]] : List (List ℕ)), ¬ NonnestingDefs.Occurs p w

private theorem avoidsH321_iff (w : List ℕ) :
    avoidsH321 w ↔ (¬ NonnestingDefs.Occurs [3,2,1] w) ∧
      (¬ NonnestingDefs.Occurs [1,3,2] w ∧ ¬ NonnestingDefs.Occurs [3,1,2] w) := by
  simp [avoidsH321]

private theorem pairwise_increasing_of_avoids321_snoc_min {w : List ℕ} {x : ℕ}
    (hnd : w.Nodup) (hmin : ∀ a ∈ w, x < a)
    (hav : ¬ NonnestingDefs.Occurs [3, 2, 1] (w ++ [x])) :
    w.Pairwise (· < ·) := by
  apply List.pairwise_of_forall_sublist
  intro a b hs
  have hne := hnd.forall_sublist hs
  have hxb := hmin b (hs.subset (by simp))
  by_contra hab
  exact hav (occurs321.mpr ⟨x, b, a, hxb, by omega, hs.append (List.Sublist.refl [x])⟩)

private theorem avoidsH321_snoc_max {w : List ℕ} {x : ℕ}
    (hnd : (w ++ [x]).Nodup) (hmax : ∀ a ∈ w, a < x) :
    avoidsH321 (w ++ [x]) ↔ avoidsH321 w := by
  rw [avoidsH321_iff, avoidsH321_iff, remainingH_snoc_iff _ _ hnd]
  have h321 : NonnestingDefs.Occurs [3,2,1] (w ++ [x]) ↔ NonnestingDefs.Occurs [3,2,1] w := by
    rw [occurs321, occurs321]
    constructor
    · rintro ⟨a, b, c, hab, hbc, hs⟩
      rcases triple_snoc hs with hs | ⟨hpair, rfl⟩
      · exact ⟨a, b, c, hab, hbc, hs⟩
      · have := hmax b (hpair.subset (by simp))
        omega
    · rintro ⟨a, b, c, hab, hbc, hs⟩
      exact ⟨a, b, c, hab, hbc, List.sublist_append_of_sublist_left hs⟩
  have hside : (∀ a ∈ w, a < x) ∨ ∀ a ∈ w, x < a := Or.inl hmax
  rw [h321]
  simp only [hside, and_true]

private theorem avoidsH321_snoc_min {w : List ℕ} {x : ℕ}
    (hnd : (w ++ [x]).Nodup) (hmin : ∀ a ∈ w, x < a)
    (hsorted : w.Pairwise (· < ·)) :
    avoidsH321 (w ++ [x]) := by
  have h321 : ¬ NonnestingDefs.Occurs [3,2,1] (w ++ [x]) := by
    intro h
    obtain ⟨a, b, c, _, hbc, hs⟩ := occurs321.mp h
    rcases triple_snoc hs with hs | ⟨hpair, _⟩
    · exact Nat.lt_asymm hbc (hsorted.forall_sublist (triple_pair_left hs))
    · exact Nat.lt_asymm hbc (hsorted.forall_sublist hpair)
  have h132 : ¬ NonnestingDefs.Occurs [1,3,2] w := by
    intro h
    obtain ⟨_, _, _, _, hbc, hs⟩ := occurs132.mp h
    exact Nat.lt_asymm hbc (hsorted.forall_sublist (triple_pair_right hs))
  have h312 : ¬ NonnestingDefs.Occurs [3,1,2] w := by
    intro h
    obtain ⟨_, _, _, hab, hbc, hs⟩ := occurs312.mp h
    exact Nat.lt_asymm (hab.trans hbc) (hsorted.forall_sublist (triple_pair_left hs))
  exact (avoidsH321_iff _).mpr
    ⟨h321, (remainingH_snoc_iff _ _ hnd).mpr ⟨⟨h132, h312⟩, Or.inr hmin⟩⟩

private theorem range'_snoc (s m : ℕ) :
    List.range' s (m + 1) = List.range' s m ++ [s + m] := by
  rw [← List.range'_append_1 (s := s) (m := m) (n := 1)]
  rfl

private theorem h321Word_snoc_max {n a : ℕ} (ha : a ≤ n) :
    h321Word (n + 1) a = h321Word n a ++ [n + 1] := by
  unfold h321Word
  rw [show n + 1 - a = n - a + 1 by omega, range'_snoc]
  simp [show a + 1 + (n - a) = n + 1 by omega]

private theorem h321Word_avoids {n a : ℕ} (ha : 1 ≤ a) (han : a ≤ n) :
    avoidsH321 (h321Word n a) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : a = n + 1
    · subst a
      have he : h321Word (n + 1) (n + 1) = List.range' 2 n ++ [1] := by
        simp [h321Word]
      have hp := h321Word_perm ha han
      rw [he] at hp ⊢
      exact avoidsH321_snoc_min (hp.nodup_iff.mpr List.nodup_range')
        (fun x hx => by have := List.mem_range'_1.mp hx; omega) (List.pairwise_lt_range' 1)
    · have han' : a ≤ n := by omega
      rw [h321Word_snoc_max han']
      have hp := h321Word_perm ha han
      rw [h321Word_snoc_max han'] at hp
      apply (avoidsH321_snoc_max (hp.nodup_iff.mpr List.nodup_range') ?_).mpr (ih han')
      intro x hx
      have := perm_mem_bounds (h321Word_perm ha han') x hx
      omega

private theorem h321Word_complete {n : ℕ} (hn : 0 < n) {w : List ℕ}
    (hp : w.Perm (List.range' 1 n)) (hav : avoidsH321 w) :
    ∃ a ∈ Set.Icc 1 n, h321Word n a = w := by
  induction n generalizing w with
  | zero => omega
  | succ n ih =>
    cases w using List.reverseRecOn with
    | nil => have := hp.length_eq; simp at this
    | append_singleton w x =>
      have hb := perm_mem_bounds hp
      have hx := hb x (by simp)
      have hnd := hp.nodup_iff.mpr List.nodup_range'
      have hmixed := (remainingH_snoc_iff w x hnd).mp ((avoidsH321_iff _).mp hav).2
      have hperm : ∀ y, y ∈ List.range' 1 (n + 1) → y ≠ x → y ∈ w := by
        intro y hy hne
        have hy' := hp.mem_iff.mpr hy
        exact (List.mem_append.mp hy').resolve_right (by simpa using hne)
      rcases hmixed.2 with hmax | hmin
      · have he : x = n + 1 := by
          by_contra hne
          have hm := hmax _ (hperm (n + 1) (List.mem_range'_1.mpr (by omega)) (Ne.symm hne))
          omega
        subst x
        have hprefix : w.Perm (List.range' 1 n) := by
          rw [range'_snoc, Nat.add_comm 1 n] at hp
          exact (List.perm_append_right_iff [n + 1]).mp hp
        by_cases hn' : n = 0
        · subst n
          have hw : w = [] := by simpa using hprefix
          subst w
          exact ⟨1, by simp, rfl⟩
        · have hav' := (avoidsH321_snoc_max hnd hmax).mp hav
          obtain ⟨a, ha, rfl⟩ := ih (by omega) hprefix hav'
          exact ⟨a, ⟨ha.1, by have := ha.2; omega⟩, h321Word_snoc_max ha.2⟩
      · have he : x = 1 := by
          by_contra hne
          have hm := hmin 1 (hperm 1 (List.mem_range'_1.mpr (by omega)) (Ne.symm hne))
          omega
        subst x
        have hsorted := pairwise_increasing_of_avoids321_snoc_min
          (List.nodup_append.mp hnd).1 hmin ((avoidsH321_iff _).mp hav).1
        have hprefix : w.Perm (List.range' 2 n) := by
          rw [List.range'_succ] at hp
          exact (List.perm_append_comm.trans hp).cons_inv
        have hwe := hprefix.eq_of_pairwise (le := (· ≤ ·))
          (fun _ _ _ _ hab hba => Nat.le_antisymm hab hba)
          (hsorted.imp Nat.le_of_lt) (List.pairwise_le_range' 1)
        exact ⟨n + 1, ⟨by omega, le_rfl⟩, by simp [h321Word, hwe]⟩

private theorem h321Word_injOn (n : ℕ) : Set.InjOn (h321Word n) (Set.Icc 1 n) := by
  intro a ha b hb he
  have hidx (x : ℕ) : (h321Word n x).idxOf 1 = x - 1 := by
    have hnot : 1 ∉ List.range' 2 (x - 1) := by simp [List.mem_range'_1]
    simp [h321Word, List.idxOf_append, hnot]
  have h := congrArg (List.idxOf 1) he
  rw [hidx, hidx] at h
  have := ha.1
  have := hb.1
  omega

private theorem h321Word_eq_range {n : ℕ} (hn : 1 ≤ n) :
    h321Word n 1 = List.range' 1 n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [h321Word, List.range'_succ]

private theorem bigDescents_h321Word {n a : ℕ} (ha : 1 ≤ a) (han : a ≤ n) :
    bigDescents (h321Word n a) = if 2 < a then 1 else 0 := by
  by_cases he : a = 1
  · subst a
    rw [h321Word_eq_range han, bigDescents_lt_sorted (List.pairwise_lt_range' 1)]
    rfl
  · have hne : List.range' 2 (a - 1) ≠ [] := by simp; omega
    have hlast : (List.range' 2 (a - 1)).getLast hne = a := by
      simp
      omega
    have hs : (1 :: List.range' (a + 1) (n - a)).Pairwise (· < ·) := by
      apply List.pairwise_cons.mpr
      refine ⟨?_, List.pairwise_lt_range' 1⟩
      intro b hb
      have := List.mem_range'_1.mp hb
      omega
    unfold h321Word
    rw [bigDescents_append_cons _ hne, hlast, bigDescents_lt_sorted hs,
      bigDescents_lt_sorted (List.pairwise_lt_range' 1)]
    simp

private theorem bigDescents_one_cons (w : List ℕ) (hw : ∀ x ∈ w, 1 ≤ x) :
    bigDescents (1 :: w) = bigDescents w := by
  cases w with
  | nil => rfl
  | cons b bs =>
    have := hw b (by simp)
    rw [bigDescents_cons_cons, ite_eq_right (by omega), Nat.add_zero]

private theorem bigDescents_reverse_h321Word {n a : ℕ} (ha : 1 ≤ a) (han : a ≤ n) :
    bigDescents (h321Word n a).reverse = if 1 < a ∧ a < n then 1 else 0 := by
  by_cases he : a = 1
  · subst a
    simpa [h321Word_eq_range han] using bigDescents_range_reverse 1 n
  let front := List.range' (a + 1) (n - a)
  let back := List.range' 2 (a - 1)
  have hfront : bigDescents front.reverse = 0 := bigDescents_range_reverse _ _
  have hback : bigDescents back.reverse = 0 := bigDescents_range_reverse _ _
  have h1 : bigDescents (1 :: back.reverse) = 0 := by
    rw [bigDescents_one_cons, hback]
    intro x hx
    have := List.mem_range'_1.mp (List.mem_reverse.mp hx)
    omega
  have hform : (h321Word n a).reverse = front.reverse ++ 1 :: back.reverse := by
    simp [h321Word, front, back]
  rw [hform]
  by_cases htop : a = n
  · have hn : front.reverse = [] := by simp [front, htop]
    rw [hn, List.nil_append, h1, ite_eq_right (by omega)]
  · have hne : front.reverse ≠ [] := by simp [front]; omega
    have hlast : front.reverse.getLast hne = a + 1 := by simp [front]
    rw [bigDescents_append_cons _ hne, hlast, h1, hfront, ite_eq_left (by omega),
      ite_eq_left (by omega)]

private theorem remainingH321_ncard {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    (remainingFibre n k [[3, 2, 1], [1, 3, 2], [3, 1, 2]]).ncard =
      remainingFrequency n k := by
  rw [ncard_parametrized_fibre n k _ (h321Word n) (fun a => if 2 < a then 1 else 0)
    (fun _ ha => h321Word_perm ha.1 ha.2)
    (fun _ ha => h321Word_avoids ha.1 ha.2)
    (fun _ ha => bigDescents_h321Word ha.1 ha.2)
    (h321Word_injOn n)
    (fun _ => h321Word_complete (by omega))]
  exact ncard_weight_above_two hn k

private def complement (n : ℕ) (w : List ℕ) : List ℕ := w.map (fun a => n + 1 - a)

private theorem complement_perm {n : ℕ} {w : List ℕ} (hw : w.Perm (List.range' 1 n)) :
    (complement n w).Perm (List.range' 1 n) := by
  simpa [reverseComplement, complement] using reverseComplement_perm (w.reverse_perm.trans hw)

private theorem complement_involutive {n : ℕ} {w : List ℕ} (hw : w.Perm (List.range' 1 n)) :
    complement n (complement n w) = w := by
  simpa only [reverseComplement, ← List.map_reverse, List.reverse_reverse, complement] using
    reverseComplement_involutive_on n w (perm_mem_bounds hw)

private theorem bigDescents_complement {n : ℕ} {w : List ℕ} (hw : w.Perm (List.range' 1 n)) :
    bigDescents (complement n w) = bigDescents w.reverse := by
  simpa only [reverseComplement, List.reverse_reverse, complement] using
    reverseComplement_bigDescents (perm_mem_bounds (w.reverse_perm.trans hw))

private theorem occurs_complement_forward {n : ℕ} {pattern w : List ℕ}
    (hlen : NonnestingDefs.letters pattern = 3)
    (hlen' : NonnestingDefs.letters (complement 3 pattern) = 3)
    (hpattern : ∀ a ∈ pattern, 1 ≤ a ∧ a ≤ 3)
    (hw : ∀ a ∈ w, 1 ≤ a ∧ a ≤ n)
    (ho : NonnestingDefs.Occurs pattern w) :
    NonnestingDefs.Occurs (complement 3 pattern) (complement n w) := by
  rcases ho with ⟨x, hstep, hmem, hsub, _⟩
  rw [hlen] at hstep hmem
  let y := fun i : ℕ => n + 1 - x (4 - i)
  refine ⟨y, ?_, ?_, ?_, by simp⟩
  · rw [hlen']
    intro i hi hitop
    have hs := hstep (4 - (i + 1)) (by omega) (by omega)
    have hb := hw _ (hmem (4 - i) (by omega) (by omega))
    have he : 4 - (i + 1) + 1 = 4 - i := by omega
    rw [he] at hs
    dsimp [y]
    omega
  · rw [hlen']
    intro i hi hitop
    exact List.mem_map.mpr ⟨_, hmem (4 - i) (by omega) (by omega), rfl⟩
  · have hs := hsub.map (fun a => n + 1 - a)
    rw [List.map_map] at hs
    unfold complement
    rw [List.map_map]
    have hm : pattern.map (y ∘ (fun a => 3 + 1 - a)) =
        pattern.map ((fun a => n + 1 - a) ∘ x) := by
      apply List.map_congr_left
      intro a ha
      have h := hpattern a ha
      have he : 4 - (3 + 1 - a) = a := by omega
      simp [y, he]
    rw [hm]
    exact hs

private def avoidsH123 (w : List ℕ) : Prop :=
  ∀ p ∈ ([[1, 2, 3], [1, 3, 2], [3, 1, 2]] : List (List ℕ)), ¬ NonnestingDefs.Occurs p w

private theorem avoidsH123_complement_iff {n : ℕ} {w : List ℕ}
    (hp : w.Perm (List.range' 1 n)) : avoidsH123 (complement n w) ↔ avoidsH321 w := by
  have comp {p : List ℕ} := @occurs_complement_forward n p w
  have comp' {p : List ℕ} := @occurs_complement_forward n p (complement n w)
  have hb := perm_mem_bounds hp
  have hb' := perm_mem_bounds (complement_perm hp)
  have h123 : NonnestingDefs.Occurs [1,2,3] (complement n w) ↔ NonnestingDefs.Occurs [3,2,1] w := by
    refine ⟨fun h => ?_, fun h => comp rfl rfl (by decide) hb h⟩
    have hout := comp' rfl rfl (by decide) hb' h
    rwa [complement_involutive hp] at hout
  have h132 : NonnestingDefs.Occurs [1,3,2] (complement n w) ↔ NonnestingDefs.Occurs [3,1,2] w := by
    refine ⟨fun h => ?_, fun h => comp rfl rfl (by decide) hb h⟩
    have hout := comp' rfl rfl (by decide) hb' h
    rwa [complement_involutive hp] at hout
  have h312 : NonnestingDefs.Occurs [3,1,2] (complement n w) ↔ NonnestingDefs.Occurs [1,3,2] w := by
    refine ⟨fun h => ?_, fun h => comp rfl rfl (by decide) hb h⟩
    have hout := comp' rfl rfl (by decide) hb' h
    rwa [complement_involutive hp] at hout
  simp [avoidsH123, avoidsH321_iff, h123, h132, h312, and_comm]

private theorem remainingH123_ncard {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    (remainingFibre n k [[1, 2, 3], [1, 3, 2], [3, 1, 2]]).ncard =
      remainingFrequency n k := by
  have hperm (a : ℕ) (ha : a ∈ Set.Icc 1 n) := h321Word_perm ha.1 ha.2
  have hinj : Set.InjOn (complement n ∘ h321Word n) (Set.Icc 1 n) := by
    intro a ha b hb he
    apply h321Word_injOn n ha hb
    simpa only [Function.comp_apply, complement_involutive (hperm a ha),
      complement_involutive (hperm b hb)] using congrArg (complement n) he
  have hsurj (w : List ℕ) (hp : w.Perm (List.range' 1 n)) (hav : avoidsH123 w) :
      ∃ a ∈ Set.Icc 1 n, complement n (h321Word n a) = w := by
    have hcompl := complement_perm hp
    have h321 : avoidsH321 (complement n w) := (avoidsH123_complement_iff hcompl).mp
      (by simpa only [complement_involutive hp] using hav)
    obtain ⟨a, ha, he⟩ := h321Word_complete (by omega) hcompl h321
    exact ⟨a, ha, by rw [he, complement_involutive hp]⟩
  rw [ncard_parametrized_fibre n k _ (complement n ∘ h321Word n)
    (fun a => if 1 < a ∧ a < n then 1 else 0)
    (fun a ha => complement_perm (hperm a ha))
    (fun a ha => (avoidsH123_complement_iff (hperm a ha)).mpr (h321Word_avoids ha.1 ha.2))
    (fun a ha => (bigDescents_complement (hperm a ha)).trans (bigDescents_reverse_h321Word ha.1 ha.2))
    hinj hsurj]
  exact ncard_weight_interior hn k

private theorem remainingH123_reverseComplement_ncard {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    (remainingFibre n k [[1, 2, 3], [2, 1, 3], [2, 3, 1]]).ncard =
      remainingFrequency n k := by
  have h := remainingFibre_reverseComplement_ncard n k _
    (letters_reverseComplement_basis [1, 2, 3] [3, 1, 2] (Or.inl rfl) (Or.inr rfl))
  exact h.symm.trans (remainingH123_ncard hn k)

private theorem remainingH321_reverseComplement_ncard {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    (remainingFibre n k [[3, 2, 1], [2, 1, 3], [2, 3, 1]]).ncard =
      remainingFrequency n k := by
  have h := remainingFibre_reverseComplement_ncard n k _
    (letters_reverseComplement_basis [3, 2, 1] [3, 1, 2] (Or.inr rfl) (Or.inr rfl))
  exact h.symm.trans (remainingH321_ncard hn k)

private theorem ternary_perm_cases {p : List ℕ} (hp : p.Perm (List.range' 1 3)) :
    p ∈ ([[1, 2, 3], [3, 2, 1], [1, 3, 2], [2, 1, 3], [2, 3, 1], [3, 1, 2]] :
      List (List ℕ)) := by
  have hlen : p.length = 3 := by simpa using hp.length_eq
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c : ℕ, p = [a, b, c] := by
    cases p with
    | nil => simp at hlen
    | cons a p =>
      cases p with
      | nil => simp at hlen
      | cons b p =>
        cases p with
        | nil => simp at hlen
        | cons c p =>
          have hp : p = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
          subst p
          exact ⟨a, b, c, rfl⟩
  have ha := perm_mem_bounds hp a (by simp)
  have hb := perm_mem_bounds hp b (by simp)
  have hc := perm_mem_bounds hp c (by simp)
  have hnd := hp.nodup_iff.mpr List.nodup_range'
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnd
  have ha' : a = 1 ∨ a = 2 ∨ a = 3 := by omega
  have hb' : b = 1 ∨ b = 2 ∨ b = 3 := by omega
  have hc' : c = 1 ∨ c = 2 ∨ c = 3 := by omega
  rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl <;>
    rcases hc' with rfl | rfl | rfl <;> simp_all

/-- The eight bases in case R are obtained by taking exactly one member
from each of the three displayed pairs. -/
private theorem remainingBasis_shape (patterns : Set (List ℕ))
    (hdom : ∀ p ∈ patterns, p.Perm (List.range' 1 3))
    (hsize : 3 ≤ patterns.ncard)
    (hmono : ¬ ([1, 2, 3] ∈ patterns ∧ [3, 2, 1] ∈ patterns))
    (hskew : ¬ ([1, 3, 2] ∈ patterns ∧ [2, 1, 3] ∈ patterns))
    (hlayered : ¬ ([2, 3, 1] ∈ patterns ∧ [3, 1, 2] ∈ patterns)) :
    ∃ q r s : List ℕ, (q = [1, 2, 3] ∨ q = [3, 2, 1]) ∧
      (r = [1, 3, 2] ∨ r = [2, 1, 3]) ∧ (s = [2, 3, 1] ∨ s = [3, 1, 2]) ∧
      patterns = {q, r, s} := by
  classical
  let choose (a b : List ℕ) := if a ∈ patterns then a else b
  have hchoose (a b : List ℕ) : choose a b = a ∨ choose a b = b := by
    unfold choose
    split <;> simp
  have heq (a b : List ℕ) (hpair : ¬ (a ∈ patterns ∧ b ∈ patterns))
      (p : List ℕ) (hp : p ∈ patterns) (hmem : p = a ∨ p = b) : p = choose a b := by
    unfold choose
    rcases hmem with rfl | rfl
    · rw [ite_eq_left hp]
    · rw [ite_eq_right (fun h => hpair ⟨h, hp⟩)]
  let q := choose [1, 2, 3] [3, 2, 1]
  let r := choose [1, 3, 2] [2, 1, 3]
  let s := choose [2, 3, 1] [3, 1, 2]
  refine ⟨q, r, s, hchoose _ _, hchoose _ _, hchoose _ _, ?_⟩
  have hsub : patterns ⊆ {q, r, s} := by
    intro p hp
    have hc := ternary_perm_cases (hdom p hp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    change p = q ∨ p = r ∨ p = s
    rcases hc with h | h | h | h | h | h
    · exact Or.inl (heq _ _ hmono p hp (Or.inl h))
    · exact Or.inl (heq _ _ hmono p hp (Or.inr h))
    · exact Or.inr (Or.inl (heq _ _ hskew p hp (Or.inl h)))
    · exact Or.inr (Or.inl (heq _ _ hskew p hp (Or.inr h)))
    · exact Or.inr (Or.inr (heq _ _ hlayered p hp (Or.inl h)))
    · exact Or.inr (Or.inr (heq _ _ hlayered p hp (Or.inr h)))
  apply Set.eq_of_subset_of_ncard_le hsub
  exact (Set.ncard_insert_le _ _).trans <| (Nat.add_le_add_right
    ((Set.ncard_insert_le _ _).trans (by simp : ({s} : Set (List ℕ)).ncard + 1 ≤ 2)) 1).trans hsize

/-- Exact case R frequencies for every length and every eligible source basis. -/
theorem remaining_case_R_ncard (n k : ℕ) (patterns : Set (List ℕ))
    (hdom : ∀ p ∈ patterns, p.Perm (List.range' 1 3))
    (hsize : 3 ≤ patterns.ncard)
    (hmono : ¬ ([1, 2, 3] ∈ patterns ∧ [3, 2, 1] ∈ patterns))
    (hskew : ¬ ([1, 3, 2] ∈ patterns ∧ [2, 1, 3] ∈ patterns))
    (hlayered : ¬ ([2, 3, 1] ∈ patterns ∧ [3, 1, 2] ∈ patterns)) :
    ({w : List ℕ | w.Perm (List.range' 1 n) ∧
      (∀ p ∈ patterns, ¬ NonnestingDefs.Occurs p w) ∧ bigDescents w = k}).ncard =
      if n ≤ 1 then (if k = 0 then 1 else 0) else remainingFrequency n k := by
  obtain ⟨q, r, s, hq, hr, hs, rfl⟩ := remainingBasis_shape patterns hdom hsize hmono hskew hlayered
  have hf : {w : List ℕ | w.Perm (List.range' 1 n) ∧
      (∀ p ∈ ({q, r, s} : Set (List ℕ)), ¬ NonnestingDefs.Occurs p w) ∧ bigDescents w = k} =
      remainingFibre n k [q, r, s] := by
    ext w
    simp [remainingFibre]
  rw [hf]
  by_cases hn : n ≤ 1
  · rw [ite_eq_left hn]
    apply remainingFibre_ncard_small hn
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · rcases hq with rfl | rfl <;> decide
    · rcases hr with rfl | rfl <;> decide
    · rcases hs with rfl | rfl <;> decide
  · rw [ite_eq_right hn]
    have hn' : 2 ≤ n := by omega
    rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;> rcases hs with rfl | rfl
    · exact remainingV123_ncard hn' k
    · exact remainingH123_ncard hn' k
    · exact remainingH123_reverseComplement_ncard hn' k
    · exact remainingV123_reverseComplement_ncard hn' k
    · exact remainingV321_ncard hn' k
    · exact remainingH321_ncard hn' k
    · exact remainingH321_reverseComplement_ncard hn' k
    · exact remainingV321_reverseComplement_ncard hn' k

end D5.S3.Combinatorics.BigDescents
