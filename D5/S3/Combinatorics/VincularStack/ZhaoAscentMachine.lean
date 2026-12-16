/- GID: D5/S3/Combinatorics/VincularStack/ZhaoAscentMachine
   generality: G
   mirror-B: D5/B/S3/Combinatorics/VincularStack/ZhaoAscentMachine
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: The two restricted stack guards force descending output whenever sorting succeeds. -/

import Mathlib.Data.List.Sort
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.ByContra
import Mathlib.Data.List.TakeWhile
import D5.S3.Combinatorics.VincularStack.AdjacentPeakMachine

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.VincularStack.ZhaoAscentEnumeration

open Finset

/-- Does x form a 1-32 with an adjacent descent in the stack below it? -/
def descentAbove (x : ℕ) : List ℕ → Bool
  | [] => false
  | [_] => false
  | y :: z :: rest => decide (x < z ∧ z < y) || descentAbove x (z :: rest)

/-- The two guards in Zhao's first stack, read top to bottom. -/
def blocks (x : ℕ) : List ℕ → Bool
  | [] => false
  | y :: rest =>
    descentAbove x (y :: rest) || (decide (x < y) && rest.any (fun z => decide (y < z)))

def push (x : ℕ) : List ℕ → List ℕ × List ℕ
  | [] => ([], [x])
  | y :: rest =>
    if blocks x (y :: rest) then
      let (popped, next) := push x rest
      (y :: popped, next)
    else ([], x :: y :: rest)

def output : List ℕ → List ℕ → List ℕ
  | [], stack => stack
  | x :: unread, stack =>
    let (popped, next) := push x stack
    popped ++ output unread next

/-- All pops precede x, and the surviving stack is a suffix of the old stack. -/
theorem push_split (x : ℕ) (stack : List ℕ) :
    ∃ popped suffix, (push x stack = (popped, x :: suffix)) ∧
      stack = popped ++ suffix ∧ blocks x suffix = false := by
  induction stack with
  | nil => exact ⟨[], [], rfl, rfl, rfl⟩
  | cons y rest ih =>
    by_cases h : blocks x (y :: rest) = true
    · obtain ⟨popped, suffix, hp, hs, hb⟩ := ih
      refine ⟨y :: popped, suffix, ?_, ?_, hb⟩
      · simp [push, h, hp]
      · simp [hs]
    · exact ⟨[], y :: rest, by simp [push, h], rfl, by simpa using h⟩

@[simp] private theorem blocks_singleton (x b : ℕ) : blocks x [b] = false := by
  simp [blocks, descentAbove]

theorem push_bottom (x b : ℕ) (body : List ℕ) :
    ∃ popped suffix, push x (body ++ [b]) = (popped, x :: suffix ++ [b]) ∧
      body = popped ++ suffix ∧ blocks x (suffix ++ [b]) = false := by
  induction body with
  | nil => exact ⟨[], [], by simp [push], rfl, blocks_singleton _ _⟩
  | cons y rest ih =>
    by_cases h : blocks x (y :: (rest ++ [b])) = true
    · obtain ⟨popped, suffix, hp, hs, hb⟩ := ih
      refine ⟨y :: popped, suffix, ?_, ?_, hb⟩
      · simp [push, h, hp]
      · simp [hs]
    · exact ⟨[], y :: rest, by simp [push, h], rfl, by simpa using h⟩

/-- Existing stack letters retain their relative output order. -/
private theorem stack_sublist_output (input stack : List ℕ) : stack.Sublist (output input stack) := by
  induction input generalizing stack with
  | nil => exact List.Sublist.refl _
  | cons x unread ih =>
    obtain ⟨popped, next, hp, hs, _⟩ := push_split x stack
    simp only [output, hp]
    rw [hs]
    exact List.Sublist.append (List.Sublist.refl _) ((List.sublist_cons_self x next).trans (ih _))

theorem output_perm (input stack : List ℕ) : (output input stack).Perm (input ++ stack) := by
  induction input generalizing stack with
  | nil => simp [output]
  | cons x unread ih =>
    obtain ⟨popped, suffix, hp, hs, _⟩ := push_split x stack
    rw [output, hp, hs]
    refine (List.Perm.append_left popped (ih (x :: suffix))).trans ?_
    rw [← List.append_assoc]
    apply List.perm_middle.trans
    apply List.Perm.cons
    change (popped ++ unread ++ suffix).Perm (unread ++ (popped ++ suffix))
    rw [← List.append_assoc]
    exact List.perm_append_comm.append_right _

theorem output_bottom (input body : List ℕ) (b : ℕ) :
    ∃ front, output input (body ++ [b]) = front ++ [b] := by
  induction input generalizing body with
  | nil => exact ⟨body, rfl⟩
  | cons x unread ih =>
    obtain ⟨popped, suffix, hp, _, _⟩ := push_bottom x b body
    obtain ⟨front, hf⟩ := ih (x :: suffix)
    refine ⟨popped ++ front, ?_⟩
    rw [output, hp, List.append_assoc]
    exact congrArg (popped ++ ·) hf

def Avoids231 (word : List ℕ) : Prop :=
  ∀ ⦃x y z : ℕ⦄, z < x → x < y → ¬ [x, y, z].Sublist word

theorem Avoids231.sublist {s t : List ℕ} (h : Avoids231 t) (hst : s.Sublist t) :
    Avoids231 s := by
  intro x y z hzx hxy hsub
  exact h hzx hxy (hsub.trans hst)

theorem descentAbove_cons (x y : ℕ) (rest : List ℕ) :
    descentAbove x (y :: rest) =
      ((rest.head?.any fun z => decide (x < z ∧ z < y)) || descentAbove x rest) := by
  cases rest <;> rfl

/-- A list of entries above x with a smaller last than first must contain a descent. -/
private theorem descentAbove_of_endpoints {x y b : ℕ} {rest : List ℕ}
    (hall : ∀ z ∈ y :: rest ++ [b], x < z) (hby : b < y) :
    descentAbove x (y :: rest ++ [b]) = true := by
  induction rest generalizing y with
  | nil =>
    have hxb := hall b (by simp)
    simp [descentAbove, hxb, hby]
  | cons z rest ih =>
    have hxz := hall z (by simp)
    by_cases hzy : z < y
    · simp [List.cons_append, descentAbove, hxz, hzy]
    · have hbz : b < z := by omega
      have htail := ih (y := z) (fun w hw => hall w (List.mem_cons_of_mem _ hw)) hbz
      change descentAbove x (z :: (rest ++ [b])) = true at htail
      simp [List.cons_append, descentAbove, htail]

/-- In an accepting run, a new stack head is larger than its neighbour above the bottom. -/
private theorem push_head_gt {x y b : ℕ} {rest : List ℕ}
    (hd : (x :: y :: rest ++ [b]).Nodup)
    (hguard : blocks x (y :: rest ++ [b]) = false)
    (havoid : Avoids231 (x :: y :: rest ++ [b])) : y < x := by
  have hxy_ne : x ≠ y := fun h => (List.nodup_cons.mp hd).1 (by simp [h])
  by_contra! hxy
  have hlt : x < y := by omega
  have hyb_ne : y ≠ b := by
    intro he
    exact (List.nodup_cons.mp (List.nodup_cons.mp hd).2).1 (by simp [he])
  rcases lt_or_gt_of_ne hyb_ne with hyb | hby
  · have hb : (rest ++ [b]).any (fun z => decide (y < z)) = true := by
      simp [hyb]
    have hguard' : blocks x (y :: (rest ++ [b])) = false := hguard
    simp [blocks, hlt, hb] at hguard'
  · have hall : ∀ z ∈ y :: rest ++ [b], x < z := by
      intro z hz
      have hxz : x ≠ z := fun he => (List.nodup_cons.mp hd).1 (he ▸ hz)
      by_contra! hzx
      have hstrict : z < x := by omega
      have hz' : z ∈ rest ++ [b] := by
        rcases List.mem_cons.mp (show z ∈ y :: (rest ++ [b]) from hz) with he | hm
        · omega
        · exact hm
      exact havoid hstrict hlt ((List.singleton_sublist.mpr hz').cons_cons y |>.cons_cons x)
    have hdesc := descentAbove_of_endpoints hall hby
    have hdesc' : descentAbove x (y :: (rest ++ [b])) = true := hdesc
    have hguard' : blocks x (y :: (rest ++ [b])) = false := hguard
    simp [blocks, hdesc'] at hguard'

theorem push_accepted_preserves_dec {input body : List ℕ} {x b : ℕ}
    (hn : ((x :: input) ++ body ++ [b]).Nodup)
    (hdec : body.Pairwise (· > ·))
    (havoid : Avoids231 (output (x :: input) (body ++ [b]))) :
    ∃ popped suffix, push x (body ++ [b]) = (popped, x :: suffix ++ [b]) ∧
      body = popped ++ suffix ∧ (x :: suffix).Pairwise (· > ·) := by
  obtain ⟨popped, suffix, hp, he, hb⟩ := push_bottom x b body
  refine ⟨popped, suffix, hp, he, ?_⟩
  have hsub : ((x :: suffix) ++ [b]).Sublist (output (x :: input) (body ++ [b])) := by
    rw [output, hp]
    exact (stack_sublist_output input _).trans (List.sublist_append_right popped _)
  have hnod : ((x :: suffix) ++ [b]).Nodup := hsub.nodup
    ((output_perm _ _).nodup_iff.mpr (by simpa [List.append_assoc] using hn))
  have hsDec : suffix.Pairwise (· > ·) :=
    hdec.sublist (he ▸ List.sublist_append_right popped suffix)
  cases suffix with
  | nil => simp
  | cons y rest =>
    have hyx := push_head_gt hnod hb (havoid.sublist hsub)
    apply List.pairwise_cons.mpr
    refine ⟨?_, hsDec⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hr
    · exact hyx
    · exact lt_trans ((List.pairwise_cons.mp hsDec).1 z hr) hyx

/-- A pop that removes the last blocker must remove a letter greater than the input. -/
private theorem last_blocker_gt {x y : ℕ} {stack : List ℕ}
    (hy : blocks x (y :: stack) = true) (hs : blocks x stack = false) : x < y := by
  by_contra! hyx
  cases stack with
  | nil => simp at hy
  | cons z rest =>
    have haway : descentAbove x (z :: rest) = false := by
      have hh : (descentAbove x (z :: rest) ||
          (decide (x < z) && rest.any (fun w => decide (z < w)))) = false := hs
      exact (Bool.or_eq_false_iff.mp hh).1
    have hn : ¬(x < z ∧ z < y) := by omega
    change descentAbove x (y :: z :: rest) ||
      (decide (x < y) && (z :: rest).any (fun w => decide (y < w))) = true at hy
    have hxy : ¬x < y := by omega
    simp [descentAbove, haway, hn, hxy] at hy

theorem push_last_blocker {x y : ℕ} {front suffix : List ℕ}
    (hp : push x (front ++ y :: suffix) = (front ++ [y], x :: suffix)) :
    blocks x (y :: suffix) = true ∧ blocks x suffix = false := by
  induction front with
  | nil =>
    simp only [List.nil_append] at hp
    by_cases hh : blocks x (y :: suffix) = true
    · refine ⟨hh, ?_⟩
      have hp' : push x suffix = ([], x :: suffix) := by
        obtain ⟨popped, next, hnext, _, _⟩ := push_split x suffix
        simpa [push, hh, hnext] using hp
      obtain ⟨popped, next, hnext, hs, hb⟩ := push_split x suffix
      rw [hnext] at hp'
      obtain ⟨rfl, rfl⟩ := show popped = [] ∧ next = suffix by simpa using hp'
      exact hb
    · simp [push, hh] at hp
  | cons z front ih =>
    by_cases hh : blocks x (z :: (front ++ y :: suffix)) = true
    · obtain ⟨popped, next, hnext, _, _⟩ := push_split x (front ++ y :: suffix)
      have hp' : push x (front ++ y :: suffix) = (front ++ [y], x :: suffix) := by
        rw [hnext]
        simpa [push, List.cons_append, hh, hnext] using hp
      exact ih hp'
    · simp [push, List.cons_append, hh] at hp

theorem avoids231_of_descending_prefix (front : List ℕ) (b : ℕ)
    (hdec : front.Pairwise (· > ·)) : Avoids231 (front ++ [b]) := by
  intro x y z hzx hxy hsub
  induction front with
  | nil =>
    have hlen := hsub.length_le
    simp at hlen
  | cons w front ih =>
    rw [List.cons_append] at hsub
    cases hsub with
    | cons _ hsub => exact ih (List.pairwise_cons.mp hdec).2 hsub
    | cons_cons hsub =>
      rename_i hyz
      rw [List.sublist_append_iff] at hyz
      rcases hyz with ⟨l₁,l₂,h,h₁,h₂⟩
      have hl : 0 < l₁.length := by
        have hsum := congrArg List.length h
        have hlen := h₂.length_le
        simp at hsum hlen
        omega
      have hm : y ∈ front := by
        cases l₁ with
        | nil => simp at hl
        | cons a l₁ =>
          have he : y = a := by simpa using congrArg List.head? h
          exact he ▸ (h₁.subset (by simp))
      exact (not_lt_of_ge ((List.pairwise_cons.mp hdec).1 y hm).le) hxy

/-- An accepting run with a descending stack body emits a descending prefix. -/
theorem output_accepted_descending (input body : List ℕ) (b : ℕ)
    (hn : (input ++ body ++ [b]).Nodup) (hd : body.Pairwise (· > ·))
    (ha : Avoids231 (output input (body ++ [b]))) :
    ∃ front, output input (body ++ [b]) = front ++ [b] ∧
      front.Pairwise (· > ·) := by
  induction input generalizing body with
  | nil => exact ⟨body, rfl, hd⟩
  | cons x unread ih =>
    obtain ⟨popped, suffix, hp, hs, hdnext⟩ := push_accepted_preserves_dec hn hd ha
    have hout : output (x :: unread) (body ++ [b]) =
        popped ++ output unread ((x :: suffix) ++ [b]) := by rw [output, hp]
    have htail : (output unread ((x :: suffix) ++ [b])).Sublist
        (output (x :: unread) (body ++ [b])) := by
      rw [hout]
      exact List.sublist_append_right _ _
    have hnout : (output (x :: unread) (body ++ [b])).Nodup :=
      (output_perm _ _).nodup_iff.mpr (by simpa [List.append_assoc] using hn)
    have hnnext : (unread ++ (x :: suffix) ++ [b]).Nodup := by
      simpa [List.append_assoc] using (output_perm unread ((x :: suffix) ++ [b])).nodup_iff.mp
        (htail.nodup hnout)
    obtain ⟨front, hf, hdf⟩ := ih (x :: suffix) hnnext hdnext (ha.sublist htail)
    have hwhole : output (x :: unread) (body ++ [b]) = (popped ++ front) ++ [b] := by
      rw [hout, hf, List.append_assoc]
    refine ⟨popped ++ front, hwhole, ?_⟩
    have hdp : popped.Pairwise (· > ·) := hd.sublist (hs ▸ List.sublist_append_left _ _)
    refine List.pairwise_append.mpr ⟨hdp, hdf, ?_⟩
    intro y hy z hz
    by_contra! hyz
    have hnod := (List.sublist_append_left (popped ++ front) [b]).nodup (hwhole ▸ hnout)
    have hyzNe : y ≠ z := by
      intro he
      subst z
      exact (List.nodup_append.mp hnod).2.2 y hy y hz rfl
    have hyzlt : y < z := by omega
    have hpne : popped ≠ [] := by rintro rfl; simp at hy
    obtain ⟨p, w, rfl⟩ : ∃ p w, popped = p ++ [w] := by
      exact ⟨popped.dropLast, popped.getLast hpne, (List.dropLast_append_getLast hpne).symm⟩
    have hwy : w ≤ y := by
      rcases List.mem_append.mp hy with hy | hy
      · exact ((List.pairwise_append.mp hdp).2.2 y hy w (by simp)).le
      · have he : y = w := by simpa using hy
        exact he.ge
    have hxin : x ∈ front := by
      have hxnext : x ∈ output unread ((x :: suffix) ++ [b]) :=
        (output_perm _ _).mem_iff.mpr (by simp)
      rw [hf] at hxnext
      rcases List.mem_append.mp hxnext with hx | hb
      · exact hx
      · have hxb : x = b := by simpa using hb
        subst x
        exact ((List.nodup_cons.mp (show (b :: (unread ++ body ++ [b])).Nodup from hn)).1
          (by simp)).elim
    have hbx : x < w := by
      have hp' : push x (p ++ w :: (suffix ++ [b])) =
          (p ++ [w], x :: (suffix ++ [b])) := by
        simpa only [hs, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using hp
      exact last_blocker_gt (push_last_blocker hp').1 (push_last_blocker hp').2
    have hxz : x < z := by omega
    obtain ⟨before, after, hfa⟩ := List.mem_iff_append.mp hxin
    have hzb : z ∈ before := by
      rw [hfa] at hz hdf
      rcases List.mem_append.mp hz with hz | hz
      · exact hz
      · rcases List.mem_cons.mp hz with he | hz
        · omega
        · have h := (List.pairwise_cons.mp (List.pairwise_append.mp hdf).2.1).1 z hz
          omega
    have hzx : [z,x].Sublist front := by
      rw [hfa]
      exact List.Sublist.append (List.singleton_sublist.mpr hzb) (by simp)
    have hyzx : [y,z,x].Sublist ((p ++ [w]) ++ front) :=
      List.Sublist.append (List.singleton_sublist.mpr hy) hzx
    exact ha (hbx.trans_le hwy) hyzlt (by
      rw [hwhole]
      exact hyzx.trans (List.sublist_append_left _ _))

theorem output_avoids_iff_descending (input : List ℕ) (b : ℕ)
    (hn : (b :: input).Nodup) :
    Avoids231 (output (b :: input) []) ↔
      ∃ front, output (b :: input) [] = front ++ [b] ∧ front.Pairwise (· > ·) := by
  have he : output (b :: input) [] = output input [b] := by simp [output, push]
  constructor
  · intro h
    rw [he] at h ⊢
    have hn' : (input ++ [] ++ [b]).Nodup := by
      have hmove : (input ++ [] ++ [b]).Perm (b :: input) := by
        simp
      exact hmove.nodup_iff.mpr hn
    exact output_accepted_descending input [] b hn' (by simp) h
  · rintro ⟨front, hf, hd⟩
    rw [hf]
    exact avoids231_of_descending_prefix front b hd

private theorem descentAbove_false_of_le {x : ℕ} {s : List ℕ} (h : ∀ y ∈ s, y ≤ x) :
    descentAbove x s = false := by
  induction s with
  | nil => rfl
  | cons y s ih =>
    rw [descentAbove_cons, ih (fun z hz => h z (List.mem_cons_of_mem _ hz))]
    cases s with
    | nil => rfl
    | cons z s =>
      have hz := h z (by simp)
      simp [not_lt_of_ge hz]

/-- If the head is at most x, and every remaining entry except the bottom is below x,
    the two guards allow a push. -/
theorem blocks_small_body {x b : ℕ} {body : List ℕ} (h : ∀ y ∈ body, y ≤ x) :
    blocks x (body ++ [b]) = false := by
  have hdesc : descentAbove x (body ++ [b]) = false := by
    induction body with
    | nil => rfl
    | cons y body ih =>
      have hy := h y (by simp)
      have hs := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
      rw [List.cons_append, descentAbove_cons, hs]
      cases body with
      | nil =>
        simp
        omega
      | cons z body =>
        have hz := h z (by simp)
        simp [not_lt_of_ge hz]
  cases body with
  | nil => exact blocks_singleton _ _
  | cons y body =>
    have hy := h y (by simp)
    change (descentAbove x ((y :: body) ++ [b]) ||
        (decide (x < y) && (body ++ [b]).any (fun z => decide (y < z)))) = false
    change descentAbove x (y :: (body ++ [b])) = false at hdesc
    simp [hdesc, not_lt_of_ge hy]

/-- Any accepted move on a descending body pushes a high entry without popping. -/
theorem high_push_no_pop {x b : ℕ} {body popped suffix : List ℕ}
    (hxb : b < x) (hp : push x (body ++ [b]) = (popped, x :: suffix ++ [b]))
    (hs : body = popped ++ suffix) (hd : (x :: suffix).Pairwise (· > ·)) :
    popped = [] := by
  by_contra hne
  obtain ⟨p, y, rfl⟩ : ∃ p y, popped = p ++ [y] :=
    ⟨popped.dropLast, popped.getLast hne, (List.dropLast_append_getLast hne).symm⟩
  have hp' : push x (p ++ y :: (suffix ++ [b])) =
      (p ++ [y], x :: (suffix ++ [b])) := by
    simpa only [hs, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
      using hp
  have hblk := (push_last_blocker hp').1
  have hall : ∀ z ∈ suffix ++ [b], z < x := by
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact (List.pairwise_cons.mp hd).1 z hz
    · have he : z = b := by simpa using hz
      exact he ▸ hxb
  have hlt : x < y := last_blocker_gt hblk (push_last_blocker hp').2
  have hdesc : descentAbove x (y :: (suffix ++ [b])) = false := by
    rw [descentAbove_cons, descentAbove_false_of_le (fun z hz => (hall z hz).le)]
    cases hsuf : suffix ++ [b] with
    | nil => rfl
    | cons z rest =>
      have hz := hall z (by simp [hsuf])
      simp [not_lt_of_ge hz.le]
  have hn : ((suffix ++ [b]).any (fun z => decide (y < z))) = false := by
    simp only [List.any_eq_false, decide_eq_true_eq]
    exact fun z hz => not_lt_of_ge ((hall z hz).le.trans hlt.le)
  simp [blocks, hdesc, hn] at hblk

private theorem popped_gt_input {x b : ℕ} {body popped suffix : List ℕ}
    (hd : body.Pairwise (· > ·)) (hp : push x (body ++ [b]) = (popped, x :: suffix ++ [b]))
    (hs : body = popped ++ suffix) : ∀ y ∈ popped, x < y := by
  intro y hy
  have hne : popped ≠ [] := by rintro rfl; simp at hy
  obtain ⟨p, z, rfl⟩ : ∃ p z, popped = p ++ [z] :=
    ⟨popped.dropLast, popped.getLast hne, (List.dropLast_append_getLast hne).symm⟩
  have hp' : push x (p ++ z :: (suffix ++ [b])) =
      (p ++ [z], x :: (suffix ++ [b])) := by
    simpa only [hs, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
      using hp
  have hxz := last_blocker_gt (push_last_blocker hp').1 (push_last_blocker hp').2
  rcases List.mem_append.mp hy with hy | hz
  · have hd' : (p ++ z :: suffix).Pairwise (· > ·) := by
      simpa only [hs, List.append_assoc, List.singleton_append] using hd
    exact hxz.trans (hd'.rel_of_mem_append hy (by simp))
  · have he : y = z := by simpa using hz
    exact he ▸ hxz

/-- An accepted move has the ordinary descending-stack split. High inputs already
    exceed the body, and each low input flushes every high entry. -/
theorem accepted_push_split {x b : ℕ} {input body : List ℕ}
    (hn : ((x :: input) ++ body ++ [b]).Nodup) (hdec : body.Pairwise (· > ·))
    (ha : Avoids231 (output (x :: input) (body ++ [b]))) :
    push x (body ++ [b]) =
      (body.takeWhile (fun y => decide (x < y)), x :: body.dropWhile (fun y => decide (x < y)) ++ [b]) ∧
    (x < b ∨ ∀ y ∈ body, y < x) := by
  obtain ⟨popped, suffix, hp, hs, hd⟩ := push_accepted_preserves_dec hn hdec ha
  have hpre : ∀ y ∈ popped, decide (x < y) = true :=
    fun _ hy => decide_eq_true (popped_gt_input hdec hp hs _ hy)
  have hpost : ∀ y ∈ suffix, y < x := (List.pairwise_cons.mp hd).1
  have ht : suffix.takeWhile (fun y => decide (x < y)) = [] := by
    cases suffix with
    | nil => rfl
    | cons y s =>
      simp [not_lt_of_ge (hpost y (by simp)).le]
  have hsuf : body.takeWhile (fun y => decide (x < y)) = popped := by
    simp [hs, List.takeWhile_append_of_pos hpre, ht]
  have hdr : body.dropWhile (fun y => decide (x < y)) = suffix := by
    have he := List.takeWhile_append_dropWhile (p := fun y => decide (x < y)) (l := body)
    rw [hsuf] at he
    exact List.append_cancel_left (he.trans hs)
  refine ⟨by rw [hp, hsuf, hdr], ?_⟩
  by_cases hxb : x < b
  · exact Or.inl hxb
  · have hne : x ≠ b := by
      intro h
      subst x
      exact (List.nodup_cons.mp (show (b :: (input ++ body ++ [b])).Nodup from hn)).1 (by simp)
    have hr := high_push_no_pop (show b < x by omega) hp hs hd
    exact Or.inr (by simpa [hs, hr] using hpost)

/-- For a low input, a descending body allows exactly the final suffix below x,
    provided the split removes a low letter whenever it removes a high letter. -/
theorem low_push_of_split {x b : ℕ} {p s : List ℕ}
    (hxb : x < b) (hp : p.Pairwise (· > ·))
    (hpx : ∀ y ∈ p, x < y) (hpb : b ∉ p) (hs : ∀ y ∈ s, y ≤ x)
    (hl : p ≠ [] → s ≠ [] → ∃ y ∈ p, y < b) :
    push x ((p ++ s) ++ [b]) = (p, (x :: s) ++ [b]) := by
  induction p with
  | nil =>
    have hg : blocks x (s ++ [b]) = false := blocks_small_body hs
    cases s with
    | nil => simp [push]
    | cons y s =>
      change blocks x (y :: (s ++ [b])) = false at hg
      simp [List.cons_append, push, hg]
  | cons y p ih =>
    have hxy := hpx y (by simp)
    have hby : b ≠ y := fun he => hpb (List.mem_cons.mpr (Or.inl he))
    have hbTail : b ∉ p := fun hm => hpb (List.mem_cons_of_mem y hm)
    have hpTail := (List.pairwise_cons.mp hp).2
    have hpxTail : ∀ z ∈ p, x < z := fun z hz => hpx z (List.mem_cons_of_mem _ hz)
    have hlTail : p ≠ [] → s ≠ [] → ∃ z ∈ p, z < b := by
      intro hpne hsne
      obtain ⟨z, hz, hzb⟩ := hl (by simp) hsne
      rcases List.mem_cons.mp hz with rfl | hz
      · cases p with
        | nil => exact (hpne rfl).elim
        | cons t p =>
          exact ⟨t, by simp, ((List.pairwise_cons.mp hp).1 t (by simp)).trans hzb⟩
      · exact ⟨z, hz, hzb⟩
    have hb : blocks x (y :: ((p ++ s) ++ [b])) = true := by
      by_cases hyb : y < b
      · simp [blocks, hxy, hyb]
      · cases p with
        | cons z p =>
          have hzy := (List.pairwise_cons.mp hp).1 z (by simp)
          have hxz := hpxTail z (by simp)
          simp [List.cons_append, blocks, descentAbove, hxz, hzy]
        | nil =>
          cases s with
          | cons z s =>
            obtain ⟨t, ht, htb⟩ := hl (by simp) (by simp)
            have he : t = y := by simpa using ht
            exact (hyb (he ▸ htb)).elim
          | nil =>
            have hlt : b < y := by omega
            simp [blocks, descentAbove, hxb, hlt]
    simp only [List.cons_append, push, hb, ite_true]
    rw [ih hpTail hpxTail hbTail hlTail]
    rfl

open D5.S3.Combinatorics.VincularStack.AdjacentPeakMachine (decreasingPush decreasingSort)

/-- The ordinary greedy descending stack, with popped entries returned first. -/
def descendingPush (x : ℕ) (stack : List ℕ) : List ℕ × List ℕ :=
  (decreasingPush x stack).swap

theorem descendingPush_eq (x : ℕ) (stack : List ℕ) :
    descendingPush x stack =
      (stack.takeWhile (fun y => decide (x < y)), x :: stack.dropWhile (fun y => decide (x < y))) := by
  induction stack with
  | nil => rfl
  | cons y stack ih =>
    by_cases h : x < y
    · have ht := congrArg Prod.fst ih
      have hs := congrArg Prod.snd ih
      simp only [descendingPush, Prod.fst_swap, Prod.snd_swap] at ht hs
      simp [descendingPush, decreasingPush, h, ht, hs]
    · simp [descendingPush, decreasingPush, h]

/-- The ordinary stack used to process the low core. -/
abbrev descendingOutput := decreasingSort

theorem descendingOutput_cons (x : ℕ) (unread stack : List ℕ) :
    descendingOutput (x :: unread) stack =
      (descendingPush x stack).1 ++ descendingOutput unread (descendingPush x stack).2 := by
  simp only [descendingOutput, decreasingSort, descendingPush, Prod.fst_swap, Prod.snd_swap]

open D5.S3.Combinatorics.Permutation.ClassicalPattern213 (Has213 has213_mono)

abbrev Avoids213 (word : List ℕ) : Prop := ¬ Has213 word

theorem Avoids213.sublist {word longer : List ℕ} (h : Avoids213 longer)
    (hs : word.Sublist longer) : Avoids213 word :=
  fun occurrence => h (has213_mono occurrence hs)

theorem descendingPush_split (x : ℕ) (stack : List ℕ) :
    ∃ p s, descendingPush x stack = (p, x :: s) ∧ stack = p ++ s ∧
      (∀ y ∈ p, x < y) ∧
      (s = [] ∨ ∃ y u, s = y :: u ∧ y ≤ x) := by
  simp only [descendingPush_eq]
  induction stack with
  | nil => exact ⟨[], [], rfl, rfl, by simp, Or.inl rfl⟩
  | cons y ys ih =>
    by_cases hxy : x < y
    · obtain ⟨p, s, hh, he, hgt, hle⟩ := ih
      refine ⟨y :: p, s, ?_, by simp [he], ?_, hle⟩
      · have h₁ : List.takeWhile (fun y => decide (x < y)) ys = p :=
          congrArg Prod.fst hh
        have h₂ : List.dropWhile (fun y => decide (x < y)) ys = s := by
          simpa using congrArg Prod.snd hh
        simp [hxy, h₁, h₂]
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hxy
        · exact hgt z hz
    · exact ⟨[], y :: ys, by simp [hxy], rfl, by simp,
        Or.inr ⟨y, ys, rfl, by omega⟩⟩

theorem descendingOutput_perm (input stack : List ℕ) :
    (descendingOutput input stack).Perm (input ++ stack) := by
  induction input generalizing stack with
  | nil => simp [descendingOutput,decreasingSort]
  | cons x rest ih =>
    obtain ⟨p, s, hp, hs, _, _⟩ := descendingPush_split x stack
    rw [descendingOutput_cons, hp, hs]
    refine (List.Perm.append_left p (ih (x :: s))).trans ?_
    rw [← List.append_assoc]
    apply List.perm_middle.trans
    apply List.Perm.cons
    change (p ++ rest ++ s).Perm (rest ++ (p ++ s))
    rw [← List.append_assoc]
    exact List.perm_append_comm.append_right _

theorem descendingPush_pairwise {x : ℕ} {body p s : List ℕ}
    (h : body.Pairwise (· > ·)) (hn : (x :: body).Nodup)
    (he : body = p ++ s) (hs : s = [] ∨ ∃ y u, s = y :: u ∧ y ≤ x) :
    (x :: s).Pairwise (· > ·) := by
  cases hs with
  | inl hs => simp [hs]
  | inr h =>
    obtain ⟨y,u,rfl,hy⟩ := h
    have hds := h.sublist (he ▸ List.sublist_append_right p (y :: u))
    have hxy : y < x := by
      have hne : x ≠ y := by
        intro h
        exact (List.nodup_cons.mp hn).1 (by simp [he,h])
      omega
    refine List.pairwise_cons.mpr ⟨?_,hds⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hxy
    · exact ((List.pairwise_cons.mp hds).1 z hz).trans hxy

/-- With the current stack in reverse input order, avoidance of 213 forces
    the decreasing stack's output to be decreasing. -/
private theorem descendingOutput_of_avoids213 (input stack : List ℕ)
    (hd : stack.Pairwise (· > ·)) (hn : (stack.reverse ++ input).Nodup)
    (ha : Avoids213 (stack.reverse ++ input)) :
    (descendingOutput input stack).Pairwise (· > ·) := by
  induction input generalizing stack with
  | nil => exact hd
  | cons x input ih =>
    obtain ⟨p,s,hp,he,hgt,hs⟩ := descendingPush_split x stack
    have hperm : (stack.reverse ++ x :: input).Perm ((x :: input) ++ stack) :=
      List.perm_append_comm.trans
        ((List.perm_reverse.mp (List.Perm.refl _)).append_left (x :: input))
    have hxn : (x :: stack).Nodup := by
      have hh := hperm.nodup_iff.mp hn
      exact (List.Sublist.cons_cons x (List.sublist_append_right input stack)).nodup hh
    have hsub : ((x :: s).reverse ++ input).Sublist (stack.reverse ++ x :: input) := by
      simp only [he, List.reverse_cons, List.reverse_append, List.append_assoc]
      exact (List.Sublist.refl s.reverse).append (List.sublist_append_right p.reverse _)
    have hdnext := descendingPush_pairwise hd hxn he hs
    have hout := ih (x :: s) hdnext (hsub.nodup hn) (ha.sublist hsub)
    simp only [descendingOutput_cons, hp]
    have hdp := hd.sublist (he ▸ List.sublist_append_left p s)
    refine List.pairwise_append.mpr ⟨hdp,hout,?_⟩
    intro y hy z hz
    have hz' := (descendingOutput_perm input (x :: s)).mem_iff.mp hz
    rw [List.mem_append] at hz'
    have hym : y ∈ stack := by simp [he,hy]
    have hyzNe : y ≠ z := by
      intro heq
      subst z
      have hnd := List.nodup_append.mp hn
      rcases hz' with hz' | hz'
      · exact hnd.2.2 y (by simpa using hym) y (List.mem_cons_of_mem x hz') rfl
      · rcases List.mem_cons.mp hz' with rfl | hz'
        · exact (Nat.lt_irrefl y) (hgt y hy)
        · exact (List.nodup_append.mp (he ▸ (List.nodup_cons.mp hxn).2)).2.2 y hy y hz' rfl
    by_contra! hnlt
    have hlt : y < z := by omega
    rcases hz' with hz' | hz'
    · have hyRev : y ∈ stack.reverse := by simpa using hym
      have hpattern : [y,x,z].Sublist (stack.reverse ++ x :: input) :=
        (List.singleton_sublist.mpr hyRev).append ((List.singleton_sublist.mpr hz').cons_cons x)
      exact ha ⟨y,x,z,hpattern,hgt y hy,hlt⟩
    · rcases List.mem_cons.mp hz' with rfl | hz'
      · exact (not_lt_of_ge hnlt) (hgt y hy)
      · exact (not_lt_of_ge hnlt) (he ▸ hd |>.rel_of_mem_append hy hz')

/-- A descent x,t in the input makes x leave before t enters, and thus before
    every later unread letter. -/
private theorem descent_forces_earlier_pop {word stack : List ℕ} {x t y : ℕ}
    (hne : (word ++ stack).Nodup) (hdec : stack.Pairwise (· > ·))
    (htx : t < x) (hpat : [x,t,y].Sublist word) :
    [x,y].Sublist (descendingOutput word stack) := by
  have pair_split (w : List ℕ) (hs : [t,y].Sublist w) :
      ∃ pre post, w = pre ++ t :: post ∧ y ∈ post := by
    induction w with
    | nil => have hh := hs.length_le; simp at hh
    | cons z w ih =>
      cases hs with
      | cons _ hs =>
        obtain ⟨pre,post,hp,hy⟩ := ih hs
        exact ⟨z :: pre, post, by simp [hp], hy⟩
      | cons_cons _ hs => exact ⟨[],w,rfl,List.singleton_sublist.mp hs⟩
  have hstep (pre rest stack : List ℕ)
      (hn : ((pre ++ t :: rest) ++ stack).Nodup) (hd : stack.Pairwise (· > ·))
      (hx : x ∈ stack) (hy : y ∈ rest) :
      [x,y].Sublist (descendingOutput (pre ++ t :: rest) stack) := by
    induction pre generalizing stack with
    | nil =>
      obtain ⟨p,s,hp,he,_,hs⟩ := descendingPush_split t stack
      have hxp : x ∈ p := by
        rw [he] at hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hx
        · cases hs with
          | inl hs => simp [hs] at hx
          | inr hs =>
            obtain ⟨z, tail, rfl, hzt⟩ := hs
            have hds := hd.sublist (he ▸ List.sublist_append_right p (z :: tail))
            rcases List.mem_cons.mp hx with rfl | hm
            · omega
            · exact False.elim (by have h := (List.pairwise_cons.mp hds).1 x hm; omega)
      have hyOut : y ∈ descendingOutput rest (t :: s) :=
        (descendingOutput_perm _ _).mem_iff.mpr (List.mem_append_left _ hy)
      rw [List.nil_append, descendingOutput_cons, hp]
      exact (List.singleton_sublist.mpr hxp).append (List.singleton_sublist.mpr hyOut)
    | cons w pre ih =>
      obtain ⟨p,s,hp,he,hgp,hds⟩ := descendingPush_split w stack
      have ho : descendingOutput ((w :: pre) ++ t :: rest) stack =
          p ++ descendingOutput (pre ++ t :: rest) (w :: s) := by rw [List.cons_append, descendingOutput_cons, hp]
      rw [ho]
      rcases List.mem_append.mp (he ▸ hx) with hx | hx
      · have hyIn : y ∈ (pre ++ t :: rest) :=
          List.mem_append_right _ (List.mem_cons_of_mem t hy)
        have hyOut : y ∈ descendingOutput (pre ++ t :: rest) (w :: s) :=
          (descendingOutput_perm _ _).mem_iff.mpr (List.mem_append_left _ hyIn)
        exact (List.singleton_sublist.mpr hx).append (List.singleton_sublist.mpr hyOut)
      · have hwd : (w :: stack).Nodup := by
          exact (List.Sublist.cons_cons w (List.sublist_append_right _ _)).nodup
            (show (w :: ((pre ++ t :: rest) ++ stack)).Nodup from hn)
        have hnout := (descendingOutput_perm _ _).nodup_iff.mpr hn
        rw [ho] at hnout
        have hnnext := (descendingOutput_perm _ _).nodup_iff.mp (List.nodup_append.mp hnout).2.1
        have hnext := descendingPush_pairwise hd hwd he hds
        exact (ih (w :: s) hnnext hnext (List.mem_cons_of_mem _ hx)).trans
          (List.sublist_append_right _ _)
  induction word generalizing stack with
  | nil => have hlen := hpat.length_le; simp at hlen
  | cons a word ih =>
    obtain ⟨p,s,hp,he,_,hs⟩ := descendingPush_split a stack
    have hwd : (a :: stack).Nodup :=
      (List.Sublist.cons_cons a (List.sublist_append_right _ _)).nodup hne
    have hnext := descendingPush_pairwise hdec hwd he hs
    have hnn := (descendingOutput_perm (a :: word) stack).nodup_iff.mpr hne
    rw [descendingOutput_cons, hp] at hnn ⊢
    have hnnext := (descendingOutput_perm _ _).nodup_iff.mp (List.nodup_append.mp hnn).2.1
    apply List.Sublist.trans _ (List.sublist_append_right p _)
    cases hpat with
    | cons _ hpat => exact ih hnnext hnext hpat
    | cons_cons _ hpat =>
      obtain ⟨pre,post,rfl,hy⟩ := pair_split word hpat
      exact hstep pre post (x :: s) hnnext hnext (by simp) hy

theorem descendingOutput_pairwise_iff (word : List ℕ) (hn : word.Nodup) :
    (descendingOutput word []).Pairwise (· > ·) ↔ Avoids213 word := by
  constructor
  · rintro h ⟨x,t,y,hpat,htx,hxy⟩
    have hp := descent_forces_earlier_pop (stack := []) (by simpa using hn)
      (by simp) htx hpat
    have hh := List.pairwise_iff_forall_sublist.mp h hp
    exact (not_lt_of_ge hh.le) hxy
  · intro h
    exact descendingOutput_of_avoids213 word [] (by simp) (by simpa) (by simpa)

end D5.S3.Combinatorics.VincularStack.ZhaoAscentEnumeration
