/- GID: D5/S3/Geometry/LineAllEvenTenPoint/SixPointSweep
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional]
   utility: kind=none
   digest: Supporting geometry or exact sweep identities for the ten-point exclusion (Six Point Sweep). -/
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Perm.Basic

/-!
Exact finite sweep for the six-point quotient in Kalmanovich–Nivasch,
arXiv:2612.11566v1, Problem 5.1. Labels are ranks in the initial generic
projection. Each event records every block, including singletons.
-/

namespace LineAllEven42059.Sweep

abbrev Order := List Nat
abbrev Event := List Order
abbrev Schedule := List Event

/-- Add a first entry either as a new block or to the first existing block. -/
private def prependChoices (a : α) : List (List α) → List (List (List α))
  | [] => [[[a]]]
  | b :: bs => [[a] :: b :: bs, (a :: b) :: bs]

/-- All partitions of a list into nonempty consecutive blocks. -/
def consecutivePartitions : List α → List (List (List α))
  | [] => [[]]
  | a :: as => (consecutivePartitions as).flatMap (prependChoices a)

theorem mem_consecutivePartitions {xs : List α} {bs : List (List α)} :
    bs ∈ consecutivePartitions xs ↔ bs.flatten = xs ∧ ∀ b ∈ bs, b ≠ [] := by
  induction xs generalizing bs with
  | nil =>
    constructor
    · intro h
      have : bs = [] := by simpa [consecutivePartitions] using h
      subst bs
      simp
    · rintro ⟨h, hn⟩
      cases bs with
      | nil => simp [consecutivePartitions]
      | cons b bs =>
        have hb := hn b (by simp)
        cases b <;> simp_all
  | cons a as ih =>
    simp only [consecutivePartitions, List.mem_flatMap, ih]
    constructor
    · rintro ⟨cs, ⟨hc, hn⟩, h⟩
      cases cs with
      | nil =>
        simp [prependChoices] at h
        subst bs
        simp_all
      | cons c cs =>
        simp only [prependChoices, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl <;> simp_all
    · rintro ⟨h, hn⟩
      cases bs with
      | nil => simp at h
      | cons b bs =>
        have htail : ∀ c ∈ bs, c ≠ [] := fun c hc => hn c (by simp [hc])
        cases b with
        | nil => exact False.elim (hn [] (by simp) rfl)
        | cons x b =>
          simp only [List.flatten_cons, List.cons_append, List.cons.injEq] at h
          obtain ⟨rfl, he⟩ := h
          cases b with
          | nil =>
            have he' : bs.flatten = as := by simpa using he
            refine ⟨bs, ⟨he', htail⟩, ?_⟩
            cases bs <;> simp [prependChoices]
          | cons y b =>
            exact ⟨(y :: b) :: bs, ⟨he, by simpa using htail⟩, by simp [prependChoices]⟩

/-- The number of pairs in a block of the given length. -/
def pairsIn : Nat → Nat
  | 0 => 0
  | n + 1 => n + pairsIn n

def crossedPairs (event : Event) : Nat :=
  (event.map (fun block => pairsIn block.length)).sum

def afterEvent (event : Event) : Order :=
  (event.map List.reverse).flatten

/-- Increasing blocks may reverse simultaneously. There are at least two
crossed pairs, and a single block covering the entire order is excluded. -/
def Admissible (order : Order) (event : Event) : Prop :=
  (event.flatten = order ∧ ∀ b ∈ event, b ≠ []) ∧
    1 < event.length ∧ 2 ≤ crossedPairs event ∧
    ∀ b ∈ event, b.Pairwise (· < ·)

def admissibleEvents (order : Order) : List Event :=
  (consecutivePartitions order).filter fun event =>
    decide (1 < event.length ∧ 2 ≤ crossedPairs event ∧
      ∀ b ∈ event, b.Pairwise (· < ·))

theorem mem_admissibleEvents {order : Order} {event : Event} :
    event ∈ admissibleEvents order ↔ Admissible order event := by
  simp [admissibleEvents, mem_consecutivePartitions, Admissible]

/-- A schedule with no fuel limit in its specification. -/
def LegalTo (target : Order) : Order → Schedule → Prop
  | order, [] => order = target
  | order, event :: rest =>
    Admissible order event ∧ LegalTo target (afterEvent event) rest

/-- Enumerate completed schedules with at most the specified number of events. -/
def schedules (target : Order) : Nat → Order → List Schedule
  | 0, order => if order = target then [[]] else []
  | fuel + 1, order =>
    (if order = target then [[]] else []) ++
      (admissibleEvents order).flatMap fun event =>
        (schedules target fuel (afterEvent event)).map (event :: ·)

theorem mem_schedules {target order : Order} {fuel : Nat} {path : Schedule} :
    path ∈ schedules target fuel order ↔ LegalTo target order path ∧ path.length ≤ fuel := by
  induction fuel generalizing order path with
  | zero =>
    cases path <;> by_cases h : order = target <;> simp [schedules, LegalTo, h]
  | succ fuel ih =>
    cases path with
    | nil =>
      by_cases h : order = target <;> simp [schedules, LegalTo, h]
    | cons event rest =>
      simp [schedules, LegalTo, ih, mem_admissibleEvents, Nat.succ_le_succ_iff,
        and_assoc]

/-- Count pairs still in the same order as in the initial labeling. -/
def increasingPairs : Order → Nat
  | [] => 0
  | a :: as => as.countP (fun b => decide (a < b)) + increasingPairs as

private def betweenPairs (xs ys : Order) : Nat :=
  (xs.map fun a => ys.countP fun b => decide (a < b)).sum

private theorem increasingPairs_append (xs ys : Order) :
    increasingPairs (xs ++ ys) =
      increasingPairs xs + increasingPairs ys + betweenPairs xs ys := by
  induction xs with
  | nil => simp [increasingPairs, betweenPairs]
  | cons x xs ih =>
    simp only [List.cons_append, increasingPairs, List.countP_append, ih,
      betweenPairs, List.map_cons, List.sum_cons]
    omega

private theorem betweenPairs_perm {xs xs' ys ys' : Order}
    (hx : List.Perm xs xs') (hy : List.Perm ys ys') :
    betweenPairs xs ys = betweenPairs xs' ys' := by
  unfold betweenPairs
  rw [(hx.map _).sum_eq]
  congr 1
  apply List.map_congr_left
  intro a _
  simp only [List.countP_eq_length_filter]
  exact (hy.filter _).length_eq

private theorem increasingPairs_of_increasing {xs : Order}
    (h : xs.Pairwise (· < ·)) : increasingPairs xs = pairsIn xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp h
    have hc : xs.countP (fun b => decide (x < b)) = xs.length :=
      List.countP_eq_length.mpr fun b hb => decide_eq_true (hx b hb)
    rw [increasingPairs, hc, ih hxs, List.length_cons, pairsIn]

private theorem increasingPairs_of_decreasing {xs : Order}
    (h : xs.Pairwise (· > ·)) : increasingPairs xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp h
    have hc : xs.countP (fun b => decide (x < b)) = 0 := by
      simp only [List.countP_eq_zero]
      exact fun b hb hlt => Nat.not_lt_of_ge (Nat.le_of_lt (hx b hb)) (of_decide_eq_true hlt)
    rw [increasingPairs, hc, ih hxs]

theorem afterEvent_perm (event : Event) : List.Perm (afterEvent event) event.flatten := by
  induction event with
  | nil => exact .nil
  | cons b bs ih =>
    exact (List.reverse_perm b).append ih

/-- Within an increasing block every pair changes order. Between blocks
the order of the blocks is fixed, so their contribution to the count is fixed. -/
theorem increasingPairs_eq_afterEvent_add_crossedPairs {event : Event}
    (h : ∀ b ∈ event, b.Pairwise (· < ·)) :
    increasingPairs event.flatten = increasingPairs (afterEvent event) + crossedPairs event := by
  induction event with
  | nil => rfl
  | cons b bs ih =>
    have hb := h b (by simp)
    have hrev : b.reverse.Pairwise (· > ·) := List.pairwise_reverse.mpr hb
    have htail := ih fun c hc => h c (by simp [hc])
    change increasingPairs (b ++ bs.flatten) =
      increasingPairs (b.reverse ++ afterEvent bs) + (pairsIn b.length + crossedPairs bs)
    rw [increasingPairs_append, increasingPairs_append,
      increasingPairs_of_increasing hb, increasingPairs_of_decreasing hrev,
      betweenPairs_perm (List.reverse_perm b) (afterEvent_perm bs), htail]
    omega

theorem length_bound_of_legalTo {target order : Order} {path : Schedule}
    (h : LegalTo target order path) : 2 * path.length ≤ increasingPairs order := by
  induction path generalizing order with
  | nil => simp
  | cons event rest ih =>
    obtain ⟨⟨⟨hflat, _⟩, _, hcross, hinc⟩, hrest⟩ := h
    have hp := increasingPairs_eq_afterEvent_add_crossedPairs hinc
    have ht := ih hrest
    rw [hflat] at hp
    simp only [List.length_cons]
    omega

def sixSchedules : List Schedule :=
  schedules [5, 4, 3, 2, 1, 0] 7 [0, 1, 2, 3, 4, 5]

def fourSchedules : List Schedule :=
  schedules [3, 2, 1, 0] 3 [0, 1, 2, 3]

theorem mem_sixSchedules {path : Schedule} :
    path ∈ sixSchedules ↔ LegalTo [5, 4, 3, 2, 1, 0] [0, 1, 2, 3, 4, 5] path := by
  rw [sixSchedules, mem_schedules]
  refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
  have hb := length_bound_of_legalTo h
  change 2 * path.length ≤ 15 at hb
  omega

theorem mem_fourSchedules {path : Schedule} :
    path ∈ fourSchedules ↔ LegalTo [3, 2, 1, 0] [0, 1, 2, 3] path := by
  rw [fourSchedules, mem_schedules]
  refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
  have hb := length_bound_of_legalTo h
  change 2 * path.length ≤ 6 at hb
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem sixSchedules_count : sixSchedules.length = 56 := by decide

set_option maxRecDepth 100000 in
theorem fourSchedules_empty : fourSchedules = [] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem sixSchedules_nodup : sixSchedules.Nodup := by decide

end LineAllEven42059.Sweep

#print axioms LineAllEven42059.Sweep.mem_consecutivePartitions
#print axioms LineAllEven42059.Sweep.mem_admissibleEvents
#print axioms LineAllEven42059.Sweep.mem_schedules
#print axioms LineAllEven42059.Sweep.sixSchedules_count
#print axioms LineAllEven42059.Sweep.fourSchedules_empty
#print axioms LineAllEven42059.Sweep.increasingPairs_eq_afterEvent_add_crossedPairs
#print axioms LineAllEven42059.Sweep.length_bound_of_legalTo
#print axioms LineAllEven42059.Sweep.mem_sixSchedules
#print axioms LineAllEven42059.Sweep.mem_fourSchedules
#print axioms LineAllEven42059.Sweep.sixSchedules_nodup
