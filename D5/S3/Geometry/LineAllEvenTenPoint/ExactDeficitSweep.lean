/- GID: D5/S3/Geometry/LineAllEvenTenPoint/ExactDeficitSweep
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional]
   utility: kind=none
   digest: Supporting geometry or exact sweep identities for the ten-point exclusion (Exact Deficit Sweep). -/
import D5.S3.Geometry.LineAllEvenTenPoint.WeightedSixPointSweep

/-! Finite lift schedules whose simultaneous events have a prescribed deficit. -/

namespace LineAllEven42059.Sweep

def ExactLiftTo (deficit : ℕ) (target : LineOrders) : LineOrders → List LiftEvent → Prop
  | words, [] => words = target
  | words, event :: rest =>
    LiftPartition words event ∧ liftDeficit event = deficit ∧
      ExactLiftTo deficit target (afterLiftEvent event) rest

theorem exactTwoLiftTo_iff {target words : LineOrders} {path : List LiftEvent} :
    ExactLiftTo 2 target words path ↔
      LegalLiftTo target words path ∧ ∀ event ∈ path, liftDeficit event = 2 := by
  induction path generalizing words with
  | nil => simp [ExactLiftTo, LegalLiftTo]
  | cons event rest ih =>
    simp only [ExactLiftTo, LegalLiftTo, LiftAdmissible, ih, List.forall_mem_cons]
    constructor
    · rintro ⟨hp, hd, hl, hr⟩
      exact ⟨⟨⟨hp, by omega, by omega⟩, hl⟩, hd, hr⟩
    · rintro ⟨⟨⟨hp, _, _⟩, hl⟩, hd, hr⟩
      exact ⟨hp, hd, hl, hr⟩

def exactLiftEvents (deficit : ℕ) (words : LineOrders) : List LiftEvent :=
  (liftPartitions words).filter fun event => liftDeficit event == deficit

theorem mem_exactLiftEvents {deficit : ℕ} {words : LineOrders} {event : LiftEvent} :
    event ∈ exactLiftEvents deficit words ↔
      LiftPartition words event ∧ liftDeficit event = deficit := by
  simp [exactLiftEvents, mem_liftPartitions]

def hasExactLiftSchedule (deficit : ℕ) (target : LineOrders) : ℕ → LineOrders → Bool
  | 0, words => words == target
  | fuel + 1, words => words == target ||
      (exactLiftEvents deficit words).any fun event =>
        hasExactLiftSchedule deficit target fuel (afterLiftEvent event)

theorem hasExactLiftSchedule_iff {deficit fuel : ℕ} {target words : LineOrders} :
    hasExactLiftSchedule deficit target fuel words = true ↔
      ∃ path, ExactLiftTo deficit target words path ∧ path.length ≤ fuel := by
  induction fuel generalizing words with
  | zero => simp [hasExactLiftSchedule, ExactLiftTo]
  | succ fuel ih =>
    simp only [hasExactLiftSchedule, Bool.or_eq_true, beq_iff_eq, List.any_eq_true,
      mem_exactLiftEvents, ih]
    constructor
    · rintro (h | ⟨event, ⟨hp, hd⟩, rest, hr, hlen⟩)
      · exact ⟨[], h, by simp⟩
      · exact ⟨event :: rest, ⟨hp, hd, hr⟩, Nat.succ_le_succ hlen⟩
    · rintro ⟨path, h, hlen⟩
      cases path with
      | nil => exact Or.inl h
      | cons event rest => exact Or.inr ⟨event, ⟨h.1, h.2.1⟩, rest, h.2.2,
          Nat.le_of_succ_le_succ hlen⟩

def localDeficitTwo (weights : Weights) (event : Event) : Bool :=
  let words := expandedLines weights event
  hasExactLiftSchedule 2 (words.map List.reverse) (linePairs words / 2) words

theorem localDeficitTwo_iff {weights : Weights} {event : Event} :
    localDeficitTwo weights event = true ↔
      ∃ path, ExactLiftTo 2 ((expandedLines weights event).map List.reverse)
        (expandedLines weights event) path := by
  rw [localDeficitTwo, hasExactLiftSchedule_iff]
  constructor
  · rintro ⟨path, h, _⟩
    exact ⟨path, h⟩
  · rintro ⟨path, h⟩
    have hb := length_bound_of_legalLiftTo (exactTwoLiftTo_iff.mp h).1
    exact ⟨path, h, by omega⟩

/-- Add an event-local Boolean test to the existing base schedule parser. -/
def filteredSchedules (allow : Event → Bool) (target : Order) : ℕ → Order → List Schedule
  | 0, order => if order = target then [[]] else []
  | fuel + 1, order =>
    (if order = target then [[]] else []) ++
      ((admissibleEvents order).filter allow).flatMap fun event =>
        (filteredSchedules allow target fuel (afterEvent event)).map (event :: ·)

theorem mem_filteredSchedules {allow : Event → Bool} {target order : Order}
    {fuel : ℕ} {path : Schedule} :
    path ∈ filteredSchedules allow target fuel order ↔
      LegalTo target order path ∧ path.length ≤ fuel ∧ ∀ event ∈ path, allow event = true := by
  induction fuel generalizing order path with
  | zero =>
    cases path <;> by_cases h : order = target <;> simp [filteredSchedules, LegalTo, h]
  | succ fuel ih =>
    cases path with
    | nil => by_cases h : order = target <;> simp [filteredSchedules, LegalTo, h]
    | cons event rest =>
      simp only [filteredSchedules, List.mem_append, List.mem_flatMap, List.mem_filter,
        mem_admissibleEvents, List.mem_map, List.cons.injEq, LegalTo, List.length_cons,
        Nat.succ_le_succ_iff, List.forall_mem_cons, ih]
      constructor
      · rintro (hleaf | ⟨e, ⟨hadm, he⟩, tail, ⟨hl, hn, ha⟩, rfl, rfl⟩)
        · split at hleaf <;> simp_all
        · exact ⟨⟨hadm, hl⟩, hn, he, ha⟩
      · rintro ⟨⟨hadm, hl⟩, hn, he, ha⟩
        exact Or.inr ⟨event, ⟨hadm, he⟩, rest, ⟨hl, hn, ha⟩, rfl, rfl⟩

def markedWeights (mark : ℕ) : Weights :=
  (List.range 8).map fun i => if i = mark then 3 else 1

def markedEightSchedulesAt (mark : ℕ) : List Schedule :=
  filteredSchedules (localDeficitTwo (markedWeights mark)) (List.range 8).reverse 14 (List.range 8)

theorem mem_markedEightSchedulesAt {mark : ℕ} {path : Schedule} :
    path ∈ markedEightSchedulesAt mark ↔
      LegalTo (List.range 8).reverse (List.range 8) path ∧
        ∀ event ∈ path, localDeficitTwo (markedWeights mark) event = true := by
  rw [markedEightSchedulesAt, mem_filteredSchedules]
  refine ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ?_, h.2⟩⟩
  have hb := length_bound_of_legalTo h.1
  change 2 * path.length ≤ 28 at hb
  omega

def markedEightSchedules : List (ℕ × Schedule) :=
  (List.range 8).flatMap fun mark => (markedEightSchedulesAt mark).map (mark, ·)

theorem mem_markedEightSchedules {mark : ℕ} {path : Schedule} :
    (mark, path) ∈ markedEightSchedules ↔
      mark < 8 ∧ path ∈ markedEightSchedulesAt mark := by
  simp [markedEightSchedules]

/-- A sole nonsingleton quotient block of size four containing the mark. -/
def isolatedMarkedFour (mark : ℕ) (event : Event) : Bool :=
  match event.filter (fun block => 1 < block.length) with
  | [block] => block.length == 4 && block.contains mark
  | _ => false

def markedEightSchedulesWithoutFourAt (mark : ℕ) : List Schedule :=
  (markedEightSchedulesAt mark).filter (fun path => path.all fun event => !isolatedMarkedFour mark event)

def markedEightSchedulesWithoutFour : List (ℕ × Schedule) :=
  (List.range 8).flatMap fun mark => (markedEightSchedulesWithoutFourAt mark).map (mark, ·)

theorem mem_markedEightSchedulesWithoutFour {mark : ℕ} {path : Schedule} :
    (mark, path) ∈ markedEightSchedulesWithoutFour ↔
      mark < 8 ∧ path ∈ markedEightSchedulesAt mark ∧
        ∀ event ∈ path, isolatedMarkedFour mark event = false := by
  simp [markedEightSchedulesWithoutFour, markedEightSchedulesWithoutFourAt, List.all_eq_true]

end LineAllEven42059.Sweep

#print axioms LineAllEven42059.Sweep.exactTwoLiftTo_iff
#print axioms LineAllEven42059.Sweep.mem_exactLiftEvents
#print axioms LineAllEven42059.Sweep.hasExactLiftSchedule_iff
#print axioms LineAllEven42059.Sweep.localDeficitTwo_iff
#print axioms LineAllEven42059.Sweep.mem_filteredSchedules
#print axioms LineAllEven42059.Sweep.mem_markedEightSchedulesAt
#print axioms LineAllEven42059.Sweep.mem_markedEightSchedules
#print axioms LineAllEven42059.Sweep.mem_markedEightSchedulesWithoutFour
