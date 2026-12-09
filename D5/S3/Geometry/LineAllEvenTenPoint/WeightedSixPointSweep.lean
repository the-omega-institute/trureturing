/- GID: D5/S3/Geometry/LineAllEvenTenPoint/WeightedSixPointSweep
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional]
   utility: kind=none
   digest: Supporting geometry or exact sweep identities for the ten-point exclusion (Weighted Six Point Sweep). -/
import D5.S3.Geometry.LineAllEvenTenPoint.SixPointSweep

/-!
The local parity test for the weighted six-point quotient sweep.
A word records the ordered lift points on one quotient line using their
fiber labels. Equal-label occurrences keep their relative order throughout.
A lift event may have ties on several parallel lines at once.
-/

namespace LineAllEven42059.Sweep

abbrev Weights := List Nat
abbrev LineOrders := List Order
abbrev LiftEvent := List Event

/-- All positive compositions of a given total, with a prescribed length. -/
def positiveCompositions : Nat → Nat → List Weights
  | 0, total => if total = 0 then [[]] else []
  | n + 1, total =>
    (List.range' 1 total).flatMap fun w =>
      (positiveCompositions n (total - w)).map (w :: ·)

theorem mem_positiveCompositions {weights : Weights} {n total : Nat} :
    weights ∈ positiveCompositions n total ↔
      weights.length = n ∧ weights.sum = total ∧ ∀ w ∈ weights, 0 < w := by
  induction n generalizing weights total with
  | zero =>
    cases weights <;> by_cases h : total = 0 <;>
      simp [positiveCompositions, h, eq_comm]
  | succ n ih =>
    cases weights with
    | nil => simp [positiveCompositions]
    | cons w weights =>
      constructor
      · intro h
        obtain ⟨v, hv, hmem⟩ := List.mem_flatMap.mp h
        obtain ⟨ws, hw, hp⟩ := List.mem_map.mp hmem
        cases hp
        obtain ⟨hlo, hhi⟩ := List.mem_range'_1.mp hv
        obtain ⟨hlen, hsum, hpos⟩ := ih.mp hw
        exact ⟨by simp [hlen], by simp only [List.sum_cons]; omega,
          List.forall_mem_cons.mpr ⟨by omega, hpos⟩⟩
      · rintro ⟨hlen, hsum, hpos⟩
        have hw : 0 < w := hpos w (by simp)
        have hws : ∀ v ∈ weights, 0 < v := fun v hv => hpos v (by simp [hv])
        simp only [List.length_cons, Nat.succ_inj] at hlen
        simp only [List.sum_cons] at hsum
        have hmem : w ∈ List.range' 1 total := List.mem_range'_1.mpr ⟨by omega, by omega⟩
        have htail : weights ∈ positiveCompositions n (total - w) :=
          ih.mpr ⟨hlen, by omega, hws⟩
        exact List.mem_flatMap.mpr ⟨w, hmem, List.mem_map.mpr ⟨weights, htail, rfl⟩⟩

def tenWeights : List Weights := positiveCompositions 6 10

set_option maxRecDepth 100000 in
theorem tenWeights_count : tenWeights.length = 126 := by decide

/-- Expand one quotient line in increasing label order. Each fiber's points
occupy consecutive positions in an initial word. -/
def expandLine (weights : Weights) (line : Order) : Order :=
  line.flatMap fun i => List.replicate (weights[i]?.getD 0) i

/-- Singleton quotient blocks cannot contribute any ties. -/
def expandedLines (weights : Weights) (event : Event) : LineOrders :=
  (event.filter fun line => 1 < line.length).map (expandLine weights)

def afterLiftEvent (event : LiftEvent) : LineOrders :=
  event.map afterEvent

def lineDeficit (line : Event) : Nat :=
  (line.map fun block => block.length - 1).sum

/-- At a tie involving k points, k projection values become one. Deficits
add over tie blocks and over the parallel quotient lines. -/
def liftDeficit (event : LiftEvent) : Nat :=
  (event.map lineDeficit).sum

def LinePartition (word : Order) (event : Event) : Prop :=
  (event.flatten = word ∧ ∀ b ∈ event, b ≠ []) ∧
    ∀ b ∈ event, b.Pairwise (· < ·)

def linePartitions (word : Order) : List Event :=
  (consecutivePartitions word).filter fun event =>
    decide (∀ b ∈ event, b.Pairwise (· < ·))

theorem mem_linePartitions {word : Order} {event : Event} :
    event ∈ linePartitions word ↔ LinePartition word event := by
  simp [linePartitions, mem_consecutivePartitions, LinePartition]

/-- Independently partition each parallel quotient line into local tie
blocks. A line with no tie is represented by a partition into singletons. -/
def liftPartitions : LineOrders → List LiftEvent
  | [] => [[]]
  | word :: words =>
    (linePartitions word).flatMap fun line => (liftPartitions words).map (line :: ·)

def LiftPartition : LineOrders → LiftEvent → Prop
  | [], [] => True
  | word :: words, line :: lines => LinePartition word line ∧ LiftPartition words lines
  | _, _ => False

theorem mem_liftPartitions {words : LineOrders} {event : LiftEvent} :
    event ∈ liftPartitions words ↔ LiftPartition words event := by
  induction words generalizing event with
  | nil => cases event <;> simp [liftPartitions, LiftPartition]
  | cons word words ih =>
    cases event <;> simp [liftPartitions, LiftPartition, mem_linePartitions, ih]

def LiftAdmissible (words : LineOrders) (event : LiftEvent) : Prop :=
  LiftPartition words event ∧ 0 < liftDeficit event ∧ liftDeficit event % 2 = 0

def liftEvents (words : LineOrders) : List LiftEvent :=
  (liftPartitions words).filter fun event =>
    decide (0 < liftDeficit event ∧ liftDeficit event % 2 = 0)

theorem mem_liftEvents {words : LineOrders} {event : LiftEvent} :
    event ∈ liftEvents words ↔ LiftAdmissible words event := by
  simp [liftEvents, LiftAdmissible, mem_liftPartitions]

def LegalLiftTo (target : LineOrders) : LineOrders → List LiftEvent → Prop
  | words, [] => words = target
  | words, event :: rest =>
    LiftAdmissible words event ∧ LegalLiftTo target (afterLiftEvent event) rest

def hasLiftSchedule (target : LineOrders) : Nat → LineOrders → Bool
  | 0, words => words == target
  | fuel + 1, words => words == target ||
      (liftEvents words).any fun event => hasLiftSchedule target fuel (afterLiftEvent event)

theorem hasLiftSchedule_iff_bounded {target words : LineOrders} {fuel : Nat} :
    hasLiftSchedule target fuel words = true ↔
      ∃ path, LegalLiftTo target words path ∧ path.length ≤ fuel := by
  induction fuel generalizing words with
  | zero => simp [hasLiftSchedule, LegalLiftTo]
  | succ fuel ih =>
    simp only [hasLiftSchedule, Bool.or_eq_true, beq_iff_eq, List.any_eq_true,
      mem_liftEvents, ih]
    constructor
    · rintro (h | ⟨event, he, rest, hr, hlen⟩)
      · exact ⟨[], h, by simp⟩
      · exact ⟨event :: rest, ⟨he, hr⟩, Nat.succ_le_succ hlen⟩
    · rintro ⟨path, h, hlen⟩
      cases path with
      | nil => exact Or.inl h
      | cons event rest => exact Or.inr ⟨event, h.1, rest, h.2, Nat.le_of_succ_le_succ hlen⟩

def linePairs (words : LineOrders) : Nat :=
  (words.map increasingPairs).sum

private theorem deficit_le_pairsIn (n : Nat) : n - 1 ≤ pairsIn n := by
  cases n <;> simp [pairsIn]

private theorem lineDeficit_le_crossedPairs (line : Event) :
    lineDeficit line ≤ crossedPairs line := by
  induction line with
  | nil => decide
  | cons block line ih =>
    exact Nat.add_le_add (deficit_le_pairsIn block.length) ih

theorem linePairs_ge_afterLiftEvent_add_deficit {words : LineOrders} {event : LiftEvent}
    (h : LiftPartition words event) :
    linePairs (afterLiftEvent event) + liftDeficit event ≤ linePairs words := by
  induction words generalizing event with
  | nil =>
    cases event with
    | nil => decide
    | cons line lines => cases h
  | cons word words ih =>
    cases event with
    | nil => cases h
    | cons line lines =>
      obtain ⟨⟨⟨hflat, _⟩, hinc⟩, htail⟩ := h
      have hchange := increasingPairs_eq_afterEvent_add_crossedPairs hinc
      rw [hflat] at hchange
      have hb := lineDeficit_le_crossedPairs line
      have ht := ih htail
      change increasingPairs (afterEvent line) + linePairs (afterLiftEvent lines) +
        (lineDeficit line + liftDeficit lines) ≤ increasingPairs word + linePairs words
      omega

theorem length_bound_of_legalLiftTo {target words : LineOrders} {path : List LiftEvent}
    (h : LegalLiftTo target words path) : 2 * path.length ≤ linePairs words := by
  induction path generalizing words with
  | nil => simp
  | cons event rest ih =>
    obtain ⟨⟨hpart, hpos, heven⟩, hrest⟩ := h
    have hp := linePairs_ge_afterLiftEvent_add_deficit hpart
    have ht := ih hrest
    simp only [List.length_cons]
    omega

/-- Reverse the order of fibers on every line. In the label words this is
list reversal. Equal-label occurrences are distinguished by their stable rank
within their fiber, so taking the reversed label word preserves that rank. -/
def localParity (weights : Weights) (event : Event) : Bool :=
  let words := expandedLines weights event
  hasLiftSchedule (words.map List.reverse) (linePairs words / 2) words

theorem localParity_iff {weights : Weights} {event : Event} :
    localParity weights event = true ↔
      ∃ path, LegalLiftTo ((expandedLines weights event).map List.reverse)
        (expandedLines weights event) path := by
  rw [localParity, hasLiftSchedule_iff_bounded]
  constructor
  · rintro ⟨path, h, _⟩
    exact ⟨path, h⟩
  · rintro ⟨path, h⟩
    refine ⟨path, h, ?_⟩
    have hb := length_bound_of_legalLiftTo h
    omega

def admissibleWeights (schedule : Schedule) : List Weights :=
  tenWeights.filter fun weights => schedule.all (localParity weights)

def weightedSixSchedules : List (Schedule × Weights) :=
  sixSchedules.flatMap fun schedule =>
    (admissibleWeights schedule).map fun weights => (schedule, weights)

def paritySixSchedules : List Schedule :=
  sixSchedules.filter fun schedule => !(admissibleWeights schedule).isEmpty

/-- The enumerator checks the full schedule and every event's local parity
condition against all positive six-part compositions of ten. -/
theorem mem_weightedSixSchedules {schedule : Schedule} {weights : Weights} :
    (schedule, weights) ∈ weightedSixSchedules ↔
      LegalTo [5, 4, 3, 2, 1, 0] [0, 1, 2, 3, 4, 5] schedule ∧
      (weights.length = 6 ∧ weights.sum = 10 ∧ ∀ w ∈ weights, 0 < w) ∧
      ∀ event ∈ schedule,
        ∃ path, LegalLiftTo ((expandedLines weights event).map List.reverse)
          (expandedLines weights event) path := by
  simp [weightedSixSchedules, admissibleWeights, mem_sixSchedules, tenWeights,
    mem_positiveCompositions, localParity_iff, and_assoc]

end LineAllEven42059.Sweep

#print axioms LineAllEven42059.Sweep.mem_positiveCompositions
#print axioms LineAllEven42059.Sweep.tenWeights_count
#print axioms LineAllEven42059.Sweep.mem_liftPartitions
#print axioms LineAllEven42059.Sweep.mem_liftEvents
#print axioms LineAllEven42059.Sweep.hasLiftSchedule_iff_bounded
#print axioms LineAllEven42059.Sweep.length_bound_of_legalLiftTo
#print axioms LineAllEven42059.Sweep.localParity_iff
#print axioms LineAllEven42059.Sweep.mem_weightedSixSchedules
