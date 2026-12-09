/- GID: D5/S3/Geometry/LineAllEvenTenPoint/FastPartitions
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional]
   utility: kind=checker; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; instance=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/Certificates/Part01.cases0_checked
   digest: Exact search and correctness of the filtered marked sweep enumeration. -/
import D5.S3.Geometry.LineAllEvenTenPoint.MarkedCoverage

namespace LineAllEven42059.Sweep

private def allPrepend (a : ℕ) : Event → List Event
  | [] => [[[a]]]
  | b :: bs => [[a] :: b :: bs, (a :: b) :: bs]

def incPrepend (a : ℕ) : Event → List Event
  | [] => [[[a]]]
  | [] :: rest => [[a] :: [] :: rest, [a] :: rest]
  | (b :: bs) :: rest =>
    ([a] :: (b :: bs) :: rest) ::
      (if a < b then [(a :: b :: bs) :: rest] else [])

def incPartitions : Order → List Event
  | [] => [[]]
  | a :: as => (incPartitions as).flatMap (incPrepend a)

def allIncreasing (e : Event) : Bool :=
  decide (∀ b ∈ e, b.Pairwise (· < ·))

private theorem filter_allPrepend (a : ℕ) (e : Event) :
    (allPrepend a e).filter allIncreasing =
      if allIncreasing e then incPrepend a e else [] := by
  cases e with
  | nil => rfl
  | cons b bs =>
    have h₁ : allIncreasing ([a] :: b :: bs) = allIncreasing (b :: bs) := by
      simp [allIncreasing]
    cases b with
    | nil =>
      have h₂ : allIncreasing ([a] :: bs) = allIncreasing ([] :: bs) := by
        simp [allIncreasing]
      simp only [allPrepend, incPrepend, List.filter_cons, List.filter_nil, h₁, h₂]
      cases allIncreasing ([] :: bs) <;> rfl
    | cons b cs =>
      have h₂ : allIncreasing ((a :: b :: cs) :: bs) =
          (allIncreasing ((b :: cs) :: bs) && decide (a < b)) := by
        apply Bool.eq_iff_iff.mpr
        simp only [allIncreasing, List.forall_mem_cons, List.pairwise_cons,
          decide_eq_true_eq, Bool.and_eq_true]
        constructor
        · rintro ⟨⟨⟨ha, _⟩, hb⟩, ht⟩
          exact ⟨⟨hb, ht⟩, ha⟩
        · rintro ⟨⟨⟨hb, hc⟩, hrest⟩, hab⟩
          exact ⟨⟨⟨hab, fun c hc' => Nat.lt_trans hab (hb c hc')⟩, hb, hc⟩, hrest⟩
      simp only [allPrepend, incPrepend, List.filter_cons, List.filter_nil, h₁, h₂]
      cases hi : allIncreasing ((b :: cs) :: bs) <;>
        by_cases hab : a < b <;> simp [hab]

private theorem flatMap_filter_fast {α β : Type} (p : α → Bool) (g : α → List β)
    (l : List α) :
    (l.filter p).flatMap g = l.flatMap fun a => if p a then g a else [] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : p a <;> simp [h, ih]

private theorem incPartitions_eq (o : Order) :
    incPartitions o = (consecutivePartitions o).filter allIncreasing := by
  induction o with
  | nil => rfl
  | cons a as ih =>
    rw [incPartitions, ih, flatMap_filter_fast, consecutivePartitions]
    rw [List.filter_flatMap]
    apply List.flatMap_congr
    intro e _
    rw [← filter_allPrepend]
    congr 1
    cases e <;> rfl

def fastAdmissible (order : Order) : List Event :=
  (incPartitions order).filter fun e => decide (1 < e.length ∧ 2 ≤ crossedPairs e)

theorem fastAdmissible_eq (order : Order) : fastAdmissible order = admissibleEvents order := by
  simp only [fastAdmissible, incPartitions_eq, List.filter_filter, admissibleEvents]
  apply List.filter_congr
  intro e _
  simp [allIncreasing, Bool.and_assoc]

def fastLiftPartitions : LineOrders → List LiftEvent
  | [] => [[]]
  | word :: words =>
    (incPartitions word).flatMap fun line => (fastLiftPartitions words).map (line :: ·)

theorem fastLiftPartitions_eq (words : LineOrders) : fastLiftPartitions words = liftPartitions words := by
  induction words with
  | nil => rfl
  | cons w ws ih =>
    simp only [fastLiftPartitions, incPartitions_eq, ih, liftPartitions, linePartitions]
    rfl

def fastLift (target : LineOrders) : ℕ → LineOrders → Bool
  | 0, words => words == target
  | fuel + 1, words => words == target ||
      ((fastLiftPartitions words).filter fun e => liftDeficit e == 2).any fun event =>
        fastLift target fuel (afterLiftEvent event)

theorem fastLift_eq (target : LineOrders) (fuel : ℕ) (words : LineOrders) :
    fastLift target fuel words = hasExactLiftSchedule 2 target fuel words := by
  induction fuel generalizing words with
  | zero => rfl
  | succ fuel ih =>
    simp only [fastLift, fastLiftPartitions_eq, ih, hasExactLiftSchedule, exactLiftEvents]

def fastLocal (mark : ℕ) (event : Event) : Bool :=
  let words := expandedLines (markedWeights mark) event
  fastLift (words.map List.reverse) (linePairs words / 2) words

def fastNext (mark : ℕ) (order : Order) : List Event :=
  (fastAdmissible order).filter fun e => !isolatedMarkedFour mark e && fastLocal mark e

theorem fastNext_eq (mark : ℕ) (order : Order) :
    fastNext mark order = nextWithoutFour mark order := by
  simp only [fastNext, fastAdmissible_eq, fastLocal, fastLift_eq, nextWithoutFour]
  rfl

def fastSearch (mark : ℕ) : ℕ → Order → List Schedule
  | 0, order => if order = terminalOrder then [[]] else []
  | fuel + 1, order =>
      (if order = terminalOrder then [[]] else []) ++
        (fastNext mark order).flatMap fun e =>
          (fastSearch mark fuel (afterEvent e)).map (e :: ·)

theorem fastSearch_step (mark fuel : ℕ) (order : Order) :
    fastSearch mark (fuel + 1) order =
      (if order = terminalOrder then [[]] else []) ++
        (fastNext mark order).flatMap fun e =>
          (fastSearch mark fuel (afterEvent e)).map (e :: ·) := rfl

theorem fastSearch_eq (mark fuel : ℕ) (order : Order) :
    fastSearch mark fuel order = searchWithoutFour mark fuel order := by
  induction fuel generalizing order with
  | zero => rfl
  | succ f ih => simp only [fastSearch_step, searchWithoutFour_step, fastNext_eq, ih]

end LineAllEven42059.Sweep
