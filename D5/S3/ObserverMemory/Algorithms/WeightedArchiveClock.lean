/- GID: D5/S3/ObserverMemory/Algorithms/WeightedArchiveClock
   generality: G
   mirror-B: D5/B/S3/ObserverMemory/Algorithms/WeightedArchiveClock
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A finite certificate characterizes uniform approximation of weighted archive clocks. -/

import D5.S3.ObserverMemory.Algorithms.ArchiveClockRecovery
import OmegaMath.Computability.ArchiveClockUniformRadius

import OmegaBuild.Commands

compile_only_with_mathlib

/-! The finite weighted-clock certificate in the visible archive language. -/

namespace D5.S3.ObserverMemory.Algorithms.WeightedArchiveClock

open D5.S3.ObserverMemory.Algorithms.ArchiveClockRecovery

open Omega.Computability

variable {X A Y : Type*}

private def replayStep (S : System X A Y) (x : X) (a : A) : Option (PProd X Y) :=
  letI := S.domainDecidable a x
  if h : S.domain a x then some ⟨S.successor a x, S.reading a x h⟩ else none

private def replayArchive (S : System X A Y) (x : X) (word : List A) : List (PProd A Y) :=
  (visibleArchive S x word).map fun item => ⟨item.1, item.2⟩

private noncomputable def replay (S : System X A Y) [DecidableEq Y] (x : X) (entries : List (PProd A Y)) :
    Option Int :=
  replayArchiveClock (replayStep S) (fun x a => S.cost a x) (fun y z => decide (y = z)) entries x

private theorem replay_exact_iff (S : System X A Y) [DecidableEq Y]
    (entries : List (PProd A Y)) (x : X) (total : Int) :
    replay S x entries = some total ↔
      Legal S x (entries.map PProd.fst) ∧
      replayArchive S x (entries.map PProd.fst) = entries ∧
      clock S x (entries.map PProd.fst) = total := by
  induction entries generalizing x total with
  | nil => simp [replay, replayArchiveClock, Legal, replayArchive, visibleArchive, clock]
           rfl
  | cons entry tail ih =>
    rcases entry with ⟨a, y⟩
    let := S.domainDecidable a x
    by_cases legal : S.domain a x
    · by_cases same : S.reading a x legal = y
      · subst y
        have replayCons : replay S x (⟨a, S.reading a x legal⟩ :: tail) =
            (replay S (S.successor a x) tail).map (S.cost a x).add := by
          simp [replay, replayArchiveClock, replayStep, legal]
        rw [replayCons]
        constructor
        · cases result : replay S (S.successor a x) tail with
          | none => simp
          | some remaining =>
            obtain ⟨valid, stored, rfl⟩ := (ih (S.successor a x) remaining).mp result
            intro fits
            have amount : (S.cost a x).add (clock S (S.successor a x) (tail.map PProd.fst)) = total :=
              Option.some.inj fits
            simp [Legal, replayArchive, visibleArchive, clock, legal, valid, replayArchive] at stored ⊢
            exact ⟨stored, amount⟩
        · rintro ⟨valid, stored, rfl⟩
          have succeeds : replay S (S.successor a x) tail =
              some (clock S (S.successor a x) (tail.map PProd.fst)) := by
            apply (ih (S.successor a x) _).mpr
            simp [Legal, replayArchive, visibleArchive, legal] at valid stored ⊢
            exact ⟨valid, stored⟩
          rw [succeeds]
          rfl
      · have replayNone : replay S x (⟨a, y⟩ :: tail) = none := by
          simp [replay, replayArchiveClock, replayStep, legal, same]
        rw [replayNone]
        constructor
        · simp
        · rintro ⟨_, stored, _⟩
          simp [replayArchive, visibleArchive, legal] at stored
          exact (same stored.1).elim
    · have replayNone : replay S x (⟨a, y⟩ :: tail) = none := by
        simp [replay, replayArchiveClock, replayStep, legal]
      rw [replayNone]
      simp [Legal, legal]


private def unpack (archive : List (PProd A Y)) : List (A × Y) :=
  archive.map fun item => (item.fst, item.snd)

private theorem unpack_visible (S : System X A Y) (x : X) (word : List A) :
    unpack (replayArchive S x word) = visibleArchive S x word := by
  simp [unpack, replayArchive, List.map_map, Function.comp_def]

private theorem replayArchive_actions (S : System X A Y) (x : X) (word : List A)
    (valid : Legal S x word) : (replayArchive S x word).map PProd.fst = word := by
  induction word generalizing x with
  | nil => rfl
  | cons a tail ih =>
    rcases show S.domain a x ∧ Legal S (S.successor a x) tail from valid with ⟨here, later⟩
    let := S.domainDecidable a x
    simpa [replayArchive, visibleArchive, here] using ih (S.successor a x) later

private theorem archiveStartAt_getElem? (starts : List X) (i : Nat) :
    archiveStartAt starts i = starts[i]? := by
  induction starts generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      change archiveStartAt xs i = xs[i]?
      exact ih i

/-- The visible archive determines an estimate within the radius on every allowed legal execution. -/
def HasVisibleArchiveDecoder (S : System X A Y) (starts : List X) (radius : Nat) : Prop :=
  ∃ decode : List (A × Y) → Int, ∀ x ∈ starts, ∀ word, Legal S x word →
    let estimate := decode (visibleArchive S x word)
    Int.le (clock S x word) (estimate.add (Int.ofNat radius)) ∧
      Int.le estimate ((clock S x word).add (Int.ofNat radius))

private theorem uniform_decoder_visible_iff (S : System X A Y) [DecidableEq Y]
    (starts : List X) (radius : Nat) :
    HasVisibleArchiveDecoder S starts radius ↔
      HasUniformArchiveDecoder (replayStep S) (fun x a => S.cost a x)
        (fun y z => decide (y = z)) starts radius := by
  constructor
  · rintro ⟨decode, cover⟩
    refine ⟨fun archive => decode (unpack archive), ?_⟩
    intro archive total possible
    rcases possible with ⟨i, x, initial, ran⟩
    have allowed := List.mem_of_getElem? ((archiveStartAt_getElem? starts i).symm.trans initial)
    obtain ⟨valid, visible, cost⟩ := (replay_exact_iff S archive x total).mp ran
    have unpacked := (congrArg unpack visible).symm.trans (unpack_visible S x _)
    simpa only [unpacked, cost] using cover x allowed (archive.map PProd.fst) valid
  · rintro ⟨decode, cover⟩
    refine ⟨fun archive => decode (archive.map fun item => ⟨item.1, item.2⟩), ?_⟩
    intro x allowed word valid
    obtain ⟨i, index⟩ := List.mem_iff_getElem?.mp allowed
    have actions := replayArchive_actions S x word valid
    have ran := (replay_exact_iff S (replayArchive S x word) x (clock S x word)).mpr
      (by rw [actions]; exact ⟨valid, rfl, rfl⟩)
    exact cover (replayArchive S x word) (clock S x word)
      ⟨i, x, (archiveStartAt_getElem? starts i).trans index, ran⟩


private theorem visible_uniform_radius_iff (S : System X A Y) [DecidableEq Y]
    (starts states : List X) (radius : Nat) (covers : ∀ x, x ∈ states) :
    HasVisibleArchiveDecoder S starts radius ↔
      ArchiveRadiusCertificate (replayStep S) (fun x a => S.cost a x)
        (fun y z => decide (y = z)) starts states (radius.add radius) :=
  (uniform_decoder_visible_iff S starts radius).trans
    (archive_uniform_radius_iff _ _ _ starts states radius
      (fun y z => Iff.of_eq (decide_eq_true_eq (p := y = z))) (fun x y => Classical.em (x = y))
      (fun x => (List.mem_iff_getElem?.mp (covers x)).imp fun i hi =>
        (archiveStartAt_getElem? states i).trans hi))


private theorem ends_visible_iff (S : System X A Y) (entries : List (PProd A Y))
    (x final : X) (total : Int) :
    archiveEnds (replayStep S) (fun x a => S.cost a x) entries x final total ↔
      Legal S x (entries.map PProd.fst) ∧
      replayArchive S x (entries.map PProd.fst) = entries ∧
      stateAfter S x (entries.map PProd.fst) = final ∧
      total = clock S x (entries.map PProd.fst) := by
  induction entries generalizing x total with
  | nil =>
    change (x = final ∧ total = 0) ↔ (True ∧ [] = [] ∧ x = final ∧ total = 0)
    simp
  | cons entry rest ih =>
    rcases entry with ⟨a, y⟩
    let := S.domainDecidable a x
    change (∃ next : PProd X Y, replayStep S x a = some next ∧
        next.snd = y ∧ ∃ suffix, archiveEnds (replayStep S) (fun x a => S.cost a x) rest next.fst final suffix ∧
          total = (S.cost a x).add suffix) ↔ _
    by_cases legal : S.domain a x
    · constructor
      · rintro ⟨next, stepped, observed, suffix, after, cost⟩
        have canonical : (⟨S.successor a x, S.reading a x legal⟩ : PProd X Y) = next := by
          simpa [replayStep, legal] using stepped
        subst next
        obtain ⟨later, saved, finalState, measured⟩ := (ih (S.successor a x) suffix).mp after
        simp [Legal, replayArchive, visibleArchive, stateAfter, clock, legal, later, finalState] at saved ⊢
        exact ⟨⟨observed, saved⟩, by rw [cost, measured]; rfl⟩
      · rintro ⟨valid, saved, finalState, cost⟩
        have validRest : Legal S (S.successor a x) (rest.map PProd.fst) := by
          simpa [Legal, legal] using valid
        have ⟨observed, stored⟩ :
            S.reading a x legal = y ∧ replayArchive S (S.successor a x) (rest.map PProd.fst) = rest := by
          simpa [replayArchive, visibleArchive, legal] using saved
        exact ⟨⟨S.successor a x, S.reading a x legal⟩, by simp [replayStep, legal], observed,
          clock S (S.successor a x) (rest.map PProd.fst),
          (ih _ _).mpr ⟨validRest, stored, finalState, rfl⟩, cost⟩
    · simp [replayStep, Legal, legal]


private theorem synchronized_iff_archives (S : System X A Y) (x y : X) (word : List A) :
    SynchronizedPath S x y word ↔
      Legal S x word ∧ Legal S y word ∧ replayArchive S x word = replayArchive S y word := by
  induction word generalizing x y with
  | nil => simp [SynchronizedPath, Legal, replayArchive, visibleArchive]
  | cons a tail ih =>
    let := S.domainDecidable a x
    let := S.domainDecidable a y
    by_cases hx : S.domain a x
    · by_cases hy : S.domain a y
      · have next := ih (S.successor a x) (S.successor a y)
        simp [SynchronizedPath, SynchronizedEdge, Legal, replayArchive, visibleArchive, hx, hy,
          next, and_left_comm]
      · simp [SynchronizedPath, SynchronizedEdge, Legal, hy]
    · simp [SynchronizedPath, SynchronizedEdge, Legal, hx]

private theorem weighted_iff_synchronized (S : System X A Y) (entries : List (PProd A Y))
    (origin destination : PProd X X) (gap : Int) :
    archiveWeightedWalk (replayStep S) (fun x a => S.cost a x) entries origin destination gap ↔
      let word := entries.map PProd.fst
      SynchronizedPath S origin.fst origin.snd word ∧ replayArchive S origin.fst word = entries ∧
      stateAfter S origin.fst word = destination.fst ∧ stateAfter S origin.snd word = destination.snd ∧
      (clock S origin.fst word).sub (clock S origin.snd word) = gap := by
  let word := entries.map PProd.fst
  constructor
  · rintro ⟨left, right, first, second, amount⟩
    obtain ⟨legalLeft, readLeft, stateLeft, clockLeft⟩ := (ends_visible_iff S _ _ _ _).mp first
    obtain ⟨legalRight, readRight, stateRight, clockRight⟩ := (ends_visible_iff S _ _ _ _).mp second
    exact ⟨(synchronized_iff_archives S _ _ word).mpr ⟨legalLeft, legalRight, readLeft.trans readRight.symm⟩,
      readLeft, stateLeft, stateRight, (congrArg₂ Int.sub clockLeft clockRight).symm.trans amount⟩
  · rintro ⟨sync, readLeft, stateLeft, stateRight, amount⟩
    obtain ⟨legalLeft, legalRight, same⟩ := (synchronized_iff_archives S _ _ word).mp sync
    exact ⟨clock S origin.fst word, clock S origin.snd word,
      (ends_visible_iff S _ _ _ _).mpr ⟨legalLeft, readLeft, stateLeft, rfl⟩,
      (ends_visible_iff S _ _ _ _).mpr ⟨legalRight, same.symm.trans readLeft, stateRight, rfl⟩, amount⟩


private theorem synchronized_replays (S : System X A Y) [DecidableEq Y] (x y : X) (word : List A)
    (sync : SynchronizedPath S x y word) :
    replay S x (replayArchive S x word) = some (clock S x word) ∧
      replay S y (replayArchive S x word) = some (clock S y word) := by
  obtain ⟨left, right, same⟩ := (synchronized_iff_archives S x y word).mp sync
  have actions := replayArchive_actions S x word left
  exact ⟨(replay_exact_iff S _ _ _).mpr (by rw [actions]; exact ⟨left, rfl, rfl⟩),
    (replay_exact_iff S _ _ _).mpr (by rw [actions]; exact ⟨right, same.symm, rfl⟩)⟩

private theorem weighted_word (S : System X A Y) (x y : X) (word : List A)
    (sync : SynchronizedPath S x y word) :
    archiveWeightedWalk (replayStep S) (fun x a => S.cost a x) (replayArchive S x word)
      ⟨x, y⟩ ⟨stateAfter S x word, stateAfter S y word⟩ ((clock S x word).sub (clock S y word)) := by
  apply (weighted_iff_synchronized S _ _ _ _).mpr
  have actions := replayArchive_actions S x word ((synchronized_iff_archives S x y word).mp sync).1
  change SynchronizedPath S x y _ ∧ _
  rw [actions]
  exact ⟨sync, rfl, rfl, rfl, rfl⟩

/-- All reachable closed returns have equal clocks and all short synchronized differences fit the spread. -/
def VisibleRadiusCertificate (S : System X A Y) (starts : List X) (budget spread : Nat) : Prop :=
  ∀ x ∈ starts, ∀ y ∈ starts,
    (∀ pref, SynchronizedPath S x y pref →
      let a := stateAfter S x pref
      let b := stateAfter S y pref
      ∀ loop, SynchronizedPath S a b loop → stateAfter S a loop = a → stateAfter S b loop = b →
        clock S a loop = clock S b loop) ∧
    (∀ word, word.length ≤ budget → SynchronizedPath S x y word →
      Int.le ((clock S x word).sub (clock S y word)) (Int.ofNat spread) ∧
      Int.le ((clock S y word).sub (clock S x word)) (Int.ofNat spread))

private theorem finite_certificate_visible_iff (S : System X A Y) [DecidableEq Y]
    (starts states : List X) (spread : Nat) :
    ArchiveRadiusCertificate (replayStep S) (fun x a => S.cost a x) (fun y z => decide (y = z))
      starts states spread ↔ VisibleRadiusCertificate S starts (states.length.mul states.length.pred) spread := by
  constructor
  · intro certificate x xAllowed y yAllowed
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp xAllowed
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp yAllowed
    obtain ⟨zero, short⟩ := certificate i j x y
      ((archiveStartAt_getElem? starts i).trans hi) ((archiveStartAt_getElem? starts j).trans hj)
    constructor
    · intro pref startsSync a b loop cycle staysLeft staysRight
      have returns := weighted_word S a b loop cycle
      rw [staysLeft, staysRight] at returns
      exact Int.sub_eq_zero.mp (zero (weighted_word S x y pref startsSync) returns)
    · intro word bounded sync
      obtain ⟨left, right⟩ := synchronized_replays S x y word sync
      have length : (replayArchive S x word).length = word.length := by
        simpa using congrArg List.length
          (replayArchive_actions S x word ((synchronized_iff_archives S x y word).mp sync).1)
      exact short _ (length.symm ▸ bounded) _ _ left right
  · intro certificate i j x y hx hy
    obtain ⟨zero, short⟩ := certificate x
      (List.mem_of_getElem? ((archiveStartAt_getElem? starts i).symm.trans hx))
      y (List.mem_of_getElem? ((archiveStartAt_getElem? starts j).symm.trans hy))
    constructor
    · intro pref loop atPair offset gap reaches returns
      obtain ⟨first, _, a, b, _⟩ := (weighted_iff_synchronized S _ _ _ _).mp reaches
      obtain ⟨closed, _, aClosed, bClosed, amount⟩ := (weighted_iff_synchronized S _ _ _ _).mp returns
      have equalClocks := zero (pref.map PProd.fst) first (loop.map PProd.fst)
        (by simpa only [a, b] using closed) (by simpa only [a] using aClosed) (by simpa only [b] using bClosed)
      exact amount.symm.trans (Int.sub_eq_zero.mpr (by simpa only [a, b] using equalClocks))
    · intro archive within left right first second
      obtain ⟨legalLeft, readLeft, measureLeft⟩ := (replay_exact_iff S _ _ _).mp first
      obtain ⟨legalRight, readRight, measureRight⟩ := (replay_exact_iff S _ _ _).mp second
      have sync := (synchronized_iff_archives S x y (archive.map PProd.fst)).mpr
        ⟨legalLeft, legalRight, readLeft.trans readRight.symm⟩
      simpa only [measureLeft, measureRight] using short (archive.map PProd.fst) (by simpa using within) sync

/-- A uniform integer radius is equivalent to zero reachable closed differences and the short bound. -/
theorem visible_weighted_archive_radius_iff (S : System X A Y)
    (starts states : List X) (radius : Nat) (complete : ∀ x, x ∈ states) :
    HasVisibleArchiveDecoder S starts radius ↔
      VisibleRadiusCertificate S starts (states.length.mul states.length.pred) (radius.add radius) := by
  classical
  exact (visible_uniform_radius_iff S starts states radius complete).trans
    (finite_certificate_visible_iff S starts states (radius.add radius))

end D5.S3.ObserverMemory.Algorithms.WeightedArchiveClock
