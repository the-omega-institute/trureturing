/- GID: D5/S3/ObserverMemory/Algorithms/WeightedArchiveClock
   generality: G
   mirror-B: D5/B/S3/ObserverMemory/Algorithms/WeightedArchiveClock
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A finite certificate characterizes uniform approximation of weighted archive clocks. -/

import D5.S3.ObserverMemory.Algorithms.ArchiveClockRecovery
import Mathlib.Data.Finset.Prod
import OmegaBuild.Commands

compile_only_with_mathlib

/-! The visible archive criterion for a uniform clock estimate. -/

namespace D5.S3.ObserverMemory.Algorithms.WeightedArchiveClock
open D5.S3.ObserverMemory.Algorithms.ArchiveClockRecovery

variable {X A Y : Type*} (S : System X A Y)

private theorem state_append (x : X) (first last : List A) :
    stateAfter S x (first ++ last) = stateAfter S (stateAfter S x first) last := by
  induction first generalizing x with
  | nil => rfl
  | cons a first ih => exact ih (S.successor a x)

private theorem sync_append (x y : X) (first last : List A) :
    SynchronizedPath S x y (first ++ last) ↔
      SynchronizedPath S x y first ∧
        SynchronizedPath S (stateAfter S x first) (stateAfter S y first) last := by
  induction first generalizing x y with
  | nil => simp [SynchronizedPath, stateAfter]
  | cons a first ih => simp [SynchronizedPath, stateAfter, ih, and_assoc]

private theorem clock_append (x : X) (first last : List A) :
    clock S x (first ++ last) = clock S x first + clock S (stateAfter S x first) last := by
  induction first generalizing x with
  | nil => simp [clock, stateAfter]
  | cons a first ih => simp [clock, stateAfter, ih, Int.add_assoc]

private theorem sync_visible (x y : X) (word : List A) :
    SynchronizedPath S x y word ↔
      Legal S x word ∧ Legal S y word ∧ visibleArchive S x word = visibleArchive S y word := by
  induction word generalizing x y with
  | nil => simp [SynchronizedPath, Legal, visibleArchive]
  | cons a tail ih =>
    let := S.domainDecidable a x
    let := S.domainDecidable a y
    by_cases hx : S.domain a x
    · by_cases hy : S.domain a y
      · have next := ih (S.successor a x) (S.successor a y)
        simp [SynchronizedPath, SynchronizedEdge, Legal, visibleArchive, hx, hy, next, and_left_comm]
      · simp [SynchronizedPath, SynchronizedEdge, Legal, hy]
    · simp [SynchronizedPath, SynchronizedEdge, Legal, hx]

private theorem archive_actions (x : X) (word : List A) (legal : Legal S x word) :
    (visibleArchive S x word).map Prod.fst = word := by
  induction word generalizing x with
  | nil => rfl
  | cons a tail ih =>
    rcases show S.domain a x ∧ Legal S (S.successor a x) tail from legal with ⟨here, later⟩
    let := S.domainDecidable a x
    simpa [visibleArchive, here] using ih (S.successor a x) later

private def gap (x y : X) (word : List A) : Int := clock S x word - clock S y word

private theorem gap_append (x y : X) (first last : List A) :
    gap S x y (first ++ last) = gap S x y first +
      gap S (stateAfter S x first) (stateAfter S y first) last := by
  unfold gap
  rw [clock_append, clock_append]
  omega

private def ZeroReturns (x y : X) : Prop :=
  ∀ pref, SynchronizedPath S x y pref →
    let a := stateAfter S x pref
    let b := stateAfter S y pref
    ∀ loop, SynchronizedPath S a b loop → stateAfter S a loop = a → stateAfter S b loop = b →
      clock S a loop = clock S b loop

def HasVisibleArchiveDecoder (S : System X A Y) (starts : List X) (radius : Nat) : Prop :=
  ∃ decode : List (A × Y) → Int, ∀ x ∈ starts, ∀ word, Legal S x word →
    let estimate := decode (visibleArchive S x word)
    Int.le (clock S x word) (estimate.add (Int.ofNat radius)) ∧
      Int.le estimate ((clock S x word).add (Int.ofNat radius))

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

private def departures (x y : X) : List A → List (X × X)
  | [] => []
  | a :: tail => (x, y) :: departures (S.successor a x) (S.successor a y) tail

private theorem departures_length (x y : X) (word : List A) :
    (departures S x y word).length = word.length := by
  induction word generalizing x y with
  | nil => rfl
  | cons a tail ih => simp [departures, ih]

private theorem departure_split (x y : X) (p : X × X) (word : List A)
    (present : p ∈ departures S x y word) :
    ∃ first last, word = first ++ last ∧ (stateAfter S x first, stateAfter S y first) = p := by
  induction word generalizing x y with
  | nil => exact (List.not_mem_nil present).elim
  | cons a tail ih =>
    rcases List.mem_cons.mp present with h | h
    · exact ⟨[], a :: tail, rfl, h.symm⟩
    · obtain ⟨first, last, rfl, ends⟩ := ih _ _ h
      exact ⟨a :: first, last, rfl, ends⟩

private theorem zero_returns_after (x y : X) (a : A) (edge : SynchronizedEdge S (x, y) a)
    (zero : ZeroReturns S x y) : ZeroReturns S (S.successor a x) (S.successor a y) := by
  intro pref synced
  exact zero (a :: pref) ⟨edge, synced⟩

private theorem shortest_departures (x y : X) (word : List A)
    (synced : SynchronizedPath S x y word) (zero : ZeroReturns S x y)
    (minimal : ∀ other : List A, other.length < word.length → SynchronizedPath S x y other →
      gap S x y other ≠ gap S x y word) :
    (departures S x y word).Nodup ∧ ∀ p ∈ departures S x y word, p.1 ≠ p.2 := by
  induction word generalizing x y with
  | nil => simp [departures]
  | cons a tail ih =>
    rcases show SynchronizedEdge S (x, y) a ∧ SynchronizedPath S (S.successor a x) (S.successor a y) tail
      from synced with ⟨edge, rest⟩
    have different : x ≠ y := by
      rintro rfl
      exact minimal [] (by simp) trivial (by simp [gap])
    have tailMinimal : ∀ shorter : List A, shorter.length < tail.length →
        SynchronizedPath S (S.successor a x) (S.successor a y) shorter →
        gap S (S.successor a x) (S.successor a y) shorter ≠
          gap S (S.successor a x) (S.successor a y) tail := by
      intro shorter length shortSync equal
      apply minimal (a :: shorter) (by simpa using length) ⟨edge, shortSync⟩
      unfold gap at *
      simp only [clock]
      omega
    obtain ⟨tailNodup, tailOffDiagonal⟩ :=
      ih _ _ rest (zero_returns_after S x y a edge zero) tailMinimal
    have new : (x, y) ∉ departures S (S.successor a x) (S.successor a y) tail := by
      intro repeats
      obtain ⟨first, last, htail, ends⟩ := departure_split S _ _ _ _ repeats
      have wordSplit : a :: tail = (a :: first) ++ last := by simp [htail]
      have atLeft : stateAfter S x (a :: first) = x := congrArg Prod.fst ends
      have atRight : stateAfter S y (a :: first) = y := congrArg Prod.snd ends
      have syncedParts := (sync_append S x y (a :: first) last).mp (wordSplit ▸ synced)
      have syncedLast : SynchronizedPath S x y last := by
        simpa only [atLeft, atRight] using syncedParts.2
      have loopZero : clock S x (a :: first) = clock S y (a :: first) :=
        zero [] trivial (a :: first) syncedParts.1 atLeft atRight
      have shorter : last.length < (a :: tail).length := by rw [wordSplit]; simp
      apply minimal last shorter syncedLast
      rw [wordSplit, gap_append, atLeft, atRight]
      simp [gap, loopZero]
    refine ⟨List.nodup_cons.mpr ⟨new, tailNodup⟩, ?_⟩
    intro p present
    rcases List.mem_cons.mp present with equal | tailPresent
    · simpa [equal] using different
    · exact tailOffDiagonal p tailPresent

private theorem short_same_gap (states : List X) (covers : ∀ x, x ∈ states) (x y : X)
    (zero : ZeroReturns S x y) (word : List A) (synced : SynchronizedPath S x y word) :
    ∃ shorter : List A, shorter.length ≤ states.length.mul states.length.pred ∧
      SynchronizedPath S x y shorter ∧ gap S x y shorter = gap S x y word := by
  classical
  let realizes (n : Nat) := ∃ w : List A, w.length = n ∧
    SynchronizedPath S x y w ∧ gap S x y w = gap S x y word
  have someWord : ∃ n, realizes n := ⟨word.length, word, rfl, synced, rfl⟩
  obtain ⟨shortest, size, path, amount⟩ := Nat.find_spec someWord
  have minimal : ∀ other : List A, other.length < shortest.length → SynchronizedPath S x y other →
      gap S x y other ≠ gap S x y shortest := by
    intro other less compatible equal
    have bound := Nat.find_min' someWord
      (show realizes other.length from ⟨other, rfl, compatible, equal.trans amount⟩)
    omega
  obtain ⟨noDuplicates, offDiagonal⟩ := shortest_departures S x y shortest path zero minimal
  let p := states.toFinset
  have subset : (departures S x y shortest).toFinset ⊆ p.offDiag := by
    intro pair member
    exact Finset.mem_offDiag.mpr ⟨List.mem_toFinset.mpr (covers pair.1),
      List.mem_toFinset.mpr (covers pair.2), offDiagonal pair (List.mem_toFinset.mp member)⟩
  have bound := Finset.card_le_card subset
  rw [List.toFinset_card_of_nodup noDuplicates, departures_length, Finset.offDiag_card] at bound
  have card : p.card ≤ states.length := List.toFinset_card_le states
  have product := Nat.mul_le_mul card (by exact Nat.pred_le_pred card)
  have factor (n : Nat) : n * n - n = n * n.pred := by
    cases n with
    | zero => rfl
    | succ n => rw [Nat.mul_succ]; simp
  exact ⟨shortest, by rw [factor] at bound; exact bound.trans product, path, amount⟩


private theorem repeated_return (x y : X) (loop : List A)
    (synced : SynchronizedPath S x y loop)
    (left : stateAfter S x loop = x) (right : stateAfter S y loop = y) (k : Nat) :
    ∃ word : List A, SynchronizedPath S x y word ∧
      gap S x y word = (k : Int) * gap S x y loop := by
  induction k with
  | zero => exact ⟨[], trivial, by simp [gap, clock]⟩
  | succ k ih =>
    obtain ⟨word, valid, cost⟩ := ih
    refine ⟨loop ++ word, (sync_append S x y loop word).mpr
      ⟨synced, by simpa only [left, right] using valid⟩, ?_⟩
    rw [gap_append, left, right, cost, Nat.cast_succ, add_mul, one_mul, add_comm]

private def AllBounded (starts : List X) (radius : Nat) : Prop :=
  ∀ x ∈ starts, ∀ y ∈ starts, ∀ word, SynchronizedPath S x y word →
    gap S x y word ≤ (radius : Int) + radius ∧ -gap S x y word ≤ (radius : Int) + radius

private theorem decoder_iff_bound (starts : List X) (radius : Nat) :
    HasVisibleArchiveDecoder S starts radius ↔ AllBounded S starts radius := by
  classical
  constructor
  · rintro ⟨decode, fitted⟩ x hx y hy word synced
    obtain ⟨legalLeft, legalRight, same⟩ := (sync_visible S x y word).mp synced
    have left : clock S x word ≤ decode (visibleArchive S x word) + (radius : Int) ∧
        decode (visibleArchive S x word) ≤ clock S x word + (radius : Int) :=
      fitted x hx word legalLeft
    have right : clock S y word ≤ decode (visibleArchive S y word) + (radius : Int) ∧
        decode (visibleArchive S y word) ≤ clock S y word + (radius : Int) :=
      fitted y hy word legalRight
    rw [← same] at right
    dsimp [gap]
    omega
  · intro bounded
    let possible (archive : List (A × Y)) : Finset Int :=
      let word := archive.map Prod.fst
      (starts.toFinset.filter (fun x => Legal S x word ∧ visibleArchive S x word = archive)).image
        (fun x => clock S x word)
    refine ⟨fun archive => if found : (possible archive).Nonempty
      then (possible archive).min' found + (radius : Int) else 0, ?_⟩
    intro x hx word legal
    let archive := visibleArchive S x word
    have actions := archive_actions S x word legal
    have member : clock S x word ∈ possible archive := by
      apply Finset.mem_image.mpr
      exact ⟨x, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hx,
        by rw [show archive.map Prod.fst = word from actions]; exact ⟨legal,rfl⟩⟩,
        congrArg (clock S x) actions⟩
    let found : (possible archive).Nonempty := ⟨_, member⟩
    let low := (possible archive).min' found
    have lowLe := Finset.min'_le (possible archive) (clock S x word) member
    have attainable := Finset.min'_mem (possible archive) found
    obtain ⟨y, yMember, cost⟩ := Finset.mem_image.mp attainable
    obtain ⟨yStart, yLegal, yArchive⟩ := Finset.mem_filter.mp yMember
    rw [show archive.map Prod.fst = word from actions] at yLegal yArchive cost
    have sync := (sync_visible S x y word).mpr ⟨legal, yLegal, yArchive.symm⟩
    have spread := (bounded x hx y (List.mem_toFinset.mp yStart) word sync).1
    change clock S x word ≤ (if h : (possible archive).Nonempty
        then (possible archive).min' h + (radius : Int) else 0) + (radius : Int) ∧
      (if h : (possible archive).Nonempty then (possible archive).min' h + (radius : Int) else 0) ≤
        clock S x word + (radius : Int)
    simp only [dite_eq_left found]
    change clock S x word ≤ low + (radius : Int) + (radius : Int) ∧
      low + (radius : Int) ≤ clock S x word + (radius : Int)
    unfold gap at spread
    change clock S y word = low at cost
    change low ≤ clock S x word at lowLe
    omega

private theorem bounded_iff_certificate (starts states : List X) (radius : Nat)
    (complete : ∀ x, x ∈ states) :
    AllBounded S starts radius ↔
      VisibleRadiusCertificate S starts (states.length.mul states.length.pred) (radius.add radius) := by
  constructor
  · intro bounded x hx y hy
    constructor
    · intro pref prefSync a b loop loopSync left right
      by_contra nonzero
      have unequal : gap S a b loop ≠ 0 := by
        simpa [gap, sub_eq_zero] using nonzero
      obtain ⟨k, large⟩ := exists_nat_gt ((radius : Int) + radius + |gap S x y pref|)
      obtain ⟨word, wordSync, amount⟩ := repeated_return S a b loop loopSync left right k
      have fullSync := (sync_append S x y pref word).mpr ⟨prefSync, wordSync⟩
      have fullBound := bounded x hx y hy (pref ++ word) fullSync
      rw [gap_append, show stateAfter S x pref = a from rfl,
        show stateAfter S y pref = b from rfl, amount] at fullBound
      have lower := neg_abs_le (gap S x y pref)
      have upper := le_abs_self (gap S x y pref)
      have kNonneg : (0 : Int) ≤ (k : Int) := Int.natCast_nonneg k
      by_cases positive : 0 < gap S a b loop
      · have ge : (1 : Int) ≤ gap S a b loop := by omega
        have grows := mul_le_mul_of_nonneg_left ge kNonneg
        simp only [mul_one] at grows
        omega
      · have le : gap S a b loop ≤ -1 := by omega
        have grows := mul_le_mul_of_nonneg_left le kNonneg
        simp only [mul_neg, mul_one] at grows
        omega
    · intro word _ synced
      have bounds := bounded x hx y hy word synced
      change clock S x word - clock S y word ≤ ((radius + radius : Nat) : Int) ∧
        clock S y word - clock S x word ≤ ((radius + radius : Nat) : Int)
      unfold gap at bounds
      omega
  · intro certificate x hx y hy word synced
    obtain ⟨zero, short⟩ := certificate x hx y hy
    obtain ⟨other, length, path, same⟩ := short_same_gap S states complete x y zero word synced
    have limits := short other length path
    change clock S x other - clock S y other ≤ ((radius + radius : Nat) : Int) ∧
      clock S y other - clock S x other ≤ ((radius + radius : Nat) : Int) at limits
    unfold gap at same ⊢
    omega

/-- A uniform integer radius is equivalent to zero reachable closed differences and the short bound. -/
theorem visible_weighted_archive_radius_iff (S : System X A Y)
    (starts states : List X) (radius : Nat) (complete : ∀ x, x ∈ states) :
    HasVisibleArchiveDecoder S starts radius ↔
      VisibleRadiusCertificate S starts (states.length.mul states.length.pred) (radius.add radius) :=
  (decoder_iff_bound S starts radius).trans (bounded_iff_certificate S starts states radius complete)

end D5.S3.ObserverMemory.Algorithms.WeightedArchiveClock
