/- GID: D5/S3/ObserverMemory/Algorithms/WeightedArchiveClockPrefix
   generality: G
   mirror-B: D5/B/S3/ObserverMemory/Algorithms/WeightedArchiveClockPrefix
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A decoder through a finite horizon exists exactly when each compatible clock spread fits twice its radius. -/

import D5.S3.ObserverMemory.Algorithms.ArchiveClockRecovery
import Mathlib.Order.Int.LeastGreatest

namespace D5.S3.ObserverMemory.Algorithms.WeightedArchiveClockPrefix
open ArchiveClockRecovery

variable {X A Y : Type*}

def HasVisibleArchiveDecoderThrough (S : System X A Y) (starts : List X)
    (limit radius : Nat) : Prop :=
  ∃ decode : List (A × Y) → Int, ∀ x ∈ starts, ∀ word, Legal S x word →
    word.length ≤ limit →
    let estimate := decode (visibleArchive S x word)
    clock S x word ≤ estimate + (radius : Int) ∧ estimate ≤ clock S x word + (radius : Int)

theorem has_visible_archive_decoder_through_iff (S : System X A Y)
    (starts : List X) (limit radius : Nat) :
    HasVisibleArchiveDecoderThrough S starts limit radius ↔
      ∀ x ∈ starts, ∀ y ∈ starts, ∀ left right,
        left.length ≤ limit → right.length ≤ limit →
        Legal S x left → Legal S y right → visibleArchive S x left = visibleArchive S y right →
        clock S x left - clock S y right ≤ (radius : Int) + radius := by
  classical
  constructor
  · rintro ⟨decode, fitted⟩ x hx y hy left right leftShort rightShort leftLegal rightLegal same
    have leftBound := fitted x hx left leftLegal leftShort
    have rightBound := fitted y hy right rightLegal rightShort
    dsimp only at leftBound rightBound
    rw [← same] at rightBound
    omega
  · intro bounded
    let possible (archive : List (A × Y)) (value : Int) : Prop :=
      ∃ x ∈ starts, ∃ word, word.length ≤ limit ∧ Legal S x word ∧
        visibleArchive S x word = archive ∧ clock S x word = value
    have pairBound (archive : List (A × Y)) {c d : Int}
        (hc : possible archive c) (hd : possible archive d) :
        c - d ≤ (radius : Int) + radius := by
      obtain ⟨x, hx, left, leftShort, leftLegal, leftArchive, rfl⟩ := hc
      obtain ⟨y, hy, right, rightShort, rightLegal, rightArchive, rfl⟩ := hd
      exact bounded x hx y hy left right leftShort rightShort leftLegal rightLegal
        (leftArchive.trans rightArchive.symm)
    have least (archive : List (A × Y)) (found : ∃ c, possible archive c) :
        ∃ low, possible archive low ∧ ∀ c, possible archive c → low ≤ c := by
      obtain ⟨sample, hs⟩ := found
      refine Int.exists_least_of_bdd ⟨sample - (radius : Int) - radius, ?_⟩ ⟨sample, hs⟩
      intro c hc
      have spread := pairBound archive hs hc
      omega
    refine ⟨fun archive => if found : ∃ c, possible archive c
      then Classical.choose (least archive found) + (radius : Int) else 0, ?_⟩
    intro x hx word legal short
    let archive := visibleArchive S x word
    have member : possible archive (clock S x word) := ⟨x, hx, word, short, legal, rfl, rfl⟩
    let found : ∃ c, possible archive c := ⟨_, member⟩
    obtain ⟨lowPossible, minimal⟩ := Classical.choose_spec (least archive found)
    have spread := pairBound archive member lowPossible
    have lower := minimal _ member
    change clock S x word ≤ (if h : ∃ c, possible archive c
        then Classical.choose (least archive h) + (radius : Int) else 0) + (radius : Int) ∧
      (if h : ∃ c, possible archive c then Classical.choose (least archive h) + (radius : Int)
        else 0) ≤ clock S x word + (radius : Int)
    rw [dite_eq_left found]
    omega

end D5.S3.ObserverMemory.Algorithms.WeightedArchiveClockPrefix
