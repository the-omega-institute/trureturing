/- GID: D5/S3/Combinatorics/Graph/LadderCut/EarlierCandidates
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/LadderCut/EarlierCandidates
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Local rail alignment gives the exact earlier-candidate filter. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Combinatorics.Graph.LadderCut.InteriorSupport

/-! At width at least three, rail alignment at the two incident boundaries
determines which single deletions increase the column-start count. -/

set_option autoImplicit false

namespace BipartiteLadder

open private row_adj_next_iff nextRail_involutive railJoined_of_full_left
  railJoined_of_full_right from D5.S3.Combinatorics.Graph.LadderCut.FourDeletionColumns
open private joinedDecidable from D5.S3.Combinatorics.Graph.LadderCut.ColumnStartUpdate
open private card_subset_pair from D5.S3.Combinatorics.Graph.LadderCut.InteriorSupport

variable {n : ℕ} [NeZero n]

/-- Row b survives and is the only survivor of column i. -/
def soleSurvivor (d : Finset (Vertex n)) (i : Fin n) (b : Bool) : Prop :=
  (i, b) ∉ d ∧ (i, !b) ∈ d

private instance (d : Finset (Vertex n)) (i : Fin n) (b : Bool) :
    Decidable (soleSurvivor d i b) := by
  unfold soleSurvivor
  infer_instance

/-- A singleton with two joined boundaries, or a full column with a rail to
a neighboring singleton on the matched row. -/
def earlierCandidate (twisted : Bool) (hn : 3 ≤ n) (d : Finset (Vertex n))
    (w : Vertex n) : Prop :=
  (soleSurvivor d w.1 w.2 ∧ railJoined twisted (by omega) d (prev w.1) ∧
    railJoined twisted (by omega) d w.1) ∨
  ((∀ r : Bool, (w.1, r) ∉ d) ∧
    (soleSurvivor d (prev w.1) (nextRail twisted (prev w.1) w.2) ∨
      soleSurvivor d (next w.1) (nextRail twisted w.1 w.2)))

private instance (twisted : Bool) (hn : 3 ≤ n) (d : Finset (Vertex n))
    (w : Vertex n) : Decidable (earlierCandidate twisted hn d w) := by
  letI (i : Fin n) := joinedDecidable twisted (by omega : 2 ≤ n) d i
  unfold earlierCandidate
  infer_instance

/-- Keep the earlier vertices satisfying the local rail test. Each vertex is
tested once even when both neighboring columns qualify. -/
def earlierCandidates (twisted : Bool) (hn : 3 ≤ n) (d P : Finset (Vertex n)) :
    Finset (Vertex n) :=
  P.filter (earlierCandidate twisted hn d)

omit [NeZero n] in
private theorem sole_row {d : Finset (Vertex n)} {i : Fin n} {b r : Bool}
    (hs : soleSurvivor d i b) (hr : (i, r) ∉ d) : r = b := by
  by_contra h
  exact hr ((Bool.eq_not_of_ne h).symm ▸ hs.2)

omit [NeZero n] in
private theorem nextRail_not (t : Bool) (i : Fin n) (b : Bool) :
    nextRail t i (!b) = !nextRail t i b := by
  unfold nextRail
  split <;> rfl

omit [NeZero n] in
private theorem other_column_survives {d : Finset (Vertex n)} {i j : Fin n}
    (h : j ≠ i) (b r : Bool) :
    (j, r) ∉ insert (i, b) d ↔ (j, r) ∉ d := by
  simp [h]

omit [NeZero n] in
private theorem sole_after_full {d : Finset (Vertex n)} {i : Fin n} {b : Bool}
    (hfull : ∀ r : Bool, (i, r) ∉ d) : soleSurvivor (insert (i, b) d) i (!b) := by
  simp [soleSurvivor, hfull]

omit [NeZero n] in
private theorem empty_after_sole {d : Finset (Vertex n)} {i : Fin n} {b : Bool}
    (hs : soleSurvivor d i b) : ¬ columnOccupied (insert (i, b) d) i := by
  rintro ⟨r, hr⟩
  by_cases h : r = b
  · exact hr (h.symm ▸ Finset.mem_insert_self _ _)
  · exact hr ((Bool.eq_not_of_ne h).symm ▸ Finset.mem_insert_of_mem hs.2)

private theorem loss_outgoing_full_iff (t : Bool) (hn : 3 ≤ n)
    (d : Finset (Vertex n)) (i : Fin n) (b : Bool) (hfull : ∀ r : Bool, (i, r) ∉ d) :
    (railJoined t (by omega) d i ∧ ¬ railJoined t (by omega) (insert (i, b) d) i) ↔
      soleSurvivor d (next i) (nextRail t i b) := by
  have hne := next_ne (by omega : 2 ≤ n) i
  have hsole := sole_after_full (b := b) hfull
  constructor
  · rintro ⟨⟨r, c, hr, hc, ha⟩, hafter⟩
    have hrb : r = b := by
      by_contra h
      apply hafter
      refine ⟨r, c, ?_, (other_column_survives hne b c).mpr hc, ha⟩
      simpa [h] using hr
    subst r
    have hc_eq := (row_adj_next_iff t hn i b c).mp ha
    subst c
    have hmate := (other_column_survives hne b (nextRail t i b)).mpr hc
    obtain ⟨_, r, _, _, hr, hother, _⟩ :=
      (not_railJoined_iff_nonmatchingSurvivors t hn ⟨!b, hsole.1⟩ ⟨_, hmate⟩).mp hafter
    have he := sole_row ⟨hr, hother⟩ hmate
    exact ⟨hc, by simpa [he, hne] using hother⟩
  · intro hs
    have hmate := (other_column_survives hne b (nextRail t i b)).mpr hs.1
    refine ⟨railJoined_of_full_left t hn hfull ⟨_, hs.1⟩, ?_⟩
    apply (not_railJoined_iff_nonmatchingSurvivors t hn ⟨!b, hsole.1⟩ ⟨_, hmate⟩).mpr
    refine ⟨!b, nextRail t i b, hsole.1, hsole.2, hmate,
      Finset.mem_insert_of_mem hs.2, ?_⟩
    rw [nextRail_not]
    exact fun h => (Bool.not_eq_self _).mp h.symm

private theorem loss_incoming_full_iff (t : Bool) (hn : 3 ≤ n)
    (d : Finset (Vertex n)) (i : Fin n) (b : Bool) (hfull : ∀ r : Bool, (i, r) ∉ d) :
    (railJoined t (by omega) d (prev i) ∧
      ¬ railJoined t (by omega) (insert (i, b) d) (prev i)) ↔
      soleSurvivor d (prev i) (nextRail t (prev i) b) := by
  have hne := prev_ne (by omega : 2 ≤ n) i
  have hsole := sole_after_full (b := b) hfull
  have hright : columnOccupied (insert (i, b) d) (next (prev i)) := by
    rw [next_prev]
    exact ⟨!b, hsole.1⟩
  constructor
  · rintro ⟨⟨r, c, hr, hc, ha⟩, hafter⟩
    have hcb : c = b := by
      by_contra h
      apply hafter
      refine ⟨r, c, (other_column_survives hne b r).mpr hr, ?_, ha⟩
      simpa [h] using hc
    subst c
    have hr_eq := congrArg (nextRail t (prev i)) ((row_adj_next_iff t hn (prev i) r b).mp ha)
    rw [nextRail_involutive] at hr_eq
    subst r
    have hmate := (other_column_survives hne b (nextRail t (prev i) b)).mpr hr
    obtain ⟨r, _, hr', hother, _, _, _⟩ :=
      (not_railJoined_iff_nonmatchingSurvivors t hn ⟨_, hmate⟩ hright).mp hafter
    have he := sole_row ⟨hr', hother⟩ hmate
    exact ⟨hr, by simpa [he, hne] using hother⟩
  · intro hs
    have hmate := (other_column_survives hne b (nextRail t (prev i) b)).mpr hs.1
    refine ⟨railJoined_of_full_right t hn ⟨_, hs.1⟩ (by rwa [next_prev]), ?_⟩
    apply (not_railJoined_iff_nonmatchingSurvivors t hn ⟨_, hmate⟩ hright).mpr
    refine ⟨nextRail t (prev i) b, !b, hmate, Finset.mem_insert_of_mem hs.2, ?_, ?_, ?_⟩
    · simpa only [next_prev] using hsole.1
    · simpa only [next_prev] using hsole.2
    · rw [nextRail_involutive]
      exact (Bool.not_eq_self b).mp

/-- Exact boundary loss count. The incoming and outgoing indices are distinct. -/
private theorem card_lostBoundaries (t : Bool) (hn : 2 ≤ n)
    (d : Finset (Vertex n)) (w : Vertex n) :
    (lostBoundaries t hn d w).card =
      (if prev w.1 ∈ lostBoundaries t hn d w then 1 else 0) +
      (if w.1 ∈ lostBoundaries t hn d w then 1 else 0) := by
  apply card_subset_pair _ (prev_ne hn w.1)
  intro j hj
  simp only [lostBoundaries, Finset.mem_filter] at hj
  exact hj.1

private theorem mem_lost_iff (t : Bool) (hn : 2 ≤ n)
    (d : Finset (Vertex n)) (w : Vertex n) {j : Fin n} (hj : j = prev w.1 ∨ j = w.1) :
    j ∈ lostBoundaries t hn d w ↔
      railJoined t hn d j ∧ ¬ railJoined t hn (insert w d) j := by
  simp [lostBoundaries, hj]

/-- For a surviving vertex, the local rail test holds exactly when deletion
loses more joined boundaries than occupied columns. -/
theorem earlier_candidate_iff (t : Bool) (hn : 3 ≤ n)
    (d : Finset (Vertex n)) (w : Vertex n) (hw : w ∉ d) :
    occupancyLoss d w < (lostBoundaries t (by omega) d w).card ↔
      earlierCandidate t hn d w := by
  classical
  unfold earlierCandidate
  rcases w with ⟨i, b⟩
  have hn₂ : 2 ≤ n := by omega
  rw [card_lostBoundaries]
  have hin := mem_lost_iff t hn₂ d (i, b) (Or.inl rfl)
  have hout := mem_lost_iff t hn₂ d (i, b) (Or.inr rfl)
  by_cases hother : (i, !b) ∈ d
  · have hs : soleSurvivor d i b := ⟨hw, hother⟩
    have hempty := empty_after_sole hs
    have hnotIn : ¬ railJoined t hn₂ (insert (i, b) d) (prev i) := by
      rintro ⟨r, c, _, hc, _⟩
      rw [next_prev] at hc
      exact hempty ⟨c, hc⟩
    have hnotOut : ¬ railJoined t hn₂ (insert (i, b) d) i := by
      rintro ⟨r, _, hr, _, _⟩
      exact hempty ⟨r, hr⟩
    have hnotFull : ¬ (∀ r : Bool, (i, r) ∉ d) := fun h => h (!b) hother
    have hprev : prev i ∈ lostBoundaries t hn₂ d (i, b) ↔ railJoined t hn₂ d (prev i) :=
      hin.trans (and_iff_left hnotIn)
    have hnext : i ∈ lostBoundaries t hn₂ d (i, b) ↔ railJoined t hn₂ d i :=
      hout.trans (and_iff_left hnotOut)
    simp only [hnotFull, false_and, or_false]
    by_cases hp : railJoined t hn₂ d (prev i) <;> by_cases hq : railJoined t hn₂ d i <;>
      simp [occupancyLoss, hempty, hs, hprev, hnext, hp, hq]
  · have hfull (r : Bool) : (i, r) ∉ d := by
      by_cases h : r = b
      · exact h.symm ▸ hw
      · exact (Bool.eq_not_of_ne h).symm ▸ hother
    have hocc : columnOccupied (insert (i, b) d) i :=
      ⟨!b, (sole_after_full hfull).1⟩
    have hnotSole : ¬ soleSurvivor d i b := fun h => hother h.2
    have hprev := hin.trans (loss_incoming_full_iff t hn d i b hfull)
    have hnext := hout.trans (loss_outgoing_full_iff t hn d i b hfull)
    by_cases hp : soleSurvivor d (prev i) (nextRail t (prev i) b) <;>
      by_cases hq : soleSurvivor d (next i) (nextRail t i b) <;>
      simp [occupancyLoss, hocc, hnotSole, hfull, hprev, hnext, hp, hq]

end BipartiteLadder
