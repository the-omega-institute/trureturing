/- GID: D5/S3/Combinatorics/Graph/LadderCut/ColumnStartUpdate
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/LadderCut/ColumnStartUpdate
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: One vertex deletion updates the count of ladder starts by local losses. -/

import D5.S3.Combinatorics.Graph.LadderCut.ColumnStarts

/-! The occupied column count splits into starts and joined boundaries.
A single deletion changes the two counts only at the deleted vertex's column
and its incident boundaries. -/

set_option autoImplicit false

namespace BipartiteLadder

variable {n : ℕ} [NeZero n]

private local instance occupiedDecidable (d : Finset (Vertex n)) (i : Fin n) :
    Decidable (columnOccupied d i) := by
  unfold columnOccupied
  infer_instance

private local instance joinedDecidable (twisted : Bool) (hn : 2 ≤ n) (d : Finset (Vertex n))
    (i : Fin n) : Decidable (railJoined twisted hn d i) := by
  letI (u v : Vertex n) : Decidable ((rowGraph n twisted hn).Adj u v) := by
    change Decidable
      ((v.1 = u.1 ∧ v.2 = !u.2) ∨
        (v.1 = next u.1 ∧ v.2 = nextRail twisted u.1 u.2) ∨
        (u.1 = next v.1 ∧ u.2 = nextRail twisted v.1 v.2))
    infer_instance
  unfold railJoined
  infer_instance

private def occupied (d : Finset (Vertex n)) : Finset (Fin n) :=
  Finset.univ.filter (columnOccupied d)

private def joined (twisted : Bool) (hn : 2 ≤ n) (d : Finset (Vertex n)) : Finset (Fin n) :=
  Finset.univ.filter (railJoined twisted hn d)

private def starts (twisted : Bool) (hn : 2 ≤ n) (d : Finset (Vertex n)) : Finset (Fin n) :=
  (occupied d).filter fun j => ¬ railJoined twisted hn d (prev j)

/-- Count occupied columns with no surviving incoming rail. -/
def startCount (twisted : Bool) (hn : 2 ≤ n) (d : Finset (Vertex n)) : ℕ :=
  (starts twisted hn d).card

/-- The incident boundary indices that lose their last surviving rail. -/
def lostBoundaries (twisted : Bool) (hn : 2 ≤ n) (d : Finset (Vertex n))
    (v : Vertex n) : Finset (Fin n) :=
  ({prev v.1, v.1} : Finset (Fin n)).filter fun j => railJoined twisted hn d j ∧
    ¬ railJoined twisted hn (insert v d) j

/-- For a surviving vertex, its column loses occupancy exactly when it is empty afterward. -/
def occupancyLoss (d : Finset (Vertex n)) (v : Vertex n) : ℕ :=
  if columnOccupied (insert v d) v.1 then 0 else 1

omit [NeZero n] in
private theorem mem_occupied (d : Finset (Vertex n)) (j : Fin n) :
    j ∈ occupied d ↔ columnOccupied d j := by
  simp [occupied]

private theorem mem_joined (twisted : Bool) (hn : 2 ≤ n) (d : Finset (Vertex n))
    (j : Fin n) : j ∈ joined twisted hn d ↔ railJoined twisted hn d j := by
  simp [joined]

private theorem prev_next_column (j : Fin n) : prev (next j) = j := by
  simp [prev, next]

/-- The finset count uses precisely the indices of the frozen subtype. -/
theorem natCard_columnStart (twisted : Bool) (hn : 2 ≤ n) (d : Finset (Vertex n)) :
    Nat.card (ColumnStart twisted hn d) = startCount twisted hn d := by
  have hmem (j : Fin n) :
      j ∈ starts twisted hn d ↔ columnOccupied d j ∧ ¬ railJoined twisted hn d (prev j) := by
    simp only [starts, Finset.mem_filter, mem_occupied]
  let e : ColumnStart twisted hn d ≃ ↥(starts twisted hn d) :=
    { toFun := fun a => ⟨a.1.1, (hmem _).mpr ⟨a.1.2, a.2⟩⟩
      invFun := fun j => ⟨⟨j.1, ((hmem _).mp j.2).1⟩, ((hmem _).mp j.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  rfl

/-- The successor map sends joined outgoing boundaries to occupied columns with
a joined incoming boundary. The other occupied columns are the starts. -/
private theorem occupied_partition (twisted : Bool) (hn : 2 ≤ n) (d : Finset (Vertex n)) :
    (joined twisted hn d).card + startCount twisted hn d = (occupied d).card := by
  let e : Fin n ≃ Fin n :=
    { toFun := next, invFun := prev, left_inv := prev_next_column, right_inv := next_prev }
  have hmap : (joined twisted hn d).map e.toEmbedding =
      (occupied d).filter (fun j => railJoined twisted hn d (prev j)) := by
    ext j
    simp only [Finset.mem_map, Equiv.toEmbedding_apply, Finset.mem_filter, mem_joined,
      mem_occupied, e, Equiv.coe_fn_mk]
    constructor
    · rintro ⟨k, hk, rfl⟩
      refine ⟨?_, by simpa only [prev_next_column] using hk⟩
      obtain ⟨_, c, _, hc, _⟩ := hk
      exact ⟨c, hc⟩
    · exact fun h => ⟨prev j, h.2, next_prev j⟩
  have hcard := congrArg Finset.card hmap
  rw [Finset.card_map] at hcard
  rw [hcard]
  exact Finset.card_filter_add_card_filter_not _

omit [NeZero n] in
private theorem occupied_after_iff (d : Finset (Vertex n)) (v : Vertex n) (j : Fin n)
    (hj : j ≠ v.1) : columnOccupied (insert v d) j ↔ columnOccupied d j := by
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨b, fun h => hb (Finset.mem_insert_of_mem h)⟩
  · rintro ⟨b, hb⟩
    have hne : (j, b) ≠ v := fun h => hj (congrArg Prod.fst h)
    exact ⟨b, by simp [hne, hb]⟩

omit [NeZero n] in
private theorem occupied_card_after (d : Finset (Vertex n)) (v : Vertex n) (hv : v ∉ d) :
    occupancyLoss d v + (occupied (insert v d)).card = (occupied d).card := by
  have hsubset : occupied (insert v d) ⊆ occupied d := by
    intro j hj
    obtain ⟨b, hb⟩ := (mem_occupied _ _).mp hj
    exact (mem_occupied _ _).mpr ⟨b, fun h => hb (Finset.mem_insert_of_mem h)⟩
  have hloss : occupied d \ occupied (insert v d) =
      if columnOccupied (insert v d) v.1 then ∅ else {v.1} := by
    ext j
    simp only [Finset.mem_sdiff, mem_occupied]
    by_cases hj : j = v.1
    · subst j
      have hold : columnOccupied d v.1 := ⟨v.2, by simpa using hv⟩
      by_cases h : columnOccupied (insert v d) v.1 <;> simp [h, hold]
    · rw [occupied_after_iff d v j hj]
      by_cases h : columnOccupied (insert v d) v.1 <;> simp [h, hj]
  have hcard : (occupied d \ occupied (insert v d)).card = occupancyLoss d v := by
    rw [hloss]
    by_cases h : columnOccupied (insert v d) v.1 <;> simp [occupancyLoss, h]
  rw [← hcard]
  exact Finset.card_sdiff_add_card_eq_card hsubset

private theorem joined_after_iff (twisted : Bool) (hn : 2 ≤ n) (d : Finset (Vertex n))
    (v : Vertex n) (j : Fin n) (hi : j ≠ v.1) (hp : j ≠ prev v.1) :
    railJoined twisted hn (insert v d) j ↔ railJoined twisted hn d j := by
  constructor
  · rintro ⟨b, c, hb, hc, ha⟩
    exact ⟨b, c, fun h => hb (Finset.mem_insert_of_mem h),
      fun h => hc (Finset.mem_insert_of_mem h), ha⟩
  · rintro ⟨b, c, hb, hc, ha⟩
    have hleft : (j, b) ≠ v := fun h => hi (congrArg Prod.fst h)
    have hright : (next j, c) ≠ v := by
      intro h
      apply hp
      calc
        j = prev (next j) := (prev_next_column j).symm
        _ = prev v.1 := congrArg prev (congrArg Prod.fst h)
    exact ⟨b, c, by simp [hleft, hb], by simp [hright, hc], ha⟩

private theorem joined_card_after (twisted : Bool) (hn : 2 ≤ n) (d : Finset (Vertex n))
    (v : Vertex n) :
    (lostBoundaries twisted hn d v).card + (joined twisted hn (insert v d)).card =
      (joined twisted hn d).card := by
  have hsubset : joined twisted hn (insert v d) ⊆ joined twisted hn d := by
    intro j hj
    obtain ⟨b, c, hb, hc, ha⟩ := (mem_joined _ _ _ _).mp hj
    exact (mem_joined _ _ _ _).mpr ⟨b, c, fun h => hb (Finset.mem_insert_of_mem h),
      fun h => hc (Finset.mem_insert_of_mem h), ha⟩
  have hloss : joined twisted hn d \ joined twisted hn (insert v d) =
      lostBoundaries twisted hn d v := by
    ext j
    simp only [lostBoundaries, Finset.mem_sdiff, Finset.mem_filter, mem_joined,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hold, hnew⟩
      refine ⟨?_, hold, hnew⟩
      by_contra! hoff
      exact hnew ((joined_after_iff twisted hn d v j hoff.2 hoff.1).mpr hold)
    · exact And.right
  rw [← hloss]
  exact Finset.card_sdiff_add_card_eq_card hsubset

/-- Deleting a surviving vertex changes the start count by local occupancy
and boundary losses. The two cyclic boundary indices remain distinct at n = 2. -/
theorem columnStart_insert (twisted : Bool) (hn : 2 ≤ n) (d : Finset (Vertex n))
    (v : Vertex n) (hv : v ∉ d) :
    Nat.card (ColumnStart twisted hn (insert v d)) + occupancyLoss d v =
      Nat.card (ColumnStart twisted hn d) + (lostBoundaries twisted hn d v).card := by
  rw [natCard_columnStart, natCard_columnStart]
  have hbefore := occupied_partition twisted hn d
  have hafter := occupied_partition twisted hn (insert v d)
  have hoccupied := occupied_card_after d v hv
  have hjoined := joined_card_after twisted hn d v
  omega

end BipartiteLadder
