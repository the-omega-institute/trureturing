/- GID: D5/S3/StatisticalMechanics/CellularAutomata/PeriodicPredecessors
   generality: G
   mirror-B: D5/B/S3/StatisticalMechanics/CellularAutomata/PeriodicPredecessors
   mirror-E: none(waiver:periodic-predecessor-criterion)
   anchors: []
   utility: none
   digest: Periodic predecessors are equivalent to closed walks of overlapping labeled cell pairs. -/

import D5.S3.StatisticalMechanics.CellularAutomata.Rule110.PeriodicColumns

set_option autoImplicit false

namespace D5.S3.StatisticalMechanics.CellularAutomata.PeriodicPredecessors

open Rule110PeriodicColumns (next prev)

/-- A radius-one target has a predecessor on a nonempty periodic ring exactly when
its symbols label a closed walk in the graph of overlapping adjacent cell pairs. -/
theorem predecessor_iff_labeled_closed_walk
    {Alphabet : Type} {n : Nat}
    (rule : Alphabet → Alphabet → Alphabet → Alphabet)
    (target : Fin (n + 1) → Alphabet) :
    let successor := fun (i : Fin (n + 1)) => next i
    (∃ source : Fin (n + 1) → Alphabet, ∀ i,
      rule (source (prev i)) (source i) (source (next i)) = target i) ↔
    (∃ vertex : Fin (n + 1) → Alphabet × Alphabet, ∀ i,
      (vertex i).2 = (vertex (successor i)).1 ∧
      rule (vertex i).1 (vertex i).2 (vertex (successor i)).2 = target i) := by
  dsimp only
  have nextPrev (i : Fin (n + 1)) : next (prev i) = i := by
    apply Fin.ext
    simp [next, prev, Nat.add_assoc, Nat.mod_eq_of_lt i.isLt]
  have prevNext (i : Fin (n + 1)) : prev (next i) = i := by
    apply Fin.ext
    simp [next, prev, Nat.add_assoc, Nat.add_comm 1 n, Nat.mod_eq_of_lt i.isLt]
  constructor
  · rintro ⟨source, sourceCorrect⟩
    refine ⟨fun i => (source (prev i), source i), ?_⟩
    intro i
    exact ⟨congrArg source (prevNext i).symm, sourceCorrect i⟩
  · rintro ⟨vertex, edge⟩
    refine ⟨fun i => (vertex i).2, ?_⟩
    intro i
    have overlaps : (vertex (prev i)).2 = (vertex i).1 := by
      simpa only [nextPrev] using (edge (prev i)).1
    change rule (vertex (prev i)).2 (vertex i).2 (vertex (next i)).2 = target i
    rw [overlaps]
    exact (edge i).2

end D5.S3.StatisticalMechanics.CellularAutomata.PeriodicPredecessors
