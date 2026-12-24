/- GID: D5/S3/Combinatorics/SquareTilings/HistoryFibers
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:symbolic-square-tiling-proof)
   anchors: []
   utility: none
   digest: Develop history fibers for the enumeration of square tilings of the binary cube. -/

import D5.S3.Combinatorics.SquareTilings.HistoryLabels

/-! Develop history fibers for the enumeration of square tilings of the binary cube. -/

namespace GKW

open scoped BigOperators

namespace GKWSquareStage

variable {n : ℕ} {V : Type*} [DecidableEq V]

noncomputable def labelsOnMatching (vertices : Fin n → Finset V) (alive : Finset V)
    (history : List (Finset (Fin n))) (matching : Finset (Fin n)) (stages : ℕ)
    (hMatch : retainedHistory vertices alive history = matching) (hStages : history.length = stages) :
    matching → Fin stages :=
  fun e => (retainedLabel vertices alive history ⟨e.val, hMatch.symm ▸ e.property⟩).cast hStages

theorem taggedRetained_eq_labels (vertices : Fin n → Finset V)
    (hNonempty : ∀ e, (vertices e).Nonempty) (alive : Finset V)
    (history : List (Finset (Fin n))) (matching : Finset (Fin n)) (stages : ℕ)
    (hMatch : retainedHistory vertices alive history = matching) (hStages : history.length = stages)
    (j : ℕ) (e : Fin n) :
    (j, e) ∈ taggedHistory vertices (retainedStep vertices) alive history ↔
      ∃ h : e ∈ matching, j = (labelsOnMatching vertices alive history matching stages hMatch hStages
        ⟨e, h⟩).val := by
  constructor
  · intro h
    have he : e ∈ matching := hMatch ▸ (retainedHistory_iff_tagged vertices alive history e).mpr ⟨j, h⟩
    refine ⟨he, ?_⟩
    exact (retainedLabel_tag_iff vertices hNonempty alive history
      ⟨e, hMatch.symm ▸ he⟩ j).mp h
  · rintro ⟨he, h⟩
    exact (retainedLabel_tag_iff vertices hNonempty alive history
      ⟨e, hMatch.symm ▸ he⟩ j).mpr h

noncomputable def historyFiberLabels (vertices : Fin n → Finset V) (alive : Finset V)
    (histories : Finset (List (Finset (Fin n)))) (matching : Finset (Fin n)) (stages : ℕ)
    (hMatch : ∀ h ∈ histories, retainedHistory vertices alive h = matching)
    (hStages : ∀ h ∈ histories, h.length = stages) :
    Finset (matching → Fin stages) := by
  classical
  exact histories.attach.image (fun h =>
    labelsOnMatching vertices alive h.val matching stages
      (hMatch h.val h.property) (hStages h.val h.property))

noncomputable def possibleDiscarded (n stages maxDiscarded : ℕ) :
    Finset (Finset (ℕ × Fin n)) :=
  ((Finset.range stages) ×ˢ (Finset.univ : Finset (Fin n))).powerset.filter
    (fun tagged => tagged.card ≤ maxDiscarded)

theorem possibleDiscarded_card (n stages maxDiscarded : ℕ) :
    (possibleDiscarded n stages maxDiscarded).card =
      ∑ j ∈ Finset.range (maxDiscarded + 1), (stages * n).choose j := by
  let pool := Finset.range stages ×ˢ (Finset.univ : Finset (Fin n))
  have hMap : ∀ t ∈ possibleDiscarded n stages maxDiscarded, t.card ∈ Finset.range (maxDiscarded + 1) :=
    fun _ ht => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp ht).2)
  rw [Finset.card_eq_sum_card_fiberwise hMap]
  apply Finset.sum_congr rfl
  intro j hj
  have hjle := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hSet : (possibleDiscarded n stages maxDiscarded).filter (fun t => t.card = j) =
      pool.powersetCard j := by
    ext t
    simp only [possibleDiscarded, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ hjle⟩, h.2⟩⟩
  rw [hSet, Finset.card_powersetCard]
  simp [pool]

end GKWSquareStage

end GKW
