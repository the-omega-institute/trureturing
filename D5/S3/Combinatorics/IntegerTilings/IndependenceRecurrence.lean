/- GID: D5/S3/Combinatorics/IntegerTilings/IndependenceRecurrence
   generality: G
   mirror-B: D5/B/S3/Combinatorics/IntegerTilings/IndependenceRecurrence
   mirror-E: none(waiver:symbolic-proof)
   anchors: []
   utility: kind=none
   digest: Compute finite graph independence numbers by splitting on a selected vertex. -/
import D5.S3.Combinatorics.IntegerTilings.SignatureCompression

/-! # Deletion recurrence for the independence number -/

namespace BKT

open Finset

/-- The largest independent subset of the given vertex set. -/
def indepOn {V : Type*} (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (U : Finset V) : ℕ :=
  (U.powerset.filter fun (S : Finset V) => G.IsIndepSet (S : Set V)).sup Finset.card

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem le_indepOn {U S : Finset V} (hU : S ⊆ U) (hS : G.IsIndepSet (S : Set V)) :
    S.card ≤ indepOn G U :=
  Finset.le_sup (f := Finset.card) (s := U.powerset.filter fun S : Finset V =>
    G.IsIndepSet (S : Set V)) (mem_filter.mpr ⟨mem_powerset.mpr hU, hS⟩)

private theorem indepOn_attained (U : Finset V) :
    ∃ S ⊆ U, G.IsIndepSet (S : Set V) ∧ S.card = indepOn G U := by
  let A := U.powerset.filter fun (S : Finset V) => G.IsIndepSet (S : Set V)
  have ha : A.Nonempty := ⟨∅, by simp [A, SimpleGraph.IsIndepSet]⟩
  obtain ⟨S, hS, hcard⟩ := Finset.exists_mem_eq_sup A ha Finset.card
  exact ⟨S, mem_powerset.mp (mem_filter.mp hS).1, (mem_filter.mp hS).2, hcard.symm⟩

theorem indepOn_univ [Fintype V] : indepOn G univ = G.indepNum := by
  obtain ⟨S, _, hi, he⟩ := indepOn_attained G univ
  obtain ⟨T, ht⟩ := G.exists_isNIndepSet_indepNum
  exact le_antisymm (he ▸ hi.card_le_indepNum)
    (ht.card_eq ▸ le_indepOn G (subset_univ T) ht.isIndepSet)

/-- Split independent sets by whether they contain the selected vertex. -/
theorem indepOn_erase (U : Finset V) {v : V} (hv : v ∈ U) :
    indepOn G U = max (indepOn G (U.erase v))
      (1 + indepOn G ((U.erase v).filter fun w => ¬G.Adj v w)) := by
  let N := (U.erase v).filter fun w => ¬G.Adj v w
  have hN : N ⊆ U.erase v := filter_subset _ _
  apply le_antisymm
  · obtain ⟨S, hs, hi, hc⟩ := indepOn_attained G U
    rw [← hc]
    by_cases hm : v ∈ S
    · apply le_trans _ (le_max_right _ _)
      have hsub : S.erase v ⊆ N := by
        intro w hw
        obtain ⟨hne, hw⟩ := mem_erase.mp hw
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨hne, hs hw⟩, hi hm hw hne.symm⟩
      have h := le_indepOn G hsub (hi.mono (show (↑(S.erase v) : Set V) ⊆ ↑S from erase_subset ..))
      rw [card_erase_of_mem hm] at h
      change S.card ≤ 1 + indepOn G N
      have hpos := card_pos.mpr ⟨v, hm⟩
      omega
    · exact (le_indepOn G (subset_erase.mpr ⟨hs, hm⟩) hi).trans (le_max_left _ _)
  · apply max_le
    · obtain ⟨S, hs, hi, he⟩ := indepOn_attained G (U.erase v)
      exact he ▸ le_indepOn G (hs.trans (erase_subset ..)) hi
    · obtain ⟨S, hs, hi, he⟩ := indepOn_attained G N
      have hnv : v ∉ S := fun h => (mem_erase.mp (hN (hs h))).1 rfl
      have hsub : insert v S ⊆ U := insert_subset hv (hs.trans (hN.trans (erase_subset ..)))
      have hind : G.IsIndepSet (↑(insert v S) : Set V) := by
        intro x hx y hy hne
        change x ∈ insert v S at hx
        change y ∈ insert v S at hy
        rcases mem_insert.mp hx with rfl | hxS
        · rcases mem_insert.mp hy with rfl | hy
          · exact (hne rfl).elim
          · exact (mem_filter.mp (hs hy)).2
        · rcases mem_insert.mp hy with rfl | hy
          · exact fun hadj => (mem_filter.mp (hs hxS)).2 hadj.symm
          · exact hi hxS hy hne
      simpa [card_insert_of_notMem hnv, he, Nat.add_comm] using le_indepOn G hsub hind

end BKT
