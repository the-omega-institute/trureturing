/- GID: D5/S3/Combinatorics/SquareTilings/HistoryLabels
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:symbolic-square-tiling-proof)
   anchors: []
   utility: none
   digest: Develop history labels for the enumeration of square tilings of the binary cube. -/

import D5.S3.Combinatorics.SquareTilings.HistoryEncoding

/-! Develop history labels for the enumeration of square tilings of the binary cube. -/

namespace GKW

open scoped BigOperators

namespace GKWSquareStage

variable {n : ℕ} {V : Type*} [DecidableEq V]

theorem retainedHistory_iff_tagged (vertices : Fin n → Finset V) (alive : Finset V)
    (history : List (Finset (Fin n))) (edge : Fin n) :
    edge ∈ retainedHistory vertices alive history ↔
      ∃ j, (j, edge) ∈ taggedHistory vertices (retainedStep vertices) alive history := by
  induction history generalizing alive with
  | nil => simp [retainedHistory, taggedHistory]
  | cons choice tail ih =>
    constructor
    · intro h
      rcases Finset.mem_union.mp h with he | he
      · exact ⟨tail.length, Finset.mem_union_left _
          (Finset.mem_product.mpr ⟨Finset.mem_singleton_self _, he⟩)⟩
      · obtain ⟨j, hj⟩ := (ih _).mp he
        exact ⟨j, Finset.mem_union_right _ hj⟩
    · rintro ⟨j, hj⟩
      rcases Finset.mem_union.mp hj with h | h
      · exact Finset.mem_union_left _ (Finset.mem_product.mp h).2
      · exact Finset.mem_union_right _ ((ih _).mpr ⟨j, h⟩)

theorem retainedStep_disjoint_tail (vertices : Fin n → Finset V)
    (hNonempty : ∀ e, (vertices e).Nonempty) (alive : Finset V)
    (choice : Finset (Fin n)) (tail : List (Finset (Fin n))) :
    Disjoint (retainedStep vertices alive choice)
      (retainedHistory vertices (updateAlive vertices alive choice) tail) := by
  apply Finset.disjoint_left.mpr
  intro e he ht
  obtain ⟨u, hu⟩ := hNonempty e
  exact Finset.disjoint_left.mp (retainedStep_disjoint_next vertices alive choice he) hu
    (retainedHistory_vertices_subset vertices _ tail e ht hu)

theorem taggedRetained_unique (vertices : Fin n → Finset V) (hNonempty : ∀ e, (vertices e).Nonempty)
    (alive : Finset V) (history : List (Finset (Fin n))) (edge : Fin n) {i j : ℕ}
    (hi : (i, edge) ∈ taggedHistory vertices (retainedStep vertices) alive history)
    (hj : (j, edge) ∈ taggedHistory vertices (retainedStep vertices) alive history) :
    i = j := by
  induction history generalizing alive with
  | nil => simp [taggedHistory] at hi
  | cons choice tail ih =>
    let next := updateAlive vertices alive choice
    have hD := Finset.disjoint_left.mp (retainedStep_disjoint_tail vertices hNonempty alive choice tail)
    rcases Finset.mem_union.mp hi with hi | hi <;> rcases Finset.mem_union.mp hj with hj | hj
    · exact (Finset.mem_singleton.mp (Finset.mem_product.mp hi).1).trans
        (Finset.mem_singleton.mp (Finset.mem_product.mp hj).1).symm
    · exact (hD (Finset.mem_product.mp hi).2
        ((retainedHistory_iff_tagged vertices next tail edge).mpr ⟨j, hj⟩)).elim
    · exact (hD (Finset.mem_product.mp hj).2
        ((retainedHistory_iff_tagged vertices next tail edge).mpr ⟨i, hi⟩)).elim
    · exact ih next hi hj

noncomputable def retainedLabel (vertices : Fin n → Finset V) (alive : Finset V)
    (history : List (Finset (Fin n))) (edge : retainedHistory vertices alive history) :
    Fin history.length := by
  have h := (retainedHistory_iff_tagged vertices alive history edge.val).mp edge.property
  exact ⟨Classical.choose h,
    taggedHistory_lt_length vertices (retainedStep vertices) alive history (Classical.choose_spec h)⟩

theorem retainedLabel_spec (vertices : Fin n → Finset V) (alive : Finset V)
    (history : List (Finset (Fin n))) (edge : retainedHistory vertices alive history) :
    ((retainedLabel vertices alive history edge).val, edge.val) ∈
      taggedHistory vertices (retainedStep vertices) alive history :=
  Classical.choose_spec ((retainedHistory_iff_tagged vertices alive history edge.val).mp edge.property)

theorem retainedLabel_tag_iff (vertices : Fin n → Finset V) (hNonempty : ∀ e, (vertices e).Nonempty)
    (alive : Finset V) (history : List (Finset (Fin n))) (edge : retainedHistory vertices alive history)
    (j : ℕ) :
    (j, edge.val) ∈ taggedHistory vertices (retainedStep vertices) alive history ↔
      j = (retainedLabel vertices alive history edge).val := by
  constructor
  · intro hj
    exact taggedRetained_unique vertices hNonempty alive history edge.val hj
      (retainedLabel_spec vertices alive history edge)
  · rintro rfl
    exact retainedLabel_spec vertices alive history edge

theorem labelWeight_sum {E : Type*} [Fintype E] [DecidableEq E] {t : ℕ}
    (pi : Fin t → ℝ) (hPi : ∑ i, pi i = 1) :
    ∑ f : E → Fin t, ∏ e, pi (f e) = 1 := by
  rw [← Fintype.prod_sum]
  simp [hPi]

theorem admissibleLabels_card_le {E : Type*} [Fintype E] [DecidableEq E] {t : ℕ}
    (pi : Fin t → ℝ) (hPi : ∑ i, pi i = 1) (hPos : ∀ i, 0 ≤ pi i)
    (labels : Finset (E → Fin t)) {lower : ℝ}
    (hLower : ∀ f ∈ labels, lower ≤ ∏ e, pi (f e)) :
    (labels.card : ℝ) * lower ≤ 1 := by
  classical
  calc
    _ = ∑ _ ∈ labels, lower := by simp
    _ ≤ ∑ f ∈ labels, ∏ e, pi (f e) := Finset.sum_le_sum hLower
    _ ≤ ∑ f : E → Fin t, ∏ e, pi (f e) := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun f _ _ => Finset.prod_nonneg fun e _ => hPos (f e))
    _ = _ := labelWeight_sum (E := E) pi hPi

end GKWSquareStage

end GKW
