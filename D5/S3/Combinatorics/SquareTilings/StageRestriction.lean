/- GID: D5/S3/Combinatorics/SquareTilings/StageRestriction
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:symbolic-square-tiling-proof)
   anchors: []
   utility: none
   digest: Develop stage restriction for the enumeration of square tilings of the binary cube. -/

import D5.S3.Combinatorics.SquareTilings.StageRemoval

/-! Develop stage restriction for the enumeration of square tilings of the binary cube. -/

namespace GKW

namespace GKWSquareStage

variable {n m : ℕ} {V : Type*} [DecidableEq V]

def remainingEdges (vertices : Fin n → Finset V) (alive : Finset V) : Finset (Fin n) :=
  Finset.univ.filter fun edge => vertices edge ⊆ alive

theorem remainingEdges_mono (vertices : Fin n → Finset V) {alive nextAlive : Finset V}
    (h : nextAlive ⊆ alive) :
    remainingEdges vertices nextAlive ⊆ remainingEdges vertices alive := by
  intro edge he
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2.trans h⟩

theorem mem_remainingEdges_sdiff (vertices : Fin n → Finset V) (alive removed : Finset V)
    (edge : Fin n) :
    edge ∈ remainingEdges vertices (alive \ removed) ↔
      edge ∈ remainingEdges vertices alive ∧ Disjoint (vertices edge) removed := by
  simp only [remainingEdges, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    exact ⟨fun u hu => (Finset.mem_sdiff.mp (h hu)).1,
      Finset.disjoint_left.mpr fun u hu hrem => (Finset.mem_sdiff.mp (h hu)).2 hrem⟩
  · rintro ⟨h, hDis⟩ u hu
    exact Finset.mem_sdiff.mpr ⟨h hu, fun hr => Finset.disjoint_left.mp hDis hu hr⟩

theorem disjoint_removedVertices_iff (vertices : Fin n → Finset V) (marks : Fin n → Bool)
    (edge : Fin n) :
    Disjoint (vertices edge) (removedVertices vertices marks) ↔
      ∀ f, (∃ u ∈ vertices edge, u ∈ vertices f) → marks f = false := by
  constructor
  · intro h f hf
    obtain ⟨u, hue, huf⟩ := hf
    cases hm : marks f
    · rfl
    · exact (Finset.disjoint_left.mp h hue (Finset.mem_biUnion.mpr ⟨f,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, huf⟩)).elim
  · intro h
    apply Finset.disjoint_left.mpr
    intro u hue hrem
    obtain ⟨f, hf, huf⟩ := Finset.mem_biUnion.mp hrem
    have hm := (Finset.mem_filter.mp hf).2
    rw [h f ⟨u, hue, huf⟩] at hm
    contradiction

theorem survives_iff (vertices : Fin n → Finset V) (marks : Fin n → Bool) (v : V) :
    v ∉ removedVertices vertices marks ↔ ∀ f ∈ star vertices v, marks f = false := by
  constructor
  · intro h f hf
    have hvf := (Finset.mem_filter.mp hf).2
    cases hm : marks f
    · rfl
    · exact (h (Finset.mem_biUnion.mpr ⟨f,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, hvf⟩)).elim
  · intro h hrem
    obtain ⟨f, hf, hvf⟩ := Finset.mem_biUnion.mp hrem
    have hm := (Finset.mem_filter.mp hf).2
    rw [h f (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvf⟩)] at hm
    contradiction

theorem survivingDegree_eq_restrictedStar (vertices : Fin n → Finset V)
    (marks : Fin n → Bool) (v : V) (hv : v ∉ removedVertices vertices marks) :
    survivingDegree (star vertices v) (blocksAt vertices v) marks =
      (((star vertices v).filter fun edge =>
        Disjoint (vertices edge) (removedVertices vertices marks)).card : ℝ) := by
  classical
  rw [survivingDegree_eq_residual vertices v marks ((survives_iff vertices marks v).mp hv)]
  have hEq : ((star vertices v).filter fun edge =>
        ∀ f, (∃ u ∈ vertices edge, u ∈ vertices f) → marks f = false) =
      (star vertices v).filter (fun edge => Disjoint (vertices edge) (removedVertices vertices marks)) := by
    ext edge
    simp only [Finset.mem_filter, disjoint_removedVertices_iff]
  rw [hEq]

theorem restrictedStar_card {vertices : Fin n → Finset V} (kept : Finset (Fin n))
    (reindex : Fin m ≃ kept) (v : V) :
    (star (fun i => vertices (reindex i).val) v).card =
      ((star vertices v).filter (fun edge => edge ∈ kept)).card := by
  classical
  apply Finset.card_bij (i := fun i _ => (reindex i).val)
  · intro i hi
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩,
        (reindex i).property⟩
  · intro i _ j _ h
    exact reindex.injective (Subtype.ext h)
  · intro edge he
    obtain ⟨hStar, hKept⟩ := Finset.mem_filter.mp he
    refine ⟨reindex.symm ⟨edge, hKept⟩, ?_, by simp⟩
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hStar).2⟩

theorem restrictedStar_card_pair {vertices : Fin n → Finset V} (kept : Finset (Fin n))
    (reindex : Fin m ≃ kept) (v u : V) :
    ((star (fun i => vertices (reindex i).val) v).filter
      (fun edge => u ∈ vertices (reindex edge).val)).card ≤
      ((star vertices v).filter (fun edge => u ∈ vertices edge)).card := by
  apply Finset.card_le_card_of_injOn (fun i => (reindex i).val)
  · intro i hi
    have ⟨hv, hu⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩, hu⟩
  · intro i _ j _ hij
    exact reindex.injective (Subtype.ext hij)

noncomputable def edgeIndex (kept : Finset (Fin n)) : Fin kept.card ≃ kept := by
  have hCard : Fintype.card kept = kept.card := Fintype.card_coe kept
  exact (Fin.castOrderIso hCard.symm).toEquiv.trans (Fintype.equivFin kept).symm

noncomputable def currentEdges (vertices : Fin n → Finset V) (alive : Finset V) :
    Fin (remainingEdges vertices alive).card → Finset V :=
  fun i => vertices (edgeIndex (remainingEdges vertices alive) i).val

theorem currentEdges_sub (vertices : Fin n → Finset V) (alive : Finset V)
    (i : Fin (remainingEdges vertices alive).card) :
    currentEdges vertices alive i ⊆ alive :=
  (Finset.mem_filter.mp (edgeIndex (remainingEdges vertices alive) i).property).2

theorem removedVertices_subset (vertices : Fin n → Finset V) (alive : Finset V)
    (marks : Fin (remainingEdges vertices alive).card → Bool) :
    removedVertices (currentEdges vertices alive) marks ⊆ alive := by
  intro v hv
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hv
  exact currentEdges_sub vertices alive i hi

theorem nextDegree_eq (vertices : Fin n → Finset V) (alive : Finset V)
    (marks : Fin (remainingEdges vertices alive).card → Bool) (v : V) :
    let remaining := alive \ removedVertices (currentEdges vertices alive) marks
    v ∈ remaining →
      ((star (currentEdges vertices remaining) v).card : ℝ) =
        survivingDegree (star (currentEdges vertices alive) v)
          (blocksAt (currentEdges vertices alive) v) marks := by
  let E := currentEdges vertices alive
  let removed := removedVertices E marks
  let remaining := alive \ removed
  change v ∈ remaining → ((star (currentEdges vertices remaining) v).card : ℝ) = _
  intro hv
  rw [survivingDegree_eq_restrictedStar E marks v (Finset.mem_sdiff.mp hv).2]
  congr 1
  classical
  let kept := remainingEdges vertices remaining
  let reindex := edgeIndex (remainingEdges vertices alive)
  let j := edgeIndex kept
  have hCard := restrictedStar_card (vertices := vertices) kept j v
  rw [show (star (currentEdges vertices remaining) v).card =
    ((star vertices v).filter (fun edge => edge ∈ kept)).card from hCard]
  symm
  apply Finset.card_bij (i := fun i _ => (reindex i).val)
  · intro i hi
    obtain ⟨hstar, hdis⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp hstar).2⟩, ?_⟩
    exact (mem_remainingEdges_sdiff vertices alive removed _).mpr ⟨(reindex i).property, hdis⟩
  · intro i _ k _ hik
    exact reindex.injective (Subtype.ext hik)
  · intro edge he
    obtain ⟨hstar, hkept⟩ := Finset.mem_filter.mp he
    obtain ⟨hAlive, hDis⟩ := (mem_remainingEdges_sdiff vertices alive removed edge).mp hkept
    refine ⟨reindex.symm ⟨edge, hAlive⟩, ?_, by simp⟩
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, by simpa [E, currentEdges, reindex] using
        (Finset.mem_filter.mp hstar).2⟩
    · simpa [E, currentEdges, reindex, removed] using hDis

end GKWSquareStage

end GKW
