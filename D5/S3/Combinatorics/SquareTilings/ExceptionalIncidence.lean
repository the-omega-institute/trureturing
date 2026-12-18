/- GID: D5/S3/Combinatorics/SquareTilings/ExceptionalIncidence
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:symbolic-square-tiling-proof)
   anchors: []
   utility: none
   digest: Develop exceptional incidence for the enumeration of square tilings of the binary cube. -/

import D5.S3.Combinatorics.SquareTilings.PriorityEntropy

/-! Develop exceptional incidence for the enumeration of square tilings of the binary cube. -/

namespace GKW

open scoped BigOperators

namespace GKWSquareStage

variable {V E : Type*} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

noncomputable def exceptionalEdges (vertices : E → Finset V) (matching : Finset E) : Finset E :=
  open Classical in
  Finset.univ.filter fun e => ∃ j ∈ matching, 2 ≤ ((vertices e) ∩ (vertices j)).card

omit [Fintype V] in
theorem exceptionalEdges_card_le (vertices : E → Finset V) (r Δ : ℕ)
    (hSize : ∀ e, (vertices e).card = r)
    (hCodegree : ∀ v u, v ≠ u →
      (Finset.univ.filter (fun e => v ∈ vertices e ∧ u ∈ vertices e)).card ≤ Δ)
    (matching : Finset E) :
    (exceptionalEdges vertices matching).card ≤ matching.card * (r.choose 2 * Δ) := by
  classical
  let covers (pair : Finset V) := Finset.univ.filter fun e => pair ⊆ vertices e
  let listed (j : E) := ((vertices j).powersetCard 2).biUnion covers
  have hSub : exceptionalEdges vertices matching ⊆ matching.biUnion listed := by
    intro e he
    obtain ⟨j, hj, hInter⟩ := (Finset.mem_filter.mp he).2
    obtain ⟨pair, hSub, hCard⟩ := Finset.exists_subset_card_eq hInter
    have hEe : pair ⊆ vertices e := fun u hu => (Finset.mem_inter.mp (hSub hu)).1
    have hEj : pair ⊆ vertices j := fun u hu => (Finset.mem_inter.mp (hSub hu)).2
    exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_biUnion.mpr
      ⟨pair, Finset.mem_powersetCard.mpr ⟨hEj, hCard⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEe⟩⟩⟩
  calc
    _ ≤ (matching.biUnion listed).card := Finset.card_le_card hSub
    _ ≤ ∑ j ∈ matching, (listed j).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ matching, (r.choose 2 * Δ) := by
      apply Finset.sum_le_sum
      intro j _
      calc
        _ ≤ ∑ pair ∈ (vertices j).powersetCard 2, (covers pair).card := Finset.card_biUnion_le
        _ ≤ ∑ _ ∈ (vertices j).powersetCard 2, Δ := by
          apply Finset.sum_le_sum
          intro pair hp
          obtain ⟨v, u, hne, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hp).2
          simpa [covers, Finset.insert_subset_iff] using hCodegree v u hne
        _ = _ := by simp [Finset.card_powersetCard, hSize]
    _ = _ := by simp

omit [DecidableEq E] [Fintype E] in
theorem sum_incident_card (vertices : E → Finset V) (r : ℕ)
    (hSize : ∀ e, (vertices e).card = r) (edges : Finset E) :
    (∑ v, (edges.filter fun e => v ∈ vertices e).card) = edges.card * r := by
  classical
  calc
    _ = ∑ v, ∑ e ∈ edges, (if v ∈ vertices e then 1 else 0 : ℕ) := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    _ = ∑ e ∈ edges, ∑ v, (if v ∈ vertices e then 1 else 0 : ℕ) := Finset.sum_comm
    _ = ∑ e ∈ edges, (vertices e).card := by
      apply Finset.sum_congr rfl
      intro e _
      rw [← Finset.sum_filter]
      simp
    _ = _ := by simp [hSize]

theorem not_exceptional_injOn (vertices : E → Finset V) (edge : V → E)
    (hMem : ∀ v, v ∈ vertices (edge v)) (e : E) (v : V) (hv : v ∈ vertices e)
    (he : e ∉ exceptionalEdges vertices (Finset.univ.image edge)) :
    Set.InjOn edge (↑((vertices e).erase v) : Set V) ∧
      ∀ u ∈ (vertices e).erase v, edge v ≠ edge u := by
  classical
  have hNoPair (u w : V) (hu : u ∈ vertices e) (hw : w ∈ vertices e)
      (hne : u ≠ w) (hEq : edge u = edge w) : False := by
    have hw' : w ∈ vertices (edge u) := hEq.symm ▸ hMem w
    have hSub : ({u, w} : Finset V) ⊆ (vertices e) ∩ (vertices (edge u)) := by
      simp [Finset.insert_subset_iff, hu, hw, hMem u, hw']
    have hCard : 2 ≤ ((vertices e) ∩ (vertices (edge u))).card := by
      simpa [hne] using Finset.card_le_card hSub
    apply he
    unfold exceptionalEdges
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, edge u, Finset.mem_image_of_mem _ (Finset.mem_univ _), hCard⟩
  constructor
  · intro u hu w hw hEq
    by_contra hne
    exact hNoPair u w (Finset.mem_of_mem_erase hu) (Finset.mem_of_mem_erase hw) hne hEq
  · intro u hu hEq
    exact hNoPair v u hv (Finset.mem_of_mem_erase hu) (Finset.ne_of_mem_erase hu).symm hEq

theorem exceptional_incidence_bound (vertices : E → Finset V) (edge : V → E) (r Δ : ℕ)
    (hSize : ∀ e, (vertices e).card = r)
    (hCodegree : ∀ v u, v ≠ u →
      (Finset.univ.filter (fun e => v ∈ vertices e ∧ u ∈ vertices e)).card ≤ Δ)
    (hMem : ∀ v, v ∈ vertices (edge v))
    (hSame : ∀ v u, u ∈ vertices (edge v) → edge u = edge v) :
    (∑ v, ((exceptionalEdges vertices (Finset.univ.image edge)).filter
      (fun e => v ∈ vertices e)).card) ≤ Fintype.card V * (r.choose 2 * Δ) := by
  classical
  have hMatching : (Finset.univ.image edge).card * r = Fintype.card V := by
    have hCount := firstExposureCount_add_card edge ∅ (Finset.univ : Finset V).toList
    simp only [Finset.card_empty, add_zero, Finset.empty_union, Finset.toList_toFinset] at hCount
    rw [← hCount, ← firstExposureCount_full edge _ (fun _ => by simp) vertices r hMem hSame]
    exact fun v => hSize (edge v)
  rw [sum_incident_card vertices r hSize]
  calc
    _ ≤ ((Finset.univ.image edge).card * (r.choose 2 * Δ)) * r :=
      Nat.mul_le_mul_right r (exceptionalEdges_card_le vertices r Δ hSize hCodegree _)
    _ = ((Finset.univ.image edge).card * r) * (r.choose 2 * Δ) := by ac_rfl
    _ = _ := by rw [hMatching]

end GKWSquareStage

end GKW
