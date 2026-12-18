/- GID: D5/S3/Combinatorics/SquareTilings/HistoryLabelMass
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:symbolic-square-tiling-proof)
   anchors: []
   utility: none
   digest: Develop history label mass for the enumeration of square tilings of the binary cube. -/

import D5.S3.Combinatorics.SquareTilings.HistoryFibers

/-! Develop history label mass for the enumeration of square tilings of the binary cube. -/

namespace GKW

open scoped BigOperators

namespace GKWSquareStage

variable {n : ℕ} {V : Type*} [DecidableEq V]

noncomputable def matchingLabelMass (vertices : Fin n → Finset V) (alive : Finset V)
    (history : List (Finset (Fin n))) (stages : ℕ) (hStages : history.length = stages)
    (pi : Fin stages → ℝ) : ℝ :=
  ∏ e, pi (labelsOnMatching vertices alive history (retainedHistory vertices alive history)
    stages rfl hStages e)

theorem historyFiber_labelMass_sum (vertices : Fin n → Finset V)
    (hNonempty : ∀ e, (vertices e).Nonempty) (alive : Finset V)
    (histories : Finset (List (Finset (Fin n)))) (matching : Finset (Fin n)) (stages maxDiscarded : ℕ)
    (hMatch : ∀ h ∈ histories, retainedHistory vertices alive h = matching)
    (hStages : ∀ h ∈ histories, h.length = stages)
    (hDiscard : ∀ h ∈ histories, totalDiscarded vertices alive h ≤ maxDiscarded)
    (pi : Fin stages → ℝ) (hPi : ∑ i, pi i ≤ 1) (hPos : ∀ i, 0 ≤ pi i) :
    ∑ h ∈ histories.attach, matchingLabelMass vertices alive h.val stages (hStages h.val h.property) pi ≤
      (possibleDiscarded n stages maxDiscarded).card := by
  classical
  let encode := fun h : histories =>
    (labelsOnMatching vertices alive h.val matching stages
      (hMatch h.val h.property) (hStages h.val h.property),
      taggedHistory vertices (discardedStep vertices) alive h.val)
  let target := (Finset.univ : Finset (matching → Fin stages)) ×ˢ
    possibleDiscarded n stages maxDiscarded
  let mass := fun p : (matching → Fin stages) × Finset (ℕ × Fin n) => ∏ e, pi (p.1 e)
  have hEncode : Function.Injective encode := by
    intro a b hEq
    apply Subtype.ext
    apply taggedHistory_encode_injective vertices alive a.val b.val
      ((hStages a.val a.property).trans (hStages b.val b.property).symm) _ (congrArg Prod.snd hEq)
    ext pair
    obtain ⟨j, e⟩ := pair
    rw [taggedRetained_eq_labels vertices hNonempty alive a.val matching stages
      (hMatch a.val a.property) (hStages a.val a.property),
      taggedRetained_eq_labels vertices hNonempty alive b.val matching stages
      (hMatch b.val b.property) (hStages b.val b.property)]
    have hLabels := congrArg Prod.fst hEq
    change (encode a).1 = (encode b).1 at hLabels
    dsimp only [encode] at hLabels
    rw [hLabels]
  have hTarget : histories.attach.image encode ⊆ target := by
    intro p hp
    obtain ⟨h, _, rfl⟩ := Finset.mem_image.mp hp
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · apply Finset.mem_powerset.mpr
      intro pair hp
      have hLt := taggedHistory_lt_length vertices (discardedStep vertices) alive h.val hp
      rw [hStages h.val h.property] at hLt
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hLt, Finset.mem_univ _⟩
    · change (taggedHistory vertices (discardedStep vertices) alive h.val).card ≤ maxDiscarded
      rw [taggedDiscarded_card]
      exact hDiscard h.val h.property
  have hMatchMass (h : histories) :
      matchingLabelMass vertices alive h.val stages (hStages h.val h.property) pi = mass (encode h) := by
    have eq := hMatch h.val h.property
    subst matching
    rfl
  have hAll : ∑ labels : matching → Fin stages, ∏ e, pi (labels e) ≤ 1 := by
    rw [← Fintype.prod_sum]
    exact Finset.prod_le_one₀ (fun _ _ => Finset.sum_nonneg fun j _ => hPos j)
      (fun _ _ => hPi)
  calc
    _ = ∑ h ∈ histories.attach, mass (encode h) := Finset.sum_congr rfl (fun h _ => hMatchMass h)
    _ = ∑ p ∈ histories.attach.image encode, mass p := (Finset.sum_image hEncode.injOn).symm
    _ ≤ ∑ p ∈ target, mass p := Finset.sum_le_sum_of_subset_of_nonneg hTarget
      (fun p _ _ => Finset.prod_nonneg fun e _ => hPos (p.1 e))
    _ ≤ _ := by
      dsimp only [target]
      rw [Finset.sum_product]
      simp only [mass, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      exact mul_le_of_le_one_right (by positivity) hAll

theorem retainedHistory_probability_bound (vertices : Fin n → Finset V)
    (hNonempty : ∀ e, (vertices e).Nonempty) (alive : Finset V)
    (histories : Finset (List (Finset (Fin n)))) (stages maxDiscarded : ℕ)
    (hStages : ∀ h ∈ histories, h.length = stages)
    (hDiscard : ∀ h ∈ histories, totalDiscarded vertices alive h ≤ maxDiscarded)
    (pi : Fin stages → ℝ) (hPi : ∑ i, pi i ≤ 1) (hPos : ∀ i, 0 ≤ pi i)
    (weight : List (Finset (Fin n)) → ℝ) (cap : ℝ) (hCap : 0 ≤ cap)
    (hWeight : ∀ h (hh : h ∈ histories),
      weight h ≤ cap * matchingLabelMass vertices alive h stages (hStages h hh) pi) :
    ∑ h ∈ histories, weight h ≤ cap *
      ((histories.image (retainedHistory vertices alive)).card : ℝ) *
      (possibleDiscarded n stages maxDiscarded).card := by
  classical
  let result := retainedHistory vertices alive
  let matchings := histories.image result
  have hMap : ∀ h ∈ histories, result h ∈ matchings := fun h hh => Finset.mem_image_of_mem _ hh
  rw [← Finset.sum_fiberwise_of_maps_to hMap weight]
  calc
    _ ≤ ∑ _ ∈ matchings, cap * (possibleDiscarded n stages maxDiscarded).card := by
      apply Finset.sum_le_sum
      intro m _
      let fiber := histories.filter fun h => result h = m
      have hfMatch (h) (hh : h ∈ fiber) : result h = m := (Finset.mem_filter.mp hh).2
      have hfStage (h) (hh : h ∈ fiber) : h.length = stages := hStages h (Finset.mem_filter.mp hh).1
      have hfDrop (h) (hh : h ∈ fiber) : totalDiscarded vertices alive h ≤ maxDiscarded :=
        hDiscard h (Finset.mem_filter.mp hh).1
      have hMass := historyFiber_labelMass_sum vertices hNonempty alive fiber m stages maxDiscarded
        hfMatch hfStage hfDrop pi hPi hPos
      change ∑ h ∈ fiber, weight h ≤ _
      rw [← Finset.sum_attach]
      calc
        _ ≤ ∑ h ∈ fiber.attach, cap * matchingLabelMass vertices alive h.val stages
            (hfStage h.val h.property) pi := Finset.sum_le_sum fun h _ =>
          hWeight h.val (Finset.mem_filter.mp h.property).1
        _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hMass hCap
    _ = _ := by simp [matchings, result]; ring


end GKWSquareStage

end GKW
