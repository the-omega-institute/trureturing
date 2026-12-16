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

theorem historyFiber_card_le (vertices : Fin n → Finset V)
    (hNonempty : ∀ e, (vertices e).Nonempty) (alive : Finset V)
    (histories : Finset (List (Finset (Fin n)))) (matching : Finset (Fin n)) (stages maxDiscarded : ℕ)
    (hMatch : ∀ h ∈ histories, retainedHistory vertices alive h = matching)
    (hStages : ∀ h ∈ histories, h.length = stages)
    (hDiscard : ∀ h ∈ histories, totalDiscarded vertices alive h ≤ maxDiscarded) :
    histories.card ≤
      (historyFiberLabels vertices alive histories matching stages hMatch hStages).card *
        (possibleDiscarded n stages maxDiscarded).card := by
  classical
  rw [← Finset.card_attach (s := histories), ← Finset.card_product]
  let encode := fun h : histories =>
    (labelsOnMatching vertices alive h.val matching stages
      (hMatch h.val h.property) (hStages h.val h.property),
      taggedHistory vertices (discardedStep vertices) alive h.val)
  apply Finset.card_le_card_of_injOn encode
  · intro h _
    apply Finset.mem_product.mpr
    constructor
    · apply Finset.mem_image.mpr
      exact ⟨h, Finset.mem_attach _ _, rfl⟩
    · apply Finset.mem_filter.mpr
      constructor
      · apply Finset.mem_powerset.mpr
        intro pair hp
        have hLt := taggedHistory_lt_length vertices (discardedStep vertices) alive h.val hp
        rw [hStages h.val h.property] at hLt
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hLt, Finset.mem_univ _⟩
      · rw [taggedDiscarded_card]
        exact hDiscard h.val h.property
  · intro a _ b _ hEq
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
    change labelsOnMatching vertices alive a.val matching stages
      (hMatch a.val a.property) (hStages a.val a.property) =
        labelsOnMatching vertices alive b.val matching stages
          (hMatch b.val b.property) (hStages b.val b.property) at hLabels
    rw [hLabels]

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

theorem historyFiber_weighted_bound (vertices : Fin n → Finset V)
    (hNonempty : ∀ e, (vertices e).Nonempty) (alive : Finset V)
    (histories : Finset (List (Finset (Fin n)))) (matching : Finset (Fin n)) (stages maxDiscarded : ℕ)
    (hMatch : ∀ h ∈ histories, retainedHistory vertices alive h = matching)
    (hStages : ∀ h ∈ histories, h.length = stages)
    (hDiscard : ∀ h ∈ histories, totalDiscarded vertices alive h ≤ maxDiscarded)
    (pi : Fin stages → ℝ) (hPi : ∑ i, pi i = 1) (hPiPos : ∀ i, 0 ≤ pi i)
    {lower : ℝ} (hLower : 0 ≤ lower)
    (hLabel : ∀ h (hm : h ∈ histories),
      lower ≤ ∏ e, pi (labelsOnMatching vertices alive h matching stages (hMatch h hm) (hStages h hm) e)) :
    (histories.card : ℝ) * lower ≤ (possibleDiscarded n stages maxDiscarded).card := by
  classical
  let labels := historyFiberLabels vertices alive histories matching stages hMatch hStages
  have hWeighted : (labels.card : ℝ) * lower ≤ 1 := by
    apply admissibleLabels_card_le pi hPi hPiPos
    intro f hf
    obtain ⟨h, _, rfl⟩ := Finset.mem_image.mp hf
    exact hLabel h.val h.property
  have hCard : (histories.card : ℝ) ≤ (labels.card : ℝ) * (possibleDiscarded n stages maxDiscarded).card := by
    exact_mod_cast historyFiber_card_le vertices hNonempty alive histories matching stages
      maxDiscarded hMatch hStages hDiscard
  calc
    _ ≤ ((labels.card : ℝ) * (possibleDiscarded n stages maxDiscarded).card) * lower :=
      mul_le_mul_of_nonneg_right hCard hLower
    _ = ((labels.card : ℝ) * lower) * (possibleDiscarded n stages maxDiscarded).card := by ring
    _ ≤ _ := by
      simpa using mul_le_mul_of_nonneg_right hWeighted
        (show (0 : ℝ) ≤ (possibleDiscarded n stages maxDiscarded).card by positivity)

theorem retainedHistory_count_lower (vertices : Fin n → Finset V)
    (hNonempty : ∀ e, (vertices e).Nonempty) (alive : Finset V)
    (histories : Finset (List (Finset (Fin n)))) (stages maxDiscarded : ℕ)
    (hStages : ∀ h ∈ histories, h.length = stages)
    (hDiscard : ∀ h ∈ histories, totalDiscarded vertices alive h ≤ maxDiscarded)
    (pi : Fin stages → ℝ) (hPi : ∑ i, pi i = 1) (hPiPos : ∀ i, 0 ≤ pi i)
    {lower : ℝ} (hLower : 0 ≤ lower)
    (hLabel : ∀ h (hm : h ∈ histories),
      lower ≤ ∏ e, pi (labelsOnMatching vertices alive h (retainedHistory vertices alive h)
        stages rfl (hStages h hm) e)) :
    (histories.card : ℝ) * lower ≤
      ((histories.image (retainedHistory vertices alive)).card : ℝ) *
        (possibleDiscarded n stages maxDiscarded).card := by
  classical
  let result := retainedHistory vertices alive
  let matchings := histories.image result
  have hMap : ∀ h ∈ histories, result h ∈ matchings := fun h hh => Finset.mem_image_of_mem _ hh
  have hCount : (histories.card : ℝ) =
      ∑ M ∈ matchings, (((histories.filter fun h => result h = M).card : ℕ) : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_fiberwise hMap
  rw [hCount, Finset.sum_mul]
  calc
    _ ≤ ∑ _ ∈ matchings, (possibleDiscarded n stages maxDiscarded).card * (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro M _
      let fiber := histories.filter fun h => result h = M
      have hFiber : ∀ h ∈ fiber, retainedHistory vertices alive h = M :=
        fun h hh => (Finset.mem_filter.mp hh).2
      have hStage : ∀ h ∈ fiber, h.length = stages :=
        fun h hh => hStages h (Finset.mem_filter.mp hh).1
      have hDrop : ∀ h ∈ fiber, totalDiscarded vertices alive h ≤ maxDiscarded :=
        fun h hh => hDiscard h (Finset.mem_filter.mp hh).1
      simp only [mul_one]
      apply historyFiber_weighted_bound vertices hNonempty alive fiber M stages maxDiscarded
        hFiber hStage hDrop pi hPi hPiPos hLower
      intro h hh
      have he := hFiber h hh
      subst M
      exact hLabel h (Finset.mem_filter.mp hh).1
    _ = _ := by simp [matchings, result]

theorem labelsOnMatching_fiber_card (vertices : Fin n → Finset V)
    (hNonempty : ∀ e, (vertices e).Nonempty) (alive : Finset V)
    (history : List (Finset (Fin n))) (matching : Finset (Fin n)) (stages : ℕ)
    (hMatch : retainedHistory vertices alive history = matching) (hStages : history.length = stages)
    (i : Fin stages) :
    (Finset.univ.filter (fun e => labelsOnMatching vertices alive history matching stages hMatch hStages e = i)).card =
      ((taggedHistory vertices (retainedStep vertices) alive history).filter (fun pair => pair.1 = i.val)).card := by
  classical
  apply Finset.card_bij (i := fun e _ => (i.val, e.val))
  · intro e he
    have hLabel := (Finset.mem_filter.mp he).2
    exact Finset.mem_filter.mpr ⟨(taggedRetained_eq_labels vertices hNonempty alive history matching
      stages hMatch hStages i.val e.val).mpr ⟨e.property, by rw [hLabel]⟩, rfl⟩
  · intro e _ g _ hEq
    exact Subtype.ext (congrArg Prod.snd hEq)
  · intro pair hp
    rcases pair with ⟨j, e⟩
    obtain ⟨hIn, hj⟩ := Finset.mem_filter.mp hp
    obtain ⟨he, hLabel⟩ := (taggedRetained_eq_labels vertices hNonempty alive history matching
      stages hMatch hStages j e).mp hIn
    exact ⟨⟨e, he⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext (hLabel.symm.trans hj)⟩,
      Prod.ext hj.symm rfl⟩

theorem labelWeight_eq_byStage (vertices : Fin n → Finset V)
    (hNonempty : ∀ e, (vertices e).Nonempty) (alive : Finset V)
    (history : List (Finset (Fin n))) (matching : Finset (Fin n)) (stages : ℕ)
    (hMatch : retainedHistory vertices alive history = matching) (hStages : history.length = stages)
    (pi : Fin stages → ℝ) :
    (∏ e, pi (labelsOnMatching vertices alive history matching stages hMatch hStages e)) =
      ∏ i, (pi i) ^ ((taggedHistory vertices (retainedStep vertices) alive history).filter
        (fun pair => pair.1 = i.val)).card := by
  classical
  rw [← Finset.prod_fiberwise' Finset.univ
    (labelsOnMatching vertices alive history matching stages hMatch hStages) pi]
  apply Finset.prod_congr rfl
  intro i _
  rw [Finset.prod_const, labelsOnMatching_fiber_card vertices hNonempty]

end GKWSquareStage

end GKW
