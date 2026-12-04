/- GID: D5/S3/Combinatorics/Poset/OrderPolytope/AiresKahnVariance
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Poset/OrderPolytope/AiresKahnVariance
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The uniform marked coordinate satisfies Aires and Kahn's order-polytope variance bound. -/
import D5.S3.Combinatorics.Poset.OrderPolytope.UniformOrderPolytope
import D5.S3.Combinatorics.Poset.OrderPolytope.DeletionWindowMoments
import Mathlib.Probability.Moments.Variance

open Filter MeasureTheory Set
open scoped Classical ENNReal

namespace AiresKahn

noncomputable section

variable {P : Type*} [Fintype P] [PartialOrder P]

private abbrev Below (x : P) := {i : Deletion x // i.val < x}
private abbrev Above (x : P) := {i : Deletion x // x < i.val}
private abbrev Incomparable (x : P) := {i : Deletion x // ¬ i.val < x ∧ ¬ x < i.val}
private abbrev Blocks (x : P) := Below x ⊕ Above x ⊕ Incomparable x

private def blockIndex (x : P) : Blocks x → Deletion x
  | .inl p => p.val
  | .inr (.inl q) => q.val
  | .inr (.inr i) => i.val

private def blockEquiv (x : P) : Blocks x ≃ Deletion x where
  toFun := blockIndex x
  invFun := fun i =>
    if h : i.val < x then .inl ⟨i, h⟩
    else if k : x < i.val then .inr (.inl ⟨i, k⟩)
    else .inr (.inr ⟨i, h, k⟩)
  left_inv := by
    rintro (p | q | i)
    · simp [blockIndex, p.property]
    · simp [blockIndex, q.property, not_lt_of_ge q.property.le]
    · simp [blockIndex, i.property.1, i.property.2]
  right_inv := by
    intro i
    by_cases h : i.val < x
    · simp [h, blockIndex]
    · by_cases k : x < i.val <;> simp [h, k, blockIndex]

private def blockCoordinates (x : P) :
    (Deletion x → ℝ) ≃ᵐ Coordinates (Below x) (Above x) (Incomparable x) :=
  MeasurableEquiv.piCongrLeft (fun _ => ℝ) (blockEquiv x).symm

private theorem measurePreserving_blockCoordinates (x : P) :
    MeasurePreserving (blockCoordinates x) volume volume :=
  volume_measurePreserving_piCongrLeft (fun _ => ℝ) (blockEquiv x).symm

omit [Fintype P] in
private theorem blockCoordinates_apply (x : P) (z : Deletion x → ℝ) (i : Blocks x) :
    blockCoordinates x z i = z (blockIndex x i) := by
  simp [blockCoordinates, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  rfl

private def blockComparisons (x : P) : Comparisons (Below x) (Above x) (Incomparable x) where
  pre i j := i.val ≤ j.val
  post i j := i.val ≤ j.val
  inc i j := i.val ≤ j.val
  preInc i j := i.val ≤ j.val
  incPost i j := i.val ≤ j.val

omit [Fintype P] in
private theorem incomparable_not_le_mark {x : P} (i : Incomparable x) : ¬ i.val.val ≤ x :=
  fun h => i.property.1 (lt_of_le_of_ne h i.val.property)

omit [Fintype P] in
private theorem mark_not_le_incomparable {x : P} (i : Incomparable x) : ¬ x ≤ i.val.val :=
  fun h => i.property.2 (lt_of_le_of_ne h i.val.property.symm)

omit [Fintype P] in
private theorem monotone_iff_blockComparisons (x : P) (z : Deletion x → ℝ) :
    Monotone z ↔
      (∀ p p' : Below x, p.val ≤ p'.val → z p.val ≤ z p'.val) ∧
      (∀ q q' : Above x, q.val ≤ q'.val → z q.val ≤ z q'.val) ∧
      (∀ i i' : Incomparable x, i.val ≤ i'.val → z i.val ≤ z i'.val) ∧
      (∀ p : Below x, ∀ q : Above x, z p.val ≤ z q.val) ∧
      (∀ p : Below x, ∀ i : Incomparable x, p.val ≤ i.val → z p.val ≤ z i.val) ∧
      (∀ i : Incomparable x, ∀ q : Above x, i.val ≤ q.val → z i.val ≤ z q.val) := by
  constructor
  · intro h
    exact ⟨fun _ _ hp => h hp, fun _ _ hq => h hq, fun _ _ hi => h hi,
      fun p q => h (show p.val.val ≤ q.val.val from (p.property.trans q.property).le),
      fun _ _ hpi => h hpi, fun _ _ hiq => h hiq⟩
  · rintro ⟨hpp, hqq, hii, hpq, hpi, hiq⟩ a b hab
    obtain ⟨a, rfl⟩ := (blockEquiv x).surjective a
    obtain ⟨b, rfl⟩ := (blockEquiv x).surjective b
    change blockIndex x a ≤ blockIndex x b at hab
    change z (blockIndex x a) ≤ z (blockIndex x b)
    rcases a with (p | q | i) <;> rcases b with (p' | q' | i')
    · exact hpp p p' hab
    · exact hpq p q'
    · exact hpi p i' hab
    · exact ((not_le_of_gt (p'.property.trans q.property)) (show q.val.val ≤ p'.val.val from hab)).elim
    · exact hqq q q' hab
    · exact ((mark_not_le_incomparable i') (q.property.le.trans (show q.val.val ≤ i'.val.val from hab))).elim
    · exact ((incomparable_not_le_mark i) ((show i.val.val ≤ p'.val.val from hab).trans p'.property.le)).elim
    · exact hiq i q' hab
    · exact hii i i' hab

private def openDeletionPolytope (x : P) : Set (Deletion x → ℝ) :=
  {z | Monotone z ∧ ∀ i, z i ∈ Ioo 0 1}

omit [Fintype P] in
private theorem blockCoordinates_preimage_deletionEvent (x : P) :
    blockCoordinates x ⁻¹' deletionEvent (blockComparisons x) 0 = openDeletionPolytope x := by
  ext z
  have hcube : (∀ i : Blocks x, z (blockIndex x i) ∈ Ioo (0 : ℝ) 1) ↔
      ∀ i : Deletion x, z i ∈ Ioo (0 : ℝ) 1 := by
    constructor
    · intro h i
      obtain ⟨j, rfl⟩ := (blockEquiv x).surjective i
      exact h j
    · exact fun h i => h (blockIndex x i)
  change blockCoordinates x z ∈ deletionEvent (blockComparisons x) 0 ↔
    Monotone z ∧ ∀ i, z i ∈ Ioo (0 : ℝ) 1
  simp only [deletionEvent, threshold, neg_zero, Real.exp_zero, sub_self, le_refl, true_and,
    mem_ofPred_eq, preCoord, postCoord, incCoord, blockCoordinates_apply, blockIndex,
    blockComparisons, sub_nonneg]
  rw [monotone_iff_blockComparisons]
  constructor
  · rintro ⟨hc, hpp, hqq, hii, hpq, hpi, hiq, _, _⟩
    exact ⟨⟨hpp, hqq, hii, hpq, hpi, hiq⟩, hcube.1 hc⟩
  · rintro ⟨⟨hpp, hqq, hii, hpq, hpi, hiq⟩, hc⟩
    exact ⟨hcube.2 hc, hpp, hqq, hii, hpq, hpi, hiq, fun p => (hc p.val).2.le,
      fun q => (hc q.val).1.le⟩

private theorem openDeletionPolytope_ae_eq (x : P) :
    openDeletionPolytope x =ᵐ[volume] orderPolytope (Deletion x) := by
  have h : (Set.pi univ (fun _ : Deletion x => Ioo (0 : ℝ) 1)) =ᵐ[volume]
      Set.pi univ (fun _ : Deletion x => Icc (0 : ℝ) 1) := by
    rw [volume_pi]
    exact Measure.pi_Ioo_ae_eq_pi_Icc (μ := fun _ : Deletion x => (volume : Measure ℝ))
      (f := fun _ => 0) (g := fun _ => 1)
  filter_upwards [h] with z hz
  change (Monotone z ∧ ∀ i, z i ∈ Ioo (0 : ℝ) 1) =
    (Monotone z ∧ ∀ i, z i ∈ Icc (0 : ℝ) 1)
  simp only [mem_univ_pi] at hz
  rw [hz]

private theorem lowerEndpoint_block (x : P) (z : Deletion x → ℝ) :
    lowerEndpoint (blockCoordinates x z) = insertionLower x z := by
  have hb (t : ℝ) : lowerEndpoint (blockCoordinates x z) ≤ t ↔
      0 ≤ t ∧ ∀ p : Below x, z p.val ≤ t := by
    unfold lowerEndpoint
    rw [Finset.sup'_le_iff]
    constructor
    · intro h
      refine ⟨h none (Finset.mem_univ _), fun p => ?_⟩
      have hp : blockCoordinates x z (.inl p) ≤ t := h (some p) (Finset.mem_univ _)
      rwa [blockCoordinates_apply] at hp
    · rintro ⟨h0, h⟩ (p | p) _
      · exact h0
      · change blockCoordinates x z (.inl p) ≤ t
        rw [blockCoordinates_apply]
        exact h p
  have h (t : ℝ) : lowerEndpoint (blockCoordinates x z) ≤ t ↔ insertionLower x z ≤ t := by
    rw [hb, insertionLower_le_iff]
    exact and_congr_right fun _ =>
      ⟨fun h i hi => h ⟨i, (mem_markPred x i).1 hi⟩,
       fun h p => h p.val ((mem_markPred x p.val).2 p.property)⟩
  exact le_antisymm ((h _).2 le_rfl) ((h _).1 le_rfl)

private theorem upperEndpoint_block (x : P) (z : Deletion x → ℝ) :
    upperEndpoint (blockCoordinates x z) = insertionUpper x z := by
  apply le_antisymm
  · apply (le_insertionUpper_iff x z _).2
    constructor
    · exact Finset.inf'_le (s := Finset.univ) _ (Finset.mem_univ (none : Option (Above x)))
    · intro i hi
      let q : Above x := ⟨i, (mem_markSucc x i).1 hi⟩
      have h : upperEndpoint (blockCoordinates x z) ≤ blockCoordinates x z (.inr (.inl q)) :=
        Finset.inf'_le (s := Finset.univ) _ (Finset.mem_univ (some q))
      rw [blockCoordinates_apply] at h
      exact h
  · unfold upperEndpoint
    apply Finset.le_inf'
    intro i _
    have h := (le_insertionUpper_iff x z _).1 le_rfl
    cases i with
    | none => exact h.1
    | some q =>
      change insertionUpper x z ≤ blockCoordinates x z (.inr (.inl q))
      rw [blockCoordinates_apply]
      exact h.2 q.val ((mem_markSucc x _).2 q.property)

private theorem deletion_windowMoment_eq (x : P) (k : ℕ) :
    windowMoment (blockComparisons x) k =
      ∫ z in orderPolytope (Deletion x), insertionLength x z ^ k := by
  change (∫ u in deletionEvent (blockComparisons x) 0, windowLength u ^ k) = _
  rw [← (measurePreserving_blockCoordinates x).setIntegral_preimage_emb
      (blockCoordinates x).measurableEmbedding (fun u => windowLength u ^ k),
    blockCoordinates_preimage_deletionEvent, setIntegral_congr_set (openDeletionPolytope_ae_eq x)]
  simp only [windowLength, lowerEndpoint_block, upperEndpoint_block, insertionLength]

private theorem orderPolytope_volume_eq_windowMoment (x : P) :
    volume.real (orderPolytope P) = windowMoment (blockComparisons x) 1 := by
  have h := integral_insertionLength_pow x 0
  simp only [pow_zero, integral_const, probReal_univ, smul_eq_mul, one_mul, pow_one,
    Nat.zero_add] at h
  have hpos : 0 < volume.real (orderPolytope P) :=
    ENNReal.toReal_pos (orderPolytope_volume_pos x).ne'
      (ne_top_of_le_ne_top ENNReal.one_ne_top (orderPolytope_volume_le_one P))
  rw [deletion_windowMoment_eq]
  simpa only [one_mul, pow_one] using (eq_div_iff hpos.ne').1 h

/-- The sharp window second moment in the actual uniform order-polytope law. -/
private theorem secondWindowMoment_le (x : P) :
    secondWindowMoment x ≤ 3 * (meanWindow x ^ 2 / (2 + meanWindow x)) := by
  have hvol := orderPolytope_volume_eq_windowMoment x
  have hpos : 0 < volume.real (orderPolytope P) :=
    ENNReal.toReal_pos (orderPolytope_volume_pos x).ne'
      (ne_top_of_le_ne_top ENNReal.one_ne_top (orderPolytope_volume_le_one P))
  rw [hvol] at hpos
  unfold secondWindowMoment meanWindow
  have h₁ := integral_insertionLength_pow x 1
  have h₂ := integral_insertionLength_pow x 2
  simp only [pow_one, Nat.reduceAdd, hvol, ← deletion_windowMoment_eq] at h₁ h₂
  rw [h₁, h₂]
  exact (windowMoment_three_div_one_le (blockComparisons x) hpos).1

/-- Aires–Kahn Conjecture 12.8, equation (66), for the uniform order polytope. -/
private theorem airesKahn_conjecture_12_8 (x : P) :
    let H := ∫ t, t ∂markLaw x
    let W := meanWindow x
    (∫ t, t ^ 2 ∂markLaw x) - H ^ 2 ≤ W * H * (1 - H) / (2 + W) := by
  dsimp only
  let H := ∫ t, t ∂markLaw x
  let W := meanWindow x
  have ha := ae_markLaw_interior x
  have hi : Integrable (fun t : ℝ => t) (markLaw x) :=
    Integrable.of_bound continuous_id.aestronglyMeasurable 1
      (ha.mono fun _ ht => (Real.norm_of_nonneg ht.1.le).trans_le ht.2.le)
  have hh : H ∈ Ioo 0 1 := (window_and_coordinate_mean_bounds hi (integrable_const 1) ha
    (ae_of_all _ fun _ => zero_lt_one)).2
  have hw : 0 < W := (meanWindow_mem x).1
  have hnorm := variance_le_window_of_uniform_orderPolytope x
  have h₂ := secondWindowMoment_le x
  have h1 : secondWindowMoment x / (3 * W) ≤ W / (2 + W) := by
    apply (div_le_iff₀ (mul_pos (by norm_num) hw)).2
    calc
      _ ≤ 3 * (W ^ 2 / (2 + W)) := h₂
      _ = W / (2 + W) * (3 * W) := by ring
  have h := (div_le_iff₀ (mul_pos hh.1 (sub_pos.mpr hh.2))).1 (hnorm.trans h1)
  convert h using 1
  ring


/-- Equation (66) directly in terms of the coordinate random variable under
uniform volume, with the window measured in the original coordinates. -/
theorem airesKahn_conjecture_12_8_variance (x : P) :
    let μ := uniformOrderPolytope x
    let H := ∫ z, z x ∂μ
    let W := ∫ z, insertionLength x (fun i => z i.val) ∂μ
    ProbabilityTheory.variance (fun z => z x) μ ≤ W * H * (1 - H) / (2 + W) := by
  dsimp only
  have hmeas : Measurable (fun z : P → ℝ => z x) := (continuous_apply x).measurable
  have hbox : ∀ᵐ z ∂uniformOrderPolytope x, z x ∈ Ioo (0 : ℝ) 1 := by
    have h := ae_markLaw_interior x
    rw [markLaw_eq_map_eval] at h
    exact (ae_map_iff hmeas.aemeasurable measurableSet_Ioo).1 h
  have hLp : MemLp (fun z : P → ℝ => z x) 2 (uniformOrderPolytope x) :=
    MemLp.of_bound hmeas.aestronglyMeasurable 1
      (hbox.mono fun _ hz => (Real.norm_of_nonneg hz.1.le).trans_le hz.2.le)
  have hw : meanWindow x =
      ∫ z, insertionLength x (fun i => z i.val) ∂uniformOrderPolytope x := by
    simpa only [splitMark_apply, meanWindow] using
      ((splitMark_uniform x).integral_comp (splitMark x).measurableEmbedding
        (fun p => insertionLength x p.2)).symm
  have h := airesKahn_conjecture_12_8 x
  dsimp only at h
  have hs : Measurable (fun t : ℝ => t ^ 2) := measurable_id.pow_const 2
  have hi : Measurable (fun t : ℝ => t) := measurable_id
  rw [markLaw_eq_map_eval, integral_map hmeas.aemeasurable hs.aestronglyMeasurable,
    integral_map hmeas.aemeasurable hi.aestronglyMeasurable, hw] at h
  rw [ProbabilityTheory.variance_eq_sub hLp]
  exact h

end
end AiresKahn
