/- GID: D5/S3/Combinatorics/Poset/OrderPolytope/AiresKahnVariance
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Poset/OrderPolytope/AiresKahnVariance
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The uniform marked coordinate satisfies Aires and Kahn's order-polytope variance bound. -/
import D5.S3.Combinatorics.Poset.OrderPolytope.UniformOrderPolytope
import D5.S3.Combinatorics.Poset.OrderPolytope.DeletionWindowEquality
import Mathlib.Probability.Moments.Variance
import Mathlib.Topology.MetricSpace.Pseudo.Pi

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

/-- No comparison joins an element incomparable with the mark to one comparable with it. -/
def NoMarkCross (x : P) : Prop :=
  (∀ p : Below x, ∀ i : Incomparable x, ¬ p.val ≤ i.val) ∧
  (∀ i : Incomparable x, ∀ q : Above x, ¬ i.val ≤ q.val)

private def orderedBand {J : Type*} [Preorder J] (a b : ℝ) : Set (J → ℝ) :=
  {f | StrictMono f ∧ ∀ i, f i ∈ Ioo a b}

private theorem isOpen_orderedBand {J : Type*} [Fintype J] [Preorder J] (a b : ℝ) :
    IsOpen (orderedBand (J := J) a b) := by
  have heq : orderedBand (J := J) a b =
      (⋂ i, ⋂ j, ⋂ (_ : i < j), {f | f i < f j}) ∩
      ⋂ i, (fun f : J → ℝ => f i) ⁻¹' Ioo a b := by
    ext f
    simp [orderedBand, StrictMono]
  rw [heq]
  exact (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => isOpen_lt (continuous_apply i) (continuous_apply j)).inter
    (isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_apply i))

private theorem nonempty_orderedBand {J : Type*} [Fintype J] [PartialOrder J] {a b : ℝ}
    (hab : a < b) : (orderedBand (J := J) a b).Nonempty := by
  let : Fintype (LinearExtension J) := ‹Fintype J›
  let e := (Fintype.orderIsoFinOfCardEq (LinearExtension J) rfl).symm
  let r (i : J) : ℝ := (e (toLinearExtension i)).val
  let n : ℝ := Fintype.card (LinearExtension J)
  let d : ℝ := (b - a) / (n + 1)
  have hn : 0 < n + 1 := by dsimp [n]; positivity
  have hd : 0 < d := div_pos (sub_pos.2 hab) hn
  have hdn : d * (n + 1) = b - a := div_mul_cancel₀ _ hn.ne'
  refine ⟨fun i => a + d * (r i + 1), ?_, ?_⟩
  · intro i j hij
    have h : toLinearExtension i < toLinearExtension j :=
      lt_of_le_of_ne ((toLinearExtension (α := J)).monotone hij.le) hij.ne
    have hr : r i < r j := Nat.cast_lt.mpr (e.strictMono h)
    dsimp only
    linarith [mul_lt_mul_of_pos_left (add_lt_add_right hr 1) hd]
  · intro i
    have h₀ : 0 ≤ r i := Nat.cast_nonneg _
    have h₁ : r i < n := Nat.cast_lt.mpr (e (toLinearExtension i)).isLt
    exact ⟨by linarith [mul_pos hd (show 0 < r i + 1 by linarith)],
      by linarith [mul_lt_mul_of_pos_left (add_lt_add_right h₁ 1) hd]⟩

/-- A cross-comparison gives an open coordinate box that enters the corrected
deletion region between the two indicated logarithmic thresholds. -/
private theorem crossComparison_transformedBox (x : P) (hx : ¬ NoMarkCross x) :
    ∃ l u : Blocks x → ℝ, (∀ j, l j < u j) ∧
      Set.pi univ (fun j => Ioo (l j) (u j)) ⊆
        {z | (Real.log 32, z) ∈ transformedDomain (blockComparisons x)} \
        {z | (Real.log 2, z) ∈ transformedDomain (blockComparisons x)} := by
  have hc : (∃ p : Below x, ∃ i : Incomparable x, p.val ≤ i.val) ∨
      ∃ i : Incomparable x, ∃ q : Above x, i.val ≤ q.val := by
    classical
    simpa only [NoMarkCross, not_and_or, not_forall, not_not] using hx
  let a : ℝ := if ∃ p : Below x, ∃ i : Incomparable x, p.val ≤ i.val then 1/32 else 15/16
  let b : ℝ := if ∃ p : Below x, ∃ i : Incomparable x, p.val ≤ i.val then 1/16 else 31/32
  have hab : a < b := by dsimp [a, b]; split <;> norm_num
  have ha : 1/32 ≤ a := by dsimp [a]; split <;> norm_num
  have hb : b ≤ 31/32 := by dsimp [b]; split <;> norm_num
  have hlogs : Real.log (1/4 : ℝ) < Real.log (1/3 : ℝ) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  let U : Set (Coordinates (Below x) (Above x) (Incomparable x)) :=
    preCoord ⁻¹' orderedBand (Real.log (1/4)) (Real.log (1/3)) ∩
    postCoord ⁻¹' orderedBand (-Real.log (1/3)) (-Real.log (1/4)) ∩
    incCoord ⁻¹' orderedBand a b
  have hopen : IsOpen U :=
    (((isOpen_orderedBand _ _).preimage (continuous_pi fun _ => continuous_apply _)).inter
      ((isOpen_orderedBand _ _).preimage (continuous_pi fun _ => continuous_apply _))).inter
      ((isOpen_orderedBand _ _).preimage (continuous_pi fun _ => continuous_apply _))
  obtain ⟨p, hp⟩ := nonempty_orderedBand (J := Below x) hlogs
  obtain ⟨q, hq⟩ := nonempty_orderedBand (J := Above x) (neg_lt_neg hlogs)
  obtain ⟨i, hi⟩ := nonempty_orderedBand (J := Incomparable x) hab
  let z : Blocks x → ℝ := Sum.elim p (Sum.elim q i)
  have hz : z ∈ U := ⟨⟨hp, hq⟩, hi⟩
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hopen z hz
  rw [ball_pi z hε] at hεU
  simp_rw [Real.ball_eq_Ioo] at hεU
  refine ⟨fun j => z j - ε, fun j => z j + ε, fun j => by linarith, ?_⟩
  intro w hw
  obtain ⟨⟨hwp, hwq⟩, hwi⟩ := hεU hw
  have ep (p : Below x) : Real.exp (preCoord w p) ∈ Ioo (1/4 : ℝ) (1/3) := by
    have h₁ := Real.exp_lt_exp.mpr (hwp.2 p).1
    have h₂ := Real.exp_lt_exp.mpr (hwp.2 p).2
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 1/4)] at h₁
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 1/3)] at h₂
    exact ⟨h₁, h₂⟩
  have eq (q : Above x) : Real.exp (-postCoord w q) ∈ Ioo (1/4 : ℝ) (1/3) := by
    have h₁ : Real.exp (Real.log (1/4 : ℝ)) < Real.exp (-postCoord w q) :=
      Real.exp_lt_exp.mpr (by linarith [(hwq.2 q).2])
    have h₂ := Real.exp_lt_exp.mpr (neg_lt_neg (hwq.2 q).1)
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 1/4)] at h₁
    rw [neg_neg, Real.exp_log (by norm_num : (0 : ℝ) < 1/3)] at h₂
    exact ⟨h₁, h₂⟩
  have ei (i : Incomparable x) : incCoord w i ∈ Ioo (1/32 : ℝ) (31/32) :=
    ⟨ha.trans_lt (hwi.2 i).1, (hwi.2 i).2.trans_le hb⟩
  constructor
  · change (Real.log 32, w) ∈ transformedDomain (blockComparisons x)
    refine ⟨Real.log_nonneg (by norm_num), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p
      exact (hwp.2 p).2.trans (Real.log_neg (by norm_num) (by norm_num))
    · intro q
      exact (neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num))).trans (hwq.2 q).1
    · intro i
      exact ⟨by linarith [(ei i).1], by linarith [(ei i).2]⟩
    · exact fun _ _ h => hwp.1.monotone h
    · exact fun _ _ h => hwq.1.monotone h
    · exact fun _ _ h => hwi.1.monotone h
    · intro p q
      linarith [(ep p).2, (eq q).2]
    · intro p i _
      rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 32)]
      linarith [(ep p).2, (ei i).1]
    · intro i q _
      rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 32)]
      linarith [(eq q).2, (ei i).2]
  · intro hs
    by_cases h : ∃ p : Below x, ∃ i : Incomparable x, p.val ≤ i.val
    · obtain ⟨p, i, hpi⟩ := h
      have hle := hs.2.2.2.2.2.2.2.2.1 p i hpi
      change Real.exp (preCoord w p - Real.log 2) ≤ incCoord w i at hle
      rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hle
      have hi := (hwi.2 i).2
      simp only [b, ite_eq_left (show ∃ p : Below x, ∃ i : Incomparable x, p.val ≤ i.val from
        ⟨p, i, hpi⟩)] at hi
      linarith [(ep p).1]
    · obtain ⟨i, q, hiq⟩ := hc.resolve_left h
      have hle := hs.2.2.2.2.2.2.2.2.2 i q hiq
      change Real.exp (-postCoord w q - Real.log 2) ≤ 1 - incCoord w i at hle
      rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hle
      have hi := (hwi.2 i).1
      simp only [a, ite_eq_right h] at hi
      linarith [(eq q).1]

private theorem correctedMass_strict_of_markCross (x : P) (hx : ¬ NoMarkCross x) :
    correctedMass (blockComparisons x) (Real.log 2) <
      correctedMass (blockComparisons x) (Real.log 32) := by
  obtain ⟨l, u, hlu, hbox⟩ := crossComparison_transformedBox x hx
  exact correctedMass_lt_of_box _ (Real.log_le_log (by norm_num) (by norm_num)) l u hlu hbox

private theorem positive_orderPolytopeVolume (x : P) : 0 < volume.real (orderPolytope P) :=
  ENNReal.toReal_pos (orderPolytope_volume_pos x).ne'
    (ne_top_of_le_ne_top ENNReal.one_ne_top (orderPolytope_volume_le_one P))

private theorem actual_windowMoments (x : P) :
    meanWindow x = windowMoment (blockComparisons x) 2 / windowMoment (blockComparisons x) 1 ∧
    secondWindowMoment x = windowMoment (blockComparisons x) 3 / windowMoment (blockComparisons x) 1 := by
  have h₁ := integral_insertionLength_pow x 1
  have h₂ := integral_insertionLength_pow x 2
  simp only [pow_one, Nat.reduceAdd, orderPolytope_volume_eq_windowMoment x,
    ← deletion_windowMoment_eq] at h₁ h₂
  exact ⟨h₁, h₂⟩

private theorem secondWindowMoment_lt_of_markCross (x : P) (hx : ¬ NoMarkCross x) :
    secondWindowMoment x < 3 * (meanWindow x ^ 2 / (2 + meanWindow x)) := by
  obtain ⟨h₁, h₂⟩ := actual_windowMoments x
  rw [h₁, h₂]
  exact windowMoment_three_div_one_lt_of_correctedMass_lt _
    ((orderPolytope_volume_eq_windowMoment x) ▸ positive_orderPolytopeVolume x)
    (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num)) (correctedMass_strict_of_markCross x hx)

private theorem secondWindowMoment_eq_of_noMarkCross (x : P) (hx : NoMarkCross x) :
    secondWindowMoment x = 3 * (meanWindow x ^ 2 / (2 + meanWindow x)) := by
  obtain ⟨h₁, h₂⟩ := actual_windowMoments x
  rw [h₁, h₂]
  exact windowMoment_eq_of_correctedMass_const _
    ((orderPolytope_volume_eq_windowMoment x) ▸ positive_orderPolytopeVolume x)
    (correctedMass_const_of_no_cross _ hx.1 hx.2)

private theorem mark_mean_mem (x : P) : (∫ t, t ∂markLaw x) ∈ Ioo (0 : ℝ) 1 := by
  have ha := ae_markLaw_interior x
  have hi : Integrable (fun t : ℝ => t) (markLaw x) :=
    Integrable.of_bound continuous_id.aestronglyMeasurable 1
      (ha.mono fun _ ht => (Real.norm_of_nonneg ht.1.le).trans_le ht.2.le)
  exact (window_and_coordinate_mean_bounds hi (integrable_const 1) ha
    (ae_of_all _ fun _ => zero_lt_one)).2

private theorem normalized_sharpRhs (W : ℝ) (hW : 0 < W) :
    3 * (W ^ 2 / (2 + W)) / (3 * W) = W / (2 + W) := by
  field_simp [hW.ne', (show 2 + W ≠ 0 by positivity)]

private theorem airesKahn_conjecture_12_8_lt_of_markCross (x : P) (hx : ¬ NoMarkCross x) :
    let H := ∫ t, t ∂markLaw x
    let W := meanWindow x
    (∫ t, t ^ 2 ∂markLaw x) - H ^ 2 < W * H * (1 - H) / (2 + W) := by
  dsimp only
  let H := ∫ t, t ∂markLaw x
  let W := meanWindow x
  have hh := mark_mean_mem x
  have hW := (meanWindow_mem x).1
  have hnorm := (variance_le_window_of_uniform_orderPolytope x).trans_lt
    (div_lt_div_of_pos_right (secondWindowMoment_lt_of_markCross x hx)
      (show 0 < 3 * W by positivity))
  rw [normalized_sharpRhs W hW] at hnorm
  have h := (div_lt_iff₀ (mul_pos hh.1 (sub_pos.mpr hh.2))).1 hnorm
  convert h using 1
  ring

private theorem original_variance_data (x : P) :
    ProbabilityTheory.variance (fun z => z x) (uniformOrderPolytope x) =
      (∫ t, t ^ 2 ∂markLaw x) - (∫ t, t ∂markLaw x) ^ 2 ∧
    (∫ z, z x ∂uniformOrderPolytope x) = ∫ t, t ∂markLaw x ∧
    (∫ z, insertionLength x (fun i => z i.val) ∂uniformOrderPolytope x) = meanWindow x := by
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
  have hs : Measurable (fun t : ℝ => t ^ 2) := measurable_id.pow_const 2
  have hi : Measurable (fun t : ℝ => t) := measurable_id
  refine ⟨?_, ?_, hw.symm⟩
  · rw [markLaw_eq_map_eval, integral_map hmeas.aemeasurable hs.aestronglyMeasurable,
      integral_map hmeas.aemeasurable hi.aestronglyMeasurable, ProbabilityTheory.variance_eq_sub hLp]
    rfl
  · rw [markLaw_eq_map_eval, integral_map hmeas.aemeasurable hi.aestronglyMeasurable]

/-- Every cross-comparison forces strict inequality for the original uniform law. -/
private theorem airesKahn_conjecture_12_8_variance_lt_of_markCross (x : P) (hx : ¬ NoMarkCross x) :
    let μ := uniformOrderPolytope x
    let H := ∫ z, z x ∂μ
    let W := ∫ z, insertionLength x (fun i => z i.val) ∂μ
    ProbabilityTheory.variance (fun z => z x) μ < W * H * (1 - H) / (2 + W) := by
  dsimp only
  obtain ⟨hv, hh, hw⟩ := original_variance_data x
  rw [hv, hh, hw]
  exact airesKahn_conjecture_12_8_lt_of_markCross x hx

private def weight (x : P) (t : ℝ) (i : Deletion x) : ℝ :=
  if i.val < x then t else if x < i.val then 1 - t else 1

private def shift (x : P) (t : ℝ) (i : Deletion x) : ℝ :=
  if x < i.val then t else 0

private def stretch (x : P) (t : ℝ) (z : Deletion x → ℝ) : Deletion x → ℝ :=
  fun i => shift x t i + weight x t i * z i

omit [Fintype P] in
private theorem weight_pos (x : P) {t : ℝ} (ht : t ∈ Ioo 0 1) (i : Deletion x) :
    0 < weight x t i := by
  unfold weight
  split
  · exact ht.1
  split
  · exact sub_pos.mpr ht.2
  · exact zero_lt_one

omit [Fintype P] in
private theorem stretch_below (x : P) (t : ℝ) (z : Deletion x → ℝ) (p : Below x) :
    stretch x t z p.val = t * z p.val := by
  simp [stretch, shift, weight, p.property, not_lt_of_ge p.property.le]

omit [Fintype P] in
private theorem stretch_above (x : P) (t : ℝ) (z : Deletion x → ℝ) (q : Above x) :
    stretch x t z q.val = t + (1 - t) * z q.val := by
  simp [stretch, shift, weight, q.property, not_lt_of_ge q.property.le]

omit [Fintype P] in
private theorem stretch_inc (x : P) (t : ℝ) (z : Deletion x → ℝ) (i : Incomparable x) :
    stretch x t z i.val = z i.val := by
  simp [stretch, shift, weight, i.property.1, i.property.2]

private theorem mem_markedSlice_iff_noMarkCross (x : P) (hx : NoMarkCross x) {t : ℝ}
    (ht : t ∈ Icc 0 1) (z : Deletion x → ℝ) :
    z ∈ markedSlice x t ↔
      (∀ p : Below x, z p.val ∈ Icc 0 t) ∧
      (∀ q : Above x, z q.val ∈ Icc t 1) ∧
      (∀ i : Incomparable x, z i.val ∈ Icc 0 1) ∧
      (∀ p p' : Below x, p.val ≤ p'.val → z p.val ≤ z p'.val) ∧
      (∀ q q' : Above x, q.val ≤ q'.val → z q.val ≤ z q'.val) ∧
      (∀ i i' : Incomparable x, i.val ≤ i'.val → z i.val ≤ z i'.val) := by
  change (_ ∧ Monotone z ∧ (∀ i ∈ markPred x, z i ≤ t) ∧
    (∀ i ∈ markSucc x, t ≤ z i) ∧ _) ↔ _
  constructor
  · rintro ⟨hb, hm, hp, hq, _⟩
    exact ⟨fun p => ⟨hb.1 p.val, hp p.val ((mem_markPred x p.val).2 p.property)⟩,
      fun q => ⟨hq q.val ((mem_markSucc x q.val).2 q.property), hb.2 q.val⟩,
      fun i => ⟨hb.1 i.val, hb.2 i.val⟩, fun _ _ h => hm h,
      fun _ _ h => hm h, fun _ _ h => hm h⟩
  · rintro ⟨hp, hq, hi, hpp, hqq, hii⟩
    have hbox (i : Deletion x) : z i ∈ Icc (0 : ℝ) 1 := by
      obtain ⟨j, rfl⟩ := (blockEquiv x).surjective i
      rcases j with p | (q | i)
      · exact ⟨(hp p).1, (hp p).2.trans ht.2⟩
      · exact ⟨ht.1.trans (hq q).1, (hq q).2⟩
      · exact hi i
    exact ⟨⟨fun i => (hbox i).1, fun i => (hbox i).2⟩,
      (monotone_iff_blockComparisons x z).2
        ⟨hpp, hqq, hii, fun p q => (hp p).2.trans (hq q).1,
        fun p i h => (hx.1 p i h).elim, fun i q h => (hx.2 i q h).elim⟩,
      fun i h => (hp ⟨i, (mem_markPred x i).1 h⟩).2,
      fun i h => (hq ⟨i, (mem_markSucc x i).1 h⟩).1,
      fun i => (hbox i).2⟩

private def stretchBase (x : P) : Set (Deletion x → ℝ) :=
  {z | (∀ p : Below x, z p.val ∈ Icc 0 1) ∧
       (∀ q : Above x, z q.val ∈ Icc 0 1) ∧
       (∀ i : Incomparable x, z i.val ∈ Icc 0 1) ∧
       (∀ p p' : Below x, p.val ≤ p'.val → z p.val ≤ z p'.val) ∧
       (∀ q q' : Above x, q.val ≤ q'.val → z q.val ≤ z q'.val) ∧
       (∀ i i' : Incomparable x, i.val ≤ i'.val → z i.val ≤ z i'.val)}

private theorem stretch_mem_iff (x : P) (hx : NoMarkCross x) {t : ℝ}
    (ht : t ∈ Ioo 0 1) (z : Deletion x → ℝ) :
    stretch x t z ∈ markedSlice x t ↔ z ∈ stretchBase x := by
  have hpre (r : ℝ) : t * r ∈ Icc 0 t ↔ r ∈ Icc 0 1 := by
    simp only [mem_Icc, mul_nonneg_iff_of_pos_left ht.1, mul_le_iff_le_one_right ht.1]
  have hpost (r : ℝ) : t + (1 - t) * r ∈ Icc t 1 ↔ r ∈ Icc 0 1 := by
    have hd : 0 < 1 - t := sub_pos.mpr ht.2
    have h₁ : t ≤ t + (1-t)*r ↔ 0 ≤ r := by
      rw [le_add_iff_nonneg_right, mul_nonneg_iff_of_pos_left hd]
    have h₂ : t + (1-t)*r ≤ 1 ↔ r ≤ 1 := by
      rw [← le_sub_iff_add_le', mul_le_iff_le_one_right hd]
    exact and_congr h₁ h₂
  rw [mem_markedSlice_iff_noMarkCross x hx ⟨ht.1.le, ht.2.le⟩]
  simp only [stretchBase, mem_ofPred_eq, stretch_below, stretch_above, stretch_inc,
    hpre, hpost, add_le_add_iff_left, mul_le_mul_iff_right₀ ht.1,
    mul_le_mul_iff_right₀ (sub_pos.mpr ht.2)]

private theorem measurableSet_stretchBase (x : P) (hx : NoMarkCross x) :
    MeasurableSet (stretchBase x) := by
  have he : stretchBase x = stretch x (1/2) ⁻¹' markedSlice x (1/2) :=
    Set.ext fun z => (stretch_mem_iff x hx (show (1/2 : ℝ) ∈ Ioo 0 1 by norm_num) z).symm
  rw [he]
  exact (measurableSet_markedSlice x _).preimage
    ((continuous_pi fun i => continuous_const.add (continuous_const.mul (continuous_apply i))).measurable)

omit [Fintype P] in
private theorem stretch_injective (x : P) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    Function.Injective (stretch x t) := by
  intro z w he
  funext i
  have hi := congrFun he i
  exact (mul_left_cancel₀ (weight_pos x ht i).ne') (add_left_cancel hi)

private theorem stretch_image (x : P) (hx : NoMarkCross x) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    stretch x t '' stretchBase x = markedSlice x t := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (stretch_mem_iff x hx ht z).2 hz
  · intro hw
    let z (i : Deletion x) := (w i - shift x t i) / weight x t i
    have heq : stretch x t z = w := by
      funext i
      dsimp [stretch, z]
      rw [mul_div_cancel₀ _ (weight_pos x ht i).ne']
      ring
    exact ⟨z, (stretch_mem_iff x hx ht z).1 (heq.symm ▸ hw), heq⟩

private def stretchDeriv (x : P) (t : ℝ) : (Deletion x → ℝ) →L[ℝ] (Deletion x → ℝ) :=
  ContinuousLinearMap.pi fun i => weight x t i • ContinuousLinearMap.proj i

private theorem hasFDerivAt_stretch (x : P) (t : ℝ) (z : Deletion x → ℝ) :
    HasFDerivAt (stretch x t) (stretchDeriv x t) z := by
  apply hasFDerivAt_pi.mpr
  intro i
  simpa [stretch, stretchDeriv, smul_eq_mul] using
    ((hasFDerivAt_apply (𝕜 := ℝ) i z).const_smul (weight x t i)).const_add (shift x t i)

private theorem det_stretchDeriv_pos (x : P) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    0 < (stretchDeriv x t).det := by
  let e := Pi.basisFun ℝ (Deletion x)
  have hmat : LinearMap.toMatrix e e (stretchDeriv x t).toLinearMap =
      Matrix.diagonal (weight x t) := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    simp only [e, Pi.basisFun_repr, ContinuousLinearMap.coe_coe, stretchDeriv,
      ContinuousLinearMap.pi_apply, smul_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, Pi.basisFun_apply]
    by_cases h : i = j
    · subst j
      simp
    · simp [Matrix.diagonal_apply_ne _ h, Pi.single_eq_of_ne h]
  change 0 < LinearMap.det (stretchDeriv x t).toLinearMap
  rw [← LinearMap.det_toMatrix e, hmat, Matrix.det_diagonal]
  exact Finset.prod_pos fun i _ => weight_pos x ht i

private theorem setIntegral_markedSlice_stretch (x : P) (hx : NoMarkCross x) {t : ℝ}
    (ht : t ∈ Ioo 0 1) (f : (Deletion x → ℝ) → ℝ) :
    (∫ z in markedSlice x t, f z) =
      (stretchDeriv x t).det * ∫ z in stretchBase x, f (stretch x t z) := by
  rw [← stretch_image x hx ht]
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume (measurableSet_stretchBase x hx)
    (fun z _ => (hasFDerivAt_stretch x t z).hasFDerivWithinAt) (stretch_injective x ht).injOn]
  simp only [abs_of_pos (det_stretchDeriv_pos x ht), smul_eq_mul, integral_const_mul]

private theorem sliceAverage_markedSlice_stretch (x : P) (hx : NoMarkCross x) {t : ℝ}
    (ht : t ∈ Ioo 0 1) (f : (Deletion x → ℝ) → ℝ) :
    sliceAverage (↑(markPred x) : Set (Deletion x)) ↑(markSucc x) t f =
      (∫ z in stretchBase x, f (stretch x t z)) / (∫ _ in stretchBase x, (1 : ℝ)) := by
  unfold sliceAverage
  rw [sliceMoment_eq_integral_markedSlice, sliceMoment_eq_integral_markedSlice,
    setIntegral_markedSlice_stretch x hx ht f,
    setIntegral_markedSlice_stretch x hx ht (fun _ => 1)]
  exact mul_div_mul_left _ _ (det_stretchDeriv_pos x ht).ne'

private theorem sentinelMaximum_scales {J : Type*} (S : Finset J) {a u v : ℝ}
    (ha : 0 < a) (f : J → ℝ)
    (hu : ∀ c, u ≤ c ↔ 0 ≤ c ∧ ∀ i ∈ S, a * f i ≤ c)
    (hv : ∀ c, v ≤ c ↔ 0 ≤ c ∧ ∀ i ∈ S, f i ≤ c) :
    u = a * v := by
  have h (c : ℝ) : u ≤ a * c ↔ v ≤ c := by
    rw [hu, hv]
    simp only [mul_nonneg_iff_of_pos_left ha, mul_le_mul_iff_right₀ ha]
  refine le_antisymm ((h v).2 le_rfl) ?_
  have hv' := (h (u / a)).1 (by rw [mul_div_cancel₀ _ ha.ne'])
  calc
    a * v ≤ a * (u / a) := mul_le_mul_of_nonneg_left hv' ha.le
    _ = u := mul_div_cancel₀ _ ha.ne'

private theorem stretch_lower (x : P) {t : ℝ} (ht : t ∈ Ioo 0 1) (z : Deletion x → ℝ) :
    insertionLower x (stretch x t z) = t * insertionLower x z := by
  apply sentinelMaximum_scales (markPred x) ht.1 z _ (insertionLower_le_iff x z)
  intro c
  rw [insertionLower_le_iff]
  refine and_congr_right fun _ => forall₂_congr fun i hi => ?_
  rw [stretch_below x t z ⟨i, (mem_markPred x i).1 hi⟩]

private theorem insertionUpper_complement_le_iff (x : P) (z : Deletion x → ℝ) (c : ℝ) :
    1 - insertionUpper x z ≤ c ↔
      0 ≤ c ∧ ∀ i ∈ markSucc x, 1 - z i ≤ c := by
  rw [sub_le_comm, le_insertionUpper_iff, sub_le_self_iff]
  exact and_congr_right fun _ => forall₂_congr fun i hi => sub_le_comm

private theorem stretch_upper_complement (x : P) {t : ℝ} (ht : t ∈ Ioo 0 1)
    (z : Deletion x → ℝ) :
    1 - insertionUpper x (stretch x t z) = (1 - t) * (1 - insertionUpper x z) := by
  apply sentinelMaximum_scales (markSucc x) (sub_pos.mpr ht.2) (fun i => 1 - z i) _
    (insertionUpper_complement_le_iff x z)
  intro c
  rw [insertionUpper_complement_le_iff]
  refine and_congr_right fun _ => forall₂_congr fun i hi => ?_
  rw [stretch_above x t z ⟨i, (mem_markSucc x i).1 hi⟩]
  dsimp only
  constructor <;> intro h <;> linarith

/-- With no cross-comparisons, the two normalized conditional gaps are constant
on the entire interior, under the actual uniform section laws. -/
private theorem gapRatios_const_of_noMarkCross (x : P) (hx : NoMarkCross x) :
    ∃ A B : ℝ, ∀ t ∈ Ioo (0 : ℝ) 1,
      lowerGapRatio (markPred x) (↑(markSucc x) : Set (Deletion x)) t = A ∧
      upperGapRatio (↑(markPred x) : Set (Deletion x)) (markSucc x) t = B := by
  let V : ℝ := ∫ _ in stretchBase x, (1 : ℝ)
  let L : ℝ := ∫ z in stretchBase x, insertionLower x z
  let R : ℝ := ∫ z in stretchBase x, 1 - insertionUpper x z
  refine ⟨1 - L / V, 1 - R / V, fun t ht => ⟨?_, ?_⟩⟩
  · unfold lowerGapRatio
    change 1 - sliceAverage (↑(markPred x) : Set (Deletion x)) ↑(markSucc x) t
      (insertionLower x) / t = _
    rw [sliceAverage_markedSlice_stretch x hx ht]
    simp_rw [stretch_lower x ht]
    rw [integral_const_mul]
    change 1 - (t * L / V) / t = 1 - L / V
    rw [mul_div_assoc, mul_div_cancel_left₀ _ ht.1.ne']
  · unfold upperGapRatio
    change 1 - sliceAverage (↑(markPred x) : Set (Deletion x)) ↑(markSucc x) t
      (fun z => predecessorMaximum (markSucc x) (fun i => 1 - z i)) / (1 - t) = _
    have he : (fun z : Deletion x → ℝ => predecessorMaximum (markSucc x) (fun i => 1 - z i)) =
        fun z => 1 - insertionUpper x z := by
      funext z
      rw [insertionUpper, sub_sub_cancel]
    rw [he, sliceAverage_markedSlice_stretch x hx ht]
    simp_rw [stretch_upper_complement x ht]
    rw [integral_const_mul]
    change 1 - ((1 - t) * R / V) / (1 - t) = 1 - R / V
    rw [mul_div_assoc, mul_div_cancel_left₀ _ (sub_pos.mpr ht.2).ne']

/-- Constancy of the normalized gaps gives equality in the first variance comparison. -/
private theorem variance_eq_window_of_noMarkCross (x : P) (hx : NoMarkCross x) :
    let H := ∫ t, t ∂markLaw x
    ((∫ t, t ^ 2 ∂markLaw x) - H ^ 2) / (H * (1 - H)) =
      secondWindowMoment x / (3 * meanWindow x) := by
  dsimp only
  let H := ∫ t, t ∂markLaw x
  let M := ∫ t, t ^ 2 ∂markLaw x
  let W := meanWindow x
  have hh : H ∈ Ioo 0 1 := mark_mean_mem x
  have hW : 0 < W := (meanWindow_mem x).1
  have hu := ae_markLaw_interior x
  have h₁ : Integrable (fun t : ℝ => t) (markLaw x) :=
    Integrable.of_bound continuous_id.aestronglyMeasurable 1
      (hu.mono fun _ ht => (Real.norm_of_nonneg ht.1.le).trans_le ht.2.le)
  have h₂ : Integrable (fun t : ℝ => t ^ 2) (markLaw x) :=
    Integrable.of_bound (continuous_id.pow 2).aestronglyMeasurable 1
      (hu.mono fun t ht => by
        rw [Real.norm_of_nonneg (sq_nonneg t)]
        nlinarith [mul_nonneg ht.1.le (sub_nonneg.mpr ht.2.le)])
  obtain ⟨A, B, hconst⟩ := gapRatios_const_of_noMarkCross x hx
  obtain ⟨hl, hr, hd⟩ := uniformInsertion_gap_moments x
  rw [integral_congr_ae (hu.mono fun t ht => by rw [(hconst t ht).1]),
    integral_mul_const] at hl
  rw [integral_congr_ae (hu.mono fun t ht => by rw [(hconst t ht).2]),
    integral_mul_const, integral_sub (integrable_const _) h₁] at hr
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hr
  have hl' : A = W / 2 / H := (eq_div_iff hh.1.ne').2 (by
    change H * A = W / 2 at hl
    linarith)
  have hr' : B = W / 2 / (1 - H) := (eq_div_iff (sub_pos.mpr hh.2).ne').2 (by
    change (1 - H) * B = W / 2 at hr
    linarith)
  have hleft :
      (∫ t, t * (t * lowerGapRatio (markPred x) (↑(markSucc x) : Set (Deletion x)) t)
        ∂markLaw x) = M * A := by
    rw [← integral_mul_const]
    exact integral_congr_ae (hu.mono fun t ht => by dsimp only; rw [(hconst t ht).1]; ring)
  have hright :
      (∫ t, (1 - t) * (t * upperGapRatio (↑(markPred x) : Set (Deletion x)) (markSucc x) t)
        ∂markLaw x) = (H - M) * B := by
    dsimp only [H, M]
    rw [← integral_sub h₁ h₂, ← integral_mul_const]
    exact integral_congr_ae (hu.mono fun t ht => by dsimp only; rw [(hconst t ht).2]; ring)
  rw [hleft, hright, hl', hr'] at hd
  have hlinear : (M - H ^ 2) / (H * (1 - H)) * (W / 2) = secondWindowMoment x / 6 := by
    rw [← hd]
    field_simp [hh.1.ne', (sub_pos.mpr hh.2).ne']
    ring
  apply (eq_div_iff (show 3 * W ≠ 0 by positivity)).2
  calc
    _ * (3 * W) = ((M - H ^ 2) / (H * (1 - H)) * (W / 2)) * 6 := by ring
    _ = secondWindowMoment x := by rw [hlinear]; ring

private theorem airesKahn_conjecture_12_8_eq_of_noMarkCross (x : P) (hx : NoMarkCross x) :
    let H := ∫ t, t ∂markLaw x
    let W := meanWindow x
    (∫ t, t ^ 2 ∂markLaw x) - H ^ 2 = W * H * (1 - H) / (2 + W) := by
  dsimp only
  let H := ∫ t, t ∂markLaw x
  let W := meanWindow x
  have hh := mark_mean_mem x
  have hW := (meanWindow_mem x).1
  have hnorm := variance_eq_window_of_noMarkCross x hx
  dsimp only at hnorm
  rw [secondWindowMoment_eq_of_noMarkCross x hx, normalized_sharpRhs W hW] at hnorm
  have h := (div_eq_iff (mul_pos hh.1 (sub_pos.mpr hh.2)).ne').1 hnorm
  convert h using 1
  ring

/-- Equality in (66) for normalized Lebesgue measure on the original order polytope
holds exactly when no comparison joins the incomparable block to another block. -/
theorem airesKahn_conjecture_12_8_variance_eq_iff_noMarkCross (x : P) :
    let μ := uniformOrderPolytope x
    let H := ∫ z, z x ∂μ
    let W := ∫ z, insertionLength x (fun i => z i.val) ∂μ
    ProbabilityTheory.variance (fun z => z x) μ = W * H * (1 - H) / (2 + W) ↔
      NoMarkCross x := by
  dsimp only
  constructor
  · intro h
    by_contra hx
    exact (airesKahn_conjecture_12_8_variance_lt_of_markCross x hx).ne h
  · intro hx
    obtain ⟨hv, hh, hw⟩ := original_variance_data x
    rw [hv, hh, hw]
    exact airesKahn_conjecture_12_8_eq_of_noMarkCross x hx

end
end AiresKahn
