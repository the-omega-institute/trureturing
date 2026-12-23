/- GID: D5/S3/Combinatorics/Poset/OrderPolytope/NormalizedSlice
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Poset/OrderPolytope/NormalizedSlice
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The normalized lower and upper gaps vary monotonically along order slices. -/
import D5.S3.Combinatorics.Poset.OrderPolytope.CubicalSlice
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open MeasureTheory Set
open scoped Pointwise

namespace AiresKahn

noncomputable section

variable {ι : Type*} [Fintype ι] [Preorder ι]

/-- The unnormalized slice moment in the unit cube with the mark fixed at `t`. -/
def sliceMoment (below above : Set ι) (t : ℝ) (f : (ι → ℝ) → ℝ) : ℝ :=
  ∫ z in unitCube, (orderSlice below above t 1).indicator f z

/-- Mean of an observable on the slice. The normalization is used at positive mass. -/
def sliceAverage (below above : Set ι) (t : ℝ) (f : (ι → ℝ) → ℝ) : ℝ :=
  sliceMoment below above t f / sliceMoment below above t (fun _ => 1)

private def closedBox (a : ℝ) : Set (ι → ℝ) :=
  Icc (fun _ => 0) (fun _ => a)

omit [Preorder ι] in
private theorem cube_ae_eq_closedBox : (unitCube : Set (ι → ℝ)) =ᵐ[volume] closedBox 1 := by
  rw [volume_pi]
  simpa only [unitCube, closedBox, ← pi_univ_Icc] using
    (Measure.univ_pi_Ico_ae_eq_Icc (μ := fun _ : ι => (volume : Measure ℝ))
      (f := fun _ => 0) (g := fun _ => 1))

omit [Fintype ι] [Preorder ι] in
private theorem smul_closedBox {a : ℝ} (ha : 0 < a) :
    a • (closedBox 1 : Set (ι → ℝ)) = closedBox a := by
  ext z
  rw [mem_smul_set_iff_inv_smul_mem₀ ha.ne']
  have ha' : 0 < a⁻¹ := inv_pos.mpr ha
  change ((∀ i, 0 ≤ a⁻¹ * z i) ∧ (∀ i, a⁻¹ * z i ≤ 1)) ↔
    (∀ i, 0 ≤ z i) ∧ (∀ i, z i ≤ a)
  refine and_congr ?_ ?_
  · exact forall_congr' fun i => by
      simpa only [mul_zero] using
        (mul_le_mul_iff_of_pos_left ha' : a⁻¹ * 0 ≤ a⁻¹ * z i ↔ 0 ≤ z i)
  · exact forall_congr' fun i => by
      simpa only [inv_mul_cancel₀ ha.ne'] using
        (mul_le_mul_iff_of_pos_left ha' : a⁻¹ * z i ≤ a⁻¹ * a ↔ z i ≤ a)

omit [Fintype ι] in
private theorem smul_mem_orderSlice (below above : Set ι)
    {a t : ℝ} (ha : 0 < a) (z : ι → ℝ) :
    a • z ∈ orderSlice below above (a * t) a ↔ z ∈ orderSlice below above t 1 := by
  change (Monotone (fun i => a * z i) ∧
      (∀ i ∈ below, a * z i ≤ a * t) ∧ (∀ i ∈ above, a * t ≤ a * z i) ∧
      (∀ i, a * z i ≤ a)) ↔ _
  rw [show (∀ i, a * z i ≤ a) ↔ ∀ i, z i ≤ 1 from
    forall_congr' fun i => by
      simpa only [mul_one] using
        (mul_le_mul_iff_of_pos_left ha : a * z i ≤ a * 1 ↔ z i ≤ 1)]
  simp only [Monotone, mul_le_mul_iff_of_pos_left ha, orderSlice, mem_ofPred_eq]

private theorem truncated_sliceMoment_scale (below above : Set ι) {a t : ℝ}
    (ha : 0 < a) (ha₁ : a ≤ 1) (f : (ι → ℝ) → ℝ) :
    (∫ z in unitCube, (orderSlice below above (a * t) a).indicator f z) =
      a ^ Module.finrank ℝ (ι → ℝ) * sliceMoment below above t (fun z => f (a • z)) := by
  classical
  let g := (orderSlice below above (a * t) a).indicator f
  have hbox : (∫ z in (closedBox a : Set (ι → ℝ)), g z) =
      ∫ z in (closedBox 1 : Set (ι → ℝ)), g z := by
    symm
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (show MeasurableSet (closedBox 1 : Set (ι → ℝ)) from isClosed_Icc.measurableSet)
      (fun z hz => ⟨hz.1, fun i => (hz.2 i).trans ha₁⟩) ?_
    intro z hz
    apply Set.indicator_of_notMem
    intro hm
    exact hz.2 ⟨hz.1.1, hm.2.2.2⟩
  have hscale := Measure.setIntegral_comp_smul_of_pos
    (volume : Measure (ι → ℝ)) g (closedBox 1) ha
  rw [smul_closedBox ha, hbox, smul_eq_mul] at hscale
  have heq (z : ι → ℝ) : g (a • z) =
      (orderSlice below above t 1).indicator (fun w => f (a • w)) z := by
    by_cases hz : z ∈ orderSlice below above t 1
    · simp [g, Set.indicator_of_mem hz,
        Set.indicator_of_mem ((smul_mem_orderSlice below above ha z).2 hz)]
    · simp [g, Set.indicator_of_notMem hz,
        Set.indicator_of_notMem (fun h => hz ((smul_mem_orderSlice below above ha z).1 h))]
  rw [setIntegral_congr_set cube_ae_eq_closedBox]
  unfold sliceMoment
  rw [setIntegral_congr_set cube_ae_eq_closedBox]
  simp only [heq] at hscale
  change _ = _ * _
  rw [hscale, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ha.ne'), one_mul]

private theorem sliceMoment_smul (below above : Set ι) (t a : ℝ) (f : (ι → ℝ) → ℝ) :
    sliceMoment below above t (fun z => a * f z) = a * sliceMoment below above t f := by
  unfold sliceMoment
  rw [← integral_const_mul]
  congr 1
  funext z
  by_cases hz : z ∈ orderSlice below above t 1 <;> simp [hz]

/-- A nonnegative increasing degree-one homogeneous observable has decreasing
slice mean after dividing by the fixed coordinate. The mass hypothesis is
explicit and applies to both slices. -/
theorem normalized_sliceAverage_antitone (below above : Set ι)
    {f : (ι → ℝ) → ℝ} (hf : Continuous f) (hmono : Monotone f)
    (hfpos : ∀ z ∈ unitCube, 0 ≤ f z)
    (hfscale : ∀ (a : ℝ), 0 < a → ∀ z, f (a • z) = a * f z)
    {s t : ℝ} (hs : s ∈ Ioo 0 1) (ht : t ∈ Ioo 0 1) (hst : s ≤ t)
    (hms : 0 < sliceMoment below above s (fun _ => 1))
    (hmt : 0 < sliceMoment below above t (fun _ => 1)) :
    sliceAverage below above t f / t ≤ sliceAverage below above s f / s := by
  let a := s / t
  have ha : 0 < a := div_pos hs.1 ht.1
  have ha₁ : a ≤ 1 := (div_le_iff₀ ht.1).2 (by simpa using hst)
  have hat : a * t = s := div_mul_cancel₀ s ht.1.ne'
  have h := integral_orderSlice_truncation below above (Ioo_subset_Icc_self hs)
      (show a ∈ Icc 0 1 from ⟨ha.le, ha₁⟩) (by simp : (1 : ℝ) ∈ Icc 0 1)
      ha₁ hf hmono hfpos
  rw [← hat] at h
  rw [truncated_sliceMoment_scale below above ha ha₁ f,
    truncated_sliceMoment_scale below above ha ha₁ (fun _ => 1)] at h
  simp only [hat, hfscale a ha, sliceMoment_smul] at h
  change sliceMoment below above s (fun _ => 1) *
      (a ^ Module.finrank ℝ (ι → ℝ) * (a * sliceMoment below above t f)) ≤
    (a ^ Module.finrank ℝ (ι → ℝ) * sliceMoment below above t (fun _ => 1)) *
      sliceMoment below above s f at h
  have hpow : 0 < a ^ Module.finrank ℝ (ι → ℝ) := pow_pos ha _
  have h' : sliceMoment below above s (fun _ => 1) * (a * sliceMoment below above t f) ≤
      sliceMoment below above t (fun _ => 1) * sliceMoment below above s f := by
    apply (mul_le_mul_iff_of_pos_left hpow).1
    simpa only [mul_left_comm, mul_assoc] using h
  unfold sliceAverage
  rw [div_div, div_div, div_le_div_iff₀ (mul_pos hmt ht.1) (mul_pos hms hs.1)]
  have h'' := mul_le_mul_of_nonneg_left h' ht.1.le
  calc
    _ = sliceMoment below above t f * (sliceMoment below above s (fun _ => 1) * (a * t)) := by
      rw [hat]
    _ = t * (sliceMoment below above s (fun _ => 1) * (a * sliceMoment below above t f)) := by ring
    _ ≤ t * (sliceMoment below above t (fun _ => 1) * sliceMoment below above s f) := h''
    _ = _ := by ring


private def withSentinel (pred : Finset ι) : Finset (Option ι) :=
  open Classical in insert none (pred.image some)

omit [Fintype ι] [Preorder ι] in
private theorem sentinel_mem (pred : Finset ι) : none ∈ withSentinel pred := by
  classical
  simp [withSentinel]

private def withZero (z : ι → ℝ) : Option ι → ℝ := fun i => i.elim 0 z

/-- The maximum predecessor coordinate with sentinel zero. -/
def predecessorMaximum (pred : Finset ι) (z : ι → ℝ) : ℝ :=
  (withSentinel pred).sup' ⟨none, sentinel_mem pred⟩ (withZero z)

omit [Fintype ι] [Preorder ι] in
private theorem predecessorMaximum_nonneg (pred : Finset ι) (z : ι → ℝ) :
    0 ≤ predecessorMaximum pred z := Finset.le_sup' (withZero z) (sentinel_mem pred)

omit [Fintype ι] [Preorder ι] in
private theorem predecessorMaximum_continuous (pred : Finset ι) :
    Continuous (predecessorMaximum pred) := by
  refine Continuous.finset_sup'_apply ⟨none, sentinel_mem pred⟩ (fun i _ => ?_)
  cases i
  · exact continuous_const
  · exact continuous_apply _

omit [Fintype ι] [Preorder ι] in
private theorem predecessorMaximum_monotone (pred : Finset ι) :
    Monotone (predecessorMaximum pred) := by
  intro z w hzw
  apply Finset.sup'_le
  intro i hi
  have h := Finset.le_sup' (withZero w) hi
  cases i with
  | none => exact h
  | some j => exact (hzw j).trans h

omit [Fintype ι] [Preorder ι] in
private theorem predecessorMaximum_smul (pred : Finset ι) {a : ℝ} (ha : 0 < a)
    (z : ι → ℝ) : predecessorMaximum pred (a • z) = a * predecessorMaximum pred z := by
  have heq (i : Option ι) : withZero (a • z) i = a * withZero z i := by
    cases i <;> simp [withZero, Pi.smul_apply, smul_eq_mul]
  unfold predecessorMaximum
  apply le_antisymm
  · apply Finset.sup'_le
    intro i hi
    rw [heq]
    exact mul_le_mul_of_nonneg_left (Finset.le_sup' (withZero z) hi) ha.le
  · rw [← le_div_iff₀' ha]
    apply Finset.sup'_le
    intro i hi
    apply (le_div_iff₀' ha).2
    rw [← heq]
    exact Finset.le_sup' (withZero (a • z)) hi

/-- The conditional lower gap, divided by the value of the marked coordinate. -/
def lowerGapRatio (pred : Finset ι) (above : Set ι) (t : ℝ) : ℝ :=
  1 - sliceAverage (↑pred : Set ι) above t (predecessorMaximum pred) / t

/-- FKG makes the normalized conditional lower gap increasing on interior
marked slices of positive volume. -/
theorem lowerGapRatio_monotoneOn (pred : Finset ι) (above : Set ι)
    (hmass : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < sliceMoment (↑pred : Set ι) above t (fun _ => 1)) :
    MonotoneOn (lowerGapRatio pred above) (Ioo 0 1) := by
  intro s hs t ht hst
  exact sub_le_sub_left
    (normalized_sliceAverage_antitone (↑pred : Set ι) above
      (predecessorMaximum_continuous pred) (predecessorMaximum_monotone pred)
      (fun z _ => predecessorMaximum_nonneg pred z)
      (fun _ ha z => predecessorMaximum_smul pred ha z)
      hs ht hst (hmass s hs) (hmass t ht)) 1


private def reflect (z : ι → ℝ) : ι → ℝ := fun i => 1 - z i

omit [Fintype ι] [Preorder ι] in
private theorem reflect_reflect (z : ι → ℝ) : reflect (reflect z) = z := by
  funext i
  simp [reflect]

private def reflectHomeomorph : (ι → ℝ) ≃ₜ (ι → ℝ) where
  toFun := reflect
  invFun := reflect
  left_inv := reflect_reflect
  right_inv := reflect_reflect
  continuous_toFun := continuous_pi fun i => continuous_const.sub (continuous_apply i)
  continuous_invFun := continuous_pi fun i => continuous_const.sub (continuous_apply i)

omit [Fintype ι] [Preorder ι] in
private theorem reflect_preimage_closedBox :
    reflect ⁻¹' (closedBox 1 : Set (ι → ℝ)) = closedBox 1 := by
  ext z
  change ((∀ i, 0 ≤ 1 - z i) ∧ (∀ i, 1 - z i ≤ 1)) ↔
    (∀ i, 0 ≤ z i) ∧ (∀ i, z i ≤ 1)
  constructor
  · rintro ⟨h₀, h₁⟩
    exact ⟨fun i => by linarith [h₁ i], fun i => by linarith [h₀ i]⟩
  · rintro ⟨h₀, h₁⟩
    exact ⟨fun i => by linarith [h₁ i], fun i => by linarith [h₀ i]⟩

omit [Fintype ι] in
private theorem reflect_mem_orderSlice (below above : Set ι) (t : ℝ) (z : ι → ℝ)
    (hz : z ∈ closedBox 1) :
    reflect z ∈ orderSlice (ι := ιᵒᵈ) above below (1 - t) 1 ↔
      z ∈ orderSlice below above t 1 := by
  constructor
  · rintro ⟨hmono, ha, hb, _⟩
    refine ⟨fun i j hij => ?_, fun i hi => ?_, fun i hi => ?_, hz.2⟩
    · have h := hmono (a := j) (b := i) hij
      dsimp [reflect] at h
      linarith
    · have h := hb i hi
      dsimp [reflect] at h
      linarith
    · have h := ha i hi
      dsimp [reflect] at h
      linarith
  · rintro ⟨hmono, hb, ha, _⟩
    refine ⟨fun i j hij => ?_, fun i hi => ?_, fun i hi => ?_, fun i => ?_⟩
    · have h := hmono (a := j) (b := i) hij
      dsimp [reflect]
      linarith
    · have h := ha i hi
      dsimp [reflect]
      linarith
    · have h := hb i hi
      dsimp [reflect]
      linarith
    · have h := hz.1 i
      dsimp [reflect]
      linarith

/-- Coordinate reflection swaps the predecessor and successor constraints and reverses the
deletion order. It preserves the unnormalized slice moment after pulling back the observable. -/
theorem sliceMoment_reflect (below above : Set ι) (t : ℝ) (f : (ι → ℝ) → ℝ) :
    sliceMoment (ι := ιᵒᵈ) above below (1 - t) f =
      sliceMoment below above t (fun z => f (reflect z)) := by
  classical
  let g := (orderSlice (ι := ιᵒᵈ) above below (1 - t) 1).indicator f
  let : (volume : Measure (ι → ℝ)).IsNegInvariant := ⟨by
    have hneg := Measure.map_addHaar_smul (volume : Measure (ι → ℝ))
      (r := -1) (by norm_num)
    simpa [Measure.neg] using hneg⟩
  have hpres : MeasurePreserving (reflect : (ι → ℝ) → (ι → ℝ)) volume volume :=
    (volume : Measure (ι → ℝ)).measurePreserving_sub_left (fun _ => 1)
  have hemb : MeasurableEmbedding (reflect : (ι → ℝ) → (ι → ℝ)) :=
    (reflectHomeomorph (ι := ι)).toMeasurableEquiv.measurableEmbedding
  have h := hpres.setIntegral_preimage_emb hemb g (closedBox 1)
  rw [reflect_preimage_closedBox] at h
  unfold sliceMoment
  rw [setIntegral_congr_set cube_ae_eq_closedBox, setIntegral_congr_set cube_ae_eq_closedBox]
  change (∫ y : ι → ℝ in closedBox 1, g y) =
    ∫ z in closedBox 1, (orderSlice below above t 1).indicator (fun w => f (reflect w)) z
  rw [← h]
  refine setIntegral_congr_fun isClosed_Icc.measurableSet fun z hz => ?_
  have heq := reflect_mem_orderSlice below above t z hz
  by_cases hm : z ∈ orderSlice below above t 1
  · exact (Set.indicator_of_mem (heq.2 hm) f).trans
      (Set.indicator_of_mem hm (fun w => f (reflect w))).symm
  · exact (Set.indicator_of_notMem (fun h' => hm (heq.1 h')) f).trans
      (Set.indicator_of_notMem hm (fun w => f (reflect w))).symm

/-- The complementary normalized gap uses the zero-sentinel predecessor maximum
on the dual poset, which equals one minus the successor minimum. -/
def upperGapRatio (below : Set ι) (succ : Finset ι) (t : ℝ) : ℝ :=
  1 - sliceAverage below (↑succ : Set ι) t
    (fun z => predecessorMaximum succ (reflect z)) / (1 - t)

/-- The normalized conditional upper gap is decreasing on positive-mass interior slices. -/
theorem upperGapRatio_antitoneOn (below : Set ι) (succ : Finset ι)
    (hmass : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < sliceMoment below (↑succ : Set ι) t (fun _ => 1)) :
    AntitoneOn (upperGapRatio below succ) (Ioo 0 1) := by
  have hinterior {t : ℝ} (ht : t ∈ Ioo 0 1) : 1 - t ∈ Ioo 0 1 :=
    ⟨sub_pos.mpr ht.2, by linarith [ht.1]⟩
  let ds : Finset ιᵒᵈ := succ
  have hmdual (t : ℝ) (ht : t ∈ Ioo 0 1) :
      0 < sliceMoment (ι := ιᵒᵈ) (↑ds : Set ιᵒᵈ) below t (fun _ => 1) := by
    have heq : 1 - (1 - t) = t := by ring
    have h := hmass _ (hinterior ht)
    rw [← sliceMoment_reflect below (↑succ : Set ι) (1 - t) (fun _ => 1), heq] at h
    exact h
  have hidentify (t : ℝ) :
      lowerGapRatio (ι := ιᵒᵈ) ds below (1 - t) = upperGapRatio below succ t := by
    unfold lowerGapRatio upperGapRatio sliceAverage
    exact congrArg (fun x => 1 - x / (1 - t))
      (congrArg₂ (· / ·) (sliceMoment_reflect below (↑succ : Set ι) t (predecessorMaximum succ))
        (sliceMoment_reflect below (↑succ : Set ι) t (fun _ => 1)))
  intro s hs t ht hst
  rw [← hidentify t, ← hidentify s]
  exact lowerGapRatio_monotoneOn (ι := ιᵒᵈ) ds below hmdual
    (hinterior ht) (hinterior hs) (sub_le_sub_left hst 1)

end
end AiresKahn
