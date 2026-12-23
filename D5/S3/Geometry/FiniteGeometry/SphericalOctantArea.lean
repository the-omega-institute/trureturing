/- GID: D5/S3/Geometry/FiniteGeometry/SphericalOctantArea
   generality: I
   mirror-B: D5/B/S3/Geometry/FiniteGeometry/SphericalOctantArea
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The closed positive octant on the unit two-sphere has area pi over two. -/

module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! The unit octant area from Euclidean volume and radial projection. -/

public section

noncomputable section
open MeasureTheory Set Metric
open scoped Pointwise

namespace SphericalOctantArea

private abbrev E := EuclideanSpace ℝ (Fin 3)
private abbrev Signs := Fin 3 → Bool

private def signsEval (s : Bool) (x : ℝ) : ℝ := if s then x else -x

private def signedIsometry (s : Signs) : E ≃ₗᵢ[ℝ] E :=
  LinearIsometryEquiv.piLpCongrRight 2
    (fun i => if s i then LinearIsometryEquiv.refl ℝ ℝ else LinearIsometryEquiv.neg ℝ)

private theorem signed_apply (s : Signs) (x : E) (i : Fin 3) :
    signedIsometry s x i = signsEval (s i) (x i) := by
  unfold signedIsometry signsEval
  rw [LinearIsometryEquiv.piLpCongrRight_apply, PiLp.toLp_apply]
  cases s i <;> rfl

private def octantBall (s : Signs) : Set E :=
  {x ∈ ball 0 1 | ∀ i, 0 < signsEval (s i) (x i)}

private theorem measurable_octantBall (s : Signs) : MeasurableSet (octantBall s) := by
  have h : octantBall s = ball 0 1 ∩ ⋂ i : Fin 3,
      {x | 0 < signsEval (s i) (x i)} := by ext x; simp [octantBall]
  rw [h]
  refine measurableSet_ball.inter (MeasurableSet.iInter fun i => ?_)
  rw [show {x : E | 0 < signsEval (s i) (x i)} = {x : E | 0 < signedIsometry s x i}
    from Set.ext fun x => by rw [mem_ofPred_eq, mem_ofPred_eq, signed_apply]]
  exact measurableSet_lt measurable_const
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp
      (signedIsometry s).continuous.measurable)

private theorem volume_equal (s : Signs) :
    volume (octantBall s) = volume (octantBall fun _ => true) := by
  have h : (signedIsometry s) ⁻¹' octantBall (fun _ => true) = octantBall s := by
    ext x
    change (signedIsometry s x ∈ ball 0 1 ∧
      ∀ i, 0 < signsEval true (signedIsometry s x i)) ↔
      x ∈ ball 0 1 ∧ ∀ i, 0 < signsEval (s i) (x i)
    simp [mem_ball, dist_zero_right, signed_apply, signsEval]
  rw [← h]
  exact (signedIsometry s).measurePreserving.measure_preimage
    (measurable_octantBall fun _ => true).nullMeasurableSet

private theorem hyperplane_null (i : Fin 3) : volume {x : E | x i = 0} = 0 := by
  have hprod : QuasiMeasurePreserving (Function.eval i) (volume : Measure (Fin 3 → ℝ)) volume := by
    exact Measure.quasiMeasurePreserving_eval (fun _ : Fin 3 => (volume : Measure ℝ)) i
  have h := hprod.comp (PiLp.volume_preserving_ofLp (Fin 3)).quasiMeasurePreserving
  exact h.preimage_null (by simp : volume ({0} : Set ℝ) = 0)

private def boundary : Set E := ⋃ i : Fin 3, {x : E | x i = 0}

private theorem boundary_null : volume boundary = 0 :=
  measure_iUnion_null hyperplane_null

private theorem disjoint_octants :
    Pairwise (Function.onFun Disjoint octantBall) := by
  intro s t hne
  change Disjoint (octantBall s) (octantBall t)
  rw [Set.disjoint_left]
  intro x hs ht
  change x ∈ ball 0 1 ∧ _ at hs ht
  have hex : ∃ i, s i ≠ t i := by
    by_contra hn
    push Not at hn
    exact hne (funext hn)
  obtain ⟨i, hi⟩ := hex
  have hp := hs.2 i
  have hq := ht.2 i
  cases es : s i <;> cases et : t i <;> simp [es, et, signsEval] at hi hp hq <;> linarith

private theorem union_octants : (⋃ s : Signs, octantBall s) = ball 0 1 \ boundary := by
  ext x
  constructor
  · intro hx
    obtain ⟨s, hs⟩ := mem_iUnion.mp hx
    refine ⟨hs.1, ?_⟩
    intro hb
    obtain ⟨i, hi⟩ := mem_iUnion.mp hb
    change x i = 0 at hi
    have h := hs.2 i
    cases hx : s i <;> simp [signsEval, hx, hi] at h
  · intro hx
    let s : Signs := fun i => decide (0 < x i)
    refine mem_iUnion.mpr ⟨s, hx.1, ?_⟩
    intro i
    have hn : x i ≠ 0 := fun h => hx.2 (mem_iUnion.mpr ⟨i, h⟩)
    rcases lt_or_gt_of_ne hn with h | h
    · simp [s, signsEval, h, not_lt.mpr h.le]
    · simp [s, signsEval, h]

private theorem ball_volume : volume (ball (0 : E) 1) = ENNReal.ofReal (4 * Real.pi / 3) := by
  have hdim : Module.finrank ℝ E = 2 * 1 + 1 := by simp [E]
  rw [InnerProductSpace.volume_ball_of_dim_odd hdim]
  norm_num [hdim, Nat.doubleFactorial, mul_comm]

private theorem octant_ball_volume :
    volume (octantBall fun _ => true) = ENNReal.ofReal (Real.pi / 6) := by
  have heq : volume (ball (0 : E) 1) = 8 * volume (octantBall fun _ => true) := by
    rw [← measure_sdiff_null boundary_null, ← union_octants,
      measure_iUnion disjoint_octants measurable_octantBall]
    simp_rw [volume_equal]
    rw [tsum_fintype]
    simp [Fintype.card_bool]
  rw [ball_volume] at heq
  apply (ENNReal.mul_right_inj (by norm_num : (8 : ENNReal) ≠ 0) (by simp)).mp
  have h8 : (8 : ENNReal) = ENNReal.ofReal 8 := by norm_num
  rw [← heq, h8, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- The closed positive octant of the unit sphere in three dimensions. -/
@[expose] def positiveOctant : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  {x | ∀ i : Fin 3, 0 ≤ (x : EuclideanSpace ℝ (Fin 3)) i}

private theorem measurable_positiveOctant : MeasurableSet positiveOctant := by
  have eq : positiveOctant = ⋂ i : Fin 3, {x : sphere (0 : E) 1 | 0 ≤ (x : E) i} :=
    Set.ext fun x => by simp [positiveOctant]
  rw [eq]
  exact MeasurableSet.iInter fun i => measurableSet_le measurable_const
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp measurable_subtype_coe)

private def octantCone : Set E :=
  Ioo (0 : ℝ) 1 • ((↑) '' positiveOctant)

private theorem cone_sub_ball : octantCone ⊆ ball 0 1 := by
  intro x hx
  have hx' : x ∈ Ioo (0 : ℝ) 1 • sphere (0 : E) 1 :=
    smul_subset_smul (subset_refl _) (image_subset_iff.mpr fun y _ => y.property) hx
  rw [Ioo_smul_sphere_zero (le_refl 0) zero_lt_one, mul_one] at hx'
  exact hx'.1

private theorem positive_of_cone {x : E} (hx : x ∈ octantCone) :
    ∀ i : Fin 3, 0 ≤ x i := by
  rcases hx with ⟨a, ha, y, ⟨v, hv, rfl⟩, rfl⟩
  exact fun i => mul_nonneg ha.1.le (hv i)

private theorem octantBall_sub_cone : octantBall (fun _ => true) ⊆ octantCone := by
  intro x hx
  have hxball := hx.1
  have not_zero : x ≠ 0 := by
    intro e
    have h := hx.2 (0 : Fin 3)
    simp [signsEval, e] at h
  have hrad : x ∈ Ioo (0 : ℝ) 1 • sphere (0 : E) 1 := by
    rw [Ioo_smul_sphere_zero (le_refl 0) zero_lt_one, mul_one, zero_mul, closedBall_zero]
    exact ⟨hxball, not_zero⟩
  obtain ⟨a, ha, y, hy, he⟩ := hrad
  have positive (i : Fin 3) : 0 ≤ y i := by
    have h := hx.2 i
    rw [← he] at h
    change 0 < a * y i at h
    exact ((mul_pos_iff_of_pos_left ha.1).mp h).le
  exact ⟨a, ha, y, ⟨⟨y, hy⟩, positive, rfl⟩, he⟩

private theorem cone_volume : volume octantCone = volume (octantBall fun _ => true) := by
  apply measure_congr
  rw [ae_eq_set]
  refine ⟨measure_mono_null ?_ boundary_null, measure_mono_null ?_ boundary_null⟩
  · intro x hx
    by_contra hn
    apply hx.2
    refine ⟨cone_sub_ball hx.1, fun i => ?_⟩
    change 0 < x i
    exact lt_of_le_of_ne (positive_of_cone hx.1 i)
      (fun h => hn (mem_iUnion.mpr ⟨i, h.symm⟩))
  · intro x hx
    exact (hx.2 (octantBall_sub_cone hx.1)).elim

/-- The spherical area of the positive unit octant is π/2. -/
theorem positiveOctant_area :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere positiveOctant =
      ENNReal.ofReal (Real.pi / 2) := by
  rw [Measure.toSphere_apply' _ measurable_positiveOctant]
  change ((Module.finrank ℝ E : ℕ) : ENNReal) * volume octantCone =
    ENNReal.ofReal (Real.pi / 2)
  rw [cone_volume, octant_ball_volume, show Module.finrank ℝ E = 3 by simp [E]]
  rw [← ENNReal.ofReal_natCast 3, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  push_cast
  ring

end SphericalOctantArea
