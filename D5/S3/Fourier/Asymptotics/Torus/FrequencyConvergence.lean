/- GID: D5/S3/Fourier/Asymptotics/Torus/FrequencyConvergence
   generality: G
   mirror-B: none(waiver:evidence-not-specified-by-formal-manifest)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Weak convergence of finite torus sampling laws and their eighth-circle labels. -/

import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.UniformSpace.Equicontinuity

/-!
The classical Fourier criterion is used here for the phase-label limits.

Weak convergence to normalized Haar is equivalent to vanishing integrals of
all nonconstant Fourier characters. The half-open eighth-circle arcs have null
boundary. This gives joint, marginal and repeated-label limits for real phase
laws whose torus projections satisfy that condition. The prime-clock
application also requires its spectral estimates.

[Pinned manuscript](https://github.com/the-omega-institute/trureturing-books/blob/8d58c18025a3d00244cc01287ca124d46f75f2d6/books/omega-unification/en/appendix-g-octant-path-clock-readouts.md#L324-L339).
[Phase-calibration proof](https://github.com/the-omega-institute/trureturing-books/issues/6142#issuecomment-7437976266).
-/

open Filter MeasureTheory Set TopologicalSpace Topology UnitAddTorus
open scoped Topology ENNReal

noncomputable section

namespace D5.S3.Fourier.Asymptotics.Torus.FrequencyConvergence

section UniformTorus

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure (AddCircle.haarAddCircle (T := (1 : ℝ))))

def uniformTorus (d : Type*) [Fintype d] : ProbabilityMeasure (UnitAddTorus d) :=
  ⟨volume, inferInstance⟩

private def expectation {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : ProbabilityMeasure X) : C(X, ℂ) →L[ℂ] ℂ :=
  (L1.integralCLM' ℂ).comp (ContinuousMap.toLp 1 (μ : Measure X) ℂ)

private theorem expectation_eq_integral {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : ProbabilityMeasure X) (F : C(X, ℂ)) :
    expectation μ F = ∫ z, F z ∂(μ : Measure X) := by
  change L1.integralCLM' ℂ (ContinuousMap.toLp 1 (μ : Measure X) ℂ F) = _
  rw [← L1.integral_eq' ℂ, L1.integral_eq_integral]
  exact integral_congr_ae (ContinuousMap.coeFn_toLp (μ : Measure X) F)

private theorem expectation_norm_le {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : ProbabilityMeasure X) (F : C(X, ℂ)) :
    ‖expectation μ F‖ ≤ ‖F‖ := by
  rw [expectation_eq_integral]
  simpa only [probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := (μ : Measure X))
      (Eventually.of_forall F.norm_coe_le_norm)

private theorem mFourier_integral_eq_zero {d : Type*} [Fintype d] {k : d → ℤ} (hk : k ≠ 0) :
    (∫ z, mFourier k z ∂(volume : Measure (UnitAddTorus d))) = 0 := by
  have h := (orthonormal_iff_ite.mp orthonormal_mFourier) (0 : d → ℤ) k
  simpa only [ContinuousMap.inner_toLp, ← mFourier_neg, neg_zero, mFourier_zero,
    ContinuousMap.one_apply, map_one, mul_one, ite_eq_right (Ne.symm hk)] using h

private theorem tendsto_of_fourier {d ι : Type*} [Fintype d] {l : Filter ι}
    (μ : ι → ProbabilityMeasure (UnitAddTorus d))
    (hmodes : ∀ k : d → ℤ, k ≠ 0 →
      Tendsto (fun j => ∫ z, mFourier k z ∂(μ j : Measure (UnitAddTorus d))) l (𝓝 0)) :
    Tendsto μ l (𝓝 (uniformTorus d)) := by
  classical
  let J := expectation (uniformTorus d)
  let A (j : ι) := expectation (μ j)
  let S : Submodule ℂ C(UnitAddTorus d, ℂ) :=
    { carrier := {F | Tendsto (fun j => A j F) l (𝓝 (J F))}
      zero_mem' := by
        change Tendsto (fun j => A j 0) l (𝓝 (J 0))
        simpa only [map_zero] using (tendsto_const_nhds (x := (0 : ℂ)))
      add_mem' := by
        intro F G hF hG
        simpa only [Set.mem_ofPred_eq, map_add] using hF.add hG
      smul_mem' := by
        intro c F hF
        simpa only [Set.mem_ofPred_eq, map_smul] using hF.const_smul c }
  have hequi : Equicontinuous (fun j : ι => (A j : C(UnitAddTorus d, ℂ) → ℂ)) := by
    apply (LipschitzWith.uniformEquicontinuous _ 1 _).equicontinuous
    intro j
    apply LipschitzWith.of_dist_le_mul
    intro F G
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm, ← map_sub] using
      expectation_norm_le (μ j) (F - G)
  have hclosed : IsClosed (S : Set C(UnitAddTorus d, ℂ)) :=
    hequi.isClosed_setOfPred_tendsto J.continuous
  have hin : ∀ k : d → ℤ, mFourier k ∈ S := by
    intro k
    change Tendsto (fun j => A j (mFourier k)) l (𝓝 (J (mFourier k)))
    simp only [A, J, expectation_eq_integral]
    by_cases hk : k = 0
    · subst k
      simp only [mFourier_zero, ContinuousMap.one_apply, integral_const, probReal_univ, one_smul]
      exact tendsto_const_nhds
    · change Tendsto (fun j => ∫ z, mFourier k z ∂(μ j : Measure (UnitAddTorus d))) l
        (𝓝 (∫ z, mFourier k z ∂(volume : Measure (UnitAddTorus d))))
      rw [mFourier_integral_eq_zero hk]
      exact hmodes k hk
  have hspan : Submodule.span ℂ (range (mFourier (d := d))) ≤ S :=
    Submodule.span_le.mpr (by rintro _ ⟨k,rfl⟩; exact hin k)
  have htop : (⊤ : Submodule ℂ C(UnitAddTorus d, ℂ)) ≤ S := by
    rw [← span_mFourier_closure_eq_top]
    exact Submodule.topologicalClosure_minimal _ hspan hclosed
  apply (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mpr
  intro g
  have h := htop (Submodule.mem_top : g.toContinuousMap ∈ (⊤ : Submodule ℂ C(UnitAddTorus d, ℂ)))
  change Tendsto (fun j => A j g.toContinuousMap) l (𝓝 (J g.toContinuousMap)) at h
  simpa only [A, J, expectation_eq_integral, BoundedContinuousFunction.coe_toContinuousMap] using h


/-- For probability laws on the compact torus, convergence to normalized
Haar is equivalent to vanishing limits for every nonconstant Fourier mode. -/
theorem tendsto_iff_fourier {d ι : Type*} [Fintype d] {l : Filter ι}
    (μ : ι → ProbabilityMeasure (UnitAddTorus d)) :
    Tendsto μ l (𝓝 (uniformTorus d)) ↔
      ∀ k : d → ℤ, k ≠ 0 →
        Tendsto (fun j => ∫ z, mFourier k z ∂(μ j : Measure (UnitAddTorus d))) l (𝓝 0) := by
  refine ⟨?_, tendsto_of_fourier μ⟩
  intro hμ k hk
  let character := BoundedContinuousFunction.mkOfCompact (mFourier k)
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hμ character
  change Tendsto (fun j => ∫ z, mFourier k z ∂(μ j : Measure (UnitAddTorus d))) l
    (𝓝 (∫ z, mFourier k z ∂(volume : Measure (UnitAddTorus d)))) at h
  rwa [mFourier_integral_eq_zero hk] at h

end UniformTorus

private abbrev q (x : ℝ) : UnitAddCircle := (x : UnitAddCircle)

private def arcStart (b : Fin 8) : ℝ := (b.val : ℝ) / 8

def eighthArc (b : Fin 8) : Set UnitAddCircle :=
  q '' Ico (arcStart b) (arcStart b + 1/8)

private theorem openMap_q : IsOpenMap q := by
  exact QuotientAddGroup.isOpenMap_coe

private theorem eighthArc_measurable (b : Fin 8) : MeasurableSet (eighthArc b) := by
  unfold eighthArc
  rw [show Ico (arcStart b) (arcStart b + 1/8) =
      Ioo (arcStart b) (arcStart b + 1/8) ∪ {arcStart b} by
    ext x
    simp only [mem_Ico, mem_union, mem_Ioo, mem_singleton_iff]
    constructor
    · rintro ⟨hl,hu⟩
      exact hl.eq_or_lt.elim (fun h => Or.inr h.symm) (fun h => Or.inl ⟨h,hu⟩)
    · rintro (⟨hl,hu⟩ | rfl)
      · exact ⟨hl.le,hu⟩
      · exact ⟨le_rfl,by linarith⟩, image_union, image_singleton]
  exact (openMap_q _ isOpen_Ioo).measurableSet.union (measurableSet_singleton _)

private theorem frontier_eighthArc (b : Fin 8) :
    frontier (eighthArc b) ⊆ {q (arcStart b), q (arcStart b+1/8)} := by
  let u := arcStart b
  let v := u+1/8
  have hcl : closure (eighthArc b) ⊆ q '' Icc u v :=
    closure_minimal (image_mono Ico_subset_Icc_self)
      (isCompact_Icc.image (AddCircle.continuous_mk' (1 : ℝ))).isClosed
  have hin : q '' Ioo u v ⊆ interior (eighthArc b) :=
    interior_maximal (image_mono Ioo_subset_Ico_self) (openMap_q _ isOpen_Ioo)
  intro x hx
  obtain ⟨y,hy,rfl⟩ := hcl hx.1
  have hnot : y ∉ Ioo u v := fun h => hx.2 (hin ⟨y,h,rfl⟩)
  have he : y = u ∨ y = v := by
    rcases hy.1.eq_or_lt with h | h
    · exact Or.inl h.symm
    · exact Or.inr (hy.2.antisymm (le_of_not_gt fun h' => hnot ⟨h,h'⟩))
  rcases he with rfl | rfl <;> simp [u,v]

private abbrev circleProbability : Measure UnitAddCircle := AddCircle.haarAddCircle

private theorem volume_eq_circleProbability :
    (volume : Measure (AddCircle (1 : ℝ))) = circleProbability := by
  rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]

private theorem haar_point (x : ℝ) : circleProbability {q x} = 0 := by
  let a := x - 1/2
  have hx : x ∈ Ioc a (a+1) := ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩
  have hre : q ⁻¹' {q x} ∩ Ioc a (a+1) = {x} := by
    ext t
    constructor
    · rintro ⟨ht,ht'⟩
      exact (AddCircle.coe_eq_coe_iff_of_mem_Ioc ht' hx).mp ht
    · rintro rfl
      exact ⟨rfl, hx⟩
  rw [← volume_eq_circleProbability,
    AddCircle.add_projection_respects_measure 1 a (measurableSet_singleton (q x)), hre]
  exact measure_singleton x

private theorem haar_frontier_eighthArc (b : Fin 8) : circleProbability (frontier (eighthArc b)) = 0 :=
  measure_mono_null (frontier_eighthArc b)
    (measure_union_null (haar_point _) (haar_point _))

private theorem haar_eighthArc (b : Fin 8) : circleProbability (eighthArc b) = 1/8 := by
  let u := arcStart b
  let v := u+1/8
  let a := u-1/16
  have hs : Ico u v ⊆ Ioc a (a+1) := by
    intro t ht
    exact ⟨by dsimp [a]; linarith [ht.1], by dsimp [a,v] at *; linarith [ht.2]⟩
  have hre : q ⁻¹' eighthArc b ∩ Ioc a (a+1) = Ico u v := by
    ext t
    constructor
    · rintro ⟨⟨z,hz,he⟩,ht⟩
      have hz' : z = t := (AddCircle.coe_eq_coe_iff_of_mem_Ioc (hs hz) ht).mp he
      rwa [← hz']
    · intro ht
      exact ⟨⟨t,ht,rfl⟩, hs ht⟩
  rw [← volume_eq_circleProbability, AddCircle.add_projection_respects_measure 1 a (eighthArc_measurable b), hre,
    Real.volume_Ico]
  norm_num [v, ENNReal.ofReal_div_of_pos]

def pairedArc (b c : Fin 8) : Set (UnitAddTorus (Fin 2)) :=
  (fun z => z 0) ⁻¹' eighthArc b ∩ (fun z => z 1) ⁻¹' eighthArc c

theorem uniformTorus_pairedArc (b c : Fin 8) :
    ((uniformTorus (Fin 2) : Measure (UnitAddTorus (Fin 2))) (pairedArc b c)) = 1/64 := by
  have hs : pairedArc b c = univ.pi ![eighthArc b,eighthArc c] := by
    ext z
    simp [pairedArc, Fin.forall_fin_two]
  change (Measure.pi fun _ : Fin 2 => circleProbability) (pairedArc b c) = 1/64
  rw [hs, Measure.pi_pi, Fin.prod_univ_two]
  simp [haar_eighthArc]
  have hc8 : ENNReal.ofReal (1/8) = (8 : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num [one_div]
  have hc64 : ENNReal.ofReal (1/64) = (64 : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num [one_div]
  rw [← hc8, ← hc64, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

private theorem uniformTorus_frontier_pairedArc (b c : Fin 8) :
    ((uniformTorus (Fin 2) : Measure (UnitAddTorus (Fin 2))) (frontier (pairedArc b c))) = 0 := by
  let μ := Measure.pi fun _ : Fin 2 => circleProbability
  change μ (frontier (pairedArc b c)) = 0
  have he (i : Fin 2) (n : Fin 8) : μ ((fun z => z i) ⁻¹' frontier (eighthArc n)) = 0 := by
    have hm := measurePreserving_eval (fun _ : Fin 2 => circleProbability) i
    rw [hm.measure_preimage (isClosed_frontier.measurableSet).nullMeasurableSet, haar_frontier_eighthArc]
  apply measure_mono_null _ (measure_union_null (he 0 b) (he 1 c))
  exact (frontier_inter_subset _ _).trans (union_subset_union
    (inter_subset_left.trans ((continuous_apply 0).frontier_preimage_subset _))
    (inter_subset_right.trans ((continuous_apply 1).frontier_preimage_subset _)))

theorem tendsto_pairedArc {ι : Type*} {l : Filter ι}
    {μ : ι → ProbabilityMeasure (UnitAddTorus (Fin 2))}
    (h : Tendsto μ l (𝓝 (uniformTorus (Fin 2)))) (b c : Fin 8) :
    Tendsto (fun j => (μ j : Measure (UnitAddTorus (Fin 2))) (pairedArc b c)) l (𝓝 (1/64)) := by
  have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h
    (uniformTorus_frontier_pairedArc b c)
  rwa [uniformTorus_pairedArc] at h


/-- Quotient arcs and the manuscript's integer bin label agree, including endpoints. -/
theorem eighthArc_iff_floor {x : ℝ} {b : Fin 8} :
    (x : UnitAddCircle) ∈ eighthArc b ↔ ⌊8 * Int.fract x⌋ = (b.val : ℤ) := by
  have hb : (b.val : ℝ) < 8 := by exact_mod_cast b.isLt
  have hble : (b.val : ℝ) + 1 ≤ 8 := by exact_mod_cast b.isLt
  have hb0 : 0 ≤ (b.val : ℝ) := by positivity
  have hbin : Ico (arcStart b) (arcStart b + 1/8) ⊆ Ico (0 : ℝ) (0+1) := by
    intro y hy
    exact ⟨by dsimp [arcStart] at *; linarith [hy.1],
      by dsimp [arcStart] at *; linarith [hy.2]⟩
  have hx : Int.fract x ∈ Ico (0 : ℝ) (0+1) := by
    simpa only [zero_add] using ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
  have hchart : (x : UnitAddCircle) ∈ eighthArc b ↔
      Int.fract x ∈ Ico (arcStart b) (arcStart b + 1/8) := by
    constructor
    · rintro ⟨y,hy,hq⟩
      have ht : y = Int.fract x := (AddCircle.coe_eq_coe_iff_of_mem_Ico (hbin hy) hx).mp
        (hq.trans (AddCircle.coe_fract x).symm)
      rwa [← ht]
    · intro hy
      exact ⟨Int.fract x,hy,AddCircle.coe_fract x⟩
  rw [hchart, Int.floor_eq_iff]
  norm_num only [mem_Ico, arcStart, Int.cast_natCast]
  constructor <;> rintro ⟨hl,hu⟩ <;> constructor <;> linarith

/-- Normalized Haar probability on the circle. -/
def uniformCircle : ProbabilityMeasure UnitAddCircle :=
  ⟨circleProbability, inferInstance⟩

/-- First-coordinate bin frequencies follow from convergence of the first-coordinate law. -/
theorem tendsto_firstArc {ι : Type*} {l : Filter ι}
    {μ : ι → ProbabilityMeasure (UnitAddTorus (Fin 2))}
    (h : Tendsto (fun j => (μ j).map (fun z => z (0 : Fin 2))) l (𝓝 uniformCircle))
    (b : Fin 8) :
    Tendsto (fun j => (μ j : Measure (UnitAddTorus (Fin 2))) ((fun z => z 0) ⁻¹' eighthArc b))
      l (𝓝 (1/8)) := by
  have ht := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h
    (haar_frontier_eighthArc b)
  change Tendsto (fun j => ((μ j).map (fun z => z (0 : Fin 2))).toMeasure (eighthArc b))
    l (𝓝 (circleProbability (eighthArc b))) at ht
  rw [haar_eighthArc] at ht
  exact ht.congr (fun j => (μ j).map_apply'
    (continuous_apply (0 : Fin 2)).measurable.aemeasurable (eighthArc_measurable b))

/-- Project each real phase modulo one. -/
def phaseProjection (x : Fin 2 → ℝ) : UnitAddTorus (Fin 2) :=
  fun i => (x i : UnitAddCircle)

private theorem continuous_phaseProjection : Continuous phaseProjection :=
  continuous_pi (fun i => (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_apply i))

/-- Vanishing modes give the joint law for the two floor labels and the diagonal
law obtained by reading the first label twice. -/
theorem tendsto_floor_label_laws {ι : Type*} {l : Filter ι}
    (ν : ι → ProbabilityMeasure (Fin 2 → ℝ))
    (hmodes : ∀ k : Fin 2 → ℤ, k ≠ 0 →
      Tendsto (fun j => ∫ z, mFourier k z ∂((ν j).map phaseProjection).toMeasure) l (𝓝 0))
    (b c : Fin 8) :
    Tendsto (fun j => (ν j : Measure (Fin 2 → ℝ))
      {x | ⌊8 * Int.fract (x 0)⌋ = (b.val : ℤ) ∧ ⌊8 * Int.fract (x 1)⌋ = (c.val : ℤ)})
      l (𝓝 (1/64)) ∧
    Tendsto (fun j => (ν j : Measure (Fin 2 → ℝ))
      {x | ⌊8 * Int.fract (x 0)⌋ = (b.val : ℤ) ∧ ⌊8 * Int.fract (x 0)⌋ = (c.val : ℤ)})
      l (𝓝 (if b = c then 1/8 else 0)) := by
  let μ (j : ι) := (ν j).map phaseProjection
  have hμ := (tendsto_iff_fourier μ).mpr hmodes
  have eval_measurable (i : Fin 2) : Measurable (fun z : UnitAddTorus (Fin 2) => z i) :=
    (continuous_apply i).measurable
  have pair_measurable : MeasurableSet (pairedArc b c) :=
    ((eval_measurable 0) (eighthArc_measurable b)).inter
      ((eval_measurable 1) (eighthArc_measurable c))
  constructor
  · refine (tendsto_pairedArc hμ b c).congr fun j => ?_
    have hpre : phaseProjection ⁻¹' (pairedArc b c) =
        {x | ⌊8 * Int.fract (x 0)⌋ = (b.val : ℤ) ∧
          ⌊8 * Int.fract (x 1)⌋ = (c.val : ℤ)} := by
      ext x
      simp only [pairedArc, mem_preimage, mem_inter_iff, phaseProjection,
        eighthArc_iff_floor, mem_ofPred_eq]
    exact ((ν j).map_apply' continuous_phaseProjection.measurable.aemeasurable
      pair_measurable).trans (congrArg (ν j : Measure (Fin 2 → ℝ)) hpre)
  · by_cases hbc : b = c
    · subst c
      simp only [and_self]
      have hmarg := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
        μ (uniformTorus (Fin 2)) hμ (continuous_apply (0 : Fin 2))
      have hHaar : (uniformTorus (Fin 2)).map (fun z => z (0 : Fin 2)) = uniformCircle := by
        apply Subtype.ext
        exact (measurePreserving_eval (fun _ : Fin 2 => circleProbability) 0).map_eq
      rw [hHaar] at hmarg
      refine (tendsto_firstArc hmarg b).congr fun j => ?_
      have hpre : phaseProjection ⁻¹' ((fun z => z 0) ⁻¹' eighthArc b) =
          {x | ⌊8 * Int.fract (x 0)⌋ = (b.val : ℤ)} := by
        ext x
        simp only [mem_preimage, phaseProjection, eighthArc_iff_floor, mem_ofPred_eq]
      exact ((ν j).map_apply' continuous_phaseProjection.measurable.aemeasurable
        ((eval_measurable 0) (eighthArc_measurable b))).trans
        (congrArg (ν j : Measure (Fin 2 → ℝ)) hpre)
    · rw [ite_eq_right hbc]
      have hempty : {x : Fin 2 → ℝ |
          ⌊8 * Int.fract (x 0)⌋ = (b.val : ℤ) ∧ ⌊8 * Int.fract (x 0)⌋ = (c.val : ℤ)} = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        rintro x ⟨hb, hc⟩
        exact hbc (Fin.ext (by exact_mod_cast hb.symm.trans hc))
      simp only [hempty, measure_empty]
      exact tendsto_const_nhds

end D5.S3.Fourier.Asymptotics.Torus.FrequencyConvergence
