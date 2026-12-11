/- GID: D5/S3/Quantum/Dynamics/PathUniformMixing/CartesianPositiveTime
   generality: G
   mirror-B: D5/B/S3/Quantum/Dynamics/PathUniformMixing/CartesianPositiveTime
   mirror-E: none(waiver:symbolic-path-mixing)
   anchors: []
   utility: none
   digest: Product barycenters give exact finite laws on a common positive-time orbit. -/

import D5.S3.Quantum.Dynamics.PathUniformMixing.PositiveOrbitTransfer
import D5.S3.Quantum.Dynamics.PathUniformMixing.PositiveTimeConvexity
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Full-support marginals and transfer of their product barycenter to a dense common orbit. -/

open Set MeasureTheory
open scoped BigOperators ENNReal

namespace D5.S3.Quantum.Dynamics.PathUniformMixing.CartesianPhaseOrbit

open PositiveOrbitTransfer (zero_mem_intrinsicInterior_of_integral_eq_zero)
open PositiveTimeConvexity (intrinsicInterior_closure_convex_eq)

/-- A finite law for a stretched target can be mixed with a full-support zero-mean law. -/
theorem exists_full_support_of_stretched_finite_law
    {X A J : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [MeasurableSingletonClass X]
    [Fintype A] [Fintype J] {μ : Measure X} [IsProbabilityMeasure μ] [Measure.IsOpenPosMeasure μ]
    {f : X → J → ℝ} (hf : Continuous f) (hhaar : (∫ x, f x ∂μ) = 0)
    (z : A → X) (w : A → ℝ) (hw : ∀ a, 0 ≤ w a) (hmass : ∑ a, w a = 1)
    (l : ℝ) (hl : 1 < l) (u : J → ℝ) (hmean : (∑ a, w a • f (z a)) = l • u) :
    ∃ ν : Measure X, IsProbabilityMeasure ν ∧ Measure.IsOpenPosMeasure ν ∧ (∫ x, f x ∂ν) = u := by
  classical
  let η : Measure X := Measure.sum fun a => ENNReal.ofReal (w a) • Measure.dirac (z a)
  have hηmass : η univ = 1 := by
    rw [show η = Measure.sum (fun a => ENNReal.ofReal (w a) • Measure.dirac (z a)) from rfl,
      Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => hw a), hmass, ENNReal.ofReal_one]
  let : IsProbabilityMeasure η := ⟨hηmass⟩
  have hηmean : (∫ x, f x ∂η) = l • u := by
    rw [show η = Measure.sum (fun a => ENNReal.ofReal (w a) • Measure.dirac (z a)) from rfl,
      integral_sum_dirac_eq_tsum (fun _ => ENNReal.ofReal_ne_top) (Summable.of_finite),
      tsum_fintype]
    simpa only [ENNReal.toReal_ofReal (hw _)] using hmean
  have hlpos : 0 < l := by linarith
  let t : ℝ := l⁻¹
  have ht : 0 < t := inv_pos.mpr hlpos
  have ht' : t < 1 := inv_lt_one_of_one_lt₀ hl
  let ν := ENNReal.ofReal (1 - t) • μ + ENNReal.ofReal t • η
  refine ⟨ν, ?_, ?_, ?_⟩
  · constructor
    change ((ENNReal.ofReal (1 - t) • μ + ENNReal.ofReal t • η) univ : ℝ≥0∞) = 1
    simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr ht'.le) ht.le, sub_add_cancel, ENNReal.ofReal_one]
  · let : Measure.IsOpenPosMeasure (ENNReal.ofReal (1 - t) • μ) :=
      Measure.isOpenPosMeasure_smul μ (ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr ht')))
    have hle : ENNReal.ofReal (1 - t) • μ ≤ ν := by
      refine Measure.le_iff.mpr fun s _ => ?_
      rw [show ν = ENNReal.ofReal (1 - t) • μ + ENNReal.ofReal t • η from rfl, Measure.add_apply]
      exact le_self_add
    exact hle.isOpenPosMeasure
  · have hμ := hf.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace f)
    have hη := hf.integrable_of_hasCompactSupport (μ := η) (HasCompactSupport.of_compactSpace f)
    change (∫ x, f x ∂(ENNReal.ofReal (1 - t) • μ + ENNReal.ofReal t • η)) = u
    rw [integral_add_measure (hμ.smul_measure ENNReal.ofReal_ne_top)
      (hη.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
      hhaar, hηmean, smul_zero, zero_add, ENNReal.toReal_ofReal ht.le, smul_smul]
    simp [t, hlpos.ne']

/-- Marginal coordinates and every cross product of one coordinate from each factor. -/
def coordinates {X Y I J : Type*} (f : X → I → ℝ) (g : Y → J → ℝ) (z : X × Y) :
    I ⊕ (J ⊕ (I × J)) → ℝ
  | .inl i => f z.1 i
  | .inr (.inl j) => g z.2 j
  | .inr (.inr (i, j)) => f z.1 i * g z.2 j

private theorem product_barycenter_in_positive_time_hull
    {X Y I J : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace X] [BorelSpace Y] [BorelSpace (X × Y)] [Fintype I] [Fintype J]
    {μ : Measure X} {ν : Measure Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [Measure.IsOpenPosMeasure μ] [Measure.IsOpenPosMeasure ν]
    {o : ℝ → X × Y} (ho : closure (o '' Ioi 0) = univ)
    {f : X → I → ℝ} {g : Y → J → ℝ} (hf : Continuous f) (hg : Continuous g) :
    coordinates (fun _ : Unit => ∫ x, f x ∂μ) (fun _ : Unit => ∫ y, g y ∂ν) ((), ()) ∈
      convexHull ℝ ((coordinates f g ∘ o) '' Ioi 0) := by
  let K := I ⊕ (J ⊕ (I × J))
  let m := coordinates f g
  let u := coordinates (fun _ : Unit => ∫ x, f x ∂μ) (fun _ : Unit => ∫ y, g y ∂ν) ((), ())
  have hm : Continuous m := by
    apply continuous_pi
    rintro (i | j | ⟨i, j⟩)
    · exact ((continuous_apply i).comp hf).comp continuous_fst
    · exact ((continuous_apply j).comp hg).comp continuous_snd
    · exact (((continuous_apply i).comp hf).comp continuous_fst).mul
        (((continuous_apply j).comp hg).comp continuous_snd)
  have hmi : Integrable m (μ.prod ν) :=
    hm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfi := hf.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace f)
  have hgi := hg.integrable_of_hasCompactSupport (μ := ν) (HasCompactSupport.of_compactSpace g)
  have hfcoord (i : I) : (∫ x, f x i ∂μ) = (∫ x, f x ∂μ) i :=
    (ContinuousLinearMap.proj i : (I → ℝ) →L[ℝ] ℝ).integral_comp_comm hfi
  have hgcoord (j : J) : (∫ y, g y j ∂ν) = (∫ y, g y ∂ν) j :=
    (ContinuousLinearMap.proj j : (J → ℝ) →L[ℝ] ℝ).integral_comp_comm hgi
  have hmean : (∫ z, m z ∂μ.prod ν) = u := by
    funext k
    let read (k : K) : (K → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj k
    change read k (∫ z, m z ∂μ.prod ν) = read k u
    rw [← (read k).integral_comp_comm hmi]
    rcases k with i | j | ⟨i, j⟩
    · change (∫ z, f z.1 i ∂μ.prod ν) = (∫ x, f x ∂μ) i
      rw [← hfcoord i]
      simpa using integral_prod_mul (μ := μ) (ν := ν) (fun x => f x i) (fun _ : Y => (1 : ℝ))
    · change (∫ z, g z.2 j ∂μ.prod ν) = (∫ y, g y ∂ν) j
      rw [← hgcoord j]
      simpa using integral_prod_mul (μ := μ) (ν := ν) (fun _ : X => (1 : ℝ)) (fun y => g y j)
    · change (∫ z, f z.1 i * g z.2 j ∂μ.prod ν) =
        (∫ x, f x ∂μ) i * (∫ y, g y ∂ν) j
      rw [← hfcoord i, ← hgcoord j]
      exact integral_prod_mul (fun x => f x i) (fun y => g y j)
  let center (z : X × Y) := m z - u
  have hc : Continuous center := hm.sub continuous_const
  have hci : Integrable center (μ.prod ν) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hzero : (∫ z, center z ∂μ.prod ν) = 0 := by
    rw [show center = fun z => m z - u from rfl, integral_sub hmi (integrable_const u),
      integral_const, probReal_univ, one_smul, hmean, sub_self]
  have hinner := zero_mem_intrinsicInterior_of_integral_eq_zero hc hci hzero
  have hdense : closure ((center ∘ o) '' Ioi 0) = closure (range center) := by
    have himage : (center ∘ o) '' Ioi 0 = center '' (o '' Ioi 0) :=
      (image_image (f := o) (g := center) (s := Ioi 0)).symm
    rw [himage, ← closure_image_closure hc, ho, image_univ]
  rw [← closedConvexHull_closure_eq_closedConvexHull (s := range center), ← hdense,
    closedConvexHull_closure_eq_closedConvexHull, closedConvexHull_eq_closure_convexHull,
    intrinsicInterior_closure_convex_eq (convex_convexHull _ _)] at hinner
  have hmem := intrinsicInterior_subset hinner
  let translate : (K → ℝ) ≃ᵃ[ℝ] (K → ℝ) := AffineEquiv.constVAdd ℝ (K → ℝ) u
  have htranslated : translate 0 ∈ translate '' convexHull ℝ ((center ∘ o) '' Ioi 0) :=
    mem_image_of_mem _ hmem
  change translate 0 ∈ translate.toAffineMap '' convexHull ℝ ((center ∘ o) '' Ioi 0) at htranslated
  rw [translate.toAffineMap.image_convexHull, image_image] at htranslated
  have hmaps : translate.toAffineMap ∘ (center ∘ o) = m ∘ o := by
    funext t
    change u + (m (o t) - u) = m (o t)
    abel
  change translate 0 ∈ convexHull ℝ ((translate.toAffineMap ∘ (center ∘ o)) '' Ioi 0) at htranslated
  rw [hmaps] at htranslated
  simpa [translate] using htranslated

/-- A dense positive-time orbit realizes the product-law barycenter exactly.
The support bound counts the two marginal families and all cross products. -/
theorem product_barycenter_positive_time_law
    {X Y I J : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace X] [BorelSpace Y] [BorelSpace (X × Y)] [Fintype I] [Fintype J]
    {μ : Measure X} {ν : Measure Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [Measure.IsOpenPosMeasure μ] [Measure.IsOpenPosMeasure ν]
    {o : ℝ → X × Y} (ho : closure (o '' Ioi 0) = univ)
    {f : X → I → ℝ} {g : Y → J → ℝ} (hf : Continuous f) (hg : Continuous g) :
    ∃ (k : ℕ) (t w : Fin k → ℝ),
      1 ≤ k ∧ k ≤ (Fintype.card I + 1) * (Fintype.card J + 1) ∧
      Function.Injective t ∧ (∀ a, 0 < t a) ∧ (∀ a, 0 < w a) ∧ (∑ a, w a) = 1 ∧
      (∑ a, w a • coordinates f g (o (t a))) =
        coordinates (fun _ : Unit => ∫ x, f x ∂μ) (fun _ : Unit => ∫ y, g y ∂ν) ((), ()) := by
  classical
  let K := I ⊕ (J ⊕ (I × J))
  let timeMoment := coordinates f g ∘ o
  have hu := product_barycenter_in_positive_time_hull (μ := μ) (ν := ν) ho hf hg
  obtain ⟨A, hA, z, w, hz, hind, hw, hmass, hsum⟩ := eq_pos_convex_span_of_mem_convexHull hu
  let : Fintype A := hA
  have hpos : 1 ≤ Fintype.card A := by
    by_contra! h
    have : IsEmpty A := Fintype.card_eq_zero_iff.mp (by omega)
    simp at hmass
  have hdim : Fintype.card A ≤ Fintype.card K + 1 := by
    have h := hind.card_le_finrank_succ.trans
      (Nat.add_le_add_right (Submodule.finrank_le (vectorSpan ℝ (range z))) 1)
    simpa [K, Module.finrank_pi] using h
  have hcard : Fintype.card K + 1 = (Fintype.card I + 1) * (Fintype.card J + 1) := by
    simp only [K, Fintype.card_sum, Fintype.card_prod]
    ring
  have htime (a : A) : ∃ t : ℝ, 0 < t ∧ timeMoment t = z a := hz (mem_range_self a)
  choose t ht htz using htime
  have hinj : Function.Injective t := fun a b hab =>
    hind.injective ((htz a).symm.trans ((congrArg timeMoment hab).trans (htz b)))
  let e := (Fintype.equivFin A).symm
  refine ⟨Fintype.card A, t ∘ e, w ∘ e, hpos, hcard ▸ hdim,
    hinj.comp e.injective, fun a => ht (e a), fun a => hw (e a), (e.sum_comp w).trans hmass, ?_⟩
  change (∑ a, w (e a) • timeMoment (t (e a))) = _
  simp_rw [htz]
  exact (e.sum_comp (fun a => w a • z a)).trans hsum

end D5.S3.Quantum.Dynamics.PathUniformMixing.CartesianPhaseOrbit
