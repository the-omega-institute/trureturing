/- GID: D5/S3/Quantum/Dynamics/PathUniformMixing/DistinctPrimeGridMixing
   generality: I
   mirror-B: D5/B/S3/Quantum/Dynamics/PathUniformMixing/DistinctPrimeGridMixing
   mirror-E: none(waiver:symbolic-path-mixing)
   anchors: []
   utility: none
   digest: Exact common-time mixing for grids of distinct odd prime path denominators. -/

import D5.S3.Quantum.Dynamics.PathUniformMixing.DistinctPrimePhaseRelations
import D5.S3.Quantum.Dynamics.PathUniformMixing.SharedProductPhaseLaw
import D5.S3.Quantum.Dynamics.PathUniformMixing.CartesianUniformMixing
import D5.S3.Quantum.Dynamics.CompleteGraphProducts.GraphSpectra

/-! Exact common-time mixing for grids of distinct odd prime path denominators. -/

open Matrix NormedSpace MeasureTheory Set
open scoped BigOperators

namespace D5.S3.Quantum.Dynamics.PathUniformMixing.DistinctPrimeGridMixing

open SimpleGraph
open D5.S3.Quantum.Dynamics.CompleteGraphProducts (boxProd_adjMatrix)
open PrimePowerRelations (PathIndex)
open PositiveOrbitTransfer
  (phaseMoments continuous_phaseMoments phaseMoments_phaseOrbit timeMoments
   zero_mem_intrinsicInterior_of_integral_eq_zero)
open PositiveTimeConvexity
  (intrinsicInterior_closure_convex_eq exists_positive_time_law_of_mem_convexHull)
open CartesianPhaseOrbit (coordinates even_path_gap_representation)
open DistinctPrimePhaseRelations SharedProductPhaseLaw

noncomputable section

private theorem pathIndex_card (p : ℕ) : Fintype.card (PathIndex p) = p / 2 := by
  simp [PathIndex, Fintype.card_coe, Nat.card_Icc]

private def pathIndexToFin (p : ℕ) : PathIndex p ≃ Fin (p / 2) :=
  Fintype.equivFinOfCardEq (pathIndex_card p)

private def nativePhaseMap (p q : ℕ) (z : SharedPhaseTarget (p / 2) (q / 2))
    (i : PathIndex p ⊕ PathIndex q) : Circle :=
  Sum.elim (z.1 ∘ pathIndexToFin p) (z.2 ∘ pathIndexToFin q) i

private theorem continuous_nativePhaseMap (p q : ℕ) : Continuous (nativePhaseMap p q) := by
  apply continuous_pi
  intro i
  cases i with
  | inl i => exact (continuous_apply (pathIndexToFin p i)).comp continuous_fst
  | inr i => exact (continuous_apply (pathIndexToFin q i)).comp continuous_snd

private theorem image_nativePhaseMap (p q : ℕ) :
    nativePhaseMap p q '' sharedProductSet (p / 2) (q / 2) =
      {z | (∏ i : PathIndex p, z (Sum.inl i)) = ∏ j : PathIndex q, z (Sum.inr j)} := by
  ext z
  constructor
  · rintro ⟨xy, hxy, rfl⟩
    change (∏ i, xy.1 (pathIndexToFin p i)) = ∏ j, xy.2 (pathIndexToFin q j)
    rw [Equiv.prod_comp, Equiv.prod_comp]
    exact hxy
  · intro hz
    let xy : SharedPhaseTarget (p / 2) (q / 2) :=
      (fun i => z (.inl ((pathIndexToFin p).symm i)),
       fun j => z (.inr ((pathIndexToFin q).symm j)))
    refine ⟨xy, ?_, ?_⟩
    · change (∏ i, z (.inl ((pathIndexToFin p).symm i))) =
        ∏ j, z (.inr ((pathIndexToFin q).symm j))
      calc
        _ = ∏ i : PathIndex p, z (.inl i) := (pathIndexToFin p).symm.prod_comp _
        _ = ∏ j : PathIndex q, z (.inr j) := hz
        _ = _ := ((pathIndexToFin q).symm.prod_comp _).symm
    · funext i
      cases i <;> simp [nativePhaseMap, xy]

private theorem half_pos {p : ℕ} (hp : p.Prime) : 0 < p / 2 := by
  have := hp.two_le
  omega

private theorem half_ne {p q : ℕ} (hop : Odd p) (hoq : Odd q) (hne : p ≠ q) :
    p / 2 ≠ q / 2 := by
  obtain ⟨a, ha⟩ := hop
  obtain ⟨b, hb⟩ := hoq
  omega

private def nativeGridPhaseLaw {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    Measure (PathIndex p ⊕ PathIndex q → Circle) :=
  (sharedPhaseLaw (half_pos hp) (half_pos hq)).map (nativePhaseMap p q)

private instance nativeGridPhaseLaw_probability {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    IsProbabilityMeasure (nativeGridPhaseLaw hp hq) :=
  (Measure.isProbabilityMeasure_map_iff
    (continuous_nativePhaseMap p q).measurable.aemeasurable).2 inferInstance

private theorem nativeGridPhaseLaw_support {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hop : Odd p) (hoq : Odd q) (hne : p ≠ q) :
    (nativeGridPhaseLaw hp hq).support = closure (primeGridOrbit p q '' Ioi 0) := by
  let μ := sharedPhaseLaw (half_pos hp) (half_pos hq)
  have hc := continuous_nativePhaseMap p q
  rw [closure_positive_primeGridOrbit hp hq hop hoq hne, ← image_nativePhaseMap,
    ← sharedPhaseLaw_support (half_pos hp) (half_pos hq)]
  change (μ.map (nativePhaseMap p q)).support = nativePhaseMap p q '' μ.support
  exact support_map_of_compact μ hc

private def primePathPhaseTarget (p : ℕ) (i : PathIndex p × PathIndex p) : ℝ :=
  if i.1 < i.2 then -(1 / (2 * (↑(p / 2) : ℝ))) else 0

private theorem primePathPhaseTarget_eq {p : ℕ} (hp : Odd p) (i : PathIndex p × PathIndex p) :
    primePathPhaseTarget p i =
      if i.1 < i.2 then -(1 / ((p - 1 : ℕ) : ℝ)) else 0 := by
  obtain ⟨a, ha⟩ := hp
  have h : 2 * (p / 2) = p - 1 := by omega
  have hR : 2 * (↑(p / 2) : ℝ) = ((p - 1 : ℕ) : ℝ) := by exact_mod_cast h
  rw [primePathPhaseTarget, hR]

private theorem native_phasePair {p : ℕ} (z : Fin (p / 2) → Circle)
    (i : PathIndex p × PathIndex p) :
    phaseMoments (z ∘ pathIndexToFin p) i =
      (phasePair (decide (¬ i.1 < i.2)) (pathIndexToFin p i.1) (pathIndexToFin p i.2) z).re := by
  by_cases hi : i.1 < i.2
  · simp only [phaseMoments, phasePair, hi, ite_true, not_true_eq_false, decide_false,
      Bool.false_eq_true, ite_false, Function.comp_apply]
    change _ = ((z (pathIndexToFin p i.1) / z (pathIndexToFin p i.2) : Circle) : ℂ).re
    rw [div_eq_mul_inv, Circle.coe_mul, Circle.coe_inv_eq_conj]
  · simp [phaseMoments, phasePair, hi]

private theorem native_phasePairTarget {p : ℕ} (i : PathIndex p × PathIndex p) :
    (phasePairTarget (decide (¬ i.1 < i.2)) (pathIndexToFin p i.1) (pathIndexToFin p i.2)).re =
      primePathPhaseTarget p i := by
  by_cases hi : i.1 < i.2
  · have hne : pathIndexToFin p i.1 ≠ pathIndexToFin p i.2 :=
      fun h => hi.ne ((pathIndexToFin p).injective h)
    simp [phasePairTarget, primePathPhaseTarget, hi, hne, ← Complex.ofReal_natCast]
  · simp [phasePairTarget, primePathPhaseTarget, hi]

/-- A single law supported on the orbit closure has all the native marginal and product moments. -/
private theorem nativeGridPhaseLaw_moments {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hop : Odd p) (hoq : Odd q) (hne : p ≠ q) :
    (∀ i, (∫ z, phaseMoments (z ∘ Sum.inl) i ∂nativeGridPhaseLaw hp hq) =
       primePathPhaseTarget p i) ∧
    (∀ j, (∫ z, phaseMoments (z ∘ Sum.inr) j ∂nativeGridPhaseLaw hp hq) =
       primePathPhaseTarget q j) ∧
    (∀ i j, (∫ z, phaseMoments (z ∘ Sum.inl) i * phaseMoments (z ∘ Sum.inr) j
       ∂nativeGridPhaseLaw hp hq) = primePathPhaseTarget p i * primePathPhaseTarget q j) := by
  let left (i : PathIndex p × PathIndex p) (z : PathIndex p ⊕ PathIndex q → Circle) :=
    phaseMoments (z ∘ Sum.inl) i
  let right (j : PathIndex q × PathIndex q) (z : PathIndex p ⊕ PathIndex q → Circle) :=
    phaseMoments (z ∘ Sum.inr) j
  have hleft (i : PathIndex p × PathIndex p) : Continuous (left i) :=
    ((continuous_apply i).comp (continuous_phaseMoments p)).comp
      (continuous_pi fun a => continuous_apply (Sum.inl a : PathIndex p ⊕ PathIndex q))
  have hright (j : PathIndex q × PathIndex q) : Continuous (right j) :=
    ((continuous_apply j).comp (continuous_phaseMoments q)).comp
      (continuous_pi fun b => continuous_apply (Sum.inr b : PathIndex p ⊕ PathIndex q))
  have hmap (f : (PathIndex p ⊕ PathIndex q → Circle) → ℝ) (hf : Continuous f) :
      (∫ z, f z ∂nativeGridPhaseLaw hp hq) =
        ∫ z, f (nativePhaseMap p q z) ∂sharedPhaseLaw (half_pos hp) (half_pos hq) :=
    integral_map (continuous_nativePhaseMap p q).measurable.aemeasurable
      hf.measurable.aestronglyMeasurable
  refine ⟨fun i => ?_, fun j => ?_, fun i j => ?_⟩
  · change (∫ z, left i z ∂nativeGridPhaseLaw hp hq) = _
    rw [hmap (left i) (hleft i), ← native_phasePairTarget i]
    change (∫ z, phaseMoments (z.1 ∘ pathIndexToFin p) i
      ∂sharedPhaseLaw (half_pos hp) (half_pos hq)) = _
    simp_rw [native_phasePair]
    exact sharedPhaseLaw_real_left_mean (half_pos hp) (half_pos hq) _ _ _
  · change (∫ z, right j z ∂nativeGridPhaseLaw hp hq) = _
    rw [hmap (right j) (hright j), ← native_phasePairTarget j]
    change (∫ z, phaseMoments (z.2 ∘ pathIndexToFin q) j
      ∂sharedPhaseLaw (half_pos hp) (half_pos hq)) = _
    simp_rw [native_phasePair]
    exact sharedPhaseLaw_real_right_mean (half_pos hp) (half_pos hq) _ _ _
  · change (∫ z, left i z * right j z ∂nativeGridPhaseLaw hp hq) = _
    have hmul : Continuous (fun z => left i z * right j z) := (hleft i).mul (hright j)
    rw [hmap _ hmul, ← native_phasePairTarget i, ← native_phasePairTarget j]
    change (∫ z, phaseMoments (z.1 ∘ pathIndexToFin p) i *
      phaseMoments (z.2 ∘ pathIndexToFin q) j ∂sharedPhaseLaw (half_pos hp) (half_pos hq)) = _
    simp_rw [native_phasePair]
    exact sharedPhaseLaw_real_pair_mul (half_pos hp) (half_pos hq) (half_ne hop hoq hne)
      _ _ _ _ _ _

private abbrev PathPairs (p : ℕ) := PathIndex p × PathIndex p
private abbrev GridCoordinates (p q : ℕ) :=
  PathPairs p ⊕ (PathPairs q ⊕ (PathPairs p × PathPairs q))
private abbrev GridPhases (p q : ℕ) := PathIndex p ⊕ PathIndex q → Circle

private def gridPhaseMoments (p q : ℕ) (z : GridPhases p q) : GridCoordinates p q → ℝ :=
  coordinates (phaseMoments (q := p)) (phaseMoments (q := q)) (z ∘ Sum.inl, z ∘ Sum.inr)

private def gridPhaseTarget (p q : ℕ) : GridCoordinates p q → ℝ :=
  coordinates (fun _ : Unit => primePathPhaseTarget p)
    (fun _ : Unit => primePathPhaseTarget q) ((), ())

private theorem continuous_gridPhaseMoments (p q : ℕ) : Continuous (gridPhaseMoments p q) := by
  have hl (i : PathPairs p) : Continuous (fun z : GridPhases p q => phaseMoments (z ∘ Sum.inl) i) :=
    ((continuous_apply i).comp (continuous_phaseMoments p)).comp
      (continuous_pi fun a => continuous_apply (Sum.inl a : PathIndex p ⊕ PathIndex q))
  have hr (j : PathPairs q) : Continuous (fun z : GridPhases p q => phaseMoments (z ∘ Sum.inr) j) :=
    ((continuous_apply j).comp (continuous_phaseMoments q)).comp
      (continuous_pi fun b => continuous_apply (Sum.inr b : PathIndex p ⊕ PathIndex q))
  apply continuous_pi
  rintro (i | j | ⟨i, j⟩)
  · exact hl i
  · exact hr j
  · exact (hl i).mul (hr j)

private theorem gridPhaseMoments_integral {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hop : Odd p) (hoq : Odd q) (hne : p ≠ q) :
    (∫ z, gridPhaseMoments p q z ∂nativeGridPhaseLaw hp hq) = gridPhaseTarget p q := by
  have hi := (continuous_gridPhaseMoments p q).integrable_of_hasCompactSupport
    (μ := nativeGridPhaseLaw hp hq) (HasCompactSupport.of_compactSpace _)
  obtain ⟨hl, hr, hcross⟩ := nativeGridPhaseLaw_moments hp hq hop hoq hne
  funext a
  let read : (GridCoordinates p q → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj a
  change read (∫ z, gridPhaseMoments p q z ∂nativeGridPhaseLaw hp hq) = read (gridPhaseTarget p q)
  rw [← read.integral_comp_comm hi]
  rcases a with i | j | ⟨i, j⟩
  · exact hl i
  · exact hr j
  · exact hcross i j

private theorem gridPhaseTarget_mem_hull {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hop : Odd p) (hoq : Odd q) (hne : p ≠ q) :
    gridPhaseTarget p q ∈ convexHull ℝ ((gridPhaseMoments p q ∘ primeGridOrbit p q) '' Ioi 0) := by
  let ν := nativeGridPhaseLaw hp hq
  let S := ν.support
  let incl : S → GridPhases p q := Subtype.val
  let μ := ν.comap incl
  have hS : IsClosed S := Measure.isClosed_support
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS.isCompact
  have hincl : MeasurableEmbedding incl := MeasurableEmbedding.subtype_coe hS.measurableSet
  have hmap : μ.map incl = ν := by
    rw [hincl.map_comap, show range incl = S from Subtype.range_coe,
      Measure.restrict_eq_self_of_ae_mem]
    exact ae_iff.mpr (Measure.measure_compl_support (μ := ν))
  let : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hincl.measurable.aemeasurable).mp (hmap ▸ inferInstance)
  let : μ.IsOpenPosMeasure := by
    constructor
    intro U hU hneU
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
    obtain ⟨x, hx⟩ := hneU
    rw [hincl.comap_apply, image_preimage_eq_inter_range,
      show range incl = S from Subtype.range_coe]
    have hxSupport : (x : GridPhases p q) ∈ ν.support := x.property
    rw [Measure.mem_support_iff_forall] at hxSupport
    have hν : ν.restrict S = ν := by
      rwa [hincl.map_comap, show range incl = S from Subtype.range_coe] at hmap
    rw [← Measure.restrict_apply hV.measurableSet, hν]
    exact ne_of_gt (hxSupport V (hV.mem_nhds hx))
  let center (z : GridPhases p q) := gridPhaseMoments p q z - gridPhaseTarget p q
  have hc : Continuous center := (continuous_gridPhaseMoments p q).sub continuous_const
  have hci : Integrable (center ∘ incl) μ :=
    (hc.comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hzero : (∫ z, (center ∘ incl) z ∂μ) = 0 := by
    change (∫ z, center (incl z) ∂μ) = 0
    rw [← integral_map hincl.measurable.aemeasurable hc.measurable.aestronglyMeasurable, hmap]
    have hi := (continuous_gridPhaseMoments p q).integrable_of_hasCompactSupport
      (μ := ν) (HasCompactSupport.of_compactSpace _)
    change (∫ z, gridPhaseMoments p q z - gridPhaseTarget p q ∂ν) = 0
    rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul,
      gridPhaseMoments_integral hp hq hop hoq hne, sub_self]
  have hinner := zero_mem_intrinsicInterior_of_integral_eq_zero
    (hc.comp continuous_subtype_val) hci hzero
  have hdense : closure (range (center ∘ incl)) =
      closure ((center ∘ primeGridOrbit p q) '' Ioi 0) := by
    rw [range_comp, show range incl = S from Subtype.range_coe,
      show S = closure (primeGridOrbit p q '' Ioi 0) from
        nativeGridPhaseLaw_support hp hq hop hoq hne,
      closure_image_closure hc, image_image]
    rfl
  rw [← closedConvexHull_closure_eq_closedConvexHull (s := range (center ∘ incl)), hdense,
    closedConvexHull_closure_eq_closedConvexHull, closedConvexHull_eq_closure_convexHull,
    intrinsicInterior_closure_convex_eq (convex_convexHull _ _)] at hinner
  let translate : (GridCoordinates p q → ℝ) ≃ᵃ[ℝ] (GridCoordinates p q → ℝ) :=
    AffineEquiv.constVAdd ℝ (GridCoordinates p q → ℝ) (gridPhaseTarget p q)
  have hmem : translate 0 ∈
      translate.toAffineMap '' convexHull ℝ ((center ∘ primeGridOrbit p q) '' Ioi 0) :=
    mem_image_of_mem _ (intrinsicInterior_subset hinner)
  rw [translate.toAffineMap.image_convexHull, image_image] at hmem
  have hmaps : translate.toAffineMap ∘ (center ∘ primeGridOrbit p q) =
      gridPhaseMoments p q ∘ primeGridOrbit p q := by
    funext t
    change gridPhaseTarget p q + (gridPhaseMoments p q (primeGridOrbit p q t) -
      gridPhaseTarget p q) = _
    abel
  change translate 0 ∈
    convexHull ℝ ((translate.toAffineMap ∘ (center ∘ primeGridOrbit p q)) '' Ioi 0) at hmem
  rw [hmaps] at hmem
  simpa [translate] using hmem

/-- An exact common positive-time law for all ordered signed even-mode moments. -/
private theorem exists_positive_time_law_distinct_odd_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hop : Odd p) (hoq : Odd q) (hne : p ≠ q) :
    ∃ (m : ℕ) (t w : Fin m → ℝ), 1 ≤ m ∧ m ≤ (1 + (p / 2)^2) * (1 + (q / 2)^2) ∧
      Function.Injective t ∧ (∀ a, 0 < t a) ∧ (∀ a, 0 < w a) ∧ (∑ a, w a) = 1 ∧
      (∀ i, (∑ a, w a * timeMoments p (t a) i) = primePathPhaseTarget p i) ∧
      (∀ j, (∑ a, w a * timeMoments q (t a) j) = primePathPhaseTarget q j) ∧
      (∀ i j, (∑ a, w a * (timeMoments p (t a) i * timeMoments q (t a) j)) =
        primePathPhaseTarget p i * primePathPhaseTarget q j) := by
  obtain ⟨m, hm, hbound, t, w, hinj, ht, hw, hmass, hsum⟩ :=
    exists_positive_time_law_of_mem_convexHull (gridPhaseTarget_mem_hull hp hq hop hoq hne)
  have hcap : Fintype.card (GridCoordinates p q) + 1 = (1 + (p / 2)^2) * (1 + (q / 2)^2) := by
    simp only [GridCoordinates, PathPairs, Fintype.card_sum, Fintype.card_prod, pathIndex_card]
    ring
  have hcoord (i : GridCoordinates p q) :
      (∑ a, w a * gridPhaseMoments p q (primeGridOrbit p q (t a)) i) = gridPhaseTarget p q i := by
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hsum i
  have hl (s : ℝ) : phaseMoments (primeGridOrbit p q s ∘ Sum.inl) = timeMoments p s :=
    phaseMoments_phaseOrbit s
  have hr (s : ℝ) : phaseMoments (primeGridOrbit p q s ∘ Sum.inr) = timeMoments q s :=
    phaseMoments_phaseOrbit s
  refine ⟨m, t, w, hm, hcap ▸ hbound, hinj, ht, hw, hmass, fun i => ?_, fun j => ?_, fun i j => ?_⟩
  · simpa only [gridPhaseMoments, coordinates, gridPhaseTarget, hl] using hcoord (.inl i)
  · simpa only [gridPhaseMoments, coordinates, gridPhaseTarget, hr] using hcoord (.inr (.inl j))
  · simpa only [gridPhaseMoments, coordinates, gridPhaseTarget, hl, hr]
      using hcoord (.inr (.inr (i, j)))

private theorem prime_path_gap_representation {p : ℕ} (hp : p.Prime) (hop : Odd p)
    (r s : Fin (p - 1)) (hrs : r ≠ s) :
    ∃ i : PathIndex p × PathIndex p,
      (∀ t : ℝ, Real.cos ((eigenvalue r - eigenvalue s) * t) = timeMoments p t i) ∧
      targetMoment r s = primePathPhaseTarget p i := by
  have hp' : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
  have he : Even (p - 1) := by
    obtain ⟨k, hk⟩ := hop
    exact ⟨k, by omega⟩
  have hgap := even_path_gap_representation he r s hrs
  rw [hp'] at hgap
  simpa only [primePathPhaseTarget_eq hop] using hgap

private theorem ordered_product_gap_moments {p q m : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hop : Odd p) (hoq : Odd q) (t w : Fin m → ℝ) (hmass : ∑ a, w a = 1)
    (hl : ∀ i, (∑ a, w a * timeMoments p (t a) i) = primePathPhaseTarget p i)
    (hr : ∀ j, (∑ a, w a * timeMoments q (t a) j) = primePathPhaseTarget q j)
    (hcross : ∀ i j, (∑ a, w a * (timeMoments p (t a) i * timeMoments q (t a) j)) =
      primePathPhaseTarget p i * primePathPhaseTarget q j)
    (r s : Fin (p - 1)) (c d : Fin (q - 1)) :
    (∑ a, w a * (Real.cos ((eigenvalue r - eigenvalue s) * t a) *
      Real.cos ((eigenvalue c - eigenvalue d) * t a))) = targetMoment r s * targetMoment c d := by
  by_cases hrs : r = s
  · subst s
    by_cases hcd : c = d
    · subst d
      simpa [targetMoment] using hmass
    · obtain ⟨j, hj, hjTarget⟩ := prime_path_gap_representation hq hoq c d hcd
      simpa only [sub_self, zero_mul, Real.cos_zero, one_mul, hj, targetMoment,
        ite_true] using (hr j).trans hjTarget.symm
  · obtain ⟨i, hi, hiTarget⟩ := prime_path_gap_representation hp hop r s hrs
    by_cases hcd : c = d
    · subst d
      simp only [hi, sub_self, zero_mul, Real.cos_zero, mul_one]
      rw [show targetMoment c c = 1 by simp [targetMoment], mul_one, hiTarget]
      exact hl i
    · obtain ⟨j, hj, hjTarget⟩ := prime_path_gap_representation hq hoq c d hcd
      simpa only [hi, hj, hiTarget, hjTarget] using hcross i j

open scoped Classical in
/-- A single positive-time law gives uniform native adjacency mixing on the Cartesian grid
and factors every ordered pair of real cosine gaps. -/
theorem distinct_odd_prime_native_uniform_mixing {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hop : Odd p) (hoq : Odd q) (hne : p ≠ q) :
    let N := p - 1
    let M := q - 1
    ∃ (m : ℕ) (t w : Fin m → ℝ),
      1 ≤ m ∧ m ≤ (1 + N ^ 2 / 4) * (1 + M ^ 2 / 4) ∧
      Function.Injective t ∧ (∀ a, 0 < t a) ∧ (∀ a, 0 < w a) ∧ (∑ a, w a) = 1 ∧
      (∀ (r s : Fin N) (c d : Fin M),
        (∑ a, w a * (Real.cos ((eigenvalue r - eigenvalue s) * t a) *
          Real.cos ((eigenvalue c - eigenvalue d) * t a))) = targetMoment r s * targetMoment c d) ∧
      (∀ u v : Fin N × Fin M,
        (∑ a, w a * Complex.normSq (exp (((t a : ℂ) * Complex.I) •
          (SimpleGraph.pathGraph N □ SimpleGraph.pathGraph M).adjMatrix ℂ) u v)) =
          1 / ((N : ℝ) * M)) := by
  intro N M
  obtain ⟨m, t, w, hm, hcap, hinj, ht, hw, hmass, hl, hr, hcross⟩ :=
    exists_positive_time_law_distinct_odd_primes hp hq hop hoq hne
  have hgaps := ordered_product_gap_moments hp hq hop hoq t w hmass hl hr hcross
  have hsquare (r : ℕ) (hor : Odd r) : (r - 1)^2 / 4 = (r / 2)^2 := by
    obtain ⟨k, hk⟩ := hor
    rw [show r - 1 = 2 * (r / 2) by omega, show (2 * (r / 2))^2 = (r / 2)^2 * 4 by ring]
    simp
  have hcap' : m ≤ (1 + N^2 / 4) * (1 + M^2 / 4) := by
    simpa only [N, M, hsquare p hop, hsquare q hoq] using hcap
  have hadj : (SimpleGraph.pathGraph N □ SimpleGraph.pathGraph M).adjMatrix ℂ =
      cartesianPathAdjacency N M := by
    unfold cartesianPathAdjacency
    convert boxProd_adjMatrix (SimpleGraph.pathGraph N) (SimpleGraph.pathGraph M) using 2 <;>
      ext x y <;> simp only [Matrix.kroneckerMap_apply, SimpleGraph.adjMatrix_apply] <;>
      split_ifs <;> rfl
  refine ⟨m, t, w, hm, hcap', hinj, ht, hw, hmass, hgaps, fun u v => ?_⟩
  rw [hadj]
  exact uniform_cartesian_average_of_product_moments t w hgaps u v

end

end D5.S3.Quantum.Dynamics.PathUniformMixing.DistinctPrimeGridMixing
