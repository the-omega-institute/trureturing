/- GID: D5/S3/Geometry/Gluing/OrientedTetrahedronBoundary
   generality: G
   mirror-B: D5/B/S3/Geometry/Gluing/OrientedTetrahedronBoundary
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Topology.Homotopy.HomotopyGroup]
   utility: none
   digest: An explicit based chart for the original ordered tetrahedron boundary. -/
import D5.S3.Geometry.Gluing.TetrahedronFacePinch

/-! The inner barycentric triangle covers the face opposite vertex zero.
The surrounding annulus covers the other three faces and collapses its outer rim to vertex zero. -/

set_option autoImplicit false

noncomputable section

open Set Topology
open scoped ContinuousMap unitInterval

namespace D5.S3.Geometry.OrientedTetrahedronBoundary

open FiniteSimplexBoundarySphere (Simplex minCoord minCoord_le minCoord_attained
  continuous_minCoord FaceIndex faceCoordinateHomeomorph)
open FiniteThreeSkeletonQuotient (Tetrahedron cell boundary mem_boundary)
open FiniteSubcomplexCylinder (Subspace)
open FiniteConeCollapse (realization_mem_iff)
open CubeSphereWedge (Sphere sphereBase sphereQuotient)
open OrientedTriangleChart (squareSimplex)
open TetrahedronFacePinch (facet facetChart orderedFaces facetOrder)

private abbrev Triangle := Simplex (Fin 3)
private abbrev Shell := {q : Simplex (Fin 4) // ∃ k, q.1 k = 0}

private theorem minimum_bounds (p : Triangle) : 0 ≤ minCoord p ∧ minCoord p ≤ 1 / 3 := by
  obtain ⟨j, hj⟩ := minCoord_attained p
  have hs := p.2.2
  rw [Fin.sum_univ_three] at hs
  exact ⟨hj ▸ p.2.1 j, by linarith [minCoord_le p 0, minCoord_le p 1, minCoord_le p 2]⟩

private def radialScale (m : ℝ) : ℝ := min 2 (6 * m / max (1 / 2) (1 - 3 * m))

private theorem radialScale_outer {m : ℝ} (h : m ≤ 1 / 6) :
    radialScale m = 6 * m / (1 - 3 * m) := by
  rw [radialScale, max_eq_right (by linarith)]
  exact min_eq_right ((div_le_iff₀ (by linarith : 0 < 1 - 3 * m)).2 (by linarith))

private theorem radialScale_inner {m : ℝ} (h : 1 / 6 ≤ m) : radialScale m = 2 := by
  rw [radialScale, max_eq_left (by linarith), min_eq_left]
  linarith

private def radialWeights (p : Triangle) : Fin 4 → ℝ :=
  Fin.cases (max 0 (1 - 6 * minCoord p)) (fun j =>
    radialScale (minCoord p) * (p.1 j - minCoord p) + max 0 (2 * minCoord p - 1 / 3))

private theorem radialWeights_outer (p : Triangle) (h : minCoord p ≤ 1 / 6) :
    radialWeights p 0 = 1 - 6 * minCoord p ∧
    ∀ j : Fin 3, radialWeights p j.succ =
      (6 * minCoord p / (1 - 3 * minCoord p)) * (p.1 j - minCoord p) := by
  constructor
  · exact max_eq_right (by linarith)
  · intro j
    change radialScale _ * _ + max 0 _ = _
    rw [radialScale_outer h, max_eq_left (by linarith), add_zero]

private theorem radialWeights_inner (p : Triangle) (h : 1 / 6 ≤ minCoord p) :
    radialWeights p 0 = 0 ∧
    ∀ j : Fin 3, radialWeights p j.succ = 2 * p.1 j - 1 / 3 := by
  constructor
  · exact max_eq_left (by linarith)
  · intro j
    change radialScale _ * _ + max 0 _ = _
    rw [radialScale_inner h, max_eq_right (by linarith)]
    ring

private def radial (p : Triangle) : Shell := by
  refine ⟨⟨WithLp.toLp 2 (radialWeights p), ?_, ?_⟩, ?_⟩
  · intro j
    refine Fin.cases (le_max_left _ _) (fun k => ?_) j
    change 0 ≤ radialScale (minCoord p) * (p.1 k - minCoord p) + max 0 _
    exact add_nonneg (mul_nonneg
      (le_min (by norm_num) (div_nonneg (by linarith [(minimum_bounds p).1])
        (le_trans (by norm_num) (le_max_left _ _))))
      (sub_nonneg.mpr (minCoord_le p k))) (le_max_left _ _)
  · change ∑ k, radialWeights p k = 1
    rw [Fin.sum_univ_succ]
    rcases le_total (minCoord p) (1 / 6) with h | h
    · obtain ⟨h0, hj⟩ := radialWeights_outer p h
      simp only [h0, hj, ← Finset.mul_sum, Finset.sum_sub_distrib, p.2.2,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      rw [show (1 : ℝ) - (3 : ℝ) * minCoord p = 1 - 3 * minCoord p by rfl]
      rw [div_mul_cancel₀ _ (show 1 - 3 * minCoord p ≠ 0 by linarith)]
      ring
    · obtain ⟨h0, hj⟩ := radialWeights_inner p h
      norm_num [h0, hj, Finset.sum_sub_distrib, ← Finset.mul_sum, p.2.2]
  · rcases le_total (minCoord p) (1 / 6) with h | h
    · obtain ⟨k, hk⟩ := minCoord_attained p
      exact ⟨k.succ, by
        change radialWeights p k.succ = 0
        rw [(radialWeights_outer p h).2, hk, sub_self, mul_zero]⟩
    · exact ⟨0, (radialWeights_inner p h).1⟩

private theorem continuous_radial : Continuous radial := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp
  apply continuous_pi
  intro j
  refine Fin.cases ?_ (fun k => ?_) j
  · exact continuous_const.max (continuous_const.sub (continuous_const.mul continuous_minCoord))
  · change Continuous (fun p : Triangle => radialScale (minCoord p) * (p.1 k - minCoord p) +
      max 0 (2 * minCoord p - 1 / 3))
    have hden : Continuous (fun p : Triangle => max (1 / 2 : ℝ) (1 - 3 * minCoord p)) :=
      continuous_const.max (continuous_const.sub (continuous_const.mul continuous_minCoord))
    have hs : Continuous (fun p : Triangle => radialScale (minCoord p)) :=
      continuous_const.min ((continuous_const.mul continuous_minCoord).div hden
        (fun p => ne_of_gt ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (le_max_left _ _))))
    exact (hs.mul (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) k).comp
      continuous_subtype_val).sub continuous_minCoord)).add
        (continuous_const.max ((continuous_const.mul continuous_minCoord).sub continuous_const))

private theorem minimum_eq_zero (p : Triangle) :
    minCoord p = 0 ↔ FiniteSimplexBoundarySphere.boundary p := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := minCoord_attained p
    exact ⟨j, hj.trans h⟩
  · rintro ⟨j, hj⟩
    exact le_antisymm (hj ▸ minCoord_le p j) (minimum_bounds p).1

private theorem radial_fibers (p q : Triangle) :
    radial p = radial q ↔ p = q ∨ (minCoord p = 0 ∧ minCoord q = 0) := by
  have outer (r : Triangle) (h : minCoord r ≤ 1 / 6) := radialWeights_outer r h
  have inner (r : Triangle) (h : 1 / 6 ≤ minCoord r) := radialWeights_inner r h
  constructor
  · intro he
    have hew (k : Fin 4) : radialWeights p k = radialWeights q k :=
      congrArg (fun w : Shell => w.1.1 k) he
    by_cases hp : minCoord p < 1 / 6 <;> by_cases hq : minCoord q < 1 / 6
    · have hm : minCoord p = minCoord q := by
        have h0 := hew 0
        rw [(outer p hp.le).1, (outer q hq.le).1] at h0
        linarith
      by_cases hz : minCoord p = 0
      · exact Or.inr ⟨hz, hm.symm.trans hz⟩
      · left
        apply Subtype.ext
        ext j
        have hj := hew j.succ
        rw [(outer p hp.le).2, (outer q hq.le).2, ← hm] at hj
        have hn : (6 * minCoord p / (1 - 3 * minCoord p)) ≠ 0 :=
          ne_of_gt (div_pos (by linarith [lt_of_le_of_ne (minimum_bounds p).1 (Ne.symm hz)]) (by linarith))
        have hh := mul_left_cancel₀ hn hj
        linarith
    · have h0 := hew 0
      rw [(outer p hp.le).1, (inner q (le_of_not_gt hq)).1] at h0
      linarith
    · have h0 := hew 0
      rw [(inner p (le_of_not_gt hp)).1, (outer q hq.le).1] at h0
      linarith
    · left
      apply Subtype.ext
      ext j
      have hj := hew j.succ
      rw [(inner p (le_of_not_gt hp)).2, (inner q (le_of_not_gt hq)).2] at hj
      linarith
  · rintro (rfl | ⟨hp, hq⟩)
    · rfl
    · apply Subtype.ext
      apply Subtype.ext
      ext j
      change radialWeights p j = radialWeights q j
      refine Fin.cases ?_ (fun k => ?_) j
      · rw [(outer p (by linarith)).1, (outer q (by linarith)).1, hp, hq]
      · rw [(outer p (by linarith)).2, (outer q (by linarith)).2, hp, hq]
        simp

private theorem minimum_eq_of_bounds (p : Triangle) (m : ℝ)
    (hl : ∀ j, m ≤ p.1 j) (he : ∃ j, p.1 j = m) : minCoord p = m := by
  obtain ⟨j, hj⟩ := minCoord_attained p
  obtain ⟨k, hk⟩ := he
  exact le_antisymm (hk ▸ minCoord_le p k) (hj ▸ hl j)

private def innerTriangle (q : Simplex (Fin 4)) (h : q.1 0 = 0) : Triangle :=
  ⟨WithLp.toLp 2 (fun j : Fin 3 => (q.1 j.succ + 1 / 3) / 2),
    fun j => by change 0 ≤ (_ + 1 / 3) / 2; linarith [q.2.1 j.succ], by
      have hs := q.2.2
      rw [Fin.sum_univ_succ, h, zero_add, Fin.sum_univ_three] at hs
      rw [Fin.sum_univ_three]
      change (_ + 1 / 3) / 2 + (_ + 1 / 3) / 2 + (_ + 1 / 3) / 2 = 1
      linarith⟩

private theorem radial_surjective : Function.Surjective radial := by
  intro q
  have hsum : (∑ j : Fin 3, q.1.1 j.succ) = 1 - q.1.1 0 := by
    have h := q.1.2.2
    rw [Fin.sum_univ_succ] at h
    linarith
  by_cases h0 : q.1.1 0 = 0
  · let p := innerTriangle q.1 h0
    have hm : 1 / 6 ≤ minCoord p := by
      obtain ⟨j, hj⟩ := minCoord_attained p
      rw [← hj]
      change 1 / 6 ≤ (q.1.1 j.succ + 1 / 3) / 2
      linarith [q.1.2.1 j.succ]
    refine ⟨p, Subtype.ext (Subtype.ext ?_)⟩
    ext k
    change radialWeights p k = q.1.1 k
    refine Fin.cases ((radialWeights_inner p hm).1.trans h0.symm) (fun j => ?_) k
    rw [(radialWeights_inner p hm).2]
    change 2 * ((q.1.1 j.succ + 1 / 3) / 2) - 1 / 3 = _
    ring
  · have hqpos := lt_of_le_of_ne (q.1.2.1 0) (Ne.symm h0)
    have hqle : q.1.1 0 ≤ 1 := by
      have h := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => q.1.2.1 (Fin.succ j))
      linarith
    by_cases hq1 : q.1.1 0 = 1
    · let p : Triangle := ⟨WithLp.toLp 2 (![1, 0, 0] : Fin 3 → ℝ),
          by intro j; fin_cases j <;> norm_num, by rw [Fin.sum_univ_three]; norm_num⟩
      have hm : minCoord p = 0 := minimum_eq_of_bounds p 0 p.2.1 ⟨1, rfl⟩
      have ho := radialWeights_outer p (by rw [hm]; norm_num)
      refine ⟨p, Subtype.ext (Subtype.ext ?_)⟩
      ext k
      change radialWeights p k = q.1.1 k
      refine Fin.cases ?_ (fun j => ?_) k
      · rw [ho.1, hm, hq1]
        ring
      · rw [ho.2, hm]
        have hj : q.1.1 j.succ ≤ ∑ l : Fin 3, q.1.1 l.succ :=
          Finset.single_le_sum (fun l _ => q.1.2.1 (Fin.succ l)) (Finset.mem_univ j)
        have hz : q.1.1 j.succ = 0 := by linarith [q.1.2.1 j.succ]
        simp [hz]
    · let m := (1 - q.1.1 0) / 6
      have hm : 0 < m ∧ m < 1 / 6 := by dsimp [m]; constructor <;> linarith [lt_of_le_of_ne hqle hq1]
      let scale := 6 * m / (1 - 3 * m)
      have hs : 0 < scale := div_pos (by linarith) (by linarith [hm.2])
      let p : Triangle := ⟨WithLp.toLp 2 (fun j : Fin 3 => q.1.1 j.succ / scale + m),
        (fun j => add_nonneg (div_nonneg (q.1.2.1 _) hs.le) hm.1.le), by
          change ∑ j : Fin 3, (q.1.1 j.succ / scale + m) = 1
          simp only [Finset.sum_add_distrib, ← Finset.sum_div, hsum, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
          rw [show 1 - q.1.1 0 = 6 * m by dsimp [m]; ring]
          dsimp only [scale]
          have hn : 1 - 3 * m ≠ 0 := by linarith [hm.2]
          rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ (show 6 * m ≠ 0 by linarith [hm.1])]
          ring⟩
      obtain ⟨j, hj⟩ := q.2
      have hjs : ∃ l : Fin 3, q.1.1 l.succ = 0 := by
        refine Fin.cases (fun h => (h0 h).elim) (fun l h => ⟨l, h⟩) j hj
      have hmin : minCoord p = m := by
        apply minimum_eq_of_bounds
        · intro l
          change m ≤ q.1.1 l.succ / scale + m
          linarith [div_nonneg (q.1.2.1 l.succ) hs.le]
        · obtain ⟨l, hl⟩ := hjs
          exact ⟨l, by change q.1.1 l.succ / scale + m = m; simp [hl]⟩
      have ho := radialWeights_outer p (by rw [hmin]; exact hm.2.le)
      refine ⟨p, Subtype.ext (Subtype.ext ?_)⟩
      ext k
      change radialWeights p k = q.1.1 k
      refine Fin.cases ?_ (fun l => ?_) k
      · rw [ho.1, hmin]
        dsimp [m]
        ring
      · rw [ho.2, hmin]
        change scale * (q.1.1 l.succ / scale + m - m) = _
        rw [add_sub_cancel_right, mul_comm, div_mul_cancel₀ _ hs.ne']

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {K B : PreAbstractSimplicialComplex V}

private abbrev Physical (i : Tetrahedron K) := Subspace (cell i) (boundary i)

private def relabel (i : Tetrahedron K) (order : Fin 4 ≃ FaceIndex V i.val)
    (q : Simplex (Fin 4)) : Simplex (FaceIndex V i.val) :=
  ⟨WithLp.toLp 2 (fun j => q.1 (order.symm j)), fun j => q.2.1 (order.symm j),
    (order.symm.sum_comp (fun j => q.1 j)).trans q.2.2⟩

private def physical (i : Tetrahedron K) (order : Fin 4 ≃ FaceIndex V i.val)
    (q : Shell) : Physical i := by
  let x := faceCoordinateHomeomorph i.val (relabel i order q.1)
  have hi : i.val.Nonempty := Finset.card_pos.mp (by rw [i.property.2]; decide)
  have hx : x.1 ∈ FiniteConeCollapse.realization (cell i) :=
    (realization_mem_iff _ _).2 ⟨i.val, ⟨Finset.Subset.rfl, hi⟩, x.2⟩
  refine ⟨⟨x.1, hx⟩, (realization_mem_iff _ _).2 ?_⟩
  obtain ⟨j, hj⟩ := q.2
  have hxj : x.1 (order j).val = 0 := by
    change FiniteSimplexBoundarySphere.zeroExtend i.val (relabel i order q.1).1 (order j).val = 0
    simpa [FiniteSimplexBoundarySphere.zeroExtend, relabel, (order j).2] using hj
  refine ⟨facet i (order j), (mem_boundary i _).2 ⟨Finset.erase_ssubset (order j).2, ?_⟩,
    x.2.1, x.2.2.1, ?_⟩
  · apply Finset.card_pos.mp
    change 0 < (i.val.erase (order j).val).card
    rw [Finset.card_erase_of_mem (order j).2, i.property.2]
    decide
  · intro v hv
    by_cases he : v = (order j).val
    · exact he ▸ hxj
    · exact x.2.2.2 v (fun hv' => hv (Finset.mem_erase.mpr ⟨he, hv'⟩))

private theorem physical_apply (i : Tetrahedron K) (order : Fin 4 ≃ FaceIndex V i.val)
    (q : Shell) (j : Fin 4) : (physical i order q).1.1 (order j).val = q.1.1 j := by
  change FiniteSimplexBoundarySphere.zeroExtend i.val (relabel i order q.1).1 (order j).val = _
  simp [FiniteSimplexBoundarySphere.zeroExtend, relabel, (order j).2]

private theorem physical_injective (i : Tetrahedron K) (order : Fin 4 ≃ FaceIndex V i.val) :
    Function.Injective (physical i order) := by
  intro q r h
  apply Subtype.ext
  apply Subtype.ext
  ext j
  rw [← physical_apply i order q j, ← physical_apply i order r j, h]

private theorem physical_surjective (i : Tetrahedron K) (order : Fin 4 ≃ FaceIndex V i.val) :
    Function.Surjective (physical i order) := by
  intro x
  obtain ⟨s, hs, hx⟩ := (realization_mem_iff _ _).1 x.2
  have hsub := ((mem_boundary i s).1 hs).1
  let y : FiniteSimplexBoundarySphere.AmbientFace i.val :=
    ⟨x.1.1, hx.1, hx.2.1, fun v hv => hx.2.2 v (fun hv' => hv (hsub.subset hv'))⟩
  let p := (faceCoordinateHomeomorph i.val).symm y
  let q : Simplex (Fin 4) := ⟨WithLp.toLp 2 (fun j => p.1 (order j)), fun j => p.2.1 _,
    (order.sum_comp (fun j => p.1 j)).trans p.2.2⟩
  have hp : relabel i order q = p := by
    apply Subtype.ext
    ext j
    change p.1 (order (order.symm j)) = p.1 j
    rw [order.apply_symm_apply]
  obtain ⟨v, hvi, hvs⟩ := Finset.exists_of_ssubset hsub
  let j := order.symm ⟨v, hvi⟩
  have hj : q.1 j = 0 := by
    change p.1 (order (order.symm ⟨v, hvi⟩)) = 0
    rw [order.apply_symm_apply]
    exact hx.2.2 v hvs
  refine ⟨⟨q, j, hj⟩, Subtype.ext (Subtype.ext ?_)⟩
  change (faceCoordinateHomeomorph i.val (relabel i order q)).1 = x.1.1
  rw [hp, Homeomorph.apply_symm_apply]

private theorem physical_continuous (i : Tetrahedron K) (order : Fin 4 ≃ FaceIndex V i.val) :
    Continuous (physical i order) := by
  have hr : Continuous (relabel i order) := by
    apply Continuous.subtype_mk
    apply (PiLp.continuous_toLp 2 (fun _ : FaceIndex V i.val => ℝ)).comp
    exact continuous_pi fun j => (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ)
      (order.symm j)).comp continuous_subtype_val
  exact ((continuous_subtype_val.comp ((faceCoordinateHomeomorph i.val).continuous.comp
    (hr.comp continuous_subtype_val))).subtype_mk _).subtype_mk _

private def unitOrder : Fin 3 ≃ FaceIndex (Fin 3) Finset.univ :=
  ⟨fun j => ⟨j, Finset.mem_univ j⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩

private theorem triangle_boundary (z : I^(Fin 2)) :
    minCoord (squareSimplex (Equiv.refl (Fin 3)) z) = 0 ↔ z ∈ Cube.boundary (Fin 2) := by
  rw [minimum_eq_zero, ← OrientedTriangleChart.squareFace_boundary unitOrder,
    OrientedTriangleChart.squareFace, Homeomorph.trans_apply,
    FiniteSimplexBoundarySphere.faceCoordinateHomeomorph_boundary]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨unitOrder j, hj⟩
  · rintro ⟨j, hj⟩
    exact ⟨j.val, hj⟩

private def squareBoundaryMap (i : Tetrahedron K) (order : Fin 4 ≃ FaceIndex V i.val) :
    C(I^(Fin 2), Physical i) :=
  ⟨fun z => physical i order (radial (squareSimplex (Equiv.refl (Fin 3)) z)),
    (physical_continuous i order).comp (continuous_radial.comp (squareSimplex _).continuous)⟩

private theorem squareBoundaryMap_fibers (i : Tetrahedron K) (order : Fin 4 ≃ FaceIndex V i.val)
    (z w : I^(Fin 2)) :
    squareBoundaryMap i order z = squareBoundaryMap i order w ↔
      z = w ∨ (z ∈ Cube.boundary (Fin 2) ∧ w ∈ Cube.boundary (Fin 2)) := by
  change physical i order _ = physical i order _ ↔ _
  rw [(physical_injective i order).eq_iff, radial_fibers, triangle_boundary, triangle_boundary,
    (squareSimplex _).injective.eq_iff]

/-- The whole square quotient parametrizes the original tetrahedron boundary.
The outside rim represents the vertex with deletion index zero. -/
def chart (i : Tetrahedron K) (order : Fin 4 ≃ FaceIndex V i.val) :
    Sphere ≃ₜ Physical i := by
  let f : Sphere → Physical i := Quotient.lift (squareBoundaryMap i order)
    (fun z w h => (squareBoundaryMap_fibers i order z w).2 h)
  have hf : Function.Bijective f := by
    constructor
    · intro z w
      induction z using Quotient.inductionOn with
      | h z =>
        induction w using Quotient.inductionOn with
        | h w =>
          intro h
          exact Quotient.sound ((squareBoundaryMap_fibers i order z w).1 h)
    · intro x
      obtain ⟨q, rfl⟩ := physical_surjective i order x
      obtain ⟨p, rfl⟩ := radial_surjective q
      obtain ⟨z, rfl⟩ := (squareSimplex (Equiv.refl (Fin 3))).surjective p
      exact ⟨sphereQuotient z, rfl⟩
  exact (show Continuous (Equiv.ofBijective f hf) from
    isQuotientMap_quotient_mk'.continuous_iff.2 (squareBoundaryMap i order).continuous).homeoOfEquivCompactToT2

/-- The basepoint is the original vertex zero in its literal ambient coordinates. -/
theorem chart_base (i : Tetrahedron K) (order : Fin 4 ≃ FaceIndex V i.val) :
    (chart i order sphereBase).1.1 = Pi.single (order 0).val (1 : ℝ) := by
  let z : I^(Fin 2) := fun _ => 0
  let p := squareSimplex (Equiv.refl (Fin 3)) z
  have hm : minCoord p = 0 := (triangle_boundary z).2 ⟨0, Or.inl rfl⟩
  have hw := radialWeights_outer p (by rw [hm]; norm_num)
  change (physical i order (radial p)).1.1 = _
  funext v
  by_cases hv : v ∈ i.val
  · obtain ⟨j, hj⟩ := order.surjective ⟨v, hv⟩
    rw [← show (order j).val = v from congrArg Subtype.val hj, physical_apply]
    change radialWeights p j = _
    refine Fin.cases ?_ (fun k => ?_) j
    · rw [hw.1, hm, Pi.single_eq_same]
      ring
    · have hne : (order 0).val ≠ (order k.succ).val :=
        fun h => Fin.succ_ne_zero k (order.injective (Subtype.ext h.symm))
      rw [hw.2, hm, Pi.single_eq_of_ne (Ne.symm hne)]
      simp
  · have hz : (physical i order (radial p)).1.1 v = 0 := by
      change (faceCoordinateHomeomorph i.val (relabel i order (radial p).1)).1 v = 0
      exact (faceCoordinateHomeomorph i.val (relabel i order (radial p).1)).2.2.2 v hv
    rw [hz, Pi.single_eq_of_ne]
    intro h
    exact hv (by simpa only [h] using (order 0).2)

/-- The opposite face occupies the square `[1/3, 5/6]²`. The embedding has
positive determinant in the same coordinate order as the reference square. -/
def oppositePatch : C(I^(Fin 2), I^(Fin 2)) :=
  ⟨fun u j => ⟨1 / 3 + (u j : ℝ) / 2, by
    have h := (u j).2
    constructor <;> linarith [h.1, h.2]⟩,
    continuous_pi fun j => (continuous_const.add
      ((continuous_subtype_val.comp (continuous_apply j)).div_const 2)).subtype_mk _⟩

private theorem oppositePatch_weights (u : I^(Fin 2)) (j : Fin 3) :
    (squareSimplex (Equiv.refl (Fin 3)) (oppositePatch u)).1 j =
      ((squareSimplex (Equiv.refl (Fin 3)) u).1 j + 1 / 3) / 2 := by
  let x : ℝ := u 0
  let y : ℝ := u 1
  let f (s : ℝ) : ℝ := 1 / 3 + s / 2
  have hf : Monotone f := by intro a b h; dsimp [f]; linarith
  have hmax : max (f x) (f y) = f (max x y) := (hf.map_max).symm
  have hmin : min (f x) (f y) = f (min x y) := (hf.map_min).symm
  fin_cases j
  · change 1 - max (f x) (f y) = ((1 - max x y) + 1 / 3) / 2
    rw [hmax]
    dsimp [f]
    ring
  · change f x - min (f x) (f y) / 2 = ((x - min x y / 2) + 1 / 3) / 2
    rw [hmin]
    dsimp [f]
    ring
  · change f y - min (f x) (f y) / 2 = ((y - min x y / 2) + 1 / 3) / 2
    rw [hmin]
    dsimp [f]
    ring

private theorem orderedFaces_apply_order (i : Tetrahedron K)
    (order : Fin 4 ≃ FaceIndex V i.val) (k : Fin 4) :
    orderedFaces i order (order k) = facetOrder i order k := by
  unfold orderedFaces
  have transport (j : Fin 4) (h : j = k) :
      (congrArg order h : order j = order k) ▸ facetOrder i order j = facetOrder i order k := by
    subst j
    rfl
  exact transport _ (order.symm_apply_apply k)

/-- The positive square patch in the whole-boundary chart agrees pointwise
with the original ordered chart of the face opposite vertex zero. -/
theorem chart_oppositePatch (i : Tetrahedron K) (order : Fin 4 ≃ FaceIndex V i.val)
    (u : I^(Fin 2)) :
    chart i order (sphereQuotient (oppositePatch u)) =
      facetChart i (order 0)
        (OrientedTriangleChart.squareFace (orderedFaces i order (order 0)) u) := by
  rw [orderedFaces_apply_order]
  let q := squareSimplex (Equiv.refl (Fin 3)) u
  let p := squareSimplex (Equiv.refl (Fin 3)) (oppositePatch u)
  have hw (j : Fin 3) : p.1 j = (q.1 j + 1 / 3) / 2 := oppositePatch_weights u j
  have hmin : 1 / 6 ≤ minCoord p := by
    obtain ⟨j, hj⟩ := minCoord_attained p
    rw [← hj, hw]
    linarith [q.2.1 j]
  have hr := radialWeights_inner p hmin
  apply Subtype.ext
  apply Subtype.ext
  change (physical i order (radial p)).1.1 =
    (OrientedTriangleChart.squareFace (facetOrder i order 0) u).1
  funext v
  by_cases hv : v ∈ i.val
  · obtain ⟨j, hj⟩ := order.surjective ⟨v, hv⟩
    rw [← show (order j).val = v from congrArg Subtype.val hj, physical_apply]
    refine Fin.cases ?_ (fun k => ?_) j
    · rw [show (radial p).1.1 0 = 0 from hr.1]
      exact ((OrientedTriangleChart.squareFace (facetOrder i order 0) u).2.2.2 _
        (Finset.notMem_erase _ _)).symm
    · change radialWeights p k.succ = _
      rw [hr.2, hw]
      have hn : (order k.succ).val ≠ (order 0).val :=
        fun h => Fin.succ_ne_zero k (order.injective (Subtype.ext h))
      have hm : (order k.succ).val ∈ facet i (order 0) :=
        Finset.mem_erase.mpr ⟨hn, (order k.succ).2⟩
      have he : (facetOrder i order 0).symm ⟨(order k.succ).val, hm⟩ = k := by
        apply (facetOrder i order 0).injective
        rw [Equiv.apply_symm_apply]
        apply Subtype.ext
        change (order k.succ).val = (order ((0 : Fin 4).succAbove k)).val
        rw [Fin.succAbove_zero]
      change 2 * ((q.1 k + 1 / 3) / 2) - 1 / 3 =
        FiniteSimplexBoundarySphere.zeroExtend _
          (squareSimplex (facetOrder i order 0) u).1 (order k.succ).val
      rw [FiniteSimplexBoundarySphere.zeroExtend]
      change _ = if h : (order k.succ).val ∈ facet i (order 0) then
        (squareSimplex (facetOrder i order 0) u).1 ⟨_, h⟩ else 0
      rw [dite_eq_left hm]
      change _ = q.1 ((facetOrder i order 0).symm ⟨_, hm⟩)
      rw [he]
      ring
  · have hleft := (faceCoordinateHomeomorph i.val (relabel i order (radial p).1)).2.2.2 v hv
    have hright := (OrientedTriangleChart.squareFace (facetOrder i order 0) u).2.2.2 v
      (fun h => hv (Finset.mem_erase.mp h).2)
    exact hleft.trans hright.symm

open CubeSphereWedge (loopClass postcomposeLoop quotientLoop descendLoop sphereHomotopyOfClass)
open CompactWedgeFiniteFactor (FamilyWedge point base)
open FiniteTwoSkeletonQuotient (core sphereBase EvaluatesOnCharts)
open FiniteConeUnionWedge (Collapse)

private abbrev Target (K B : PreAbstractSimplicialComplex V) :=
  FamilyWedge (FiniteTwoSkeletonQuotient.sphereBase (K := K) (B := B))

/-- Pull the actual attaching map back along the positive square patch of the
whole-boundary chart. -/
def oppositeAttachment
    (e : Collapse (core K B) ≃ₜ Target K B)
    (i : Tetrahedron K) (order : Fin 4 ≃ FaceIndex V i.val) : C(I^(Fin 2), Target K B) :=
  ⟨fun u => e (FiniteThreeSkeletonQuotient.attaching K B
      ⟨i, chart i order (sphereQuotient (oppositePatch u))⟩),
    e.continuous.comp ((FiniteThreeSkeletonQuotient.attaching K B).continuous.comp
      (continuous_sigmaMk.comp ((chart i order).continuous.comp
        (sphereQuotient.continuous.comp oppositePatch.continuous))))⟩

/-- A boundary-relative comparison from the actual face patch in the whole
chart to its compressed positive reference disk. -/
def oppositeAttachmentHomotopy
    {e : Collapse (core K B) ≃ₜ Target K B} (he : EvaluatesOnCharts e)
    (i : Tetrahedron K) (order : Fin 4 ≃ FaceIndex V i.val)
    (a b : I^(Fin 2)) (hab : ∀ j, a j < b j) :
    (oppositeAttachment e i order).HomotopyRel
      (CubeStripCompression.compressRectangle a b hab
        (TetrahedronFacePinch.faceLoop (B := B) i (orderedFaces i order) (order 0))).1
      (Cube.boundary (Fin 2)) := by
  let p := TetrahedronFacePinch.faceLoop (B := B) i (orderedFaces i order) (order 0)
  have hp : p.1 = oppositeAttachment e i order := by
    ext u
    change p u = e (FiniteThreeSkeletonQuotient.attaching K B
      ⟨i, chart i order (sphereQuotient (oppositePatch u))⟩)
    rw [chart_oppositePatch]
    exact TetrahedronFacePinch.faceLoop_apply he i (orderedFaces i order) (order 0) u
  exact (CubeStripCompression.rectangleHomotopy a b hab p).cast hp rfl

private abbrev FaceWedge (i : Tetrahedron K) := CubeSphereWedge.SphereWedge (FaceIndex V i.val)
private abbrev faceBase (i : Tetrahedron K) : FaceWedge i :=
  base (fun _ => CubeSphereWedge.sphereBase)

private theorem pinch_chart_base (i : Tetrahedron K) (order : Fin 4 ≃ FaceIndex V i.val) :
    TetrahedronFacePinch.pinch i (orderedFaces i order) (chart i order CubeSphereWedge.sphereBase) =
      faceBase i := by
  let v := order 1
  have hne : (order 0).val ≠ v.val := fun h => by
    have he : (0 : Fin 4) = 1 := order.injective (Subtype.ext h)
    exact (by decide : (0 : Fin 4) ≠ 1) he
  have hv : (order 0).val ∈ facet i v := Finset.mem_erase.mpr ⟨hne, (order 0).2⟩
  have hw : ∃ w : V, w ∈ facet i v ∧ w ≠ (order 0).val :=
    ⟨(order 2).val, Finset.mem_erase.mpr
      ⟨fun h => (by decide : (2 : Fin 4) ≠ 1) (order.injective (Subtype.ext h)), (order 2).2⟩,
      fun h => (by decide : (2 : Fin 4) ≠ 0) (order.injective (Subtype.ext h))⟩
  let x : FiniteSimplexBoundarySphere.AmbientFace (facet i v) := ⟨Pi.single (order 0).val 1,
    by
      rw [FiniteConeCollapse.faceSimplex_eq_convexHull]
      exact subset_convexHull ℝ _ ⟨(order 0).val, hv, rfl⟩⟩
  have he : chart i order CubeSphereWedge.sphereBase = facetChart i v x :=
    Subtype.ext (Subtype.ext (chart_base i order))
  obtain ⟨z, hz⟩ := (OrientedTriangleChart.squareFace (orderedFaces i order v)).surjective x
  have hzbd := (OrientedTriangleChart.squareFace_boundary (orderedFaces i order v) z).1 (by
    rw [hz]
    obtain ⟨w, hwv, hwo⟩ := hw
    refine ⟨w, hwv, ?_⟩
    change (Pi.single (order 0).val (1 : ℝ) : V → ℝ) w = 0
    rw [Pi.single_eq_of_ne hwo])
  rw [he, ← hz, TetrahedronFacePinch.pinch_apply_face]
  change point (fun _ => CubeSphereWedge.sphereBase) v (quotientLoop z) = _
  rw [GenLoop.boundary quotientLoop z hzbd]
  exact CompactWedgeFiniteFactor.point_base _ _

/-- The actual four-face pinch on the square quotient, based at vertex zero. -/
def chartedPinch (i : Tetrahedron K) (order : Fin 4 ≃ FaceIndex V i.val) :
    GenLoop (Fin 2) (FaceWedge i) (faceBase i) :=
  postcomposeLoop ((TetrahedronFacePinch.pinch i (orderedFaces i order)).comp
    ⟨chart i order, (chart i order).continuous⟩) (pinch_chart_base i order) quotientLoop

private def faceLoopWedge (i : Tetrahedron K)
    (p : FaceIndex V i.val → GenLoop (Fin 2) Sphere CubeSphereWedge.sphereBase) :
    C(FaceWedge i, FaceWedge i) :=
  CubeSphereWedge.descendWedge (fun _ => CubeSphereWedge.sphereBase)
    (fun v => (point (fun _ => CubeSphereWedge.sphereBase) v).comp (descendLoop (p v)))
    (fun v => by
      rw [ContinuousMap.comp_apply, CubeSphereWedge.descendLoop_base]
      exact CompactWedgeFiniteFactor.point_base _ _)

private theorem faceLoopWedge_base (i : Tetrahedron K)
    (p : FaceIndex V i.val → GenLoop (Fin 2) Sphere CubeSphereWedge.sphereBase) :
    faceLoopWedge i p (faceBase i) = faceBase i := by
  simp [faceLoopWedge, faceBase]

private def faceLoopWedgeHomotopy (i : Tetrahedron K)
    (p q : FaceIndex V i.val → GenLoop (Fin 2) Sphere CubeSphereWedge.sphereBase)
    (H : ∀ v, (p v).1.HomotopyRel (q v).1 (Cube.boundary (Fin 2))) :
    (faceLoopWedge i p).HomotopyRel (faceLoopWedge i q) {faceBase i} := by
  apply CubeSphereWedge.descendWedgeHomotopy (fun _ => CubeSphereWedge.sphereBase)
    (x := faceBase i) (faceLoopWedge_base i p) (faceLoopWedge_base i q)
  intro v
  let Hp := sphereHomotopyOfClass (x := CubeSphereWedge.sphereBase)
    (CubeSphereWedge.descendLoop_base (p v)) (CubeSphereWedge.descendLoop_base (q v))
    (show loopClass (p v) = loopClass (q v) from Quotient.sound ⟨H v⟩)
  apply (Hp.compContinuousMap (point (fun _ => CubeSphereWedge.sphereBase) v)).cast
  · ext z
    rfl
  · ext z
    rfl

/-- Compress each face into an independently prescribed rectangle in its
original ordered square coordinates. -/
def compressedWedge (i : Tetrahedron K)
    (a b : FaceIndex V i.val → I^(Fin 2)) (hab : ∀ v j, a v j < b v j) :
    C(FaceWedge i, FaceWedge i) :=
  faceLoopWedge i (fun v => CubeStripCompression.compressRectangle (a v) (b v) (hab v) quotientLoop)

/-- The simultaneous face compression fixes the wedge basepoint throughout. -/
def compressedWedgeHomotopy (i : Tetrahedron K)
    (a b : FaceIndex V i.val → I^(Fin 2)) (hab : ∀ v j, a v j < b v j) :
    (ContinuousMap.id (FaceWedge i)).HomotopyRel (compressedWedge i a b hab) {faceBase i} := by
  have h : faceLoopWedge i (fun _ => quotientLoop) = ContinuousMap.id (FaceWedge i) := by
    ext z
    refine Quotient.inductionOn z ?_
    rintro (w | ⟨v, w⟩)
    · cases w
      rfl
    · exact Quotient.inductionOn w (fun _ => rfl)
  exact (faceLoopWedgeHomotopy i _ _ (fun v =>
    CubeStripCompression.rectangleHomotopy (a v) (b v) (hab v) quotientLoop)).cast h rfl

/-- On each physical face the compressed pinch evaluates the exact rectangle
map of that face's sphere summand. -/
theorem compressedPinch_apply_face (i : Tetrahedron K) (order : Fin 4 ≃ FaceIndex V i.val)
    (a b : FaceIndex V i.val → I^(Fin 2)) (hab : ∀ v j, a v j < b v j)
    (v : FaceIndex V i.val) (z : I^(Fin 2)) :
    compressedWedge i a b hab (TetrahedronFacePinch.pinch i (orderedFaces i order)
      (facetChart i v (OrientedTriangleChart.squareFace (orderedFaces i order v) z))) =
      point (fun _ => CubeSphereWedge.sphereBase) v
        (CubeStripCompression.compressRectangle (a v) (b v) (hab v) quotientLoop z) := by
  rw [TetrahedronFacePinch.pinch_apply_face]
  rfl

/-- The four-face pinch in the whole-boundary chart is homotopic to the
physical pinch with all four face maps explicitly compressed. -/
def chartedPinchCompression (i : Tetrahedron K) (order : Fin 4 ≃ FaceIndex V i.val)
    (a b : FaceIndex V i.val → I^(Fin 2)) (hab : ∀ v j, a v j < b v j) :
    (chartedPinch i order).1.HomotopyRel
      ((compressedWedge i a b hab).comp (chartedPinch i order).1) (Cube.boundary (Fin 2)) := by
  let H := compressedWedgeHomotopy i a b hab
  let p := chartedPinch i order
  exact
    { toFun := fun w => H (w.1, p w.2)
      continuous_toFun := H.continuous.comp (continuous_fst.prodMk
        (p.1.continuous.comp continuous_snd))
      map_zero_left := fun z => H.apply_zero (p z)
      map_one_left := fun z => H.apply_one (p z)
      prop' := fun t z hz => H.eq_fst t (by rw [GenLoop.boundary p z hz]; exact Set.mem_singleton _) }

private def edgeWeights (j : Fin 3) (t : ℝ) : Fin 3 → ℝ :=
  ![![0, t, 1 - t], ![t, 0, 1 - t], ![t, 1 - t, 0]] j

private theorem edgeWeights_zero (j : Fin 3) (t : ℝ) : edgeWeights j t j = 0 := by
  fin_cases j <;> rfl

/-- Parameter coordinates in the annulus of the ordered triangle. Here `s`
is the weight of vertex zero and `t` divides the remaining mass between the
two non-omitted vertices in increasing order. -/
def fanCoordinates (j : Fin 3) (s t : ℝ) (k : Fin 3) : ℝ :=
  (1 - s) / 6 + (1 + s) / 2 * edgeWeights j t k

private def fanTriangle (j : Fin 3) (s t : I) : Triangle :=
  ⟨WithLp.toLp 2 (fanCoordinates j s t), by
    intro k
    apply add_nonneg (by linarith [s.2.2])
    apply mul_nonneg (by linarith [s.2.1])
    fin_cases j <;> fin_cases k <;> simp [edgeWeights] <;> linarith [t.2.1, t.2.2],
    by
      change ∑ k, fanCoordinates j s t k = 1
      rw [Fin.sum_univ_three]
      fin_cases j <;> simp [fanCoordinates, edgeWeights] <;> ring⟩

/-- The square parameters of each outer face use the original order and keep
the prescribed weight of vertex zero. -/
def fanPatch (j : Fin 3) (s t : I) : I^(Fin 2) :=
  (squareSimplex (Equiv.refl (Fin 3))).symm (fanTriangle j s t)

/-- The three outer patches evaluate at the exact original barycentric
coordinates, including their edges and their common vertex. -/
theorem chart_fanPatch (i : Tetrahedron K) (order : Fin 4 ≃ FaceIndex V i.val)
    (j : Fin 3) (s t : I) :
    (chart i order (sphereQuotient (fanPatch j s t))).1.1 (order 0).val = s ∧
      ∀ k : Fin 3, (chart i order (sphereQuotient (fanPatch j s t))).1.1
        (order k.succ).val = (1 - (s : ℝ)) * edgeWeights j t k := by
  let p := fanTriangle j s t
  let m : ℝ := (1 - (s : ℝ)) / 6
  have hm : minCoord p = m := by
    apply minimum_eq_of_bounds
    · intro k
      change m ≤ m + (1 + (s : ℝ)) / 2 * edgeWeights j t k
      have hn : 0 ≤ edgeWeights j t k := by
        fin_cases j <;> fin_cases k <;> simp [edgeWeights] <;> linarith [t.2.1, t.2.2]
      linarith [mul_nonneg (by linarith [s.2.1] : 0 ≤ (1 + (s : ℝ)) / 2) hn]
    · refine ⟨j, ?_⟩
      change m + (1 + (s : ℝ)) / 2 * edgeWeights j t j = m
      rw [edgeWeights_zero, mul_zero, add_zero]
  have hout := radialWeights_outer p (by rw [hm]; dsimp [m]; linarith [s.2.1])
  have hcoord (k : Fin 4) :
      (chart i order (sphereQuotient (fanPatch j s t))).1.1 (order k).val = radialWeights p k := by
    change (physical i order (radial (squareSimplex (Equiv.refl (Fin 3))
      ((squareSimplex (Equiv.refl (Fin 3))).symm p)))).1.1 (order k).val = _
    rw [Homeomorph.apply_symm_apply, physical_apply]
    rfl
  constructor
  · rw [hcoord, hout.1, hm]
    dsimp [m]
    ring
  · intro k
    rw [hcoord, hout.2, hm]
    change _ * (m + (1 + (s : ℝ)) / 2 * edgeWeights j t k - m) = _
    rw [add_sub_cancel_left]
    have hden : 1 - 3 * m = (1 + (s : ℝ)) / 2 := by dsimp [m]; ring
    rw [hden, ← mul_assoc, div_mul_cancel₀ _ (by linarith [s.2.1])]
    congr 1
    dsimp [m]
    ring

/-- The half of each outer fan with angular coordinate between one half and
one, parametrized by the radial and transverse coordinates of a square. -/
def halfFanPatch (j : Fin 3) (u : I^(Fin 2)) : I^(Fin 2) :=
  fanPatch j (unitInterval.symm (u 0))
    (unitInterval.symm ⟨(u 1 : ℝ) / 2, by
      constructor <;> linarith [(u 1).2.1, (u 1).2.2]⟩)

private def halfFanReference (u : I^(Fin 2)) : I^(Fin 2) :=
  ![u 0, ⟨(u 0 : ℝ) * (u 1 : ℝ), mul_nonneg (u 0).2.1 (u 1).2.1,
    (mul_le_of_le_one_right (u 0).2.1 (u 1).2.2).trans (u 0).2.2⟩]

private theorem halfFanReference_weights (u : I^(Fin 2)) :
    (squareSimplex (Equiv.refl (Fin 3)) (halfFanReference u)).1 =
      WithLp.toLp 2 (![1 - (u 0 : ℝ), (u 0 : ℝ) - (u 0 : ℝ) * (u 1 : ℝ) / 2,
        (u 0 : ℝ) * (u 1 : ℝ) / 2] : Fin 3 → ℝ) := by
  ext k
  have h : (u 0 : ℝ) * (u 1 : ℝ) ≤ u 0 := mul_le_of_le_one_right (u 0).2.1 (u 1).2.2
  fin_cases k
  · change 1 - max (u 0 : ℝ) ((u 0 : ℝ) * (u 1 : ℝ)) = _
    rw [max_eq_left h]
    rfl
  · change (u 0 : ℝ) - min (u 0 : ℝ) ((u 0 : ℝ) * (u 1 : ℝ)) / 2 = _
    rw [min_eq_right h]
    rfl
  · change (u 0 : ℝ) * (u 1 : ℝ) - min (u 0 : ℝ) ((u 0 : ℝ) * (u 1 : ℝ)) / 2 =
      (u 0 : ℝ) * (u 1 : ℝ) / 2
    rw [min_eq_right h]
    ring

private theorem chart_halfFanPatch (i : Tetrahedron K) (order : Fin 4 ≃ FaceIndex V i.val)
    (j : Fin 3) (u : I^(Fin 2)) :
    chart i order (sphereQuotient (halfFanPatch j u)) =
      facetChart i (order j.succ)
        (OrientedTriangleChart.squareFace (orderedFaces i order (order j.succ))
          (halfFanReference u)) := by
  rw [orderedFaces_apply_order]
  let z := halfFanReference u
  let s := unitInterval.symm (u 0)
  let t := unitInterval.symm (⟨(u 1 : ℝ) / 2, by
    constructor <;> linarith [(u 1).2.1, (u 1).2.2]⟩ : I)
  have h := chart_fanPatch i order j s t
  apply Subtype.ext
  apply Subtype.ext
  funext v
  change (chart i order (sphereQuotient (fanPatch j s t))).1.1 v =
    (OrientedTriangleChart.squareFace (facetOrder i order j.succ) z).1 v
  by_cases hv : v ∈ facet i (order j.succ)
  · obtain ⟨k, hk⟩ := (facetOrder i order j.succ).surjective ⟨v, hv⟩
    have hv' : (order (j.succ.succAbove k)).val = v := congrArg Subtype.val hk
    rw [← hv']
    have hcoord :
        (OrientedTriangleChart.squareFace (facetOrder i order j.succ) z).1
          (order (j.succ.succAbove k)).val =
        (squareSimplex (Equiv.refl (Fin 3)) z).1 k := by
      have hm : (order (j.succ.succAbove k)).val ∈ facet i (order j.succ) := hv' ▸ hv
      change FiniteSimplexBoundarySphere.zeroExtend _
        (squareSimplex (facetOrder i order j.succ) z).1 _ = _
      rw [FiniteSimplexBoundarySphere.zeroExtend]
      change (if h : (order (j.succ.succAbove k)).val ∈ facet i (order j.succ) then
        (squareSimplex (facetOrder i order j.succ) z).1 ⟨_, h⟩ else 0) = _
      rw [dite_eq_left hm]
      have he : (facetOrder i order j.succ).symm ⟨_, hm⟩ = k :=
        (facetOrder i order j.succ).symm_apply_apply k
      change (squareSimplex (Equiv.refl (Fin 3)) z).1
        ((facetOrder i order j.succ).symm ⟨_, hm⟩) = _
      rw [he]
    rw [hcoord, halfFanReference_weights]
    have s_val : (s : ℝ) = 1 - (u 0 : ℝ) := rfl
    have t_val : (t : ℝ) = 1 - (u 1 : ℝ) / 2 := rfl
    fin_cases j <;> fin_cases k
    · change (chart i order (sphereQuotient (fanPatch 0 s t))).1.1 (order 0).val =
        1 - (u 0 : ℝ)
      exact h.1.trans s_val
    · change (chart i order (sphereQuotient (fanPatch 0 s t))).1.1 (order (1 : Fin 3).succ).val =
        (u 0 : ℝ) - (u 0 : ℝ) * (u 1 : ℝ) / 2
      refine (h.2 (1 : Fin 3)).trans ?_
      rw [s_val, t_val]
      change (1 - (1 - (u 0 : ℝ))) * (1 - (u 1 : ℝ) / 2) = _
      ring
    · change (chart i order (sphereQuotient (fanPatch 0 s t))).1.1 (order (2 : Fin 3).succ).val =
        (u 0 : ℝ) * (u 1 : ℝ) / 2
      refine (h.2 (2 : Fin 3)).trans ?_
      rw [s_val, t_val]
      change (1 - (1 - (u 0 : ℝ))) * (1 - (1 - (u 1 : ℝ) / 2)) = _
      ring
    · change (chart i order (sphereQuotient (fanPatch 1 s t))).1.1 (order 0).val =
        1 - (u 0 : ℝ)
      exact h.1.trans s_val
    · change (chart i order (sphereQuotient (fanPatch 1 s t))).1.1 (order (0 : Fin 3).succ).val =
        (u 0 : ℝ) - (u 0 : ℝ) * (u 1 : ℝ) / 2
      refine (h.2 (0 : Fin 3)).trans ?_
      rw [s_val, t_val]
      change (1 - (1 - (u 0 : ℝ))) * (1 - (u 1 : ℝ) / 2) = _
      ring
    · change (chart i order (sphereQuotient (fanPatch 1 s t))).1.1 (order (2 : Fin 3).succ).val =
        (u 0 : ℝ) * (u 1 : ℝ) / 2
      refine (h.2 (2 : Fin 3)).trans ?_
      rw [s_val, t_val]
      change (1 - (1 - (u 0 : ℝ))) * (1 - (1 - (u 1 : ℝ) / 2)) = _
      ring
    · change (chart i order (sphereQuotient (fanPatch 2 s t))).1.1 (order 0).val =
        1 - (u 0 : ℝ)
      exact h.1.trans s_val
    · change (chart i order (sphereQuotient (fanPatch 2 s t))).1.1 (order (0 : Fin 3).succ).val =
        (u 0 : ℝ) - (u 0 : ℝ) * (u 1 : ℝ) / 2
      refine (h.2 (0 : Fin 3)).trans ?_
      rw [s_val, t_val]
      change (1 - (1 - (u 0 : ℝ))) * (1 - (u 1 : ℝ) / 2) = _
      ring
    · change (chart i order (sphereQuotient (fanPatch 2 s t))).1.1 (order (1 : Fin 3).succ).val =
        (u 0 : ℝ) * (u 1 : ℝ) / 2
      refine (h.2 (1 : Fin 3)).trans ?_
      rw [s_val, t_val]
      change (1 - (1 - (u 0 : ℝ))) * (1 - (1 - (u 1 : ℝ) / 2)) = _
      ring
  · rw [(OrientedTriangleChart.squareFace (facetOrder i order j.succ) z).2.2.2 v hv]
    by_cases hi : v ∈ i.val
    · have he : v = (order j.succ).val := by
        by_contra hn
        exact hv (Finset.mem_erase.mpr ⟨hn, hi⟩)
      rw [he, h.2, edgeWeights_zero, mul_zero]
    · let e := squareSimplex (Equiv.refl (Fin 3))
      change (physical i order (radial (e (e.symm (fanTriangle j s t))))).1.1 v = 0
      rw [e.apply_symm_apply]
      exact (faceCoordinateHomeomorph i.val
        (relabel i order (radial (fanTriangle j s t)).1)).2.2.2 v hi

open CubeStripCompression (rowScaledRectangle rowScaledRectangleHomotopy
  triangularRowScale le_triangularRowScale rowScaledRectangle_apply_triangular)

/-- Rescale the transverse rows of each compressed face in its own ordered
square. The same wedge basepoint is used on all face boundaries. -/
def rowScaledWedge (i : Tetrahedron K)
    (a b : FaceIndex V i.val → I^(Fin 2)) (hab : ∀ v j, a v j < b v j)
    (scale : FaceIndex V i.val → C(I, ℝ)) (hscale : ∀ v r, (b v 1 : ℝ) ≤ scale v r) :
    C(FaceWedge i, FaceWedge i) :=
  faceLoopWedge i (fun v => rowScaledRectangle (a v) (b v) (hab v) (scale v) (hscale v) quotientLoop)

/-- Simultaneously straighten the compressed face maps in their local fan
coordinates through a homotopy relative to the whole square boundary. -/
def chartedPinchRowHomotopy (i : Tetrahedron K) (order : Fin 4 ≃ FaceIndex V i.val)
    (a b : FaceIndex V i.val → I^(Fin 2)) (hab : ∀ v j, a v j < b v j)
    (scale : FaceIndex V i.val → C(I, ℝ)) (hscale : ∀ v r, (b v 1 : ℝ) ≤ scale v r) :
    ((compressedWedge i a b hab).comp (chartedPinch i order).1).HomotopyRel
      ((rowScaledWedge i a b hab scale hscale).comp (chartedPinch i order).1)
      (Cube.boundary (Fin 2)) := by
  let H := faceLoopWedgeHomotopy i _ _ (fun v =>
    rowScaledRectangleHomotopy (a v) (b v) (hab v) (scale v) (hscale v) quotientLoop)
  let p := chartedPinch i order
  exact
    { toFun := fun w => H (w.1, p w.2)
      continuous_toFun := H.continuous.comp (continuous_fst.prodMk
        (p.1.continuous.comp continuous_snd))
      map_zero_left := fun z => H.apply_zero (p z)
      map_one_left := fun z => H.apply_one (p z)
      prop' := fun t z hz => H.eq_fst t (by rw [GenLoop.boundary p z hz]; exact Set.mem_singleton _) }

/-- The endpoint of the simultaneous homotopy is an exact rectangle in each
outer half-fan's coordinates when the selected row scale is reciprocal. -/
theorem rowScaledPinch_apply_halfFan (i : Tetrahedron K) (order : Fin 4 ≃ FaceIndex V i.val)
    (a b : FaceIndex V i.val → I^(Fin 2)) (hab : ∀ v j, a v j < b v j)
    (scale : FaceIndex V i.val → C(I, ℝ)) (hscale : ∀ v r, (b v 1 : ℝ) ≤ scale v r)
    (j : Fin 3) (u : I^(Fin 2)) (a' b' : I^(Fin 2)) (hab' : ∀ k, a' k < b' k)
    (hc : 0 < (a (order j.succ) 0 : ℝ)) (hb : (b (order j.succ) 1 : ℝ) ≤ a (order j.succ) 0)
    (hs : scale (order j.succ) = triangularRowScale (a (order j.succ) 0) hc)
    (ha₀ : a' 0 = a (order j.succ) 0) (hb₀ : b' 0 = b (order j.succ) 0)
    (ha₁ : (a (order j.succ) 1 : ℝ) = (a (order j.succ) 0 : ℝ) * (a' 1 : ℝ))
    (hb₁ : (b (order j.succ) 1 : ℝ) = (a (order j.succ) 0 : ℝ) * (b' 1 : ℝ)) :
    rowScaledWedge i a b hab scale hscale (chartedPinch i order (halfFanPatch j u)) =
      point (fun _ => CubeSphereWedge.sphereBase) (order j.succ)
        (CubeStripCompression.compressRectangle a' b' hab' quotientLoop u) := by
  change rowScaledWedge i a b hab scale hscale (TetrahedronFacePinch.pinch i (orderedFaces i order)
    (chart i order (sphereQuotient (halfFanPatch j u)))) = _
  rw [chart_halfFanPatch, TetrahedronFacePinch.pinch_apply_face]
  let v := order j.succ
  change point (fun _ => CubeSphereWedge.sphereBase) v
    (rowScaledRectangle (a v) (b v) (hab v) (scale v) (hscale v) quotientLoop
      (halfFanReference u)) = _
  apply congrArg (point (fun _ => CubeSphereWedge.sphereBase) v)
  have compare (l : C(I, ℝ)) (hl : ∀ r, (b v 1 : ℝ) ≤ l r)
      (he : l = triangularRowScale (a v 0) hc) :
      rowScaledRectangle (a v) (b v) (hab v) l hl quotientLoop (halfFanReference u) =
        CubeStripCompression.compressRectangle a' b' hab' quotientLoop u := by
    subst l
    exact rowScaledRectangle_apply_triangular (a v) (b v) a' b' (hab v) hab' hc hb
      ha₀ hb₀ ha₁ hb₁ quotientLoop (halfFanReference u) u rfl rfl
  exact compare _ _ hs

private def fraction (n d : ℕ) (h : n ≤ d) : I :=
  ⟨(n : ℝ) / d, div_nonneg (by positivity) (by positivity),
    div_le_one_of_le₀ (by exact_mod_cast h) (by positivity)⟩

private def patchLower : I^(Fin 2) := ![fraction 1 4 (by decide), fraction 1 16 (by decide)]
private def patchUpper : I^(Fin 2) := ![fraction 1 2 (by decide), fraction 1 8 (by decide)]
private def fanLower : I^(Fin 2) := fun _ => fraction 1 4 (by decide)
private def fanUpper : I^(Fin 2) := fun _ => fraction 1 2 (by decide)

private theorem patch_lt (k : Fin 2) : patchLower k < patchUpper k := by
  change (patchLower k : ℝ) < patchUpper k
  fin_cases k <;> norm_num [patchLower, patchUpper, fraction]

private theorem fan_lt (k : Fin 2) : fanLower k < fanUpper k := by
  change (fanLower k : ℝ) < fanUpper k
  norm_num [fanLower, fanUpper, fraction]

private theorem patchLower_pos : 0 < (patchLower 0 : ℝ) := by
  norm_num [patchLower, fraction]

private theorem patchUpper_le : (patchUpper 1 : ℝ) ≤ patchLower 0 := by
  norm_num [patchUpper, patchLower, fraction]

private def patchScale (i : Tetrahedron K) (order : Fin 4 ≃ FaceIndex V i.val)
    (v : FaceIndex V i.val) : C(I, ℝ) :=
  if v = order 0 then ContinuousMap.const _ 1 else triangularRowScale (patchLower 0) patchLower_pos

private theorem patchScale_le (i : Tetrahedron K) (order : Fin 4 ≃ FaceIndex V i.val)
    (v : FaceIndex V i.val) (r : I) : (patchUpper 1 : ℝ) ≤ patchScale i order v r := by
  by_cases h : v = order 0
  · simpa [patchScale, h] using (patchUpper 1).2.2
  · simp only [patchScale, ite_eq_right h]
    exact patchUpper_le.trans (le_triangularRowScale _ patchLower_pos r)

/-- A single representative with the three outer face maps straightened in
their half-fan squares and with ordinary compression on the opposite face. -/
def straightenedPinch (i : Tetrahedron K) (order : Fin 4 ≃ FaceIndex V i.val) :
    GenLoop (Fin 2) (FaceWedge i) (faceBase i) := by
  refine postcomposeLoop (rowScaledWedge i (fun _ => patchLower) (fun _ => patchUpper)
    (fun _ => patch_lt) (patchScale i order) (patchScale_le i order)) ?_ (chartedPinch i order)
  exact faceLoopWedge_base i _

/-- The explicit half-fan representative has the boundary-relative class of
the original charted pinch. -/
theorem straightenedPinch_class (i : Tetrahedron K) (order : Fin 4 ≃ FaceIndex V i.val) :
    loopClass (chartedPinch i order) = loopClass (straightenedPinch i order) := by
  apply Quotient.sound
  exact ⟨(chartedPinchCompression i order _ _ (fun _ => patch_lt)).trans
    (chartedPinchRowHomotopy i order _ _ (fun _ => patch_lt)
      (patchScale i order) (patchScale_le i order))⟩

/-- In every outer half-fan the single straightened map is the reference
quotient loop compressed to the concrete rectangle `[1/4, 1/2]²`. -/
theorem straightenedPinch_apply_halfFan (i : Tetrahedron K)
    (order : Fin 4 ≃ FaceIndex V i.val) (j : Fin 3) (u : I^(Fin 2)) :
    straightenedPinch i order (halfFanPatch j u) =
      point (fun _ => CubeSphereWedge.sphereBase) (order j.succ)
        (CubeStripCompression.compressRectangle fanLower fanUpper fan_lt quotientLoop u) := by
  apply rowScaledPinch_apply_halfFan i order _ _ (fun _ => patch_lt) (patchScale i order)
    (patchScale_le i order) j u _ _ fan_lt patchLower_pos patchUpper_le
  · simp [patchScale, Fin.succ_ne_zero]
  · rfl
  · rfl
  · norm_num [patchLower, fanLower, fraction]
  · norm_num [patchUpper, patchLower, fanUpper, fraction]

/-- On the positive opposite patch the same representative still reads the
original ordered face in its compressed reference rectangle. -/
theorem straightenedPinch_apply_opposite (i : Tetrahedron K)
    (order : Fin 4 ≃ FaceIndex V i.val) (u : I^(Fin 2)) :
    straightenedPinch i order (oppositePatch u) =
      point (fun _ => CubeSphereWedge.sphereBase) (order 0)
        (CubeStripCompression.compressRectangle patchLower patchUpper patch_lt quotientLoop u) := by
  change rowScaledWedge i (fun _ => patchLower) (fun _ => patchUpper) (fun _ => patch_lt)
    (patchScale i order) (patchScale_le i order) (TetrahedronFacePinch.pinch i (orderedFaces i order)
      (chart i order (sphereQuotient (oppositePatch u)))) = _
  rw [chart_oppositePatch, TetrahedronFacePinch.pinch_apply_face]
  change point (fun _ => CubeSphereWedge.sphereBase) (order 0)
    (rowScaledRectangle patchLower patchUpper patch_lt (patchScale i order (order 0))
      (patchScale_le i order (order 0)) quotientLoop u) = _
  apply congrArg (point (fun _ => CubeSphereWedge.sphereBase) (order 0))
  have he : patchScale i order (order 0) = ContinuousMap.const _ 1 := by simp [patchScale]
  have compare (l : C(I, ℝ)) (hl : ∀ r, (patchUpper 1 : ℝ) ≤ l r)
      (h : l = ContinuousMap.const _ 1) :
      rowScaledRectangle patchLower patchUpper patch_lt l hl quotientLoop u =
        CubeStripCompression.compressRectangle patchLower patchUpper patch_lt quotientLoop u := by
    subst l
    exact CubeStripCompression.rowScaledRectangle_one _ _ _ _ _ _
  exact compare _ _ he

/-- The straightened loop after retaining the surviving physical faces. -/
def straightenedAttachment (i : Tetrahedron K) (order : Fin 4 ≃ FaceIndex V i.val) :
    GenLoop (Fin 2) (Target K B) (base sphereBase) :=
  postcomposeLoop (TetrahedronFacePinch.toTriangleWedge i (orderedFaces i order))
    (by simp [TetrahedronFacePinch.toTriangleWedge, faceBase]) (straightenedPinch i order)

/-- The original attaching map in the boundary chart is homotopic relative
to the square rim to the representative with the three outer rows straightened. -/
def attachmentStraightening
    {e : Collapse (core K B) ≃ₜ Target K B} (he : EvaluatesOnCharts e)
    (i : Tetrahedron K) (order : Fin 4 ≃ FaceIndex V i.val) :
    (ContinuousMap.comp ⟨e, e.continuous⟩
      ((FiniteThreeSkeletonQuotient.attaching K B).comp
        ⟨fun u => ⟨i, chart i order (sphereQuotient u)⟩,
          continuous_sigmaMk.comp ((chart i order).continuous.comp sphereQuotient.continuous)⟩)).HomotopyRel (straightenedAttachment (B := B) i order).1 (Cube.boundary (Fin 2)) := by
  let f := TetrahedronFacePinch.toTriangleWedge (B := B) i (orderedFaces i order)
  let H := (chartedPinchCompression i order _ _ (fun _ => patch_lt)).trans
    (chartedPinchRowHomotopy i order _ _ (fun _ => patch_lt)
      (patchScale i order) (patchScale_le i order))
  apply (H.compContinuousMap f).cast
  · ext u
    exact (TetrahedronFacePinch.attaching_eq_pinch he i (orderedFaces i order)
      (chart i order (sphereQuotient u))).symm
  · rfl

private theorem straightenedPinch_apply_face (i : Tetrahedron K)
    (order : Fin 4 ≃ FaceIndex V i.val) (v : FaceIndex V i.val) (z u : I^(Fin 2))
    (h : chart i order (sphereQuotient z) =
      facetChart i v (OrientedTriangleChart.squareFace (orderedFaces i order v) u)) :
    straightenedPinch i order z =
      point (fun _ => CubeSphereWedge.sphereBase) v
        (rowScaledRectangle patchLower patchUpper patch_lt (patchScale i order v)
          (patchScale_le i order v) quotientLoop u) := by
  change rowScaledWedge i (fun _ => patchLower) (fun _ => patchUpper) (fun _ => patch_lt)
    (patchScale i order) (patchScale_le i order) (TetrahedronFacePinch.pinch i
      (orderedFaces i order) (chart i order (sphereQuotient z))) = _
  rw [h, TetrahedronFacePinch.pinch_apply_face]
  rfl

private theorem chart_face_exists (i : Tetrahedron K) (order : Fin 4 ≃ FaceIndex V i.val)
    (z : I^(Fin 2)) : ∃ v u, chart i order (sphereQuotient z) =
      facetChart i v (OrientedTriangleChart.squareFace (orderedFaces i order v) u) := by
  let p := chart i order (sphereQuotient z)
  obtain ⟨s, hs, hp⟩ := (realization_mem_iff _ _).mp p.property
  have hproper := ((mem_boundary i s).mp hs).1
  obtain ⟨v, hvi, hvs⟩ := Finset.exists_of_ssubset hproper
  let w : FaceIndex V i.val := ⟨v, hvi⟩
  let q : FiniteSimplexBoundarySphere.AmbientFace (facet i w) :=
    ⟨p.val.val, hp.1, hp.2.1, fun k hk => hp.2.2 k (fun h =>
      hk (Finset.mem_erase.mpr ⟨fun he => hvs (by simpa only [he] using h),
        hproper.subset h⟩))⟩
  obtain ⟨u, hu⟩ := (OrientedTriangleChart.squareFace (orderedFaces i order w)).surjective q
  refine ⟨w, u, ?_⟩
  rw [hu]
  exact Subtype.ext (Subtype.ext rfl)

private theorem eq_of_chart_eq_of_ne_base (i : Tetrahedron K)
    (order : Fin 4 ≃ FaceIndex V i.val) {z w : I^(Fin 2)}
    (hz : straightenedPinch i order z ≠ faceBase i)
    (h : chart i order (sphereQuotient z) = chart i order (sphereQuotient w)) : z = w := by
  rcases (squareBoundaryMap_fibers i order z w).1 h with he | ⟨he, _⟩
  · exact he
  · exact (hz (GenLoop.boundary _ _ he)).elim

private theorem mem_opposite_or_halfFan (i : Tetrahedron K)
    (order : Fin 4 ≃ FaceIndex V i.val) (z : I^(Fin 2))
    (hz : straightenedPinch i order z ≠ faceBase i) :
    (∃ u, z = oppositePatch u ∧ (∀ k, patchLower k < u k ∧ u k < patchUpper k)) ∨
      ∃ j u, z = halfFanPatch j u ∧ (∀ k, fanLower k < u k ∧ u k < fanUpper k) := by
  obtain ⟨v, w, hw⟩ := chart_face_exists i order z
  obtain ⟨k, rfl⟩ := order.surjective v
  have he := straightenedPinch_apply_face i order _ z w hw
  have hs := CubeStripCompression.rowScaledRectangle_of_ne_base _ _ patch_lt
    (patchScale i order (order k)) (patchScale_le i order _) quotientLoop w (by
      intro h
      apply hz
      rw [he, h, CompactWedgeFiniteFactor.point_base])
  revert hw hs
  refine Fin.cases ?_ (fun j => ?_) k
  · intro hw hs
    have hscale : patchScale i order (order 0) (w 0) = 1 := by simp [patchScale]
    rw [hscale, one_mul] at hs
    exact Or.inl ⟨w, eq_of_chart_eq_of_ne_base i order hz
      (hw.trans (chart_oppositePatch i order w).symm), fun a => by
        fin_cases a
        · exact ⟨hs.1, hs.2.1⟩
        · exact hs.2.2⟩
  · intro hw hs
    have ha : (patchLower 0 : ℝ) = 1 / 4 := by norm_num [patchLower, fraction]
    have hr : (1 / 4 : ℝ) < w 0 := by rw [← ha]; exact hs.1
    have hscale : patchScale i order (order j.succ) (w 0) = (1 / 4 : ℝ) / w 0 := by
      simp only [patchScale, order.injective.eq_iff, Fin.succ_ne_zero, ite_false]
      change (patchLower 0 : ℝ) / max (patchLower 0 : ℝ) (w 0 : ℝ) = _
      rw [ha, max_eq_right hr.le]
    rw [hscale] at hs
    let r : ℝ := w 0
    have hrpos : 0 < r := by dsimp [r]; linarith
    have hl : (1 / 4 : ℝ) < (w 1 : ℝ) / r := by
      have h := hs.2.2.1
      norm_num [patchLower, fraction] at h
      change (1 / 16 : ℝ) < (1 / 4) / r * (w 1 : ℝ) at h
      have hf : (1 / 4 : ℝ) / r * w 1 = (1 / 4 : ℝ) * ((w 1 : ℝ) / r) := by ring
      rw [hf] at h
      linarith
    have hh : (w 1 : ℝ) / r < (1 / 2 : ℝ) := by
      have h := hs.2.2.2
      norm_num [patchUpper, fraction] at h
      change (1 / 4 : ℝ) / r * (w 1 : ℝ) < 1 / 8 at h
      have hf : (1 / 4 : ℝ) / r * w 1 = (1 / 4 : ℝ) * ((w 1 : ℝ) / r) := by ring
      rw [hf] at h
      linarith
    let u : I^(Fin 2) := ![w 0, ⟨(w 1 : ℝ) / r, by linarith, by linarith⟩]
    have hu : halfFanReference u = w := by
      funext a
      apply Subtype.ext
      fin_cases a
      · rfl
      · change r * ((w 1 : ℝ) / r) = _
        exact mul_div_cancel₀ _ hrpos.ne'
    refine Or.inr ⟨j, u, eq_of_chart_eq_of_ne_base i order hz ?_, ?_⟩
    · rw [chart_halfFanPatch, hu]
      exact hw
    · intro a
      fin_cases a
      · exact ⟨hs.1, hs.2.1⟩
      · constructor
        · change (fanLower 1 : ℝ) < (w 1 : ℝ) / r
          simpa [fanLower, fraction] using hl
        · change (w 1 : ℝ) / r < (fanUpper 1 : ℝ)
          simpa [fanUpper, fraction] using hh

private theorem halfFanPatch_coordinates (j : Fin 3) (u : I^(Fin 2)) :
    (halfFanPatch j u 0 : ℝ) =
      ![1 - (u 0 : ℝ) / 6, (u 0 : ℝ) / 3,
        (u 0 : ℝ) / 3 + (1 - (u 0 : ℝ) / 2) * (u 1 : ℝ) / 2] j ∧
    (halfFanPatch j u 1 : ℝ) =
      ![(u 0 : ℝ) / 3 + (1 - (u 0 : ℝ) / 2) * (u 1 : ℝ),
        (u 0 : ℝ) / 3 + (1 - (u 0 : ℝ) / 2) * (u 1 : ℝ) / 2, (u 0 : ℝ) / 3] j := by
  let m : ℝ := (u 0 : ℝ) / 6
  let a : ℝ := 1 - (u 0 : ℝ) / 2
  let b : ℝ := (u 1 : ℝ) / 2
  have ha : 0 ≤ a := by dsimp [a]; linarith [(u 0).2.2]
  have hb : 0 ≤ b := div_nonneg (u 1).2.1 (by norm_num)
  have hb' : b ≤ 1 - b := by dsimp [b]; linarith [(u 1).2.2]
  have hlow : m ≤ m + a * b := le_add_of_nonneg_right (mul_nonneg ha hb)
  have hhigh : m + a * b ≤ m + a * (1 - b) := by gcongr
  have h (k : Fin 2) :
      (halfFanPatch j u k : ℝ) = fanCoordinates j (1 - (u 0 : ℝ)) (1 - b) k.succ +
        min (fanCoordinates j (1 - (u 0 : ℝ)) (1 - b) 1)
          (fanCoordinates j (1 - (u 0 : ℝ)) (1 - b) 2) := rfl
  rw [h 0, h 1]
  have hcoord (k : Fin 3) :
      fanCoordinates j (1 - (u 0 : ℝ)) (1 - b) k = m + a * edgeWeights j (1 - b) k := by
    unfold fanCoordinates m a
    ring
  simp only [hcoord]
  fin_cases j
  · simp [edgeWeights, min_eq_right hhigh, m, a, b]
    constructor <;> ring
  · simp [edgeWeights, min_eq_left hlow, m, a, b]
    constructor <;> ring
  · simp [edgeWeights, min_eq_right hlow, m, a, b]
    constructor <;> ring

private def bandLeft : Fin 4 → ℝ := ![2 / 5, 3 / 4, 0, 3 / 16]
private def bandRight : Fin 4 → ℝ := ![3 / 4, 1, 3 / 16, 2 / 5]

private theorem halfFanPatch_mem_band (j : Fin 3) (u : I^(Fin 2))
    (hu : ∀ k, fanLower k < u k ∧ u k < fanUpper k) :
    (halfFanPatch j u 0 : ℝ) ∈ Ioo (bandLeft j.succ) (bandRight j.succ) := by
  have h₀l : (1 / 4 : ℝ) < u 0 := by
    simpa [fanLower, fraction] using (show (fanLower 0 : ℝ) < u 0 from (hu 0).1)
  have h₀r : (u 0 : ℝ) < 1 / 2 := by
    simpa [fanUpper, fraction] using (show (u 0 : ℝ) < fanUpper 0 from (hu 0).2)
  have h₁l : (1 / 4 : ℝ) < u 1 := by
    simpa [fanLower, fraction] using (show (fanLower 1 : ℝ) < u 1 from (hu 1).1)
  have h₁r : (u 1 : ℝ) < 1 / 2 := by
    simpa [fanUpper, fraction] using (show (u 1 : ℝ) < fanUpper 1 from (hu 1).2)
  have hpos : 0 ≤ 1 - (u 0 : ℝ) / 2 := by linarith
  have hl := mul_le_mul_of_nonneg_left h₁l.le hpos
  have hh := mul_le_mul_of_nonneg_left h₁r.le hpos
  rw [(halfFanPatch_coordinates j u).1]
  fin_cases j <;> norm_num [bandLeft, bandRight, Set.mem_Ioo] <;>
    constructor <;> first | linarith | exact (show (0 : ℝ) < u 0 by linarith)

private theorem oppositePatch_mem_band (u : I^(Fin 2))
    (hu : ∀ k, patchLower k < u k ∧ u k < patchUpper k) :
    (oppositePatch u 0 : ℝ) ∈ Ioo (bandLeft 0) (bandRight 0) := by
  have hl : (patchLower 0 : ℝ) < u 0 := (hu 0).1
  have hh : (u 0 : ℝ) < patchUpper 0 := (hu 0).2
  norm_num [patchLower, patchUpper, fraction] at hl hh
  change 2 / 5 < (1 / 3 : ℝ) + (u 0 : ℝ) / 2 ∧ (1 / 3 : ℝ) + (u 0 : ℝ) / 2 < 3 / 4
  constructor <;> linarith

private theorem band_distinct {r : ℝ} {j k : Fin 4}
    (hj : r ∈ Ioo (bandLeft j) (bandRight j))
    (hk : r ∈ Ioo (bandLeft k) (bandRight k)) : j = k := by
  fin_cases j <;> fin_cases k <;>
    first | rfl | (norm_num [bandLeft, bandRight, Set.mem_Ioo] at hj hk; linarith)

private theorem straightenedPinch_on_band (i : Tetrahedron K)
    (order : Fin 4 ≃ FaceIndex V i.val) (z : I^(Fin 2))
    (hz : straightenedPinch i order z ≠ faceBase i) :
    ∃! k, (z 0 : ℝ) ∈ Ioo (bandLeft k) (bandRight k) := by
  rcases mem_opposite_or_halfFan i order z hz with ⟨u, rfl, hu⟩ | ⟨j, u, rfl, hu⟩
  · exact ⟨0, oppositePatch_mem_band u hu, fun _ h => band_distinct h (oppositePatch_mem_band u hu)⟩
  · exact ⟨j.succ, halfFanPatch_mem_band j u hu,
      fun _ h => band_distinct h (halfFanPatch_mem_band j u hu)⟩

private def bandCut : Fin 5 → I :=
  ![0, fraction 3 16 (by decide), fraction 2 5 (by decide), fraction 3 4 (by decide), 1]

private theorem straightenedPinch_at_cut (i : Tetrahedron K)
    (order : Fin 4 ≃ FaceIndex V i.val) (k : Fin 5) :
    GenLoop.toLoop 0 (straightenedPinch i order) (bandCut k) = GenLoop.const := by
  ext z
  rw [GenLoop.toLoop_apply]
  change straightenedPinch i order (Cube.insertAt 0 (bandCut k, z)) = faceBase i
  by_contra hz
  obtain ⟨j, hj, _⟩ := straightenedPinch_on_band i order _ hz
  have hcut : Cube.insertAt 0 (bandCut k, z) 0 = bandCut k := rfl
  rw [hcut] at hj
  fin_cases k <;> fin_cases j <;>
    norm_num [bandCut, bandLeft, bandRight, Set.mem_Ioo, fraction] at hj

private def pinchStrip (i : Tetrahedron K) (order : Fin 4 ≃ FaceIndex V i.val) (j k : Fin 5) :
    GenLoop (Fin 2) (FaceWedge i) (faceBase i) :=
  CubeStripCompression.restrictStrip (straightenedPinch i order) (bandCut j) (bandCut k)
    (straightenedPinch_at_cut i order j) (straightenedPinch_at_cut i order k)

private theorem pinchStrip_concat (i : Tetrahedron K) (order : Fin 4 ≃ FaceIndex V i.val)
    (j k l : Fin 5) (hjk : (bandCut j : ℝ) < bandCut k) (hkl : (bandCut k : ℝ) < bandCut l) :
    loopClass (pinchStrip i order j l) =
      loopClass (pinchStrip i order k l) * loopClass (pinchStrip i order j k) := by
  exact (Quotient.sound (s := GenLoop.Homotopic.setoid (Fin 2) (faceBase i))
    (CubeStripCompression.restrictStrip_concat _ _ _ _ _ _ _ hjk hkl)).trans
      (HomotopyGroup.mul_spec (i := (0 : Fin 2))).symm

/-- The four restrictions of the actual straightened attachment, in
left-to-right order. Their supported faces have deletion indices 2, 3, 0, 1. -/
def attachmentBand (i : Tetrahedron K) (order : Fin 4 ≃ FaceIndex V i.val) (k : Fin 4) :
    GenLoop (Fin 2) (Target K B) (base sphereBase) :=
  postcomposeLoop (TetrahedronFacePinch.toTriangleWedge i (orderedFaces i order))
    (by simp [TetrahedronFacePinch.toTriangleWedge, faceBase])
    (pinchStrip i order k.castSucc k.succ)

/-- The actual attaching map decomposes along three constant vertical cuts.
The four restrictions occupy equal-width strips after boundary-relative
reparametrization. -/
def attachmentBandHomotopy
    {e : Collapse (core K B) ≃ₜ Target K B} (he : EvaluatesOnCharts e)
    (i : Tetrahedron K) (order : Fin 4 ≃ FaceIndex V i.val) :
    ContinuousMap.HomotopyRel (ContinuousMap.comp ⟨e, e.continuous⟩
      ((FiniteThreeSkeletonQuotient.attaching K B).comp
        ⟨fun u => ⟨i, chart i order (sphereQuotient u)⟩,
          continuous_sigmaMk.comp ((chart i order).continuous.comp sphereQuotient.continuous)⟩))
      (GenLoop.transAt 0
        (GenLoop.transAt 0 (attachmentBand i order 0) (attachmentBand i order 1))
        (GenLoop.transAt 0 (attachmentBand i order 2) (attachmentBand i order 3))).1
      (Cube.boundary (Fin 2)) := by
  let f := TetrahedronFacePinch.toTriangleWedge (B := B) i (orderedFaces i order)
  let p := pinchStrip i order
  have hp : p 0 4 = straightenedPinch i order :=
    CubeStripCompression.restrictStrip_full _ _ _
  have hmid := pinchStrip_concat i order 0 2 4
    (by norm_num [bandCut, fraction]) (by norm_num [bandCut, fraction])
  have hleft := pinchStrip_concat i order 0 1 2
    (by norm_num [bandCut, fraction]) (by norm_num [bandCut, fraction])
  have hright := pinchStrip_concat i order 2 3 4
    (by norm_num [bandCut, fraction]) (by norm_num [bandCut, fraction])
  have h : GenLoop.Homotopic (straightenedPinch i order)
      (GenLoop.transAt 0 (GenLoop.transAt 0 (p 0 1) (p 1 2))
        (GenLoop.transAt 0 (p 2 3) (p 3 4))) := by
    refine Quotient.exact (s := GenLoop.Homotopic.setoid (Fin 2) (faceBase i)) ?_
    change loopClass (straightenedPinch i order) = loopClass _
    have hm (g h : GenLoop (Fin 2) (FaceWedge i) (faceBase i)) :
        loopClass (GenLoop.transAt 0 g h) = loopClass h * loopClass g :=
      (HomotopyGroup.mul_spec (i := (0 : Fin 2))).symm
    simp only [← hp, hm]
    exact hmid.trans (congrArg₂ (· * ·) hright hleft)
  refine (attachmentStraightening he i order).trans
    ((Classical.choice h).compContinuousMap f |>.cast rfl ?_)
  have hf : f (faceBase i) = base sphereBase := by
    simp [f, TetrahedronFacePinch.toTriangleWedge, faceBase]
  have hpost (a b : GenLoop (Fin 2) (FaceWedge i) (faceBase i)) :
      postcomposeLoop f hf (GenLoop.transAt 0 a b) =
        GenLoop.transAt 0 (postcomposeLoop f hf a) (postcomposeLoop f hf b) := by
    apply GenLoop.ext
    intro z
    change f (GenLoop.transAt 0 a b z) = _
    simp only [GenLoop.transAt, GenLoop.coe_copy]
    split_ifs <;> rfl
  change (postcomposeLoop f hf (GenLoop.transAt 0 (GenLoop.transAt 0 (p 0 1) (p 1 2))
    (GenLoop.transAt 0 (p 2 3) (p 3 4)))).1 = _
  rw [hpost, hpost, hpost]
  rfl

private def bandPoint (k : Fin 4) (z : I^(Fin 2)) : I^(Fin 2) :=
  Function.update z 0 ⟨(1 - (z 0 : ℝ)) * bandCut k.castSucc + (z 0 : ℝ) * bandCut k.succ,
    convex_Icc 0 1 (bandCut k.castSucc).2 (bandCut k.succ).2
      (sub_nonneg.mpr (z 0).2.2) (z 0).2.1 (by ring)⟩

private theorem bandPoint_coordinates (k : Fin 4) (z : I^(Fin 2)) :
    (bandPoint k z 0 : ℝ) = (1 - (z 0 : ℝ)) * bandLeft (![2, 3, 0, 1] k) +
      (z 0 : ℝ) * bandRight (![2, 3, 0, 1] k) ∧ bandPoint k z 1 = z 1 := by
  have hx : (bandPoint k z 0 : ℝ) =
      (1 - (z 0 : ℝ)) * bandCut k.castSucc + (z 0 : ℝ) * bandCut k.succ := by
    simp [bandPoint]
  refine ⟨hx.trans ?_, by simp [bandPoint]⟩
  fin_cases k <;> norm_num [bandCut, bandLeft, bandRight, fraction]

private theorem pinchStrip_apply_bandPoint (i : Tetrahedron K) (order : Fin 4 ≃ FaceIndex V i.val)
    (k : Fin 4) (z : I^(Fin 2)) :
    pinchStrip i order k.castSucc k.succ z = straightenedPinch i order (bandPoint k z) := by
  unfold pinchStrip
  rw [CubeStripCompression.restrictStrip_apply]
  rfl

private theorem bandPoint_mem {i : Tetrahedron K} {order : Fin 4 ≃ FaceIndex V i.val}
    (k : Fin 4) (z : I^(Fin 2)) (hz : straightenedPinch i order (bandPoint k z) ≠ faceBase i) :
    (bandPoint k z 0 : ℝ) ∈ Ioo (bandLeft (![2, 3, 0, 1] k)) (bandRight (![2, 3, 0, 1] k)) := by
  have hn : z ∉ Cube.boundary (Fin 2) := fun h => hz
    ((pinchStrip_apply_bandPoint i order k z).symm.trans (GenLoop.boundary _ _ h))
  have h₀ : z 0 ≠ 0 := fun h => hn ⟨0, Or.inl h⟩
  have h₁ : z 0 ≠ 1 := fun h => hn ⟨0, Or.inr h⟩
  have hl : (0 : ℝ) < z 0 := lt_of_le_of_ne (z 0).2.1 (Ne.symm (fun h => h₀ (Subtype.ext h)))
  have hr : (z 0 : ℝ) < 1 := lt_of_le_of_ne (z 0).2.2 (fun h => h₁ (Subtype.ext h))
  rw [Set.mem_Ioo, (bandPoint_coordinates k z).1]
  fin_cases k <;> norm_num [bandLeft, bandRight, Set.mem_Ioo] <;>
    constructor <;> first
      | exact hl
      | exact hr
      | linarith only [hl, hr]

private theorem attachmentBand_apply (i : Tetrahedron K)
    (order : Fin 4 ≃ FaceIndex V i.val) (k : Fin 4) (z : I^(Fin 2)) :
    attachmentBand (B := B) i order k z =
      TetrahedronFacePinch.toTriangleWedge i (orderedFaces i order)
        (straightenedPinch i order (bandPoint k z)) :=
  congrArg (TetrahedronFacePinch.toTriangleWedge i (orderedFaces i order))
    (pinchStrip_apply_bandPoint i order k z)

private theorem band_point_face (i : Tetrahedron K) (order : Fin 4 ≃ FaceIndex V i.val)
    (v : FaceIndex V i.val) (w : I^(Fin 2)) :
    TetrahedronFacePinch.toTriangleWedge (B := B) i (orderedFaces i order)
        (point (fun _ => CubeSphereWedge.sphereBase) v (quotientLoop w)) =
      TetrahedronFacePinch.faceLoop i (orderedFaces i order) v w := by
  rw [TetrahedronFacePinch.toTriangleWedge, CubeSphereWedge.descendWedge_point]
  rfl

private def oppositeBandLower : I^(Fin 2) := ![fraction 1 6 (by decide), fraction 35 96 (by decide)]
private def oppositeBandUpper : I^(Fin 2) := ![fraction 11 21 (by decide), fraction 19 48 (by decide)]

private theorem oppositeBand_lt (k : Fin 2) : oppositeBandLower k < oppositeBandUpper k := by
  change (oppositeBandLower k : ℝ) < oppositeBandUpper k
  fin_cases k <;> norm_num [oppositeBandLower, oppositeBandUpper, fraction]

private theorem oppositeBand_coordinates (z u : I^(Fin 2)) :
    bandPoint 2 z = oppositePatch u ↔
      ∀ a, (z a : ℝ) = oppositeBandLower a + ((oppositeBandUpper a : ℝ) - oppositeBandLower a) *
        (((u a : ℝ) - patchLower a) / ((patchUpper a : ℝ) - patchLower a)) := by
  have hx := (bandPoint_coordinates 2 z).1
  norm_num [bandLeft, bandRight] at hx
  have hy := congrArg Subtype.val (bandPoint_coordinates 2 z).2
  constructor
  · intro h a
    have he := congrArg (fun w : I^(Fin 2) => (w a : ℝ)) h
    change (bandPoint 2 z a : ℝ) = 1 / 3 + (u a : ℝ) / 2 at he
    fin_cases a <;>
      norm_num [oppositeBandLower, oppositeBandUpper, patchLower, patchUpper, fraction] at he ⊢ <;>
      linarith
  · intro h
    funext a
    apply Subtype.ext
    change (bandPoint 2 z a : ℝ) = 1 / 3 + (u a : ℝ) / 2
    have he := h a
    fin_cases a <;>
      norm_num [oppositeBandLower, oppositeBandUpper, patchLower, patchUpper, fraction] at he ⊢ <;>
      linarith

private theorem oppositeBand_eq_rectangle (i : Tetrahedron K) (order : Fin 4 ≃ FaceIndex V i.val) :
    attachmentBand (B := B) i order 2 =
      CubeStripCompression.compressRectangle oppositeBandLower oppositeBandUpper oppositeBand_lt
        (TetrahedronFacePinch.faceLoop i (orderedFaces i order) (order 0)) := by
  apply GenLoop.ext
  intro z
  let p := TetrahedronFacePinch.faceLoop (B := B) i (orderedFaces i order) (order 0)
  let q := CubeStripCompression.compressRectangle oppositeBandLower oppositeBandUpper oppositeBand_lt p
  have compare (u w : I^(Fin 2)) (hu : bandPoint 2 z = oppositePatch u)
      (hw : ∀ a, (u a : ℝ) = patchLower a + ((patchUpper a : ℝ) - patchLower a) * w a) :
      attachmentBand (B := B) i order 2 z = q z := by
    rw [attachmentBand_apply, hu, straightenedPinch_apply_opposite,
      CubeStripCompression.compressRectangle_apply_of_affine _ _ patch_lt _ _ w hw,
      band_point_face]
    symm
    apply CubeStripCompression.compressRectangle_apply_of_affine _ _ oppositeBand_lt _ _ w
    have hz := (oppositeBand_coordinates z u).mp hu
    intro a
    rw [hz a, hw a, add_sub_cancel_left, mul_div_cancel_left₀ _ (sub_ne_zero.mpr (show (patchLower a : ℝ) < patchUpper a from patch_lt a).ne')]
  by_cases hz : ∀ a, oppositeBandLower a < z a ∧ z a < oppositeBandUpper a
  · let w := CubeStripCompression.rectangleCoordinates oppositeBandLower oppositeBandUpper z
    have hw a : (w a : ℝ) = ((z a : ℝ) - oppositeBandLower a) /
        ((oppositeBandUpper a : ℝ) - oppositeBandLower a) := by
      have hd : 0 < (oppositeBandUpper a : ℝ) - oppositeBandLower a := sub_pos.mpr (oppositeBand_lt a)
      exact congrArg Subtype.val (projIcc_of_mem zero_le_one
        ⟨div_nonneg (sub_nonneg.mpr (show (oppositeBandLower a : ℝ) ≤ z a from (hz a).1.le)) hd.le,
          (div_le_iff₀ hd).mpr (by linarith [show (z a : ℝ) < oppositeBandUpper a from (hz a).2])⟩)
    let u : I^(Fin 2) := fun a => ⟨patchLower a + ((patchUpper a : ℝ) - patchLower a) * w a,
      by
        have hd : 0 ≤ (patchUpper a : ℝ) - patchLower a := sub_nonneg.mpr (patch_lt a).le
        constructor
        · exact add_nonneg (patchLower a).2.1 (mul_nonneg hd (w a).2.1)
        · have h := mul_le_of_le_one_right hd (w a).2.2
          linarith [(patchUpper a).2.2]⟩
    apply compare u w _ (fun _ => rfl)
    apply (oppositeBand_coordinates z u).mpr
    intro a
    simp only [u, add_sub_cancel_left, mul_div_cancel_left₀ _ (sub_ne_zero.mpr (show (patchLower a : ℝ) < patchUpper a from patch_lt a).ne')]
    rw [hw, mul_div_cancel₀ _ (sub_ne_zero.mpr (show (oppositeBandLower a : ℝ) < oppositeBandUpper a from oppositeBand_lt a).ne')]
    ring
  · have hex : ∃ a, ¬ (oppositeBandLower a < z a ∧ z a < oppositeBandUpper a) := not_forall.mp hz
    obtain ⟨a, ha⟩ := hex
    have hbound : z a ≤ oppositeBandLower a ∨ oppositeBandUpper a ≤ z a := by
      by_cases h : oppositeBandLower a < z a
      · exact Or.inr (le_of_not_gt fun h' => ha ⟨h, h'⟩)
      · exact Or.inl (le_of_not_gt h)
    change attachmentBand (B := B) i order 2 z = q z
    rw [CubeStripCompression.compressRectangle_eq_base _ _ oppositeBand_lt p z a hbound,
      attachmentBand_apply]
    by_contra hn
    have hne : straightenedPinch i order (bandPoint 2 z) ≠ faceBase i := by
      intro he
      apply hn
      rw [he]
      simp [TetrahedronFacePinch.toTriangleWedge, faceBase]
    rcases mem_opposite_or_halfFan i order _ hne with ⟨u, hu, hint⟩ | ⟨j, u, hu, hint⟩
    · have he := (oppositeBand_coordinates z u).mp hu a
      have hd : 0 < (patchUpper a : ℝ) - patchLower a := sub_pos.mpr (patch_lt a)
      have hd' : 0 < (oppositeBandUpper a : ℝ) - oppositeBandLower a := sub_pos.mpr (oppositeBand_lt a)
      have h0 : 0 < ((u a : ℝ) - patchLower a) / ((patchUpper a : ℝ) - patchLower a) :=
        div_pos (sub_pos.mpr (hint a).1) hd
      have h1 : ((u a : ℝ) - patchLower a) / ((patchUpper a : ℝ) - patchLower a) < 1 :=
        (div_lt_iff₀ hd).mpr (by linarith [show (u a : ℝ) < patchUpper a from (hint a).2])
      rcases hbound with ha | ha
      · linarith [mul_pos hd' h0, show (z a : ℝ) ≤ oppositeBandLower a from ha]
      · have hh := mul_lt_mul_of_pos_left h1 hd'
        linarith [show (oppositeBandUpper a : ℝ) ≤ z a from ha]
    · have h := bandPoint_mem (i := i) (order := order) 2 z hne
      rw [hu] at h
      have he : j.succ = 0 := band_distinct (halfFanPatch_mem_band j u hint) h
      exact Fin.succ_ne_zero _ he

private theorem oppositeBand_class (i : Tetrahedron K) (order : Fin 4 ≃ FaceIndex V i.val) :
    loopClass (attachmentBand (B := B) i order 2) =
      loopClass (TetrahedronFacePinch.faceLoop i (orderedFaces i order) (order 0)) := by
  rw [oppositeBand_eq_rectangle]
  exact (Quotient.sound (s := GenLoop.Homotopic.setoid (Fin 2) (base (sphereBase (K := K) (B := B))))
    ⟨CubeStripCompression.rectangleHomotopy _ _ oppositeBand_lt _⟩).symm

private def mix (t a b : I) : I :=
  ⟨(1 - (t : ℝ)) * a + (t : ℝ) * b,
    convex_Icc 0 1 a.2 b.2 (sub_nonneg.mpr t.2.2) t.2.1 (by ring)⟩

private theorem continuous_mix : Continuous (fun w : I × I × I => mix w.1 w.2.1 w.2.2) :=
  Continuous.subtype_mk (by fun_prop) _

private theorem mix_zero (a b : I) : mix 0 a b = a := Subtype.ext (by simp [mix])
private theorem mix_one (a b : I) : mix 1 a b = b := Subtype.ext (by simp [mix])

private theorem mix_left (t a : I) : mix t 0 a ≤ a := by
  change (1 - (t : ℝ)) * 0 + (t : ℝ) * a ≤ a
  simpa using mul_le_of_le_one_left a.2.1 t.2.2

private theorem mix_right (t b : I) : b ≤ mix t 1 b := by
  change (b : ℝ) ≤ (1 - (t : ℝ)) * 1 + (t : ℝ) * b
  nlinarith [mul_nonneg (sub_nonneg.mpr t.2.2) (sub_nonneg.mpr b.2.2)]

private def rowSquare (e : Fin 2 ≃ Fin 2) (r s : I) : I^(Fin 2) :=
  fun k => ![r, s] (e.symm k)

private theorem rowSquare_first (e : Fin 2 ≃ Fin 2) (r s : I) :
    rowSquare e r s (e 0) = r := by simp [rowSquare]

private theorem rowSquare_second (e : Fin 2 ≃ Fin 2) (r s : I) :
    rowSquare e r s (e 1) = s := by simp [rowSquare]

private def supportedRowsHomotopy {X : Type*} [TopologicalSpace X] {x : X}
    (p q : GenLoop (Fin 2) X x) (e : Fin 2 ≃ Fin 2)
    (a b : I) (lo hi : C(I, I))
    (support : ∀ z, p z ≠ x → (a < z (e 0) ∧ z (e 0) < b) ∧
      lo (z (e 0)) < z (e 1) ∧ z (e 1) < hi (z (e 0)))
    (compare : ∀ z, let r := mix (z (e 0)) a b
      p (rowSquare e r (mix (z (e 1)) (lo r) (hi r))) = q z) :
    p.1.HomotopyRel q.1 (Cube.boundary (Fin 2)) := by
  let r (w : I × (I^(Fin 2))) := mix w.1 (w.2 (e 0)) (mix (w.2 (e 0)) a b)
  let s (w : I × (I^(Fin 2))) := mix w.1 (w.2 (e 1)) (mix (w.2 (e 1)) (lo (r w)) (hi (r w)))
  have hmix {A : Type} [TopologicalSpace A] {t u v : A → I}
      (ht : Continuous t) (hu : Continuous u) (hv : Continuous v) :
      Continuous (fun w => mix (t w) (u w) (v w)) :=
    continuous_mix.comp (ht.prodMk (hu.prodMk hv))
  have hcoord (k : Fin 2) : Continuous (fun w : I × (I^(Fin 2)) => w.2 k) :=
    (continuous_apply k).comp continuous_snd
  have hr : Continuous r := hmix continuous_fst (hcoord (e 0))
    (hmix (hcoord (e 0)) continuous_const continuous_const)
  have hs : Continuous s := hmix continuous_fst (hcoord (e 1))
    (hmix (hcoord (e 1)) (lo.continuous.comp hr) (hi.continuous.comp hr))
  refine {
    toFun := fun w => p (rowSquare e (r w) (s w))
    continuous_toFun := p.1.continuous.comp (continuous_pi fun k => by
      obtain ⟨k, rfl⟩ := e.surjective k
      fin_cases k
      · change Continuous (fun w => rowSquare e (r w) (s w) (e 0))
        simpa only [rowSquare_first] using hr
      · change Continuous (fun w => rowSquare e (r w) (s w) (e 1))
        simpa only [rowSquare_second] using hs)
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }
  · intro z
    change p (rowSquare e (r (0, z)) (s (0, z))) = p z
    congr 1
    funext k
    obtain ⟨k, rfl⟩ := e.surjective k
    fin_cases k
    · change rowSquare e (r (0, z)) (s (0, z)) (e 0) = z (e 0)
      rw [rowSquare_first]
      exact mix_zero _ _
    · change rowSquare e (r (0, z)) (s (0, z)) (e 1) = z (e 1)
      rw [rowSquare_second]
      exact mix_zero _ _
  · intro z
    change p (rowSquare e (r (1, z)) (s (1, z))) = q z
    simpa only [r, s, mix_one] using compare z
  · rintro t z ⟨k, hk⟩
    change p (rowSquare e (r (t, z)) (s (t, z))) = p z
    rw [GenLoop.boundary p z ⟨k, hk⟩]
    by_contra h
    have hb := support _ h
    rw [rowSquare_first, rowSquare_second] at hb
    obtain ⟨k, rfl⟩ := e.surjective k
    fin_cases k
    · rcases hk with h₀ | h₁
      · exact (not_lt_of_ge (show r (t, z) ≤ a by
          change z (e 0) = 0 at h₀
          simp only [r, h₀, mix_zero]
          exact mix_left _ _)) hb.1.1
      · exact (not_lt_of_ge (show b ≤ r (t, z) by
          change z (e 0) = 1 at h₁
          simp only [r, h₁, mix_one]
          exact mix_right _ _)) hb.1.2
    · rcases hk with h₀ | h₁
      · exact (not_lt_of_ge (show s (t, z) ≤ lo (r (t, z)) by
          change z (e 1) = 0 at h₀
          simp only [s, h₀, mix_zero]
          exact mix_left _ _)) hb.2.1
      · exact (not_lt_of_ge (show hi (r (t, z)) ≤ s (t, z) by
          change z (e 1) = 1 at h₁
          simp only [s, h₁, mix_one]
          exact mix_right _ _)) hb.2.2

private def fanBandIndex : Fin 3 → Fin 4 := ![3, 0, 1]

private def fanAxes (j : Fin 3) : Fin 2 ≃ Fin 2 :=
  if j = 2 then Equiv.swap 0 1 else Equiv.refl _

private def fanBandLower : Fin 3 → I :=
  ![fraction 2 3 (by decide), fraction 4 9 (by decide), fraction 1 12 (by decide)]

private def fanBandUpper : Fin 3 → I :=
  ![fraction 5 6 (by decide), fraction 8 9 (by decide), fraction 1 6 (by decide)]

private def fanRadial (j : Fin 3) (r : ℝ) : ℝ := ![3 / 2 * (1 - r), 9 / 16 * r, 3 * r] j

private def fanTransverse (j : Fin 3) (r u : ℝ) : ℝ :=
  let v := fanRadial j r
  let d := (1 - v / 2) * u
  ![v / 3 + d, v / 3 + d / 2, (v / 3 + d / 2 - 3 / 16) * (80 / 17)] j

private def fanEdge (j : Fin 3) (u : ℝ) : C(I, I) :=
  ⟨fun r => projIcc 0 1 zero_le_one (fanTransverse j r u),
    continuous_projIcc.comp (by
      fin_cases j <;> simp [fanTransverse, fanRadial] <;> fun_prop)⟩

private theorem fanTransverse_mem (j : Fin 3) {v u : ℝ}
    (hv : v ∈ Icc (1 / 4 : ℝ) (1 / 2)) (hu : u ∈ Icc (1 / 4 : ℝ) (1 / 2)) :
    let d := (1 - v / 2) * u
    (![v / 3 + d, v / 3 + d / 2, (v / 3 + d / 2 - 3 / 16) * (80 / 17)] : Fin 3 → ℝ) j ∈
      Icc (0 : ℝ) 1 := by
  have hp : 0 ≤ 1 - v / 2 := by linarith [hv.2]
  have hlo := mul_le_mul_of_nonneg_left hu.1 hp
  have hhi := mul_le_mul_of_nonneg_left hu.2 hp
  dsimp only
  fin_cases j <;> simp [Set.mem_Icc] <;>
    constructor <;> linarith [hv.1, hv.2]

private theorem fanBand_coordinates (j : Fin 3) (z u : I^(Fin 2)) :
    bandPoint (fanBandIndex j) z = halfFanPatch j u ↔
      (u 0 : ℝ) = fanRadial j (z (fanAxes j 0)) ∧
        (z (fanAxes j 1) : ℝ) = fanTransverse j (z (fanAxes j 0)) (u 1) := by
  obtain ⟨hx, hy⟩ := bandPoint_coordinates (fanBandIndex j) z
  obtain ⟨h₀, h₁⟩ := halfFanPatch_coordinates j u
  have hy' : (bandPoint (fanBandIndex j) z 1 : ℝ) = z 1 := congrArg Subtype.val hy
  have solve (h : (u 0 : ℝ) = fanRadial j (z (fanAxes j 0))) :
      (z (fanAxes j 1) : ℝ) = fanTransverse j (z (fanAxes j 0)) (u 1) ↔
        ((bandPoint (fanBandIndex j) z 0 : ℝ) = halfFanPatch j u 0 ∧
         (bandPoint (fanBandIndex j) z 1 : ℝ) = halfFanPatch j u 1) := by
    rw [hx, hy', h₀, h₁]
    unfold fanTransverse
    rw [← h]
    fin_cases j <;> simp [fanBandIndex, fanAxes, bandLeft, bandRight, fanRadial] at h ⊢
    · intro _
      linarith only [h]
    · intro _
      linarith only [h]
    · constructor
      · intro hh
        constructor <;> linarith only [h, hh]
      · rintro ⟨hh, _⟩
        linarith only [hh]
  constructor
  · intro h
    have he₀ : (bandPoint (fanBandIndex j) z 0 : ℝ) = halfFanPatch j u 0 :=
      congrArg (fun w : I^(Fin 2) => (w 0 : ℝ)) h
    have he₁ : (bandPoint (fanBandIndex j) z 1 : ℝ) = halfFanPatch j u 1 :=
      congrArg (fun w : I^(Fin 2) => (w 1 : ℝ)) h
    have he : (u 0 : ℝ) = fanRadial j (z (fanAxes j 0)) := by
      rw [hx, h₀] at he₀
      rw [hy', h₁] at he₁
      fin_cases j <;> simp [fanAxes, fanRadial, fanBandIndex, bandLeft, bandRight] at he₀ he₁ ⊢ <;>
        linarith only [he₀, he₁]
    exact ⟨he, (solve he).mpr ⟨he₀, he₁⟩⟩
  · rintro ⟨h, h'⟩
    obtain ⟨hx, hy⟩ := (solve h).mp h'
    funext k
    apply Subtype.ext
    fin_cases k
    · exact hx
    · exact hy

private theorem fanEdge_val (j : Fin 3) (r : I) {u : ℝ}
    (hv : fanRadial j r ∈ Icc (1 / 4 : ℝ) (1 / 2)) (hu : u ∈ Icc (1 / 4 : ℝ) (1 / 2)) :
    (fanEdge j u r : ℝ) = fanTransverse j r u :=
  congrArg Subtype.val (projIcc_of_mem zero_le_one (fanTransverse_mem j hv hu))

private theorem fanBand_support (i : Tetrahedron K) (order : Fin 4 ≃ FaceIndex V i.val)
    (j : Fin 3) (z : I^(Fin 2))
    (hz : attachmentBand (B := B) i order (fanBandIndex j) z ≠ base sphereBase) :
    (fanBandLower j < z (fanAxes j 0) ∧ z (fanAxes j 0) < fanBandUpper j) ∧
      fanEdge j (1 / 4) (z (fanAxes j 0)) < z (fanAxes j 1) ∧
      z (fanAxes j 1) < fanEdge j (1 / 2) (z (fanAxes j 0)) := by
  have hne : straightenedPinch i order (bandPoint (fanBandIndex j) z) ≠ faceBase i := by
    intro h
    apply hz
    rw [attachmentBand_apply, h]
    simp [TetrahedronFacePinch.toTriangleWedge, faceBase]
  have hb := bandPoint_mem (fanBandIndex j) z hne
  have hidx : (![2, 3, 0, 1] : Fin 4 → Fin 4) (fanBandIndex j) = j.succ := by
    fin_cases j <;> decide
  rw [hidx] at hb
  rcases mem_opposite_or_halfFan i order _ hne with ⟨u, hu, hint⟩ | ⟨k, u, hu, hint⟩
  · rw [hu] at hb
    exact (Fin.succ_ne_zero j (band_distinct hb (oppositePatch_mem_band u hint))).elim
  · have hk : k = j := Fin.succ_injective _ (band_distinct
      (hu ▸ hb) (halfFanPatch_mem_band k u hint)).symm
    subst k
    obtain ⟨hr, hs⟩ := (fanBand_coordinates j z u).mp hu
    have hint' (a : Fin 2) : (1 / 4 : ℝ) < u a ∧ (u a : ℝ) < 1 / 2 := by
      simpa [fanLower, fanUpper, fraction] using
        (show (fanLower a : ℝ) < u a ∧ (u a : ℝ) < fanUpper a from hint a)
    let r := z (fanAxes j 0)
    have hv : fanRadial j r ∈ Icc (1 / 4 : ℝ) (1 / 2) := by
      rw [← hr]
      exact ⟨(hint' 0).1.le, (hint' 0).2.le⟩
    constructor
    · have hh := hint' 0
      rw [hr] at hh
      change ((fanBandLower j : ℝ) < r ∧ (r : ℝ) < fanBandUpper j)
      change (1 / 4 : ℝ) < fanRadial j r ∧ fanRadial j r < 1 / 2 at hh
      fin_cases j <;> norm_num [fanBandLower, fanBandUpper, fanRadial, fraction] at hh ⊢ <;>
        constructor <;> linarith only [hh.1, hh.2]
    · change (fanEdge j (1 / 4) r : ℝ) < z (fanAxes j 1) ∧
        (z (fanAxes j 1) : ℝ) < fanEdge j (1 / 2) r
      rw [fanEdge_val j r hv (by norm_num), fanEdge_val j r hv (by norm_num), hs]
      change fanTransverse j r (1 / 4) < fanTransverse j r (u 1) ∧
        fanTransverse j r (u 1) < fanTransverse j r (1 / 2)
      have hp : 0 < 1 - fanRadial j r / 2 := by linarith [hv.2]
      have hl := mul_lt_mul_of_pos_left (hint' 1).1 hp
      have hh := mul_lt_mul_of_pos_left (hint' 1).2 hp
      unfold fanTransverse
      generalize fanRadial j r = v at hl hh ⊢
      fin_cases j <;> simp <;> constructor <;> linarith only [hl, hh]

private def fanSignedParameter (j : Fin 3) (r : I) : I :=
  if j = 0 then unitInterval.symm r else r

private def fanFaceLoop (i : Tetrahedron K) (order : Fin 4 ≃ FaceIndex V i.val) (j : Fin 3) :
    GenLoop (Fin 2) (Target K B) (base sphereBase) :=
  let f := TetrahedronFacePinch.faceLoop (B := B) i (orderedFaces i order) (order j.succ)
  GenLoop.congr _ (fanAxes j) (if j = 0 then GenLoop.symmAt 0 f else f)

private theorem fanFaceLoop_apply (i : Tetrahedron K) (order : Fin 4 ≃ FaceIndex V i.val)
    (j : Fin 3) (z : I^(Fin 2)) :
    fanFaceLoop (B := B) i order j z =
      TetrahedronFacePinch.faceLoop i (orderedFaces i order) (order j.succ)
        ![fanSignedParameter j (z (fanAxes j 0)), z (fanAxes j 1)] := by
  unfold fanFaceLoop fanSignedParameter
  split_ifs with h
  · change (GenLoop.symmAt 0 (TetrahedronFacePinch.faceLoop (B := B) i
      (orderedFaces i order) (order j.succ))) (fun k => z (fanAxes j k)) = _
    simp only [GenLoop.symmAt, GenLoop.coe_copy]
    congr 1
    funext a
    fin_cases a <;> simp
  · change TetrahedronFacePinch.faceLoop i _ _ (fun k => z (fanAxes j k)) = _
    congr 1
    funext a
    fin_cases a <;> rfl

private theorem fanBand_radial_mix (j : Fin 3) (w : I) :
    fanRadial j (mix w (fanBandLower j) (fanBandUpper j)) =
      (mix (fanSignedParameter j w) (fanLower 0) (fanUpper 0) : ℝ) := by
  fin_cases j <;> simp [fanRadial, mix, fanBandLower, fanBandUpper, fraction, fanLower, fanUpper,
    fanSignedParameter, unitInterval.symm] <;> ring

private theorem fanBand_transverse_mix (j : Fin 3) (r w : I)
    (hv : fanRadial j r ∈ Icc (1 / 4 : ℝ) (1 / 2)) :
    (mix w (fanEdge j (1 / 4) r) (fanEdge j (1 / 2) r) : ℝ) =
      fanTransverse j r (mix w (fanLower 1) (fanUpper 1)) := by
  change (1 - (w : ℝ)) * (fanEdge j (1 / 4) r) + (w : ℝ) * (fanEdge j (1 / 2) r) = _
  rw [fanEdge_val j r hv (by norm_num), fanEdge_val j r hv (by norm_num)]
  unfold fanTransverse
  generalize fanRadial j r = v
  fin_cases j <;> simp [mix, fanLower, fanUpper, fraction] <;> ring

private def fanBandHomotopy (i : Tetrahedron K) (order : Fin 4 ≃ FaceIndex V i.val) (j : Fin 3) :
    (attachmentBand (B := B) i order (fanBandIndex j)).1.HomotopyRel
      (fanFaceLoop (B := B) i order j).1 (Cube.boundary (Fin 2)) := by
  apply supportedRowsHomotopy _ _ (fanAxes j) (fanBandLower j) (fanBandUpper j)
    (fanEdge j (1 / 4)) (fanEdge j (1 / 2)) (fanBand_support i order j)
  intro z
  let w : I^(Fin 2) := ![fanSignedParameter j (z (fanAxes j 0)), z (fanAxes j 1)]
  let r := mix (z (fanAxes j 0)) (fanBandLower j) (fanBandUpper j)
  let s := mix (z (fanAxes j 1)) (fanEdge j (1 / 4) r) (fanEdge j (1 / 2) r)
  let u : I^(Fin 2) := fun a => mix (w a) (fanLower a) (fanUpper a)
  have hr : fanRadial j r = (u 0 : ℝ) := fanBand_radial_mix j _
  have hi (a : Fin 2) : (u a : ℝ) ∈ Icc (1 / 4 : ℝ) (1 / 2) := by
    norm_num [u, mix, fanLower, fanUpper, fraction, Set.mem_Icc]
    constructor <;> linarith [(w a).2.1, (w a).2.2]
  have hs : (s : ℝ) = fanTransverse j r (u 1) :=
    fanBand_transverse_mix j r _ (hr ▸ hi 0)
  change attachmentBand (B := B) i order (fanBandIndex j) (rowSquare (fanAxes j) r s) =
    fanFaceLoop i order j z
  have hp : bandPoint (fanBandIndex j) (rowSquare (fanAxes j) r s) = halfFanPatch j u := by
    apply (fanBand_coordinates j _ u).mpr
    rw [rowSquare_first, rowSquare_second]
    exact ⟨hr.symm, hs⟩
  have hw (a : Fin 2) : (u a : ℝ) = fanLower a + ((fanUpper a : ℝ) - fanLower a) * w a := by
    change (1 - (w a : ℝ)) * (fanLower a : ℝ) + (w a : ℝ) * fanUpper a = _
    ring
  rw [attachmentBand_apply, hp, straightenedPinch_apply_halfFan,
    CubeStripCompression.compressRectangle_apply_of_affine _ _ fan_lt _ _ w hw,
    band_point_face, fanFaceLoop_apply]

/-- At the two endpoints the clamped linear map is a transpose and a
reflection, respectively. The determinant in the denominator keeps the
boundary outside the open square throughout the turn. -/
private def turnedSquare (t : I) (z : I^(Fin 2)) : I^(Fin 2) :=
  let a : ℝ := 1 - t
  let b : ℝ := t
  let d := a ^ 2 + b ^ 2
  let x : ℝ := 2 * (z 0 : ℝ) - 1
  let y : ℝ := 2 * (z 1 : ℝ) - 1
  fun k => projIcc 0 1 zero_le_one ((1 + ![a * y - b * x, a * x + b * y] k / d) / 2)

private theorem turn_den_pos (t : I) : 0 < (1 - (t : ℝ)) ^ 2 + (t : ℝ) ^ 2 := by
  nlinarith [sq_nonneg (2 * (t : ℝ) - 1)]

private theorem continuous_turnedSquare :
    Continuous (fun w : I × (I^(Fin 2)) => turnedSquare w.1 w.2) := by
  apply continuous_pi
  intro k
  unfold turnedSquare
  apply continuous_projIcc.comp
  have h {f : I × (I^(Fin 2)) → ℝ} (hf : Continuous f) :
      Continuous (fun w => (1 + f w / ((1 - (w.1 : ℝ)) ^ 2 + (w.1 : ℝ) ^ 2)) / 2) :=
    (continuous_const.add (hf.div (by fun_prop) (fun w => (turn_den_pos w.1).ne'))).div_const 2
  apply h
  fin_cases k <;> simp <;> fun_prop

private theorem turnedSquare_boundary (t : I) (z : I^(Fin 2))
    (hz : z ∈ Cube.boundary (Fin 2)) : turnedSquare t z ∈ Cube.boundary (Fin 2) := by
  by_contra hn
  let a : ℝ := 1 - t
  let b : ℝ := t
  let d := a ^ 2 + b ^ 2
  let x : ℝ := 2 * (z 0 : ℝ) - 1
  let y : ℝ := 2 * (z 1 : ℝ) - 1
  let u := a * y - b * x
  let v := a * x + b * y
  have hd : 0 < d := turn_den_pos t
  have raw (k : Fin 2) : -d < ![u, v] k ∧ ![u, v] k < d := by
    let w := ![u, v] k
    have h₀ : 0 < (1 + w / d) / 2 := by
      by_contra h
      exact hn ⟨k, Or.inl (projIcc_of_le_left zero_le_one (le_of_not_gt h))⟩
    have h₁ : (1 + w / d) / 2 < 1 := by
      by_contra h
      exact hn ⟨k, Or.inr (projIcc_of_right_le zero_le_one (le_of_not_gt h))⟩
    have hl : (-1 : ℝ) < w / d := by linarith
    have hh : w / d < 1 := by linarith
    refine ⟨?_, ?_⟩
    · simpa using (lt_div_iff₀ hd).mp hl
    · simpa using (div_lt_iff₀ hd).mp hh
  have hu : |u| < d := abs_lt.mpr (raw 0)
  have hv : |v| < d := abs_lt.mpr (raw 1)
  let m := max |u| |v|
  have hm : m < d := max_lt hu hv
  have ha : 0 ≤ a := sub_nonneg.mpr t.2.2
  have hb : 0 ≤ b := t.2.1
  have bound (f g : ℝ) (hf : |f| ≤ m) (hg : |g| ≤ m) (s : ℝ) (hs : |s| ≤ 1) :
      |a * f + s * (b * g)| ≤ m := calc
    _ ≤ |a * f| + |s * (b * g)| := abs_add_le _ _
    _ ≤ a * m + b * m := by
      simp only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      exact add_le_add (mul_le_mul_of_nonneg_left hf ha)
        ((mul_le_of_le_one_left (mul_nonneg hb (abs_nonneg g)) hs).trans
          (mul_le_mul_of_nonneg_left hg hb))
    _ = m := by dsimp [a, b]; ring
  have hx : |x| < 1 := by
    have he : d * x = a * v + (-1) * (b * u) := by dsimp [d, u, v]; ring
    have hh := bound v u (le_max_right _ _) (le_max_left _ _) (-1) (by norm_num)
    have hh' : |d * x| < d := (he ▸ hh).trans_lt hm
    rwa [abs_mul, abs_of_pos hd, mul_lt_iff_lt_one_right hd] at hh'
  have hy : |y| < 1 := by
    have he : d * y = a * u + 1 * (b * v) := by dsimp [d, u, v]; ring
    have hh := bound u v (le_max_left _ _) (le_max_right _ _) 1 (by norm_num)
    have hh' : |d * y| < d := (he ▸ hh).trans_lt hm
    rwa [abs_mul, abs_of_pos hd, mul_lt_iff_lt_one_right hd] at hh'
  obtain ⟨k, hk | hk⟩ := hz
  · fin_cases k
    · change z 0 = 0 at hk
      have he : x = -1 := by norm_num [x, hk]
      simp [he] at hx
    · change z 1 = 0 at hk
      have he : y = -1 := by norm_num [y, hk]
      simp [he] at hy
  · fin_cases k
    · change z 0 = 1 at hk
      have he : x = 1 := by norm_num [x, hk]
      simp [he] at hx
    · change z 1 = 1 at hk
      have he : y = 1 := by norm_num [y, hk]
      simp [he] at hy

private def swapReflectionHomotopy {X : Type*} [TopologicalSpace X] {x : X}
    (p : GenLoop (Fin 2) X x) :
    (GenLoop.congr x (Equiv.swap 0 1) p).1.HomotopyRel
      (GenLoop.symmAt 0 p).1 (Cube.boundary (Fin 2)) := by
  refine {
    toFun := fun w => p (turnedSquare w.1 w.2)
    continuous_toFun := p.1.continuous.comp continuous_turnedSquare
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }
  · intro z
    change p (turnedSquare 0 z) = p (fun k => z (Equiv.swap 0 1 k))
    congr 1
    funext k
    fin_cases k
    · simp [turnedSquare]
    · simp [turnedSquare]
  · intro z
    change p (turnedSquare 1 z) = (GenLoop.symmAt 0 p) z
    simp only [GenLoop.symmAt, GenLoop.coe_copy]
    congr 1
    funext k
    fin_cases k
    · have h : (1 + (1 - 2 * (z 0 : ℝ))) / 2 = (unitInterval.symm (z 0) : ℝ) := by
        change _ = 1 - (z 0 : ℝ)
        ring
      change projIcc 0 1 zero_le_one
        ((1 + ((1 - (1 : ℝ)) * (2 * (z 1 : ℝ) - 1) - 1 * (2 * (z 0 : ℝ) - 1)) /
          ((1 - (1 : ℝ)) ^ 2 + (1 : ℝ) ^ 2)) / 2) = unitInterval.symm (z 0)
      ring_nf at h ⊢
      rw [h]
      exact projIcc_of_mem zero_le_one (unitInterval.symm (z 0)).2
    · simp [turnedSquare]
  · intro t z hz
    change p (turnedSquare t z) = (GenLoop.congr x (Equiv.swap 0 1) p) z
    rw [GenLoop.boundary _ _ hz]
    exact GenLoop.boundary p _ (turnedSquare_boundary t z hz)

private theorem fanBand_class (i : Tetrahedron K) (order : Fin 4 ≃ FaceIndex V i.val)
    (j : Fin 3) :
    loopClass (attachmentBand (B := B) i order (fanBandIndex j)) =
      loopClass (TetrahedronFacePinch.faceLoop i (orderedFaces i order) (order j.succ)) ^
        (if j = 1 then (1 : ℤ) else -1) := by
  let f := fun k : Fin 3 =>
    TetrahedronFacePinch.faceLoop (B := B) i (orderedFaces i order) (order k.succ)
  have hc : loopClass (attachmentBand (B := B) i order (fanBandIndex j)) =
      loopClass (fanFaceLoop (B := B) i order j) :=
    Quotient.sound (s := GenLoop.Homotopic.setoid (Fin 2) (base (sphereBase (K := K) (B := B))))
      ⟨fanBandHomotopy i order j⟩
  rw [hc]
  fin_cases j
  · change loopClass (GenLoop.symmAt 0 (f 0)) = _
    norm_num
    exact (HomotopyGroup.inv_spec (i := (0 : Fin 2))).symm
  · change loopClass (f 1) = _
    norm_num [f]
  · change loopClass (GenLoop.congr _ (Equiv.swap 0 1) (f 2)) = _
    norm_num
    have hs : loopClass (GenLoop.congr _ (Equiv.swap 0 1) (f 2)) =
        loopClass (GenLoop.symmAt 0 (f 2)) :=
      Quotient.sound (s := GenLoop.Homotopic.setoid (Fin 2) (base (sphereBase (K := K) (B := B))))
        ⟨swapReflectionHomotopy (f 2)⟩
    exact hs.trans (HomotopyGroup.inv_spec (i := (0 : Fin 2))).symm

private theorem attachmentBands_class (i : Tetrahedron K) (order : Fin 4 ≃ FaceIndex V i.val) :
    loopClass (GenLoop.transAt 0
      (GenLoop.transAt 0 (attachmentBand (B := B) i order 0) (attachmentBand i order 1))
      (GenLoop.transAt 0 (attachmentBand i order 2) (attachmentBand i order 3))) =
      loopClass (TetrahedronFacePinch.fourFaceStrips (B := B) i order fanLower fanUpper fan_lt).loop := by
  let f := fun k : Fin 4 =>
    TetrahedronFacePinch.faceLoop (B := B) i (orderedFaces i order) (order k)
  let leaf (k : Fin 4) : CubeStripCompression.StripSubdivision (Target K B) (base sphereBase) :=
    .patch fanLower fanUpper fan_lt (decide (k = 1 ∨ k = 3)) (f (![2, 3, 0, 1] k))
  have hleaf (k : Fin 4) :
      loopClass (attachmentBand (B := B) i order k) = loopClass (leaf k).loop := by
    rw [CubeStripCompression.stripSubdivision_class]
    fin_cases k
    · simpa [fanBandIndex, leaf, CubeStripCompression.StripSubdivision.factors, f] using
        fanBand_class (B := B) i order 1
    · simpa [fanBandIndex, leaf, CubeStripCompression.StripSubdivision.factors, f] using
        fanBand_class (B := B) i order 2
    · simpa [leaf, CubeStripCompression.StripSubdivision.factors, f] using
        oppositeBand_class (B := B) i order
    · simpa [fanBandIndex, leaf, CubeStripCompression.StripSubdivision.factors, f] using
        fanBand_class (B := B) i order 0
  let strips := CubeStripCompression.StripSubdivision.split
    (.split (leaf 0) (leaf 1)) (.split (leaf 2) (leaf 3))
  have hm (p q : GenLoop (Fin 2) (Target K B) (base sphereBase)) :
      loopClass (GenLoop.transAt 0 p q) = loopClass q * loopClass p :=
    (HomotopyGroup.mul_spec (i := (0 : Fin 2))).symm
  calc
    _ = loopClass strips.loop := by
      simp only [strips, CubeStripCompression.StripSubdivision.loop, hm, hleaf]
    _ = _ := by
      rw [CubeStripCompression.stripSubdivision_class, CubeStripCompression.stripSubdivision_class]
      simp [strips, leaf, TetrahedronFacePinch.fourFaceStrips,
        CubeStripCompression.StripSubdivision.factors, f]
      ac_rfl

/-- The actual charted tetrahedron attachment has the alternating product of the
four ordered face classes. Each face is evaluated in the target wedge, so a
collapsed face contributes the constant class. -/
theorem attachment_class
    {e : Collapse (core K B) ≃ₜ Target K B} (he : EvaluatesOnCharts e)
    (i : Tetrahedron K) (order : Fin 4 ≃ FaceIndex V i.val)
    (p : GenLoop (Fin 2) (Target K B) (base sphereBase))
    (hp : ∀ u, p u =
      e (FiniteThreeSkeletonQuotient.attaching K B ⟨i, chart i order (sphereQuotient u)⟩)) :
    loopClass p =
      loopClass (TetrahedronFacePinch.faceLoop i (orderedFaces i order) (order 0)) *
      (loopClass (TetrahedronFacePinch.faceLoop i (orderedFaces i order) (order 1)))⁻¹ *
      loopClass (TetrahedronFacePinch.faceLoop i (orderedFaces i order) (order 2)) *
      (loopClass (TetrahedronFacePinch.faceLoop i (orderedFaces i order) (order 3)))⁻¹ := by
  have h := (attachmentBandHomotopy he i order).cast (ContinuousMap.ext hp).symm rfl
  refine (Quotient.sound (s := GenLoop.Homotopic.setoid (Fin 2) (base (sphereBase (K := K) (B := B))))
    ⟨h⟩).trans ?_
  exact (attachmentBands_class i order).trans
    (TetrahedronFacePinch.fourFaceStrips_class i order fanLower fanUpper fan_lt)

private def coordinateArea (f g : ℝ → ℝ → ℝ) (s t s' t' : ℝ) : ℝ :=
  (f s' t - f s t) * (g s t' - g s t) - (g s' t - g s t) * (f s t' - f s t)

/-- The signed area in planar barycentric coordinates one and two is
negative, positive and negative on the outer faces in deletion order.
The reference coordinates have positive signed area for increasing parameter
increments in the interior. The inner face has positive affine scaling. -/
theorem fan_orientation (j : Fin 3) (s t s' t' : ℝ) :
    coordinateArea (fun x y => fanCoordinates j x y 1)
        (fun x y => fanCoordinates j x y 2) s t s' t' =
      (![(-1 : ℝ), 1, -1] : Fin 3 → ℝ) j *
        ((1 + s) / 12) * (s' - s) * (t' - t) ∧
    coordinateArea (fun x y => (1 - x) * y)
        (fun x y => (1 - x) * (1 - y)) s t s' t' =
      (1 - s) * (s' - s) * (t' - t) := by
  constructor
  · fin_cases j <;> simp [coordinateArea, fanCoordinates, edgeWeights] <;> ring
  · unfold coordinateArea
    ring

/-- Signed area in the ambient square for positive increments of the two
half-fan parameters. The signs are in outer-face deletion order. -/
theorem halfFanPatch_signedArea (j : Fin 3) (u : I^(Fin 2)) (r s : I) :
    let p := halfFanPatch j u
    let q := halfFanPatch j ![r, u 1]
    let w := halfFanPatch j ![u 0, s]
    ((q 0 : ℝ) - p 0) * ((w 1 : ℝ) - p 1) - ((q 1 : ℝ) - p 1) * ((w 0 : ℝ) - p 0) =
      (![(-1 : ℝ), 1, -1] : Fin 3 → ℝ) j * (1 - (u 0 : ℝ) / 2) / 6 *
        ((r : ℝ) - u 0) * ((s : ℝ) - u 1) := by
  dsimp only
  obtain ⟨h₀, h₁⟩ := halfFanPatch_coordinates j u
  obtain ⟨hr₀, hr₁⟩ := halfFanPatch_coordinates j ![r, u 1]
  obtain ⟨hs₀, hs₁⟩ := halfFanPatch_coordinates j ![u 0, s]
  rw [h₀, h₁, hr₀, hr₁, hs₀, hs₁]
  fin_cases j <;> simp <;> ring

/-- The positive opposite patch has the constant ambient-square area factor
one quarter. -/
theorem oppositePatch_signedArea (u : I^(Fin 2)) (r s : I) :
    let p := oppositePatch u
    let q := oppositePatch ![r, u 1]
    let w := oppositePatch ![u 0, s]
    ((q 0 : ℝ) - p 0) * ((w 1 : ℝ) - p 1) - ((q 1 : ℝ) - p 1) * ((w 0 : ℝ) - p 0) =
      ((r : ℝ) - u 0) * ((s : ℝ) - u 1) / 4 := by
  simp [oppositePatch]
  ring

#print axioms chart
#print axioms chart_base
#print axioms chart_oppositePatch
#print axioms oppositeAttachmentHomotopy
#print axioms chartedPinchCompression
#print axioms compressedPinch_apply_face
#print axioms chart_fanPatch
#print axioms fan_orientation
#print axioms chartedPinchRowHomotopy
#print axioms rowScaledPinch_apply_halfFan
#print axioms straightenedPinch_class
#print axioms straightenedPinch_apply_halfFan
#print axioms straightenedPinch_apply_opposite
#print axioms attachmentStraightening
#print axioms attachmentBandHomotopy
#print axioms attachment_class
#print axioms halfFanPatch_signedArea
#print axioms oppositePatch_signedArea

end D5.S3.Geometry.OrientedTetrahedronBoundary
