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

#print axioms chart
#print axioms chart_base

end D5.S3.Geometry.OrientedTetrahedronBoundary
