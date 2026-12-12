/- GID: D5/S3/Geometry/Gluing/CubeStripCompression
   generality: G
   mirror-B: D5/B/S3/Geometry/Gluing/CubeStripCompression
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Topology.Homotopy.HomotopyGroup]
   utility: none
   digest: Relative square homotopies compress loops into rectangles and read signed
     concatenations in the second homotopy group. -/
import D5.S3.Geometry.Gluing.CubeSphereWedge

/-! Boundary-relative compression for square loops in dyadic strips. -/

set_option autoImplicit false

noncomputable section

open Set Topology
open scoped unitInterval

namespace D5.S3.Geometry.CubeStripCompression

open CubeSphereWedge (loopClass)

variable {X : Type*} [TopologicalSpace X] {x : X}

/-- Rescale the rectangle with corners `a` and `b` onto the square, clamping
each coordinate to the unit interval. -/
def rectangleCoordinates (a b : I^(Fin 2)) (z : I^(Fin 2)) : I^(Fin 2) :=
  fun i => projIcc 0 1 zero_le_one (((z i : ℝ) - a i) / ((b i : ℝ) - a i))

private theorem rectangleCoordinates_edge (a b : I^(Fin 2)) (hab : ∀ i, a i < b i)
    (z : I^(Fin 2)) (i : Fin 2) (hi : z i ≤ a i ∨ b i ≤ z i) :
    rectangleCoordinates a b z i = 0 ∨ rectangleCoordinates a b z i = 1 := by
  have hpos : 0 < (b i : ℝ) - a i := sub_pos.mpr (hab i)
  rcases hi with hi | hi
  · exact Or.inl (projIcc_of_le_left _ (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hi) hpos.le))
  · exact Or.inr (projIcc_of_right_le _ ((le_div_iff₀ hpos).mpr (by
      simpa only [one_mul, sub_le_sub_iff_right] using (show (b i : ℝ) ≤ z i from hi))))

private theorem rectangleCoordinates_boundary (a b : I^(Fin 2)) (hab : ∀ i, a i < b i)
    (z : I^(Fin 2)) (i : Fin 2) (hi : z i ≤ a i ∨ b i ≤ z i) :
    rectangleCoordinates a b z ∈ Cube.boundary (Fin 2) :=
  ⟨i, rectangleCoordinates_edge a b hab z i hi⟩

/-- Evaluate a loop in the rescaled rectangle, with the basepoint on its
edges and everywhere outside its interior. -/
def compressRectangle (a b : I^(Fin 2)) (hab : ∀ i, a i < b i)
    (p : GenLoop (Fin 2) X x) : GenLoop (Fin 2) X x := by
  have hc : Continuous (rectangleCoordinates a b) := by
    apply continuous_pi
    intro i
    exact continuous_projIcc.comp (by fun_prop)
  refine ⟨⟨fun z => p (rectangleCoordinates a b z), p.1.continuous.comp hc⟩, ?_⟩
  rintro z ⟨i, hi | hi⟩
  · exact GenLoop.boundary p _ (rectangleCoordinates_boundary a b hab z i
      (Or.inl (hi ▸ (a i).2.1)))
  · exact GenLoop.boundary p _ (rectangleCoordinates_boundary a b hab z i
      (Or.inr (hi ▸ (b i).2.2)))

/-- A coordinate on or beyond a rectangle edge forces the compressed loop
to take the basepoint value. -/
theorem compressRectangle_eq_base (a b : I^(Fin 2)) (hab : ∀ i, a i < b i)
    (p : GenLoop (Fin 2) X x) (z : I^(Fin 2)) (i : Fin 2)
    (hi : z i ≤ a i ∨ b i ≤ z i) :
    compressRectangle a b hab p z = x :=
  GenLoop.boundary p _ (rectangleCoordinates_boundary a b hab z i hi)

/-- At a point with affine rectangle coordinates `u`, the compressed loop
evaluates the original loop at `u`, including on the rectangle edges. -/
theorem compressRectangle_apply_of_affine (a b : I^(Fin 2)) (hab : ∀ i, a i < b i)
    (p : GenLoop (Fin 2) X x) (z u : I^(Fin 2))
    (hu : ∀ i, (z i : ℝ) = a i + ((b i : ℝ) - a i) * u i) :
    compressRectangle a b hab p z = p u := by
  change p (rectangleCoordinates a b z) = p u
  congr 1
  funext i
  have hd : (b i : ℝ) - a i ≠ 0 := ne_of_gt (sub_pos.mpr (hab i))
  have hcoord : ((z i : ℝ) - a i) / ((b i : ℝ) - a i) = u i := by
    apply (div_eq_iff hd).mpr
    rw [hu i]
    ring
  unfold rectangleCoordinates
  rw [hcoord]
  exact projIcc_of_mem zero_le_one (u i).2

private def lowerEdge (a : I^(Fin 2)) (t : I) : I^(Fin 2) :=
  fun i => ⟨(t : ℝ) * a i,
    mul_nonneg t.2.1 (a i).2.1, (mul_le_of_le_one_left (a i).2.1 t.2.2).trans (a i).2.2⟩

private def upperEdge (b : I^(Fin 2)) (t : I) : I^(Fin 2) :=
  fun i => ⟨1 - (t : ℝ) * (1 - b i),
    sub_nonneg.mpr ((mul_le_of_le_one_left (sub_nonneg.mpr (b i).2.2) t.2.2).trans
      (sub_le_self _ (b i).2.1)),
    sub_le_self _ (mul_nonneg t.2.1 (sub_nonneg.mpr (b i).2.2))⟩

private theorem edges_lt (a b : I^(Fin 2)) (hab : ∀ i, a i < b i) (t : I) (i : Fin 2) :
    lowerEdge a t i < upperEdge b t i := by
  change (t : ℝ) * a i < 1 - (t : ℝ) * (1 - b i)
  have hwidth : (a i : ℝ) < b i := hab i
  rcases eq_or_lt_of_le t.2.1 with ht | ht
  · rw [← ht]
    norm_num
  · nlinarith [mul_pos ht (sub_pos.mpr hwidth), t.2.2]

/-- Move the edges linearly from the unit square to the prescribed
rectangle. The resulting homotopy fixes the whole square boundary. -/
def rectangleHomotopy (a b : I^(Fin 2)) (hab : ∀ i, a i < b i)
    (p : GenLoop (Fin 2) X x) :
    p.1.HomotopyRel (compressRectangle a b hab p).1 (Cube.boundary (Fin 2)) := by
  let coordinates (w : I × (I^(Fin 2))) :=
    rectangleCoordinates (lowerEdge a w.1) (upperEdge b w.1) w.2
  have hc : Continuous coordinates := by
    apply continuous_pi
    intro i
    apply continuous_projIcc.comp
    change Continuous (fun w : I × (I^(Fin 2)) =>
      ((w.2 i : ℝ) - (w.1 : ℝ) * a i) /
        ((1 - (w.1 : ℝ) * (1 - b i)) - (w.1 : ℝ) * a i))
    exact Continuous.div (by fun_prop) (by fun_prop)
      (fun w => ne_of_gt (sub_pos.mpr (edges_lt a b hab w.1 i)))
  refine { toFun := fun w => p (coordinates w)
           continuous_toFun := p.1.continuous.comp hc
           map_zero_left := ?_
           map_one_left := ?_
           prop' := ?_ }
  · intro z
    change p (coordinates (0, z)) = p z
    congr 1
    funext i
    have h : ((z i : ℝ) - (0 : ℝ) * a i) /
        ((1 - (0 : ℝ) * (1 - b i)) - (0 : ℝ) * a i) = z i := by ring
    change projIcc 0 1 zero_le_one (((z i : ℝ) - (0 : ℝ) * a i) /
        ((1 - (0 : ℝ) * (1 - b i)) - (0 : ℝ) * a i)) = z i
    rw [h]
    exact projIcc_of_mem zero_le_one (z i).2
  · intro z
    change p (coordinates (1, z)) = p (rectangleCoordinates a b z)
    congr 1
    have ha : lowerEdge a 1 = a := by
      funext i
      apply Subtype.ext
      simp [lowerEdge]
    have hb : upperEdge b 1 = b := by
      funext i
      apply Subtype.ext
      simp [upperEdge]
    simp only [coordinates, ha, hb]
  · intro t z hz
    change p (coordinates (t, z)) = p z
    rw [GenLoop.boundary p z hz]
    exact GenLoop.boundary (compressRectangle _ _ (edges_lt a b hab t) p) z hz

private def rowCoordinates (a b : I^(Fin 2)) (scale : ℝ) (z : I^(Fin 2)) : I^(Fin 2) :=
  ![rectangleCoordinates a b z 0,
    projIcc 0 1 zero_le_one ((scale * (z 1 : ℝ) - a 1) / ((b 1 : ℝ) - a 1))]

/-- Compress in the first coordinate and rescale each transverse row by a
positive factor. The top edge remains outside the supported rectangle. -/
def rowScaledRectangle (a b : I^(Fin 2)) (hab : ∀ j, a j < b j)
    (scale : C(I, ℝ)) (hscale : ∀ r, (b 1 : ℝ) ≤ scale r)
    (p : GenLoop (Fin 2) X x) : GenLoop (Fin 2) X x := by
  have hpos : 0 < (b 1 : ℝ) - a 1 := sub_pos.mpr (hab 1)
  refine ⟨⟨fun z => p (rowCoordinates a b (scale (z 0)) z), p.1.continuous.comp ?_⟩, ?_⟩
  · apply continuous_pi
    intro j
    fin_cases j
    · change Continuous (fun z => rectangleCoordinates a b z 0)
      exact continuous_projIcc.comp (by fun_prop)
    · change Continuous (fun z : I^(Fin 2) => projIcc 0 1 zero_le_one
        ((scale (z 0) * (z 1 : ℝ) - a 1) / ((b 1 : ℝ) - a 1)))
      apply continuous_projIcc.comp
      fun_prop
  · rintro z ⟨j, hj⟩
    apply GenLoop.boundary
    fin_cases j
    · have hh : z 0 = 0 ∨ z 0 = 1 := hj
      have he : z 0 ≤ a 0 ∨ b 0 ≤ z 0 := by
        rcases hh with h | h
        · rw [h]
          exact Or.inl (a 0).2.1
        · rw [h]
          exact Or.inr (b 0).2.2
      exact ⟨0, rectangleCoordinates_edge a b hab z 0 he⟩
    · have hh : z 1 = 0 ∨ z 1 = 1 := hj
      refine ⟨1, ?_⟩
      rcases hh with h | h
      · left
        change projIcc 0 1 zero_le_one
          ((scale (z 0) * (z 1 : ℝ) - a 1) / ((b 1 : ℝ) - a 1)) = 0
        rw [h]
        exact projIcc_of_le_left _ (div_nonpos_of_nonpos_of_nonneg
          (by simp [(a 1).2.1]) hpos.le)
      · right
        change projIcc 0 1 zero_le_one
          ((scale (z 0) * (z 1 : ℝ) - a 1) / ((b 1 : ℝ) - a 1)) = 1
        rw [h]
        apply projIcc_of_right_le
        apply (le_div_iff₀ hpos).2
        change 1 * ((b 1 : ℝ) - a 1) ≤ scale (z 0) * 1 - a 1
        simpa only [one_mul, mul_one, sub_le_sub_iff_right] using hscale (z 0)

/-- Non-basepoint values require both coordinates to lie strictly between
the corresponding edges in the scaled coordinates. -/
theorem rowScaledRectangle_of_ne_base (a b : I^(Fin 2)) (hab : ∀ j, a j < b j)
    (scale : C(I, ℝ)) (hscale : ∀ r, (b 1 : ℝ) ≤ scale r)
    (p : GenLoop (Fin 2) X x) (z : I^(Fin 2))
    (hz : rowScaledRectangle a b hab scale hscale p z ≠ x) :
    a 0 < z 0 ∧ z 0 < b 0 ∧
      (a 1 : ℝ) < scale (z 0) * (z 1 : ℝ) ∧ scale (z 0) * (z 1 : ℝ) < b 1 := by
  have hnb : rowCoordinates a b (scale (z 0)) z ∉ Cube.boundary (Fin 2) :=
    fun h => hz (GenLoop.boundary p _ h)
  have h₀ : ¬ (z 0 ≤ a 0 ∨ b 0 ≤ z 0) := fun h =>
    hnb ⟨0, rectangleCoordinates_edge a b hab z 0 h⟩
  have hpos : 0 < (b 1 : ℝ) - a 1 := sub_pos.mpr (hab 1)
  refine ⟨lt_of_not_ge (fun h => h₀ (Or.inl h)), lt_of_not_ge (fun h => h₀ (Or.inr h)),
    lt_of_not_ge ?_, lt_of_not_ge ?_⟩
  · intro h
    apply hnb
    refine ⟨1, Or.inl ?_⟩
    exact projIcc_of_le_left zero_le_one
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hpos.le)
  · intro h
    apply hnb
    refine ⟨1, Or.inr ?_⟩
    exact projIcc_of_right_le zero_le_one ((le_div_iff₀ hpos).mpr (by linarith))

/-- Unit row scale gives the original compression at every point. -/
theorem rowScaledRectangle_one (a b : I^(Fin 2)) (hab : ∀ j, a j < b j)
    (h : ∀ r : I, (b 1 : ℝ) ≤ (ContinuousMap.const I (1 : ℝ)) r)
    (p : GenLoop (Fin 2) X x) (z : I^(Fin 2)) :
    rowScaledRectangle a b hab (ContinuousMap.const I 1) h p z = compressRectangle a b hab p z := by
  change p (rowCoordinates a b 1 z) = p (rectangleCoordinates a b z)
  apply congrArg (fun u : I^(Fin 2) => p u)
  funext j
  fin_cases j
  · rfl
  · change projIcc 0 1 zero_le_one ((1 * (z 1 : ℝ) - a 1) / ((b 1 : ℝ) - a 1)) = _
    rw [one_mul]
    rfl

/-- Interpolate from ordinary compression to row-dependent transverse
rescaling. Every intermediate map fixes the square boundary. -/
def rowScaledRectangleHomotopy (a b : I^(Fin 2)) (hab : ∀ j, a j < b j)
    (scale : C(I, ℝ)) (hscale : ∀ r, (b 1 : ℝ) ≤ scale r)
    (p : GenLoop (Fin 2) X x) :
    (compressRectangle a b hab p).1.HomotopyRel
      (rowScaledRectangle a b hab scale hscale p).1 (Cube.boundary (Fin 2)) := by
  let k (u : I) : C(I, ℝ) := ⟨fun r => 1 + (u : ℝ) * (scale r - 1), by
    fun_prop⟩
  have hk (u r : I) : (b 1 : ℝ) ≤ k u r := by
    change (b 1 : ℝ) ≤ 1 + (u : ℝ) * (scale r - 1)
    nlinarith [mul_nonneg u.2.1 (sub_nonneg.mpr (hscale r)),
      mul_nonneg (sub_nonneg.mpr u.2.2) (sub_nonneg.mpr (b 1).2.2)]
  let F (w : I × (I^(Fin 2))) := rowScaledRectangle a b hab (k w.1) (hk w.1) p w.2
  have hF : Continuous F := by
    apply p.1.continuous.comp
    apply continuous_pi
    intro j
    fin_cases j
    · change Continuous (fun w : I × (I^(Fin 2)) => rectangleCoordinates a b w.2 0)
      exact continuous_projIcc.comp (by fun_prop)
    · change Continuous (fun w : I × (I^(Fin 2)) => projIcc 0 1 zero_le_one
        (((1 + (w.1 : ℝ) * (scale (w.2 0) - 1)) * (w.2 1 : ℝ) - a 1) /
          ((b 1 : ℝ) - a 1)))
      apply continuous_projIcc.comp
      fun_prop
  refine { toFun := F
           continuous_toFun := hF
           map_zero_left := fun z => ?_
           map_one_left := fun z => ?_
           prop' := fun t z hz => (GenLoop.boundary (rowScaledRectangle a b hab
             (k t) (hk t) p) z hz).trans (GenLoop.boundary (compressRectangle a b hab p) z hz).symm }
  · change F (0, z) = compressRectangle a b hab p z
    change p (rowCoordinates a b (k 0 (z 0)) z) = p _
    apply congrArg (fun u : I^(Fin 2) => p u)
    funext j
    fin_cases j
    · rfl
    · change projIcc 0 1 zero_le_one
        (((1 + (0 : ℝ) * (scale (z 0) - 1)) * (z 1 : ℝ) - a 1) /
          ((b 1 : ℝ) - a 1)) = rectangleCoordinates a b z 1
      simp [rectangleCoordinates]
  · change F (1, z) = rowScaledRectangle a b hab scale hscale p z
    change p (rowCoordinates a b (k 1 (z 0)) z) = p (rowCoordinates a b (scale (z 0)) z)
    apply congrArg (fun u : I^(Fin 2) => p u)
    funext j
    fin_cases j
    · rfl
    · change projIcc 0 1 zero_le_one
        (((1 + (1 : ℝ) * (scale (z 0) - 1)) * (z 1 : ℝ) - a 1) /
          ((b 1 : ℝ) - a 1)) = _
      have he : 1 + (1 : ℝ) * (scale (z 0) - 1) = scale (z 0) := by ring
      rw [he]
      rfl

/-- Dividing the second coordinate by the first on the supported rows
straightens the coordinate map `(r, v) ↦ (r, r * v)`. The denominator is
bounded below on the whole square by the positive lower edge of the support. -/
def triangularRowScale (c : I) (hc : 0 < (c : ℝ)) : C(I, ℝ) :=
  ⟨fun r => (c : ℝ) / max (c : ℝ) (r : ℝ), by
    exact continuous_const.div (continuous_const.max continuous_subtype_val)
      (fun r => ne_of_gt (hc.trans_le (le_max_left _ _)))⟩

theorem le_triangularRowScale (c : I) (hc : 0 < (c : ℝ)) (r : I) :
    (c : ℝ) ≤ triangularRowScale c hc r := by
  change (c : ℝ) ≤ (c : ℝ) / max (c : ℝ) (r : ℝ)
  apply (le_div_iff₀ (hc.trans_le (le_max_left _ _))).2
  exact mul_le_of_le_one_right hc.le (max_le c.2.2 r.2.2)

/-- A triangular coordinate change becomes an axis-aligned rectangle after
the row-rescaling homotopy. The equality holds on the entire parameter
square, including the regions where both maps take the basepoint value. -/
theorem rowScaledRectangle_apply_triangular (a b a' b' : I^(Fin 2))
    (hab : ∀ j, a j < b j) (hab' : ∀ j, a' j < b' j)
    (hc : 0 < (a 0 : ℝ)) (hb : (b 1 : ℝ) ≤ a 0)
    (ha₀ : a' 0 = a 0) (hb₀ : b' 0 = b 0)
    (ha₁ : (a 1 : ℝ) = (a 0 : ℝ) * (a' 1 : ℝ))
    (hb₁ : (b 1 : ℝ) = (a 0 : ℝ) * (b' 1 : ℝ))
    (p : GenLoop (Fin 2) X x) (z u : I^(Fin 2))
    (hu₀ : z 0 = u 0) (hu₁ : (z 1 : ℝ) = (u 0 : ℝ) * (u 1 : ℝ)) :
    rowScaledRectangle a b hab (triangularRowScale (a 0) hc)
      (fun r => hb.trans (le_triangularRowScale (a 0) hc r)) p z =
      compressRectangle a' b' hab' p u := by
  have hfirst : rowCoordinates a b (triangularRowScale (a 0) hc (z 0)) z 0 =
      rectangleCoordinates a' b' u 0 := by
    change rectangleCoordinates a b z 0 = _
    simp only [rectangleCoordinates, hu₀, ha₀, hb₀]
  by_cases h : a 0 ≤ u 0
  · change p (rowCoordinates a b (triangularRowScale (a 0) hc (z 0)) z) =
      p (rectangleCoordinates a' b' u)
    apply congrArg (fun w : I^(Fin 2) => p w)
    funext j
    fin_cases j
    · exact hfirst
    · have hr : 0 < (u 0 : ℝ) := hc.trans_le h
      have hs : triangularRowScale (a 0) hc (z 0) * (z 1 : ℝ) =
          (a 0 : ℝ) * (u 1 : ℝ) := by
        change (a 0 : ℝ) / max (a 0 : ℝ) (z 0 : ℝ) * (z 1 : ℝ) = _
        rw [hu₀, hu₁, max_eq_right (show (a 0 : ℝ) ≤ u 0 from h), ← mul_assoc,
          div_mul_cancel₀ _ hr.ne']
      change projIcc 0 1 zero_le_one
          ((triangularRowScale (a 0) hc (z 0) * (z 1 : ℝ) - a 1) / ((b 1 : ℝ) - a 1)) =
        projIcc 0 1 zero_le_one (((u 1 : ℝ) - a' 1) / ((b' 1 : ℝ) - a' 1))
      rw [hs, ha₁, hb₁, ← mul_sub, ← mul_sub, mul_div_mul_left _ _ hc.ne']
  · have he : u 0 ≤ a' 0 := ha₀ ▸ (le_of_lt (lt_of_not_ge h))
    have hz := rectangleCoordinates_edge a' b' hab' u 0 (Or.inl he)
    change p (rowCoordinates a b (triangularRowScale (a 0) hc (z 0)) z) =
      p (rectangleCoordinates a' b' u)
    rw [GenLoop.boundary p _ ⟨0, hz⟩]
    exact GenLoop.boundary p _ ⟨0, hfirst ▸ hz⟩

/-- The value of a family of maps with at most one non-basepoint value at
each argument. -/
def disjointValue {J A : Type*} (f : J → A → X) (z : A) : X := by
  classical
  exact if h : ∃ j, f j z ≠ x then f h.choose z else x

omit [TopologicalSpace X] in
theorem disjointValue_eq {J A : Type*} {f : J → A → X}
    (hd : ∀ z j k, f j z ≠ x → f k z ≠ x → j = k)
    {z : A} {j : J} (hj : f j z ≠ x) : disjointValue (x := x) f z = f j z := by
  classical
  have h : ∃ k, f k z ≠ x := ⟨j, hj⟩
  rw [disjointValue, dite_eq_left h, hd z h.choose j h.choose_spec hj]

omit [TopologicalSpace X] in
theorem disjointValue_base {J A : Type*} {f : J → A → X}
    {z : A} (h : ∀ j, f j z = x) : disjointValue (x := x) f z = x := by
  classical
  exact dite_eq_right (fun ⟨j, hj⟩ => hj (h j))

/-- Simultaneous motion of finitely many square loops with disjoint non-basepoint
sets gives a single homotopy relative to the entire square boundary. The two
endpoint maps are specified by their values on the pieces and on their common
basepoint region. -/
def disjointMotion {J : Type*} [Finite J]
    {p q : GenLoop (Fin 2) X x} {p₀ p₁ : J → GenLoop (Fin 2) X x}
    (H : ∀ j, (p₀ j).1.HomotopyRel (p₁ j).1 (Cube.boundary (Fin 2)))
    (hd : ∀ w j k, H j w ≠ x → H k w ≠ x → j = k)
    (h₀ : ∀ z, p z = disjointValue (x := x) (fun j u => p₀ j u) z)
    (h₁ : ∀ z, q z = disjointValue (x := x) (fun j u => p₁ j u) z) :
    p.1.HomotopyRel q.1 (Cube.boundary (Fin 2)) := by
  classical
  let f : J → I × (I^(Fin 2)) → X := fun j w => H j w
  let F := disjointValue (x := x) f
  have hF : Continuous F := by
    refine continuous_def.mpr fun U hU => ?_
    by_cases hx : x ∈ U
    · have hpre : F ⁻¹' U = ⋂ j, f j ⁻¹' U := by
        ext w
        simp only [mem_preimage, mem_iInter]
        by_cases hw : ∃ j, f j w ≠ x
        · rw [show F w = f hw.choose w from disjointValue_eq hd hw.choose_spec]
          refine ⟨fun h j => ?_, fun h => h hw.choose⟩
          by_cases hj : f j w = x
          · rwa [hj]
          · rwa [hd w j hw.choose hj hw.choose_spec]
        · have hb : ∀ j, f j w = x := fun j => not_ne_iff.mp (fun hj => hw ⟨j, hj⟩)
          rw [show F w = x from disjointValue_base hb]
          simp only [hb]
          exact ⟨fun _ _ => hx, fun _ => hx⟩
      rw [hpre]
      exact isOpen_iInter_of_finite (fun j => hU.preimage (H j).continuous)
    · have hpre : F ⁻¹' U = ⋃ j, f j ⁻¹' U := by
        ext w
        simp only [mem_preimage, mem_iUnion]
        constructor
        · intro hw
          by_cases he : ∃ j, f j w ≠ x
          · exact ⟨he.choose, by
              rwa [← show F w = f he.choose w from disjointValue_eq hd he.choose_spec]⟩
          · have hb : ∀ j, f j w = x := fun j => not_ne_iff.mp
              (fun hj => he ⟨j, hj⟩)
            exact (hx (show x ∈ U by
              rwa [← show F w = x from disjointValue_base hb])).elim
        · rintro ⟨j, hj⟩
          have hn : f j w ≠ x := fun he => hx (he ▸ hj)
          rwa [show F w = f j w from disjointValue_eq hd hn]
      rw [hpre]
      exact isOpen_iUnion (fun j => hU.preimage (H j).continuous)
  refine { toFun := F
           continuous_toFun := hF
           map_zero_left := fun z => ?_
           map_one_left := fun z => ?_
           prop' := fun t z hz => ?_ }
  · change F (0, z) = p z
    rw [h₀]
    have he : (fun j => f j (0, z)) = fun j => p₀ j z :=
      funext fun j => (H j).apply_zero z
    exact congrArg (fun g : J → X => disjointValue (x := x) (fun j (_ : Unit) => g j) ()) he
  · change F (1, z) = q z
    rw [h₁]
    have he : (fun j => f j (1, z)) = fun j => p₁ j z :=
      funext fun j => (H j).apply_one z
    exact congrArg (fun g : J → X => disjointValue (x := x) (fun j (_ : Unit) => g j) ()) he
  · change F (t, z) = p z
    rw [GenLoop.boundary p _ hz]
    exact disjointValue_base (fun j => ((H j).eq_fst t hz).trans
      (GenLoop.boundary (p₀ j) _ hz))

private def intervalPath (a b : I) : Path a b where
  toFun t := ⟨(1 - (t : ℝ)) * a + (t : ℝ) * b,
    convex_Icc 0 1 a.2 b.2 (sub_nonneg.mpr t.2.2) t.2.1 (by ring)⟩
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _
  source' := Subtype.ext (by simp)
  target' := Subtype.ext (by simp)

open GenLoop (toLoop fromLoop)

/-- Restrict a based square map to a vertical strip whose two vertical
edges already take the basepoint value. -/
def restrictStrip (p : GenLoop (Fin 2) X x) (a b : I)
    (ha : toLoop 0 p a = GenLoop.const) (hb : toLoop 0 p b = GenLoop.const) :
    GenLoop (Fin 2) X x :=
  fromLoop 0 (((intervalPath a b).map ((toLoop 0 p).continuous)).cast ha.symm hb.symm)

theorem restrictStrip_apply (p : GenLoop (Fin 2) X x) (a b : I)
    (ha : toLoop 0 p a = GenLoop.const) (hb : toLoop 0 p b = GenLoop.const)
    (z : I^(Fin 2)) :
    restrictStrip p a b ha hb z = p (Function.update z 0 (intervalPath a b (z 0))) := by
  rw [restrictStrip, GenLoop.fromLoop_apply]
  change toLoop 0 p (intervalPath a b (z 0)) (Cube.splitAt 0 z).snd = _
  rw [GenLoop.toLoop_apply]
  congr 1

/-- Changing a vertical cut to the midpoint gives the concatenation of the
restrictions, through a homotopy relative to the entire square boundary. -/
theorem restrictStrip_concat (p : GenLoop (Fin 2) X x) (a b c : I)
    (ha : toLoop 0 p a = GenLoop.const) (hb : toLoop 0 p b = GenLoop.const)
    (hc : toLoop 0 p c = GenLoop.const)
    (hab : (a : ℝ) < b) (hbc : (b : ℝ) < c) :
    GenLoop.Homotopic (restrictStrip p a c ha hc)
      (GenLoop.transAt 0 (restrictStrip p a b ha hb) (restrictStrip p b c hb hc)) := by
  let q := ((intervalPath a c).map ((toLoop 0 p).continuous)).cast ha.symm hc.symm
  let γ := (intervalPath a b).trans (intervalPath b c)
  let f : I → I := fun t => projIcc 0 1 zero_le_one
    (((γ t : ℝ) - a) / ((c : ℝ) - a))
  have hpos : 0 < (c : ℝ) - a := sub_pos.mpr (hab.trans hbc)
  have hf : Continuous f := continuous_projIcc.comp
    (((continuous_subtype_val.comp γ.continuous).sub continuous_const).div_const _)
  have hzero : f 0 = 0 := by
    change projIcc 0 1 zero_le_one (((γ 0 : ℝ) - a) / ((c : ℝ) - a)) = 0
    rw [γ.source]
    simp
  have hone : f 1 = 1 := by
    change projIcc 0 1 zero_le_one (((γ 1 : ℝ) - a) / ((c : ℝ) - a)) = 1
    rw [γ.target, div_self hpos.ne']
    exact projIcc_of_right_le zero_le_one le_rfl
  have hγ (t : I) : intervalPath a c (f t) = γ t := by
    have hbounds : (a : ℝ) ≤ γ t ∧ (γ t : ℝ) ≤ c := by
      have segment_bounds (d e u : I) (hde : (d : ℝ) ≤ e) :
          (d : ℝ) ≤ intervalPath d e u ∧ (intervalPath d e u : ℝ) ≤ e := by
        change (d : ℝ) ≤ (1 - (u : ℝ)) * d + (u : ℝ) * e ∧
          (1 - (u : ℝ)) * d + (u : ℝ) * e ≤ (e : ℝ)
        constructor <;> nlinarith [mul_nonneg u.2.1 (sub_nonneg.mpr hde),
          mul_nonneg (sub_nonneg.mpr u.2.2) (sub_nonneg.mpr hde)]
      dsimp [γ]
      rw [Path.trans_apply]
      split_ifs
      · exact ⟨(segment_bounds _ _ _ hab.le).1,
          (segment_bounds _ _ _ hab.le).2.trans hbc.le⟩
      · exact ⟨hab.le.trans (segment_bounds _ _ _ hbc.le).1,
          (segment_bounds _ _ _ hbc.le).2⟩
    have hm : ((γ t : ℝ) - a) / ((c : ℝ) - a) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hbounds.1) hpos.le,
        (div_le_one hpos).2 (sub_le_sub_right hbounds.2 _)⟩
    have hfval : (f t : ℝ) = ((γ t : ℝ) - a) / ((c : ℝ) - a) := by
      unfold f
      rw [projIcc_of_mem zero_le_one hm]
    apply Subtype.ext
    change (1 - (f t : ℝ)) * a + (f t : ℝ) * c = γ t
    rw [hfval]
    field_simp
    ring
  have he : q.reparam f hf hzero hone =
      (((intervalPath a b).map ((toLoop 0 p).continuous)).cast ha.symm hb.symm).trans
        (((intervalPath b c).map ((toLoop 0 p).continuous)).cast hb.symm hc.symm) := by
    apply Path.ext
    funext t
    change toLoop 0 p (intervalPath a c (f t)) = _
    rw [hγ, Path.trans_apply, Path.trans_apply]
    split_ifs <;> rfl
  apply GenLoop.homotopicFrom 0
  simpa only [restrictStrip, ← GenLoop.fromLoop_trans_toLoop, GenLoop.to_from, ← he] using
    (show q.Homotopic (q.reparam f hf hzero hone) from
      ⟨Path.Homotopy.reparam q f hf hzero hone⟩)

/-- The unrestricted strip parametrization is the original square loop. -/
theorem restrictStrip_full (p : GenLoop (Fin 2) X x)
    (h₀ : toLoop 0 p 0 = GenLoop.const) (h₁ : toLoop 0 p 1 = GenLoop.const) :
    restrictStrip p 0 1 h₀ h₁ = p := by
  ext z
  rw [restrictStrip_apply]
  have h : intervalPath 0 1 (z 0) = z 0 := Subtype.ext (by simp [intervalPath])
  rw [h, Function.update_eq_self]

/-- A dyadic subdivision along coordinate zero. A leaf can be empty or carry
one rectangle, specified in the leaf's rescaled square coordinates. -/
inductive StripSubdivision (X : Type*) [TopologicalSpace X] (x : X)
  | empty
  | patch (a b : I^(Fin 2)) (hab : ∀ i, a i < b i) (reverse : Bool)
      (p : GenLoop (Fin 2) X x)
  | split (left right : StripSubdivision X x)

namespace StripSubdivision

/-- The actual map of the subdivided square. Each split evaluates its children
on their respective half-cubes. A reversed patch reflects the first coordinate
of its rectangle coordinates before evaluating the original loop. -/
def loop : StripSubdivision X x → GenLoop (Fin 2) X x
  | .empty => GenLoop.const
  | .patch a b hab reverse p => compressRectangle a b hab (if reverse then GenLoop.symmAt 0 p else p)
  | .split left right => GenLoop.transAt 0 left.loop right.loop

/-- The ordered list of loop classes contributed by the nonempty leaves. -/
def factors : StripSubdivision X x → List (HomotopyGroup.Pi 2 X x)
  | .empty => []
  | .patch _ _ _ reverse p => [loopClass p ^ (if reverse then (-1 : ℤ) else 1)]
  | .split left right => left.factors ++ right.factors

end StripSubdivision

open StripSubdivision (loop factors)

/-- The class of the actual dyadic map is the product of its signed leaf
classes. The factors are listed in the geometric left-to-right order. -/
theorem stripSubdivision_class (s : StripSubdivision X x) : loopClass s.loop = s.factors.prod := by
  induction s with
  | empty => exact (HomotopyGroup.one_def (N := Fin 2)).symm
  | patch a b hab reverse p =>
    let q := if reverse then GenLoop.symmAt 0 p else p
    have hrel : GenLoop.Homotopic q (loop (.patch a b hab reverse p)) :=
      ⟨rectangleHomotopy a b hab q⟩
    have h : loopClass (loop (.patch a b hab reverse p)) = loopClass q :=
      (Quotient.sound (s := GenLoop.Homotopic.setoid (Fin 2) x) hrel).symm
    rw [h]
    cases reverse with
    | false => simp [q, factors]
    | true =>
      change loopClass (GenLoop.symmAt 0 p) = (loopClass p ^ (-1 : ℤ)) * 1
      rw [mul_one, zpow_neg_one]
      exact (HomotopyGroup.inv_spec (i := (0 : Fin 2)) (p := p)).symm
  | split left right hl hr =>
    rw [loop, factors, List.prod_append, ← hl, ← hr, mul_comm]
    exact (HomotopyGroup.mul_spec (i := (0 : Fin 2))).symm

#print axioms rowScaledRectangleHomotopy
#print axioms rowScaledRectangle_apply_triangular
#print axioms disjointMotion

end D5.S3.Geometry.CubeStripCompression
