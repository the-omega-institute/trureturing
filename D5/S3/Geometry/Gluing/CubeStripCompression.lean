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

private theorem rectangleCoordinates_boundary (a b : I^(Fin 2)) (hab : ∀ i, a i < b i)
    (z : I^(Fin 2)) (i : Fin 2) (hi : z i ≤ a i ∨ b i ≤ z i) :
    rectangleCoordinates a b z ∈ Cube.boundary (Fin 2) := by
  have hpos : 0 < (b i : ℝ) - a i := sub_pos.mpr (hab i)
  refine ⟨i, ?_⟩
  rcases hi with hi | hi
  · exact Or.inl (projIcc_of_le_left _ (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hi) hpos.le))
  · exact Or.inr (projIcc_of_right_le _ ((le_div_iff₀ hpos).mpr (by
      simpa only [one_mul, sub_le_sub_iff_right] using (show (b i : ℝ) ≤ z i from hi))))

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

#print axioms disjointMotion

end D5.S3.Geometry.CubeStripCompression
