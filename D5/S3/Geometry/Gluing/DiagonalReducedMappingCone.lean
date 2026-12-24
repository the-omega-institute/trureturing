/- GID: D5/S3/Geometry/Gluing/DiagonalReducedMappingCone
   generality: G
   mirror-B: D5/B/S3/Geometry/Gluing/DiagonalReducedMappingCone
   mirror-E: none(waiver:reduced-mapping-cone)
   anchors: [mathlib/module/Mathlib.Topology.CompactOpen]
   utility: none
   digest: The reduced cone of an identity and zero block splits as a wedge of cube spheres. -/

import D5.S3.Geometry.Gluing.ReducedCylinder
import D5.S3.Geometry.Gluing.CubeSphereWedge

/-! A single reduced cylinder on an ordinary wedge and its coned-cell realization. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Set Topology
open scoped BigOperators ContinuousMap unitInterval

namespace D5.S3.Geometry.Gluing.ReducedMappingCone

open FiniteAttachmentHomotopy
open FiniteConeCollapse
open FiniteSubcomplexCylinder (Space Subspace)
open FiniteConeUnionWedge (Collapse collapseMap subsetSetoid)
open CompactWedgeFiniteFactor (FamilyWedge point point_base)
open SingletonRetractionBasedInverse (BasedEquivalence)

universe u

section Diagonal

open CubeSphereWedge
open CompactWedgeFiniteFactor (base)

/-- The quotient of the three-cube by its boundary. -/
abbrev CubeSphereThree := Collapse (Cube.boundary (Fin 3))

/-- The collapsed boundary of the three-cube. -/
def cubeSphereThreeBase : CubeSphereThree :=
  collapseMap (Cube.boundary (Fin 3)) (fun _ => 0)

private abbrev cubeThree : C(I^(Fin 3), CubeSphereThree) := collapseMap _

private theorem cubeThree_boundary (z : I^(Fin 3)) (hz : z ∈ Cube.boundary (Fin 3)) :
    cubeThree z = cubeSphereThreeBase :=
  Quotient.sound (Or.inr ⟨hz, ⟨0, Or.inl rfl⟩⟩)

private def wedgeFamily {J P T : Type*} {X : J → Type*} [TopologicalSpace P]
    [LocallyCompactSpace P] [TopologicalSpace T] [∀ j, TopologicalSpace (X j)]
    (b : ∀ j, X j) (p : C(P, T)) (f : ∀ j, C(P × X j, T))
    (hf : ∀ j t, f j (t, b j) = p t) : C(P × FamilyWedge b, T) :=
  (descendWedge b (fun j => ((f j).comp ContinuousMap.prodSwap).curry)
    (fun j => ContinuousMap.ext (hf j))).uncurry.comp ContinuousMap.prodSwap

private theorem wedgeExt {J : Type*} {X : J → Type*} {T : Type*}
    [∀ j, TopologicalSpace (X j)] [TopologicalSpace T] (b : ∀ j, X j)
    {f g : C(FamilyWedge b, T)} (h₀ : f (base b) = g (base b))
    (h : ∀ j x, f (point b j x) = g (point b j x)) : f = g := by
  ext z
  obtain ⟨z, rfl⟩ := Quotient.mk_surjective z
  rcases z with ⟨⟨⟩⟩ | ⟨j, x⟩
  · exact h₀
  · exact h j x

private def cubeLift {J : Type*} {T : Type*} [TopologicalSpace T] (F : C(I^J, T))
    (b : T) (h : ∀ z ∈ Cube.boundary J, F z = b) : C(Collapse (Cube.boundary J), T) := by
  have respects (x y) (hxy : (subsetSetoid (Cube.boundary J)).r x y) : F x = F y := by
    rcases hxy with rfl | ⟨hx, hy⟩
    · rfl
    · exact (h x hx).trans (h y hy).symm
  exact ⟨Quotient.lift F respects, F.continuous.quotient_lift respects⟩

private def packCube : C(I × (I^(Fin 2)), I^(Fin 3)) := by
  refine ⟨fun p => Fin.cons p.1 p.2, continuous_pi fun i => ?_⟩
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero]
    exact continuous_fst
  · simp only [Fin.cons_succ]
    exact (continuous_apply j).comp continuous_snd

private theorem packCube_boundary {t : I} {z : I^(Fin 2)}
    (h : t = 0 ∨ t = 1 ∨ z ∈ Cube.boundary (Fin 2)) :
    packCube (t, z) ∈ Cube.boundary (Fin 3) := by
  rcases h with ht | ht | ⟨j, hj⟩
  · exact ⟨0, Or.inl (by simpa [packCube] using ht)⟩
  · exact ⟨0, Or.inr (by simpa [packCube] using ht)⟩
  · exact ⟨j.succ, by simpa [packCube] using hj⟩

private def suspensionPoint : C(I × Sphere, CubeSphereThree) := by
  let raw := cubeThree.comp packCube
  let lifted := cubeLift (raw.comp ContinuousMap.prodSwap).curry (ContinuousMap.const I cubeSphereThreeBase)
    (fun z hz => ContinuousMap.ext fun t => cubeThree_boundary _ (packCube_boundary (Or.inr (Or.inr hz))))
  exact lifted.uncurry.comp ContinuousMap.prodSwap

private theorem suspensionPoint_boundary (t : I) (x : Sphere)
    (h : t = 0 ∨ t = 1 ∨ x = sphereBase) :
    suspensionPoint (t, x) = cubeSphereThreeBase := by
  obtain ⟨z, rfl⟩ := Quotient.mk_surjective x
  change cubeThree (packCube (t, z)) = _
  apply cubeThree_boundary
  rcases h with ht | ht | hx
  · exact packCube_boundary (Or.inl ht)
  · exact packCube_boundary (Or.inr (Or.inl ht))
  · rcases Quotient.exact hx with hz | ⟨hz, _⟩
    · subst z
      exact packCube_boundary (Or.inr (Or.inr ⟨0, Or.inl rfl⟩))
    · exact packCube_boundary (Or.inr (Or.inr hz))

variable (R K C : Type u)

private abbrev sphereMarks (J : Type u) := fun _ : J => sphereBase
private abbrev mixedSpheres (j : C ⊕ K) : Type :=
  Sum.elim (fun _ => Sphere) (fun _ => CubeSphereThree) j

private instance mixedSphereTopology (j : C ⊕ K) :
    TopologicalSpace (mixedSpheres K C j) := by
  cases j <;> dsimp [mixedSpheres] <;> infer_instance

private abbrev mixedMarks (j : C ⊕ K) : mixedSpheres K C j :=
  Sum.rec (motive := fun j => mixedSpheres K C j)
    (fun _ => sphereBase) (fun _ => cubeSphereThreeBase) j

/-- The exact block attaching map, given by the matching inclusion on the
first summands and the constant map on the second summands. -/
def blockAttaching : C(SphereWedge (R ⊕ K), SphereWedge (R ⊕ C)) :=
  descendWedge (sphereMarks (R ⊕ K))
    (Sum.elim (fun i : R => point (sphereMarks (R ⊕ C)) (.inl i))
      (fun _ : K => ContinuousMap.const Sphere (base (sphereMarks (R ⊕ C))))) (by
        rintro (i | i)
        · exact point_base (sphereMarks (R ⊕ C)) (.inl i)
        · rfl)

private abbrev sb := base (sphereMarks (R ⊕ K))
private abbrev tb := base (sphereMarks (R ⊕ C))
/-- A wedge with a cube two-sphere for each index in `C` and a cube
three-sphere for each index in `K`. -/
abbrev MixedSphereWedge := FamilyWedge (mixedMarks K C)

/-- The common point of the mixed wedge. -/
abbrev mixedSphereWedgeBase : MixedSphereWedge K C := base (mixedMarks K C)

private abbrev mb := mixedSphereWedgeBase K C
private abbrev bc := blockAttaching R K C
private abbrev BCone := ReducedCylinder (sb R K) (bc R K C)
private abbrev ct := target (sb R K) (bc R K C)
private abbrev cc := cylinder (sb R K) (bc R K C)

@[simp] private theorem block_left (i : R) (x : Sphere) :
    bc R K C (point (sphereMarks (R ⊕ K)) (.inl i) x) =
      point (sphereMarks (R ⊕ C)) (.inl i) x := rfl

@[simp] private theorem block_right (i : K) (x : Sphere) :
    bc R K C (point (sphereMarks (R ⊕ K)) (.inr i) x) = tb R C := rfl

private def blockCollapse : C(BCone R K C, FamilyWedge (mixedMarks K C)) := by
  let S := sphereMarks (R ⊕ K)
  let T := sphereMarks (R ⊕ C)
  let M := mixedMarks K C
  let y := mb K C
  let onTarget : C(FamilyWedge T, FamilyWedge M) :=
    descendWedge T (fun j => Sum.elim (fun _ => ContinuousMap.const _ y)
      (fun i => point M (.inl i)) j) (by
        rintro (i | i)
        · rfl
        · exact point_base M (.inl i))
  let onCylinder : C(I × FamilyWedge S, FamilyWedge M) :=
    wedgeFamily S (ContinuousMap.const I y)
      (fun j => Sum.elim (fun _ => ContinuousMap.const _ y)
        (fun i => (point M (.inr i)).comp suspensionPoint) j) (by
          rintro (i | i) t
          · rfl
          · exact (congrArg (point M (.inr i))
              (suspensionPoint_boundary t sphereBase (Or.inr (Or.inr rfl)))).trans
              (point_base M (.inr i)))
  have end₀ (t : I) (ht : t = 0 ∨ t = 1) : ∀ x, onCylinder (t, x) = y := by
    intro x
    obtain ⟨z, rfl⟩ := Quotient.mk_surjective x
    rcases z with ⟨⟨⟩⟩ | ⟨i | i, x⟩
    · rfl
    · rfl
    · change point M (.inr i) (suspensionPoint (t, x)) = y
      rw [suspensionPoint_boundary t x (ht.imp_right Or.inl), point_base]
  refine cylinderLift _ _ onTarget onCylinder ?_ (end₀ 0 (Or.inl rfl)) (fun _ => rfl)
  intro x
  rw [end₀ 1 (Or.inr rfl)]
  obtain ⟨z, rfl⟩ := Quotient.mk_surjective x
  rcases z with ⟨⟨⟩⟩ | ⟨i | i, x⟩ <;> rfl

private def kernelSphere (i : K) : C(CubeSphereThree, BCone R K C) := by
  let raw : C(I^(Fin 3), BCone R K C) := (cc R K C).comp
    ((⟨fun z => z 0, continuous_apply 0⟩ : C(I^(Fin 3), I)).prodMk
      (((point (sphereMarks _) (.inr i)).comp sphereQuotient).comp
        ⟨Fin.tail, continuous_pi fun j => continuous_apply j.succ⟩))
  refine cubeLift raw (ct R K C (tb R C)) ?_
  rintro z ⟨j, hj⟩
  change cc R K C (z 0, point _ (.inr i) (sphereQuotient (Fin.tail z))) = _
  refine Fin.cases (fun hj => ?_) (fun l hl => ?_) j hj
  · rcases hj with hj | hj
    · rw [hj, cylinder_tip]
      rfl
    · rw [hj, cylinder_top]
      rfl
  · have hq : sphereQuotient (Fin.tail z) = sphereBase :=
      GenLoop.boundary quotientLoop _ ⟨l, hl⟩
    rw [hq, point_base, cylinder_spine]
    rfl

private def blockSection : C(FamilyWedge (mixedMarks K C), BCone R K C) :=
  descendWedge (mixedMarks K C)
    (Sum.rec (motive := fun j => C(mixedSpheres K C j, BCone R K C))
      (fun i => (ct R K C).comp (point (sphereMarks (R ⊕ C)) (.inr i)))
      (kernelSphere R K C)) (by
      rintro (i | i)
      · exact congrArg (ct R K C) (point_base (sphereMarks (R ⊕ C)) (.inr i))
      · change cc R K C (0, point _ (.inr i) sphereBase) = _
        rw [cylinder_tip]
        rfl)

private theorem collapse_section :
    (blockCollapse R K C).comp (blockSection R K C) = ContinuousMap.id _ := by
  refine wedgeExt _ rfl ?_
  rintro (i | i) x
  · rfl
  · obtain ⟨z, rfl⟩ := Quotient.mk_surjective x
    change point (mixedMarks K C) (.inr i)
      (cubeThree (Fin.cons (z 0) (Fin.tail z))) = point (mixedMarks K C) (.inr i) (cubeThree z)
    rw [Fin.cons_self_tail]

private def shrinkHeight : C(I × I, I) :=
  clampTime.comp ⟨fun p => (1 - (p.1 : ℝ)) * (p.2 : ℝ), by fun_prop⟩

private theorem shrink_zero (t : I) : shrinkHeight (0, t) = t := by
  change clampTime ((1 - ((0 : I) : ℝ)) * (t : ℝ)) = t
  rw [show ((0 : I) : ℝ) = 0 from rfl, sub_zero, one_mul, clampTime_val]

private theorem shrink_one (t : I) : shrinkHeight (1, t) = 0 := by
  change clampTime ((1 - ((1 : I) : ℝ)) * (t : ℝ)) = 0
  rw [show ((1 : I) : ℝ) = 1 from rfl, sub_self, zero_mul]
  exact clampTime_val 0

private theorem shrink_tip (s : I) : shrinkHeight (s, 0) = 0 := by
  change clampTime ((1 - (s : ℝ)) * ((0 : I) : ℝ)) = 0
  rw [show ((0 : I) : ℝ) = 0 from rfl, mul_zero]
  exact clampTime_val 0

private def blockContraction :
    (ContinuousMap.id (BCone R K C)).HomotopyRel
      ((blockSection R K C).comp (blockCollapse R K C)) {ct R K C (tb R C)} := by
  let S := sphereMarks (R ⊕ K)
  let T := sphereMarks (R ⊕ C)
  let b := ct R K C (tb R C)
  let q := cc R K C
  let a := ct R K C
  let onTarget : C(I × FamilyWedge T, BCone R K C) :=
    wedgeFamily T (ContinuousMap.const I b)
      (fun j => Sum.elim
        (fun i => q.comp ((shrinkHeight.comp (ContinuousMap.fst.prodMk (ContinuousMap.const _ 1))).prodMk
          ((point S (.inl i)).comp ContinuousMap.snd)))
        (fun i => (a.comp (point T (.inr i))).comp ContinuousMap.snd) j) (by
          rintro (i | i) s
          · change q (shrinkHeight (s, 1), point S (.inl i) sphereBase) = b
            rw [point_base, cylinder_spine]
            rfl
          · exact congrArg a (point_base T (.inr i)))
  let onCylinder : C((I × I) × FamilyWedge S, BCone R K C) :=
    wedgeFamily S (ContinuousMap.const _ b)
      (fun j => q.comp ((Sum.elim (fun _ => shrinkHeight) (fun _ => ContinuousMap.snd) j
        |>.comp ContinuousMap.fst).prodMk ((point S j).comp ContinuousMap.snd))) (by
          intro j p
          change q (_, point S j sphereBase) = b
          rw [point_base, cylinder_spine]
          rfl)
  let raw : C(I × (I × FamilyWedge S), BCone R K C) :=
    onCylinder.comp ⟨fun p => ((p.1, p.2.1), p.2.2), by fun_prop⟩
  let D := cylinderFamily (sb R K) (bc R K C) onTarget raw (by
    intro s x
    obtain ⟨z, rfl⟩ := Quotient.mk_surjective x
    rcases z with ⟨⟨⟩⟩ | ⟨i | i, x⟩
    · rfl
    · rfl
    · change q (1, point S (.inr i) x) = b
      rw [cylinder_top]
      rfl) (by
    intro s x
    obtain ⟨z, rfl⟩ := Quotient.mk_surjective x
    rcases z with ⟨⟨⟩⟩ | ⟨i | i, x⟩
    · rfl
    · change q (shrinkHeight (s, 0), point S (.inl i) x) = b
      rw [shrink_tip, cylinder_tip]
      rfl
    · exact cylinder_tip _ _ _) (fun _ _ => rfl)
  refine fixedHomotopy D ?_ ?_ (fun _ => rfl)
  · have eq : D.comp ((ContinuousMap.const _ (0 : I)).prodMk (ContinuousMap.id _)) =
        ContinuousMap.id _ := by
      apply cylinder_ext (sb R K) (bc R K C)
      · intro y
        obtain ⟨z, rfl⟩ := Quotient.mk_surjective y
        rcases z with ⟨⟨⟩⟩ | ⟨i | i, x⟩
        · rfl
        · change q (shrinkHeight (0, 1), point S (.inl i) x) = a (point T (.inl i) x)
          rw [shrink_zero, cylinder_top, block_left]
        · rfl
      · rintro ⟨t, x⟩
        obtain ⟨z, rfl⟩ := Quotient.mk_surjective x
        rcases z with ⟨⟨⟩⟩ | ⟨i | i, x⟩
        · exact (cylinder_spine _ _ _).symm
        · change q (shrinkHeight (0, t), point S (.inl i) x) = q (t, point S (.inl i) x)
          rw [shrink_zero]
        · rfl
    exact congrFun (congrArg DFunLike.coe eq)
  · have eq : D.comp ((ContinuousMap.const _ (1 : I)).prodMk (ContinuousMap.id _)) =
        (blockSection R K C).comp (blockCollapse R K C) := by
      apply cylinder_ext (sb R K) (bc R K C)
      · intro y
        obtain ⟨z, rfl⟩ := Quotient.mk_surjective y
        rcases z with ⟨⟨⟩⟩ | ⟨i | i, x⟩
        · rfl
        · change q (shrinkHeight (1, 1), point S (.inl i) x) = b
          rw [shrink_one, cylinder_tip]
          rfl
        · rfl
      · rintro ⟨t, x⟩
        obtain ⟨z, rfl⟩ := Quotient.mk_surjective x
        rcases z with ⟨⟨⟩⟩ | ⟨i | i, x⟩
        · rfl
        · change q (shrinkHeight (1, t), point S (.inl i) x) = b
          rw [shrink_one, cylinder_tip]
          rfl
        · obtain ⟨z, rfl⟩ := Quotient.mk_surjective x
          rfl
    exact congrFun (congrArg DFunLike.coe eq)

/-- The cone of the block attaching map is based homotopy equivalent to the
wedge with one two-sphere per cokernel summand and one three-sphere per kernel
summand. The index types can be empty. -/
def blockConeEquivalence :
    BasedEquivalence
      (target (base (fun _ : R ⊕ K => sphereBase)) (blockAttaching R K C)
        (base (fun _ : R ⊕ C => sphereBase)))
      (mixedSphereWedgeBase K C) :=
  ⟨blockCollapse R K C, blockSection R K C, rfl, rfl,
    (blockContraction R K C).symm,
    (ContinuousMap.HomotopyRel.refl _ _).cast (collapse_section R K C).symm rfl⟩

/-- The rectangular integer matrix of the identity block with zero off it. -/
def blockMatrix : Matrix (R ⊕ C) (R ⊕ K) ℤ := by
  classical
  exact fun j k => Sum.elim (fun i => if j = Sum.inl i then 1 else 0) (fun _ => 0) k

/-- The matrix realization of the block has the same reduced cone as the
exact component map. -/
def blockMatrixConeEquivalence [Fintype R] [Fintype C] :
    BasedEquivalence
      (target (base (fun _ : R ⊕ K => sphereBase)) (matrixMap (blockMatrix R K C))
        (base (fun _ : R ⊕ C => sphereBase)))
      (mixedSphereWedgeBase K C) := by
  classical
  let A := blockMatrix R K C
  let f := matrixMap A
  let g := blockAttaching R K C
  let S := sphereMarks (R ⊕ K)
  have hf (j : R ⊕ K) : (f.comp (point S j)) sphereBase = tb R C :=
    (congrArg f (point_base S j)).trans (matrixMap_base A)
  have hg (j : R ⊕ K) : (g.comp (point S j)) sphereBase = tb R C :=
    congrArg g (point_base S j)
  have classes (j : R ⊕ K) :
      postcompose f (matrixMap_base A) (summandClass j) =
        loopClass (postcomposeLoop (g.comp (point S j)) (hg j) quotientLoop) := by
    rw [matrixMap_class]
    rcases j with i | i
    · rw [Finset.prod_eq_single (Sum.inl i)]
      · simp [A, blockMatrix]
        rfl
      · intro j _ hj
        simp [A, blockMatrix, hj]
      · simp
    · have h : postcomposeLoop (g.comp (point S (.inr i))) (hg (.inr i)) quotientLoop =
          GenLoop.const := by
        apply GenLoop.ext
        intro x
        rfl
      rw [h]
      change (∏ j, summandClass j ^ A j (.inr i)) =
        (⟦GenLoop.const⟧ : HomotopyGroup.Pi 2 _ _)
      rw [← HomotopyGroup.one_def]
      simp [A, blockMatrix]
  let H := descendWedgeHomotopy S (matrixMap_base A) (show g (sb R K) = tb R C from rfl)
    (fun j => sphereHomotopyOfClass (hf j) (hg j) (classes j))
  exact chain (attachingHomotopyEquivalence (sb R K) f g H) (blockConeEquivalence R K C)

end Diagonal

end D5.S3.Geometry.Gluing.ReducedMappingCone
