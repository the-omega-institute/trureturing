/- GID: D5/S3/Geometry/Gluing/ReducedMappingCone
   generality: G
   mirror-B: D5/B/S3/Geometry/Gluing/ReducedMappingCone
   mirror-E: none(waiver:reduced-mapping-cone)
   anchors: [mathlib/module/Mathlib.Topology.CompactOpen]
   utility: none
   digest: The reduced mapping cone of an ordinary wedge uses one cylinder on the entire wedge. -/

import D5.S3.Geometry.Gluing.FiniteAttachmentHomotopy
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

section Cylinder

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

private inductive Glue (b : X) (f : C(X, Y)) : Y ⊕ (I × X) → Y ⊕ (I × X) → Prop
  | top (x : X) : Glue b f (.inr (1, x)) (.inl (f x))
  | tip (x : X) : Glue b f (.inr (0, x)) (.inl (f b))
  | spine (t : I) : Glue b f (.inr (t, b)) (.inl (f b))

/-- Attach the height-one end of a single cylinder and collapse the height-zero
end and the marked vertical interval to the image of the marked point. -/
abbrev ReducedCylinder (b : X) (f : C(X, Y)) :=
  Quotient (Relation.EqvGen.setoid (Glue b f))

variable (b : X) (f : C(X, Y))

/-- The target inclusion in the reduced cylinder. -/
def target : C(Y, ReducedCylinder b f) :=
  ⟨fun y => Quotient.mk _ (.inl y), continuous_quotient_mk'.comp continuous_inl⟩

/-- The cylinder representative in the reduced quotient. -/
def cylinder : C(I × X, ReducedCylinder b f) :=
  ⟨fun p => Quotient.mk _ (.inr p), continuous_quotient_mk'.comp continuous_inr⟩

private theorem cylinder_top (x : X) : cylinder b f (1, x) = target b f (f x) :=
  Quotient.sound (.rel _ _ (.top x))

private theorem cylinder_tip (x : X) : cylinder b f (0, x) = target b f (f b) :=
  Quotient.sound (.rel _ _ (.tip x))

private theorem cylinder_spine (t : I) : cylinder b f (t, b) = target b f (f b) :=
  Quotient.sound (.rel _ _ (.spine t))

private def cylinderLift (g : C(Y, Z)) (k : C(I × X, Z))
    (top : ∀ x, k (1, x) = g (f x)) (tip : ∀ x, k (0, x) = g (f b))
    (spine : ∀ t, k (t, b) = g (f b)) : C(ReducedCylinder b f, Z) := by
  let raw : Y ⊕ (I × X) → Z := Sum.elim g k
  have respects (x y) (h : Relation.EqvGen (Glue b f) x y) : raw x = raw y := by
    induction h with
    | rel x y h =>
      cases h with
      | top x => exact top x
      | tip x => exact tip x
      | spine t => exact spine t
    | refl => rfl
    | symm _ _ _ h => exact h.symm
    | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
  exact ⟨Quotient.lift raw respects, (g.continuous.sumElim k.continuous).quotient_lift respects⟩

private theorem cylinder_ext {g k : C(ReducedCylinder b f, Z)}
    (hy : ∀ y, g (target b f y) = k (target b f y))
    (hc : ∀ p, g (cylinder b f p) = k (cylinder b f p)) : g = k := by
  ext p
  induction p using Quotient.inductionOn with
  | h p =>
    cases p with
    | inl y => exact hy y
    | inr p => exact hc p

end Cylinder

section SourceRetraction

variable {A X Y P Z : Type*} [TopologicalSpace A] [TopologicalSpace X]
  [TopologicalSpace Y] [TopologicalSpace P] [LocallyCompactSpace P] [TopologicalSpace Z]

private def cylinderFamily (b : X) (f : C(X, Y)) (g : C(P × Y, Z))
    (k : C(P × (I × X), Z))
    (htop : ∀ p x, k (p, (1, x)) = g (p, f x))
    (htip : ∀ p x, k (p, (0, x)) = g (p, f b))
    (hspine : ∀ p t, k (p, (t, b)) = g (p, f b)) :
    C(P × ReducedCylinder b f, Z) :=
  ((cylinderLift b f (g.comp ContinuousMap.prodSwap).curry
    (k.comp ContinuousMap.prodSwap).curry
    (fun x => ContinuousMap.ext (fun p => htop p x))
    (fun x => ContinuousMap.ext (fun p => htip p x))
    (fun t => ContinuousMap.ext (fun p => hspine p t))).uncurry).comp ContinuousMap.prodSwap

private def clampTime : C(ℝ, I) :=
  ⟨fun x => projIcc 0 1 zero_le_one x, continuous_projIcc⟩

private theorem clampTime_val (x : I) : clampTime (x : ℝ) = x :=
  projIcc_of_mem zero_le_one x.property

private def collarEdge (s : I) : ℝ := 1 - (s : ℝ) / 2

private theorem collarEdge_pos (s : I) : 0 < collarEdge s := by
  have := s.property.2
  dsimp [collarEdge]
  linarith

private def innerHeight (s t : I) : I := clampTime ((t : ℝ) / collarEdge s)
private def outerTime (t : I) : I := clampTime (2 * (1 - (t : ℝ)))

private theorem innerHeight_zero (s : I) : innerHeight s 0 = 0 := by
  simpa [innerHeight] using clampTime_val (0 : I)

private theorem innerHeight_start (t : I) : innerHeight 0 t = t := by
  simpa [innerHeight, collarEdge] using clampTime_val t

private theorem outerTime_top : outerTime 1 = 0 := by
  simpa [outerTime] using clampTime_val (0 : I)

private theorem collar_seam {s t : I} (h : (t : ℝ) = collarEdge s) :
    innerHeight s t = 1 ∧ outerTime t = s := by
  constructor
  · rw [innerHeight, h, div_self (ne_of_gt (collarEdge_pos s))]
    exact clampTime_val 1
  · rw [outerTime, h, show 2 * (1 - collarEdge s) = (s : ℝ) by unfold collarEdge; ring]
    exact clampTime_val s

private def collared (s : C(P, I)) (inside outside : C(P × (I × X), Z))
    (seam : ∀ (p : P) (t : I) (x : X), (t : ℝ) = collarEdge (s p) →
      inside (p, (t, x)) = outside (p, (t, x))) : C(P × (I × X), Z) := by
  let edge : P × (I × X) → ℝ := fun p => collarEdge (s p.1)
  have he : Continuous edge := continuous_const.sub
    (((continuous_subtype_val.comp s.continuous).comp continuous_fst).div_const 2)
  have ht : Continuous (fun p : P × (I × X) => (p.2.1 : ℝ)) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  let S : Set (P × (I × X)) := {p | (p.2.1 : ℝ) ≤ edge p}
  refine ⟨S.piecewise inside outside, ?_⟩
  apply inside.continuous.piecewise _ outside.continuous
  intro p hp
  have h₁ : (p.2.1 : ℝ) ≤ edge p := by
    have hc : IsClosed S := isClosed_le ht he
    have hm : p ∈ closure S := hp.1
    rw [hc.closure_eq] at hm
    exact hm
  have h₂ : ¬ (p.2.1 : ℝ) < edge p := by
    intro h
    exact hp.2 (interior_maximal (fun _ hq => le_of_lt hq) (isOpen_lt ht he) h)
  exact seam p.1 p.2.1 p.2.2 (le_antisymm h₁ (le_of_not_gt h₂))

private def inner (s : C(P, I)) (j : C(P × X, A)) (b : A) (f : C(A, Y)) :
    C(P × (I × X), ReducedCylinder b f) :=
  (cylinder b f).comp ⟨fun p => (innerHeight (s p.1) p.2.1, j (p.1, p.2.2)),
    (clampTime.continuous.comp
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).div
        (continuous_const.sub
          (((continuous_subtype_val.comp s.continuous).comp continuous_fst).div_const 2))
        (fun p => ne_of_gt (collarEdge_pos (s p.1))))).prodMk
      (j.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))⟩

private def collar (b : A) (f : C(A, Y)) (s : C(P, I)) (j : C(P × X, A))
    (h : C(I × X, Y)) (hj : ∀ p x, f (j (p, x)) = h (s p, x)) :
    C(P × (I × X), ReducedCylinder b f) :=
  collared s (inner s j b f) ((target b f).comp (h.comp
    ⟨fun p => (outerTime p.2.1, p.2.2),
      (clampTime.continuous.comp (by fun_prop)).prodMk continuous_snd.snd⟩)) (by
    intro p t x ht
    obtain ⟨hi, ho⟩ := collar_seam ht
    change cylinder b f (innerHeight (s p) t, j (p, x)) = target b f (h (outerTime t, x))
    rw [hi, ho, cylinder_top, hj])

omit [LocallyCompactSpace P] in
private theorem collar_apply (b : A) (f : C(A, Y)) (s : C(P, I)) (j : C(P × X, A))
    (h : C(I × X, Y)) (hj : ∀ p x, f (j (p, x)) = h (s p, x)) (p : P) (t : I) (x : X) :
    collar b f s j h hj (p, (t, x)) =
      if (t : ℝ) ≤ collarEdge (s p) then cylinder b f (innerHeight (s p) t, j (p, x))
      else target b f (h (outerTime t, x)) := rfl

private def motion (b : A) (f : C(A, Y)) (c : X) (g : C(X, Y))
    (s : C(P, I)) (j : C(P × X, A)) (h : C(I × X, Y))
    (hj : ∀ p x, f (j (p, x)) = h (s p, x))
    (h₀ : ∀ x, h (0, x) = g x) (hb : f b = g c)
    (jc : ∀ p, j (p, c) = b) (hc : ∀ t, h (t, c) = g c) :
    C(P × ReducedCylinder c g, ReducedCylinder b f) := by
  apply cylinderFamily c g ((target b f).comp ContinuousMap.snd) (collar b f s j h hj)
  · intro p x
    change collar b f s j h hj (p, (1, x)) = target b f (g x)
    rw [collar_apply]
    by_cases he : ((1 : I) : ℝ) ≤ collarEdge (s p)
    · have he' : (1 : ℝ) = collarEdge (s p) :=
        le_antisymm he (sub_le_self _ (div_nonneg (s p).property.1 (by norm_num)))
      obtain ⟨hi, ho⟩ := collar_seam (t := (1 : I)) he'
      rw [ite_eq_left he, hi, cylinder_top, hj, ← ho, outerTime_top, h₀]
    · rw [ite_eq_right he, outerTime_top, h₀]
  · intro p x
    change collar b f s j h hj (p, (0, x)) = target b f (g c)
    rw [collar_apply, ite_eq_left (show ((0 : I) : ℝ) ≤ collarEdge (s p) from (collarEdge_pos (s p)).le), innerHeight_zero, cylinder_tip, hb]
  · intro p t
    change collar b f s j h hj (p, (t, c)) = target b f (g c)
    rw [collar_apply]
    split
    · rw [jc, cylinder_spine, hb]
    · rw [hc]

private theorem motion_cylinder (b : A) (f : C(A, Y)) (c : X) (g : C(X, Y))
    (s : C(P, I)) (j : C(P × X, A)) (h : C(I × X, Y))
    (hj : ∀ p x, f (j (p, x)) = h (s p, x))
    (h₀ : ∀ x, h (0, x) = g x) (hb : f b = g c)
    (jc : ∀ p, j (p, c) = b) (hc : ∀ t, h (t, c) = g c) (p : P) (t : I) (x : X) :
    motion b f c g s j h hj h₀ hb jc hc (p, cylinder c g (t, x)) =
      if (t : ℝ) ≤ collarEdge (s p) then cylinder b f (innerHeight (s p) t, j (p, x))
      else target b f (h (outerTime t, x)) := rfl


private def coneMap (a : A) (b : X) (f : C(A, Y)) (g : C(X, Y)) (i : C(A, X))
    (hi : i a = b) (hf : g.comp i = f) : C(ReducedCylinder a f, ReducedCylinder b g) :=
  cylinderLift a f (target b g) ((cylinder b g).comp ((ContinuousMap.id I).prodMap i))
    (fun x => (cylinder_top b g (i x)).trans (congrArg (fun k : C(A, Y) => target b g (k x)) hf))
    (fun x => (cylinder_tip b g (i x)).trans (by rw [← hf]; exact congrArg (target b g ∘ g) hi.symm))
    (fun t => by
      change cylinder b g (t, i a) = target b g (f a)
      rw [hi, cylinder_spine, ← hf]
      exact congrArg (target b g ∘ g) hi.symm)

private def fixedHomotopy {U V : Type*} [TopologicalSpace U] [TopologicalSpace V]
    {u : U} {F G : C(U, V)} (D : C(I × U, V))
    (h₀ : ∀ x, D (0, x) = F x) (h₁ : ∀ x, D (1, x) = G x)
    (hu : ∀ t, D (t, u) = F u) : F.HomotopyRel G {u} :=
  { toHomotopy := ⟨D, h₀, h₁⟩
    prop' := by
      intro t x hx
      obtain rfl := mem_singleton_iff.mp hx
      exact hu t }

/-- A strong deformation retraction of the source induces a based equivalence
of reduced mapping cones. The forward map is induced by the inclusion and the
identity of the target. Both inverse homotopies fix the entire target. -/
def sourceStrongDeformationEquivalence (a : A) (g : C(X, Y))
    (i : C(A, X)) (r : C(X, A)) (hr : ∀ x, r (i x) = x)
    (H : (ContinuousMap.id X).HomotopyRel (i.comp r) (range i)) :
    { E : BasedEquivalence (target a (g.comp i) (g (i a))) (target (i a) g (g (i a))) //
      (∀ y, E.forward (target a (g.comp i) y) = target (i a) g y) ∧
      (∀ t x, E.forward (cylinder a (g.comp i) (t, x)) = cylinder (i a) g (t, i x)) ∧
      (∀ y, E.backward (target (i a) g y) = target a (g.comp i) y) ∧
      (∀ t y, E.left (t, target a (g.comp i) y) = target a (g.comp i) y) ∧
      (∀ t y, E.right (t, target (i a) g y) = target (i a) g y) } := by
  let f := g.comp i
  let c := i a
  let F := coneMap a c f g i rfl rfl
  let h := g.comp H.toHomotopy.toContinuousMap
  have h₀ (x : X) : h (0, x) = g x := congrArg g (H.apply_zero x)
  have hi (s : I) (x : A) : H (s, i x) = i x := H.eq_fst s ⟨x, rfl⟩
  have hc (s : I) : h (s, c) = g c := congrArg g (hi s a)
  let K := motion a f c g (ContinuousMap.const I 1)
    (r.comp ContinuousMap.snd) h (fun _ x => (congrArg g (H.apply_one x)).symm)
    h₀ rfl (fun _ => hr a) hc
  let G := K.comp ((ContinuousMap.const _ (1 : I)).prodMk (ContinuousMap.id _))
  let R := motion c g c g (ContinuousMap.id I) H.toHomotopy.toContinuousMap h
    (fun _ _ => rfl) h₀ rfl (fun s => hi s a) hc
  let L := motion a f a f (ContinuousMap.id I) ContinuousMap.snd
    (h.comp ((ContinuousMap.id I).prodMap i))
    (fun s x => (congrArg g (hi s x)).symm)
    (fun x => h₀ (i x)) rfl (fun _ => rfl) hc
  have right₀ : R.comp ((ContinuousMap.const _ (0 : I)).prodMk (ContinuousMap.id _)) =
      ContinuousMap.id _ := by
    refine cylinder_ext c g (fun _ => ?_) ?_
    · rfl
    · rintro ⟨t, x⟩
      change R (0, cylinder c g (t, x)) = _
      rw [show R (0, cylinder c g (t, x)) = _ from motion_cylinder ..]
      rw [ContinuousMap.id_apply, ite_eq_left (show (t : ℝ) ≤ collarEdge 0 by simpa [collarEdge] using t.property.2),
        innerHeight_start, show H.toHomotopy.toContinuousMap (0, x) = x from H.apply_zero x]
      rfl
  have right₁ : R.comp ((ContinuousMap.const _ (1 : I)).prodMk (ContinuousMap.id _)) =
      F.comp G := by
    refine cylinder_ext c g (fun _ => ?_) ?_
    · rfl
    · rintro ⟨t, x⟩
      change R (1, cylinder c g (t, x)) = F (K (1, cylinder c g (t, x)))
      rw [show R (1, cylinder c g (t, x)) = _ from motion_cylinder ..,
        show K (1, cylinder c g (t, x)) = _ from motion_cylinder ..]
      by_cases ht : (t : ℝ) ≤ collarEdge 1
      · have hR : (t : ℝ) ≤ collarEdge ((ContinuousMap.id I) 1) := ht
        have hK : (t : ℝ) ≤ collarEdge (ContinuousMap.const I (1 : I) 1) := ht
        rw [ite_eq_left hR, ite_eq_left hK]
        change cylinder c g (innerHeight 1 t, H (1, x)) =
          cylinder c g (innerHeight 1 t, i (r x))
        rw [H.apply_one]
        rfl
      · have hR : ¬ (t : ℝ) ≤ collarEdge ((ContinuousMap.id I) 1) := ht
        have hK : ¬ (t : ℝ) ≤ collarEdge (ContinuousMap.const I (1 : I) 1) := ht
        rw [ite_eq_right hR, ite_eq_right hK]
        rfl
  have left₀ : L.comp ((ContinuousMap.const _ (0 : I)).prodMk (ContinuousMap.id _)) =
      ContinuousMap.id _ := by
    refine cylinder_ext a f (fun _ => ?_) ?_
    · rfl
    · rintro ⟨t, x⟩
      change L (0, cylinder a f (t, x)) = _
      rw [show L (0, cylinder a f (t, x)) = _ from motion_cylinder ..]
      rw [ContinuousMap.id_apply, ite_eq_left (show (t : ℝ) ≤ collarEdge 0 by simpa [collarEdge] using t.property.2),
        innerHeight_start]
      rfl
  have left₁ : L.comp ((ContinuousMap.const _ (1 : I)).prodMk (ContinuousMap.id _)) =
      G.comp F := by
    refine cylinder_ext a f (fun _ => ?_) ?_
    · rfl
    · rintro ⟨t, x⟩
      change L (1, cylinder a f (t, x)) = K (1, cylinder c g (t, i x))
      rw [show L (1, cylinder a f (t, x)) = _ from motion_cylinder ..,
        show K (1, cylinder c g (t, i x)) = _ from motion_cylinder ..]
      by_cases ht : (t : ℝ) ≤ collarEdge 1
      · have hL : (t : ℝ) ≤ collarEdge ((ContinuousMap.id I) 1) := ht
        have hK : (t : ℝ) ≤ collarEdge (ContinuousMap.const I (1 : I) 1) := ht
        rw [ite_eq_left hL, ite_eq_left hK]
        change cylinder a f (innerHeight 1 t, x) = cylinder a f (innerHeight 1 t, r (i x))
        rw [hr]
      · have hL : ¬ (t : ℝ) ≤ collarEdge ((ContinuousMap.id I) 1) := ht
        have hK : ¬ (t : ℝ) ≤ collarEdge (ContinuousMap.const I (1 : I) 1) := ht
        rw [ite_eq_right hL, ite_eq_right hK]
        rfl
  let left := fixedHomotopy (u := target a f (g c)) L
    (congrFun (congrArg DFunLike.coe left₀))
    (congrFun (congrArg DFunLike.coe left₁)) (fun _ => rfl)
  let right := fixedHomotopy (u := target c g (g c)) R
    (congrFun (congrArg DFunLike.coe right₀))
    (congrFun (congrArg DFunLike.coe right₁)) (fun _ => rfl)
  exact ⟨⟨F, G, rfl, rfl, left.symm, right.symm⟩, fun _ => rfl, fun _ _ => rfl,
    fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

end SourceRetraction

section SourceHomotopy

variable {A X Y : Type*} [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y]

private abbrev MarkedCylinder (a : A) := Collapse {p : I × A | p.2 = a}

private def markedLift (a : A) (H : C(I × A, Y)) (h : ∀ t, H (t, a) = H (0, a)) :
    C(MarkedCylinder a, Y) := by
  have respects (p q : I × A) (hpq : (subsetSetoid {p : I × A | p.2 = a}).r p q) :
      H p = H q := by
    rcases p with ⟨s, x⟩
    rcases q with ⟨t, y⟩
    rcases hpq with h' | ⟨hx, hy⟩
    · exact congrArg H h'
    · change x = a at hx
      change y = a at hy
      subst x
      subst y
      exact (h s).trans (h t).symm
  exact ⟨Quotient.lift H respects, H.continuous.quotient_lift respects⟩

private def endInclusion (a : A) (s : I) : C(A, MarkedCylinder a) :=
  (collapseMap _).comp ((ContinuousMap.const A s).prodMk (ContinuousMap.id A))

private theorem endInclusion_point (a : A) (s : I) : endInclusion a s a = endInclusion a 0 a :=
  Quotient.sound (Or.inr ⟨rfl, rfl⟩)

private def endProjection (a : A) : C(MarkedCylinder a, A) :=
  markedLift a ContinuousMap.snd (fun _ => rfl)

private def slideTime (s t v : I) : I :=
  clampTime ((1 - (t : ℝ)) * (v : ℝ) + (t : ℝ) * (s : ℝ))

private theorem slideTime_zero (s v : I) : slideTime s 0 v = v := by
  simpa [slideTime] using clampTime_val v

private theorem slideTime_one (s v : I) : slideTime s 1 v = s := by
  simpa [slideTime] using clampTime_val s

private theorem slideTime_same (s t : I) : slideTime s t s = s := by
  unfold slideTime
  rw [show (1 - (t : ℝ)) * (s : ℝ) + (t : ℝ) * (s : ℝ) = (s : ℝ) by ring]
  exact clampTime_val s

private def slide (a : A) (s : I) :
    (ContinuousMap.id (MarkedCylinder a)).HomotopyRel
      ((endInclusion a s).comp (endProjection a)) (range (endInclusion a s)) := by
  let q : C(I × A, MarkedCylinder a) := collapseMap _
  let raw : C(I × (I × A), MarkedCylinder a) := q.comp
    ⟨fun p => (slideTime s p.1 p.2.1, p.2.2), by
      apply Continuous.prodMk _ continuous_snd.snd
      apply clampTime.continuous.comp
      fun_prop⟩
  have respects (t : I) (p q' : I × A)
      (h : (subsetSetoid {p : I × A | p.2 = a}).r p q') :
      raw (t, p) = raw (t, q') := by
    rcases h with h | ⟨hp, hq⟩
    · exact congrArg (fun z => raw (t, z)) h
    · exact Quotient.sound (Or.inr ⟨hp, hq⟩)
  let D (t : I) := Quotient.lift (fun p => raw (t, p)) (respects t)
  refine { toFun := fun p => D p.1 p.2
           continuous_toFun := isQuotientMap_quotient_mk'.continuous_lift_prod_right raw.continuous
           map_zero_left := ?_
           map_one_left := ?_
           prop' := ?_ }
  · intro p
    obtain ⟨⟨v, x⟩, rfl⟩ := Quotient.mk_surjective p
    change q (slideTime s 0 v, x) = q (v, x)
    rw [slideTime_zero]
  · intro p
    obtain ⟨⟨v, x⟩, rfl⟩ := Quotient.mk_surjective p
    change q (slideTime s 1 v, x) = q (s, x)
    rw [slideTime_one]
  · rintro t _ ⟨x, rfl⟩
    change q (slideTime s t s, x) = q (s, x)
    rw [slideTime_same]

private def coneEndAux (a : A) (b : X) (f : C(A, Y)) (g : C(X, Y)) (i : C(A, X))
    (hi : i a = b) (hf : g.comp i = f) (r : C(X, A)) (hr : ∀ x, r (i x) = x)
    (H : (ContinuousMap.id X).HomotopyRel (i.comp r) (range i))
    (y : Y) (hy : f a = y) :
    {E : BasedEquivalence (target a f y) (target b g y) //
      E.forward = coneMap a b f g i hi hf ∧
      (∀ z, E.backward (target b g z) = target a f z) ∧
      (∀ (t : I) x, E.backward (cylinder b g (t, x)) =
        if (t : ℝ) ≤ collarEdge 1 then cylinder a f (innerHeight 1 t, r x)
        else target a f (g (H (outerTime t, x))))} := by
  subst y
  subst b
  subst f
  let E := sourceStrongDeformationEquivalence a g i r hr H
  refine ⟨E.val, cylinder_ext a (g.comp i) E.property.1 ?_, E.property.2.2.1, fun _ _ => rfl⟩
  rintro ⟨t, x⟩
  exact E.property.2.1 t x

private def fixedComp {U V W T : Type*} [TopologicalSpace U] [TopologicalSpace V]
    [TopologicalSpace W] [TopologicalSpace T] {u : U} {v : V} {F G : C(V, W)}
    (H : F.HomotopyRel G {v}) (p : C(U, V)) (hp : p u = v) (q : C(W, T)) :
    ((q.comp F).comp p).HomotopyRel ((q.comp G).comp p) {u} :=
  fixedHomotopy (q.comp (H.toHomotopy.toContinuousMap.comp ((ContinuousMap.id I).prodMap p)))
    (fun x => congrArg q (H.apply_zero (p x))) (fun x => congrArg q (H.apply_one (p x)))
    (fun t => congrArg q (H.eq_fst t (mem_singleton_iff.mpr hp)))

private def invert {U V : Type*} [TopologicalSpace U] [TopologicalSpace V] {u : U} {v : V}
    (E : BasedEquivalence u v) : BasedEquivalence v u :=
  ⟨E.backward, E.forward, E.backward_point, E.forward_point, E.right, E.left⟩

private def chain {U V W : Type*} [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace W]
    {u : U} {v : V} {w : W} (E : BasedEquivalence u v) (F : BasedEquivalence v w) :
    BasedEquivalence u w := by
  refine ⟨F.forward.comp E.forward, E.backward.comp F.backward,
    (congrArg F.forward E.forward_point).trans F.forward_point,
    (congrArg E.backward F.backward_point).trans E.backward_point, ?_, ?_⟩
  · refine (ContinuousMap.HomotopyRel.cast (fixedComp F.left E.forward E.forward_point E.backward) ?_ ?_).trans E.left
    · ext x
      rfl
    · ext x
      rfl
  · refine (ContinuousMap.HomotopyRel.cast (fixedComp E.right F.backward F.backward_point F.forward) ?_ ?_).trans F.right
    · ext x
      rfl
    · ext x
      rfl

private def inverseOfSection {U V : Type*} [TopologicalSpace U] [TopologicalSpace V]
    {u : U} {v : V} (E : BasedEquivalence u v) (Q : C(V, U)) (hQ : Q.comp E.forward = ContinuousMap.id U) :
    {F : BasedEquivalence v u // F.forward = Q} := by
  have hq : Q v = u := by
    rw [← E.forward_point]
    exact DFunLike.congr_fun hQ u
  have h : ((Q.comp (E.forward.comp E.backward)).comp (ContinuousMap.id V)) = E.backward := by
    ext z
    exact DFunLike.congr_fun hQ (E.backward z)
  let path : E.backward.HomotopyRel Q {v} :=
    (fixedComp E.right (ContinuousMap.id V) rfl Q).cast h (by ext z; rfl)
  refine ⟨⟨Q, E.forward, hq, E.forward_point, ?_, ?_⟩, rfl⟩
  · exact ((path.compContinuousMap E.forward).symm.trans E.right)
  · exact (ContinuousMap.HomotopyRel.refl (ContinuousMap.id U) {u}).cast hQ.symm rfl

private def attachingAux (a : A) (f g : C(A, Y)) (H : f.HomotopyRel g {a}) :
    {E : BasedEquivalence (target a f (f a)) (target a g (f a)) //
      (∀ y, E.forward (target a f y) = target a g y) ∧
      (∀ (t : I) x, E.forward (cylinder a f (t, x)) =
        if (t : ℝ) ≤ collarEdge 1 then cylinder a g (innerHeight 1 t, x)
        else target a g (H (outerTime t, x)))} := by
  let k := markedLift a H.toHomotopy.toContinuousMap
    (fun t => (H.eq_fst t (mem_singleton a)).trans (H.apply_zero a).symm)
  let m := endInclusion a 0 a
  have h₀ : k.comp (endInclusion a 0) = f := ContinuousMap.ext H.apply_zero
  have h₁ : k.comp (endInclusion a 1) = g := ContinuousMap.ext H.apply_one
  let E₀ := coneEndAux a m f k (endInclusion a 0) rfl h₀ (endProjection a) (fun _ => rfl)
    (slide a 0) _ rfl
  let E₁ := coneEndAux a m g k (endInclusion a 1) (endInclusion_point a 1) h₁
    (endProjection a) (fun _ => rfl) (slide a 1) (f a)
    ((H.apply_one a).symm.trans (H.eq_fst 1 (mem_singleton a)))
  refine ⟨chain E₀.val (invert E₁.val), ?_, ?_⟩
  · intro y
    change E₁.val.backward (E₀.val.forward (target a f y)) = target a g y
    rw [E₀.property.1]
    exact E₁.property.2.1 y
  · intro t x
    change E₁.val.backward (E₀.val.forward (cylinder a f (t, x))) = _
    rw [E₀.property.1]
    change E₁.val.backward (cylinder m k (t, endInclusion a 0 x)) = _
    rw [E₁.property.2.2]
    split
    · rfl
    · change target a g (H (slideTime 1 (outerTime t) 0, x)) = _
      rw [show slideTime 1 (outerTime t) 0 = outerTime t by simp [slideTime, clampTime_val]]

/-- A point-fixed homotopy between attaching maps gives a based equivalence
of their reduced cones through the reduced cylinder on the source. -/
def attachingHomotopyEquivalence (a : A) (f g : C(A, Y)) (H : f.HomotopyRel g {a}) :
    BasedEquivalence (target a f (f a)) (target a g (f a)) :=
  (attachingAux a f g H).val

private def homotopicEndomorphism (a : A) (g : C(A, Y)) (i : C(A, A))
    (hi : i a = a) (H : (ContinuousMap.id A).HomotopyRel i {a})
    (y : Y) (hy : g a = y) :
    {E : BasedEquivalence (target a (g.comp i) y) (target a g y) //
      E.forward = coneMap a a (g.comp i) g i hi rfl} := by
  let k := markedLift a H.toHomotopy.toContinuousMap
    (fun t => (H.eq_fst t (mem_singleton a)).trans (H.apply_zero a).symm)
  let m := endInclusion a 0 a
  have hm : k m = a := H.apply_zero a
  let E₀ := coneEndAux a m g (g.comp k) (endInclusion a 0) rfl
    (ContinuousMap.ext (fun x => congrArg g (H.apply_zero x))) (endProjection a) (fun _ => rfl)
    (slide a 0) y hy
  let E₁ := coneEndAux a m (g.comp i) (g.comp k) (endInclusion a 1) (endInclusion_point a 1)
    (ContinuousMap.ext (fun x => congrArg g (H.apply_one x))) (endProjection a) (fun _ => rfl)
    (slide a 1) y ((congrArg g hi).trans hy)
  let Q := coneMap m a (g.comp k) g k hm rfl
  have hQ : Q.comp E₀.val.forward = ContinuousMap.id _ := by
    rw [E₀.property.1]
    refine cylinder_ext a g (fun _ => rfl) ?_
    rintro ⟨t, x⟩
    change cylinder a g (t, k (endInclusion a 0 x)) = cylinder a g (t, x)
    rw [show k (endInclusion a 0 x) = x from H.apply_zero x]
  let E := inverseOfSection E₀.val Q hQ
  refine ⟨chain E₁.val E.val, ?_⟩
  change E.val.forward.comp E₁.val.forward = _
  rw [E.property, E₁.property.1]
  refine cylinder_ext a (g.comp i) (fun _ => rfl) ?_
  rintro ⟨t, x⟩
  change cylinder a g (t, k (endInclusion a 1 x)) = cylinder a g (t, i x)
  rw [show k (endInclusion a 1 x) = i x from H.apply_one x]

private def strictSourceEquivalence (a : A) (b : X) (g : C(X, Y)) (E : BasedEquivalence a b) :
    {F : BasedEquivalence (target a (g.comp E.forward) (g b)) (target b g (g b)) //
      F.forward = coneMap a b (g.comp E.forward) g E.forward E.forward_point rfl} := by
  let e := E.forward
  let v := E.backward
  let y := g b
  let f := g.comp e
  let k := f.comp v
  let l := k.comp e
  let F := coneMap a b f g e E.forward_point rfl
  let V := coneMap b a k f v E.backward_point rfl
  let U := coneMap a b l k e E.forward_point rfl
  have hright : (e.comp v) b = b :=
    (congrArg e E.backward_point).trans E.forward_point
  have hleft : (v.comp e) a = a :=
    (congrArg v E.forward_point).trans E.backward_point
  -- The two composites with reversed source maps are each homotopic to the identity on their source.
  let P := homotopicEndomorphism b g (e.comp v) hright E.right.symm y rfl
  let B := homotopicEndomorphism a f (v.comp e) hleft E.left.symm y
    (congrArg g E.forward_point)
  have hp : P.val.forward = F.comp V := by
    rw [P.property]
    exact cylinder_ext b k (fun _ => rfl) (fun _ => rfl)
  have hb : B.val.forward = V.comp U := by
    rw [B.property]
    exact cylinder_ext a l (fun _ => rfl) (fun _ => rfl)
  let G := V.comp P.val.backward
  let W := U.comp B.val.backward
  have hg : G (target b g y) = target a f y := by
    change V (P.val.backward (target b g y)) = _
    rw [P.val.backward_point]
    rfl
  have hw : W (target a f y) = target b k y := by
    change U (B.val.backward (target a f y)) = _
    rw [B.val.backward_point]
    rfl
  let right : (F.comp G).HomotopyRel (ContinuousMap.id _) {target b g y} :=
    P.val.right.cast (by rw [hp]; ext x; rfl) rfl
  let vRight : (V.comp W).HomotopyRel (ContinuousMap.id _) {target a f y} :=
    B.val.right.cast (by rw [hb]; ext x; rfl) rfl
  -- Insert the right inverse of V after G ∘ F, then use the left inverse of F ∘ V.
  let middle := (fixedComp P.val.left W hw V).cast
    (show (V.comp (P.val.backward.comp P.val.forward)).comp W = (G.comp F).comp (V.comp W) by
      rw [hp]
      ext x
      rfl)
    (show (V.comp (ContinuousMap.id _)).comp W = V.comp W by ext x; rfl)
  let first := (fixedComp vRight.symm (ContinuousMap.id _) rfl (G.comp F)).cast
    (show ((G.comp F).comp (ContinuousMap.id _)).comp (ContinuousMap.id _) = G.comp F by ext x; rfl)
    (show ((G.comp F).comp (V.comp W)).comp (ContinuousMap.id _) = (G.comp F).comp (V.comp W) by
      ext x
      rfl)
  exact ⟨⟨F, G, rfl, hg, (first.trans middle).trans vRight, right⟩, rfl⟩

/-- Precomposing the attaching map with an arbitrary based homotopy
equivalence, up to a point-fixed homotopy, preserves the reduced cone. -/
def sourceHomotopyEquivalence (a : A) (b : X) (f : C(A, Y)) (g : C(X, Y))
    (E : BasedEquivalence a b) (H : f.HomotopyRel (g.comp E.forward) {a}) :
    BasedEquivalence (target a f (g b)) (target b g (g b)) := by
  have h : f a = g b := (H.eq_fst 1 (mem_singleton a)).symm.trans
    ((H.apply_one a).trans (congrArg g E.forward_point))
  let C₀ := attachingHomotopyEquivalence a f (g.comp E.forward) H
  exact chain (h ▸ C₀) (strictSourceEquivalence a b g E).val

end SourceHomotopy

section TargetHomotopy

variable {A Y Z : Type*} [TopologicalSpace A] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Postcomposition on the target induces a map of reduced cylinders that
keeps every cylinder representative at the same height. -/
def targetMap (a : A) (f : C(A, Y)) (i : C(Y, Z)) :
    C(ReducedCylinder a f, ReducedCylinder a (i.comp f)) :=
  cylinderLift a f ((target a (i.comp f)).comp i) (cylinder a (i.comp f))
    (cylinder_top a (i.comp f)) (cylinder_tip a (i.comp f)) (cylinder_spine a (i.comp f))

private def replaceForward {U V : Type*} [TopologicalSpace U] [TopologicalSpace V]
    {u : U} {v : V} (E : BasedEquivalence u v) (F : C(U, V))
    (H : E.forward.HomotopyRel F {u}) :
    {D : BasedEquivalence u v // D.forward = F} := by
  have hf : F u = v :=
    (H.apply_one u).symm.trans ((H.eq_fst 1 (mem_singleton u)).trans E.forward_point)
  refine ⟨⟨F, E.backward, hf, E.backward_point, ?_, ?_⟩, rfl⟩
  · exact (H.compContinuousMap E.backward).symm.trans E.left
  · exact ((fixedComp H E.backward E.backward_point (ContinuousMap.id V)).cast
      (by ext x; rfl) (by ext x; rfl)).symm.trans E.right

private def reverseTime : C(I, I) :=
  ⟨unitInterval.symm, unitInterval.continuous_symm⟩

private def targetMotion (a : A) (f : C(A, Y)) (i : C(Y, Y))
    (H : (ContinuousMap.id Y).HomotopyRel i {f a}) :
    (attachingHomotopyEquivalence a f (i.comp f)
      ((fixedComp H f rfl (ContinuousMap.id Y)).cast (by ext x; rfl) (by ext x; rfl))).forward.HomotopyRel
      (targetMap a f i) {target a f (f a)} := by
  let g := i.comp f
  have hi : i (f a) = f a := (H.apply_one (f a)).symm.trans (H.eq_fst 1 (mem_singleton _))
  let h := H.toHomotopy.toContinuousMap
  let onTarget := (target a g).comp h
  let j : C(I × A, A) := ContinuousMap.snd
  let outside : C(I × (I × A), ReducedCylinder a g) := (target a g).comp
    (h.comp ⟨fun p => (clampTime ((p.1 : ℝ) + 2 * (1 - (p.2.1 : ℝ))), f p.2.2),
      (clampTime.continuous.comp (by fun_prop)).prodMk (f.continuous.comp continuous_snd.snd)⟩)
  let inside := inner reverseTime j a g
  have seam (s t : I) (x : A) (ht : (t : ℝ) = collarEdge (reverseTime s)) :
      inside (s, (t, x)) = outside (s, (t, x)) := by
    change cylinder a g (innerHeight (reverseTime s) t, x) =
      target a g (h (clampTime ((s : ℝ) + 2 * (1 - (t : ℝ))), f x))
    have hh : (s : ℝ) + 2 * (1 - (t : ℝ)) = 1 := by
      rw [ht]
      change (s : ℝ) + 2 * (1 - (1 - (1 - (s : ℝ)) / 2)) = 1
      ring
    rw [(collar_seam ht).1, cylinder_top, hh, show clampTime 1 = 1 by exact clampTime_val 1]
    exact congrArg (target a g) (H.apply_one (f x)).symm
  let collarMap := collared reverseTime inside outside seam
  have applyCollar (s t : I) (x : A) : collarMap (s, (t, x)) =
      if (t : ℝ) ≤ collarEdge (reverseTime s) then
        cylinder a g (innerHeight (reverseTime s) t, x)
      else target a g (h (clampTime ((s : ℝ) + 2 * (1 - (t : ℝ))), f x)) := rfl
  have hbase (s : I) : h (s, f a) = f a := H.eq_fst s (mem_singleton _)
  have atTop (s : I) (x : A) : collarMap (s, (1, x)) = onTarget (s, f x) := by
    rw [applyCollar]
    by_cases hs : ((1 : I) : ℝ) ≤ collarEdge (reverseTime s)
    · have he : ((1 : I) : ℝ) = collarEdge (reverseTime s) :=
        le_antisymm hs (sub_le_self _ (div_nonneg (reverseTime s).property.1 (by norm_num)))
      rw [ite_eq_left hs]
      change inside (s, (1, x)) = _
      rw [seam s 1 x he]
      change target a g (h (clampTime ((s : ℝ) + 2 * (1 - ((1 : I) : ℝ))), f x)) = _
      simp [onTarget, h, clampTime_val]
    · rw [ite_eq_right hs]
      simp [onTarget, h, clampTime_val]
  have atTip (s : I) (x : A) : collarMap (s, (0, x)) = onTarget (s, f a) := by
    rw [applyCollar, ite_eq_left (show ((0 : I) : ℝ) ≤ collarEdge (reverseTime s) from
      (collarEdge_pos _).le), innerHeight_zero, cylinder_tip]
    change target a g (i (f a)) = target a g (h (s, f a))
    rw [hi, hbase]
  have atSpine (s t : I) : collarMap (s, (t, a)) = onTarget (s, f a) := by
    rw [applyCollar]
    split
    · rw [cylinder_spine]
      change target a g (i (f a)) = target a g (h (s, f a))
      rw [hi, hbase]
    · change target a g (h (_, f a)) = target a g (h (s, f a))
      rw [hbase, hbase]
  let D := cylinderFamily a f onTarget collarMap atTop atTip atSpine
  let Hf : f.HomotopyRel g {a} :=
    (fixedComp H f rfl (ContinuousMap.id Y)).cast (by ext x; rfl) (by ext x; rfl)
  let E := attachingAux a f g Hf
  change E.val.forward.HomotopyRel (targetMap a f i) _
  refine fixedHomotopy D ?_ ?_ ?_
  · have eq : D.comp ((ContinuousMap.const _ (0 : I)).prodMk (ContinuousMap.id _)) =
        E.val.forward := by
      refine cylinder_ext a f (fun y => (congrArg (target a g) (H.apply_zero y)).trans
        (E.property.1 y).symm) ?_
      rintro ⟨t, x⟩
      change collarMap (0, (t, x)) = _
      rw [applyCollar, show reverseTime 0 = 1 from Subtype.ext (by simp [reverseTime]),
        E.property.2]
      rw [show ((0 : I) : ℝ) = 0 from rfl, zero_add]
      rfl
    exact congrFun (congrArg DFunLike.coe eq)
  · have eq : D.comp ((ContinuousMap.const _ (1 : I)).prodMk (ContinuousMap.id _)) =
        targetMap a f i := by
      refine cylinder_ext a f (fun y => congrArg (target a g) (H.apply_one y)) ?_
      rintro ⟨t, x⟩
      change collarMap (1, (t, x)) = _
      rw [applyCollar, show reverseTime 1 = 0 from Subtype.ext (by simp [reverseTime]),
        ite_eq_left (show (t : ℝ) ≤ collarEdge 0 by simpa [collarEdge] using t.property.2),
        innerHeight_start]
      rfl
    exact congrFun (congrArg DFunLike.coe eq)
  · intro s
    change target a g (h (s, f a)) = _
    rw [hbase]
    exact E.val.forward_point.symm

private def targetEndomorphism (a : A) (f : C(A, Y)) (i : C(Y, Y))
    (H : (ContinuousMap.id Y).HomotopyRel i {f a}) :
    {E : BasedEquivalence (target a f (f a)) (target a (i.comp f) (f a)) //
      E.forward = targetMap a f i} :=
  replaceForward (attachingHomotopyEquivalence a f (i.comp f)
    ((fixedComp H f rfl (ContinuousMap.id Y)).cast (by ext x; rfl) (by ext x; rfl)))
      (targetMap a f i) (targetMotion a f i H)

/-- A based target homotopy equivalence induces a based equivalence on the
actual reduced cylinder. Its forward map acts only on the target summand. -/
def targetHomotopyEquivalence (a : A) (f : C(A, Y)) (z : Z) (E : BasedEquivalence (f a) z) :
    {D : BasedEquivalence (target a f (f a)) (target a (E.forward.comp f) z) //
      D.forward = targetMap a f E.forward} := by
  let e := E.forward
  let v := E.backward
  let g := e.comp f
  let k := v.comp g
  let l := (e.comp v).comp g
  let x₀ := target a f (f a)
  let x₁ := target a g z
  let x₂ := target a k (f a)
  let F := targetMap a f e
  let V := targetMap a g v
  let U := targetMap a k e
  have hg : g a = z := E.forward_point
  let P := targetEndomorphism a f (v.comp e) E.left.symm
  let B := targetEndomorphism a g (e.comp v) (hg ▸ E.right.symm)
  have hp : P.val.forward = V.comp F := by
    rw [P.property]
    exact cylinder_ext a f (fun _ => rfl) (fun _ => rfl)
  have hb : B.val.forward = U.comp V := by
    rw [B.property]
    exact cylinder_ext a g (fun _ => rfl) (fun _ => rfl)
  let G := P.val.backward.comp V
  have hf : F x₀ = x₁ := congrArg (target a g) E.forward_point
  have hv : V x₁ = x₂ := congrArg (target a k) E.backward_point
  have hG : G x₁ = x₀ := (congrArg P.val.backward hv).trans P.val.backward_point
  let L : (G.comp F).HomotopyRel (ContinuousMap.id _) {x₀} :=
    P.val.left.cast (by rw [hp]; ext x; rfl) rfl
  let W := B.val.backward.comp U
  let Vleft : (W.comp V).HomotopyRel (ContinuousMap.id _) {x₁} := by
    change (W.comp V).HomotopyRel (ContinuousMap.id _) {target a g z}
    rw [← hg]
    exact B.val.left.cast (by rw [hb]; ext x; rfl) rfl
  let middle := (fixedComp P.val.right V hv W).cast
    (show (W.comp (P.val.forward.comp P.val.backward)).comp V =
      (W.comp V).comp (F.comp G) by rw [hp]; ext x; rfl)
    (by ext x; rfl)
  let last := (fixedComp Vleft (F.comp G) ((congrArg F hG).trans hf) (ContinuousMap.id _)).cast
    (show ((ContinuousMap.id _).comp (W.comp V)).comp (F.comp G) =
      (W.comp V).comp (F.comp G) by ext x; rfl)
    (show ((ContinuousMap.id _).comp (ContinuousMap.id _)).comp (F.comp G) =
      F.comp G by ext x; rfl)
  exact ⟨⟨F, G, hf, hG, L, (last.symm.trans middle).trans Vleft⟩, rfl⟩

end TargetHomotopy

section Radial

variable {J : Type u} {W : J → Type u} [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
variable {Y : Type u} [TopologicalSpace Y]
variable (L : ∀ i, PreAbstractSimplicialComplex (W i)) (v : ∀ i, W i)
variable (hv : ∀ i, ({v i} : Finset (W i)) ∈ L i)

private abbrev marks := fun i => vertexAt (L i) (v i) (hv i)

variable (f : C(FamilyWedge (marks L v hv), Y))

private abbrev wedgeBase := CompactWedgeFiniteFactor.base (marks L v hv)

private abbrev boundaryι :=
  simplicialInclusion (fun i => radialCell (L i)) (fun i => radialBoundary (L i))

private abbrev attaching := radialAttaching L v hv f

private abbrev radialAttachment := Attachment (boundaryι L) (attaching L v hv f)

/-- The original target in the attachment of ordinary radial cells. -/
abbrev radialAttachmentTarget : C(Y, radialAttachment L v hv f) :=
  (pushout.inl (TopCat.ofHom (attaching L v hv f)) (TopCat.ofHom (boundaryι L))).hom

private abbrev radialCellInclusion :
    C((Σ i, Space (radialCell (L i))), radialAttachment L v hv f) :=
  (pushout.inr (TopCat.ofHom (attaching L v hv f)) (TopCat.ofHom (boundaryι L))).hom

private abbrev spokes :=
  spokeSet (fun i => radialCell (L i)) (fun i => radialBoundary (L i))
    (fun i => radialSpoke (v i)) (attaching L v hv f) (f (wedgeBase L v hv))

private abbrev radialQuotient : C(radialAttachment L v hv f, RadialReducedCone L v hv f) :=
  collapseMap (spokes L v hv f)

/-- The original target after the marked spokes have been collapsed. -/
abbrev radialReducedTarget : C(Y, RadialReducedCone L v hv f) :=
  (radialQuotient L v hv f).comp (radialAttachmentTarget L v hv f)

private abbrev radialBase : RadialReducedCone L v hv f :=
  radialReducedTarget L v hv f (f (wedgeBase L v hv))

private abbrev chart (i : J) := (markedRadialConeHomeomorph (L i) (hv i)).val

/-- The ordinary radial chart followed by the spoke quotient. -/
def radialPath (i : J) : C(I × Space (L i), RadialReducedCone L v hv f) :=
  (radialQuotient L v hv f).comp ((radialCellInclusion L v hv f).comp
    ((ContinuousMap.sigmaMk i).comp
      ((⟨chart L v hv i, (chart L v hv i).continuous⟩ : C(_, _)).comp (collapseMap _))))

private theorem radial_glue (a : Σ i, Subspace (radialCell (L i)) (radialBoundary (L i))) :
    radialAttachmentTarget L v hv f (attaching L v hv f a) =
      radialCellInclusion L v hv f (boundaryι L a) :=
  congrArg (fun k : TopCat.of _ ⟶ radialAttachment L v hv f => k a) pushout.condition

private theorem radialPath_top (i : J) (x : Space (L i)) :
    radialPath L v hv f i (1, x) =
      radialQuotient L v hv f (radialAttachmentTarget L v hv f (f (point _ i x))) := by
  change radialQuotient L v hv f (radialCellInclusion L v hv f
    ⟨i, chart L v hv i (collapseMap _ (1, x))⟩) = _
  rw [(markedRadialConeHomeomorph (L i) (hv i)).property.1]
  exact congrArg (radialQuotient L v hv f)
    (radial_glue L v hv f ⟨i, radialBoundaryInclusion (L i) x⟩).symm

private theorem radialPath_spine (i : J) (t : I) :
    radialPath L v hv f i (t, marks L v hv i) = radialBase L v hv f := by
  let x := chart L v hv i (collapseMap _ (t, marks L v hv i))
  have hx := ((markedRadialConeHomeomorph (L i) (hv i)).property.2 x).mp ⟨t, rfl⟩
  exact Quotient.sound (Or.inr ⟨Or.inr ⟨⟨i, ⟨x, hx⟩⟩, rfl⟩, Or.inl rfl⟩)

private theorem radialPath_tip (i : J) (x : Space (L i)) :
    radialPath L v hv f i (0, x) = radialBase L v hv f := by
  have h : collapseMap {p : I × Space (L i) | p.1 = 0} (0, x) =
      collapseMap _ (0, marks L v hv i) := Quotient.sound (Or.inr ⟨rfl, rfl⟩)
  exact (congrArg (fun z => radialQuotient L v hv f
    (radialCellInclusion L v hv f ⟨i, chart L v hv i z⟩)) h).trans
    (radialPath_spine L v hv f i 0)

private def wedgePath : C(I × FamilyWedge (marks L v hv), RadialReducedCone L v hv f) :=
  (CubeSphereWedge.descendWedge (marks L v hv)
    (fun i => ((radialPath L v hv f i).comp ContinuousMap.prodSwap).curry)
    (x := ContinuousMap.const I (radialBase L v hv f)) (by
      intro i
      ext t
      exact radialPath_spine L v hv f i t)).uncurry.comp ContinuousMap.prodSwap

private theorem wedgePath_top (x : FamilyWedge (marks L v hv)) :
    wedgePath L v hv f (1, x) =
      radialQuotient L v hv f (radialAttachmentTarget L v hv f (f x)) := by
  induction x using Quotient.inductionOn with
  | h x =>
    rcases x with u | ⟨i, x⟩
    · cases u
      rfl
    · exact radialPath_top L v hv f i x

private def toRadial : C(ReducedCylinder (wedgeBase L v hv) f, RadialReducedCone L v hv f) :=
  cylinderLift _ f ((radialQuotient L v hv f).comp (radialAttachmentTarget L v hv f))
    (wedgePath L v hv f) (wedgePath_top L v hv f) (by
      intro x
      induction x using Quotient.inductionOn with
      | h x =>
        rcases x with u | ⟨i, x⟩
        · cases u
          rfl
        · exact radialPath_tip L v hv f i x) (fun _ => rfl)

private abbrev singleCone := ReducedCylinder (wedgeBase L v hv) f

private def fromOrdinaryCone (i : J) :
    C(Collapse {p : I × Space (L i) | p.1 = 0}, singleCone L v hv f) := by
  let k := (cylinder (wedgeBase L v hv) f).comp
    ((ContinuousMap.id I).prodMap (point (marks L v hv) i))
  have hk (p q) (h : (subsetSetoid {p : I × Space (L i) | p.1 = 0}).r p q) :
      k p = k q := by
    rcases h with rfl | ⟨hp, hq⟩
    · rfl
    · change p.1 = 0 at hp
      change q.1 = 0 at hq
      change cylinder _ f (p.1, point _ i p.2) = cylinder _ f (q.1, point _ i q.2)
      rw [hp, hq, cylinder_tip, cylinder_tip]
  exact ⟨Quotient.lift k hk, k.continuous.quotient_lift hk⟩

private def fromRadialCell (i : J) : C(Space (radialCell (L i)), singleCone L v hv f) :=
  (fromOrdinaryCone L v hv f i).comp ⟨(chart L v hv i).symm, (chart L v hv i).symm.continuous⟩

private theorem fromRadialCell_chart (i : J) (t : I) (x : Space (L i)) :
    fromRadialCell L v hv f i (chart L v hv i (collapseMap _ (t, x))) =
      cylinder (wedgeBase L v hv) f (t, point _ i x) := by
  change fromOrdinaryCone L v hv f i
      ((chart L v hv i).symm (chart L v hv i (collapseMap _ (t, x)))) = _
  rw [Homeomorph.symm_apply_apply]
  rfl

private theorem boundary_surjective (i : J) :
    Function.Surjective (radialBoundaryInclusion (L i)) := by
  intro x
  obtain ⟨s, hs, hx⟩ := x.property
  rw [← faceSimplex_eq_convexHull] at hx
  have hleft : s.toLeft = ∅ := hs.2.1.resolve_right (fun h => h)
  have hz : x.val.val (Sum.inl ()) = 0 :=
    hx.2.2 _ (by simp [← Finset.mem_toLeft, hleft])
  let a (w : W i) := x.val.val (Sum.inr w)
  have hsum : (∑ w : W i, a w) = 1 := by
    simpa [Fintype.sum_sum_type, hz, a] using hx.2.1
  have hs' : s.toRight ∈ L i := by
    rcases hs.2.2 with he | he
    · obtain ⟨w, _, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero
        (show (∑ w : W i, a w) ≠ 0 by rw [hsum]; exact one_ne_zero)
      exact (hw (hx.2.2 _ (by simp [← Finset.mem_toRight, he]))).elim
    · exact he
  have ha : a ∈ realization (L i) := by
    refine ⟨s.toRight, hs', ?_⟩
    rw [← faceSimplex_eq_convexHull]
    exact ⟨fun w => hx.1 _, hsum, fun w hw => hx.2.2 _ (fun h => hw (Finset.mem_toRight.mpr h))⟩
  refine ⟨⟨a, ha⟩, Subtype.ext (Subtype.ext (funext ?_))⟩
  rintro (_ | w)
  · exact hz.symm
  · rfl

private def onAttachment : C(radialAttachment L v hv f, singleCone L v hv f) := by
  let g := target (wedgeBase L v hv) f
  let k := ContinuousMap.sigma (fromRadialCell L v hv f)
  have agree (p) : g (attaching L v hv f p) = k (boundaryι L p) := by
    obtain ⟨i, a⟩ := p
    obtain ⟨x, rfl⟩ := boundary_surjective L i a
    change g (f (point _ i x)) =
      fromRadialCell L v hv f i (radialBoundaryInclusion (L i) x).val
    rw [← (markedRadialConeHomeomorph (L i) (hv i)).property.1 x, fromRadialCell_chart]
    exact (cylinder_top _ f (point _ i x)).symm
  exact (pushout.desc (TopCat.ofHom g) (TopCat.ofHom k) (TopCat.ext agree)).hom

private theorem onAttachment_target (y : Y) :
    onAttachment L v hv f (radialAttachmentTarget L v hv f y) = target (wedgeBase L v hv) f y :=
  congrArg (fun k : TopCat.of Y ⟶ TopCat.of (singleCone L v hv f) => k y)
    (pushout.inl_desc _ _ _)

private theorem onAttachment_cell (i : J) (x : Space (radialCell (L i))) :
    onAttachment L v hv f (radialCellInclusion L v hv f ⟨i, x⟩) =
      fromRadialCell L v hv f i x :=
  congrArg (fun k : TopCat.of (Σ i, Space (radialCell (L i))) ⟶
    TopCat.of (singleCone L v hv f) => k ⟨i, x⟩) (pushout.inr_desc _ _ _)

private def fromRadial : C(RadialReducedCone L v hv f, singleCone L v hv f) := by
  let m := onAttachment L v hv f
  have hspokes : ∀ x ∈ spokes L v hv f, m x = target (wedgeBase L v hv) f (f (wedgeBase L v hv)) := by
    intro x hx
    rcases hx with hx | ⟨⟨i, x⟩, rfl⟩
    · obtain rfl : x = radialAttachmentTarget L v hv f (f (wedgeBase L v hv)) := hx
      exact onAttachment_target L v hv f _
    · obtain ⟨t, ht⟩ := ((markedRadialConeHomeomorph (L i) (hv i)).property.2 x.val).mpr x.property
      change onAttachment L v hv f (radialCellInclusion L v hv f ⟨i, x.val⟩) = _
      rw [← ht, onAttachment_cell, fromRadialCell_chart, point_base]
      exact cylinder_spine _ f t
  have respects (x y) (h : (subsetSetoid (spokes L v hv f)).r x y) : m x = m y := by
    rcases h with rfl | ⟨hx, hy⟩
    · rfl
    · exact (hspokes x hx).trans (hspokes y hy).symm
  exact ⟨Quotient.lift m respects, m.continuous.quotient_lift respects⟩

private theorem fromRadial_toRadial :
    (fromRadial L v hv f).comp (toRadial L v hv f) = ContinuousMap.id _ := by
  apply cylinder_ext
  · intro y
    exact onAttachment_target L v hv f y
  · rintro ⟨t, x⟩
    induction x using Quotient.inductionOn with
    | h x =>
      rcases x with u | ⟨i, x⟩
      · cases u
        exact (onAttachment_target L v hv f _).trans (cylinder_spine _ f t).symm
      · change onAttachment L v hv f (radialCellInclusion L v hv f
          ⟨i, chart L v hv i (collapseMap _ (t, x))⟩) = cylinder _ f (t, point _ i x)
        rw [onAttachment_cell, fromRadialCell_chart]

private theorem toRadial_fromRadial :
    (toRadial L v hv f).comp (fromRadial L v hv f) = ContinuousMap.id _ := by
  let A := radialAttachment L v hv f
  let R := RadialReducedCone L v hv f
  have h : TopCat.ofHom ((toRadial L v hv f).comp (onAttachment L v hv f)) =
      TopCat.ofHom (radialQuotient L v hv f) := by
    apply pushout.hom_ext
    · apply TopCat.ext
      intro y
      change toRadial L v hv f (onAttachment L v hv f (radialAttachmentTarget L v hv f y)) =
        radialQuotient L v hv f (radialAttachmentTarget L v hv f y)
      rw [onAttachment_target]
      rfl
    · apply TopCat.ext
      rintro ⟨i, x⟩
      obtain ⟨z, rfl⟩ := (chart L v hv i).surjective x
      obtain ⟨⟨t, x⟩, rfl⟩ := Quotient.mk_surjective z
      change toRadial L v hv f (onAttachment L v hv f (radialCellInclusion L v hv f
        ⟨i, chart L v hv i (collapseMap _ (t, x))⟩)) = _
      rw [onAttachment_cell, fromRadialCell_chart]
      rfl
  ext z
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective z
  exact congrArg (fun k : TopCat.of A ⟶ TopCat.of R => k x) h

/-- The coned-cell quotient is the reduced cylinder on the entire wedge. The
homeomorphism identifies the two copies of the original target pointwise. -/
def radialReducedConeHomeomorph :
    {e : RadialReducedCone L v hv f ≃ₜ ReducedCylinder (CompactWedgeFiniteFactor.base _) f //
      (∀ y, e (radialReducedTarget L v hv f y) = target (wedgeBase L v hv) f y) ∧
      (∀ i t x, e (radialPath L v hv f i (t, x)) =
        cylinder (wedgeBase L v hv) f (t, point _ i x))} :=
  ⟨{ toFun := fromRadial L v hv f
     invFun := toRadial L v hv f
     left_inv := DFunLike.congr_fun (toRadial_fromRadial L v hv f)
     right_inv := DFunLike.congr_fun (fromRadial_toRadial L v hv f)
     continuous_toFun := (fromRadial L v hv f).continuous
     continuous_invFun := (toRadial L v hv f).continuous },
    onAttachment_target L v hv f, by
      intro i t x
      change onAttachment L v hv f (radialCellInclusion L v hv f
        ⟨i, chart L v hv i (collapseMap _ (t, x))⟩) = _
      rw [onAttachment_cell, fromRadialCell_chart]⟩

/-- The ordinary radial attachment is based homotopy equivalent to the single
reduced cylinder. Its forward map is the spoke quotient followed by the
homeomorphism, and it identifies the original target pointwise. -/
def radialAttachmentEquivalence :
    let y := f (CompactWedgeFiniteFactor.base _)
    {E : BasedEquivalence (radialAttachmentTarget L v hv f y) (target (wedgeBase L v hv) f y) //
      E.forward = (⟨(radialReducedConeHomeomorph L v hv f).val,
        (radialReducedConeHomeomorph L v hv f).val.continuous⟩ : C(_, _)).comp
          (radialQuotient L v hv f) ∧
      ∀ z, E.forward (radialAttachmentTarget L v hv f z) = target (wedgeBase L v hv) f z} := by
  dsimp only
  let R := (radialSpokeCollapse L v hv f).val
  let E := radialReducedConeHomeomorph L v hv f
  let e : C(_, _) := ⟨E.val, E.val.continuous⟩
  let d : C(_, _) := ⟨E.val.symm, E.val.symm.continuous⟩
  let b := radialBase L v hv f
  let c := target (wedgeBase L v hv) f (f (wedgeBase L v hv))
  have he : e b = c := E.property.1 _
  have hd : d c = b := by
    change E.val.symm c = b
    rw [← he]
    exact E.val.symm_apply_apply b
  let F := e.comp R.forward
  let G := R.backward.comp d
  have hleft : G.comp F = R.backward.comp R.forward := by
    ext x
    change R.backward (E.val.symm (E.val (R.forward x))) = _
    rw [Homeomorph.symm_apply_apply]
    rfl
  let right : (F.comp G).HomotopyRel (ContinuousMap.id _) {c} :=
    { toFun := fun p => e (R.right (p.1, d p.2))
      continuous_toFun := e.continuous.comp
        (R.right.continuous.comp (continuous_fst.prodMk (d.continuous.comp continuous_snd)))
      map_zero_left := fun z => congrArg e (R.right.apply_zero (d z))
      map_one_left := fun z =>
        (congrArg e (R.right.apply_one (d z))).trans (E.val.apply_symm_apply z)
      prop' := by
        intro t z hz
        obtain rfl : z = c := hz
        change e (R.right (t, d c)) = e ((R.forward.comp R.backward) (d c))
        rw [hd]
        exact congrArg e (R.right.eq_fst t (Set.mem_singleton b)) }
  exact ⟨⟨F, G, (congrArg e R.forward_point).trans he,
      (congrArg R.backward hd).trans R.backward_point, R.left.cast hleft.symm rfl, right⟩,
    congrArg (fun q => e.comp q) (radialSpokeCollapse L v hv f).property, by
      intro z
      change e (R.forward (radialAttachmentTarget L v hv f z)) = _
      rw [show R.forward = radialQuotient L v hv f from
        (radialSpokeCollapse L v hv f).property]
      exact E.property.1 z⟩

end Radial

end D5.S3.Geometry.Gluing.ReducedMappingCone
