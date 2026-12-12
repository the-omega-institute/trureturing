/- GID: D5/S3/Geometry/Gluing/CubeSphereWedge
   generality: G
   mirror-B: D5/B/S3/Geometry/Gluing/CubeSphereWedge
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Topology.Homotopy.HomotopyGroup]
   utility: none
   digest: Based maps act by postcomposition on the second homotopy group. -/
import D5.S3.Geometry.CompactWedgeFiniteFactor
import Mathlib.Topology.Homotopy.HomotopyGroup

set_option autoImplicit false

noncomputable section

open Set Topology
open scoped ContinuousMap unitInterval

namespace D5.S3.Geometry.CubeSphereWedge

section Postcomposition

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}

/-- The class of a square loop in the second homotopy group. -/
def loopClass (p : GenLoop (Fin 2) X x) : HomotopyGroup.Pi 2 X x :=
  Quotient.mk' p

/-- Postcompose a square loop by a continuous map preserving the basepoint. -/
def postcomposeLoop (f : C(X, Y)) (hf : f x = y) (p : GenLoop (Fin 2) X x) :
    GenLoop (Fin 2) Y y :=
  ⟨f.comp p.1, fun z hz => (congrArg f (GenLoop.boundary p z hz)).trans hf⟩

private theorem postcomposeLoop_transAt (f : C(X, Y)) (hf : f x = y)
    (i : Fin 2) (p q : GenLoop (Fin 2) X x) :
    postcomposeLoop f hf (GenLoop.transAt i p q) =
      GenLoop.transAt i (postcomposeLoop f hf p) (postcomposeLoop f hf q) := by
  apply GenLoop.ext
  intro z
  change f (GenLoop.transAt i p q z) = _
  simp only [GenLoop.transAt, GenLoop.coe_copy]
  split_ifs <;> rfl

/-- The induced group homomorphism on the second homotopy group. -/
def postcompose (f : C(X, Y)) (hf : f x = y) :
    HomotopyGroup.Pi 2 X x →* HomotopyGroup.Pi 2 Y y where
  toFun := Quotient.map (postcomposeLoop f hf) (by
    intro p q hpq
    change GenLoop.Homotopic p q at hpq
    exact hpq.map (·.compContinuousMap f))
  map_one' := by
    rw [HomotopyGroup.one_def, HomotopyGroup.one_def]
    apply congrArg Quotient.mk'
    exact GenLoop.ext _ _ (fun _ => hf)
  map_mul' := by
    intro a b
    induction a using Quotient.inductionOn with
    | h p =>
      induction b using Quotient.inductionOn with
      | h q =>
        simp only [HomotopyGroup.mul_spec (i := (0 : Fin 2))]
        change loopClass (postcomposeLoop f hf (GenLoop.transAt 0 q p)) =
          loopClass (postcomposeLoop f hf p) * loopClass (postcomposeLoop f hf q)
        rw [postcomposeLoop_transAt]
        exact (HomotopyGroup.mul_spec (i := (0 : Fin 2))).symm

@[simp] theorem postcompose_loopClass (f : C(X, Y)) (hf : f x = y)
    (p : GenLoop (Fin 2) X x) :
    postcompose f hf (loopClass p) = loopClass (postcomposeLoop f hf p) :=
  rfl

end Postcomposition

open FiniteConeUnionWedge (Collapse collapseMap subsetSetoid)
open CompactWedgeFiniteFactor (FamilyWedge basePoints base point point_base)

private def collapseDescend {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (S : Set X) (f : C(X, Y)) (y : Y) (hf : ∀ z ∈ S, f z = y) :
    C(Collapse S, Y) := by
  have respects : ∀ z w, (subsetSetoid S).r z w → f z = f w := by
    rintro z w (rfl | ⟨hz, hw⟩)
    · rfl
    · exact (hf z hz).trans (hf w hw).symm
  exact ⟨Quotient.lift f respects, f.continuous.quotient_lift respects⟩

section Wedge

variable {J : Type*} {Z : J → Type*} [∀ j, TopologicalSpace (Z j)] (b : ∀ j, Z j)
variable {X : Type*} [TopologicalSpace X] {x : X}

/-- Glue based maps on the factors of the ordinary quotient wedge. -/
def descendWedge (f : ∀ j, C(Z j, X)) (hf : ∀ j, f j (b j) = x) :
    C(FamilyWedge b, X) :=
  collapseDescend (basePoints b)
    ⟨Sum.elim (fun _ => x) (fun z => f z.1 z.2),
      continuous_const.sumElim (continuous_sigma_iff.mpr (fun j => (f j).continuous))⟩
    x (by
      rintro _ (rfl | ⟨j, rfl⟩)
      · rfl
      · exact hf j)

@[simp] theorem descendWedge_base (f : ∀ j, C(Z j, X)) (hf : ∀ j, f j (b j) = x) :
    descendWedge b f hf (base b) = x :=
  rfl

@[simp] theorem descendWedge_point (f : ∀ j, C(Z j, X)) (hf : ∀ j, f j (b j) = x)
    (j : J) (z : Z j) :
    descendWedge b f hf (point b j z) = f j z :=
  rfl

/-- Glue relative homotopies of the restrictions, fixing the common basepoint
throughout. The empty family is handled by the distinguished quotient class. -/
def descendWedgeHomotopy {f g : C(FamilyWedge b, X)}
    (hf : f (base b) = x) (hg : g (base b) = x)
    (H : ∀ j, (f.comp (point b j)).HomotopyRel (g.comp (point b j)) {b j}) :
    f.HomotopyRel g {base b} := by
  let paths (j : J) : C(Z j, C(I, X)) :=
    ((H j).toContinuousMap.comp (⟨Prod.swap, continuous_swap⟩ : C(Z j × I, I × Z j))).curry
  have hpaths (j : J) : paths j (b j) = ContinuousMap.const I x := by
    ext t
    exact ((H j).eq_fst t (Set.mem_singleton _)).trans
      ((congrArg f (point_base b j)).trans hf)
  let P := descendWedge b paths hpaths
  let D : C(I × FamilyWedge b, X) :=
    P.uncurry.comp ⟨Prod.swap, continuous_swap⟩
  refine { toFun := D
           continuous_toFun := D.continuous
           map_zero_left := ?_
           map_one_left := ?_
           prop' := ?_ }
  · intro z
    induction z using Quotient.inductionOn with
    | h z =>
      rcases z with u | ⟨j, z⟩
      · cases u
        exact hf.symm
      · exact (H j).apply_zero z
  · intro z
    induction z using Quotient.inductionOn with
    | h z =>
      rcases z with u | ⟨j, z⟩
      · cases u
        exact hg.symm
      · exact (H j).apply_one z
  · intro t z hz
    obtain rfl := Set.mem_singleton_iff.mp hz
    exact hf.symm

end Wedge

section Square

/-- The square with its entire boundary identified to one point. -/
abbrev Sphere := Collapse (Cube.boundary (Fin 2))

/-- The square quotient map. -/
def sphereQuotient : C(I^(Fin 2), Sphere) := collapseMap (Cube.boundary (Fin 2))

/-- The collapsed boundary class. -/
def sphereBase : Sphere := sphereQuotient (fun _ => 0)

private theorem sphereQuotient_boundary (z : I^(Fin 2))
    (hz : z ∈ Cube.boundary (Fin 2)) : sphereQuotient z = sphereBase :=
  Quotient.sound (Or.inr ⟨hz, ⟨0, Or.inl rfl⟩⟩)

/-- The square quotient regarded as a based loop. -/
def quotientLoop : GenLoop (Fin 2) Sphere sphereBase :=
  ⟨sphereQuotient, sphereQuotient_boundary⟩

variable {X : Type*} [TopologicalSpace X] {x : X}

/-- A boundary-constant square map descends to the square quotient. -/
def descendLoop (p : GenLoop (Fin 2) X x) : C(Sphere, X) :=
  collapseDescend (Cube.boundary (Fin 2)) p.1 x (GenLoop.boundary p)

@[simp] theorem descendLoop_base (p : GenLoop (Fin 2) X x) :
    descendLoop p sphereBase = x :=
  GenLoop.boundary p _ ⟨0, Or.inl rfl⟩

/-- Equal square-loop classes of based sphere maps give an actual homotopy
fixing the collapsed boundary point. -/
def sphereHomotopyOfClass {f g : C(Sphere, X)} (hf : f sphereBase = x)
    (hg : g sphereBase = x)
    (h : loopClass (postcomposeLoop f hf quotientLoop) =
      loopClass (postcomposeLoop g hg quotientLoop)) :
    f.HomotopyRel g {sphereBase} := by
  have hh : GenLoop.Homotopic (postcomposeLoop f hf quotientLoop)
      (postcomposeLoop g hg quotientLoop) := Quotient.exact h
  let H := hh.some
  have respects (t : I) : ∀ z w, (subsetSetoid (Cube.boundary (Fin 2))).r z w →
      H (t, z) = H (t, w) := by
    rintro z w (rfl | ⟨hz, hw⟩)
    · rfl
    · exact (H.eq_fst t hz).trans
        ((congrArg f ((sphereQuotient_boundary z hz).trans
          (sphereQuotient_boundary w hw).symm)).trans (H.eq_fst t hw).symm)
  refine { toFun := fun z => Quotient.lift (fun w => H (z.1, w)) (respects z.1) z.2
           continuous_toFun := ?_
           map_zero_left := ?_
           map_one_left := ?_
           prop' := ?_ }
  · apply isQuotientMap_quotient_mk'.continuous_lift_prod_right
    exact H.continuous
  · intro z
    induction z using Quotient.inductionOn with
    | h w => exact H.apply_zero w
  · intro z
    induction z using Quotient.inductionOn with
    | h w => exact H.apply_one w
  · intro t z hz
    obtain rfl := Set.mem_singleton_iff.mp hz
    exact H.eq_fst t (x := fun _ => 0) ⟨0, Or.inl rfl⟩

end Square

end D5.S3.Geometry.CubeSphereWedge
