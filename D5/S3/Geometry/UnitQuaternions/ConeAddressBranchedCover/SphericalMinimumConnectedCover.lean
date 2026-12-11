/- GID: D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SphericalMinimumConnectedCover
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SphericalMinimumConnectedCover
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The actual connected frame cover is the smallest single-valued spherical development. -/

import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalPuncturedCover
import Mathlib.Topology.Homotopy.Lifting

namespace D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopment

open CellGluing Set FundamentalGroup

section PointedLift

variable {X A E : Type*} [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace E]
variable {p : E → X} (cover : IsCoveringMap p)
variable {f : C(A, X)} {a₀ : A} {e₀ : E} (base : p e₀ = f a₀)

set_option backward.isDefEq.respectTransparency.types false in
private theorem close_in_cover_range {γ : FundamentalGroup X (f a₀)}
    (closed : cover.monodromy γ.asHom ⟨e₀, base⟩ = ⟨e₀, base⟩) :
    γ ∈ (mapOfEq ⟨p, cover.continuous⟩ base).range := by
  let e : p ⁻¹' {f a₀} := ⟨e₀, base⟩
  have val : e₀ = (cover.monodromy γ.asHom e).val := congrArg Subtype.val closed.symm
  refine ⟨.of ((cover.liftPathQuotient γ.asHom e).cast rfl val), ?_⟩
  rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.map_cast,
    IsCoveringMap.map_liftPathQuotient]
  apply CategoryTheory.End.ext_iff.mpr
  change Path.Homotopic.Quotient.cast
    (Path.Homotopic.Quotient.cast
      (Path.Homotopic.Quotient.cast γ.asHom _ _) _ _) _ _ = γ.asHom
  rw [Path.Homotopic.Quotient.cast_cast, Path.Homotopic.Quotient.cast_cast]
  exact Path.Homotopic.Quotient.cast_rfl_rfl γ.asHom

/-- The fixed sheet criterion gives a unique pointed factorization over the base. -/
private theorem unique_factor_of_closed_lift [PathConnectedSpace A] [LocallyPathConnectedSpace A]
    (closed : ∀ γ : FundamentalGroup A a₀,
      cover.monodromy (map f a₀ γ).asHom ⟨e₀,base⟩ = ⟨e₀,base⟩) :
    ∃! lift : C(A,E), lift a₀ = e₀ ∧ p ∘ lift = f := by
  apply cover.existsUnique_continuousMap_lifts_of_range_le base
  rintro _ ⟨γ, rfl⟩
  exact close_in_cover_range cover base (closed γ)

end PointedLift

private theorem frames_identified_by_distinct_interior_point (x : PositiveOctant)
    (positive : ∀ i, 0 < x.val i) (distinct : Function.Injective x.val)
    (c d : ReachableChart) (face : c.val.1 = d.val.1)
    (reading : inSphere c x = inSphere d x) : c = d := by
  have value (k : Corner) :
      signValue (c.val.2.2 (c.val.2.1.symm k)) * x.val (c.val.2.1.symm k) =
      signValue (d.val.2.2 (d.val.2.1.symm k)) * x.val (d.val.2.1.symm k) :=
    congrArg (fun sphere : UnitSphere => sphere.val k) reading
  have absSign (b : Bool) : |signValue b| = 1 := by
    cases b <;> simp [signValue]
  have sameInverse (k : Corner) : c.val.2.1.symm k = d.val.2.1.symm k := by
    apply distinct
    simpa only [abs_mul, absSign, abs_of_pos (positive _), one_mul] using
      congrArg abs (value k)
  have permutation : c.val.2.1 = d.val.2.1 :=
    congrArg Equiv.symm (Equiv.ext sameInverse)
  have signs : c.val.2.2 = d.val.2.2 := by
    funext k
    have same := value (c.val.2.1 k)
    rw [← permutation, Equiv.symm_apply_apply] at same
    have eq := mul_right_cancel₀ (positive k).ne' same
    cases h : c.val.2.2 k <;> cases j : d.val.2.2 k
    all_goals simp only [h,j,signValue,Bool.false_eq_true,ite_false,ite_true] at eq
    all_goals first | rfl | norm_num at eq
  exact Subtype.ext (Prod.ext face (Prod.ext permutation signs))

private theorem development_injective_on_distinct_interior_fiber
    (f : Face) (x : PositiveOctant) (positive : ∀ i, 0 < x.val i)
    (distinct : Function.Injective x.val) :
    Set.InjOn completedDevelopment (baseOctantProjection ⁻¹' {Quot.mk BaseGlue (f,x)}) := by
  intro a ha b hb eq
  obtain ⟨⟨c,y⟩,cy,rfl⟩ := base_can_choose_raw_representative (f,x) a ha
  obtain ⟨⟨d,z⟩,dz,rfl⟩ := base_can_choose_raw_representative (f,x) b hb
  change (c.val.1,y) = (f,x) at cy
  change (d.val.1,z) = (f,x) at dz
  obtain ⟨cf,xy⟩ := Prod.mk.inj cy
  obtain ⟨df,xz⟩ := Prod.mk.inj dz
  subst y
  subst z
  have same := frames_identified_by_distinct_interior_point x positive distinct c d (cf.trans df.symm) eq
  subst d
  rfl

/-- If the continuation of a single-valued development has the same endpoint
values along all lifted paths, it factors uniquely through the frame cover. -/
private theorem single_valued_development_factors
    {A : Type*} [TopologicalSpace A] [PathConnectedSpace A] [LocallyPathConnectedSpace A]
    (p : C(A,PuncturedBottle)) (d : C(A,UnitSphere)) (a₀ : A) (e₀ : PuncturedFrameSpace)
    (base : regularProjection e₀ = p a₀)
    (f : Face) (x : PositiveOctant) (positive : ∀ i, 0 < x.val i)
    (distinct : Function.Injective x.val) (inChart : (p a₀).val = Quot.mk BaseGlue (f,x))
    (initial : d a₀ = completedDevelopment e₀.val)
    (continues : ∀ a : A, ∀ γ : Path a₀ a,
      completedDevelopment
        (regularProjection_cover.liftPath (γ.map p.continuous) e₀
          ((γ.map p.continuous).source.trans base.symm) 1).val = d a) :
    ∃! factor : C(A,PuncturedFrameSpace),
      factor a₀ = e₀ ∧ regularProjection ∘ factor = p ∧
        (fun a => completedDevelopment (factor a).val) = d := by
  have loopClosed (γ : FundamentalGroup A a₀) :
      regularProjection_cover.monodromy (map p a₀ γ).asHom ⟨e₀,base⟩ = ⟨e₀,base⟩ := by
    rcases γ with ⟨γ⟩
    induction γ using Quotient.inductionOn with
    | _ γ =>
      let ending := regularProjection_cover.monodromy (map p a₀ (.of (.mk γ))).asHom ⟨e₀,base⟩
      have endingBase : baseOctantProjection ending.val.val = Quot.mk BaseGlue (f,x) :=
        (congrArg Subtype.val ending.property).trans inChart
      have startBase : baseOctantProjection e₀.val = Quot.mk BaseGlue (f,x) :=
        (congrArg Subtype.val base).trans inChart
      apply Subtype.ext
      apply Subtype.ext
      apply development_injective_on_distinct_interior_fiber f x positive distinct endingBase startBase
      exact (continues a₀ γ).trans initial
  obtain ⟨factor, ⟨factorStart, factorBase⟩, unique⟩ :=
    unique_factor_of_closed_lift regularProjection_cover base loopClosed
  refine ⟨factor, ⟨factorStart,factorBase,?_⟩, fun lift h => unique lift ⟨h.1,h.2.1⟩⟩
  funext a
  obtain ⟨γ⟩ := PathConnectedSpace.joined a₀ a
  let Γ : C(unitInterval, PuncturedFrameSpace) := factor.comp γ.toContinuousMap
  have proj : regularProjection ∘ Γ = γ.map p.continuous := by
    funext t
    exact congrFun factorBase (γ t)
  have start : Γ 0 = e₀ := by
    change factor (γ 0) = e₀
    rw [γ.source, factorStart]
  have lifted := (regularProjection_cover.eq_liftPath_iff'
    ((γ.map p.continuous).source.trans base.symm)).mpr ⟨proj,start⟩
  have endValue : (Γ 1).val =
      (regularProjection_cover.liftPath (γ.map p.continuous) e₀
        ((γ.map p.continuous).source.trans base.symm) 1).val :=
    congrArg (fun map : C(unitInterval,PuncturedFrameSpace) => (map 1).val) lifted
  change completedDevelopment (factor a).val = d a
  rw [show factor a = Γ 1 from congrArg factor γ.target.symm, endValue]
  exact continues a γ

private theorem factor_through_connected_cover_surjective
    {A X E : Type*} [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace E]
    [PathConnectedSpace E] {p : A → X} {q : E → X}
    (pCover : IsCoveringMap p) (qCover : IsCoveringMap q)
    (factor : C(A,E)) (projectionEq : q ∘ factor = p) (a₀ : A) :
    Function.Surjective factor := by
  intro e
  obtain ⟨γ⟩ := PathConnectedSpace.joined (factor a₀) e
  let β := γ.map qCover.continuous
  have start : β 0 = p a₀ := β.source.trans (congrFun projectionEq a₀)
  let lift := pCover.liftPath β a₀ start
  have project : q ∘ (factor.comp lift) = β := by
    funext t
    exact (congrFun projectionEq (lift t)).trans (congrFun (pCover.liftPath_lifts β a₀ start) t)
  have agreement : (factor.comp lift) 0 = γ.toContinuousMap 0 :=
    (congrArg factor (pCover.liftPath_zero β a₀ start)).trans γ.source.symm
  have equal : (factor.comp lift : C(unitInterval,E)) = γ.toContinuousMap := by
    apply ContinuousMap.ext
    exact congrFun (qCover.eq_of_comp_eq (factor.comp lift).continuous γ.continuous project 0 agreement)
  exact ⟨lift 1, (congrArg (fun g : C(unitInterval,E) => g 1) equal).trans γ.target⟩

/-- The actual 24-sheeted connected frame cover is a factor of each covering
on which spherical continuation is single-valued. In particular every
finite such covering has degree at least 24 at the comparison point. -/
theorem single_valued_spherical_cover_minimal
    {A : Type*} [TopologicalSpace A] [ConnectedSpace A]
    (p : C(A,PuncturedBottle)) (pCover : IsCoveringMap p) (d : C(A,UnitSphere))
    (a₀ : A) (e₀ : PuncturedFrameSpace) (base : regularProjection e₀ = p a₀)
    (f : Face) (x : PositiveOctant) (positive : ∀ i, 0 < x.val i)
    (distinct : Function.Injective x.val) (inChart : (p a₀).val = Quot.mk BaseGlue (f,x))
    (continues : ∀ a : A, ∀ γ : Path a₀ a,
      completedDevelopment
        (regularProjection_cover.liftPath (γ.map p.continuous) e₀
          ((γ.map p.continuous).source.trans base.symm) 1).val = d a) :
    (∃! factor : C(A,PuncturedFrameSpace),
      factor a₀ = e₀ ∧ regularProjection ∘ factor = p ∧
        (fun a => completedDevelopment (factor a).val) = d ∧ Function.Surjective factor) ∧
    (∀ n : ℕ, Nonempty ({a : A // p a = p a₀} ≃ Fin n) → 24 ≤ n) := by
  let : LocallyPathConnectedSpace A := cover_of_punctured_bottle_locally_path_connected pCover
  let : PathConnectedSpace A := PathConnectedSpace.of_locallyPathConnectedSpace
  have initial : d a₀ = completedDevelopment e₀.val := by
    have atStart := (continues a₀ (Path.refl a₀)).symm
    change d a₀ = completedDevelopment
      (regularProjection_cover.liftPath (.const unitInterval (p a₀)) e₀ base.symm 1).val at atStart
    rwa [regularProjection_cover.liftPath_const] at atStart
  obtain ⟨factor, ⟨starts,projectionEq,preserves⟩,unique⟩ :=
    single_valued_development_factors p d a₀ e₀ base f x positive distinct inChart initial continues
  let _ : PathConnectedSpace PuncturedFrameSpace := punctured_frame_space_path_connected
  have on := factor_through_connected_cover_surjective pCover regularProjection_cover factor projectionEq a₀
  refine ⟨⟨factor,⟨starts,projectionEq,preserves,on⟩,fun g h => unique g ⟨h.1,h.2.1,h.2.2.1⟩⟩,?_⟩
  rintro n ⟨degree⟩
  obtain ⟨d24⟩ := spherical_development_bottle_regular_cover.2 (p a₀).val (p a₀).property
  let fromFiber (y : {p' : CompletedFrameSpace // baseOctantProjection p' = (p a₀).val}) :
      {z : PuncturedFrameSpace // regularProjection z = p a₀} :=
    ⟨⟨y.val,show baseOctantProjection y.val ∈ regularBase from by rw [y.property]; exact (p a₀).property⟩,
      Subtype.ext y.property⟩
  let to24 (v : Fin n) : Fin 24 := d24
    ⟨(factor (degree.symm v).val).val,
     congrArg Subtype.val ((congrFun projectionEq (degree.symm v).val).trans (degree.symm v).property)⟩
  have surjective : Function.Surjective to24 := by
    intro k
    let y := fromFiber (d24.symm k)
    obtain ⟨a,ha⟩ := on y.val
    have pa : p a = p a₀ := (congrFun projectionEq a).symm.trans ((congrArg regularProjection ha).trans y.property)
    refine ⟨degree ⟨a,pa⟩,?_⟩
    dsimp only [to24]
    rw [degree.symm_apply_apply]
    refine (congrArg d24 (Subtype.ext ?_)).trans (d24.apply_symm_apply k)
    change (factor a).val = (d24.symm k).val
    exact congrArg (fun z : PuncturedFrameSpace => z.val) ha
  simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective to24 surjective

end D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopment
