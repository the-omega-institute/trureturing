/- GID: D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SphericalCoverHolonomyKernel
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SphericalCoverHolonomyKernel
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The connected frame cover corresponds to the kernel of spherical monodromy. -/

import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalPuncturedCover
import Mathlib.Topology.Homotopy.Lifting

namespace D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopment

open CellGluing Set SphericalDevelopingHolonomy FundamentalGroup

private def translateChart (w : EvenFrame) (a : ReachableChart) : ReachableChart :=
  ⟨(a.val.1, a.val.2.1.trans w.val.1, fun k => w.val.2 (a.val.2.1 k) ^^ a.val.2.2 k), by
    rw [parity_composition,w.property,Bool.false_xor,a.property]⟩

private def translatePoint (w : EvenFrame) (a : ChartPoint) : ChartPoint :=
  ⟨translateChart w a.1,a.2⟩

private theorem translate_preserves_gluing (w : EvenFrame) {a b : ChartPoint} (h : GluePoints a b) :
    GluePoints (translatePoint w a) (translatePoint w b) := by
  cases h with
  | edge e p q t u step hl hu x y start finish hx hy =>
    let shifted : DevelopingTransport.Signs := fun k => w.val.2 (p k) ^^ t k
    have low : parity shifted = chartParity (lowerFace e) :=
      (translateChart w ⟨(lowerFace e,p,t),hl⟩).property
    have high : parity (fun j => shifted (q j) ^^ u j) = chartParity (upperFace e) := by
      rw [parity_composition q shifted u, low]
      rw [parity_composition q t u, hl] at hu
      exact hu
    have exactEnd : translatePoint w ⟨⟨(upperFace e,q.trans p,fun j => t (q j) ^^ u j),hu⟩,y⟩ =
        ⟨⟨(upperFace e,q.trans (p.trans w.val.1),fun j => shifted (q j) ^^ u j),high⟩,y⟩ := by
      apply Sigma.ext
      · apply Subtype.ext
        change (upperFace e,(q.trans p).trans w.val.1,
          fun k => w.val.2 (p (q k)) ^^ (t (q k) ^^ u k)) =
            (upperFace e,q.trans (p.trans w.val.1),fun j => shifted (q j) ^^ u j)
        refine Prod.ext rfl (Prod.ext (Equiv.trans_assoc _ _ _) ?_)
        funext k
        exact (Bool.xor_assoc _ _ _).symm
      · exact heq_of_eq rfl
    rw [exactEnd]
    exact GluePoints.edge e (p.trans w.val.1) q shifted u step low high x y start finish hx hy

private def translateDevelopmentCover (w : EvenFrame) : CompletedFrameSpace → CompletedFrameSpace :=
  Quot.lift (fun a => Quot.mk GluePoints (translatePoint w a))
    (fun _ _ h => Quot.sound (translate_preserves_gluing w h))

private theorem continuous_translate_development_cover (w : EvenFrame) :
    Continuous (translateDevelopmentCover w) := by
  apply continuous_quot_lift
  refine (continuous_quot_mk (r := GluePoints)).comp ?_
  refine continuous_sigma (f := translatePoint w) fun a => ?_
  exact @continuous_sigmaMk ReachableChart (fun _ => PositiveOctant) _ (translateChart w a)

private theorem translate_preserves_projection (w : EvenFrame) (z : CompletedFrameSpace) :
    baseOctantProjection (translateDevelopmentCover w z) = baseOctantProjection z := by
  induction z using Quot.inductionOn
  rfl

private def translateRegularCover (w : EvenFrame) : C(PuncturedFrameSpace,PuncturedFrameSpace) :=
  ⟨fun z => ⟨translateDevelopmentCover w z.val, by
      have regular := z.property
      change baseOctantProjection z.val ∈ regularBase at regular
      simpa only [mem_preimage,translate_preserves_projection] using regular⟩,
    ((continuous_translate_development_cover w).comp continuous_subtype_val).subtype_mk _⟩

private theorem regular_translate_projection (w : EvenFrame) :
    regularProjection ∘ translateRegularCover w = regularProjection :=
  funext fun z => Subtype.ext (translate_preserves_projection w z.val)

private def originChart : ReachableChart :=
  chartAt 0 ⟨(Equiv.refl Corner,zeroSigns),by decide +kernel⟩

private theorem reference_fiber_translates (basepoint : PuncturedBottle) (x : PositiveOctant)
    (inChart : basepoint.val = Quot.mk BaseGlue (0,x))
    (z : regularProjection ⁻¹' {basepoint}) :
    ∃ w : EvenFrame,
      translateDevelopmentCover w (Quot.mk GluePoints ⟨originChart,x⟩) = z.val.val := by
  have project : baseOctantProjection z.val.val = Quot.mk BaseGlue (0,x) :=
    (congrArg Subtype.val z.property).trans inChart
  obtain ⟨⟨⟨⟨f,p,t⟩,grade⟩,y⟩,raw,equal⟩ :=
    base_can_choose_raw_representative (0,x) z.val.val project
  change (f,y) = (0,x) at raw
  obtain ⟨rfl,xy⟩ := Prod.mk.inj raw
  subst y
  let w : EvenFrame := ⟨(p,t),grade⟩
  use w
  rw [← equal]
  apply congrArg (Quot.mk GluePoints)
  apply Sigma.ext
  · apply Subtype.ext
    change (0, (Equiv.refl Corner).trans p, fun k => t k ^^ false) = (0,p,t)
    refine Prod.ext rfl (Prod.ext (Equiv.refl_trans _) ?_)
    funext k
    exact Bool.xor_false _
  · exact heq_of_eq rfl

private theorem monodromy_fixed_when_deck_translates_fixed {a : PuncturedBottle}
    {e : regularProjection ⁻¹' {a}} (w : EvenFrame) (γ : Path a a)
    (fixed : regularProjection_cover.monodromy (.mk γ) e = e) :
    let ew : regularProjection ⁻¹' {a} :=
      ⟨translateRegularCover w e.val, (congrFun (regular_translate_projection w) e.val).trans e.property⟩
    regularProjection_cover.monodromy (.mk γ) ew = ew := by
  intro ew
  let lifted := regularProjection_cover.liftPath γ e (γ.source.trans e.property.symm)
  let translated := (translateRegularCover w).comp lifted
  have projects : regularProjection ∘ translated = γ := by
    funext t
    exact (congrFun (regular_translate_projection w) (lifted t)).trans
      (congrFun (regularProjection_cover.liftPath_lifts γ e (γ.source.trans e.property.symm)) t)
  have start : translated 0 = ew.val := by
    change translateRegularCover w (lifted 0) = translateRegularCover w e.val
    rw [regularProjection_cover.liftPath_zero]
  have last : lifted 1 = e.val :=
    (regularProjection_cover.coe_monodromy_mk γ e).symm.trans
      (congrArg (fun z : regularProjection ⁻¹' {a} => z.val) fixed)
  apply Subtype.ext
  exact (regularProjection_cover.monodromy_eq_apply_one projects start).trans
    (congrArg (translateRegularCover w) last)

/-- Fixing the reference frame forces the monodromy of every sheet to be
the identity. The other sheets are its global signed-frame translates. -/
private theorem reference_frame_detects_full_monodromy (a : PuncturedBottle) (x : PositiveOctant)
    (inChart : a.val = Quot.mk BaseGlue (0,x)) (γ : Path a a) :
    let e : regularProjection ⁻¹' {a} :=
      ⟨⟨Quot.mk GluePoints ⟨originChart,x⟩, show Quot.mk BaseGlue (0,x) ∈ regularBase from
          inChart ▸ a.property⟩, Subtype.ext inChart.symm⟩
    regularProjection_cover.monodromy (.mk γ) e = e ↔
      regularProjection_cover.monodromy (.mk γ) = id := by
  intro e
  constructor
  · intro fixed
    funext z
    obtain ⟨w,hw⟩ := reference_fiber_translates a x inChart z
    let ew : regularProjection ⁻¹' {a} := ⟨translateRegularCover w e.val,
      (congrFun (regular_translate_projection w) e.val).trans e.property⟩
    have eq : ew = z := Subtype.ext (Subtype.ext hw)
    rw [← eq]
    exact monodromy_fixed_when_deck_translates_fixed w γ fixed
  · intro all
    exact congrFun all e

set_option backward.isDefEq.respectTransparency.types false in
private theorem range_of_cover_pi1_iff_monodromy_fixed
    {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}
    (cover : IsCoveringMap p) {x : X} (e : p ⁻¹' {x}) (γ : FundamentalGroup X x) :
    γ ∈ (mapOfEq ⟨p,cover.continuous⟩ e.property).range ↔
      cover.monodromy γ.asHom e = e := by
  constructor
  · rintro ⟨δ,rfl⟩
    apply cover.monodromy_eq_of_map_eq δ.asHom
    rw [FundamentalGroup.mapOfEq_apply]
    change _ = Path.Homotopic.Quotient.cast
      (Path.Homotopic.Quotient.cast (δ.asHom.map ⟨p,cover.continuous⟩) _ _) _ _
    rw [Path.Homotopic.Quotient.cast_cast]
    exact (Path.Homotopic.Quotient.cast_rfl_rfl _).symm
  · intro closed
    have val : e.val = (cover.monodromy γ.asHom e).val := congrArg Subtype.val closed.symm
    refine ⟨.of ((cover.liftPathQuotient γ.asHom e).cast rfl val),?_⟩
    rw [FundamentalGroup.mapOfEq_apply,Path.Homotopic.Quotient.map_cast,
      IsCoveringMap.map_liftPathQuotient]
    apply CategoryTheory.End.ext_iff.mpr
    change Path.Homotopic.Quotient.cast
      (Path.Homotopic.Quotient.cast (Path.Homotopic.Quotient.cast γ.asHom _ _) _ _) _ _ = γ.asHom
    rw [Path.Homotopic.Quotient.cast_cast,Path.Homotopic.Quotient.cast_cast]
    exact Path.Homotopic.Quotient.cast_rfl_rfl γ.asHom

/-- The based fundamental group of the punctured development projects onto
the kernel of the actual action of loops on all twenty-four frames. -/
theorem regular_frame_cover_realizes_holonomy_kernel (a : PuncturedBottle) (x : PositiveOctant)
    (inChart : a.val = Quot.mk BaseGlue (0,x)) :
    let e : regularProjection ⁻¹' {a} :=
      ⟨⟨Quot.mk GluePoints ⟨originChart,x⟩, show Quot.mk BaseGlue (0,x) ∈ regularBase from
          inChart ▸ a.property⟩, Subtype.ext inChart.symm⟩
    (mapOfEq ⟨regularProjection,regularProjection_cover.continuous⟩ e.property).range =
      (regularProjection_cover.monodromyPerm a).ker := by
  intro e
  ext γ
  rw [range_of_cover_pi1_iff_monodromy_fixed regularProjection_cover]
  have detected : regularProjection_cover.monodromy γ.asHom e = e ↔
      regularProjection_cover.monodromy γ.asHom = id := by
    rcases γ with ⟨γ⟩
    induction γ using Quotient.inductionOn with
    | _ γ => exact reference_frame_detects_full_monodromy a x inChart γ
  rw [detected,MonoidHom.mem_ker]
  constructor
  · intro comparison
    apply Equiv.ext
    intro s
    exact congrFun comparison s
  · intro comparison
    funext s
    exact DFunLike.congr_fun comparison s

end D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopment
