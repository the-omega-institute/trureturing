/- GID: D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SphericalVertexCaps
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Each lifted vertex cap is the quotient of its twelve spherical quarters. -/

import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.DevelopingTransport
import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalCompletedSurface
import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalCyclicLinks
import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopingHolonomy
import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalOctantGluing
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Quot
import Mathlib.Tactic
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Constructions
import Mathlib.Topology.Instances.AddCircle.Real

/-! Each lifted vertex cap is the quotient of its twelve spherical quarters. -/

namespace D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopment

open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.CellGluing
open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.DevelopingTransport

open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopingHolonomy (baseFollow base_link_frame base_link_order_two closed_frames_iff_even
  EvenFrame card_evenFrame)

open Set

private def edgeCornersAtFace (e : Edge) (face : Face) : Bool → Corner :=
  if face = lowerFace e then lowerCorners e else upperCorners e

private def otherLinkEndpoint (e : Edge) (f : Face) (center : Corner) : Corner :=
  let ends := edgeCornersAtFace e f
  if ends false = center then ends true else ends false

def orientedLinkCorner (v : Vertex) (i : Fin 6) : Corner → Corner :=
  let region := baseCorner (v,i)
  ![region.2,otherLinkEndpoint (linkEdges v (i+5)) region.1 region.2,
    otherLinkEndpoint (linkEdges v i) region.1 region.2]

private theorem oriented_link_corner_bijective : ∀ v i, Function.Bijective (orientedLinkCorner v i) := by
  unfold Function.Bijective Function.Injective Function.Surjective
  decide +kernel

noncomputable def orientedLinkCoordinates (v : Vertex) (i : Fin 6) : Equiv.Perm Corner :=
  Equiv.ofBijective (orientedLinkCorner v i) (oriented_link_corner_bijective v i)

theorem oriented_link_coordinate_center (v : Vertex) (i : Fin 6) :
    orientedLinkCoordinates v i 0 = (baseCorner (v,i)).2 := rfl

theorem link_boundary_endpoints :
    ∀ (v : Vertex) (i : Fin 6),
      let e := linkEdges v i
      let lower := orientedLinkCorner v i
      let upper := orientedLinkCorner v (i+1)
      ∃ b : Bool,
        (((baseCorner (v,i)).1 = lowerFace e ∧ (baseCorner (v,i+1)).1 = upperFace e) ∧
          lower 0 = lowerCorners e b ∧ lower 2 = lowerCorners e (!b) ∧
          upper 0 = upperCorners e b ∧ upper 1 = upperCorners e (!b)) ∨
        (((baseCorner (v,i)).1 = upperFace e ∧ (baseCorner (v,i+1)).1 = lowerFace e) ∧
          lower 0 = upperCorners e b ∧ lower 2 = upperCorners e (!b) ∧
          upper 0 = lowerCorners e b ∧ upper 1 = lowerCorners e (!b)) := by
  decide +kernel

private theorem actual_cyclic_chart_steps :
    ∀ (v : Vertex) (p : Equiv.Perm Corner) (t : Signs) (i : Fin 12),
      (linkChartAt v p t i).bind (runChart · (linkEdges v (linkSlotAt i))) =
        linkChartAt v p t (i+1) := by
  decide +kernel

private theorem two_remaining_link_coordinates (first second last : Corner)
    (a : first ≠ second) (b : first ≠ last) (c : second ≠ last) :
    ∀ i : Corner, i = first ∨ i = second ∨ i = last := by
  revert first second last
  decide +kernel

theorem chart_arc_coordinates (point : PositiveOctant) (p : Equiv.Perm Corner)
    (ends : Bool → Corner) (b : Bool) (s z : Corner) (distinct : 0 ≠ s ∧ 0 ≠ z ∧ s ≠ z)
    (near : p 0 = ends b) (across : p s = ends (!b)) (edge : point.val (p z) = 0)
    (center radius : ℝ) (centerEq : point.val (p 0) = center)
    (radiusEq : point.val (p s) = radius) :
    point.val = edgeAxis ends (if b then radius else center) (if b then center else radius) := by
  funext k
  obtain ⟨i,rfl⟩ := p.surjective k
  have diff (i j : Corner) (h : i ≠ j) : p i ≠ p j := fun eq => h (p.injective eq)
  have zOffCenter : p z ≠ p 0 := diff z 0 distinct.2.1.symm
  have zOffOther : p z ≠ p s := diff z s distinct.2.2.symm
  have centerOffOther : p 0 ≠ p s := diff 0 s distinct.1
  have otherOffCenter : p s ≠ p 0 := centerOffOther.symm
  rcases two_remaining_link_coordinates 0 s z distinct.1 distinct.2.1 distinct.2.2 i with
    rfl | rfl | rfl
  · cases b <;> simp_all [edgeAxis]
  · cases b <;> simp_all [edgeAxis]
  · cases b <;> simp_all [edgeAxis]

theorem chart_boundary_centers_eq (x y : PositiveOctant) (p q : Equiv.Perm Corner)
    (offX : x.val (p 1) = 0) (offY : y.val (q 2) = 0)
    (radial : x.val (p 2) = y.val (q 1)) : x.val (p 0) = y.val (q 0) := by
  have normX := (Equiv.sum_comp p (fun i => x.val i ^ 2)).trans x.property.1
  have normY := (Equiv.sum_comp q (fun i => y.val i ^ 2)).trans y.property.1
  rw [Fin.sum_univ_three,offX,radial] at normX
  rw [Fin.sum_univ_three,offY] at normY
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith : (x.val (p 0))^2 = (y.val (q 0))^2)).elim id
    (fun neg => by linarith [x.property.2 (p 0), y.property.2 (q 0)])

theorem linkSlotAt_succ : ∀ i : Fin 12, linkSlotAt (i+1) = linkSlotAt i + 1 := by
  decide +kernel

theorem rooted_chart_face (v : Vertex) (w : ActualLinkClass v) (i : Fin 12)
    (a : ReachableChart) (indexed : linkChartAt v w.val.val.1 w.val.val.2 i = some a.val) :
    a.val.1 = (baseCorner (v,linkSlotAt i)).1 := by
  have base := base_sector_follows_actual_link v w.val.val.1 w.val.val.2 i
  rw [indexed] at base
  exact Option.some.inj base

private theorem lower_step_arc_glues (e : Edge) (a b : ReachableChart)
    (lower : a.val.1 = lowerFace e) (step : runChart a.val e = some b.val)
    (x y : PositiveOctant) (start finish : ℝ)
    (hx : x.val = edgeAxis (lowerCorners e) start finish)
    (hy : y.val = edgeAxis (upperCorners e) start finish) :
    Quot.mk GluePoints ⟨a,x⟩ = Quot.mk GluePoints ⟨b,y⟩ := by
  let w : FrameAt (chartParity (lowerFace e)) :=
    ⟨a.val.2,a.property.trans (congrArg chartParity lower)⟩
  have ha : a = chartAt (lowerFace e) w := Subtype.ext (Prod.ext lower rfl)
  have hb : b = chartAt (upperFace e) (advance e w) := by
    rw [ha,run_chart_lower] at step
    exact Subtype.ext (Option.some.inj step).symm
  rw [ha,hb]
  exact glue_along_edge e w x y start finish hx hy

private theorem upper_step_arc_glues (e : Edge) (a b : ReachableChart)
    (upper : a.val.1 = upperFace e) (step : runChart a.val e = some b.val)
    (x y : PositiveOctant) (start finish : ℝ)
    (hx : x.val = edgeAxis (upperCorners e) start finish)
    (hy : y.val = edgeAxis (lowerCorners e) start finish) :
    Quot.mk GluePoints ⟨a,x⟩ = Quot.mk GluePoints ⟨b,y⟩ := by
  let w : FrameAt (chartParity (upperFace e)) :=
    ⟨a.val.2,a.property.trans (congrArg chartParity upper)⟩
  have ha : a = chartAt (upperFace e) w := Subtype.ext (Prod.ext upper rfl)
  have hb : b = chartAt (lowerFace e) (retreat e w) := by
    rw [ha,run_chart_upper] at step
    exact Subtype.ext (Option.some.inj step).symm
  rw [ha,hb]
  have glued := (glue_along_edge e (retreat e w) y x start finish hy hx).symm
  change Quot.mk GluePoints ⟨chartAt (upperFace e) (advance e (retreat e w)),x⟩ =
    Quot.mk GluePoints ⟨chartAt (lowerFace e) (retreat e w),y⟩ at glued
  rwa [advance_retreat] at glued

/-- The outgoing arc of a lifted sector and the incoming arc of its successor
are identified point for point at equal radius in the genuine quotient. -/
private theorem cyclic_sector_arc_glues (v : Vertex) (w : ActualLinkClass v) (i : Fin 12)
    (a b : ReachableChart)
    (current : linkChartAt v w.val.val.1 w.val.val.2 i = some a.val)
    (successor : linkChartAt v w.val.val.1 w.val.val.2 (i+1) = some b.val)
    (x y : PositiveOctant)
    (offX : x.val (orientedLinkCoordinates v (linkSlotAt i) 1) = 0)
    (offY : y.val (orientedLinkCoordinates v (linkSlotAt i + 1) 2) = 0)
    (sameRadius : x.val (orientedLinkCoordinates v (linkSlotAt i) 2) =
      y.val (orientedLinkCoordinates v (linkSlotAt i + 1) 1)) :
    Quot.mk GluePoints ⟨a,x⟩ = Quot.mk GluePoints ⟨b,y⟩ := by
  let slot := linkSlotAt i
  let e := linkEdges v slot
  let p := orientedLinkCoordinates v slot
  let q := orientedLinkCoordinates v (slot+1)
  let c := x.val (p 0)
  let r := x.val (p 2)
  have centerEq : y.val (q 0) = c := (chart_boundary_centers_eq x y p q offX offY sameRadius).symm
  have step := actual_cyclic_chart_steps v w.val.val.1 w.val.val.2 i
  rw [current, successor] at step
  change runChart a.val e = some b.val at step
  have face := rooted_chart_face v w i a current
  obtain ⟨side,direct | reverse⟩ := link_boundary_endpoints v slot
  · have hx := chart_arc_coordinates x p (lowerCorners e) side 2 1
      (by decide) direct.2.1 direct.2.2.1 offX c r rfl rfl
    have hy := chart_arc_coordinates y q (upperCorners e) side 1 2
      (by decide) direct.2.2.2.1 direct.2.2.2.2 offY c r centerEq sameRadius.symm
    exact lower_step_arc_glues e a b (face.trans direct.1.1) step x y _ _ hx hy
  · have hx := chart_arc_coordinates x p (upperCorners e) side 2 1
      (by decide) reverse.2.1 reverse.2.2.1 offX c r rfl rfl
    have hy := chart_arc_coordinates y q (lowerCorners e) side 1 2
      (by decide) reverse.2.2.2.1 reverse.2.2.2.2 offY c r centerEq sameRadius.symm
    exact upper_step_arc_glues e a b (face.trans reverse.1.1) step x y _ _ hx hy

theorem local_radius_eq_chart_sum (p : Equiv.Perm Corner) (corner : Corner)
    (place : p 0 = corner) (point : PositiveOctant) :
    localTransverseRadius corner point = point.val (p 1) + point.val (p 2) := by
  unfold localTransverseRadius
  rw [← Equiv.sum_comp p]
  have off (i : Corner) : (p i = corner) ↔ i = 0 := by rw [← place,p.apply_eq_iff_eq]
  simp only [off, Fin.sum_univ_three]
  norm_num

abbrev HalfQuarterDisk :=
  {uv : QuarterDisk // uv.val.1 + uv.val.2 < (1/2 : ℝ)}

abbrev SmallCornerCap (corner : Corner) :=
  {x : CapAt corner // localTransverseRadius corner x.val < (1/2 : ℝ)}

private theorem cap_quarter_sum (corner : Corner) (p : Equiv.Perm Corner) (place : p 0 = corner)
    (u : CapAt corner) :
    localTransverseRadius corner u.val =
      (arbitrary_corner_chart corner p place u).val.1 +
        (arbitrary_corner_chart corner p place u).val.2 :=
  local_radius_eq_chart_sum p corner place u.val

/-- Each actual spherical chart meeting a small axis cap contributes a quarter
disk. The radius is the sum of the two transverse coordinates. -/
noncomputable def small_corner_cap_quarter (corner : Corner) (p : Equiv.Perm Corner)
    (place : p 0 = corner) : SmallCornerCap corner ≃ₜ HalfQuarterDisk where
  toFun point := ⟨arbitrary_corner_chart corner p place point.val, by
    rw [← cap_quarter_sum]
    exact point.property⟩
  invFun uv := ⟨(arbitrary_corner_chart corner p place).symm uv.val, by
    rw [cap_quarter_sum corner p place,Homeomorph.apply_symm_apply]
    exact uv.property⟩
  left_inv point := Subtype.ext ((arbitrary_corner_chart corner p place).symm_apply_apply point.val)
  right_inv uv := Subtype.ext ((arbitrary_corner_chart corner p place).apply_symm_apply uv.val)
  continuous_toFun := Continuous.subtype_mk
    ((arbitrary_corner_chart corner p place).continuous.comp continuous_subtype_val) _
  continuous_invFun := Continuous.subtype_mk
    ((arbitrary_corner_chart corner p place).symm.continuous.comp continuous_subtype_val) _

noncomputable def chosenRootChart (v : Vertex) (w : ActualLinkClass v) (i : Fin 12) :
    ReachableChart :=
  Classical.choose (root_link_chart_exists v w i)

theorem chosen_root_chart_index (v : Vertex) (w : ActualLinkClass v) (i : Fin 12) :
    linkChartAt v w.val.val.1 w.val.val.2 i = some (chosenRootChart v w i).val :=
  (Classical.choose_spec (root_link_chart_exists v w i)).1

private theorem chosen_root_chart_center (v : Vertex) (w : ActualLinkClass v) (i : Fin 12) :
    completedCorner (chosenRootChart v w i) (linkCornerAt v i) =
      completedCorner (representativeChart v w) (rootCorner v) :=
  (Classical.choose_spec (root_link_chart_exists v w i)).2

theorem chosen_chart_coordinates (axis : Corner) (sign : Bool)
    (w : AxisRepresentatives axis sign) (i : Fin 12) :
    chartAxisCorner axis (chosenRootChart w.1 w.2.val i) = linkCornerAt w.1 i ∧
      (chosenRootChart w.1 w.2.val i).val.2.2 (linkCornerAt w.1 i) = sign := by
  let chart := chosenRootChart w.1 w.2.val i
  let corner := linkCornerAt w.1 i
  have root := chosen_root_chart_center w.1 w.2.val i
  have image : inSphere chart (cornerUnit corner) = signedUnit axis sign :=
    (congrArg completedDevelopment root).trans (axisRepresentativePoint axis sign w).property
  obtain ⟨eq, signEq⟩ := axis_preimage_is_chart_corner chart (cornerUnit corner) axis sign image
  have index := cornerUnit_injective eq
  refine ⟨index.symm, ?_⟩
  change chart.val.2.2 corner = sign
  rw [index]
  exact signEq

noncomputable def chosenQuarterPoint (v : Vertex) (i : Fin 12) (q : HalfQuarterDisk) :
    SmallCornerCap (linkCornerAt v i) :=
  (small_corner_cap_quarter (linkCornerAt v i) (orientedLinkCoordinates v (linkSlotAt i))
    (oriented_link_coordinate_center v (linkSlotAt i))).symm q

noncomputable def mapLiftedQuarter (axis : Corner) (sign : Bool)
    (w : AxisRepresentatives axis sign) (i : Fin 12) (q : HalfQuarterDisk) :
    capComponent axis sign (axisRepresentativePoint axis sign w).val := by
  let chart := chosenRootChart w.1 w.2.val i
  let point := chosenQuarterPoint w.1 i q
  let corner := linkCornerAt w.1 i
  obtain ⟨index, signEq⟩ := chosen_chart_coordinates axis sign w i
  have inside : inSphere chart point.val.val ∈ sphereAxisCap axis sign := by
    apply (octant_preimage_of_signed_axis_cap chart point.val.val axis sign).mpr
    change chart.val.2.2 (chartAxisCorner axis chart) = sign ∧
      0 < point.val.val.val (chartAxisCorner axis chart) ∧
      localTransverseRadius (chartAxisCorner axis chart) point.val.val < 1/2
    have centerIndex : chartAxisCorner axis chart = corner := index
    rw [centerIndex]
    exact ⟨signEq, point.val.property, point.property⟩
  refine ⟨Quot.mk GluePoints ⟨chart,point.val.val⟩, ?_⟩
  classical
  change chartCapCenter axis sign ⟨chart,point.val.val⟩ = some (axisRepresentativePoint axis sign w).val
  unfold chartCapCenter
  rw [ite_eq_left inside]
  apply congrArg some
  rw [show chartAxisCorner axis chart = corner from index]
  exact chosen_root_chart_center w.1 w.2.val i

private theorem continuous_mapLiftedQuarter (axis : Corner) (sign : Bool)
    (w : AxisRepresentatives axis sign) (i : Fin 12) :
    Continuous (mapLiftedQuarter axis sign w i) := by
  apply Continuous.subtype_mk
  let chart := chosenRootChart w.1 w.2.val i
  have inside : Continuous (fun uv : HalfQuarterDisk => (chosenQuarterPoint w.1 i uv).val.val) :=
    (continuous_subtype_val.comp continuous_subtype_val).comp
      (small_corner_cap_quarter (linkCornerAt w.1 i) (orientedLinkCoordinates w.1 (linkSlotAt i))
        (oriented_link_coordinate_center w.1 (linkSlotAt i))).symm.continuous
  exact continuous_quot_mk.comp ((continuous_sigmaMk (i := chart)).comp inside)

abbrev liftedQuarterMapSource := Σ _ : Fin 12, HalfQuarterDisk

/-- The twelve quarter disks cover the full open cap around each lifted
axis point in the actual completed space. -/
theorem lifted_quarters_cover_cap (axis : Corner) (sign : Bool) (w : AxisRepresentatives axis sign) :
    Function.Surjective (fun point : liftedQuarterMapSource =>
      mapLiftedQuarter axis sign w point.1 point.2) := by
  rintro ⟨point,property⟩
  induction point using Quot.inductionOn with
  | h a =>
    have member : Quot.mk GluePoints a ∈
        capComponent axis sign (axisRepresentativePoint axis sign w).val := property
    obtain ⟨inside, _center⟩ := cap_chart_has_center axis sign w a member
    obtain ⟨i, ⟨chart, corner⟩, _uniqueness⟩ := cap_component_chart_position axis sign w a member
    have chosen := chosen_root_chart_index w.1 w.2.val i
    have chartEq : chosenRootChart w.1 w.2.val i = a.1 :=
      Subtype.ext (Option.some.inj (chosen.symm.trans chart))
    have cap := (octant_preimage_of_signed_axis_cap a.1 a.2 axis sign).mp inside
    have capBoth := cap.2
    change 0 < a.2.val (chartAxisCorner axis a.1) ∧
      localTransverseRadius (chartAxisCorner axis a.1) a.2 < 1/2 at capBoth
    have positive : 0 < a.2.val (linkCornerAt w.1 i) := by rw [corner]; exact capBoth.1
    have radius : localTransverseRadius (linkCornerAt w.1 i) a.2 < 1/2 := by rw [corner]; exact capBoth.2
    let localPoint : SmallCornerCap (linkCornerAt w.1 i) := ⟨⟨a.2,positive⟩,radius⟩
    let coords := small_corner_cap_quarter (linkCornerAt w.1 i)
      (orientedLinkCoordinates w.1 (linkSlotAt i)) (oriented_link_coordinate_center w.1 (linkSlotAt i))
    refine ⟨⟨i,coords localPoint⟩, Subtype.ext ?_⟩
    change Quot.mk GluePoints ⟨chosenRootChart w.1 w.2.val i, (coords.symm (coords localPoint)).val.val⟩ =
      Quot.mk GluePoints a
    rw [Homeomorph.symm_apply_apply,chartEq]

theorem chosenQuarterPoint_coordinates (v : Vertex) (i : Fin 12) (q : HalfQuarterDisk) :
    let p := orientedLinkCoordinates v (linkSlotAt i)
    let x := (chosenQuarterPoint v i q).val.val
    x.val (p 1) = q.val.val.1 ∧ x.val (p 2) = q.val.val.2 := by
  let p := orientedLinkCoordinates v (linkSlotAt i)
  let corner := linkCornerAt v i
  let center := oriented_link_coordinate_center v (linkSlotAt i)
  let h := small_corner_cap_quarter corner p center
  let x := h.symm q
  have invariant := h.apply_symm_apply q
  change h x = q at invariant
  have display := congrArg (fun d : HalfQuarterDisk => d.val.val) invariant
  change (arbitrary_corner_chart corner p center x.val).val = q.val.val at display
  obtain ⟨first,second⟩ := arbitrary_corner_chart_coordinates corner p center x.val
  exact ⟨first.symm.trans (congrArg Prod.fst display), second.symm.trans (congrArg Prod.snd display)⟩

inductive LiftedQuarterGlue : liftedQuarterMapSource → liftedQuarterMapSource → Prop
  | consecutive (i : Fin 12) (before after : HalfQuarterDisk)
      (outgoing : before.val.val.1 = 0) (incoming : after.val.val.2 = 0)
      (radius : before.val.val.2 = after.val.val.1) :
      LiftedQuarterGlue ⟨i,before⟩ ⟨i+1,after⟩

private theorem quarter_map_respects_glue (axis : Corner) (sign : Bool) (w : AxisRepresentatives axis sign)
    (a b : liftedQuarterMapSource) (glued : LiftedQuarterGlue a b) :
    mapLiftedQuarter axis sign w a.1 a.2 = mapLiftedQuarter axis sign w b.1 b.2 := by
  cases glued with
  | consecutive i before after outgoing incoming radius =>
    obtain ⟨first,second⟩ := chosenQuarterPoint_coordinates w.1 i before
    obtain ⟨third,fourth⟩ := chosenQuarterPoint_coordinates w.1 (i+1) after
    rw [linkSlotAt_succ] at third fourth
    apply Subtype.ext
    exact cyclic_sector_arc_glues w.1 w.2.val i _ _
      (chosen_root_chart_index w.1 w.2.val i)
      (chosen_root_chart_index w.1 w.2.val (i+1)) _ _
      (first.trans outgoing) (fourth.trans incoming) (second.trans (radius.trans third.symm))

/-- The geometric cap map descends through precisely the indicated outgoing
and incoming sector arcs at the same transverse radius. -/
private noncomputable def quarter_link_to_cap (axis : Corner) (sign : Bool)
    (w : AxisRepresentatives axis sign) : Quot LiftedQuarterGlue →
      capComponent axis sign (axisRepresentativePoint axis sign w).val :=
  Quot.lift (fun z : liftedQuarterMapSource => mapLiftedQuarter axis sign w z.1 z.2)
    (quarter_map_respects_glue axis sign w)

private theorem continuous_quarter_link_to_cap (axis : Corner) (sign : Bool) (w : AxisRepresentatives axis sign) :
    Continuous (quarter_link_to_cap axis sign w) := by
  apply continuous_quot_lift
  apply continuous_sigma
  exact continuous_mapLiftedQuarter axis sign w

private theorem quarter_link_to_cap_surjective (axis : Corner) (sign : Bool) (w : AxisRepresentatives axis sign) :
    Function.Surjective (quarter_link_to_cap axis sign w) := by
  intro point
  obtain ⟨preimage, exactPoint⟩ := lifted_quarters_cover_cap axis sign w point
  exact ⟨Quot.mk LiftedQuarterGlue preimage, exactPoint⟩

private theorem each_lifted_quarter_is_injective (axis : Corner) (sign : Bool)
    (w : AxisRepresentatives axis sign) (i : Fin 12) :
    Function.Injective (mapLiftedQuarter axis sign w i) := by
  intro left right eq
  let chart := chosenRootChart w.1 w.2.val i
  let x := (chosenQuarterPoint w.1 i left).val.val
  let y := (chosenQuarterPoint w.1 i right).val.val
  have image := congrArg (fun pt : capComponent axis sign (axisRepresentativePoint axis sign w).val =>
    completedDevelopment pt.val) eq
  change inSphere chart x = inSphere chart y at image
  have underlying := chart_coordinate_injective chart image
  obtain ⟨u,v⟩ := chosenQuarterPoint_coordinates w.1 i left
  obtain ⟨u',v'⟩ := chosenQuarterPoint_coordinates w.1 i right
  change x.val _ = left.val.val.1 at u
  change x.val _ = left.val.val.2 at v
  rw [underlying] at u v
  exact Subtype.ext (Subtype.ext
    (Prod.ext (u.symm.trans u') (v.symm.trans v')))

/-- In the interior of a lifted sector its chart index and both transverse
coordinates are determined by the point of the completed quotient. -/
theorem lifted_quarter_interior_identifies_sector (axis : Corner) (sign : Bool)
    (w : AxisRepresentatives axis sign) (i j : Fin 12) (x y : HalfQuarterDisk)
    (interior : 0 < x.val.val.1 ∧ 0 < x.val.val.2)
    (equal : mapLiftedQuarter axis sign w i x = mapLiftedQuarter axis sign w j y) :
    i = j ∧ x = y := by
  let a := chosenRootChart w.1 w.2.val i
  let b := chosenRootChart w.1 w.2.val j
  let left := chosenQuarterPoint w.1 i x
  let right := chosenQuarterPoint w.1 j y
  let p := orientedLinkCoordinates w.1 (linkSlotAt i)
  have full : ChartInterior (⟨a,left.val.val⟩ : ChartPoint) := by
    intro k
    obtain ⟨l,rfl⟩ := p.surjective k
    have first := (chosenQuarterPoint_coordinates w.1 i x).1
    have second := (chosenQuarterPoint_coordinates w.1 i x).2
    fin_cases l
    · have center : p 0 = linkCornerAt w.1 i :=
        oriented_link_coordinate_center w.1 (linkSlotAt i)
      change left.val.val.val (p 0) ≠ 0
      rw [center]
      exact left.val.property.ne'
    · exact (first.trans_ne interior.1.ne')
    · exact (second.trans_ne interior.2.ne')
  have same := congrArg Subtype.val equal
  have chartPoint := interior_chart_point_injective
    (⟨a,left.val.val⟩ : ChartPoint) (⟨b,right.val.val⟩ : ChartPoint) full same
  have sameChart := congrArg (fun p : ChartPoint => p.1.val) chartPoint
  have indexes : i = j := root_link_has_unique_chart w.1 w.2.val i j
    ((chosen_root_chart_index w.1 w.2.val i).trans
      ((congrArg some sameChart).trans (chosen_root_chart_index w.1 w.2.val j).symm))
  subst j
  exact ⟨rfl,each_lifted_quarter_is_injective axis sign w i equal⟩

def swapQuarter (q : HalfQuarterDisk) : HalfQuarterDisk :=
  ⟨⟨(q.val.val.2,q.val.val.1),q.val.property.2.1,q.val.property.1,
      by simpa only [add_comm] using q.val.property.2.2⟩,
    by simpa only [add_comm] using q.property⟩

theorem swapQuarter_involutive : Function.Involutive swapQuarter := by
  intro x
  exact Subtype.ext (Subtype.ext (Prod.ext rfl rfl))

private theorem chosenQuarterPoint_boundary (v : Vertex) (i : Fin 12) (q : HalfQuarterDisk)
    (outgoing : q.val.val.1 = 0) (positive : 0 < q.val.val.2) :
    OpenSide (chosenQuarterPoint v i q).val.val
      (orientedLinkCoordinates v (linkSlotAt i) 1) := by
  let p := orientedLinkCoordinates v (linkSlotAt i)
  let point := chosenQuarterPoint v i q
  have ⟨first,second⟩ := chosenQuarterPoint_coordinates v i q
  refine ⟨first.trans outgoing, ?_⟩
  intro k other
  obtain ⟨l,rfl⟩ := p.surjective k
  fin_cases l
  · have center : p 0 = linkCornerAt v i := oriented_link_coordinate_center v (linkSlotAt i)
    change point.val.val.val (p 0) ≠ 0
    rw [center]
    exact point.val.property.ne'
  · exact (other rfl).elim
  · exact second.trans_ne positive.ne'

private theorem chosenQuarterPoint_incoming (v : Vertex) (i : Fin 12) (q : HalfQuarterDisk)
    (incoming : q.val.val.2 = 0) (positive : 0 < q.val.val.1) :
    OpenSide (chosenQuarterPoint v i q).val.val
      (orientedLinkCoordinates v (linkSlotAt i) 2) := by
  let p := orientedLinkCoordinates v (linkSlotAt i)
  let point := chosenQuarterPoint v i q
  have ⟨first,second⟩ := chosenQuarterPoint_coordinates v i q
  refine ⟨second.trans incoming, ?_⟩
  intro k other
  obtain ⟨l,rfl⟩ := p.surjective k
  fin_cases l
  · have center : p 0 = linkCornerAt v i := oriented_link_coordinate_center v (linkSlotAt i)
    change point.val.val.val (p 0) ≠ 0
    rw [center]
    exact point.val.property.ne'
  · exact first.trans_ne positive.ne'
  · exact (other rfl).elim

theorem chosenQuarter_successor_glues (axis : Corner) (sign : Bool)
    (w : AxisRepresentatives axis sign) (i : Fin 12) (q : HalfQuarterDisk) (outgoing : q.val.val.1 = 0) :
    mapLiftedQuarter axis sign w i q = mapLiftedQuarter axis sign w (i+1) (swapQuarter q) :=
  quarter_map_respects_glue axis sign w ⟨i,q⟩ ⟨i+1,swapQuarter q⟩
    (.consecutive i q (swapQuarter q) outgoing outgoing rfl)

private theorem known_pair_of_lower_open_side_points (a b : ChartPoint) (i : Corner)
    (lower : chartParity a.1.val.1 = false) (inside : OpenSide a.2 i)
    (distinct : b ≠ a) (same : Quot.mk GluePoints b = Quot.mk GluePoints a)
    (point : ChartPoint) :
    Quot.mk GluePoints point = Quot.mk GluePoints a ↔ point = a ∨ point = b := by
  obtain ⟨neighbor,_different,_step,classified⟩ := open_side_class_two_points a i lower inside
  obtain rfl := ((classified b).mp same).resolve_left distinct
  exact classified point

private theorem adjacent_root_charts_opposite_phase (v : Vertex) (w : ActualLinkClass v)
    (i : Fin 12) :
    chartParity (chosenRootChart v w i).val.1 =
      !chartParity (chosenRootChart v w (i+1)).val.1 := by
  have first := rooted_chart_face v w i _ (chosen_root_chart_index v w i)
  have second := rooted_chart_face v w (i+1) _ (chosen_root_chart_index v w (i+1))
  rw [linkSlotAt_succ] at second
  obtain ⟨endpoint,forward | backward⟩ := link_boundary_endpoints v (linkSlotAt i)
  · rw [first,second,forward.1.1,forward.1.2,lower_phase,upper_phase]
    rfl
  · rw [first,second,backward.1.1,backward.1.2,upper_phase,lower_phase]
    rfl

/-- A point on the outgoing open side of a lifted quarter disk has exactly
the two model representatives coming from that side and the next side. -/
theorem outgoing_quarter_classes (axis : Corner) (sign : Bool)
    (w : AxisRepresentatives axis sign) (i j : Fin 12) (x y : HalfQuarterDisk)
    (atSide : x.val.val.1 = 0) (positive : 0 < x.val.val.2)
    (equal : mapLiftedQuarter axis sign w j y = mapLiftedQuarter axis sign w i x) :
    (j = i ∧ y = x) ∨ (j = i+1 ∧ y = swapQuarter x) := by
  let first : ChartPoint := ⟨chosenRootChart w.1 w.2.val i,(chosenQuarterPoint w.1 i x).val.val⟩
  let second : ChartPoint := ⟨chosenRootChart w.1 w.2.val (i+1),
    (chosenQuarterPoint w.1 (i+1) (swapQuarter x)).val.val⟩
  let point : ChartPoint := ⟨chosenRootChart w.1 w.2.val j,(chosenQuarterPoint w.1 j y).val.val⟩
  have phase : chartParity first.1.val.1 = !chartParity second.1.val.1 :=
    adjacent_root_charts_opposite_phase w.1 w.2.val i
  have distinct : second ≠ first := by
    intro eq
    have same := congrArg (fun p : ChartPoint => chartParity p.1.val.1) eq
    rw [phase] at same
    exact Bool.not_ne_self _ same.symm
  have adjacent := chosenQuarter_successor_glues axis sign w i x atSide
  have same : Quot.mk GluePoints second = Quot.mk GluePoints first :=
    congrArg Subtype.val adjacent.symm
  have located : Quot.mk GluePoints point = Quot.mk GluePoints first :=
    congrArg Subtype.val equal
  have classified : point = first ∨ point = second := by
    cases phaseFirst : chartParity first.1.val.1
    · exact (known_pair_of_lower_open_side_points first second _ phaseFirst
        (chosenQuarterPoint_boundary w.1 i x atSide positive) distinct same point).mp located
    · have phaseSecond : chartParity second.1.val.1 = false := by
        cases h : chartParity second.1.val.1
        · rfl
        · simp [phaseFirst,h] at phase
      have adjacentPoint := (known_pair_of_lower_open_side_points second first _ phaseSecond
        (chosenQuarterPoint_incoming w.1 (i+1) (swapQuarter x) atSide positive)
        (Ne.symm distinct) same.symm point).mp (located.trans same.symm)
      exact adjacentPoint.symm
  rcases classified with eq | eq
  · have raw := congrArg (fun p : ChartPoint => p.1.val) eq
    have chartEq : j = i := root_link_has_unique_chart w.1 w.2.val j i
      ((chosen_root_chart_index w.1 w.2.val j).trans
        ((congrArg some raw).trans (chosen_root_chart_index w.1 w.2.val i).symm))
    subst j
    exact Or.inl ⟨rfl,each_lifted_quarter_is_injective axis sign w i equal⟩
  · have raw := congrArg (fun p : ChartPoint => p.1.val) eq
    have chartEq : j = i+1 := root_link_has_unique_chart w.1 w.2.val j (i+1)
      ((chosen_root_chart_index w.1 w.2.val j).trans
        ((congrArg some raw).trans (chosen_root_chart_index w.1 w.2.val (i+1)).symm))
    subst j
    exact Or.inr ⟨rfl,each_lifted_quarter_is_injective axis sign w (i+1) (equal.trans adjacent)⟩

def quarterApex : HalfQuarterDisk :=
  ⟨⟨(0,0),by norm_num⟩,by norm_num⟩

theorem quarterApex_iff (q : HalfQuarterDisk) :
    q = quarterApex ↔ q.val.val.1 = 0 ∧ q.val.val.2 = 0 := by
  constructor
  · rintro rfl
    exact ⟨rfl,rfl⟩
  · rintro ⟨u,v⟩
    exact Subtype.ext (Subtype.ext (Prod.ext u v))

theorem two_zero_transverse_coordinates (x : PositiveOctant) (p : Equiv.Perm Corner)
    (u : x.val (p 1) = 0) (v : x.val (p 2) = 0) :
    x = cornerUnit (p 0) := by
  have norm := (Equiv.sum_comp p (fun k => x.val k ^ 2)).trans x.property.1
  rw [Fin.sum_univ_three,u,v] at norm
  have square : x.val (p 0)^2 = (1 : ℝ)^2 := by linarith
  have center : x.val (p 0) = 1 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp square with result | result
    · exact result
    · linarith [x.property.2 (p 0)]
  apply Subtype.ext
  funext k
  obtain ⟨i, rfl⟩ := p.surjective k
  simp only [chart_corner_coordinate, p.apply_eq_iff_eq]
  fin_cases i
  · simpa using center
  · simpa using u
  · simpa using v

private theorem chosen_quarter_apex_is_corner (v : Vertex) (i : Fin 12) :
    (chosenQuarterPoint v i quarterApex).val.val = cornerUnit (linkCornerAt v i) := by
  have uv := chosenQuarterPoint_coordinates v i quarterApex
  have corner := two_zero_transverse_coordinates _ (orientedLinkCoordinates v (linkSlotAt i)) uv.1 uv.2
  rwa [oriented_link_coordinate_center] at corner

theorem quarter_apex_maps_to_center (axis : Corner) (sign : Bool)
    (w : AxisRepresentatives axis sign) (i : Fin 12) :
    (mapLiftedQuarter axis sign w i quarterApex).val = (axisRepresentativePoint axis sign w).val := by
  change Quot.mk GluePoints
      ⟨chosenRootChart w.1 w.2.val i,(chosenQuarterPoint w.1 i quarterApex).val.val⟩ = _
  rw [chosen_quarter_apex_is_corner]
  exact chosen_root_chart_center w.1 w.2.val i

private theorem quarter_mapping_to_center_is_apex (axis : Corner) (sign : Bool)
    (w : AxisRepresentatives axis sign) (i : Fin 12) (q : HalfQuarterDisk)
    (atCenter : (mapLiftedQuarter axis sign w i q).val = (axisRepresentativePoint axis sign w).val) :
    q = quarterApex := by
  let chart := chosenRootChart w.1 w.2.val i
  let p := orientedLinkCoordinates w.1 (linkSlotAt i)
  let corner := linkCornerAt w.1 i
  let point := (chosenQuarterPoint w.1 i q).val.val
  have image : inSphere chart point = signedUnit axis sign :=
    (congrArg completedDevelopment atCenter).trans (axisRepresentativePoint axis sign w).property
  have coordinate := (axis_preimage_is_chart_corner chart point axis sign image).1
  change point = cornerUnit (chartAxisCorner axis chart) at coordinate
  rw [(chosen_chart_coordinates axis sign w i).1] at coordinate
  obtain ⟨u,v⟩ := chosenQuarterPoint_coordinates w.1 i q
  have geometry : p 0 = corner := oriented_link_coordinate_center w.1 (linkSlotAt i)
  change point.val (p 1) = q.val.val.1 at u
  change point.val (p 2) = q.val.val.2 at v
  change p 0 = linkCornerAt w.1 i at geometry
  rw [coordinate, ← geometry] at u v
  simp [chart_corner_coordinate, p.apply_eq_iff_eq] at u v
  exact (quarterApex_iff q).2 ⟨u.symm,v.symm⟩

theorem all_cap_apexes_identified (i : Fin 12) :
    Quot.mk LiftedQuarterGlue ⟨i,quarterApex⟩ =
      Quot.mk LiftedQuarterGlue ⟨0,quarterApex⟩ := by
  have sequence : ∀ n : ℕ,
      Quot.mk LiftedQuarterGlue ⟨Fin.ofNat 12 n,quarterApex⟩ =
        Quot.mk LiftedQuarterGlue ⟨0,quarterApex⟩ := by
    intro n
    induction n with
    | zero => rfl
    | succ n previous =>
      have next : Fin.ofNat 12 (n+1) = Fin.ofNat 12 n + 1 := by
        apply Fin.ext
        change (n+1) % 12 = ((n%12)+1) % 12
        exact Nat.add_mod n 1 12
      rw [next]
      exact (Quot.sound (LiftedQuarterGlue.consecutive (Fin.ofNat 12 n) quarterApex quarterApex
        rfl rfl rfl)).symm.trans previous
  simpa using sequence i.val

theorem cap_prev_succ : ∀ i : Fin 12, i + 11 + 1 = i := by decide +kernel

/-- Equality in an actual lifted cap is exactly equality in the twelve-sector
quotient, with the neighboring arcs and the common apex identified. -/
private theorem quarter_link_to_cap_injective (axis : Corner) (sign : Bool) (w : AxisRepresentatives axis sign) :
    Function.Injective (quarter_link_to_cap axis sign w) := by
  intro a b equal
  induction a using Quot.inductionOn with
  | h source =>
    induction b using Quot.inductionOn with
    | h dest =>
      obtain ⟨i,x⟩ := source
      obtain ⟨j,y⟩ := dest
      change mapLiftedQuarter axis sign w i x = mapLiftedQuarter axis sign w j y at equal
      by_cases u : x.val.val.1 = 0
      · by_cases v : x.val.val.2 = 0
        · have origin := (quarterApex_iff x).2 ⟨u,v⟩
          subst x
          have mapped := congrArg Subtype.val equal.symm
          have atCenter := mapped.trans (quarter_apex_maps_to_center axis sign w i)
          have other := quarter_mapping_to_center_is_apex axis sign w j y atCenter
          subst y
          exact (all_cap_apexes_identified i).trans (all_cap_apexes_identified j).symm
        · have vr : 0 < x.val.val.2 := lt_of_le_of_ne x.val.property.2.1 (fun eq => v eq.symm)
          obtain ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ :=
            outgoing_quarter_classes axis sign w i j x y u vr equal.symm
          · rfl
          · exact Quot.sound (LiftedQuarterGlue.consecutive i x (swapQuarter x) u u rfl)
      · have ur : 0 < x.val.val.1 := lt_of_le_of_ne x.val.property.1 (fun eq => u eq.symm)
        by_cases v : x.val.val.2 = 0
        · let prior : Fin 12 := i+11
          have next : prior+1 = i := cap_prev_succ i
          have adjacent := chosenQuarter_successor_glues axis sign w prior (swapQuarter x) v
          rw [next,swapQuarter_involutive x] at adjacent
          have glued : Quot.mk LiftedQuarterGlue ⟨prior,swapQuarter x⟩ =
              Quot.mk LiftedQuarterGlue ⟨i,x⟩ := by
            have h := Quot.sound (LiftedQuarterGlue.consecutive prior (swapQuarter x)
              (swapQuarter (swapQuarter x)) v v rfl)
            rwa [next,swapQuarter_involutive x] at h
          obtain ⟨jIsPrior,right⟩ | ⟨jIsNext,right⟩ :=
            outgoing_quarter_classes axis sign w prior j (swapQuarter x) y v ur
              (equal.symm.trans adjacent.symm)
          · subst j
            subst y
            exact glued.symm
          · rw [next] at jIsNext
            rw [swapQuarter_involutive x] at right
            subst j
            subst y
            rfl
        · have vr : 0 < x.val.val.2 := lt_of_le_of_ne x.val.property.2.1 (fun eq => v eq.symm)
          obtain ⟨rfl,rfl⟩ := lifted_quarter_interior_identifies_sector axis sign w i j x y ⟨ur,vr⟩ equal
          rfl

private theorem continuous_localTransverseRadius (corner : Corner) :
    Continuous (localTransverseRadius corner) := by
  unfold localTransverseRadius
  apply continuous_finsetSum
  intro k _
  by_cases center : k = corner
  · simp only [center, ite_true]
    exact continuous_const
  · simp only [center, ite_false]
    exact (continuous_apply (A := fun _ : Corner => ℝ) k).comp continuous_subtype_val

private theorem cap_coordinates_open_in_octant (v : Vertex) (i : Fin 12) :
    IsOpenMap (fun q : HalfQuarterDisk => (chosenQuarterPoint v i q).val.val) := by
  let corner := linkCornerAt v i
  have positive : IsOpen ({x : PositiveOctant | 0 < x.val corner} : Set PositiveOctant) :=
    isOpen_lt continuous_const
      ((continuous_apply (A := fun _ : Corner => ℝ) corner).comp continuous_subtype_val)
  have small : IsOpen ({x : CapAt corner | localTransverseRadius corner x.val < (1/2 : ℝ)} :
      Set (CapAt corner)) :=
    isOpen_lt ((continuous_localTransverseRadius corner).comp continuous_subtype_val) continuous_const
  exact positive.isOpenEmbedding_subtypeVal.isOpenMap.comp
    (small.isOpenEmbedding_subtypeVal.isOpenMap.comp
      (small_corner_cap_quarter corner (orientedLinkCoordinates v (linkSlotAt i))
        (oriented_link_coordinate_center v (linkSlotAt i))).symm.isOpenMap)

private noncomputable def quarterMapsToChart (axis : Corner) (sign : Bool)
    (w : AxisRepresentatives axis sign) (point : liftedQuarterMapSource) : ChartPoint :=
  ⟨chosenRootChart w.1 w.2.val point.1,(chosenQuarterPoint w.1 point.1 point.2).val.val⟩

private theorem quarter_charts_open_map (axis : Corner) (sign : Bool)
    (w : AxisRepresentatives axis sign) : IsOpenMap (quarterMapsToChart axis sign w) := by
  intro U openU
  let pieces (i : Fin 12) : HalfQuarterDisk → ChartPoint :=
    fun q => ⟨chosenRootChart w.1 w.2.val i,(chosenQuarterPoint w.1 i q).val.val⟩
  have union : quarterMapsToChart axis sign w '' U =
      ⋃ i : Fin 12, pieces i '' ((fun q : HalfQuarterDisk => (⟨i,q⟩ : liftedQuarterMapSource)) ⁻¹' U) := by
    ext p
    constructor
    · rintro ⟨⟨i,q⟩,inside,rfl⟩
      exact Set.mem_iUnion.2 ⟨i,q,inside,rfl⟩
    · intro member
      obtain ⟨i,q,inside,rfl⟩ := Set.mem_iUnion.1 member
      exact ⟨⟨i,q⟩,inside,rfl⟩
  rw [union]
  apply isOpen_iUnion
  intro i
  have includeChart : IsOpenMap (fun x : PositiveOctant =>
      (⟨chosenRootChart w.1 w.2.val i,x⟩ : ChartPoint)) :=
    @isOpenMap_sigmaMk ReachableChart (fun _ => PositiveOctant) _ (chosenRootChart w.1 w.2.val i)
  have includeSector : Continuous (fun q : HalfQuarterDisk => (⟨i,q⟩ : liftedQuarterMapSource)) :=
    @continuous_sigmaMk (Fin 12) (fun _ => HalfQuarterDisk) _ i
  exact (includeChart.comp (cap_coordinates_open_in_octant w.1 i)) _
    (openU.preimage includeSector)

private theorem continuous_quarterMapsToChart (axis : Corner) (sign : Bool)
    (w : AxisRepresentatives axis sign) : Continuous (quarterMapsToChart axis sign w) := by
  apply continuous_sigma
  intro i
  have includeChart : Continuous (fun x : PositiveOctant =>
      (⟨chosenRootChart w.1 w.2.val i,x⟩ : ChartPoint)) :=
    @continuous_sigmaMk ReachableChart (fun _ => PositiveOctant) _ (chosenRootChart w.1 w.2.val i)
  refine includeChart.comp ?_
  exact (continuous_subtype_val.comp continuous_subtype_val).comp
    (small_corner_cap_quarter (linkCornerAt w.1 i) (orientedLinkCoordinates w.1 (linkSlotAt i))
      (oriented_link_coordinate_center w.1 (linkSlotAt i))).symm.continuous

private theorem quarter_chart_range (axis : Corner) (sign : Bool)
    (w : AxisRepresentatives axis sign) (a : ChartPoint)
    (member : Quot.mk GluePoints a ∈ capComponent axis sign (axisRepresentativePoint axis sign w).val) :
    ∃ uv : liftedQuarterMapSource, quarterMapsToChart axis sign w uv = a := by
  obtain ⟨inside, _⟩ := cap_chart_has_center axis sign w a member
  obtain ⟨i, ⟨chart, corner⟩, _⟩ := cap_component_chart_position axis sign w a member
  have chartEq : chosenRootChart w.1 w.2.val i = a.1 :=
    Subtype.ext (Option.some.inj ((chosen_root_chart_index w.1 w.2.val i).symm.trans chart))
  have cap := ((octant_preimage_of_signed_axis_cap a.1 a.2 axis sign).mp inside).2
  change 0 < a.2.val (chartAxisCorner axis a.1) ∧
    localTransverseRadius (chartAxisCorner axis a.1) a.2 < 1/2 at cap
  have positive : 0 < a.2.val (linkCornerAt w.1 i) := by rw [corner]; exact cap.1
  have radius : localTransverseRadius (linkCornerAt w.1 i) a.2 < 1/2 := by rw [corner]; exact cap.2
  let localPoint : SmallCornerCap (linkCornerAt w.1 i) := ⟨⟨a.2,positive⟩,radius⟩
  let coords := small_corner_cap_quarter (linkCornerAt w.1 i)
    (orientedLinkCoordinates w.1 (linkSlotAt i)) (oriented_link_coordinate_center w.1 (linkSlotAt i))
  refine ⟨⟨i,coords localPoint⟩, ?_⟩
  change (⟨chosenRootChart w.1 w.2.val i,(coords.symm (coords localPoint)).val.val⟩ : ChartPoint) = a
  rw [Homeomorph.symm_apply_apply,chartEq]

private theorem quarter_link_to_cap_isQuotientMap (axis : Corner) (sign : Bool)
    (w : AxisRepresentatives axis sign) : Topology.IsQuotientMap (quarter_link_to_cap axis sign w) := by
  let region := capComponent axis sign (axisRepresentativePoint axis sign w).val
  let preimage := (Quot.mk GluePoints) ⁻¹' region
  have membership (q : liftedQuarterMapSource) : quarterMapsToChart axis sign w q ∈ preimage :=
    (mapLiftedQuarter axis sign w q.1 q.2).property
  let fromChart := preimage.codRestrict (quarterMapsToChart axis sign w) membership
  have onto : Function.Surjective fromChart := by
    intro a
    obtain ⟨uv,raw⟩ := quarter_chart_range axis sign w a.val a.property
    exact ⟨uv, Subtype.ext raw⟩
  have lower : Topology.IsQuotientMap fromChart :=
    ((quarter_charts_open_map axis sign w).codRestrict membership).isQuotientMap
      ((continuous_quarterMapsToChart axis sign w).subtype_mk membership) onto
  have upper : Topology.IsQuotientMap (region.restrictPreimage (Quot.mk GluePoints)) :=
    isQuotientMap_quot_mk.restrictPreimage_isOpen (open_capComponent axis sign _)
  apply Topology.IsQuotientMap.of_comp_isQuotientMap isQuotientMap_quot_mk
  exact upper.comp lower

/-- The lifted cap has the topology of the cyclic quotient of twelve actual
quarter disks. -/
noncomputable def quarter_link_cap_homeomorphism (axis : Corner) (sign : Bool)
    (w : AxisRepresentatives axis sign) :
    Quot LiftedQuarterGlue ≃ₜ capComponent axis sign (axisRepresentativePoint axis sign w).val := by
  let map := quarter_link_to_cap axis sign w
  have quotient := quarter_link_to_cap_isQuotientMap axis sign w
  let e := Equiv.ofBijective map ⟨quarter_link_to_cap_injective axis sign w,
    quarter_link_to_cap_surjective axis sign w⟩
  refine ⟨e, quotient.continuous, ?_⟩
  apply quotient.continuous_iff.mpr
  convert continuous_id using 1
  funext point
  exact e.symm_apply_apply point

abbrev PuncturedHalfQuarter :=
  {q : HalfQuarterDisk // 0 < q.val.val.1 + q.val.val.2}

abbrev HalfOpenRadius := {r : OpenRadius // r.val < (1/2 : ℝ)}

def intermediateQuarter (q : PuncturedHalfQuarter) : PuncturedSmallQuarterDisk :=
  ⟨q.val.val, q.property, lt_trans q.val.property (by norm_num)⟩

private def shrinkQuarterSector (coordinate : HalfOpenRadius × LinkInterval) :
    OpenRadius × LinkInterval :=
  (coordinate.1.val, coordinate.2)

private theorem intermediateQuarter_continuous : Continuous intermediateQuarter :=
  Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _

private theorem shrinkQuarterSector_continuous : Continuous shrinkQuarterSector :=
  (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd

private noncomputable def fromPuncturedQuarterSector (coordinate : HalfOpenRadius × LinkInterval) :
    PuncturedHalfQuarter := by
  let point := quarter_sector_coordinates.symm (shrinkQuarterSector coordinate)
  have radius : point.val.val.1 + point.val.val.2 = coordinate.1.val.val := by
    have exactRadius := congrArg (fun x : OpenRadius × LinkInterval => x.1.val)
      (quarter_sector_coordinates.apply_symm_apply (shrinkQuarterSector coordinate))
    exact exactRadius
  refine ⟨⟨point.val, ?_⟩, point.property.1⟩
  change point.val.val.1 + point.val.val.2 < 1/2
  rw [radius]
  exact coordinate.1.property

/-- A punctured quarter disk of the lifted cap has continuous radial
and angular coordinates. The actual radial cutoff is preserved. -/
noncomputable def punctured_half_quarter_sector :
    PuncturedHalfQuarter ≃ₜ HalfOpenRadius × LinkInterval where
  toFun point :=
    let data := quarter_sector_coordinates (intermediateQuarter point)
    (⟨data.1, point.val.property⟩, data.2)
  invFun := fromPuncturedQuarterSector
  left_inv := by
    intro point
    apply Subtype.ext
    apply Subtype.ext
    change (quarter_sector_coordinates.symm
      (quarter_sector_coordinates (intermediateQuarter point))).val = point.val.val
    exact congrArg (fun q : PuncturedSmallQuarterDisk => q.val)
      (quarter_sector_coordinates.symm_apply_apply (intermediateQuarter point))
  right_inv := by
    intro coords
    have intermediate : intermediateQuarter (fromPuncturedQuarterSector coords) =
        quarter_sector_coordinates.symm (shrinkQuarterSector coords) := Subtype.ext rfl
    have result := quarter_sector_coordinates.apply_symm_apply (shrinkQuarterSector coords)
    apply Prod.ext
    · apply Subtype.ext
      change (quarter_sector_coordinates (intermediateQuarter
         (fromPuncturedQuarterSector coords))).1 = coords.1.val
      rw [intermediate]
      exact congrArg Prod.fst result
    · change (quarter_sector_coordinates (intermediateQuarter
         (fromPuncturedQuarterSector coords))).2 = coords.2
      rw [intermediate]
      exact congrArg Prod.snd result
  continuous_toFun := by
    have both := quarter_sector_coordinates.continuous.comp intermediateQuarter_continuous
    exact (Continuous.subtype_mk (continuous_fst.comp both) _).prodMk (continuous_snd.comp both)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp
      (quarter_sector_coordinates.symm.continuous.comp shrinkQuarterSector_continuous)

end D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopment
