/- GID: D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SphericalCompletedSurface
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The completed quotient has explicitly classified face, edge and corner fibers. -/

import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.DevelopingTransport
import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalChartFibers
import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalCyclicLinks
import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopingHolonomy
import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalOctantGluing
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Quot
import Mathlib.Tactic
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Constructions
import Mathlib.Topology.Instances.AddCircle.Real

/-! The completed quotient has explicitly classified face, edge and corner fibers. -/

namespace D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopment

open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.CellGluing
open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.DevelopingTransport
open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopingHolonomy (developed frame_faithful signedPerm turnAbout)

open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopingHolonomy (baseFollow base_link_frame base_link_order_two closed_frames_iff_even
  EvenFrame card_evenFrame)

open Set

theorem chart_corner_coordinate (i k : Corner) :
    (cornerUnit i).val k = if k = i then 1 else 0 := rfl

/-- Gluing a chart corner carries it to the same endpoint of the paired edge
and preserves the base vertex label. -/
private theorem glued_chart_corner_target {a b : ChartPoint}
    (glued : GluePoints a b) (i : Corner) (corner : a.2 = cornerUnit i) :
    ∃ j : Corner, b.2 = cornerUnit j ∧ vertices a.1.val.1 i = vertices b.1.val.1 j := by
  cases glued with
  | edge e p q t u step hl hu x y start finish hx hy =>
    change x = cornerUnit i at corner
    subst x
    have atCorner := congrFun hx i
    rw [chart_corner_coordinate,ite_eq_left rfl] at atCorner
    have endpoint : ∃ endSide : Bool, i = lowerCorners e endSide := by
      by_cases first : i = lowerCorners e false
      · exact ⟨false,first⟩
      · by_cases last : i = lowerCorners e true
        · exact ⟨true,last⟩
        · simp [edgeAxis,first,last] at atCorner
    obtain ⟨side,rfl⟩ := endpoint
    have coordinates : start = (if side then 0 else 1) ∧ finish = (if side then 1 else 0) :=
      (side_chart_point_value_eq (lowerCorners e) (edge_endpoints_distinct.1 e))
        (hx.symm.trans (ends_to_arc _ (edge_endpoints_distinct.1 e) side))
    refine ⟨upperCorners e side,?_ ,edge_glues_matching_vertices e side⟩
    apply Subtype.ext
    rw [hy,coordinates.1,coordinates.2]
    exact (ends_to_arc _ (edge_endpoints_distinct.2 e) side).symm

theorem cornerUnit_injective : Function.Injective cornerUnit := by
  intro i j eq
  by_contra different
  have values := congrArg (fun x : PositiveOctant => x.val i) eq
  simp only [chart_corner_coordinate,ite_true,ite_eq_right different] at values
  norm_num at values

private def baseVertexOfAxisChart (axis : Corner) (a : ChartPoint) : Vertex :=
  vertices a.1.val.1 (a.1.val.2.1.symm axis)

private theorem gluing_preserves_axis_base_vertex {a b : ChartPoint} (glued : GluePoints a b)
    (axis : Corner) (sign : Bool) (image : inSphere a.1 a.2 = signedUnit axis sign) :
    baseVertexOfAxisChart axis a = baseVertexOfAxisChart axis b := by
  have imageB : inSphere b.1 b.2 = signedUnit axis sign :=
    (edge_development_agrees a b glued).symm.trans image
  have isCornerA := (axis_preimage_is_chart_corner a.1 a.2 axis sign image).1
  have isCornerB := (axis_preimage_is_chart_corner b.1 b.2 axis sign imageB).1
  obtain ⟨j, withCorner, points⟩ := glued_chart_corner_target glued _ isCornerA
  have equal : j = b.1.val.2.1.symm axis := cornerUnit_injective (withCorner.symm.trans isCornerB)
  subst j
  exact points

private noncomputable def baseVertexMarker (axis : Corner) (sign : Bool) (a : ChartPoint) : Option Vertex := by
  classical
  exact if inSphere a.1 a.2 = signedUnit axis sign then some (baseVertexOfAxisChart axis a) else none

private theorem baseVertexMarker_glues (axis : Corner) (sign : Bool)
    (a b : ChartPoint) (glued : GluePoints a b) :
    baseVertexMarker axis sign a = baseVertexMarker axis sign b := by
  classical
  unfold baseVertexMarker
  rw [← edge_development_agrees a b glued]
  by_cases image : inSphere a.1 a.2 = signedUnit axis sign
  · simp only [image, ite_true]
    exact congrArg some (gluing_preserves_axis_base_vertex glued axis sign image)
  · simp [image]

/-- Over an axis the completion projects to a well-defined base vertex.
Changing the incident chart does not change that vertex. -/
private noncomputable def completedBaseVertexMarker (axis : Corner) (sign : Bool) :
    CompletedFrameSpace → Option Vertex :=
  Quot.lift (baseVertexMarker axis sign) (baseVertexMarker_glues axis sign)

private theorem completed_axis_fiber_base_vertex (axis : Corner) (sign : Bool)
    (point : {x : CompletedFrameSpace // completedDevelopment x = signedUnit axis sign}) :
    ∃ v, completedBaseVertexMarker axis sign point.val = some v := by
  classical
  obtain ⟨x,image⟩ := point
  induction x using Quot.inductionOn with
  | h a =>
    refine ⟨baseVertexOfAxisChart axis a, ?_⟩
    change baseVertexMarker axis sign a = _
    have h : inSphere a.1 a.2 = signedUnit axis sign := image
    simp [baseVertexMarker,h]

private def linkSlot (v : Vertex) (f : Face) (j : Corner) : Option (Fin 6) :=
  (List.finRange 6).find? fun i => decide (baseCorner (v,i) = (f,j))

def rootCorner (v : Vertex) : Corner := (baseCorner (v,0)).2

private def normalizeLinkRoot (v : Vertex) (chart : RawChart) : RawChart :=
  if chart.2.2 (secondAxis (rootCorner v)) then
    (chart.1,chart.2.1,turnAbout (rootCorner v) chart.2.2)
  else chart

private def cornerRoot (chart : RawChart) (j : Corner) : Option RawChart :=
  let vertex := vertices chart.1 j
  (linkSlot vertex chart.1 j).bind fun i =>
    (runChartPath chart ((List.ofFn (linkEdges vertex)).drop i.val)).map
      (normalizeLinkRoot vertex)

private theorem cornerRoot_glues :
    ∀ (e : Edge) (p : Equiv.Perm Corner) (t : Signs) (b : Bool),
      cornerRoot (lowerFace e,p,t) (lowerCorners e b) =
        cornerRoot (upperFace e,(lowerToUpper e).trans p,
          fun k => t (lowerToUpper e k) ^^ reverses (upperCorners e) k) (upperCorners e b) := by
  decide +kernel

private theorem cornerRoot_on_representative :
    ∀ (v : Vertex) (p : Equiv.Perm Corner) (t : Signs),
      t (secondAxis (rootCorner v)) = false →
      cornerRoot ((baseCorner (v,0)).1,p,t) (rootCorner v) =
        some ((baseCorner (v,0)).1,p,t) := by
  decide +kernel

private theorem cornerRoots_agree {a b : ChartPoint} (glued : GluePoints a b)
    (i j : Corner) (leftCorner : a.2 = cornerUnit i) (rightCorner : b.2 = cornerUnit j) :
    cornerRoot a.1.val i = cornerRoot b.1.val j := by
  cases glued with
  | edge e p q t u step hl hu x y start finish hx hy =>
    have canonical (v : Vertex) :
        signedPerm q u (tetrahedron v) =
          signedPerm (lowerToUpper e) (reverses (upperCorners e)) (tetrahedron v) :=
      congrArg Prod.snd (Option.some.inj
        ((step (tetrahedron v)).symm.trans (lower_to_upper_frame e (tetrahedron v))))
    obtain ⟨rfl,rfl⟩ := frame_faithful _ _ _ _ canonical
    change x = cornerUnit i at leftCorner
    change y = cornerUnit j at rightCorner
    have atCorner := congrFun hx i
    rw [leftCorner,chart_corner_coordinate,ite_eq_left rfl] at atCorner
    have endpoint : ∃ side : Bool, i = lowerCorners e side := by
      by_cases first : i = lowerCorners e false
      · exact ⟨false,first⟩
      · by_cases last : i = lowerCorners e true
        · exact ⟨true,last⟩
        · simp [edgeAxis,first,last] at atCorner
    obtain ⟨side,rfl⟩ := endpoint
    have parameters : start = (if side then 0 else 1) ∧ finish = (if side then 1 else 0) :=
      (side_chart_point_value_eq (lowerCorners e) (edge_endpoints_distinct.1 e))
        (hx.symm.trans (congrArg Subtype.val leftCorner |>.trans
          (ends_to_arc _ (edge_endpoints_distinct.1 e) side)))
    have rightEnd : y = cornerUnit (upperCorners e side) := by
      apply Subtype.ext
      rw [hy,parameters.1,parameters.2]
      exact (ends_to_arc _ (edge_endpoints_distinct.2 e) side).symm
    have hj := cornerUnit_injective (rightCorner.symm.trans rightEnd)
    subst j
    exact cornerRoot_glues e p t side

private noncomputable def chartAxisRoot (axis : Corner) (sign : Bool) (a : ChartPoint) :
    Option RawChart := by
  classical
  exact if inSphere a.1 a.2 = signedUnit axis sign then
    cornerRoot a.1.val (a.1.val.2.1.symm axis) else none

private theorem chartAxisRoot_glues (axis : Corner) (sign : Bool)
    (a b : ChartPoint) (glued : GluePoints a b) :
    chartAxisRoot axis sign a = chartAxisRoot axis sign b := by
  classical
  unfold chartAxisRoot
  by_cases image : inSphere a.1 a.2 = signedUnit axis sign
  · have next := (edge_development_agrees a b glued).symm.trans image
    rw [ite_eq_left image, ite_eq_left next]
    exact cornerRoots_agree glued _ _
      (axis_preimage_is_chart_corner a.1 a.2 axis sign image).1
      (axis_preimage_is_chart_corner b.1 b.2 axis sign next).1
  · rw [← edge_development_agrees a b glued, ite_eq_right image, ite_eq_right image]

private noncomputable def completedAxisRoot (axis : Corner) (sign : Bool) :
    CompletedFrameSpace → Option RawChart :=
  Quot.lift (chartAxisRoot axis sign) (chartAxisRoot_glues axis sign)

def chartAt (f : Face) (w : FrameAt (chartParity f)) : ReachableChart :=
  ⟨(f,w.val),w.property⟩

def completedCorner (chart : ReachableChart) (corner : Corner) : CompletedFrameSpace :=
  Quot.mk GluePoints ⟨chart,cornerUnit corner⟩

private theorem edge_faces_ne (e : Edge) : upperFace e ≠ lowerFace e := by
  intro same
  have h := congrArg chartParity same
  rw [upper_phase,lower_phase] at h
  contradiction

theorem run_chart_lower (e : Edge) (w : FrameAt (chartParity (lowerFace e))) :
    runChart (chartAt (lowerFace e) w).val e = some (chartAt (upperFace e) (advance e w)).val := by
  simp [runChart,chartAt,advance]

theorem run_chart_upper (e : Edge) (w : FrameAt (chartParity (upperFace e))) :
    runChart (chartAt (upperFace e) w).val e = some (chartAt (lowerFace e) (retreat e w)).val := by
  simp [runChart,chartAt,retreat,edge_faces_ne e]

private theorem actual_link_step_quotient (v : Vertex) (i : Fin 6) (a b : ReachableChart)
    (base : a.val.1 = (baseCorner (v,i)).1)
    (step : runChart a.val (linkEdges v i) = some b.val) :
    b.val.1 = (baseCorner (v,i+1)).1 ∧
      completedCorner a (baseCorner (v,i)).2 = completedCorner b (baseCorner (v,i+1)).2 := by
  let e := linkEdges v i
  obtain ⟨endpoint,forward | backward⟩ := linkStep_glues_corners v i
  · have lower : a.val.1 = lowerFace e := base.trans (congrArg Prod.fst forward.1).symm
    let w : FrameAt (chartParity (lowerFace e)) :=
      ⟨a.val.2, a.property.trans (congrArg chartParity lower)⟩
    have ha : a = chartAt (lowerFace e) w := Subtype.ext (Prod.ext lower rfl)
    have hb : b = chartAt (upperFace e) (advance e w) := by
      rw [ha,run_chart_lower] at step
      exact Subtype.ext (Option.some.inj step).symm
    rw [ha,hb,← forward.1,← forward.2]
    exact ⟨rfl,corner_of_glued_edge_is_identified e endpoint w⟩
  · have upper : a.val.1 = upperFace e := base.trans (congrArg Prod.fst backward.1).symm
    let w : FrameAt (chartParity (upperFace e)) :=
      ⟨a.val.2, a.property.trans (congrArg chartParity upper)⟩
    have ha : a = chartAt (upperFace e) w := Subtype.ext (Prod.ext upper rfl)
    have hb : b = chartAt (lowerFace e) (retreat e w) := by
      rw [ha,run_chart_upper] at step
      exact Subtype.ext (Option.some.inj step).symm
    rw [ha,hb,← backward.1,← backward.2]
    refine ⟨rfl,?_⟩
    have h := (corner_of_glued_edge_is_identified e endpoint (retreat e w)).symm
    change completedCorner (chartAt (upperFace e) (advance e (retreat e w))) (upperCorners e endpoint) =
      completedCorner (chartAt (lowerFace e) (retreat e w)) (lowerCorners e endpoint) at h
    rwa [advance_retreat] at h

private theorem actual_link_step_exists (v : Vertex) (i : Fin 6) (a : ReachableChart)
    (face : a.val.1 = (baseCorner (v,i)).1) :
    ∃ b : ReachableChart, runChart a.val (linkEdges v i) = some b.val := by
  let e := linkEdges v i
  obtain ⟨endpoint,forward | backward⟩ := linkStep_glues_corners v i
  · have lower : a.val.1 = lowerFace e := face.trans (congrArg Prod.fst forward.1).symm
    let w : FrameAt (chartParity (lowerFace e)) :=
      ⟨a.val.2, a.property.trans (congrArg chartParity lower)⟩
    have ha : a = chartAt (lowerFace e) w := Subtype.ext (Prod.ext lower rfl)
    refine ⟨chartAt (upperFace e) (advance e w),?_⟩
    rw [ha]
    exact run_chart_lower e w
  · have upper : a.val.1 = upperFace e := face.trans (congrArg Prod.fst backward.1).symm
    let w : FrameAt (chartParity (upperFace e)) :=
      ⟨a.val.2, a.property.trans (congrArg chartParity upper)⟩
    have ha : a = chartAt (upperFace e) w := Subtype.ext (Prod.ext upper rfl)
    refine ⟨chartAt (lowerFace e) (retreat e w),?_⟩
    rw [ha]
    exact run_chart_upper e w

private def listedLinkSteps (v : Vertex) (i : Fin 6) : ℕ → List Edge
  | 0 => []
  | count + 1 => linkEdges v i :: listedLinkSteps v (i+1) count

private def finalLinkSlot (i : Fin 6) : ℕ → Fin 6
  | 0 => i
  | count + 1 => finalLinkSlot (i+1) count

private theorem walked_link_stays_at_point (v : Vertex) (i : Fin 6) (a : ReachableChart)
    (face : a.val.1 = (baseCorner (v,i)).1) (count : ℕ) :
    ∃ b : ReachableChart,
      runChartPath a.val (listedLinkSteps v i count) = some b.val ∧
      b.val.1 = (baseCorner (v,finalLinkSlot i count)).1 ∧
      completedCorner a (baseCorner (v,i)).2 =
        completedCorner b (baseCorner (v,finalLinkSlot i count)).2 := by
  induction count generalizing i a with
  | zero => exact ⟨a,rfl,face,rfl⟩
  | succ count ih =>
    obtain ⟨next, step⟩ := actual_link_step_exists v i a face
    obtain ⟨faceNext, same⟩ := actual_link_step_quotient v i a next face step
    obtain ⟨b, run, destination, tail⟩ := ih (i+1) next faceNext
    refine ⟨b, ?_, destination, same.trans tail⟩
    unfold listedLinkSteps runChartPath
    simp only [List.foldl_cons, Option.bind_some]
    rw [step]
    exact run

private theorem link_suffix_runs_to_zero : ∀ (v : Vertex) (i : Fin 6),
    listedLinkSteps v i (6 - i.val) = (List.ofFn (linkEdges v)).drop i.val ∧
      finalLinkSlot i (6 - i.val) = 0 := by
  decide +kernel

private theorem link_walk_full_turn : ∀ (v : Vertex) (p : Equiv.Perm Corner) (t : Signs),
    runChartPath ((baseCorner (v,0)).1,p,t) (listedLinkSteps v 0 6) =
      some ((baseCorner (v,0)).1,p,turnAbout (rootCorner v) t) := by
  decide +kernel

private theorem linkSlot_locates_corner : ∀ (f : Face) (j : Corner),
    ∃ i : Fin 6, linkSlot (vertices f j) f j = some i ∧
      baseCorner (vertices f j,i) = (f,j) := by
  decide +kernel

def representativeChart (v : Vertex) (frame : ActualLinkClass v) : ReachableChart :=
  chartAt (baseCorner (v,0)).1 frame.val

private theorem cornerRoot_represents (a : ReachableChart) (j : Corner) :
    let v := vertices a.val.1 j
    ∃ frame : ActualLinkClass v,
      cornerRoot a.val j = some (representativeChart v frame).val ∧
      completedCorner a j = completedCorner (representativeChart v frame) (rootCorner v) := by
  dsimp only
  let v := vertices a.val.1 j
  obtain ⟨i, located, corner⟩ := linkSlot_locates_corner a.val.1 j
  have initial : a.val.1 = (baseCorner (v,i)).1 := (congrArg Prod.fst corner).symm
  obtain ⟨base, run, baseFace, glued⟩ := walked_link_stays_at_point v i a initial (6 - i.val)
  have ⟨suffix, finish⟩ := link_suffix_runs_to_zero v i
  rw [suffix] at run
  rw [finish] at baseFace glued
  have initialCorner : (baseCorner (v,i)).2 = j := congrArg Prod.snd corner
  rw [initialCorner] at glued
  let w : FrameAt (chartParity (baseCorner (v,0)).1) :=
    ⟨base.val.2, base.property.trans (congrArg chartParity baseFace)⟩
  have baseEq : base = chartAt (baseCorner (v,0)).1 w :=
    Subtype.ext (Prod.ext baseFace rfl)
  have selected : cornerRoot a.val j = some (normalizeLinkRoot v base.val) := by
    unfold cornerRoot
    change ((linkSlot v a.val.1 j).bind fun t =>
      (runChartPath a.val ((List.ofFn (linkEdges v)).drop t.val)).map
        (normalizeLinkRoot v)) = _
    rw [located]
    change (runChartPath a.val ((List.ofFn (linkEdges v)).drop i.val)).map _ = _
    rw [run]
    rfl
  cases bit : w.val.2 (secondAxis (rootCorner v)) with
  | false =>
    let frame : ActualLinkClass v := ⟨w, bit⟩
    refine ⟨frame, ?_, ?_⟩
    · rw [selected,baseEq]
      change some (normalizeLinkRoot v ((baseCorner (v,0)).1,w.val)) =
        some ((baseCorner (v,0)).1,w.val)
      simp [normalizeLinkRoot, bit]
    · rw [baseEq] at glued
      exact glued
  | true =>
    have halfBit : (actualHalfTurn v w).val.2 (secondAxis (rootCorner v)) = false := by
      rw [show (actualHalfTurn v w).val.2 (secondAxis (rootCorner v)) =
        !w.val.2 (secondAxis (rootCorner v)) from actualHalfTurn_bit v w, bit]
      rfl
    let frame : ActualLinkClass v := ⟨actualHalfTurn v w, halfBit⟩
    refine ⟨frame, ?_, ?_⟩
    · rw [selected,baseEq]
      change some (normalizeLinkRoot v ((baseCorner (v,0)).1,w.val)) =
        some ((baseCorner (v,0)).1,(actualHalfTurn v w).val)
      simp only [normalizeLinkRoot, bit, ite_true]
      rfl
    · obtain ⟨finishChart, loop, finalFace, same⟩ :=
        walked_link_stays_at_point v 0 (chartAt (baseCorner (v,0)).1 w) rfl 6
      have exactLoop := link_walk_full_turn v w.val.1 w.val.2
      change runChartPath ((baseCorner (v,0)).1,w.val.1,w.val.2)
        (listedLinkSteps v 0 6) = some finishChart.val at loop
      rw [exactLoop] at loop
      have terminal : finishChart = representativeChart v frame :=
        Subtype.ext (Option.some.inj loop).symm
      have finalSlot : finalLinkSlot 0 6 = 0 := by decide
      rw [terminal,finalSlot] at same
      rw [baseEq] at glued
      exact glued.trans same

private theorem baseCorner_root_vertex : ∀ v,
    vertices (baseCorner (v,0)).1 (rootCorner v) = v := by
  decide +kernel

abbrev AxisRepresentatives (axis : Corner) (sign : Bool) :=
  Σ v : Vertex, {w : ActualLinkClass v // actualOutputAxis v w = (axis,sign)}

def axisRepresentativePoint (axis : Corner) (sign : Bool) (w : AxisRepresentatives axis sign) :
    {point : CompletedFrameSpace // completedDevelopment point = signedUnit axis sign} := by
  let chart := representativeChart w.1 w.2.val
  let j := rootCorner w.1
  refine ⟨completedCorner chart j, ?_⟩
  change inSphere chart (cornerUnit j) = _
  rw [developed_corner_value]
  have output : (chart.val.2.1 j, chart.val.2.2 j) = (axis,sign) := w.2.property
  exact congrArg (fun a : SignedAxis => signedUnit a.1 a.2) output

private theorem axisRepresentative_corner (axis : Corner) (sign : Bool) (w : AxisRepresentatives axis sign) :
    (representativeChart w.1 w.2.val).val.2.1.symm axis = rootCorner w.1 := by
  have axisEq := congrArg Prod.fst w.2.property
  change (representativeChart w.1 w.2.val).val.2.1 (rootCorner w.1) = axis at axisEq
  exact ((representativeChart w.1 w.2.val).val.2.1.symm_apply_eq).mpr axisEq.symm

private theorem axisRepresentative_vertex (axis : Corner) (sign : Bool) (w : AxisRepresentatives axis sign) :
    completedBaseVertexMarker axis sign (axisRepresentativePoint axis sign w).val = some w.1 := by
  classical
  let chart := representativeChart w.1 w.2.val
  change baseVertexMarker axis sign ⟨chart,cornerUnit (rootCorner w.1)⟩ = some w.1
  have h : inSphere chart (cornerUnit (rootCorner w.1)) = signedUnit axis sign :=
    (axisRepresentativePoint axis sign w).property
  simp only [baseVertexMarker,h,ite_true,baseVertexOfAxisChart]
  change some (vertices (baseCorner (w.1,0)).1 (chart.val.2.1.symm axis)) = some w.1
  rw [show chart.val.2.1.symm axis = rootCorner w.1 from axisRepresentative_corner axis sign w]
  rw [baseCorner_root_vertex]

private theorem axisRepresentative_root (axis : Corner) (sign : Bool) (w : AxisRepresentatives axis sign) :
    completedAxisRoot axis sign (axisRepresentativePoint axis sign w).val =
      some (representativeChart w.1 w.2.val).val := by
  classical
  let chart := representativeChart w.1 w.2.val
  change chartAxisRoot axis sign ⟨chart,cornerUnit (rootCorner w.1)⟩ = some chart.val
  have h : inSphere chart (cornerUnit (rootCorner w.1)) = signedUnit axis sign :=
    (axisRepresentativePoint axis sign w).property
  rw [chartAxisRoot,ite_eq_left h]
  change cornerRoot chart.val (chart.val.2.1.symm axis) = some chart.val
  rw [show chart.val.2.1.symm axis = rootCorner w.1 from axisRepresentative_corner axis sign w]
  exact cornerRoot_on_representative w.1 w.2.val.val.val.1 w.2.val.val.val.2 w.2.val.property

theorem axisRepresentative_bijective (axis : Corner) (sign : Bool) :
    Function.Bijective (axisRepresentativePoint axis sign) := by
  constructor
  · rintro ⟨v,w⟩ ⟨u,z⟩ eq
    have underlying := congrArg Subtype.val eq
    have sameVertex := congrArg (completedBaseVertexMarker axis sign) underlying
    rw [axisRepresentative_vertex,axisRepresentative_vertex] at sameVertex
    have vertexEq := Option.some.inj sameVertex
    change v = u at vertexEq
    subst u
    have sameChart := congrArg (completedAxisRoot axis sign) underlying
    rw [axisRepresentative_root,axisRepresentative_root] at sameChart
    have frameEq := congrArg Prod.snd (Option.some.inj sameChart)
    change w.val.val.val = z.val.val.val at frameEq
    have points : w = z := Subtype.ext (Subtype.ext (Subtype.ext frameEq))
    subst z
    rfl
  · rintro ⟨x,image⟩
    induction x using Quot.inductionOn with
    | h a =>
      change inSphere a.1 a.2 = signedUnit axis sign at image
      let j := a.1.val.2.1.symm axis
      have corner := (axis_preimage_is_chart_corner a.1 a.2 axis sign image).1
      have rawImage : completedDevelopment (completedCorner a.1 j) = signedUnit axis sign := by
        change inSphere a.1 (cornerUnit j) = _
        rwa [← corner]
      let v := vertices a.1.val.1 j
      obtain ⟨frame, _root, same⟩ := cornerRoot_represents a.1 j
      let chart := representativeChart v frame
      have rootImage : inSphere chart (cornerUnit (rootCorner v)) = signedUnit axis sign := by
        rw [← rawImage]
        exact (congrArg completedDevelopment same).symm
      obtain ⟨rootCornerEq,rootSign⟩ :=
        axis_preimage_is_chart_corner chart (cornerUnit (rootCorner v)) axis sign rootImage
      have jEq := cornerUnit_injective rootCornerEq
      have axes : actualOutputAxis v frame = (axis,sign) := by
        change (chart.val.2.1 (rootCorner v), chart.val.2.2 (rootCorner v)) = _
        rw [jEq,Equiv.apply_symm_apply,rootSign]
      refine ⟨⟨v,⟨frame,axes⟩⟩, Subtype.ext ?_⟩
      change completedCorner chart (rootCorner v) = Quot.mk GluePoints a
      rw [← same]
      apply congrArg (Quot.mk GluePoints)
      exact Sigma.ext rfl (heq_of_eq corner.symm)

/-- Each of the six signed coordinate axes has exactly eight distinct points
in the completed development space. -/
theorem spherical_axis_degree (axis : Corner) (sign : Bool) :
    Nonempty ({point : CompletedFrameSpace // completedDevelopment point = signedUnit axis sign} ≃ Fin 8) :=
  ⟨(Equiv.ofBijective _ (axisRepresentative_bijective axis sign)).symm.trans
    ((Fintype.equivFin _).trans (finCongr (actual_axis_link_class_count (axis,sign))))⟩

def chartAxisCorner (axis : Corner) (chart : ReachableChart) : Corner :=
  chart.val.2.1.symm axis

private theorem matching_cap_corner {a b : ChartPoint} (glued : GluePoints a b)
    (axis : Corner) (sign : Bool) (inside : inSphere a.1 a.2 ∈ sphereAxisCap axis sign) :
    completedCorner a.1 (chartAxisCorner axis a.1) =
      completedCorner b.1 (chartAxisCorner axis b.1) := by
  have positive := ((octant_preimage_of_signed_axis_cap a.1 a.2 axis sign).mp inside).2.1
  cases glued with
  | edge e p q t u step hl hu x y start finish hx hy =>
    change 0 < x.val (p.symm axis) at positive
    have endpoint : ∃ b : Bool, p.symm axis = lowerCorners e b := by
      by_cases first : p.symm axis = lowerCorners e false
      · exact ⟨false,first⟩
      · by_cases last : p.symm axis = lowerCorners e true
        · exact ⟨true,last⟩
        · rw [hx] at positive
          simp [edgeAxis,first,last] at positive
    obtain ⟨endSide, lower⟩ := endpoint
    have ends := (selected_step_keeps_ends e q u step endSide).1
    have upper : (q.trans p).symm axis = upperCorners e endSide := by
      apply (q.trans p).injective
      change (q.trans p) ((q.trans p).symm axis) = p (q (upperCorners e endSide))
      rw [Equiv.apply_symm_apply,ends,← lower,Equiv.apply_symm_apply]
    unfold completedCorner chartAxisCorner
    change Quot.mk GluePoints ⟨⟨(lowerFace e,p,t),hl⟩,cornerUnit (p.symm axis)⟩ =
      Quot.mk GluePoints ⟨⟨(upperFace e,q.trans p,fun j => t (q j) ^^ u j),hu⟩,
        cornerUnit ((q.trans p).symm axis)⟩
    rw [lower,upper]
    exact Quot.sound (GluePoints.edge e p q t u step hl hu _ _
      (if endSide then 0 else 1) (if endSide then 1 else 0)
      (ends_to_arc _ (edge_endpoints_distinct.1 e) endSide)
      (ends_to_arc _ (edge_endpoints_distinct.2 e) endSide))

noncomputable def chartCapCenter (axis : Corner) (sign : Bool) (a : ChartPoint) :
    Option CompletedFrameSpace := by
  classical
  exact if inSphere a.1 a.2 ∈ sphereAxisCap axis sign then
    some (completedCorner a.1 (chartAxisCorner axis a.1)) else none

private theorem chartCapCenter_glues (axis : Corner) (sign : Bool) (a b : ChartPoint)
    (glued : GluePoints a b) : chartCapCenter axis sign a = chartCapCenter axis sign b := by
  classical
  unfold chartCapCenter
  rw [← edge_development_agrees a b glued]
  by_cases inside : inSphere a.1 a.2 ∈ sphereAxisCap axis sign
  · simp only [inside,ite_true]
    exact congrArg some (matching_cap_corner glued axis sign inside)
  · simp only [inside,ite_false]

private noncomputable def completedCapCenter (axis : Corner) (sign : Bool) :
    CompletedFrameSpace → Option CompletedFrameSpace :=
  Quot.lift (chartCapCenter axis sign) (chartCapCenter_glues axis sign)

/-- A cap around a signed axis assigns each lifted point to the same lifted
center in every incident chart. -/
private theorem assigned_cap_center_exists (axis : Corner) (sign : Bool) (point : CompletedFrameSpace)
    (inside : completedDevelopment point ∈ sphereAxisCap axis sign) :
    ∃ center, completedCapCenter axis sign point = some center ∧
      completedDevelopment center = signedUnit axis sign := by
  classical
  induction point using Quot.inductionOn with
  | h chartPoint =>
    obtain ⟨chart,point⟩ := chartPoint
    change inSphere chart point ∈ sphereAxisCap axis sign at inside
    let corner := chartAxisCorner axis chart
    have chosenSign := ((octant_preimage_of_signed_axis_cap chart point axis sign).mp inside).1
    refine ⟨completedCorner chart corner, ?_, ?_⟩
    · change chartCapCenter axis sign ⟨chart,point⟩ = _
      simp [chartCapCenter, inside, corner]
    · change inSphere chart (cornerUnit corner) = _
      rw [developed_corner_value]
      change signedUnit (chart.val.2.1 (chart.val.2.1.symm axis))
        (chart.val.2.2 (chart.val.2.1.symm axis)) = _
      rw [Equiv.apply_symm_apply,chosenSign]

def capComponent (axis : Corner) (sign : Bool) (center : CompletedFrameSpace) :
    Set CompletedFrameSpace :=
  {point | completedCapCenter axis sign point = some center}

/-- A lifted cap assigned to an individual filled point is open in the
completed surface. -/
theorem open_capComponent (axis : Corner) (sign : Bool) (center : CompletedFrameSpace) :
    IsOpen (capComponent axis sign center) := by
  classical
  rw [← isQuotientMap_quot_mk.isOpen_preimage, isOpen_sigma_iff]
  intro chart
  let isCenter := completedCorner chart (chartAxisCorner axis chart) = center
  have preimage : Sigma.mk chart ⁻¹' ((Quot.mk GluePoints) ⁻¹' capComponent axis sign center) =
      if isCenter then {x : PositiveOctant | inSphere chart x ∈ sphereAxisCap axis sign} else ∅ := by
    ext x
    change chartCapCenter axis sign ⟨chart,x⟩ = some center ↔ _
    unfold chartCapCenter
    by_cases inside : inSphere chart x ∈ sphereAxisCap axis sign
    · by_cases same : isCenter <;> simp [isCenter, inside, same]
    · by_cases same : isCenter <;> simp [inside, same]
  rw [preimage]
  split
  · exact (preimage_of_signed_axis_cap_open axis sign).preimage
      (continuous_quot_mk.comp continuous_sigmaMk)
  · exact isOpen_empty

def linkSlotAt (i : Fin 12) : Fin 6 :=
  ⟨i.val % 6,Nat.mod_lt _ (by decide)⟩

def linkCornerAt (v : Vertex) (i : Fin 12) : Corner :=
  (baseCorner (v,linkSlotAt i)).2

private theorem link_prefix_eq : ∀ (v : Vertex) (i : Fin 12),
    (twelveStepWalk v).take i.val = listedLinkSteps v 0 i.val ∧
      finalLinkSlot 0 i.val = linkSlotAt i := by
  decide +kernel

private def rootCycleContains (f : Face) (p : Equiv.Perm Corner) (t : Signs) (j : Corner) : Bool :=
  let v := vertices f j
  (cornerRoot (f,p,t) j).any fun root =>
    (List.finRange 12).any fun i =>
      decide (linkChartAt v root.2.1 root.2.2 i = some (f,p,t) ∧ linkCornerAt v i = j)

private theorem root_cycle_contains_true : ∀ (f : Face) (p : Equiv.Perm Corner) (t : Signs) (j : Corner),
    rootCycleContains f p t j = true := by
  decide +kernel

private theorem every_corner_occurs_in_its_root_link (f : Face) (p : Equiv.Perm Corner) (t : Signs)
    (j : Corner) (root : RawChart) (found : cornerRoot (f,p,t) j = some root) :
    let v := vertices f j
    ∃ i : Fin 12, linkChartAt v root.2.1 root.2.2 i = some (f,p,t) ∧ linkCornerAt v i = j := by
  have checked := root_cycle_contains_true f p t j
  unfold rootCycleContains at checked
  rw [found] at checked
  change (List.finRange 12).any (fun i => decide
    (linkChartAt (vertices f j) root.2.1 root.2.2 i = some (f,p,t) ∧ linkCornerAt (vertices f j) i = j))
      = true at checked
  obtain ⟨i, _, good⟩ := List.any_eq_true.mp checked
  exact ⟨i, of_decide_eq_true good⟩

theorem root_link_has_unique_chart (v : Vertex) (w : ActualLinkClass v)
    (i j : Fin 12) (eq : linkChartAt v w.val.val.1 w.val.val.2 i =
      linkChartAt v w.val.val.1 w.val.val.2 j) : i = j :=
  twelve_link_charts v w.val.val.1 w.val.val.2 eq

theorem root_link_chart_exists (v : Vertex) (w : ActualLinkClass v) (i : Fin 12) :
    ∃ chart : ReachableChart,
      linkChartAt v w.val.val.1 w.val.val.2 i = some chart.val ∧
      completedCorner chart (linkCornerAt v i) =
        completedCorner (representativeChart v w) (rootCorner v) := by
  let a := representativeChart v w
  obtain ⟨chart,run,_face,same⟩ := walked_link_stays_at_point v 0 a rfl i.val
  obtain ⟨steps,last⟩ := link_prefix_eq v i
  rw [last] at same
  refine ⟨chart, ?_, same.symm⟩
  unfold linkChartAt
  rw [steps]
  exact run

theorem cap_chart_has_center (axis : Corner) (sign : Bool)
    (w : AxisRepresentatives axis sign) (a : ChartPoint)
    (inside : Quot.mk GluePoints a ∈ capComponent axis sign (axisRepresentativePoint axis sign w).val) :
    inSphere a.1 a.2 ∈ sphereAxisCap axis sign ∧
      completedCorner a.1 (chartAxisCorner axis a.1) = (axisRepresentativePoint axis sign w).val := by
  classical
  change chartCapCenter axis sign a = some (axisRepresentativePoint axis sign w).val at inside
  by_cases h : inSphere a.1 a.2 ∈ sphereAxisCap axis sign
  · rw [chartCapCenter, ite_eq_left h] at inside
    exact ⟨h, Option.some.inj inside⟩
  · simp [chartCapCenter,h] at inside

/-- A chart meeting a lifted axis cap occurs exactly once in the cyclic list
of twelve actual charts rooted at the filled point. -/
theorem cap_component_chart_position (axis : Corner) (sign : Bool)
    (w : AxisRepresentatives axis sign) (a : ChartPoint)
    (inside : Quot.mk GluePoints a ∈ capComponent axis sign (axisRepresentativePoint axis sign w).val) :
    ∃! i : Fin 12,
      linkChartAt w.1 w.2.val.val.val.1 w.2.val.val.val.2 i = some a.1.val ∧
        linkCornerAt w.1 i = chartAxisCorner axis a.1 := by
  classical
  obtain ⟨_within, samePoint⟩ := cap_chart_has_center axis sign w a inside
  let j := chartAxisCorner axis a.1
  let rep := representativeChart w.1 w.2.val
  have image : inSphere a.1 (cornerUnit j) = signedUnit axis sign :=
    (congrArg completedDevelopment samePoint).trans (axisRepresentativePoint axis sign w).property
  have sameRoot := congrArg (completedAxisRoot axis sign) samePoint
  have sameVertex := congrArg (completedBaseVertexMarker axis sign) samePoint
  rw [axisRepresentative_root] at sameRoot
  rw [axisRepresentative_vertex] at sameVertex
  change chartAxisRoot axis sign ⟨a.1,cornerUnit j⟩ = some rep.val at sameRoot
  change baseVertexMarker axis sign ⟨a.1,cornerUnit j⟩ = some w.1 at sameVertex
  rw [chartAxisRoot, ite_eq_left image] at sameRoot
  rw [baseVertexMarker, ite_eq_left image] at sameVertex
  have vertexEq : vertices a.1.val.1 j = w.1 := Option.some.inj sameVertex
  have rootEq : cornerRoot a.1.val j = some rep.val := sameRoot
  have present := every_corner_occurs_in_its_root_link a.1.val.1 a.1.val.2.1 a.1.val.2.2 j rep.val rootEq
  dsimp only at present
  rw [vertexEq] at present
  obtain ⟨i,chart,corner⟩ := present
  refine ⟨i, ⟨chart,corner⟩, fun k used => ?_⟩
  exact root_link_has_unique_chart w.1 w.2.val k i (used.1.trans chart.symm)

theorem positive_octant_compact : CompactSpace PositiveOctant := by
  let coordinates : Set (Corner → ℝ) := Set.pi Set.univ (fun _ => Set.Icc 0 1)
  let octant : Set (Corner → ℝ) := {x | isUnit x ∧ ∀ k, 0 ≤ x k}
  have compact : IsCompact coordinates := isCompact_univ_pi fun _ => isCompact_Icc
  have closedSphere : IsClosed {x : Corner → ℝ | isUnit x} := by
    unfold isUnit
    apply isClosed_eq _ continuous_const
    exact continuous_finsetSum _ fun k _ => (continuous_apply k).pow 2
  have closedPositive : IsClosed {x : Corner → ℝ | ∀ i, 0 ≤ x i} := by
    have asIntersection : {x : Corner → ℝ | ∀ i, 0 ≤ x i} =
        ⋂ i : Corner, {x | 0 ≤ x i} := by ext x; simp
    rw [asIntersection]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  have closed : IsClosed octant := closedSphere.inter closedPositive
  have belowOne : octant ⊆ coordinates := by
    intro x hx
    apply Set.mem_pi.mpr
    intro i _
    refine ⟨hx.2 i, ?_⟩
    have one : ∑ j : Corner, x j ^ 2 = 1 := hx.1
    have bound : x i ^ 2 ≤ ∑ j : Corner, x j ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
    rw [one] at bound
    nlinarith [hx.2 i, sq_nonneg (x i - 1)]
  exact isCompact_iff_compactSpace.mp (compact.of_isClosed_subset closed belowOne)

/-- Gluing the finitely many closed spherical octants gives a compact space. -/
theorem completed_frame_compact : CompactSpace CompletedFrameSpace := by
  let _ : CompactSpace PositiveOctant := positive_octant_compact
  let _ : Finite ReachableChart := inferInstance
  infer_instance

/-- The completed development takes closed sets to closed subsets of the sphere. -/
theorem completed_development_closed : IsClosedMap completedDevelopment := by
  let _ : CompactSpace CompletedFrameSpace := completed_frame_compact
  exact continuous_completed_development.isClosedMap

def openOctantPoints : Set PositiveOctant :=
  {x | ∀ k, 0 < x.val k}

private theorem open_openOctantPoints : IsOpen openOctantPoints := by
  have asIntersection : openOctantPoints = ⋂ k : Corner, {x : PositiveOctant | 0 < x.val k} := by
    ext x
    simp [openOctantPoints]
  rw [asIntersection]
  exact isOpen_iInter_of_finite fun k => isOpen_lt continuous_const
    ((continuous_apply (A := fun _ : Corner => ℝ) k).comp continuous_subtype_val)

def interiorOfChart (chart : ReachableChart) : Set CompletedFrameSpace :=
  (fun x : PositiveOctant => Quot.mk GluePoints ⟨chart,x⟩) '' openOctantPoints

private theorem mk_mem_interiorOfChart (a : ChartPoint) (chart : ReachableChart) :
    Quot.mk GluePoints a ∈ interiorOfChart chart ↔ a.1 = chart ∧ a.2 ∈ openOctantPoints := by
  constructor
  · rintro ⟨x,hx,located⟩
    have h : ChartInterior (⟨chart,x⟩ : ChartPoint) := fun k => (hx k).ne'
    have point := interior_chart_point_injective ⟨chart,x⟩ a h located
    cases point
    exact ⟨rfl,hx⟩
  · rintro ⟨equal,hx⟩
    cases a
    subst chart
    exact ⟨_,hx,rfl⟩

/-- The image of an open triangle in an individual lift is open in the
completed quotient. The proof uses the actual interior equivalence class. -/
theorem open_interior_of_chart (chart : ReachableChart) : IsOpen (interiorOfChart chart) := by
  rw [← isQuotientMap_quot_mk.isOpen_preimage, isOpen_sigma_iff]
  intro d
  have preimage : Sigma.mk d ⁻¹' ((Quot.mk GluePoints) ⁻¹' interiorOfChart chart) =
      if d = chart then openOctantPoints else ∅ := by
    classical
    ext p
    change Quot.mk GluePoints (⟨d,p⟩ : ChartPoint) ∈ interiorOfChart chart ↔ _
    rw [mk_mem_interiorOfChart]
    by_cases h : d = chart <;> simp [h]
  classical
  rw [preimage]
  split
  · exact open_openOctantPoints
  · exact isOpen_empty

private def signedChartOctant (chart : ReachableChart) : Set UnitSphere :=
  {y | ∀ i : Corner, 0 < signValue (chart.val.2.2 i) * y.val (chart.val.2.1 i)}

theorem isOpen_signedChartOctant (chart : ReachableChart) :
    IsOpen (signedChartOctant chart) := by
  have asIntersection : signedChartOctant chart =
      ⋂ i : Corner, {y : UnitSphere | 0 < signValue (chart.val.2.2 i) * y.val (chart.val.2.1 i)} := by
    ext y
    simp [signedChartOctant]
  rw [asIntersection]
  exact isOpen_iInter_of_finite fun k => isOpen_lt continuous_const
    (continuous_const.mul
      ((continuous_apply (A := fun _ : Corner => ℝ) (chart.val.2.1 k)).comp continuous_subtype_val))

private theorem strict_chart_signs (chart : ReachableChart) (x : PositiveOctant) (inside : x ∈ openOctantPoints) :
    inSphere chart x ∈ signedChartOctant chart := by
  intro k
  let p := chart.val.2.1
  let t := chart.val.2.2
  change 0 < signValue (t k) * (signValue (t (p.symm (p k))) * x.val (p.symm (p k)))
  rw [p.symm_apply_apply,← mul_assoc,← pow_two,signValue_sq,one_mul]
  exact inside k

private noncomputable def undoChart (chart : ReachableChart) (y : UnitSphere) : PositiveOctant := by
  let p := chart.val.2.1
  refine ⟨fun i => |y.val (p i)|, ?_, fun i => abs_nonneg _⟩
  unfold isUnit
  simpa only [sq_abs] using (Equiv.sum_comp p (fun k => y.val k ^ 2)).trans y.property

private theorem undoChart_strict (chart : ReachableChart) (y : UnitSphere)
    (inside : y ∈ signedChartOctant chart) : undoChart chart y ∈ openOctantPoints := by
  intro k
  change 0 < |y.val (chart.val.2.1 k)|
  apply abs_pos.mpr
  intro zero
  have h := inside k
  rw [zero,mul_zero] at h
  exact (lt_irrefl _ h)

private theorem undoChart_develops (chart : ReachableChart) (y : UnitSphere)
    (inside : y ∈ signedChartOctant chart) : inSphere chart (undoChart chart y) = y := by
  apply Subtype.ext
  funext k
  let p := chart.val.2.1
  let t := chart.val.2.2
  change signValue (t (p.symm k)) * |y.val (p (p.symm k))| = y.val k
  rw [p.apply_symm_apply]
  have strict := inside (p.symm k)
  change 0 < signValue (t (p.symm k)) * y.val (p (p.symm k)) at strict
  rw [p.apply_symm_apply] at strict
  cases choice : t (p.symm k)
  · have positive : 0 < y.val k := by
      simpa [choice, signValue] using strict
    simp [signValue, abs_of_pos positive]
  · have negative : y.val k < 0 := by
      simpa [choice, signValue] using strict
    simp [signValue, abs_of_neg negative]

private theorem continuous_undoChart (chart : ReachableChart) : Continuous (undoChart chart) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  exact ((continuous_apply (A := fun _ : Corner => ℝ) (chart.val.2.1 i)).comp continuous_subtype_val).abs

/-- On an open face lift the developed map is a homeomorphism onto
the corresponding open signed octant of the sphere. -/
noncomputable def interior_chart_development (chart : ReachableChart) :
    interiorOfChart chart ≃ₜ signedChartOctant chart where
  toFun point := ⟨completedDevelopment point.val, by
    obtain ⟨x,hx,eq⟩ := point.property
    rw [← eq]
    exact strict_chart_signs chart x hx⟩
  invFun y := ⟨Quot.mk GluePoints ⟨chart,undoChart chart y.val⟩,
    ⟨_,undoChart_strict chart y.val y.property,rfl⟩⟩
  left_inv point := by
    apply Subtype.ext
    obtain ⟨x,hx,eq⟩ := point.property
    change Quot.mk GluePoints ⟨chart,undoChart chart (completedDevelopment point.val)⟩ = point.val
    rw [← eq]
    change Quot.mk GluePoints ⟨chart,undoChart chart (inSphere chart x)⟩ = _
    rw [chart_coordinate_injective chart (undoChart_develops chart _ (strict_chart_signs chart x hx))]
  right_inv point := by
    apply Subtype.ext
    exact undoChart_develops chart point.val point.property
  continuous_toFun :=
    Continuous.subtype_mk (continuous_completed_development.comp continuous_subtype_val) _
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_quot_mk.comp
      (continuous_sigmaMk.comp ((continuous_undoChart chart).comp continuous_subtype_val))

end D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopment
