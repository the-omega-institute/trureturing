/- GID: D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SphericalChartFibers
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Local face and open-edge charts classify the regular developing fibers. -/

import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.DevelopingTransport
import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalCyclicLinks
import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopingHolonomy
import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalOctantGluing
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Quot
import Mathlib.Tactic
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Constructions
import Mathlib.Topology.Instances.AddCircle.Real

/-! Local face and open-edge charts classify the regular developing fibers. -/

namespace D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopment

open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.CellGluing
open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.DevelopingTransport
open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopingHolonomy (developed frame_faithful parity parity_composition signedPerm)

open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopingHolonomy (baseFollow base_link_frame base_link_order_two closed_frames_iff_even
  EvenFrame card_evenFrame)

open Set

def transverseRadius (a : Corner) (y : UnitSphere) : ℝ :=
  ∑ k : Corner, if k = a then 0 else |y.val k|

def sphereAxisCap (a : Corner) (sign : Bool) : Set UnitSphere :=
  {y | 0 < signValue sign * y.val a ∧ transverseRadius a y < (1/2 : ℝ)}

private theorem continuous_transverseRadius (a : Corner) : Continuous (transverseRadius a) := by
  unfold transverseRadius
  apply continuous_finsetSum
  intro k hk
  by_cases equal : k = a
  · simp only [equal,ite_true]
    exact continuous_const
  · simp only [equal,ite_false]
    exact ((continuous_apply (A := fun _ : Corner => ℝ) k).comp continuous_subtype_val).abs

theorem open_sphereAxisCap (a : Corner) (sign : Bool) :
    IsOpen (sphereAxisCap a sign) := by
  have someCoord : Continuous (fun y : UnitSphere => y.val a) :=
    (continuous_apply (A := fun _ : Corner => ℝ) a).comp continuous_subtype_val
  exact (isOpen_lt continuous_const (continuous_const.mul someCoord)).inter
    (isOpen_lt (continuous_transverseRadius a) continuous_const)

/-- The inverse image in the actual completed surface of each small signed
axis cap is open. The sector cuts can therefore be studied in these neighborhoods. -/
theorem preimage_of_signed_axis_cap_open (a : Corner) (sign : Bool) :
    IsOpen (completedDevelopment ⁻¹' sphereAxisCap a sign) :=
  (open_sphereAxisCap a sign).preimage continuous_completed_development

def localTransverseRadius (corner : Corner) (x : PositiveOctant) : ℝ :=
  ∑ k : Corner, if k = corner then 0 else x.val k

theorem abs_signValue (t : Bool) : |signValue t| = 1 := by
  cases t <;> norm_num [signValue]

/-- On each actual lifted face the developed cap cuts out precisely the small
disk around the corner that maps to the given signed axis. -/
theorem octant_preimage_of_signed_axis_cap (chart : ReachableChart) (point : PositiveOctant)
    (a : Corner) (sign : Bool) :
    let p := chart.val.2.1
    let t := chart.val.2.2
    let corner := p.symm a
    inSphere chart point ∈ sphereAxisCap a sign ↔
      t corner = sign ∧ 0 < point.val corner ∧ localTransverseRadius corner point < (1/2 : ℝ) := by
  dsimp only
  let p := chart.val.2.1
  let t := chart.val.2.2
  let corner := p.symm a
  have radii : transverseRadius a (inSphere chart point) = localTransverseRadius corner point := by
    unfold transverseRadius localTransverseRadius
    have atAxis (k : Corner) : (p k = a) ↔ k = corner := (p.eq_symm_apply).symm
    rw [← Equiv.sum_comp p]
    apply Finset.sum_congr rfl
    intro k _
    rw [if_congr (atAxis k) rfl rfl]
    change (if k = corner then 0 else
      |signValue (t (p.symm (p k))) * point.val (p.symm (p k))|) = _
    rw [Equiv.symm_apply_apply,abs_mul,abs_signValue,one_mul,abs_of_nonneg (point.property.2 k)]
  change (0 < signValue sign * (signValue (t corner) * point.val corner) ∧
      transverseRadius a (inSphere chart point) < 1/2) ↔
    t corner = sign ∧ 0 < point.val corner ∧ localTransverseRadius corner point < 1/2
  rw [radii]
  generalize ht : t corner = b
  cases b <;> cases sign <;> simp [signValue, not_lt.mpr (point.property.2 corner)]

def cornerUnit (axis : Corner) : PositiveOctant :=
  ⟨fun k => if k = axis then 1 else 0, by
    constructor
    · unfold isUnit
      simp [ite_pow]
    · intro k
      change 0 ≤ (if k = axis then (1 : ℝ) else 0)
      split <;> norm_num⟩

theorem edge_endpoints_distinct :
    (∀ e, lowerCorners e true ≠ lowerCorners e false) ∧
    (∀ e, upperCorners e true ≠ upperCorners e false) := by
  decide +kernel

lemma ends_to_arc (ends : Bool → Corner) (distinct : ends true ≠ ends false) (b : Bool) :
    (cornerUnit (ends b)).val = edgeAxis ends (if b then 0 else 1) (if b then 1 else 0) := by
  funext k
  cases b
  · by_cases first : k = ends false <;> simp [cornerUnit,edgeAxis,first]
  · by_cases first : k = ends false
    · subst k
      simp [cornerUnit,edgeAxis,distinct.symm]
    · by_cases last : k = ends true <;> simp [cornerUnit,edgeAxis,first,last,distinct]

/-- At either endpoint of a genuine lifted edge, the two spherical face
corners are identified by the same quotient relation as their edge arc. -/
theorem corner_of_glued_edge_is_identified (e : Edge) (b : Bool)
    (w : FrameAt (chartParity (lowerFace e))) :
    Quot.mk GluePoints ⟨⟨(lowerFace e,w.val),w.property⟩,cornerUnit (lowerCorners e b)⟩ =
      Quot.mk GluePoints ⟨⟨(upperFace e,(advance e w).val),(advance e w).property⟩,
        cornerUnit (upperCorners e b)⟩ :=
  glue_along_edge e w _ _ (if b then 0 else 1) (if b then 1 else 0)
    (ends_to_arc _ (edge_endpoints_distinct.1 e) b)
    (ends_to_arc _ (edge_endpoints_distinct.2 e) b)

def signedUnit (axis : Corner) (sign : Bool) : UnitSphere :=
  ⟨fun k => if k = axis then signValue sign else 0, by
    unfold isUnit
    simp [ite_pow,signValue_sq]⟩

/-- Every corner of a developed face lands at the signed coordinate axis
specified by the actual chart. -/
theorem developed_corner_value (chart : ReachableChart) (corner : Corner) :
    inSphere chart (cornerUnit corner) =
      signedUnit (chart.val.2.1 corner) (chart.val.2.2 corner) := by
  apply Subtype.ext
  funext k
  let p := chart.val.2.1
  let t := chart.val.2.2
  change signValue (t (p.symm k)) * (if p.symm k = corner then 1 else 0) =
    if k = p corner then signValue (t corner) else 0
  by_cases atAxis : k = p corner
  · subst k
    simp [p]
  · have ne : p.symm k ≠ corner := by
      intro h
      exact atAxis ((p.symm_apply_eq).1 h)
    simp [ne,atAxis]

/-- An open side is characterized by its one zero coordinate. -/
def OpenSide (point : PositiveOctant) (opposite : Corner) : Prop :=
  point.val opposite = 0 ∧ ∀ i, i ≠ opposite → point.val i ≠ 0

private def lowerIncidence (f : Face) (i : Corner) : Finset Edge :=
  Finset.univ.filter fun e => lowerFace e = f ∧ transverse (lowerCorners e) = i

private def upperIncidence (f : Face) (i : Corner) : Finset Edge :=
  Finset.univ.filter fun e => upperFace e = f ∧ transverse (upperCorners e) = i

private theorem lower_incidence_card :
    ∀ f : Face, ∀ i : Corner, chartParity f = false → (lowerIncidence f i).card = 1 := by
  decide +kernel

private theorem upper_incidence_card :
    ∀ f : Face, ∀ i : Corner, chartParity f = true → (upperIncidence f i).card = 1 := by
  decide +kernel

theorem lower_endpoints_and_transverse :
    ∀ (e : Edge) (i : Corner), i = lowerCorners e false ∨ i = lowerCorners e true ∨
      i = transverse (lowerCorners e) := by
  decide +kernel

theorem upper_endpoints_and_transverse :
    ∀ (e : Edge) (i : Corner), i = upperCorners e false ∨ i = upperCorners e true ∨
      i = transverse (upperCorners e) := by
  decide +kernel

theorem side_values (endpoints : Bool → Corner) (point : PositiveOctant)
    (ends_ne : endpoints false ≠ endpoints true)
    (partition : ∀ i, i = endpoints false ∨ i = endpoints true ∨ i = transverse endpoints)
    (inside : OpenSide point (transverse endpoints)) :
    point.val = edgeAxis endpoints (point.val (endpoints false)) (point.val (endpoints true)) := by
  funext i
  rcases partition i with h | h | h
  · rw [h]
    simp [edgeAxis]
  · rw [h]
    simp [edgeAxis, Ne.symm ends_ne]
  · rw [h]
    by_cases h0 : transverse endpoints = endpoints false
    · simp [h0, edgeAxis]
    · by_cases h1 : transverse endpoints = endpoints true
      · simp [h1, edgeAxis, Ne.symm ends_ne]
      · simpa [edgeAxis, h0, h1] using inside.1

/-- At an interior point of a side of either face, the zero coordinate selects
one edge of the exact base mesh and the other two coordinates give its position. -/
private theorem lower_open_edge_has_unique_incidence (f : Face) (opposite : Corner)
    (lower : chartParity f = false) (point : PositiveOctant)
    (onSide : OpenSide point opposite) :
    ∃! e : Edge, lowerFace e = f ∧ transverse (lowerCorners e) = opposite ∧
      point.val = edgeAxis (lowerCorners e) (point.val (lowerCorners e false))
        (point.val (lowerCorners e true)) := by
  obtain ⟨e, hsingleton⟩ := Finset.card_eq_one.mp (lower_incidence_card f opposite lower)
  have member : e ∈ lowerIncidence f opposite := by rw [hsingleton]; simp
  have incidence : lowerFace e = f ∧ transverse (lowerCorners e) = opposite := by
    simpa [lowerIncidence] using member
  refine ⟨e,⟨incidence.1,incidence.2,?_⟩,?_⟩
  · apply side_values _ _ ((edge_endpoints_distinct.1 e).symm) (lower_endpoints_and_transverse e)
    rwa [incidence.2]
  · intro e' h
    have hmem : e' ∈ lowerIncidence f opposite := by
      simp [lowerIncidence, h.1, h.2.1]
    simpa [hsingleton] using hmem

private theorem upper_open_edge_has_unique_incidence (f : Face) (opposite : Corner)
    (upper : chartParity f = true) (point : PositiveOctant)
    (onSide : OpenSide point opposite) :
    ∃! e : Edge, upperFace e = f ∧ transverse (upperCorners e) = opposite ∧
      point.val = edgeAxis (upperCorners e) (point.val (upperCorners e false))
        (point.val (upperCorners e true)) := by
  obtain ⟨e, hsingleton⟩ := Finset.card_eq_one.mp (upper_incidence_card f opposite upper)
  have member : e ∈ upperIncidence f opposite := by rw [hsingleton]; simp
  have incidence : upperFace e = f ∧ transverse (upperCorners e) = opposite := by
    simpa [upperIncidence] using member
  refine ⟨e,⟨incidence.1,incidence.2,?_⟩,?_⟩
  · apply side_values _ _ ((edge_endpoints_distinct.2 e).symm) (upper_endpoints_and_transverse e)
    rwa [incidence.2]
  · intro e' h
    have hmem : e' ∈ upperIncidence f opposite := by
      simp [upperIncidence, h.1, h.2.1]
    simpa [hsingleton] using hmem

theorem lower_phase (e : Edge) : chartParity (lowerFace e) = false := by
  revert e
  decide +kernel

theorem upper_phase (e : Edge) : chartParity (upperFace e) = true := by
  revert e
  decide +kernel

theorem upper_axis_reindexes (e : Edge) (start finish : ℝ) (k : Corner) :
    edgeAxis (lowerCorners e) start finish (lowerToUpper e k) =
      edgeAxis (upperCorners e) start finish k := by
  have endpoint_match (b : Bool) : lowerToUpper e (upperCorners e b) = lowerCorners e b :=
    (selected_step_keeps_ends e (lowerToUpper e) (reverses (upperCorners e))
      (lower_to_upper_frame e) b).1
  simp only [edgeAxis, ← endpoint_match false, ← endpoint_match true, (lowerToUpper e).injective.eq_iff]

/-- Crossing the unique edge of an open-side point gives the second incident
chart, carrying precisely the two edge coordinates. -/
theorem lower_open_side_has_neighbor
    (a : ChartPoint) (opposite : Corner)
    (lower : chartParity a.1.val.1 = false) (inside : OpenSide a.2 opposite) :
    ∃ b : ChartPoint, b ≠ a ∧ GluePoints a b := by
  rcases a with ⟨⟨⟨face,p,t⟩, grade⟩,x⟩
  change chartParity face = false at lower
  obtain ⟨e, ⟨located, _, hx⟩, _⟩ := lower_open_edge_has_unique_incidence face opposite lower x inside
  rw [← located] at grade
  let y : PositiveOctant :=
    ⟨fun k => x.val (lowerToUpper e k), by
      constructor
      · unfold isUnit
        exact (Equiv.sum_comp (lowerToUpper e) (fun k => x.val k ^ 2)).trans x.property.1
      · intro k
        exact x.property.2 _⟩
  let start : ℝ := x.val (lowerCorners e false)
  let finish : ℝ := x.val (lowerCorners e true)
  have hy : y.val = edgeAxis (upperCorners e) start finish := by
    funext k
    change x.val (lowerToUpper e k) = _
    rw [hx]
    exact upper_axis_reindexes e start finish k
  let w : FrameAt (chartParity (lowerFace e)) := ⟨(p,t),grade⟩
  let b : ChartPoint := ⟨⟨(upperFace e,(advance e w).val),(advance e w).property⟩,y⟩
  have edgeRel : GluePoints ⟨⟨(lowerFace e,p,t),grade⟩,x⟩ b :=
    GluePoints.edge e p (lowerToUpper e) t (reverses (upperCorners e)) (lower_to_upper_frame e)
      grade (advance e w).property x y start finish hx hy
  have distinct : b.1.val.1 ≠ face := by
    intro same
    rw [← same,upper_phase e] at lower
    contradiction
  refine ⟨b, fun equal => distinct (congrArg (fun pt : ChartPoint => pt.1.val.1) equal),?_⟩
  subst face
  exact edgeRel

theorem lower_transverse_off_ends :
    ∀ e : Edge, transverse (lowerCorners e) ≠ lowerCorners e false ∧
      transverse (lowerCorners e) ≠ lowerCorners e true := by
  decide +kernel

private theorem upper_transverse_off_ends :
    ∀ e : Edge, transverse (upperCorners e) ≠ upperCorners e false ∧
      transverse (upperCorners e) ≠ upperCorners e true := by
  decide +kernel

theorem side_chart_point_value_eq (ends : Bool → Corner)
    (order : ends true ≠ ends false)
    {start finish start' finish' : ℝ}
    (equal : edgeAxis ends start finish = edgeAxis ends start' finish') :
    start = start' ∧ finish = finish' := by
  exact ⟨by simpa [edgeAxis] using congrFun equal (ends false),
    by simpa [edgeAxis, order] using congrFun equal (ends true)⟩

private theorem glue_lower_incidence {a b : ChartPoint} {i : Corner}
    (side : GluePoints a b) (inside : OpenSide a.2 i) :
    ∃ e : Edge, lowerFace e = a.1.val.1 ∧ upperFace e = b.1.val.1 ∧
      transverse (lowerCorners e) = i := by
  cases side with
  | edge e p q t u step hl hu x y start finish hx hy =>
    refine ⟨e,rfl,rfl,?_⟩
    by_contra distinct
    have nonzero := inside.2 (transverse (lowerCorners e)) distinct
    apply nonzero
    rw [hx]
    simp [edgeAxis, (lower_transverse_off_ends e).1, (lower_transverse_off_ends e).2]

private theorem glue_upper_incidence {a b : ChartPoint} {i : Corner}
    (side : GluePoints a b) (inside : OpenSide b.2 i) :
    ∃ e : Edge, lowerFace e = a.1.val.1 ∧ upperFace e = b.1.val.1 ∧
      transverse (upperCorners e) = i := by
  cases side with
  | edge e p q t u step hl hu x y start finish hx hy =>
    refine ⟨e,rfl,rfl,?_⟩
    by_contra distinct
    have nonzero := inside.2 (transverse (upperCorners e)) distinct
    apply nonzero
    rw [hy]
    simp [edgeAxis, (upper_transverse_off_ends e).1, (upper_transverse_off_ends e).2]

/-- The two charts of an open-side identification determine the same true
base edge, even when the mesh has multiple edges between the same two faces. -/
private theorem two_lower_glues_choose_the_same_edge
    {a b c : ChartPoint} {i : Corner} (inside : OpenSide a.2 i)
    (first : GluePoints a b) (second : GluePoints a c) :
    ∃ e : Edge, lowerFace e = a.1.val.1 ∧ upperFace e = b.1.val.1 ∧
      upperFace e = c.1.val.1 ∧ transverse (lowerCorners e) = i := by
  obtain ⟨e, h1, h2, h3⟩ := glue_lower_incidence first inside
  obtain ⟨d, g1, g2, g3⟩ := glue_lower_incidence second inside
  have phase : chartParity a.1.val.1 = false := by rw [← h1,lower_phase]
  obtain ⟨base, singleton⟩ := Finset.card_eq_one.mp (lower_incidence_card a.1.val.1 i phase)
  have he : e ∈ lowerIncidence a.1.val.1 i := by simp [lowerIncidence,h1,h3]
  have hd : d ∈ lowerIncidence a.1.val.1 i := by simp [lowerIncidence,g1,g3]
  rw [singleton,Finset.mem_singleton] at he hd
  rw [hd.trans he.symm] at g2
  exact ⟨e,h1,h2,g2,h3⟩

private theorem lower_open_glue_data {a b : ChartPoint} {opposite : Corner}
    (inside : OpenSide a.2 opposite) (glued : GluePoints a b) :
    ∃ e : Edge, e ∈ lowerIncidence a.1.val.1 opposite ∧
      b.1.val = (upperFace e, (lowerToUpper e).trans a.1.val.2.1,
        fun k => a.1.val.2.2 (lowerToUpper e k) ^^ reverses (upperCorners e) k) ∧
      b.2.val = (fun k => a.2.val (lowerToUpper e k)) := by
  cases glued with
  | edge e p q t u step hl hu x y start finish hx hy =>
    have hcan (v : Vertex) :
        signedPerm q u (tetrahedron v) =
          signedPerm (lowerToUpper e) (reverses (upperCorners e)) (tetrahedron v) := by
      have same := (step (tetrahedron v)).symm.trans (lower_to_upper_frame e (tetrahedron v))
      exact congrArg Prod.snd (Option.some.inj same)
    obtain ⟨rfl,rfl⟩ := frame_faithful _ _ _ _ hcan
    have trans : transverse (lowerCorners e) = opposite := by
      by_contra different
      have nonzero := inside.2 _ different
      apply nonzero
      rw [hx]
      simp [edgeAxis, (lower_transverse_off_ends e).1, (lower_transverse_off_ends e).2]
    refine ⟨e,by simp [lowerIncidence,trans],rfl,?_⟩
    rw [hy,hx]
    funext k
    exact (upper_axis_reindexes e start finish k).symm

/-- From a point in the open lower side there is exactly one chart point
across its edge. Both coordinates and the transported frame are determined. -/
theorem lower_open_side_neighbor_unique {a b c : ChartPoint} {opposite : Corner}
    (lower : chartParity a.1.val.1 = false) (inside : OpenSide a.2 opposite)
    (first : GluePoints a b) (second : GluePoints a c) : b = c := by
  obtain ⟨e, h1, h2, h3⟩ := lower_open_glue_data inside first
  obtain ⟨d, g1, g2, g3⟩ := lower_open_glue_data inside second
  obtain ⟨edge, single⟩ := Finset.card_eq_one.mp (lower_incidence_card a.1.val.1 opposite lower)
  rw [single,Finset.mem_singleton] at h1 g1
  subst e
  subst d
  apply Sigma.ext (Subtype.ext (h2.trans g2.symm))
  exact heq_of_eq (Subtype.ext (h3.trans g3.symm))

private theorem upper_open_glue_data {a b : ChartPoint} {opposite : Corner}
    (inside : OpenSide b.2 opposite) (glued : GluePoints a b) :
    ∃ e : Edge, e ∈ upperIncidence b.1.val.1 opposite ∧
      a.1.val = (lowerFace e, (lowerToUpper e).symm.trans b.1.val.2.1,
        fun i => b.1.val.2.2 ((lowerToUpper e).symm i) ^^ reverses (lowerCorners e) i) ∧
      a.2.val = (fun i => b.2.val ((lowerToUpper e).symm i)) := by
  cases glued with
  | edge e p q t u step hl hu x y start finish hx hy =>
    have hcan (v : Vertex) :
        signedPerm q u (tetrahedron v) =
          signedPerm (lowerToUpper e) (reverses (upperCorners e)) (tetrahedron v) := by
      have same := (step (tetrahedron v)).symm.trans (lower_to_upper_frame e (tetrahedron v))
      exact congrArg Prod.snd (Option.some.inj same)
    obtain ⟨rfl,rfl⟩ := frame_faithful _ _ _ _ hcan
    have trans : transverse (upperCorners e) = opposite := by
      by_contra different
      have nonzero := inside.2 _ different
      apply nonzero
      rw [hy]
      simp [edgeAxis, (upper_transverse_off_ends e).1, (upper_transverse_off_ends e).2]
    refine ⟨e,by simp [upperIncidence,trans],?_,?_⟩
    · change (lowerFace e,p,t) =
        (lowerFace e,(lowerToUpper e).symm.trans ((lowerToUpper e).trans p),
          fun i => (t (lowerToUpper e ((lowerToUpper e).symm i)) ^^
            reverses (upperCorners e) ((lowerToUpper e).symm i)) ^^ reverses (lowerCorners e) i)
      have perm : (lowerToUpper e).symm.trans ((lowerToUpper e).trans p) = p := by
        ext i
        simp
      rw [perm]
      congr 2
      funext i
      have signs := lower_upper_flip e ((lowerToUpper e).symm i)
      rw [(lowerToUpper e).apply_symm_apply] at signs
      rw [← signs,(lowerToUpper e).apply_symm_apply]
      cases t i <;> cases reverses (lowerCorners e) i <;> rfl
    · rw [hx,hy]
      funext k
      have h := upper_axis_reindexes e start finish ((lowerToUpper e).symm k)
      simpa using h

/-- An open upper side has at most one lower chart point across its edge. -/
private theorem upper_open_side_neighbor_unique {a b c : ChartPoint} {opposite : Corner}
    (upper : chartParity b.1.val.1 = true) (inside : OpenSide b.2 opposite)
    (first : GluePoints a b) (second : GluePoints c b) : a = c := by
  obtain ⟨e, h1, h2, h3⟩ := upper_open_glue_data inside first
  obtain ⟨d, g1, g2, g3⟩ := upper_open_glue_data inside second
  obtain ⟨edge, single⟩ := Finset.card_eq_one.mp (upper_incidence_card b.1.val.1 opposite upper)
  rw [single,Finset.mem_singleton] at h1 g1
  subst e
  subst d
  apply Sigma.ext (Subtype.ext (h2.trans g2.symm))
  exact heq_of_eq (Subtype.ext (h3.trans g3.symm))

private theorem lower_reversal_parity : ∀ e : Edge,
    parity (reverses (lowerCorners e)) = true := by
  decide +kernel

def retreat (e : Edge)
    (w : FrameAt (chartParity (upperFace e))) : FrameAt (chartParity (lowerFace e)) :=
  ⟨((lowerToUpper e).symm.trans w.val.1,
     fun k => w.val.2 ((lowerToUpper e).symm k) ^^ reverses (lowerCorners e) k), by
    rw [parity_composition,w.property,lower_reversal_parity,upper_phase,lower_phase]
    rfl⟩

theorem advance_retreat (e : Edge) (w : FrameAt (chartParity (upperFace e))) :
    advance e (retreat e w) = w := by
  apply Subtype.ext
  apply Prod.ext
  · ext i
    simp [advance,retreat]
  · funext i
    change ((w.val.2 ((lowerToUpper e).symm (lowerToUpper e i)) ^^
      reverses (lowerCorners e) (lowerToUpper e i)) ^^ reverses (upperCorners e) i) = w.val.2 i
    rw [(lowerToUpper e).symm_apply_apply,lower_upper_flip]
    cases w.val.2 i <;> cases reverses (upperCorners e) i <;> rfl

/-- Every open upper side has a lower neighbor given by the inverse frame
transition on its unique edge. -/
theorem upper_open_side_has_neighbor
    (b : ChartPoint) (opposite : Corner)
    (upper : chartParity b.1.val.1 = true) (inside : OpenSide b.2 opposite) :
    ∃ a : ChartPoint, a ≠ b ∧ GluePoints a b := by
  rcases b with ⟨⟨⟨face,p,t⟩, grade⟩,y⟩
  change chartParity face = true at upper
  obtain ⟨e, ⟨located, _, hy⟩, _⟩ := upper_open_edge_has_unique_incidence face opposite upper y inside
  subst face
  let w : FrameAt (chartParity (upperFace e)) := ⟨(p,t),grade⟩
  let x : PositiveOctant :=
    ⟨fun k => y.val ((lowerToUpper e).symm k), by
      constructor
      · unfold isUnit
        exact (Equiv.sum_comp (lowerToUpper e).symm (fun k => y.val k ^ 2)).trans y.property.1
      · intro k
        exact y.property.2 _⟩
  let start : ℝ := y.val (upperCorners e false)
  let finish : ℝ := y.val (upperCorners e true)
  have hx : x.val = edgeAxis (lowerCorners e) start finish := by
    funext k
    change y.val ((lowerToUpper e).symm k) = _
    rw [hy]
    have result := upper_axis_reindexes e start finish ((lowerToUpper e).symm k)
    simpa using result.symm
  let a : ChartPoint := ⟨⟨(lowerFace e,(retreat e w).val),(retreat e w).property⟩,x⟩
  let u := retreat e w
  have edgeRel : GluePoints a ⟨⟨(upperFace e,(advance e u).val),(advance e u).property⟩,y⟩ :=
    GluePoints.edge e u.val.1 (lowerToUpper e) u.val.2 (reverses (upperCorners e))
      (lower_to_upper_frame e) u.property (advance e u).property x y start finish hx hy
  rw [show advance e u = w from advance_retreat e w] at edgeRel
  refine ⟨a,?_,edgeRel⟩
  intro eq
  have phase := congrArg (fun pt : ChartPoint => chartParity pt.1.val.1) eq
  change chartParity (lowerFace e) = chartParity (upperFace e) at phase
  rw [lower_phase,upper_phase] at phase
  contradiction

theorem glued_face_phases {a b : ChartPoint} (glued : GluePoints a b) :
    chartParity a.1.val.1 = false ∧ chartParity b.1.val.1 = true := by
  cases glued with
  | edge e => exact ⟨lower_phase e,upper_phase e⟩

private theorem upper_neighbor_is_open {a b : ChartPoint} {i : Corner}
    (inside : OpenSide a.2 i) (h : GluePoints a b) :
    ∃ j : Corner, OpenSide b.2 j := by
  obtain ⟨e, _, _, vector⟩ := lower_open_glue_data inside h
  refine ⟨(lowerToUpper e).symm i,?_⟩
  unfold OpenSide
  rw [vector]
  dsimp only
  constructor
  · rw [(lowerToUpper e).apply_symm_apply]
    exact inside.1
  · intro j distinct
    apply inside.2
    intro same
    apply distinct
    exact ((lowerToUpper e).eq_symm_apply).2 same

/-- The glued class of an open-side point consists of exactly its two incident
chart points. It has one representative in each face parity. -/
theorem open_side_class_two_points (a : ChartPoint) (i : Corner)
    (lower : chartParity a.1.val.1 = false) (inside : OpenSide a.2 i) :
    ∃ b : ChartPoint, b ≠ a ∧ GluePoints a b ∧
      ∀ point : ChartPoint,
        Quot.mk GluePoints point = Quot.mk GluePoints a ↔ point = a ∨ point = b := by
  obtain ⟨b,distinct,edge⟩ := lower_open_side_has_neighbor a i lower inside
  obtain ⟨j,upperSide⟩ := upper_neighbor_is_open inside edge
  have upper := (glued_face_phases edge).2
  let marked (x : ChartPoint) : Prop := x = a ∨ x = b
  have marked_stable (x y : ChartPoint) (step : GluePoints x y) : marked x = marked y := by
    obtain ⟨phaseX,phaseY⟩ := glued_face_phases step
    apply propext
    constructor
    · rintro (rfl | rfl)
      · exact Or.inr (lower_open_side_neighbor_unique lower inside step edge)
      · rw [upper] at phaseX
        contradiction
    · rintro (rfl | rfl)
      · rw [lower] at phaseY
        contradiction
      · exact Or.inl (upper_open_side_neighbor_unique upper upperSide step edge)
  let quotientMarked : CompletedFrameSpace → Prop := Quot.lift marked marked_stable
  refine ⟨b,distinct,edge,fun point => ⟨?_,?_⟩⟩
  · intro same
    have here : quotientMarked (Quot.mk GluePoints a) := Or.inl rfl
    rw [← same] at here
    exact here
  · rintro (rfl | rfl)
    · rfl
    · exact (Quot.sound edge).symm

theorem target_open_side_in_chart (point : ChartPoint) (target : UnitSphere)
    (same : inSphere point.1 point.2 = target) (z : Corner)
    (zero : target.val z = 0) (nonzero : ∀ k, k ≠ z → target.val k ≠ 0) :
    OpenSide point.2 (point.1.val.2.1.symm z) := by
  let p := point.1.val.2.1
  let t := point.1.val.2.2
  have point_value (k : Corner) : target.val (p k) = signValue (t k) * point.2.val k := by
    have atK := congrArg (fun y : UnitSphere => y.val (p k)) same.symm
    change _ = signValue (t (p.symm (p k))) * point.2.val (p.symm (p k)) at atK
    rwa [p.symm_apply_apply] at atK
  constructor
  · have h := point_value (p.symm z)
    rw [p.apply_symm_apply,zero] at h
    have nz : signValue (t (p.symm z)) ≠ 0 := by unfold signValue; split <;> norm_num
    exact (mul_eq_zero.mp h.symm).resolve_left nz
  · intro k different vanishes
    have h := point_value k
    rw [vanishes,mul_zero] at h
    have goal : p k ≠ z := fun equal => different ((p.eq_symm_apply).2 equal)
    exact nonzero _ goal h

private def LowerSideFiber (target : UnitSphere) :=
  {point : ChartPoint // chartParity point.1.val.1 = false ∧ inSphere point.1 point.2 = target}

private def liftLowerSide (target : UnitSphere) (point : LowerSideFiber target) :
    {x : CompletedFrameSpace // completedDevelopment x = target} :=
  ⟨Quot.mk GluePoints point.val,point.property.2⟩

/-- Every class over an open target side has exactly one lower chart. This
picks its representative independently of which side was used to approach it. -/
private theorem lower_chart_open_side_equiv (target : UnitSphere) (z : Corner)
    (zero : target.val z = 0) (nonzero : ∀ k, k ≠ z → target.val k ≠ 0) :
    Nonempty (LowerSideFiber target ≃ {x : CompletedFrameSpace // completedDevelopment x = target}) := by
  refine ⟨Equiv.ofBijective (liftLowerSide target) ⟨?_,?_⟩⟩
  · intro a b same
    have qeq := congrArg Subtype.val same
    change Quot.mk GluePoints a.val = Quot.mk GluePoints b.val at qeq
    have inside := target_open_side_in_chart b.val target b.property.2 z zero nonzero
    obtain ⟨c,_,glued,classified⟩ :=
      open_side_class_two_points b.val _ b.property.1 inside
    rcases (classified a.val).1 qeq with samePoint | upperPoint
    · exact Subtype.ext samePoint
    · have phase := a.property.1
      change chartParity a.val.1.val.1 = false at phase
      rw [upperPoint,(glued_face_phases glued).2] at phase
      contradiction
  · rintro ⟨u, image⟩
    induction u using Quot.inductionOn with
    | h b =>
      have same : inSphere b.1 b.2 = target := image
      have inside := target_open_side_in_chart b target same z zero nonzero
      cases phase : chartParity b.1.val.1
      · exact ⟨⟨b,phase,same⟩,rfl⟩
      · obtain ⟨a,_,glued⟩ := upper_open_side_has_neighbor b _ phase inside
        have imageOfLower : inSphere a.1 a.2 = target :=
          (edge_development_agrees a b glued).trans same
        exact ⟨⟨a,(glued_face_phases glued).1,imageOfLower⟩,Subtype.ext (Quot.sound glued)⟩

private def fillEvenSign (absent : Corner) (proposed : Signs) : Signs :=
  fun k => if k = absent then parity proposed else proposed k

private theorem fillEvenSign_parity :
    ∀ absent : Corner, ∀ proposed : Signs, proposed absent = false →
      parity (fillEvenSign absent proposed) = false := by
  decide +kernel

private theorem even_signs_determined_off :
    ∀ absent : Corner, ∀ s t : Signs, parity s = false → parity t = false →
      (∀ k, k ≠ absent → s k = t k) → s = t := by
  decide +kernel

private abbrev LowerSideDescriptor :=
  {f : Face // chartParity f = false} × Equiv.Perm Corner

private def lowerSideDescriptor (target : UnitSphere) (point : LowerSideFiber target) : LowerSideDescriptor :=
  (⟨point.val.1.val.1,point.property.1⟩,point.val.1.val.2.1)

private noncomputable def lowerSidePoint (target : UnitSphere) (z : Corner)
    (zero : target.val z = 0) (data : LowerSideDescriptor) : LowerSideFiber target := by
  let p := data.2
  let absent := p.symm z
  let proposed : Signs := fun k => axisSigns target (p k)
  let sign := fillEvenSign absent proposed
  let x : Corner → ℝ := fun k => |target.val (p k)|
  have blank : proposed absent = false := by
    change axisSigns target (p (p.symm z)) = false
    simp [axisSigns,zero]
  have phase : parity sign = chartParity data.1.val :=
    (fillEvenSign_parity absent proposed blank).trans data.1.property.symm
  have length : isUnit x := by
    unfold isUnit
    have norm := target.property
    unfold isUnit at norm
    simpa only [x,sq_abs] using (Equiv.sum_comp p (fun k => target.val k ^ 2)).trans norm
  refine ⟨⟨⟨(data.1.val,p,sign),phase⟩,⟨x,length,fun k => abs_nonneg _⟩⟩,data.1.property,?_⟩
  apply Subtype.ext
  funext k
  change signValue (sign (p.symm k)) * |target.val (p (p.symm k))| = target.val k
  rw [p.apply_symm_apply]
  by_cases isZero : k = z
  · simp [isZero,zero]
  · have other : p.symm k ≠ absent := fun eq => isZero (p.symm.injective eq)
    have exactSign : sign (p.symm k) = axisSigns target k := by
      change (if p.symm k = absent then parity proposed else axisSigns target (p (p.symm k))) = _
      simp [other]
    rw [exactSign]
    by_cases negative : target.val k < 0
    · simp [axisSigns,signValue,negative,abs_of_neg negative]
    · simp [axisSigns,signValue,negative,abs_of_nonneg (le_of_not_gt negative)]

private theorem edge_point_signs {target : UnitSphere} (w : LowerSideFiber target)
    (z : Corner) (zero : target.val z = 0) (nonzero : ∀ k, k ≠ z → target.val k ≠ 0) :
    w.val.1.val.2.2 = fillEvenSign (w.val.1.val.2.1.symm z)
      (fun k => axisSigns target (w.val.1.val.2.1 k)) := by
  let p := w.val.1.val.2.1
  let t := w.val.1.val.2.2
  let x := w.val.2
  let proposed : Signs := fun k => axisSigns target (p k)
  have blank : proposed (p.symm z) = false := by
    change axisSigns target (p (p.symm z)) = false
    simp [axisSigns,zero]
  apply even_signs_determined_off (p.symm z) t (fillEvenSign (p.symm z) proposed)
  · exact w.val.1.property.trans w.property.1
  · exact fillEvenSign_parity _ _ blank
  · intro k different
    have target_nonzero : target.val (p k) ≠ 0 :=
      nonzero _ (fun eq => different ((p.eq_symm_apply).2 eq))
    have h := congrFun (congrArg Subtype.val w.property.2) (p k)
    change signValue (t (p.symm (p k))) * x.val (p.symm (p k)) = target.val (p k) at h
    rw [p.symm_apply_apply] at h
    have positive : 0 < x.val k := by
      apply lt_of_le_of_ne (x.property.2 k)
      intro eq
      rw [← eq,mul_zero] at h
      exact target_nonzero h.symm
    change t k = ite (k = p.symm z) (parity proposed) (axisSigns target (p k))
    rw [ite_eq_right different]
    cases ht : t k
    · have hn : ¬ target.val (p k) < 0 := by
        rw [← h,ht]
        simpa [signValue] using (not_lt_of_ge positive.le)
      simp [axisSigns,hn]
    · have hn : target.val (p k) < 0 := by
        rw [← h,ht]
        simpa [signValue] using neg_neg_of_pos positive
      simp [axisSigns,hn]

private noncomputable def lowerSideChartEquiv (target : UnitSphere) (z : Corner)
    (zero : target.val z = 0) (nonzero : ∀ k, k ≠ z → target.val k ≠ 0) :
    LowerSideFiber target ≃ LowerSideDescriptor where
  toFun := lowerSideDescriptor target
  invFun := lowerSidePoint target z zero
  left_inv w := by
    have sameChart : (lowerSidePoint target z zero (lowerSideDescriptor target w)).val.1 = w.val.1 := by
      apply Subtype.ext
      exact Prod.ext rfl (Prod.ext rfl (edge_point_signs w z zero nonzero).symm)
    generalize invDef : lowerSidePoint target z zero (lowerSideDescriptor target w) = inv at sameChart
    obtain ⟨⟨a,x⟩,phaseX,hx⟩ := inv
    obtain ⟨⟨b,y⟩,phaseY,hy⟩ := w
    change a = b at sameChart
    subst b
    have eq : x = y := chart_coordinate_injective a (hx.trans hy.symm)
    subst y
    rfl
  right_inv data := Prod.ext (Subtype.ext rfl) rfl

private theorem lower_side_descriptor_card : Fintype.card LowerSideDescriptor = 24 := by
  decide +kernel

/-- The developing map has exactly twenty-four points above each open side
of the signed octants. -/
private theorem spherical_open_side_degree (target : UnitSphere) (z : Corner)
    (zero : target.val z = 0) (nonzero : ∀ k, k ≠ z → target.val k ≠ 0) :
    Nonempty ({x : CompletedFrameSpace // completedDevelopment x = target} ≃ Fin 24) := by
  obtain ⟨lower⟩ := lower_chart_open_side_equiv target z zero nonzero
  exact ⟨lower.symm.trans ((lowerSideChartEquiv target z zero nonzero).trans
    ((Fintype.equivFin LowerSideDescriptor).trans (finCongr lower_side_descriptor_card)))⟩

/-- A developed signed-axis point can only come from the corresponding
corner of its chart, with the prescribed axis sign. -/
theorem axis_preimage_is_chart_corner (chart : ReachableChart) (point : PositiveOctant)
    (axis : Corner) (sign : Bool) (image : inSphere chart point = signedUnit axis sign) :
    point = cornerUnit (chart.val.2.1.symm axis) ∧ chart.val.2.2 (chart.val.2.1.symm axis) = sign := by
  let p := chart.val.2.1
  let t := chart.val.2.2
  let corner := p.symm axis
  have coordinate (k : Corner) : signValue (t k) * point.val k =
      if p k = axis then signValue sign else 0 := by
    have h := congrArg (fun y : UnitSphere => y.val (p k)) image
    change signValue (t (p.symm (p k))) * point.val (p.symm (p k)) = _ at h
    rwa [p.symm_apply_apply] at h
  have sameSign : t corner = sign := by
    have h := coordinate corner
    rw [p.apply_symm_apply,ite_eq_left rfl] at h
    have nx := point.property.2 corner
    cases a : t corner <;> cases sign <;> simp [signValue,a] at h ⊢ <;> linarith
  refine ⟨?_,sameSign⟩
  apply Subtype.ext
  funext k
  change point.val k = if k = corner then 1 else 0
  by_cases here : k = corner
  · subst k
    rw [ite_eq_left rfl]
    have h := coordinate corner
    rw [p.apply_symm_apply,ite_eq_left rfl,sameSign] at h
    cases sign <;> simp [signValue] at h <;> linarith
  · rw [ite_eq_right here]
    have off : p k ≠ axis := fun eq => here ((p.eq_symm_apply).2 eq)
    have h := coordinate k
    rw [ite_eq_right off] at h
    have mulLeft : signValue (t k) ≠ 0 := by
      unfold signValue
      split <;> norm_num
    exact (mul_eq_zero.mp h).resolve_left mulLeft

private theorem remaining_corner :
    ∀ i j : Corner, i ≠ j →
      let rest := transverse (fun right => if right then j else i)
      ∀ k : Corner, k ≠ rest → k = i ∨ k = j := by
  decide +kernel

theorem two_zero_coordinates_force_axis (target : UnitSphere)
    (i j : Corner) (different : i ≠ j) (one : target.val i = 0) (two : target.val j = 0) :
    ∃ axis : Corner, ∃ sign : Bool, target = signedUnit axis sign := by
  let axis := transverse (fun right => if right then j else i)
  have zero_off (k : Corner) (apart : k ≠ axis) : target.val k = 0 := by
    rcases remaining_corner i j different k apart with rfl | rfl
    · exact one
    · exact two
  have square : target.val axis ^ 2 = 1 := by
    have h := target.property
    unfold isUnit at h
    rw [Finset.sum_eq_single axis] at h
    · exact h
    · intro k _ apart
      simp [zero_off k apart]
    · simp
  have factor : (target.val axis - 1) * (target.val axis + 1) = 0 := by nlinarith
  have one_or_minus : target.val axis = 1 ∨ target.val axis = -1 := by
    rcases mul_eq_zero.mp factor with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  obtain ⟨sign, atAxis⟩ : ∃ sign : Bool, target.val axis = signValue sign := by
    rcases one_or_minus with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  refine ⟨axis, sign, Subtype.ext (funext fun k => ?_)⟩
  change target.val k = if k = axis then signValue sign else 0
  by_cases same : k = axis
  · subst k
    simpa using atAxis
  · rw [ite_eq_right same]
    exact zero_off k same

/-- Every point away from the six signed coordinate axes has a developing
fiber of cardinality twenty-four, including points lying on chart seams. -/
theorem spherical_off_axis_degree (target : UnitSphere)
    (regular : ∀ axis sign, target ≠ signedUnit axis sign) :
    Nonempty ({x : CompletedFrameSpace // completedDevelopment x = target} ≃ Fin 24) := by
  by_cases zero : ∃ k, target.val k = 0
  · obtain ⟨z,hz⟩ := zero
    apply spherical_open_side_degree target z hz
    intro k apart zeroAt
    obtain ⟨axis,sign,h⟩ := two_zero_coordinates_force_axis target k z apart zeroAt hz
    exact regular axis sign h
  · exact spherical_open_octant_degree target (fun k hk => zero ⟨k,hk⟩)

end D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopment
