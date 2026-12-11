/- GID: D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SphericalSurfaceSeam
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Each open seam develops homeomorphically onto an open sphere panel. -/

import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalCompletedSurface
import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalCyclicLinks
import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalOctantGluing
import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalVertexCaps
import Mathlib.Topology.Piecewise

/-! Each open seam develops homeomorphically onto an open sphere panel. -/

namespace D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopment

open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.CellGluing
open Set

def NearSide (ends : Bool → Corner) (x : PositiveOctant) : Prop :=
  ∀ b : Bool, 0 < x.val (ends b)

private theorem open_near_side (ends : Bool → Corner) :
    IsOpen ({x : PositiveOctant | NearSide ends x} : Set PositiveOctant) := by
  have part (b : Bool) : IsOpen ({x : PositiveOctant | 0 < x.val (ends b)} : Set PositiveOctant) :=
    isOpen_lt continuous_const
      ((continuous_apply (A := fun _ : Corner => ℝ) (ends b)).comp continuous_subtype_val)
  have both : ({x : PositiveOctant | NearSide ends x} : Set PositiveOctant) =
      {x | 0 < x.val (ends false)} ∩ {x | 0 < x.val (ends true)} := by
    ext x
    change (∀ b : Bool, 0 < x.val (ends b)) ↔ _
    simp
  rw [both]
  exact (part false).inter (part true)

theorem lower_upper_transverse :
    ∀ e, lowerToUpper e (transverse (upperCorners e)) = transverse (lowerCorners e) := by
  decide +kernel

theorem lower_upper_matched_endpoint (e : Edge) (b : Bool) :
    lowerToUpper e (upperCorners e b) = lowerCorners e b :=
  (selected_step_keeps_ends e (lowerToUpper e) (reverses (upperCorners e)) (lower_to_upper_frame e) b).1

private theorem lower_regular_boundary (e : Edge) (x : PositiveOctant)
    (near : NearSide (lowerCorners e) x) (zero : x.val (transverse (lowerCorners e)) = 0) :
    OpenSide x (transverse (lowerCorners e)) := by
  constructor
  · exact zero
  · intro i different
    rcases lower_endpoints_and_transverse e i with rfl | rfl | rfl
    · exact (near false).ne'
    · exact (near true).ne'
    · exact (different rfl).elim

/-- An open point of the chosen edge has the two actual chart coordinates
related by the canonical edge permutation. -/
private theorem selected_regular_arc_glues (e : Edge) (w : FrameAt (chartParity (lowerFace e)))
    (x : PositiveOctant) (near : NearSide (lowerCorners e) x)
    (zero : x.val (transverse (lowerCorners e)) = 0) :
    GluePoints ⟨chartAt (lowerFace e) w,x⟩
      ⟨chartAt (upperFace e) (advance e w),renameOctant (lowerToUpper e) x⟩ := by
  let first := x.val (lowerCorners e false)
  let last := x.val (lowerCorners e true)
  have hx : x.val = edgeAxis (lowerCorners e) first last :=
    side_values _ _ (edge_endpoints_distinct.1 e).symm (lower_endpoints_and_transverse e)
      (lower_regular_boundary e x near zero)
  have hy : (renameOctant (lowerToUpper e) x).val = edgeAxis (upperCorners e) first last := by
    funext i
    change x.val (lowerToUpper e i) = _
    rw [hx]
    exact upper_axis_reindexes e first last i
  exact GluePoints.edge e w.val.1 (lowerToUpper e) w.val.2 (reverses (upperCorners e))
    (lower_to_upper_frame e) w.property (advance e w).property x _ first last hx hy

private theorem upper_near_of_lower_near (e : Edge) {x : PositiveOctant}
    (inside : NearSide (lowerCorners e) x) :
    NearSide (upperCorners e) (renameOctant (lowerToUpper e) x) := by
  intro b
  change 0 < x.val ((lowerToUpper e) (upperCorners e b))
  rw [lower_upper_matched_endpoint]
  exact inside b

private theorem lower_near_of_upper_near (e : Edge) {x : PositiveOctant}
    (inside : NearSide (upperCorners e) x) :
    NearSide (lowerCorners e) (renameOctant (lowerToUpper e).symm x) := by
  intro b
  change 0 < x.val ((lowerToUpper e).symm (lowerCorners e b))
  rw [← lower_upper_matched_endpoint e b,Equiv.symm_apply_apply]
  exact inside b

private theorem renameOctant_inversion (p : Equiv.Perm Corner) (x : PositiveOctant) :
    renameOctant p (renameOctant p.symm x) = x := by
  apply Subtype.ext
  funext k
  change x.val (p.symm (p k)) = _
  rw [p.symm_apply_apply]

private theorem selected_regular_arc_glues_from_upper (e : Edge) (w : FrameAt (chartParity (lowerFace e)))
    (y : PositiveOctant) (inside : NearSide (upperCorners e) y)
    (zero : y.val (transverse (upperCorners e)) = 0) :
    GluePoints ⟨chartAt (lowerFace e) w,renameOctant (lowerToUpper e).symm y⟩
      ⟨chartAt (upperFace e) (advance e w),y⟩ := by
  have pulledZero : (renameOctant (lowerToUpper e).symm y).val (transverse (lowerCorners e)) = 0 := by
    change y.val ((lowerToUpper e).symm (transverse (lowerCorners e))) = 0
    rw [← lower_upper_transverse e,Equiv.symm_apply_apply]
    exact zero
  have glued := selected_regular_arc_glues e w (renameOctant (lowerToUpper e).symm y)
    (lower_near_of_upper_near e inside) pulledZero
  rwa [renameOctant_inversion] at glued

private abbrev firstSeamChart (e : Edge) (w : FrameAt (chartParity (lowerFace e))) :=
  chartAt (lowerFace e) w

private abbrev secondSeamChart (e : Edge) (w : FrameAt (chartParity (lowerFace e))) :=
  chartAt (upperFace e) (advance e w)

def seamRegionRaw (e : Edge) (w : FrameAt (chartParity (lowerFace e))) : Set ChartPoint :=
  {x | (x.1 = firstSeamChart e w ∧ NearSide (lowerCorners e) x.2) ∨
    (x.1 = secondSeamChart e w ∧ NearSide (upperCorners e) x.2)}

def seamRegion (e : Edge) (w : FrameAt (chartParity (lowerFace e))) : Set CompletedFrameSpace :=
  Quot.mk GluePoints '' seamRegionRaw e w

theorem first_seam_membership (e : Edge) (w : FrameAt (chartParity (lowerFace e)))
    (x : PositiveOctant) (near : NearSide (lowerCorners e) x) (point : ChartPoint)
    (same : Quot.mk GluePoints point = Quot.mk GluePoints ⟨firstSeamChart e w,x⟩) :
    point ∈ seamRegionRaw e w := by
  let a : ChartPoint := ⟨firstSeamChart e w,x⟩
  have low : chartParity a.1.val.1 = false := lower_phase e
  by_cases zero : x.val (transverse (lowerCorners e)) = 0
  · let b : ChartPoint := ⟨secondSeamChart e w,renameOctant (lowerToUpper e) x⟩
    have side : OpenSide a.2 (transverse (lowerCorners e)) := lower_regular_boundary e x near zero
    have edge : GluePoints a b := selected_regular_arc_glues e w x near zero
    obtain ⟨other,_different,otherEdge,classified⟩ := open_side_class_two_points a _ low side
    have otherIsB : other = b := lower_open_side_neighbor_unique low side otherEdge edge
    rw [otherIsB] at classified
    rcases (classified point).mp same with h | h
    · rw [h]
      exact Or.inl ⟨rfl,near⟩
    · rw [h]
      exact Or.inr ⟨rfl,upper_near_of_lower_near e near⟩
  · have full : ChartInterior a := by
      intro i
      rcases lower_endpoints_and_transverse e i with rfl | rfl | rfl
      · exact (near false).ne'
      · exact (near true).ne'
      · exact zero
    have equal := interior_chart_point_injective a point full same.symm
    rw [← equal]
    exact Or.inl ⟨rfl,near⟩

theorem second_seam_membership (e : Edge) (w : FrameAt (chartParity (lowerFace e)))
    (x : PositiveOctant) (near : NearSide (upperCorners e) x) (point : ChartPoint)
    (same : Quot.mk GluePoints point = Quot.mk GluePoints ⟨secondSeamChart e w,x⟩) :
    point ∈ seamRegionRaw e w := by
  let a : ChartPoint := ⟨secondSeamChart e w,x⟩
  by_cases zero : x.val (transverse (upperCorners e)) = 0
  · have glued := selected_regular_arc_glues_from_upper e w x near zero
    exact first_seam_membership e w _ (lower_near_of_upper_near e near) point
      (same.trans (Quot.sound glued).symm)
  · have full : ChartInterior a := by
      intro i
      rcases upper_endpoints_and_transverse e i with rfl | rfl | rfl
      · exact (near false).ne'
      · exact (near true).ne'
      · exact zero
    have equal := interior_chart_point_injective a point full same.symm
    rw [← equal]
    exact Or.inr ⟨rfl,near⟩

private theorem seam_region_raw_open (e : Edge) (w : FrameAt (chartParity (lowerFace e))) :
    IsOpen (seamRegionRaw e w) := by
  let lo (x : PositiveOctant) : ChartPoint := ⟨firstSeamChart e w,x⟩
  let up (x : PositiveOctant) : ChartPoint := ⟨secondSeamChart e w,x⟩
  have loOpen : IsOpenMap lo :=
    @isOpenMap_sigmaMk ReachableChart (fun _ => PositiveOctant) _ (firstSeamChart e w)
  have upOpen : IsOpenMap up :=
    @isOpenMap_sigmaMk ReachableChart (fun _ => PositiveOctant) _ (secondSeamChart e w)
  have union : seamRegionRaw e w = lo '' {x | NearSide (lowerCorners e) x} ∪
      up '' {x | NearSide (upperCorners e) x} := by
    ext point
    obtain ⟨chart,x⟩ := point
    constructor
    · intro lowerOrUpper
      rcases lowerOrUpper with ⟨rfl,h⟩ | ⟨rfl,h⟩
      · exact Or.inl ⟨x,h,rfl⟩
      · exact Or.inr ⟨x,h,rfl⟩
    · rintro (⟨y,near,equal⟩ | ⟨y,near,equal⟩)
      · cases equal
        exact Or.inl ⟨rfl,near⟩
      · cases equal
        exact Or.inr ⟨rfl,near⟩
  rw [union]
  exact (loOpen _ (open_near_side _)).union (upOpen _ (open_near_side _))

/-- The two incident open face portions form a genuine open neighborhood of
their shared open edge in the completed spherical space. -/
theorem seam_region_open (e : Edge) (w : FrameAt (chartParity (lowerFace e))) :
    IsOpen (seamRegion e w) := by
  rw [← isQuotientMap_quot_mk.isOpen_preimage]
  have saturates : (Quot.mk GluePoints) ⁻¹' seamRegion e w = seamRegionRaw e w := by
    ext point
    constructor
    · rintro ⟨⟨chart,x⟩,near,same⟩
      rcases near with ⟨rfl,h⟩ | ⟨rfl,h⟩
      · exact first_seam_membership e w x h point same.symm
      · exact second_seam_membership e w x h point same.symm
    · intro h
      exact ⟨point,h,rfl⟩
  rw [saturates]
  exact seam_region_raw_open e w

private theorem lower_reversal_exactly_transverse :
    ∀ (e : Edge) (k : Corner), reverses (lowerCorners e) k =
      decide (k = transverse (lowerCorners e)) := by
  decide +kernel

private theorem signValue_flips (sign flip : Bool) :
    signValue (sign ^^ flip) = if flip then -signValue sign else signValue sign := by
  cases sign <;> cases flip <;> norm_num [signValue]

/-- In a pair of incident developed charts the two edge coordinates agree.
The third developed coordinate is reflected. -/
private theorem developed_two_chart_reflection (e : Edge) (w : FrameAt (chartParity (lowerFace e)))
    (x : PositiveOctant) (k : Corner) :
    let q := lowerToUpper e
    let lower := inSphere (chartAt (lowerFace e) w) x
    let upper := inSphere (chartAt (upperFace e) (advance e w)) (renameOctant q x)
    if k = w.val.1 (transverse (lowerCorners e)) then upper.val k = -lower.val k
      else upper.val k = lower.val k := by
  dsimp only
  let q := lowerToUpper e
  let p := w.val.1
  let t := w.val.2
  let l := p.symm k
  have inverse : (q.trans p).symm k = q.symm l := rfl
  have rev : reverses (upperCorners e) (q.symm l) = reverses (lowerCorners e) l := by
    have checked := lower_upper_flip e (q.symm l)
    rw [q.apply_symm_apply] at checked
    exact checked.symm
  change if k = p (transverse (lowerCorners e)) then
    signValue (t (q ((q.trans p).symm k)) ^^ reverses (upperCorners e) ((q.trans p).symm k)) *
      x.val (q ((q.trans p).symm k)) = -(signValue (t l) * x.val l)
    else signValue (t (q ((q.trans p).symm k)) ^^ reverses (upperCorners e) ((q.trans p).symm k)) *
      x.val (q ((q.trans p).symm k)) = signValue (t l) * x.val l
  rw [inverse,q.apply_symm_apply,rev,lower_reversal_exactly_transverse,signValue_flips]
  by_cases h : k = p (transverse (lowerCorners e))
  · have eq : l = transverse (lowerCorners e) := p.symm_apply_eq.mpr h
    simp [h,eq]
  · have neq : l ≠ transverse (lowerCorners e) := fun eq => h (p.symm_apply_eq.mp eq)
    simp [h,neq]

private def seamCoordinate {phase : Bool} (w : FrameAt phase) (j : Corner) (s : UnitSphere) : ℝ :=
  signValue (w.val.2 j) * s.val (w.val.1 j)

private theorem seam_coordinate_continuous {phase : Bool} (w : FrameAt phase) (j : Corner) :
    Continuous (seamCoordinate w j) :=
  continuous_const.mul ((continuous_apply (A := fun _ : Corner => ℝ) _).comp continuous_subtype_val)

private def seamTarget (e : Edge) (w : FrameAt (chartParity (lowerFace e))) : Set UnitSphere :=
  {s | ∀ b : Bool, 0 < seamCoordinate w (lowerCorners e b) s}

private theorem seam_target_open (e : Edge) (w : FrameAt (chartParity (lowerFace e))) :
    IsOpen (seamTarget e w) := by
  have eq : seamTarget e w =
      {s | 0 < seamCoordinate w (lowerCorners e false) s} ∩
      {s | 0 < seamCoordinate w (lowerCorners e true) s} := by
    ext s
    change (∀ b : Bool, 0 < seamCoordinate w (lowerCorners e b) s) ↔ _
    simp
  rw [eq]
  exact (isOpen_lt continuous_const (seam_coordinate_continuous _ _)).inter
    (isOpen_lt continuous_const (seam_coordinate_continuous _ _))

private noncomputable def seamOctant {phase : Bool} (w : FrameAt phase) (s : UnitSphere) :
    PositiveOctant :=
  ⟨fun j => |seamCoordinate w j s|, by
    constructor
    · unfold isUnit
      have signed (j : Corner) : seamCoordinate w j s ^ 2 =
          s.val (w.val.1 j) ^ 2 := by
        unfold seamCoordinate
        cases w.val.2 j <;> simp [signValue]
      simpa only [← abs_mul, sq_abs, signed] using
        (Equiv.sum_comp w.val.1 (fun j => s.val j ^ 2)).trans s.property
    · exact fun j => abs_nonneg _⟩

private theorem seam_octant_continuous {phase : Bool} (w : FrameAt phase) :
    Continuous (seamOctant w) := by
  exact (continuous_pi fun j => (seam_coordinate_continuous w j).abs).subtype_mk _

private theorem normalized_lower (e : Edge) (w : FrameAt (chartParity (lowerFace e)))
    (x : PositiveOctant) (j : Corner) :
    seamCoordinate w j (inSphere (firstSeamChart e w) x) = x.val j := by
  change signValue (w.val.2 j) *
    (signValue (w.val.2 (w.val.1.symm (w.val.1 j))) * x.val (w.val.1.symm (w.val.1 j))) = x.val j
  rw [Equiv.symm_apply_apply]
  cases w.val.2 j <;> simp [signValue]

private theorem normalized_upper (e : Edge) (w : FrameAt (chartParity (lowerFace e)))
    (x : PositiveOctant) (j : Corner) :
    seamCoordinate w j (inSphere (secondSeamChart e w) (renameOctant (lowerToUpper e) x)) =
      if j = transverse (lowerCorners e) then -x.val j else x.val j := by
  have reflected := developed_two_chart_reflection e w x (w.val.1 j)
  simp only [Equiv.apply_eq_iff_eq] at reflected
  by_cases h : j = transverse (lowerCorners e)
  · rw [ite_eq_left h] at reflected ⊢
    have signed := normalized_lower e w x j
    unfold seamCoordinate at signed ⊢
    rw [reflected,mul_neg,signed]
  · rw [ite_eq_right h] at reflected ⊢
    unfold seamCoordinate
    rw [reflected]
    exact normalized_lower e w x j

private theorem seam_coordinates_injective {phase : Bool} (w : FrameAt phase) :
    Function.Injective (fun s : UnitSphere => fun j => seamCoordinate w j s) := by
  intro s t equal
  apply Subtype.ext
  funext k
  obtain ⟨j,rfl⟩ := w.val.1.surjective k
  have atJ := congrFun equal j
  unfold seamCoordinate at atJ
  cases h : w.val.2 j <;> simpa [h,signValue] using atJ

private theorem pulled_near (e : Edge) (w : FrameAt (chartParity (lowerFace e)))
    (s : seamTarget e w) : NearSide (lowerCorners e) (seamOctant w s.val) := by
  intro b
  change 0 < |seamCoordinate w (lowerCorners e b) s.val|
  rw [abs_of_pos (s.property b)]
  exact s.property b

private def lowerSeamPoint (e : Edge) (w : FrameAt (chartParity (lowerFace e)))
    (x : PositiveOctant) : CompletedFrameSpace :=
  Quot.mk GluePoints ⟨firstSeamChart e w,x⟩

private def upperSeamPoint (e : Edge) (w : FrameAt (chartParity (lowerFace e)))
    (x : PositiveOctant) : CompletedFrameSpace :=
  Quot.mk GluePoints ⟨secondSeamChart e w,renameOctant (lowerToUpper e) x⟩

private noncomputable def seamPullback (e : Edge) (w : FrameAt (chartParity (lowerFace e)))
    (s : seamTarget e w) : CompletedFrameSpace :=
  if 0 ≤ seamCoordinate w (transverse (lowerCorners e)) s.val then
    lowerSeamPoint e w (seamOctant w s.val)
  else upperSeamPoint e w (seamOctant w s.val)

private theorem seam_pullback_continuous (e : Edge) (w : FrameAt (chartParity (lowerFace e))) :
    Continuous (seamPullback e w) := by
  let x : seamTarget e w → PositiveOctant := fun s => seamOctant w s.val
  have hx : Continuous x := (seam_octant_continuous w).comp continuous_subtype_val
  have lower : Continuous (fun s => lowerSeamPoint e w (x s)) :=
    (continuous_quot_mk.comp (continuous_sigmaMk (i := firstSeamChart e w))).comp hx
  have upper : Continuous (fun s => upperSeamPoint e w (x s)) :=
    (continuous_quot_mk.comp (continuous_sigmaMk (i := secondSeamChart e w))).comp
      ((rename_octahedron_continuous _).comp hx)
  apply Continuous.if_le lower upper continuous_const
    ((seam_coordinate_continuous _ _).comp continuous_subtype_val)
  intro s zero
  exact Quot.sound (selected_regular_arc_glues e w (x s) (pulled_near e w s) (by
    change |seamCoordinate w (transverse (lowerCorners e)) s.val| = 0
    change 0 = seamCoordinate w (transverse (lowerCorners e)) s.val at zero
    rw [← zero,abs_zero]))

private theorem seam_pullback_in_region (e : Edge) (w : FrameAt (chartParity (lowerFace e)))
    (s : seamTarget e w) : seamPullback e w s ∈ seamRegion e w := by
  unfold seamPullback
  split
  · exact ⟨⟨firstSeamChart e w,seamOctant w s.val⟩,Or.inl ⟨rfl,pulled_near e w s⟩,rfl⟩
  · exact ⟨⟨secondSeamChart e w,renameOctant (lowerToUpper e) (seamOctant w s.val)⟩,
      Or.inr ⟨rfl,upper_near_of_lower_near e (pulled_near e w s)⟩,rfl⟩

private theorem seam_development_in_target (e : Edge) (w : FrameAt (chartParity (lowerFace e)))
    (x : seamRegion e w) : completedDevelopment x.val ∈ seamTarget e w := by
  obtain ⟨⟨chart,point⟩,mem,equal⟩ := x.property
  intro b
  rw [← equal]
  rcases mem with ⟨rfl,near⟩ | ⟨rfl,near⟩
  · change 0 < seamCoordinate w (lowerCorners e b) (inSphere (firstSeamChart e w) point)
    rw [normalized_lower]
    exact near b
  · change 0 < seamCoordinate w (lowerCorners e b) (inSphere (secondSeamChart e w) point)
    rw [← renameOctant_inversion (lowerToUpper e) point,normalized_upper,
      ite_eq_right (by
        intro same
        cases b
        · exact (lower_transverse_off_ends e).1 same.symm
        · exact (lower_transverse_off_ends e).2 same.symm)]
    exact lower_near_of_upper_near e near b

private theorem right_seam_inverse (e : Edge) (w : FrameAt (chartParity (lowerFace e)))
    (s : seamTarget e w) : completedDevelopment (seamPullback e w s) = s.val := by
  apply seam_coordinates_injective w
  funext j
  let k := transverse (lowerCorners e)
  have near (diff : j ≠ k) : 0 ≤ seamCoordinate w j s.val := by
    rcases lower_endpoints_and_transverse e j with rfl | rfl | rfl
    · exact (s.property false).le
    · exact (s.property true).le
    · exact (diff rfl).elim
  unfold seamPullback
  split
  · rename_i positive
    change seamCoordinate w j (inSphere (firstSeamChart e w) (seamOctant w s.val)) = _
    rw [normalized_lower]
    change |seamCoordinate w j s.val| = _
    by_cases h : j = k
    · subst j
      exact abs_of_nonneg positive
    · exact abs_of_nonneg (near h)
  · rename_i negative
    change seamCoordinate w j
      (inSphere (secondSeamChart e w) (renameOctant (lowerToUpper e) (seamOctant w s.val))) = _
    rw [normalized_upper]
    by_cases h : j = k
    · rw [ite_eq_left h]
      subst j
      change -|seamCoordinate w k s.val| = _
      rw [abs_of_neg (lt_of_not_ge negative),neg_neg]
    · rw [ite_eq_right h]
      exact abs_of_nonneg (near h)

private theorem left_seam_inverse (e : Edge) (w : FrameAt (chartParity (lowerFace e)))
    (x : seamRegion e w) :
    seamPullback e w ⟨completedDevelopment x.val,seam_development_in_target e w x⟩ = x.val := by
  obtain ⟨⟨chart,point⟩,mem,equal⟩ := x.property
  let k := transverse (lowerCorners e)
  rcases mem with ⟨rfl,near⟩ | ⟨rfl,near⟩
  · have developed : completedDevelopment x.val = inSphere (firstSeamChart e w) point := by
      rw [← equal]
      rfl
    have pulled : seamOctant w (completedDevelopment x.val) = point := by
      apply Subtype.ext
      funext j
      change |seamCoordinate w j (completedDevelopment x.val)| = point.val j
      rw [developed,normalized_lower,abs_of_nonneg (point.property.2 j)]
    have positive : 0 ≤ seamCoordinate w k (completedDevelopment x.val) := by
      rw [developed,normalized_lower]
      exact point.property.2 k
    change (if 0 ≤ seamCoordinate w k (completedDevelopment x.val) then
      lowerSeamPoint e w (seamOctant w (completedDevelopment x.val))
      else upperSeamPoint e w (seamOctant w (completedDevelopment x.val))) = x.val
    rw [ite_eq_left positive,pulled]
    exact equal
  · let lower := renameOctant (lowerToUpper e).symm point
    have renamed : renameOctant (lowerToUpper e) lower = point :=
      renameOctant_inversion (lowerToUpper e) point
    have developed : completedDevelopment x.val =
        inSphere (secondSeamChart e w) (renameOctant (lowerToUpper e) lower) := by
      rw [← equal,renamed]
      rfl
    have pulled : seamOctant w (completedDevelopment x.val) = lower := by
      apply Subtype.ext
      funext j
      change |seamCoordinate w j (completedDevelopment x.val)| = lower.val j
      rw [developed,normalized_upper]
      split <;> simp [abs_of_nonneg (lower.property.2 j)]
    have signed : seamCoordinate w k (completedDevelopment x.val) = -lower.val k := by
      rw [developed,normalized_upper,ite_eq_left rfl]
    have upperPoint : upperSeamPoint e w lower = x.val := by
      unfold upperSeamPoint
      rw [renamed]
      exact equal
    change (if 0 ≤ seamCoordinate w k (completedDevelopment x.val) then
      lowerSeamPoint e w (seamOctant w (completedDevelopment x.val))
      else upperSeamPoint e w (seamOctant w (completedDevelopment x.val))) = x.val
    rw [pulled,signed]
    split
    · rename_i nonnegative
      have zero : lower.val k = 0 := le_antisymm (by linarith) (lower.property.2 k)
      exact (Quot.sound (selected_regular_arc_glues e w lower
        (lower_near_of_upper_near e near) zero)).trans upperPoint
    · exact upperPoint

/-- Development is a homeomorphism from an open two-chart neighborhood of
any regular edge to an open neighborhood of its developed image. -/
private noncomputable def regularSeamHomeomorphism (e : Edge) (w : FrameAt (chartParity (lowerFace e))) :
    seamRegion e w ≃ₜ seamTarget e w where
  toFun x := ⟨completedDevelopment x.val,seam_development_in_target e w x⟩
  invFun s := ⟨seamPullback e w s,seam_pullback_in_region e w s⟩
  left_inv x := Subtype.ext (left_seam_inverse e w x)
  right_inv s := Subtype.ext (right_seam_inverse e w s)
  continuous_toFun := (continuous_completed_development.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (seam_pullback_continuous e w).subtype_mk _

theorem regular_seam_development_is_local_homeomorphism (e : Edge)
    (w : FrameAt (chartParity (lowerFace e))) :
    IsOpen (seamRegion e w) ∧ IsOpen (seamTarget e w) ∧
      ∃ h : seamRegion e w ≃ₜ seamTarget e w,
        ∀ x, (h x).val = completedDevelopment x.val :=
  ⟨seam_region_open e w,seam_target_open e w,regularSeamHomeomorphism e w,fun _ => rfl⟩

end D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopment
