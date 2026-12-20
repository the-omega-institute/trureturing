/- GID: D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SphericalOctantGluing
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Actual spherical chart frames and their edge gluing. -/

import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.DevelopingTransport
import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopingHolonomy
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Quot
import Mathlib.Tactic
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Constructions
import Mathlib.Topology.Instances.AddCircle.Real

/-! Actual spherical chart frames and their edge gluing. -/

namespace D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopment

open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.CellGluing
open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.DevelopingTransport
open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopingHolonomy (act_comp developed forget_sheet parity parity_composition path_acts signedPerm tetrahedron_origin turnAbout zeroSigns zero_act)

open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopingHolonomy (baseFollow base_link_frame base_link_order_two closed_frames_iff_even
  EvenFrame card_evenFrame)

open Set

private theorem halfTurn_even : ∀ (center : Corner) (s : Signs),
    parity (turnAbout center s) = parity s := by
  decide +kernel

def secondAxis (center : Corner) : Corner := center+1

private theorem secondAxis_ne (center : Corner) : secondAxis center ≠ center := by
  fin_cases center <;> decide

abbrev SignedAxis := Corner × Bool

def chartParity (f : Face) : Bool := f.val % 2 == 1

private theorem each_parity_four : ∀ s : Bool,
    Fintype.card {f : Face // chartParity f = s} = 4 := by
  decide +kernel

private abbrev OctantFiber (signs : Signs) :=
  {f : Face // chartParity f = parity signs} × Equiv.Perm Corner

/-- In the full frame mesh, every signed target octant has twenty-four
possible oriented chart lifts. -/
private theorem signed_octant_chart_count (s : Signs) : Fintype.card (OctantFiber s) = 24 := by
  rw [Fintype.card_prod, each_parity_four, Fintype.card_perm]
  rfl

def signValue (s : Bool) : ℝ := if s then -1 else 1

private def sphericalCoordinate (p : Equiv.Perm Corner) (t : Signs) (x : Corner → ℝ) :
    Corner → ℝ := fun k => signValue (t k) * x (p k)

theorem signValue_sq (s : Bool) : signValue s ^ 2 = 1 := by
  cases s <;> norm_num [signValue]

/-- The signed developing frame preserves the sphere's defining quadratic form. -/
private theorem spherical_coordinate_preserves_radius (p : Equiv.Perm Corner) (t : Signs)
    (x : Corner → ℝ) :
    (∑ k, sphericalCoordinate p t x k ^ 2) = ∑ k, x k ^ 2 := by
  simp only [sphericalCoordinate, mul_pow, signValue_sq, one_mul]
  exact Equiv.sum_comp p (fun k => x k ^ 2)

private theorem nonnegative_image_coor (p : Equiv.Perm Corner) (t : Signs)
    (x : Corner → ℝ) (h : ∀ k, 0 ≤ x k) :
    ∀ k, 0 ≤ signValue (t k) * sphericalCoordinate p t x k := by
  intro k
  have square := signValue_sq (t k)
  rw [sphericalCoordinate, ← mul_assoc, ← pow_two, square, one_mul]
  exact h _

/-- The actual linear signed-coordinate transformation sends the positive unit
octant bijectively to the target signed unit octant. -/
private theorem spherical_coordinate_octant (p : Equiv.Perm Corner) (t : Signs) :
    Set.BijOn (sphericalCoordinate p t)
      {x | (∑ k, x k ^ 2) = 1 ∧ ∀ k, 0 ≤ x k}
      {y | (∑ k, y k ^ 2) = 1 ∧ ∀ k, 0 ≤ signValue (t k) * y k} := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    exact ⟨(spherical_coordinate_preserves_radius p t x).trans hx.1, nonnegative_image_coor p t x hx.2⟩
  · intro x _ y _ eq
    funext k
    have coord := congrFun eq (p.symm k)
    change signValue (t (p.symm k)) * x (p (p.symm k)) =
      signValue (t (p.symm k)) * y (p (p.symm k)) at coord
    have coeff : signValue (t (p.symm k)) ≠ 0 := by
      cases t (p.symm k) <;> simp [signValue]
    simpa only [Equiv.apply_symm_apply] using mul_left_cancel₀ coeff coord
  · intro y hy
    let invSigns : Signs := fun k => t (p.symm k)
    let x := sphericalCoordinate p.symm invSigns y
    refine ⟨x,⟨(spherical_coordinate_preserves_radius p.symm invSigns y).trans hy.1,fun k => hy.2 (p.symm k)⟩,?_⟩
    funext k
    dsimp [x,sphericalCoordinate,invSigns]
    simp only [Equiv.symm_apply_apply]
    rw [← mul_assoc, ← pow_two, signValue_sq, one_mul]

def grade (f : Face) (s : Signs) : Bool := parity s ^^ chartParity f

private def stepGradeCheck (e : Edge) (f : Face) (s : Signs) : Bool :=
  match cross e f s with
  | none => true
  | some (g,t) => decide (grade f s = grade g t)

private theorem step_grade : ∀ e f s, stepGradeCheck e f s = true := by
  decide +kernel

private theorem run_grade (x : Labels) (path : List Edge) (r u : Reading)
    (run : follow x r path = some u) : grade r.face r.signs = grade u.face u.signs := by
  induction path generalizing r with
  | nil =>
    have eq : r = u := Option.some.inj run
    simp [eq]
  | cons e rest ih =>
    have h := step_grade e r.face r.signs
    cases cross_run : cross e r.face r.signs with
    | none => simp [follow,cross_run] at run
    | some next =>
      rcases next with ⟨f,s⟩
      simp only [follow,cross_run] at run
      simp only [stepGradeCheck,cross_run,decide_eq_true_eq] at h
      exact h.trans (ih ⟨f,r.sheet ^^ x e,s⟩ run)

private theorem walk_append (x : Labels) (r : Reading) (path rest : List Edge) :
    follow x r (path ++ rest) = (follow x r path).bind (fun next => follow x next rest) := by
  induction path generalizing r with
  | nil => rfl
  | cons e path ih =>
    simp only [List.cons_append,follow]
    cases h : cross e r.face r.signs with
    | none => rfl
    | some next => exact ih ⟨next.1,r.sheet ^^ x e,next.2⟩

private theorem baseFollow_append (f : Face) (s : Signs) (path rest : List Edge) :
    baseFollow f s (path ++ rest) =
      (baseFollow f s path).bind (fun next => baseFollow next.1 next.2 rest) := by
  unfold baseFollow
  rw [walk_append]
  cases h : follow (fun _ => false) ⟨f,false,s⟩ path with
  | none => rfl
  | some q =>
    change (follow (fun _ => false) q rest).map developed =
      (follow (fun _ => false) ⟨q.face,false,q.signs⟩ rest).map developed
    rcases q with ⟨g,b,t⟩
    exact forget_sheet _ _ rest g b false t

private theorem parity_permuted : ∀ (q : Equiv.Perm Corner) (s : Signs),
    parity (fun k => s (q k)) = parity s := by
  decide +kernel

private theorem grade_face_chart (path : List Edge) (f : Face) (p : Equiv.Perm Corner) (t : Signs)
    (h : ∀ s, baseFollow 0 s path = some (f,signedPerm p t s)) :
    parity t = chartParity f := by
  have at_origin := h zeroSigns
  rw [zero_act] at at_origin
  unfold baseFollow at at_origin
  cases run : follow (fun _ => false) ⟨0,false,zeroSigns⟩ path with
  | none => simp [run] at at_origin
  | some q =>
    have output : developed q = (f,t) := by simpa only [run, Option.map_some, Option.some.injEq] using at_origin
    have output_grade : grade q.face q.signs = grade f t := congrArg (fun p : Face × Signs => grade p.1 p.2) output
    have invariant := (run_grade (fun _ => false) path ⟨0,false,zeroSigns⟩ q run).trans output_grade
    have initial : grade 0 zeroSigns = false := by decide +kernel
    rw [initial] at invariant
    change false = (parity t ^^ chartParity f) at invariant
    have equal : (parity t ^^ chartParity f) = (chartParity f ^^ chartParity f) :=
      invariant.symm.trans (Bool.xor_self _).symm
    exact Bool.xor_left_inj.mp equal

/-- Every compatible frame over every face is reachable from the fixed initial
face. The same path realizes the prescribed signed permutation on all inputs. -/
theorem face_charts_iff (f : Face) (p : Equiv.Perm Corner) (t : Signs) :
    (∃ path : List Edge, ∀ s, baseFollow 0 s path = some (f,signedPerm p t s)) ↔
      parity t = chartParity f := by
  constructor
  · rintro ⟨path,h⟩
    exact grade_face_chart path f p t h
  · intro eligible
    obtain ⟨path,signs,reach⟩ := connected_faces (normalLabels false false)
      (normalLabels_properties false false).2 f false
    have path0 : baseFollow 0 zeroSigns path = some (f,signs) := by
      rw [baseFollow, forget_sheet (fun _ => false) (normalLabels false false) path 0 false false,
        ← tetrahedron_origin,reach]
      rfl
    rcases path_acts (fun _ => false) path 0 false with impossible | ⟨g,c,q,u,h⟩
    · simp [baseFollow,impossible] at path0
    · have acts s : baseFollow 0 s path = some (g,signedPerm q u s) := by
        rw [baseFollow,h s]
        rfl
      have dest := congrArg Prod.fst (Option.some.inj ((acts zeroSigns).symm.trans path0))
      change g = f at dest
      subst g
      have phase := grade_face_chart path f q u acts
      let correction : Signs := fun k => t (q.symm k) ^^ u (q.symm k)
      have correction_even : parity correction = false := by
        change parity (fun k => t (q.symm k) ^^ u (q.symm k)) = false
        rw [parity_composition,parity_permuted,eligible,phase]
        exact Bool.xor_self _
      obtain ⟨firstWalk,adjust⟩ := (closed_frames_iff_even (q.symm.trans p) correction).2 correction_even
      refine ⟨firstWalk++path,fun s => ?_⟩
      rw [baseFollow_append,adjust s]
      change baseFollow 0 (signedPerm (q.symm.trans p) correction s) path = _
      rw [acts]
      congr 2
      funext k
      simp [signedPerm,correction]

/-- A loop at the base face, tested on the initial sign assignment. -/
def edgeAxis (endpoints : Bool → Corner) (start finish : ℝ) (k : Corner) : ℝ :=
  if k = endpoints false then start else if k = endpoints true then finish else 0

/-- The real development sends local coordinate k to axis p k with sign t k. -/
private def developedCoordinate (p : Equiv.Perm Corner) (t : Signs)
    (x : Corner → ℝ) (k : Corner) : ℝ :=
  signValue (t (p.symm k)) * x (p.symm k)

private def preservesEnds (e : Edge) (s : Signs) (b : Bool) : Prop :=
  (cross e (lowerFace e) s).map (fun r => r.2 (upperCorners e b)) =
    some (s (lowerCorners e b))

private instance (e : Edge) (s : Signs) (b : Bool) : Decidable (preservesEnds e s b) := by
  unfold preservesEnds
  infer_instance

private theorem across_edge_ends : ∀ e s b, preservesEnds e s b := by
  decide +kernel

theorem selected_step_keeps_ends (e : Edge) (q : Equiv.Perm Corner) (u : Signs)
    (step : ∀ s, cross e (lowerFace e) s = some (upperFace e,signedPerm q u s))
    (b : Bool) : q (upperCorners e b) = lowerCorners e b ∧ u (upperCorners e b) = false := by
  have signs (s : Signs) := across_edge_ends e s b
  simp only [preservesEnds, step,Option.map_some,Option.some.injEq,signedPerm] at signs
  have flip : u (upperCorners e b) = false := by
    simpa [zeroSigns] using signs zeroSigns
  refine ⟨?_,flip⟩
  have choose := signs (fun k => decide (k = lowerCorners e b))
  simpa [flip] using choose

private theorem developedCoordinate_compose (p q : Equiv.Perm Corner) (t u : Signs)
    (y : Corner → ℝ) (k : Corner) :
    developedCoordinate (q.trans p) (fun j => t (q j) ^^ u j) y k =
      developedCoordinate p t (developedCoordinate q u y) k := by
  simp only [developedCoordinate, Equiv.symm_trans,Equiv.trans_apply,Equiv.apply_symm_apply]
  have signs (a b : Bool) : signValue (a ^^ b) = signValue a * signValue b := by
    cases a <;> cases b <;> norm_num [signValue]
  rw [signs,mul_assoc]

private theorem matching_step_has_same_edge (e : Edge) (q : Equiv.Perm Corner) (u : Signs)
    (step : ∀ s, cross e (lowerFace e) s = some (upperFace e,signedPerm q u s))
    (start finish : ℝ) :
    developedCoordinate q u (edgeAxis (upperCorners e) start finish) =
      edgeAxis (lowerCorners e) start finish := by
  funext k
  have eq (b : Bool) : upperCorners e b = q.symm (lowerCorners e b) :=
    (q.symm_apply_eq).2 ((selected_step_keeps_ends e q u step b).1.symm) |>.symm
  have eqAt (b : Bool) : (q.symm k = upperCorners e b) ↔ k = lowerCorners e b := by
    rw [eq b,q.symm.injective.eq_iff]
  by_cases first : k = lowerCorners e false
  · subst k
    simp [developedCoordinate, edgeAxis, ← eq false, (selected_step_keeps_ends e q u step false).2,
      signValue]
  · by_cases last : k = lowerCorners e true
    · subst k
      have prev : upperCorners e true ≠ upperCorners e false := by
        rw [eq true, eq false]
        exact fun same => first (q.symm.injective same)
      simp [developedCoordinate, edgeAxis, prev, first, ← eq true,
        (selected_step_keeps_ends e q u step true).2, signValue]
    · simp [developedCoordinate,edgeAxis,eqAt,first,last]

/-- The real maps of the two incident octants agree on every shared edge
point for the actual frame transition. -/
private theorem developed_face_edge_glues (e : Edge) (p q : Equiv.Perm Corner) (t u : Signs)
    (step : ∀ s, cross e (lowerFace e) s = some (upperFace e,signedPerm q u s))
    (start finish : ℝ) :
    developedCoordinate (q.trans p) (fun j => t (q j) ^^ u j)
        (edgeAxis (upperCorners e) start finish) =
      developedCoordinate p t (edgeAxis (lowerCorners e) start finish) := by
  funext k
  rw [developedCoordinate_compose,matching_step_has_same_edge e q u step]

def isUnit (x : Corner → ℝ) : Prop := (∑ k, x k ^ 2) = 1

abbrev PositiveOctant := {x : Corner → ℝ // isUnit x ∧ ∀ k, 0 ≤ x k}
abbrev UnitSphere := {x : Corner → ℝ // isUnit x}
abbrev ReachableChart :=
  {d : Face × (Equiv.Perm Corner × Signs) // parity d.2.2 = chartParity d.1}
abbrev ChartPoint := Σ _ : ReachableChart, PositiveOctant

inductive GluePoints : ChartPoint → ChartPoint → Prop
  | edge (e : Edge) (p q : Equiv.Perm Corner) (t u : Signs)
      (step : ∀ s, cross e (lowerFace e) s = some (upperFace e,signedPerm q u s))
      (hl : parity t = chartParity (lowerFace e))
      (hu : parity (fun j => t (q j) ^^ u j) = chartParity (upperFace e))
      (x y : PositiveOctant) (start finish : ℝ)
      (hx : x.val = edgeAxis (lowerCorners e) start finish)
      (hy : y.val = edgeAxis (upperCorners e) start finish) :
      GluePoints ⟨⟨(lowerFace e,p,t),hl⟩,x⟩
        ⟨⟨(upperFace e,q.trans p,fun j => t (q j) ^^ u j),hu⟩,y⟩

abbrev CompletedFrameSpace := Quot GluePoints

def inSphere (chart : ReachableChart) (x : PositiveOctant) : UnitSphere :=
  ⟨developedCoordinate chart.val.2.1 chart.val.2.2 x.val,
    (spherical_coordinate_preserves_radius chart.val.2.1.symm
      (fun k => chart.val.2.2 (chart.val.2.1.symm k)) x.val).trans x.property.1⟩

theorem edge_development_agrees (a b : ChartPoint) (side : GluePoints a b) :
    inSphere a.1 a.2 = inSphere b.1 b.2 := by
  cases side with
  | edge e p q t u step hl hu x y start finish hx hy =>
    apply Subtype.ext
    change developedCoordinate p t x.val =
      developedCoordinate (q.trans p) (fun j => t (q j) ^^ u j) y.val
    rw [hx,hy]
    exact (developed_face_edge_glues e p q t u step start finish).symm

/-- The actual chart maps descend through the vertex and edge identifications. -/
def completedDevelopment : CompletedFrameSpace → UnitSphere :=
  Quot.lift (fun x : ChartPoint => inSphere x.1 x.2) edge_development_agrees

theorem continuous_completed_development : Continuous completedDevelopment := by
  apply continuous_quot_lift edge_development_agrees
  apply continuous_sigma
  intro chart
  apply Continuous.subtype_mk
  apply continuous_pi
  intro k
  let i := chart.val.2.1.symm k
  change Continuous (fun point : PositiveOctant => signValue (chart.val.2.2 i) * point.val i)
  exact continuous_const.mul
    ((continuous_apply (A := fun _ : Corner => ℝ) i).comp continuous_subtype_val)

/-- Every point of the actual two-sphere has a point in the completed gluing. -/
private theorem completed_development_surjective : Function.Surjective completedDevelopment := by
  intro target
  let t : Signs := fun k => decide (target.val k < 0)
  have face : ∃ f : Face, chartParity f = parity t := by
    cases h : parity t
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
  obtain ⟨f,grade⟩ := face
  have inside : isUnit (fun k => |target.val k|) := by
    unfold isUnit
    simpa only [isUnit,sq_abs] using target.property
  refine ⟨Quot.mk GluePoints ⟨⟨(f,Equiv.refl _,t),grade.symm⟩,
    ⟨_,inside,fun k => abs_nonneg _⟩⟩,?_⟩
  apply Subtype.ext
  funext k
  change signValue (t k) * |target.val k| = target.val k
  by_cases negative : target.val k < 0
  · simp [t,signValue,negative,abs_of_neg negative]
  · simp [t,signValue,negative,abs_of_nonneg (le_of_not_gt negative)]

def ChartInterior (point : ChartPoint) : Prop :=
  ∀ k, point.2.val k ≠ 0

private theorem EdgeHasThirdAxis :
    (∀ e, ∃ k, k ≠ lowerCorners e false ∧ k ≠ lowerCorners e true) ∧
    (∀ e, ∃ k, k ≠ upperCorners e false ∧ k ≠ upperCorners e true) := by
  decide +kernel

private theorem glued_points_boundary {a b : ChartPoint} (h : GluePoints a b) :
    ¬ ChartInterior a ∧ ¬ ChartInterior b := by
  cases h with
  | edge e p q t u step hl hu x y start finish hx hy =>
    obtain ⟨k,h₁,h₂⟩ := EdgeHasThirdAxis.1 e
    obtain ⟨j,i₁,i₂⟩ := EdgeHasThirdAxis.2 e
    refine ⟨fun nx => nx k ?_,fun ny => ny j ?_⟩
    · simp [hx,edgeAxis,h₁,h₂]
    · simp [hy,edgeAxis,i₁,i₂]

private theorem interior_eq_of_equivGen {a b : ChartPoint}
    (h : Relation.EqvGen GluePoints a b) :
    (ChartInterior a → a = b) ∧ (ChartInterior b → a = b) := by
  induction h with
  | rel a b side =>
    exact ⟨fun inside => ((glued_points_boundary side).1 inside).elim,
      fun inside => ((glued_points_boundary side).2 inside).elim⟩
  | refl a => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | symm a b _ ih => exact ⟨fun inside => (ih.2 inside).symm,fun inside => (ih.1 inside).symm⟩
  | trans a b c _ _ ab bc =>
    refine ⟨fun inside => ?_,fun inside => ?_⟩
    · obtain rfl := ab.1 inside
      exact bc.1 inside
    · obtain rfl := bc.2 inside
      exact ab.2 inside

/-- The quotient leaves every interior point in its own chart. -/
theorem interior_chart_point_injective (a b : ChartPoint) (inside : ChartInterior a)
    (same : Quot.mk GluePoints a = Quot.mk GluePoints b) : a = b :=
  (interior_eq_of_equivGen (Quot.eqvGen_exact same)).1 inside

theorem chart_coordinate_injective (chart : ReachableChart) :
    Function.Injective (inSphere chart) := by
  intro a b same
  apply Subtype.ext
  funext k
  let p := chart.val.2.1
  let t := chart.val.2.2
  have h := congrFun (congrArg Subtype.val same) (p k)
  change signValue (t (p.symm (p k))) * a.val (p.symm (p k)) =
    signValue (t (p.symm (p k))) * b.val (p.symm (p k)) at h
  rw [Equiv.symm_apply_apply] at h
  cases ht : t k <;> simpa [ht,signValue] using h

theorem target_interior_chart_interior (point : ChartPoint)
    (inside : ∀ k, (inSphere point.1 point.2).val k ≠ 0) : ChartInterior point := by
  intro k zero
  apply inside (point.1.val.2.1 k)
  change signValue _ * point.2.val (point.1.val.2.1.symm (point.1.val.2.1 k)) = 0
  rw [Equiv.symm_apply_apply,zero,mul_zero]

noncomputable def axisSigns (target : UnitSphere) : Signs :=
  fun k => decide (target.val k < 0)

private abbrev ChartFiber (target : UnitSphere) :=
  {point : ChartPoint // inSphere point.1 point.2 = target}

private theorem point_frame_signs {target : UnitSphere} (w : ChartFiber target)
    (nonzero : ∀ k, target.val k ≠ 0) :
    w.val.1.val.2.2 = fun k => axisSigns target (w.val.1.val.2.1 k) := by
  funext k
  let p := w.val.1.val.2.1
  let t := w.val.1.val.2.2
  let x := w.val.2
  change t k = axisSigns target (p k)
  have h := congrFun (congrArg Subtype.val w.property) (p k)
  change signValue (t (p.symm (p k))) * x.val (p.symm (p k)) = target.val (p k) at h
  rw [Equiv.symm_apply_apply] at h
  have nx : x.val k ≠ 0 := by
    intro zero
    rw [zero,mul_zero] at h
    exact nonzero _ h.symm
  have pos := lt_of_le_of_ne (x.property.2 k) (Ne.symm nx)
  cases ht : t k
  · have hn : ¬ target.val (p k) < 0 := by
      rw [← h,ht]; simpa [signValue] using (not_lt_of_ge pos.le)
    simp [axisSigns,hn]
  · have hn : target.val (p k) < 0 := by
      rw [← h,ht]
      simpa [signValue] using neg_neg_of_pos pos
    simp [axisSigns,hn]

private def chartFiberDescriptor (target : UnitSphere) (nonzero : ∀ k, target.val k ≠ 0)
    (w : ChartFiber target) : OctantFiber (axisSigns target) :=
  let c := w.val.1
  ⟨⟨c.val.1, by
      have h := c.property
      rw [point_frame_signs w nonzero,parity_permuted] at h
      exact h.symm⟩,c.val.2.1⟩

private noncomputable def chartFiberPoint (target : UnitSphere) (d : OctantFiber (axisSigns target)) :
    ChartFiber target := by
  let p := d.2
  let s := axisSigns target
  let t : Signs := fun k => s (p k)
  let x : Corner → ℝ := fun k => |target.val (p k)|
  have phase : parity t = chartParity d.1.val := by
    rw [show parity t = parity s from parity_permuted p s]
    exact d.1.property.symm
  have radius : isUnit x := by
    unfold isUnit
    have unit := target.property
    unfold isUnit at unit
    simpa only [x,sq_abs] using (Equiv.sum_comp p (fun k => target.val k ^ 2)).trans unit
  refine ⟨⟨⟨(d.1.val,p,t),phase⟩,⟨x,radius,fun k => abs_nonneg _⟩⟩,?_⟩
  apply Subtype.ext
  funext k
  change signValue (axisSigns target (p (p.symm k))) * |target.val (p (p.symm k))| = target.val k
  rw [Equiv.apply_symm_apply]
  by_cases negative : target.val k < 0
  · simp [axisSigns,signValue,negative,abs_of_neg negative]
  · simp [axisSigns,signValue,negative,abs_of_nonneg (le_of_not_gt negative)]

private noncomputable def chartFiberEquiv (target : UnitSphere) (nonzero : ∀ k, target.val k ≠ 0) :
    ChartFiber target ≃ OctantFiber (axisSigns target) where
  toFun := chartFiberDescriptor target nonzero
  invFun := chartFiberPoint target
  left_inv w := by
    have sameChart : (chartFiberPoint target (chartFiberDescriptor target nonzero w)).val.1 =
        w.val.1 := by
      apply Subtype.ext
      change (w.val.1.val.1,w.val.1.val.2.1,fun k => axisSigns target (w.val.1.val.2.1 k)) =
        w.val.1.val
      exact Prod.ext rfl (Prod.ext rfl (point_frame_signs w nonzero).symm)
    generalize invDef : chartFiberPoint target (chartFiberDescriptor target nonzero w) = inv at sameChart
    obtain ⟨⟨a,x⟩,hx⟩ := inv
    obtain ⟨⟨b,y⟩,hy⟩ := w
    change a = b at sameChart
    subst b
    have eq : x = y := chart_coordinate_injective a (hx.trans hy.symm)
    subst y
    rfl
  right_inv d := by
    exact Prod.ext (Subtype.ext rfl) rfl

private def chartToCompletedFiber {target : UnitSphere} (w : ChartFiber target) :
    {point : CompletedFrameSpace // completedDevelopment point = target} :=
  ⟨Quot.mk GluePoints w.val,w.property⟩

private theorem chartToCompletedFiber_bijective {target : UnitSphere}
    (nonzero : ∀ k, target.val k ≠ 0) :
    Function.Bijective (chartToCompletedFiber (target := target)) := by
  constructor
  · intro w v eq
    apply Subtype.ext
    have inside : ∀ k, (inSphere w.val.1 w.val.2).val k ≠ 0 := by
      rw [w.property]
      exact nonzero
    exact interior_chart_point_injective w.val v.val
      (target_interior_chart_interior _ inside) (congrArg Subtype.val eq)
  · rintro ⟨point,dev⟩
    induction point using Quot.inductionOn with
    | _ x => exact ⟨⟨x,dev⟩,rfl⟩

/-- The actual continuous development has 24 distinct preimages for every
point in an open signed octant. -/
theorem spherical_open_octant_degree (target : UnitSphere) (nonzero : ∀ k, target.val k ≠ 0) :
    Nonempty ({point : CompletedFrameSpace // completedDevelopment point = target} ≃ Fin 24) :=
  ⟨(Equiv.ofBijective _ (chartToCompletedFiber_bijective nonzero)).symm |>.trans
    ((chartFiberEquiv target nonzero).trans
      ((Fintype.equivFin _).trans (finCongr (signed_octant_chart_count (axisSigns target)))))⟩

abbrev FrameAt (phase : Bool) :=
  {w : Equiv.Perm Corner × Signs // parity w.2 = phase}

abbrev ActualLinkClass (v : Vertex) :=
  {w : FrameAt (chartParity (baseCorner (v,0)).1) //
    w.val.2 (secondAxis (baseCorner (v,0)).2) = false}

def actualOutputAxis (v : Vertex) (frame : ActualLinkClass v) : SignedAxis :=
  let center := (baseCorner (v,0)).2
  (frame.val.val.1 center, frame.val.val.2 center)

private instance (v : Vertex) : Fintype (ActualLinkClass v) := by
  unfold ActualLinkClass FrameAt
  infer_instance

/-- The transverse-marked representatives over the actual four base links
contain exactly eight classes for every signed target axis. -/
theorem actual_axis_link_class_count (axis : SignedAxis) :
    Fintype.card (Σ v : Vertex, {w : ActualLinkClass v // actualOutputAxis v w = axis}) = 8 := by
  have localCount : ∀ (v : Vertex) (a : SignedAxis),
      Fintype.card {w : ActualLinkClass v // actualOutputAxis v w = a} = 2 := by
    decide +kernel
  rw [Fintype.card_sigma]
  simp [localCount,Vertex]

def actualHalfTurn (v : Vertex) (w : FrameAt (chartParity (baseCorner (v,0)).1)) :
    FrameAt (chartParity (baseCorner (v,0)).1) :=
  ⟨(w.val.1,turnAbout (baseCorner (v,0)).2 w.val.2),by rw [halfTurn_even,w.property]⟩

theorem actualHalfTurn_bit (v : Vertex) (w : FrameAt (chartParity (baseCorner (v,0)).1)) :
    (actualHalfTurn v w).val.2 (secondAxis (baseCorner (v,0)).2) =
      !w.val.2 (secondAxis (baseCorner (v,0)).2) :=
  ite_eq_right (secondAxis_ne _)

/-- Following the actual base link always changes the transverse sign of a
reachable chart. Following it twice returns the entire chart. -/
private theorem actual_link_turns (v : Vertex) (w : FrameAt (chartParity (baseCorner (v,0)).1)) :
    let start := baseCorner (v,0)
    let walk := List.ofFn (linkEdges v)
    (∀ s, baseFollow start.1 (signedPerm w.val.1 w.val.2 s) walk =
      some (start.1,signedPerm (actualHalfTurn v w).val.1 (actualHalfTurn v w).val.2 s)) ∧
    (∀ s, baseFollow start.1 (signedPerm w.val.1 w.val.2 s) (walk ++ walk) =
      some (start.1,signedPerm w.val.1 w.val.2 s)) ∧
    actualHalfTurn v w ≠ w := by
  dsimp only
  refine ⟨fun s => ?_,fun s => (base_link_order_two v _).1,?_⟩
  · rw [base_link_frame v]
    congr 2
    funext k
    by_cases same : k = (baseCorner (v,0)).2 <;>
      simp [actualHalfTurn,signedPerm,turnAbout,same]
  · intro eq
    have bit := congrArg (fun w : FrameAt (chartParity (baseCorner (v,0)).1) =>
      w.val.2 (secondAxis (baseCorner (v,0)).2)) eq
    rw [actualHalfTurn_bit] at bit
    cases h : w.val.2 (secondAxis (baseCorner (v,0)).2) <;> simp_all

def transverse (ends : Bool → Corner) : Corner :=
  ⟨(3 - ((ends false).val + (ends true).val)) % 3,Nat.mod_lt _ (by decide)⟩

private def transfer (source dest : Bool → Corner) (k : Corner) : Corner :=
  if k = dest false then source false else if k = dest true then source true else transverse source

def reverses (dest : Bool → Corner) (k : Corner) : Bool :=
  decide (k ≠ dest false ∧ k ≠ dest true)

private theorem inverseLowerTransfer :
    ∀ (e : Edge) (k : Corner),
      transfer (upperCorners e) (lowerCorners e) (transfer (lowerCorners e) (upperCorners e) k) = k := by
  decide +kernel

private theorem inverseUpperTransfer :
    ∀ (e : Edge) (k : Corner),
      transfer (lowerCorners e) (upperCorners e) (transfer (upperCorners e) (lowerCorners e) k) = k := by
  decide +kernel

def lowerToUpper (e : Edge) : Equiv.Perm Corner where
  toFun := transfer (lowerCorners e) (upperCorners e)
  invFun := transfer (upperCorners e) (lowerCorners e)
  left_inv := inverseLowerTransfer e
  right_inv := inverseUpperTransfer e

/-- These are the concrete frame transfer and reflection at the paired edge. -/
theorem lower_to_upper_frame : ∀ (e : Edge) (s : Signs),
    cross e (lowerFace e) s =
      some (upperFace e,signedPerm (lowerToUpper e) (reverses (upperCorners e)) s) := by
  decide +kernel

private theorem upper_to_lower_frame : ∀ (e : Edge) (s : Signs),
    cross e (upperFace e) s =
      some (lowerFace e,signedPerm (lowerToUpper e).symm (reverses (lowerCorners e)) s) := by
  decide +kernel

theorem lower_upper_flip : ∀ (e : Edge) (k : Corner),
    reverses (lowerCorners e) ((lowerToUpper e) k) = reverses (upperCorners e) k := by
  decide +kernel

private theorem reversal_changes_parity : ∀ e,
    parity (reverses (upperCorners e)) = true := by
  decide +kernel

private theorem edge_opposite_grade : ∀ e,
    chartParity (lowerFace e) = !chartParity (upperFace e) := by
  decide +kernel

def advance (e : Edge)
    (w : FrameAt (chartParity (lowerFace e))) : FrameAt (chartParity (upperFace e)) :=
  ⟨((lowerToUpper e).trans w.val.1,
     fun k => w.val.2 (lowerToUpper e k) ^^ reverses (upperCorners e) k), by
    rw [parity_composition,w.property,reversal_changes_parity,edge_opposite_grade]
    cases chartParity (upperFace e) <;> rfl⟩

/-- The genuine lifted edge glues two closed octants along their common arc. -/
theorem glue_along_edge (e : Edge) (w : FrameAt (chartParity (lowerFace e)))
    (x y : PositiveOctant) (start finish : ℝ)
    (hx : x.val = edgeAxis (lowerCorners e) start finish)
    (hy : y.val = edgeAxis (upperCorners e) start finish) :
    Quot.mk GluePoints ⟨⟨(lowerFace e,w.val),w.property⟩,x⟩ =
      Quot.mk GluePoints ⟨⟨(upperFace e,(advance e w).val),(advance e w).property⟩,y⟩ := by
  exact Quot.sound (GluePoints.edge e w.val.1 (lowerToUpper e) w.val.2
    (reverses (upperCorners e)) (lower_to_upper_frame e)
    w.property (advance e w).property x y start finish hx hy)

def followsCornerOrder (x y : Corner) : Bool := y == x + 1

def reversesCornerOrder (p : Equiv.Perm Corner) : Bool :=
  !followsCornerOrder (p 0) (p 1)

/-- The coordinate orientation changes by a permutation sign and by the
parity of the three coordinate reflections. -/
private def inducedEdgeDirection (endpoints : Bool → Corner) (p : Equiv.Perm Corner)
    (phase : Bool) : Bool :=
  followsCornerOrder (endpoints false) (endpoints true) ^^ (reversesCornerOrder p ^^ phase)

private theorem edge_directions_complement :
    ∀ (e : Edge) (p : Equiv.Perm Corner) (phase : Bool),
      inducedEdgeDirection (lowerCorners e) p phase =
        !inducedEdgeDirection (upperCorners e) ((lowerToUpper e).trans p) (!phase) := by
  decide +kernel

/-- Across each actual identified arc, the two developed face orientations
induce opposite boundary directions on the same ordered pair of endpoints. -/
theorem lifted_edge_orientations_opposed (e : Edge) (w : FrameAt (chartParity (lowerFace e))) :
    inducedEdgeDirection (lowerCorners e) w.val.1 (parity w.val.2) =
      !inducedEdgeDirection (upperCorners e) (advance e w).val.1
        (parity (advance e w).val.2) := by
  rw [w.property,(advance e w).property]
  have h := edge_directions_complement e w.val.1 (chartParity (lowerFace e))
  have phases := congrArg Bool.not (edge_opposite_grade e)
  rw [Bool.not_not] at phases
  rwa [phases] at h

def LiftedEdges := Σ e : Edge, FrameAt (chartParity (lowerFace e))
def LiftedFaces := Σ f : Face, FrameAt (chartParity f)

private instance (phase : Bool) : Fintype (FrameAt phase) := by
  unfold FrameAt
  infer_instance

private instance : Fintype LiftedEdges := by
  unfold LiftedEdges
  infer_instance

private instance : Fintype LiftedFaces := by
  unfold LiftedFaces
  infer_instance

theorem actual_frame_cell_counts :
    Fintype.card (Σ v : Vertex, ActualLinkClass v) = 48 ∧
    Fintype.card LiftedEdges = 288 ∧ Fintype.card LiftedFaces = 192 := by
  have each (phase : Bool) : Fintype.card (FrameAt phase) = 24 := by
    cases phase <;> decide +kernel
  have vertices : ∀ v, Fintype.card (ActualLinkClass v) = 12 := by
    decide +kernel
  constructor
  · rw [Fintype.card_sigma]
    simp [vertices,Vertex]
  constructor
  · unfold LiftedEdges
    rw [Fintype.card_sigma]
    simp [each,Edge]
  · unfold LiftedFaces
    rw [Fintype.card_sigma]
    simp [each,Face]

/-- The alternating cell count of the actual lifted cell structure. -/
private theorem lifted_cell_euler_count :
    (Fintype.card (Σ v : Vertex, ActualLinkClass v) : ℤ) -
      Fintype.card LiftedEdges + Fintype.card LiftedFaces = -48 := by
  have ⟨v,e,f⟩ := actual_frame_cell_counts
  rw [v,e,f]
  norm_num

abbrev RawChart := Face × Equiv.Perm Corner × Signs

def runChart (chart : RawChart) (e : Edge) : Option RawChart :=
  let (f,p,t) := chart
  if f = lowerFace e then
    let q := lowerToUpper e
    some (upperFace e,q.trans p,fun k => t (q k) ^^ reverses (upperCorners e) k)
  else if f = upperFace e then
    let q := (lowerToUpper e).symm
    some (lowerFace e,q.trans p,fun k => t (q k) ^^ reverses (lowerCorners e) k)
  else none

def runChartPath (start : RawChart) (path : List Edge) : Option RawChart :=
  path.foldl (fun state e => state.bind (runChart · e)) (some start)

def applyFrame (chart : RawChart) (s : Signs) : Face × Signs :=
  (chart.1,signedPerm chart.2.1 chart.2.2 s)

private theorem chart_step_tracks (chart : RawChart) (e : Edge) (s : Signs) :
    (runChart chart e).map (applyFrame · s) =
      cross e chart.1 (applyFrame chart s).2 := by
  obtain ⟨f,p,t⟩ := chart
  by_cases lower : f = lowerFace e
  · subst f
    rw [lower_to_upper_frame]
    simp [runChart,applyFrame,act_comp]
  · by_cases upper : f = upperFace e
    · subst f
      rw [upper_to_lower_frame]
      simp [runChart,applyFrame,act_comp,lower]
    · simp [runChart,cross,lower,upper]

theorem chart_path_tracks (start : RawChart) (path : List Edge) (s : Signs) :
    (runChartPath start path).map (applyFrame · s) =
      baseFollow start.1 (applyFrame start s).2 path := by
  induction path generalizing start with
  | nil => rfl
  | cons e p ih =>
    unfold runChartPath
    simp only [List.foldl_cons,Option.bind_some]
    have step := chart_step_tracks start e s
    have composite := baseFollow_append start.1 (applyFrame start s).2 [e] p
    change baseFollow start.1 (applyFrame start s).2 (e :: p) = _ at composite
    rw [composite]
    have direct : baseFollow start.1 (applyFrame start s).2 [e] =
        cross e start.1 (applyFrame start s).2 := by
      unfold baseFollow
      cases h : cross e start.1 (applyFrame start s).2 <;> simp [follow,h,developed]
    rw [direct,← step]
    cases nxt : runChart start e with
    | none =>
      change (p.foldl (fun state e => state.bind (runChart · e)) none).map _ = none
      have none_stays : ∀ trail : List Edge,
          trail.foldl (fun state e => state.bind (runChart · e)) none = none := by
        intro trail
        induction trail with
        | nil => rfl
        | cons a trail tail => exact tail
      rw [none_stays]
      rfl
    | some next =>
      exact ih next

def twelveStepWalk (v : Vertex) : List Edge :=
  List.ofFn (fun i : Fin 12 => linkEdges v ⟨i.val % 6,Nat.mod_lt _ (by decide)⟩)

def linkChartAt (v : Vertex) (p : Equiv.Perm Corner) (t : Signs) (i : Fin 12) :
    Option RawChart :=
  runChartPath ((baseCorner (v,0)).1,p,t) ((twelveStepWalk v).take i.val)

/-- At a filled corner the twelve incident lifts have distinct face charts.
The two consecutive turns of the base hexagon meet their first chart only
after all twelve sectors. -/
theorem twelve_link_charts : ∀ (v : Vertex) (p : Equiv.Perm Corner) (t : Signs),
    Function.Injective (linkChartAt v p t) := by
  unfold Function.Injective
  decide +kernel

private def chartTargetSector (chart : RawChart) : Signs :=
  fun k => chart.2.2 (chart.2.1.symm k)

def linkTargetSector (v : Vertex) (p : Equiv.Perm Corner) (t : Signs) (i : Fin 12) :
    Option Signs :=
  (linkChartAt v p t i).map chartTargetSector

private def linkTargetAxis (v : Vertex) (p : Equiv.Perm Corner) (t : Signs) (i : Fin 12) :
    Option SignedAxis :=
  let j := (baseCorner (v,⟨i.val % 6,Nat.mod_lt _ (by decide)⟩)).2
  (linkChartAt v p t i).map fun chart => (chart.2.1 j,chart.2.2 j)

/-- The actual twelve lifted corners develop to the same signed axis. -/
private theorem target_axis_fixed_through_link :
    ∀ (v : Vertex) (p : Equiv.Perm Corner) (t : Signs) (i : Fin 12),
      let j := (baseCorner (v,0)).2
      linkTargetAxis v p t i = some (p j,t j) := by
  decide +kernel

/-- The four incident target octants are visited in a four-step cycle. -/
theorem target_link_sectors_repeat :
    ∀ (v : Vertex) (p : Equiv.Perm Corner) (t : Signs) (i : Fin 12),
      linkTargetSector v p t i =
        linkTargetSector v p t ⟨i.val % 4,lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩ := by
  decide +kernel

private theorem target_link_four_distinct :
    ∀ (v : Vertex) (p : Equiv.Perm Corner) (t : Signs),
      Function.Injective (fun i : Fin 4 => linkTargetSector v p t (Fin.castLE (by decide) i)) := by
  unfold Function.Injective
  decide +kernel

abbrev CornerCap := {x : PositiveOctant // 0 < x.val 0}

end D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopment
