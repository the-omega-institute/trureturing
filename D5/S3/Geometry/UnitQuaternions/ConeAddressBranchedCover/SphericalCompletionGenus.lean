/- GID: D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SphericalCompletionGenus
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SphericalCompletionGenus
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The oriented closed development has genus twenty-five. -/

import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalActualSurfaceAtlas
import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalFiniteCW

namespace D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopment

open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.CellGluing
open Set
open Set Topology
open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopingHolonomy (parity)

private abbrev TriangleSide := ReachableChart × Corner

private def lowerLiftedSide (e : LiftedEdges) : TriangleSide :=
  (chartAt (lowerFace e.1) e.2, transverse (lowerCorners e.1))

private def upperLiftedSide (e : LiftedEdges) : TriangleSide :=
  (chartAt (upperFace e.1) (advance e.1 e.2), transverse (upperCorners e.1))

private def liftedSide (a : LiftedEdges × Bool) : TriangleSide :=
  if a.2 then upperLiftedSide a.1 else lowerLiftedSide a.1

private theorem retreat_advance (e : Edge) (w : FrameAt (chartParity (lowerFace e))) :
    retreat e (advance e w) = w := by
  apply Subtype.ext
  apply Prod.ext
  · ext i
    simp [advance,retreat]
  · funext i
    change ((w.val.2 ((lowerToUpper e) ((lowerToUpper e).symm i)) ^^
      reverses (upperCorners e) ((lowerToUpper e).symm i)) ^^ reverses (lowerCorners e) i) = w.val.2 i
    have flip := lower_upper_flip e ((lowerToUpper e).symm i)
    rw [(lowerToUpper e).apply_symm_apply] at flip ⊢
    rw [← flip]
    cases w.val.2 i <;> cases reverses (lowerCorners e) i <;> rfl

private theorem lower_side_injective : Function.Injective lowerLiftedSide := by
  rintro ⟨e,u⟩ ⟨d,v⟩ h
  have edge_identifies : ∀ e d : Edge, lowerFace e = lowerFace d →
      transverse (lowerCorners e) = transverse (lowerCorners d) → e = d := by
    decide +kernel
  have frames := congrArg (fun side : TriangleSide => side.1.val) h
  have same := edge_identifies e d (congrArg Prod.fst frames) (congrArg Prod.snd h)
  subst d
  exact congrArg (Sigma.mk e) (Subtype.ext (congrArg Prod.snd frames))

private theorem upper_side_injective : Function.Injective upperLiftedSide := by
  rintro ⟨e,u⟩ ⟨d,v⟩ h
  have edge_identifies : ∀ e d : Edge, upperFace e = upperFace d →
      transverse (upperCorners e) = transverse (upperCorners d) → e = d := by
    decide +kernel
  have frames := congrArg (fun side : TriangleSide => side.1.val) h
  have same := edge_identifies e d (congrArg Prod.fst frames) (congrArg Prod.snd h)
  subst d
  have advanced : advance e u = advance e v := Subtype.ext (congrArg Prod.snd frames)
  exact congrArg (Sigma.mk e) (by
    have result := congrArg (retreat e) advanced
    simpa only [retreat_advance] using result)

private theorem lower_upper_sides_distinct (e d : LiftedEdges) :
    lowerLiftedSide e ≠ upperLiftedSide d := by
  intro h
  have phase := congrArg (fun side : TriangleSide => chartParity side.1.val.1) h
  change chartParity (lowerFace e.1) = chartParity (upperFace d.1) at phase
  rw [lower_phase,upper_phase] at phase
  cases phase

private theorem every_lifted_side_once : Function.Bijective liftedSide := by
  constructor
  · rintro ⟨e,a⟩ ⟨d,b⟩ h
    cases a <;> cases b
    · exact congrArg (fun i => (i,false)) (lower_side_injective h)
    · exact (lower_upper_sides_distinct e d h).elim
    · exact (lower_upper_sides_distinct d e h.symm).elim
    · exact congrArg (fun i => (i,true)) (upper_side_injective h)
  · rintro ⟨⟨⟨f,p,t⟩,par⟩,i⟩
    cases phase : chartParity f
    · have base_side : ∀ f : Face, ∀ i : Corner, chartParity f = false →
          ∃ e : Edge, lowerFace e = f ∧ transverse (lowerCorners e) = i := by
        decide +kernel
      obtain ⟨e,rfl,rfl⟩ := base_side f i phase
      let w : FrameAt (chartParity (lowerFace e)) := ⟨(p,t),par⟩
      exact ⟨(⟨e,w⟩,false),rfl⟩
    · have base_side : ∀ f : Face, ∀ i : Corner, chartParity f = true →
          ∃ e : Edge, upperFace e = f ∧ transverse (upperCorners e) = i := by
        decide +kernel
      obtain ⟨e,rfl,rfl⟩ := base_side f i phase
      let w : FrameAt (chartParity (upperFace e)) := ⟨(p,t),par⟩
      refine ⟨(⟨e,retreat e w⟩,true),?_⟩
      change (chartAt (upperFace e) (advance e (retreat e w)), _) = (chartAt (upperFace e) w,_)
      rw [advance_retreat]

private def chartOrientationReverses (f : ReachableChart) : Bool :=
  reversesCornerOrder f.val.2.1 ^^ parity f.val.2.2

private def sideOrientation (reverse : ReachableChart → Bool) (f : ReachableChart)
    (ends : Bool → Corner) : Bool :=
  followsCornerOrder (ends false) (ends true) ^^ reverse f

def CoherentlyOrientedOctantGluing : Prop :=
    Function.Bijective liftedSide ∧
    ∃ reverse : ReachableChart → Bool, ∀ e : LiftedEdges,
      sideOrientation reverse (lowerLiftedSide e).1 (lowerCorners e.1) =
        !sideOrientation reverse (upperLiftedSide e).1 (upperCorners e.1) ∧
      ∀ p : ClosedEdgeInterior e.1,
        Quot.mk GluePoints (closedEdgeGraph e.1 e.2 p).1 =
          Quot.mk GluePoints (closedEdgeGraph e.1 e.2 p).2 ∧
        (∀ b : Bool, (closedEdgeGraph e.1 e.2 p).2.2.val (upperCorners e.1 b) =
          (closedEdgeGraph e.1 e.2 p).1.2.val (lowerCorners e.1 b)) ∧
        (closedEdgeGraph e.1 e.2 p).2.2.val (upperLiftedSide e).2 = 0

/-- Every triangle side occurs exactly once. The actual gluing preserves
the ordered edge coordinates and reverses the induced boundary direction. -/
private theorem actual_spherical_development_polygon_orientation :
    CoherentlyOrientedOctantGluing := by
  refine ⟨every_lifted_side_once,chartOrientationReverses,fun e => ⟨?_,?_⟩⟩
  · exact lifted_edge_orientations_opposed e.1 e.2
  · intro p
    refine ⟨Quot.sound (graph_pair_is_glued e.1 e.2 p),?_,?_⟩
    · intro b
      change p.val.val (lowerToUpper e.1 (upperCorners e.1 b)) =
        p.val.val (lowerCorners e.1 b)
      rw [lower_upper_matched_endpoint]
    · change p.val.val (lowerToUpper e.1 (transverse (upperCorners e.1))) = 0
      rw [lower_upper_transverse]
      exact p.property

noncomputable def cellEulerCharacteristic (cw : CWComplex (univ : Set CompletedFrameSpace)) : ℤ :=
  let _instCW := cw
  (Nat.card (Topology.CWComplex.cell (univ : Set CompletedFrameSpace) 0) : ℤ) -
    Nat.card (Topology.CWComplex.cell (univ : Set CompletedFrameSpace) 1) +
    Nat.card (Topology.CWComplex.cell (univ : Set CompletedFrameSpace) 2)

def orientableSurfaceEulerValue (g : ℕ) : ℤ := 2 - 2 * (g : ℤ)

/-- The actual filled development is a closed connected surface with a
coherent orientation of its glued triangles. Its finite two-dimensional
CW structure has oriented genus twenty-five, given by the unique
nonnegative integer solving the surface Euler formula. -/
theorem spherical_development_oriented_euler_genus :
    CompactSpace CompletedFrameSpace ∧ T2Space CompletedFrameSpace ∧
    PathConnectedSpace CompletedFrameSpace ∧ SecondCountableTopology CompletedFrameSpace ∧
    Nonempty (ChartedSpace EuclideanPlane CompletedFrameSpace) ∧
    CoherentlyOrientedOctantGluing ∧
    ∃ cw : CWComplex (univ : Set CompletedFrameSpace),
      let _instCW := cw
      CWComplex.Finite (univ : Set CompletedFrameSpace) ∧
      Nat.card (Topology.CWComplex.cell (univ : Set CompletedFrameSpace) 0) = 48 ∧
      Nat.card (Topology.CWComplex.cell (univ : Set CompletedFrameSpace) 1) = 288 ∧
      Nat.card (Topology.CWComplex.cell (univ : Set CompletedFrameSpace) 2) = 192 ∧
      (∀ n ≥ 3, IsEmpty (Topology.CWComplex.cell (univ : Set CompletedFrameSpace) n)) ∧
      cellEulerCharacteristic cw = -48 ∧
      ∀ g : ℕ, orientableSurfaceEulerValue g = cellEulerCharacteristic cw ↔ g = 25 := by
  obtain ⟨compact,hausdorff,connected,countable,atlas⟩ := actual_completed_development_is_closed_surface
  obtain ⟨cw,finite,vertices,edges,faces,high⟩ := completed_development_finite_CW
  refine ⟨compact,hausdorff,connected,countable,atlas,actual_spherical_development_polygon_orientation,
    cw,finite,vertices,edges,faces,high,?_,?_⟩
  · unfold cellEulerCharacteristic
    dsimp only
    rw [vertices,edges,faces]
    norm_num
  · intro g
    unfold cellEulerCharacteristic
    dsimp only
    rw [vertices,edges,faces]
    unfold orientableSurfaceEulerValue
    omega

end D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopment
