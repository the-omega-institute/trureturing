/- GID: D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/OctantGeometry
   generality: G
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/OctantGeometry
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Every simply branched octant double cover is nonorientable and has twelve corners at each vertex. -/

import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.CellGluing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring

namespace D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.OctantGeometry

open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.CellGluing

private def increasingEdgeOrientation (corners : Bool → Corner) : Bool :=
  (corners false + 1) == corners true

private def orientationTwist (e : Edge) : Bool :=
  increasingEdgeOrientation (lowerCorners e) == increasingEdgeOrientation (upperCorners e)

/-- Opposite induced orientations on each glued edge characterize an orientation
of the lifted triangles. -/
def ConsistentOrientation (x : Labels) (positive : Face → Bool → Bool) : Prop :=
  ∀ (e : Edge) (sheet : Bool),
    positive (upperFace e) (sheet ^^ x e) = (positive (lowerFace e) sheet ^^ orientationTwist e)

private theorem rename_orientation (x : Labels) (rename : Face → Bool)
    (positive : Face → Bool → Bool) (valid : ConsistentOrientation x positive) :
    ConsistentOrientation (renameSheets rename x) (fun f b => positive f (b ^^ rename f)) := by
  intro e sheet
  have changeSheet :
      ((sheet ^^ renameSheets rename x e) ^^ rename (upperFace e)) =
        ((sheet ^^ rename (lowerFace e)) ^^ x e) := by
    unfold renameSheets
    cases sheet <;> cases (x e) <;> cases (rename (lowerFace e)) <;>
      cases (rename (upperFace e)) <;> rfl
  change positive (upperFace e) ((sheet ^^ renameSheets rename x e) ^^ rename (upperFace e)) =
    (positive (lowerFace e) (sheet ^^ rename (lowerFace e)) ^^ orientationTwist e)
  rw [changeSheet]
  exact valid e (sheet ^^ rename (lowerFace e))

private theorem no_complement_fixed (b : Bool) : b ≠ !b := by
  cases b <;> decide

private theorem normal_no_orientation (a b : Bool) (positive : Face → Bool → Bool) :
    ¬ ConsistentOrientation (normalLabels a b) positive := by
  intro valid
  cases a
  · have along2 := valid 2 false
    have along10 := valid 10 false
    have along9 := valid 9 false
    have along1 := valid 1 false
    change positive 5 false = (positive 0 false ^^ false) at along2
    change positive 5 false = (positive 6 false ^^ false) at along10
    change positive 7 false = (positive 6 false ^^ false) at along9
    change positive 7 false = (positive 0 false ^^ true) at along1
    simp only [Bool.xor_false, Bool.xor_true] at along2 along10 along9 along1
    exact no_complement_fixed _ (along2.symm.trans
      (along10.trans (along9.symm.trans along1)))
  · have along5 := valid 5 false
    have along3 := valid 3 false
    have along7 := valid 7 false
    have along6 := valid 6 false
    have along10 := valid 10 false
    have along9 := valid 9 false
    change positive 7 false = (positive 2 false ^^ false) at along5
    change positive 3 false = (positive 2 false ^^ false) at along3
    change positive 3 false = (positive 4 false ^^ true) at along7
    change positive 5 false = (positive 4 false ^^ false) at along6
    change positive 5 false = (positive 6 false ^^ false) at along10
    change positive 7 false = (positive 6 false ^^ false) at along9
    simp only [Bool.xor_false, Bool.xor_true] at along5 along3 along7 along6 along10 along9
    have endpoint := along9.trans (along10.symm.trans along6)
    have other := along5.trans (along3.symm.trans along7)
    exact no_complement_fixed _ (endpoint.symm.trans other)

/-- Every simply branched double lift of the eight-octant gluing is nonorientable. -/
theorem simply_branched_nonorientable (x : Labels) (branch : SimplyBranched x) :
    ¬ ∃ positive, ConsistentOrientation x positive := by
  rintro ⟨positive, valid⟩
  obtain ⟨rename, a, b, _, standard⟩ := every_branch_gluing_has_normal_form x branch
  have renamed := rename_orientation x rename positive valid
  rw [standard] at renamed
  exact normal_no_orientation a b _ renamed

/-- The ordered corners of all lifted faces which meet one filled vertex. -/
abbrev CornerIncidence {x : Labels} (q : CoverVertex x) :=
  { c : LiftedCorner // Quot.mk (gluedCorner x) c = q }

private noncomputable def cornerIncidenceEquiv (x : Labels) (branch : SimplyBranched x)
    (q : CoverVertex x) : CornerIncidence q ≃ Fin 6 × Bool where
  toFun a := a.val.2
  invFun p := ⟨(vertexProjection x q, p), (verticesOfBranched x branch).injective rfl⟩
  left_inv a := by
    apply Subtype.ext
    change (vertexProjection x q, a.val.2) = a.val
    have base : vertexProjection x q = a.val.1 :=
      congrArg (vertexProjection x) a.property.symm
    exact Prod.ext base rfl
  right_inv _ := rfl

private theorem corner_incidence_count (x : Labels) (branch : SimplyBranched x)
    (q : CoverVertex x) : Nat.card (CornerIncidence q) = 12 := by
  rw [Nat.card_congr (cornerIncidenceEquiv x branch q), Nat.card_eq_fintype_card]
  decide

/-- The total angle at a lifted cone of right-angled spherical octants. -/
theorem octant_cone_angle (x : Labels) (branch : SimplyBranched x)
    (q : CoverVertex x) :
    (Nat.card (CornerIncidence q) : ℝ) * (Real.pi / 2) = 6 * Real.pi := by
  rw [corner_incidence_count x branch q]
  push_cast
  ring

/-- Face spherical excess, total vertex deficit, and their Euler sum for the lift. -/
theorem octant_curvature (x : Labels) (branch : SimplyBranched x) :
    let faceCurvature := (Nat.card (Face × Bool) : ℝ) * (3 * (Real.pi / 2) - Real.pi)
    let vertexDeficit := (Nat.card (CoverVertex x) : ℝ) * (2 * Real.pi - 6 * Real.pi)
    faceCurvature = 8 * Real.pi ∧ vertexDeficit = -16 * Real.pi ∧
      faceCurvature + vertexDeficit = 2 * Real.pi *
        ((Nat.card (CoverVertex x) : ℝ) - Nat.card (Edge × Bool) + Nat.card (Face × Bool)) := by
  dsimp only
  rw [Nat.card_congr (verticesOfBranched x branch)]
  have faceCount : Nat.card (Face × Bool) = 16 := by
    rw [Nat.card_eq_fintype_card]
    decide
  have edgeCount : Nat.card (Edge × Bool) = 24 := by
    rw [Nat.card_eq_fintype_card]
    decide
  have coneCount : Nat.card Vertex = 4 := by
    rw [Nat.card_eq_fintype_card]
    decide
  rw [faceCount, edgeCount, coneCount]
  push_cast
  constructor
  · ring
  constructor <;> ring

end D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.OctantGeometry
