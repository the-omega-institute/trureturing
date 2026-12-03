/- GID: D5/S3/Geometry/UnitQuaternions/OctantEdgeSumFrame
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/OctantEdgeSumFrame
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: [mathlib/module/Mathlib.Algebra.Group.Nat.Even, mathlib/module/Mathlib.Algebra.Quaternion, mathlib/module/Mathlib.Data.List.Sort]
   utility: kind=bounded-enumeration; basis=refutes=gid:D5/S3/Geometry/UnitQuaternions/OctantEdgeSumFrame.claim; result=D5/S3/Geometry/UnitQuaternions/OctantEdgeSumFrame.result; claim=D5/S3/Geometry/UnitQuaternions/OctantEdgeSumFrame.claim
   digest: Certifies the depth-three octant edge-sum frame, its square-class histogram, and its central integer quaternion product; refutes universal edge squareness. -/

import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.Quaternion
import Mathlib.Data.List.Sort

/-!
# The depth-three octant edge-sum frame

The three corner children and the central child of each oriented triangle use the
unnormalized sums of adjacent vertices. This module computes the finite frame
arithmetic and the central equal-norm Hamilton product.
-/

set_option autoImplicit false

namespace D5.S3.Geometry.UnitQuaternions.OctantEdgeSumFrame

open scoped Quaternion

/-- Integer ray representatives in the positive coordinate octant. -/
structure Vertex where
  x : ℕ
  y : ℕ
  z : ℕ
  deriving DecidableEq, BEq

def Vertex.add (u v : Vertex) : Vertex :=
  ⟨u.x + v.x, u.y + v.y, u.z + v.z⟩

def Vertex.dot (u v : Vertex) : ℕ :=
  u.x * v.x + u.y * v.y + u.z * v.z

def Vertex.sqNorm (v : Vertex) : ℕ :=
  v.dot v

/-- The vertices of an oriented face, in boundary traversal order. -/
structure Triangle where
  a : Vertex
  b : Vertex
  c : Vertex
  deriving DecidableEq

def root : Triangle :=
  ⟨⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, 0, 1⟩⟩

def centralChild (t : Triangle) : Triangle :=
  ⟨t.a.add t.b, t.b.add t.c, t.c.add t.a⟩

/-- The three corner children followed by the central child. -/
def split (t : Triangle) : List Triangle :=
  let center := centralChild t
  [⟨t.a, center.a, center.c⟩, ⟨center.a, t.b, center.b⟩,
    ⟨center.c, center.b, t.c⟩, center]

def frame : List Triangle :=
  (([root].flatMap split).flatMap split).flatMap split

def vertices : List Vertex :=
  (frame.flatMap fun t => [t.a, t.b, t.c]).eraseDups

/-- The distinct squared vertex norms in increasing order. -/
def norms : List ℕ :=
  (vertices.map Vertex.sqNorm).eraseDups.insertionSort (· ≤ ·)

/-- The count assigned by the three edge square tests. The natural-number
`IsSquare` decision uses the unbounded square root. -/
def squareClassCount (t : Triangle) : ℕ :=
  let ab := decide (IsSquare (t.a.sqNorm * t.b.sqNorm))
  let bc := decide (IsSquare (t.b.sqNorm * t.c.sqNorm))
  let ca := decide (IsSquare (t.c.sqNorm * t.a.sqNorm))
  if ab && bc && ca then 1 else if ab || bc || ca then 2 else 4

def squareClassHistogram : List ℕ :=
  [1, 2, 4].map fun k => (frame.filter fun t => squareClassCount t == k).length

def centralLeaf : Triangle :=
  centralChild (centralChild (centralChild root))

/-- The integer edge factor for an equal-norm pair, with vector part `u × v`. -/
private def equalNormEdge (u v : Vertex) : ℍ[ℤ] :=
  ⟨(u.sqNorm : ℤ) + (u.dot v : ℤ),
    (u.y : ℤ) * v.z - (u.z : ℤ) * v.y,
    (u.z : ℤ) * v.x - (u.x : ℤ) * v.z,
    (u.x : ℤ) * v.y - (u.y : ℤ) * v.x⟩

/-- The central leaf's oriented Hamilton product, with later edges on the left. -/
def centralBoundary : ℍ[ℤ] :=
  let t := centralLeaf
  equalNormEdge t.c t.a * (equalNormEdge t.b t.c * equalNormEdge t.a t.b)

/-- The entire finite arithmetic certificate, including the central leaf's
integer product and squared vector-to-scalar ratio. -/
theorem frame_certificate :
    frame.length = 64 ∧
    vertices.length = 45 ∧
    norms = [1, 2, 5, 6, 10, 13, 14, 18, 21, 22] ∧
    (frame.all fun t => 0 < t.a.dot t.b && 0 < t.b.dot t.c && 0 < t.c.dot t.a) = true ∧
    squareClassHistogram = [1, 21, 42] ∧
    centralLeaf ∈ frame ∧
    centralLeaf.a.sqNorm = 22 ∧ centralLeaf.b.sqNorm = 22 ∧ centralLeaf.c.sqNorm = 22 ∧
    centralBoundary = ⟨88 * 935, 88 * 8, 88 * 12, 88 * 12⟩ ∧
    79475 * (centralBoundary.imI ^ 2 + centralBoundary.imJ ^ 2 + centralBoundary.imK ^ 2) =
      32 * centralBoundary.re ^ 2 := by
  refine ⟨rfl, rfl, ?_, rfl, ?_, ?_, rfl, rfl, rfl, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply Quaternion.ext <;> decide +kernel
  · decide +kernel

/-- Every depth-three face has square products of squared norms on all three edges. -/
def claim : Prop :=
  ∀ t ∈ frame, IsSquare (t.a.sqNorm * t.b.sqNorm) ∧
    IsSquare (t.b.sqNorm * t.c.sqNorm) ∧ IsSquare (t.c.sqNorm * t.a.sqNorm)

/-- The first corner taken three times has an edge with squared-norm product ten. -/
theorem result : ¬ claim := by
  intro h
  have not_square : ¬ IsSquare (10 : ℕ) := by decide +kernel
  exact not_square (h ⟨⟨1, 0, 0⟩, ⟨3, 1, 0⟩, ⟨3, 0, 1⟩⟩ (by decide)).1

end D5.S3.Geometry.UnitQuaternions.OctantEdgeSumFrame
