/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATTetrahedronMetric
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATTetrahedronMetric
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Polarizing the six squared edge lengths of one tetrahedron recovers every inner product of its transported octant directions. Strictly feasible triangular faces alone do not imply a realizable tetrahedron. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATCoordinateClearing

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATTetrahedronMetric
set_option autoImplicit false

open TwoSquareTransfer KleinOctantSATPivotCoordinates KleinOctantSATCoordinateClearing
open D5.S3.Geometry.UnitQuaternions.OctantEdgeSumFrame
abbrev Spokes (K : Type*) := Fin 3 → Fin 3 → K
abbrev Lengths (K : Type*) := Fin 6 → K
variable {K : Type*} [CommRing K]

/-- Root the tetrahedron at the origin, with the three other vertices as spokes. -/
def squared (D : Spokes K) : Lengths K :=
  ![pair (D 0) (D 0), pair (D 1) (D 1), pair (D 2) (D 2),
    pair (D 0-D 1) (D 0-D 1), pair (D 0-D 2) (D 0-D 2), pair (D 1-D 2) (D 1-D 2)]

def push (D : Spokes K) (x : Fin 3 → K) (k : Fin 3) := x 0*D 0 k+x 1*D 1 k+x 2*D 2 k

theorem push_add (D : Spokes ℚ) (u v : Vertex) :
    push D (coords (u.add v)) = push D (coords u)+push D (coords v) := by
  funext k
  simp [push,coords,Vertex.add]
  ring

def rays (D : Spokes ℚ) (i : Address) := push D (native i)

/-- The six linear coefficients multiply the squared lengths in the order
OA, OB, OC, AB, AC, BC. -/
def coeff (x y : Triple) : Lengths ℚ :=
  let h := fun (a b : Fin 3) => (x a*y b+x b*y a)/2
  ![x 0*y 0+h 0 1+h 0 2,x 1*y 1+h 0 1+h 1 2,x 2*y 2+h 0 2+h 1 2,-h 0 1,-h 0 2,-h 1 2]

def read (c : ℚ →+* K) (L : Lengths K) (x y : Triple) : K := ∑ k, c (coeff x y k)*L k

theorem polarized (D : Spokes ℚ) (x y : Triple) :
    read (RingHom.id ℚ) (squared D) x y=pair (push D x) (push D y) := by
  simp [read,Fin.sum_univ_succ,coeff,squared,pair,push]
  ring

def reference : Spokes ℚ := ![![1,0,0],![0,1,0],![0,0,1]]

theorem reference_lengths : squared reference=![1,1,1,2,2,2] := by
  funext k
  fin_cases k <;> norm_num [squared,reference,pair,Fin.sum_univ_three]

theorem reference_rays : rays reference=native := by
  funext i k
  fin_cases k <;> simp [rays,push,reference]

/-- Four times the squared parallelogram area, expressed in three squared side lengths. -/
def heron (a b c : ℝ) := 4*a*b-(a+b-c)^2

def strictFaces (L : Lengths ℝ) :=
  0<heron (L 0) (L 1) (L 3) ∧ 0<heron (L 0) (L 2) (L 4) ∧
  0<heron (L 1) (L 2) (L 5) ∧ 0<heron (L 3) (L 4) (L 5)

theorem sum_norm (D : Spokes ℝ) : pair (D 0+D 1+D 2) (D 0+D 1+D 2)=
    3*(squared D 0+squared D 1+squared D 2)-(squared D 3+squared D 4+squared D 5) := by
  simp [squared,pair,Fin.sum_univ_three]
  ring

theorem incompatible_faces :
    let L : Lengths ℝ := ![4,4,4,15,15,15]
    strictFaces L ∧ ¬∃ D : Spokes ℝ, squared D=L := by
  dsimp only
  constructor
  · norm_num [strictFaces,heron]
  · rintro ⟨D,h⟩
    have id := sum_norm D
    rw [h] at id
    norm_num at id
    have nn (z : Fin 3 → ℝ) : 0≤pair z z := Finset.sum_nonneg fun k _ => mul_self_nonneg (z k)
    linarith [nn (D 0+D 1+D 2)]


end D5.S3.Geometry.AngularReadouts.KleinOctantSATTetrahedronMetric
