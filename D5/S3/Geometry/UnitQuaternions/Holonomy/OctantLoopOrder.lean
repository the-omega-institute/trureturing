/- GID: D5/S3/Geometry/UnitQuaternions/Holonomy/OctantLoopOrder
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/Holonomy/OctantLoopOrder
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.Matrix.Trace]
   utility: none
   digest: The first distinguishing reference for two ordered octant loops has length two, or one with a third axis. -/

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace

namespace D5.S3.Geometry.UnitQuaternions.Holonomy.OctantLoopOrder

abbrev TangentMatrix := Matrix (Fin 3) (Fin 3) ℤ

def x : TangentMatrix := !![1, 0, 0; 0, 0, -1; 0, 1, 0]
def y : TangentMatrix := !![0, 0, 1; 0, 1, 0; -1, 0, 0]
def z : TangentMatrix := !![0, -1, 0; 1, 0, 0; 0, 0, 1]

/-- Orthogonal integer matrices of determinant one are the proper signed permutations. -/
def SameReadout (a b : TangentMatrix) : Prop :=
  ∃ g : TangentMatrix, g.transpose * g = 1 ∧ g.det = 1 ∧ a = g * b * g.transpose

private theorem trace_eq {a b : TangentMatrix} (h : SameReadout a b) :
    a.trace = b.trace := by
  obtain ⟨g, hg, _, rfl⟩ := h
  calc
    (g * b * g.transpose).trace = (g.transpose * (g * b)).trace :=
      Matrix.trace_mul_comm _ _
    _ = b.trace := by rw [← Matrix.mul_assoc, hg, Matrix.one_mul]

/-- The empty reference and the four signed single turns generate the same
conjugacy readout for both tested programs. Two appended turns suffice, or
one turn if the third axis is allowed. -/
theorem shortest_references :
    (∀ r ∈ ([1, x, x.transpose, y, y.transpose] : List TangentMatrix),
      SameReadout (r * (x * y)) (r * (y * x))) ∧
    (let r := x.transpose * y.transpose
     let c := r * (x * y)
     r * (y * x) = 1 ∧ c = !![0, -1, 0; 0, 0, 1; -1, 0, 0] ∧
       (∀ i, c i i = 0) ∧ c ^ 3 = 1 ∧
       ¬SameReadout c (r * (y * x))) ∧
    ((z * (x * y)).trace = -1 ∧ (z * (y * x)).trace = 1 ∧
      ¬SameReadout (z * (x * y)) (z * (y * x))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    have hx : x.transpose * x = 1 := by decide +kernel
    have hy : y * y.transpose = 1 := by decide +kernel
    have dx : x.det = 1 := by rw [Matrix.det_fin_three]; decide +kernel
    have dy : y.transpose.det = 1 := by rw [Matrix.det_fin_three]; decide +kernel
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact ⟨x, hx, dx, by decide +kernel⟩
    · exact ⟨x, hx, dx, by decide +kernel⟩
    · exact ⟨x, hx, dx, by decide +kernel⟩
    · exact ⟨y.transpose, hy, dy, by decide +kernel⟩
    · exact ⟨y.transpose, hy, dy, by decide +kernel⟩
  · dsimp only
    refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
    intro h
    exact (by decide +kernel :
      ((x.transpose * y.transpose) * (x * y)).trace ≠
        ((x.transpose * y.transpose) * (y * x)).trace) (trace_eq h)
  · refine ⟨by decide +kernel, by decide +kernel, ?_⟩
    intro h
    exact (by decide +kernel : (z * (x * y)).trace ≠ (z * (y * x)).trace) (trace_eq h)

end D5.S3.Geometry.UnitQuaternions.Holonomy.OctantLoopOrder
