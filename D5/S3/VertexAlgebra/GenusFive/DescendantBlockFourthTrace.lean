/- GID: D5/S3/VertexAlgebra/GenusFive/DescendantBlockFourthTrace
   generality: G
   mirror-B: D5/B/S3/VertexAlgebra/GenusFive/DescendantBlockFourthTrace
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Fourth trace correction for scalar-coupled blocks of finite matrices. -/

module

public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring

public section

namespace Matrix

/-- If the rectangular couplings intertwine the primary block with a scalar and
compose to a scalar on the added block, the fourth trace correction is the same
in every added direction. -/
theorem trace_fromBlocks_pow_four
    {R X Y : Type*} [CommSemiring R] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    (A : Matrix X X R) (B : Matrix X Y R) (C : Matrix Y X R) (a d z : R)
    (hAB : A * B = a • B) (hCA : C * A = a • C)
    (hCB : C * B = z • (1 : Matrix Y Y R)) :
    trace (fromBlocks A B C (d • (1 : Matrix Y Y R)) ^ 4) =
      trace (A ^ 4) + (Fintype.card Y : R) *
        (d ^ 4 + 4 * z * (a ^ 2 + a * d + d ^ 2) + 2 * z ^ 2) := by
  have traceBlocks (P : Matrix X X R) (Q : Matrix X Y R)
      (S : Matrix Y X R) (T : Matrix Y Y R) :
      trace (fromBlocks P Q S T) = trace P + trace T := by
    simp only [trace, diag_apply, Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₂₂]
  let M := fromBlocks A B C (d • (1 : Matrix Y Y R))
  change trace (M ^ 4) = _
  have square : M ^ 2 =
      fromBlocks (A ^ 2 + B * C) ((a + d) • B) ((a + d) • C)
        ((z + d ^ 2) • (1 : Matrix Y Y R)) := by
    simp only [M, pow_two, fromBlocks_multiply, hAB, hCA, hCB, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul, ← add_smul]
  have leftCoupling : A ^ 2 * (B * C) = a ^ 2 • (B * C) := by
    rw [← Matrix.mul_assoc (A ^ 2) B C, pow_two A, Matrix.mul_assoc A A B,
      hAB, Matrix.mul_smul A a B, hAB, smul_smul, Matrix.smul_mul, pow_two a]
  have rightTrace : trace ((B * C) * A ^ 2) = trace (a ^ 2 • (B * C)) := by
    rw [trace_mul_comm (B * C) (A ^ 2), leftCoupling]
  have selfCoupling : (B * C) * (B * C) = z • (B * C) := by
    rw [Matrix.mul_assoc B C (B * C), ← Matrix.mul_assoc C B C, hCB,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]
  have traceBC : trace (B * C) = z * (Fintype.card Y : R) := by
    rw [trace_mul_comm B C, hCB, trace_smul, trace_one, smul_eq_mul]
  rw [show M ^ 4 = M ^ 2 * M ^ 2 from pow_add M 2 2]
  simp only [square, fromBlocks_multiply, traceBlocks, Matrix.add_mul, Matrix.mul_add,
    ← pow_add A 2 2, leftCoupling, selfCoupling, Matrix.smul_mul, Matrix.mul_smul,
    hCB, Matrix.one_mul, smul_smul, trace_add, rightTrace,
    trace_smul, traceBC, trace_one, smul_eq_mul]
  ring

end Matrix
