/- GID: D5/S3/Quantum/Analysis/Hankel/FiniteSections/BlockDiagonal
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The trace norm of a diagonal family is the sum of the block trace norms. -/

import D5.S3.Quantum.Analysis.Hankel.FiniteSections.WrappedCrossings
import D5.S3.Quantum.Analysis.TraceClass.FinitePinching
import D5.S3.Quantum.Analysis.Hankel.TraceClassSeries

/-! The trace norm of a diagonal family is the sum of the block trace norms. -/

section

open ContinuousLinearMap InnerProductSpace
open TraceClassFiniteBlocks D5.S3.Quantum.Analysis.TraceClass
open scoped ComplexOrder

namespace D5.S3.Quantum.Analysis.Hankel
noncomputable section

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [Fintype ι] [DecidableEq ι]

private theorem coordinate_insertion_generic (i j : ι) (x : E) :
    coordinate i (insertion j x) = if i = j then x else 0 := by
  have h : (insertion j x : Blocks ι E) = PiLp.single 2 j x := by
    apply ext_inner_right ℂ
    intro y
    rw [insertion, ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, Fintype.sum_eq_single j]
    · simp [coordinate]
    · intro k hkj
      simp [hkj]
  rw [h]
  by_cases hij : i = j
  · subst j
    simp [coordinate]
  · simp [coordinate, hij]

private def cellCoordinateProjection (i : ι) : Blocks ι E →L[ℂ] Blocks ι E :=
  (insertion i).comp (coordinate i)

private theorem cellCoordinateProjection_orthogonal (i j : ι) (h : i ≠ j) :
    (cellCoordinateProjection i : Blocks ι E →L[ℂ] Blocks ι E) * cellCoordinateProjection j = 0 := by
  ext1 x
  change insertion i (coordinate i (insertion j (coordinate j x))) = 0
  rw [coordinate_insertion_generic, ite_eq_right h, map_zero]

private theorem cellCoordinateProjection_isStar (i : ι) :
    IsStarProjection (cellCoordinateProjection i : Blocks ι E →L[ℂ] Blocks ι E) := by
  apply isStarProjection_iff'.2
  constructor
  · ext1 x
    change insertion i (coordinate i (insertion i (coordinate i x))) =
      insertion i (coordinate i x)
    rw [coordinate_insertion_generic]
    simp
  · let C : Blocks ι E →L[ℂ] E := coordinate i
    change (C.adjoint.comp C).adjoint = C.adjoint.comp C
    rw [adjoint_comp, adjoint_adjoint]

def cellDiagonalBlock (i : ι) (T : TraceClass E) : TraceClass (Blocks ι E) :=
  TraceClass.ofOperator (isometricSandwich (blockInsertion (E := E) i) T.val)
    (isometricSandwich_traceNorm (blockInsertion (E := E) i) T.val (TraceClass.isTraceClass_coe T)).choose

private theorem cellDiagonalBlock_value (i : ι) (T : TraceClass E) (x : Blocks ι E) :
    (cellDiagonalBlock i T).val x = insertion i (T.val (coordinate i x)) := by
  have h₁ : (blockInsertion (E := E) i).toContinuousLinearMap = (insertion i : E →L[ℂ] Blocks ι E) := by
    ext x
    rfl
  change (isometricSandwich (blockInsertion (E := E) i) T.val) x = _
  rw [isometricSandwich, h₁, insertion, adjoint_adjoint]
  rfl

def cellDiagonal (T : ι → TraceClass E) : TraceClass (Blocks ι E) :=
  ∑ i, cellDiagonalBlock i (T i)

theorem cellDiagonal_apply (T : ι → TraceClass E) (x : Blocks ι E) (i : ι) :
    (cellDiagonal T).val x i = (T i).val (x i) := by
  let F := QuantumLogEnergy.operatorCLM (E := Blocks ι E)
  change coordinate i (F (cellDiagonal T) x) = (T i).val (coordinate i x)
  unfold cellDiagonal
  rw [map_sum, ContinuousLinearMap.sum_apply, map_sum]
  simp only [show ∀ j : ι, F (cellDiagonalBlock j (T j)) x =
    (cellDiagonalBlock j (T j)).val x from fun _ => rfl,
    cellDiagonalBlock_value, coordinate_insertion_generic]
  rw [Fintype.sum_eq_single i]
  · simp
  · intro j hj
    simp [Ne.symm hj]

theorem cellDiagonal_norm (T : ι → TraceClass E) : ‖cellDiagonal T‖ = ∑ i, ‖T i‖ := by
  let P (i : ι) : Blocks ι E →L[ℂ] Blocks ι E := cellCoordinateProjection i
  have hcompress (i : ι) :
      TraceClassCompression.compress (P i) (cellDiagonal T) = cellDiagonalBlock i (T i) := by
    apply Subtype.ext
    ext1 x
    change insertion i (coordinate i ((cellDiagonal T).val (insertion i (coordinate i x)))) =
      (cellDiagonalBlock i (T i)).val x
    rw [cellDiagonalBlock_value]
    change insertion i ((cellDiagonal T).val (insertion i (coordinate i x)) i) = _
    rw [cellDiagonal_apply]
    change insertion i ((T i).val (coordinate i (insertion i (coordinate i x)))) = _
    rw [coordinate_insertion_generic]
    simp
  have hn := (TraceClassCompression.norm_sum_compress_eq_and_le P cellCoordinateProjection_isStar
    cellCoordinateProjection_orthogonal (cellDiagonal T)).1
  simp_rw [hcompress] at hn
  rw [show cellDiagonal T = ∑ i, cellDiagonalBlock i (T i) from rfl, hn]
  apply Finset.sum_congr rfl
  intro i _
  exact (isometricSandwich_traceNorm (blockInsertion (E := E) i) (T i).val
    (TraceClass.isTraceClass_coe (T i))).choose_spec

end
end D5.S3.Quantum.Analysis.Hankel

end
