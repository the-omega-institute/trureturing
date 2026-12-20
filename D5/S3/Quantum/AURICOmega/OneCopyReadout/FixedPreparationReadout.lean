/- GID: D5/S3/Quantum/AURICOmega/OneCopyReadout/FixedPreparationReadout
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/OneCopyReadout/FixedPreparationReadout
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A single trace-weighted preparation map realizes the fixed one-copy stochastic law for every admitted table. -/
import D5.S3.Quantum.AURICOmega.OneCopyReadout.ExactStochasticLaws

namespace D5.S3.Quantum.AURICOmega.OneCopyReadout

open Dichotomy (canonicalAction)
open OrderedReadout (FixedColumns SuccessReadout fixed_law)
open D5.S3.Quantum.Foundation.FiniteKrausChannel (flattenCStar)
open D5.S3.Quantum.Foundation.FiniteKrausChannel.PhyslibLeaf (MatrixMap)
open scoped _root_.Matrix BigOperators CStarAlgebra ComplexOrder MatrixOrder Kronecker

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

private def fixedPrep (E τ : Matrix I I ℂ) : MatrixMap I I ℂ where
  toFun X := (E * X).trace • τ
  map_add' X Y := by simp [Matrix.mul_add, Matrix.trace_add, add_smul]
  map_smul' c X := by simp [Matrix.mul_smul, Matrix.trace_smul, smul_smul]

/-- The trace pairing of a positive effect with every block of a positive
amplified input is itself a positive spectator matrix. -/
private theorem positive_trace_blocks (k : ℕ) (E : Matrix I I ℂ)
    (hE : E.PosSemidef) (X : CStarMatrix (Fin k) (Fin k) (CStarMatrix I I ℂ))
    (hX : 0 ≤ X) :
    (Matrix.of fun r s => (E * CStarMatrix.ofMatrix.symm (X r s)).trace).PosSemidef := by
  classical
  let A : Matrix (I × Fin k) (I × Fin k) ℂ :=
    CStarMatrix.ofMatrix.symm (flattenCStar k X)
  have hA : A.PosSemidef := Matrix.nonneg_iff_posSemidef.mp
    (map_nonneg CStarMatrix.ofMatrixStarAlgEquiv.symm (map_nonneg (flattenCStar k) hX))
  let S : Matrix I I ℂ := CFC.sqrt E
  have hS : S.conjTranspose = S :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg E)).isHermitian.eq
  have hES : S * S.conjTranspose = E := by
    rw [hS]
    exact CFC.sqrt_mul_sqrt_self _ hE.nonneg
  let V (i : I) : Matrix (I × Fin k) (Fin k) ℂ :=
    Matrix.of fun p r => if p.2 = r then S p.1 i else 0
  have hpos : (∑ i : I, (V i).conjTranspose * A * V i).PosSemidef :=
    Matrix.posSemidef_sum _ (fun i _ => hA.conjTranspose_mul_mul_same (V i))
  have heq : (∑ i : I, (V i).conjTranspose * A * V i) =
      (Matrix.of fun r s => (E * CStarMatrix.ofMatrix.symm (X r s)).trace) := by
    ext r s
    have hentry (i : I) : ((V i).conjTranspose * A * V i) r s =
        ∑ j : I, ∑ l : I, star (S l i) * A (l,r) (j,s) * S j i := by
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, V,
        ite_mul, mul_ite, Finset.sum_mul, apply_ite]
    simp only [Matrix.sum_apply, hentry, Matrix.of_apply]
    rw [← hES]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro i _
    change star (S l i) * X r s l j * S j i = S j i * star (S l i) * X r s l j
    ring
  exact heq ▸ hpos

/-- The positive semidefinite effect and fixed output matrix define a completely
positive map with exactly the trace-weighted action. The amplified image
is the Kronecker product of the output state and the positive trace matrix. -/
theorem fixed_preparation_exists (E τ : Matrix I I ℂ) (effect : E.PosSemidef) (state : τ.PosSemidef) :
    ∃ Φ : CompletelyPositiveMap (CStarMatrix I I ℂ) (CStarMatrix I I ℂ),
      ∀ X : Matrix I I ℂ,
        CStarMatrix.ofMatrix.symm (Φ (CStarMatrix.ofMatrix X)) = (E * X).trace • τ := by
  let f := CStarMatrix.ofMatrixₗ.toLinearMap.comp
    ((fixedPrep E τ).comp CStarMatrix.ofMatrixₗ.symm.toLinearMap)
  let Φ : CompletelyPositiveMap (CStarMatrix I I ℂ) (CStarMatrix I I ℂ) :=
    { toLinearMap := f
      map_cstarMatrix_nonneg' := by
        intro k X hX
        have hB := positive_trace_blocks k E effect X hX
        have h := state.kronecker hB
        have heq : CStarMatrix.ofMatrix.symm (flattenCStar k (X.map f)) =
            τ ⊗ₖ (Matrix.of fun r s => (E * CStarMatrix.ofMatrix.symm (X r s)).trace) := by
          ext ⟨i,r⟩ ⟨j,s⟩
          change (E * CStarMatrix.ofMatrix.symm (X r s)).trace * τ i j =
            τ i j * (E * CStarMatrix.ofMatrix.symm (X r s)).trace
          ring
        have hflat : 0 ≤ flattenCStar k (X.map f) := by
          change 0 ≤ CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm (flattenCStar k (X.map f)))
          rw [heq]
          exact map_nonneg CStarMatrix.ofMatrixStarAlgEquiv h.nonneg
        exact map_nonneg (flattenCStar k).symm hflat }
  exact ⟨Φ, fun _ => rfl⟩

/-- The completely positive map is chosen before the stochastic table.
With a strictly positive bounded effect, its successful readouts are
exactly the tables with the fixed-state column relations. -/
theorem fixed_preparation_readout [Nonempty I] (E τ : Matrix I I ℂ)
    (effect : E.PosDef) (bounded : ((1 : Matrix I I ℂ) - E).PosSemidef)
    (state : τ.PosSemidef) (output_trace : τ.trace = 1) :
    ∃ Φ : CompletelyPositiveMap (CStarMatrix I I ℂ) (CStarMatrix I I ℂ),
      (∀ X, canonicalAction Φ X = (E * X).trace • τ) ∧
      (∀ K, SuccessReadout Φ K ↔ FixedColumns K τ) := by
  obtain ⟨Φ, action⟩ := fixed_preparation_exists E τ effect.posSemidef state
  exact ⟨Φ, action, fun K => fixed_law Φ K E τ effect bounded output_trace action⟩

#print axioms fixed_preparation_exists
#print axioms fixed_preparation_readout

end

end D5.S3.Quantum.AURICOmega.OneCopyReadout
