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
open D5.S3.Quantum.Foundation.FiniteKrausChannel (canonicalCPOfPhyslib)
open D5.S3.Quantum.Foundation.FiniteKrausChannel.PhyslibLeaf (MatrixMap)
open scoped _root_.Matrix BigOperators CStarAlgebra ComplexOrder MatrixOrder Kronecker

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

private def fixedPrep (E τ : Matrix I I ℂ) : MatrixMap I I ℂ where
  toFun X := (E * X).trace • τ
  map_add' X Y := by simp [Matrix.mul_add, Matrix.trace_add, add_smul]
  map_smul' c X := by simp [Matrix.mul_smul, Matrix.trace_smul, smul_smul]

/-- The positive effect and fixed output density define a canonical
completely positive map with exactly the trace-weighted preparation action. -/
theorem fixed_preparation_exists (E τ : Matrix I I ℂ) (effect : E.PosSemidef) (state : τ.PosSemidef) :
    ∃ Φ : CompletelyPositiveMap (CStarMatrix I I ℂ) (CStarMatrix I I ℂ),
      ∀ X : Matrix I I ℂ,
        CStarMatrix.ofMatrix.symm (Φ (CStarMatrix.ofMatrix X)) = (E * X).trace • τ := by
  have choi : (fixedPrep E τ).choi_matrix = τ ⊗ₖ Eᵀ := by
    ext ⟨out₁,in₁⟩ ⟨out₂,in₂⟩
    change ((E * Matrix.single in₁ in₂ (1 : ℂ)).trace • τ) out₁ out₂ =
      τ out₁ out₂ * E in₂ in₁
    rw [Matrix.trace_mul_single, MulOpposite.op_one, one_smul, Matrix.smul_apply, smul_eq_mul, mul_comm]
  have cp := (MatrixMap.choi_PSD_iff_CP_map (fixedPrep E τ)).mpr
    (choi ▸ state.kronecker effect.transpose)
  exact ⟨canonicalCPOfPhyslib _ cp, fun _ => rfl⟩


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
