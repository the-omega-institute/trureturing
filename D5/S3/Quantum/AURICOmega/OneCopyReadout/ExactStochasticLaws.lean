/- GID: D5/S3/Quantum/AURICOmega/OneCopyReadout/ExactStochasticLaws
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/OneCopyReadout/ExactStochasticLaws
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact canonical success branches and stochastic column laws for one input copy. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Quantum.AURICOmega.OneCopyReadout.KrausDichotomy
import D5.S3.Quantum.AURICOmega.OneCopyReadout.OrderedSlots

namespace D5.S3.Quantum.AURICOmega.OneCopyReadout

open private canonicalCPOfPhyslib
  from D5.S3.Quantum.Foundation.FiniteKrausChannel

open private canonicalAction from D5.S3.Quantum.AURICOmega.OneCopyReadout.KrausDichotomy
open private slots slots_smul slots_sum_eq_one weighted probabilityColumns identityColumn
  from D5.S3.Quantum.AURICOmega.OneCopyReadout.OrderedSlots

noncomputable section

namespace SuccessBranches
open scoped Matrix BigOperators CStarAlgebra ComplexOrder MatrixOrder Kronecker
open D5.S3.Quantum.Foundation.FiniteKrausChannel (flattenCStar flatten_intertwines)
open D5.S3.Quantum.Foundation.FiniteKrausChannel.PhyslibLeaf (MatrixMap)

variable {I : Type*} [Fintype I] [DecidableEq I]

private def fixedPrep (E τ : Matrix I I ℂ) : MatrixMap I I ℂ where
  toFun X := (E * X).trace • τ
  map_add' X Y := by simp [Matrix.mul_add, Matrix.trace_add, add_smul]
  map_smul' c X := by simp [Matrix.mul_smul, Matrix.trace_smul, smul_smul]

private theorem trace_mul_single (E : Matrix I I ℂ) (i j : I) :
    (E * Matrix.single i j (1 : ℂ)).trace = E j i := by
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      simp [Ne.symm hk]
    · simp
  · intro k _ hk
    simp [Ne.symm hk]
  · simp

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
    rw [trace_mul_single, Matrix.smul_apply, smul_eq_mul, mul_comm]
  have cp := (MatrixMap.choi_PSD_iff_CP_map (fixedPrep E τ)).mpr
    (choi ▸ state.kronecker effect.transpose)
  exact ⟨canonicalCPOfPhyslib _ cp, fun _ => rfl⟩

/-- A positive scaled unitary conjugation is a canonical completely positive map. -/
theorem scaled_unitary_exists (U : Matrix I I ℂ) (α : ℝ) (positive : 0 ≤ α) :
    ∃ Φ : CompletelyPositiveMap (CStarMatrix I I ℂ) (CStarMatrix I I ℂ),
      ∀ X : Matrix I I ℂ,
        CStarMatrix.ofMatrix.symm (Φ (CStarMatrix.ofMatrix X)) = (α : ℂ) • (U * X * Uᴴ) := by
  let K : Unit → Matrix I I ℂ := fun _ => (Real.sqrt α : ℂ) • U
  have h := MatrixMap.of_kraus_isCompletelyPositive K
  refine ⟨canonicalCPOfPhyslib _ h, fun X => ?_⟩
  change (MatrixMap.of_kraus K K) X = _
  simp only [MatrixMap.of_kraus, LinearMap.sum_apply, LinearMap.coe_mk, AddHom.coe_mk,
    Fintype.sum_unique, K, Matrix.smul_mul, Matrix.conjTranspose_smul, Matrix.mul_smul, smul_smul]
  congr 1
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt positive]

end SuccessBranches

namespace SuccessBranches
open scoped Matrix BigOperators ComplexOrder MatrixOrder
variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem psd_right_factor (X : Matrix I I ℂ) (pos : X.PosSemidef) :
    ∃ B : Matrix I I ℂ, X = B * Bᴴ := by
  obtain ⟨B, h⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp pos.nonneg
  refine ⟨Bᴴ, ?_⟩
  simpa [Matrix.star_eq_conjTranspose] using h

private theorem trace_pair_nonnegative (E X : Matrix I I ℂ) (effect : E.PosSemidef)
    (state : X.PosSemidef) : 0 ≤ (E * X).trace := by
  obtain ⟨B, rfl⟩ := psd_right_factor X state
  rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle]
  exact (effect.conjTranspose_mul_mul_same B).trace_nonneg

private theorem trace_pair_positive (E X : Matrix I I ℂ) (effect : E.PosDef)
    (state : X.PosSemidef) (nonzero : X ≠ 0) : 0 < (E * X).trace := by
  obtain ⟨B, rfl⟩ := psd_right_factor X state
  rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle]
  have positive := effect.posSemidef.conjTranspose_mul_mul_same B
  refine lt_of_le_of_ne positive.trace_nonneg (fun zero => ?_)
  have vanish := positive.trace_eq_zero_iff.mp zero.symm
  apply nonzero
  have Bzero : B = 0 := by
    ext i j
    by_contra entry
    have col : B.col j ≠ 0 := fun h => entry (congrFun h i)
    have strictly := effect.dotProduct_mulVec_pos col
    have diag := congrArg (fun M : Matrix I I ℂ => M j j) vanish
    have eq : (Bᴴ * E * B) j j = dotProduct (star (B.col j)) (E.mulVec (B.col j)) := by
      rw [Matrix.mul_assoc]
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.col, Matrix.conjTranspose_apply]
    rw [eq, Matrix.zero_apply] at diag
    exact (ne_of_gt strictly) diag
  simp [Bzero]

/-- An effect in the interval (0,I] yields a positive, trace-nonincreasing
success probability for every input density. -/
theorem fixed_success_probability (E τ X : Matrix I I ℂ)
    (effect : E.PosDef) (bounded : ((1 : Matrix I I ℂ) - E).PosSemidef)
    (output_trace : τ.trace = 1) (state : X.PosSemidef) (trace : X.trace = 1) :
    0 < ((E * X).trace • τ).trace ∧ ((E * X).trace • τ).trace ≤ 1 := by
  have nonzero : X ≠ 0 := by
    intro h
    simp [h] at trace
  have lower := trace_pair_positive E X effect state nonzero
  have upper := trace_pair_nonnegative (1 - E) X bounded state
  rw [Matrix.sub_mul, one_mul, Matrix.trace_sub, trace] at upper
  simp only [Matrix.trace_smul, smul_eq_mul, output_trace, mul_one]
  exact ⟨lower, sub_nonneg.mp upper⟩

/-- A scaled unitary gives the same probability on every input density. -/
theorem unitary_success_probability (U X : Matrix I I ℂ) (α : ℝ)
    (unitary : U ∈ Matrix.unitaryGroup I ℂ) (trace : X.trace = 1) :
    (((α : ℂ) • (U * X * Uᴴ))).trace = (α : ℂ) := by
  have h := Matrix.mem_unitaryGroup_iff'.mp unitary
  rw [Matrix.star_eq_conjTranspose] at h
  rw [Matrix.trace_smul, Matrix.trace_mul_cycle, h, one_mul, trace, smul_eq_mul, mul_one]

end SuccessBranches

namespace OrderedReadout
open scoped Matrix BigOperators ComplexOrder MatrixOrder CStarAlgebra
open Dichotomy (completely_positive_readout_dichotomy)
open OrderedSlots (monomial_slots identity_column_conditions constant_column_conditions)
open SuccessBranches (fixed_success_probability unitary_success_probability)

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

private def SuccessReadout (Φ : CompletelyPositiveMap (CStarMatrix I I ℂ) (CStarMatrix I I ℂ))
    (K : I × I → I → I → ℝ) : Prop :=
  ∀ X : Matrix I I ℂ, X.PosSemidef → X.trace = 1 →
    (0 < (canonicalAction Φ X).trace ∧ (canonicalAction Φ X).trace ≤ 1) ∧
    ∀ o, weighted (K o) X = slots (canonicalAction Φ X) o.1 o.2

private def reindex (p : Equiv.Perm I) (K : I × I → I → I → ℝ) : I × I → I → I → ℝ :=
  fun o => K (p o.1,p o.2)

private def PermutationColumns (K : I × I → I → I → ℝ) : Prop :=
  (∀ o a, K o a a = identityColumn o a a) ∧
  (∀ a b, a ≠ b → ∃ t : ℝ, t ∈ Set.Icc 0 1 ∧
      K (a,b) a b = t ∧ K (a,b) b a = 1-t ∧ K (b,a) a b = 1-t ∧ K (b,a) b a = t ∧
      ∀ o, o ≠ (a,b) → o ≠ (b,a) → K o a b = 0 ∧ K o b a = 0)

private def FixedColumns (K : I × I → I → I → ℝ) (τ : Matrix I I ℂ) : Prop :=
  (∀ o a, K o a a = slots τ o.1 o.2) ∧
  (∀ o a b, a ≠ b → K o a b + K o b a = 2 * slots τ o.1 o.2)

private theorem monomial_law
    (Φ : CompletelyPositiveMap (CStarMatrix I I ℂ) (CStarMatrix I I ℂ))
    (K : I × I → I → I → ℝ) (probability : probabilityColumns K)
    (p : Equiv.Perm I) (α : ℝ) (U : Matrix I I ℂ) (positive : 0 < α) (bounded : α ≤ 1)
    (unitary : U ∈ Matrix.unitaryGroup I ℂ) (support : ∀ r j, r ≠ p j → U r j = 0)
    (action : ∀ X, canonicalAction Φ X = (α : ℂ) • (U * X * Uᴴ)) :
    SuccessReadout Φ K ↔ PermutationColumns (reindex p K) := by
  have reindexed : probabilityColumns (reindex p K) := by
    refine ⟨fun o a b => probability.1 _ a b, fun a b => ?_⟩
    let q := Equiv.prodCongr p p
    change (∑ o, K (q o) a b) = 1
    rw [Equiv.sum_comp q (fun o => K o a b)]
    exact probability.2 a b
  have normalized (X : Matrix I I ℂ) (i j : I) :
      slots (canonicalAction Φ X) (p i) (p j) = slots X i j := by
    rw [action, slots_smul _ (Complex.ofReal_ne_zero.mpr positive.ne')]
    exact monomial_slots p U X unitary support i j
  have columns := identity_column_conditions (reindex p K) reindexed
  constructor
  · intro success
    apply columns.mp
    intro X pos trace o
    exact ((success X pos trace).2 (p o.1,p o.2)).trans (normalized X o.1 o.2)
  · intro cond X pos trace
    have success := unitary_success_probability U X α unitary trace
    refine ⟨?_, fun o => ?_⟩
    · rw [action, success]
      exact ⟨by exact_mod_cast positive, by exact_mod_cast bounded⟩
    · obtain ⟨i,j⟩ := o
      have q := columns.mpr cond X pos trace (p.symm i,p.symm j)
      have n := normalized X (p.symm i) (p.symm j)
      simpa only [reindex, Equiv.apply_symm_apply] using q.trans n.symm

private theorem fixed_law
    (Φ : CompletelyPositiveMap (CStarMatrix I I ℂ) (CStarMatrix I I ℂ))
    (K : I × I → I → I → ℝ) (E τ : Matrix I I ℂ) (effect : E.PosDef)
    (bounded : ((1 : Matrix I I ℂ) - E).PosSemidef) (traceτ : τ.trace = 1)
    (action : ∀ X, canonicalAction Φ X = (E * X).trace • τ) :
    SuccessReadout Φ K ↔ FixedColumns K τ := by
  have total (X : Matrix I I ℂ) (_ : X.PosSemidef) (trace : X.trace = 1) :
      (∑ a, ∑ b, slots X a b) = 1 := by
    apply slots_sum_eq_one
    intro h
    simp [h] at trace
  have successful (X : Matrix I I ℂ) (pos : X.PosSemidef) (trace : X.trace = 1) :
      0 < (canonicalAction Φ X).trace ∧ (canonicalAction Φ X).trace ≤ 1 := by
    rw [action]
    exact fixed_success_probability E τ X effect bounded traceτ pos trace
  have normalized (X : Matrix I I ℂ) (pos : X.PosSemidef) (trace : X.trace = 1) (o : I × I) :
      slots (canonicalAction Φ X) o.1 o.2 = slots τ o.1 o.2 := by
    rw [action]
    apply slots_smul
    intro zero
    have h := (successful X pos trace).1
    simp [action, zero] at h
  have columns := constant_column_conditions K (fun o => slots τ o.1 o.2) total
  constructor
  · intro success
    exact columns.mp (fun X pos trace o => ((success X pos trace).2 o).trans (normalized X pos trace o))
  · intro cond X pos trace
    exact ⟨successful X pos trace, fun o => (columns.mpr cond X pos trace o).trans (normalized X pos trace o).symm⟩

/-- The exact success branches and admissible stochastic matrices for
same-dimensional normalized squared-entry readout from one input copy. -/
theorem exact_stochastic_laws
    (Φ : CompletelyPositiveMap (CStarMatrix I I ℂ) (CStarMatrix I I ℂ))
    (K : I × I → I → I → ℝ) (probability : probabilityColumns K) :
    SuccessReadout Φ K ↔
      (∃ (p : Equiv.Perm I) (α : ℝ) (U : Matrix I I ℂ),
        0 < α ∧ α ≤ 1 ∧ U ∈ Matrix.unitaryGroup I ℂ ∧
        (∀ r j, r ≠ p j → U r j = 0) ∧
        (∀ X, canonicalAction Φ X = (α : ℂ) • (U * X * Uᴴ)) ∧
        PermutationColumns (reindex p K)) ∨
      (∃ E τ : Matrix I I ℂ, E.PosDef ∧ ((1 : Matrix I I ℂ) - E).PosSemidef ∧
        τ.PosSemidef ∧ τ.trace = 1 ∧ (∀ X, canonicalAction Φ X = (E * X).trace • τ) ∧
        FixedColumns K τ) := by
  constructor
  · intro success
    have cases := completely_positive_readout_dichotomy Φ (fun i j => K (i,j))
      (fun X pos trace i j => ((success X pos trace).2 (i,j)).symm)
      (fun X pos trace => (success X pos trace).1)
    rcases cases with ⟨p, α, U, positive, bounded, unitary, support, action⟩ | ⟨E, τ, effect, bounded, state, traceτ, action⟩
    · exact Or.inl ⟨p, α, U, positive, bounded, unitary, support, action,
        (monomial_law Φ K probability p α U positive bounded unitary support action).mp success⟩
    · exact Or.inr ⟨E, τ, effect, bounded, state, traceτ, action,
        (fixed_law Φ K E τ effect bounded traceτ action).mp success⟩
  · rintro (⟨p, α, U, positive, bounded, unitary, support, action, columns⟩ |
      ⟨E, τ, effect, bounded, _, traceτ, action, columns⟩)
    · exact (monomial_law Φ K probability p α U positive bounded unitary support action).mpr columns
    · exact (fixed_law Φ K E τ effect bounded traceτ action).mpr columns

end OrderedReadout

end

end D5.S3.Quantum.AURICOmega.OneCopyReadout
