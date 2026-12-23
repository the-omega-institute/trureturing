/- GID: D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/RankLowerBound
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/RankLowerBound
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The trace of projections recovered on the common support forces the child rank bound. -/

import D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.ProjectionAlgebra
import D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.GramRelations
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Analysis.Matrix.Spectrum
import D5.S3.Quantum.Measurements.FiniteMemoryHistoryCapacity


namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild

/-- The denominator of the scalar sum of the four projections is in lowest
terms. It therefore divides the dimension recovered from their trace. -/
theorem odd_dimension_divides (k dimension totalRank : ℕ)
    (trace_relation : (2*k+1) * totalRank = (4*k) * dimension) :
    (2*k+1) ∣ dimension := by
  have odd : Odd (2*k+1) := ⟨k, by omega⟩
  have two := odd.coprime_two_right
  have kcop : (2*k+1).Coprime k :=
    ((Nat.coprime_mul_right_add_right k 1 2).2 (Nat.coprime_one_right k)).symm
  have dvd : (2*k+1) ∣ (4*k) * dimension := ⟨totalRank, trace_relation.symm⟩
  have four : (4*k) * dimension = 2*(2*(k*dimension)) := by ring
  rw [four] at dvd
  exact kcop.dvd_mul_left.mp (two.dvd_mul_left.mp (two.dvd_mul_left.mp dvd))

/-- A complementary pair of ranks on the nonzero support of a
factorization requires at least `k+1` rows in one child factor. -/
theorem child_bound_of_trace {k dimension totalRank a b budget : ℕ}
    (dimension_pos : 0 < dimension)
    (trace_relation : (2*k+1) * totalRank = (4*k) * dimension)
    (ranks : a+b=dimension) (boundA : a ≤ budget) (boundB : b ≤ budget) :
    k+1 ≤ budget := by
  have lower := Nat.le_of_dvd dimension_pos (odd_dimension_divides k dimension totalRank trace_relation)
  omega

end D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild

open Matrix
open scoped BigOperators ComplexConjugate ComplexOrder

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild

variable {K : Type*} [Fintype K] [DecidableEq K]

private theorem commute_inv_diagonal (d : K → ℂ) (A : Matrix K K ℂ)
    (commute : diagonal d * A = A * diagonal d) :
    diagonal (fun i => (d i)⁻¹) * A = A * diagonal (fun i => (d i)⁻¹) := by
  ext i j
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases same : d i = d j
  · rw [same, mul_comm]
  · have entry := congrFun (congrFun commute i) j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at entry
    have vanish : (d i - d j) * A i j = 0 := by
      rw [sub_mul, mul_comm (d j), entry, sub_self]
    have h := (mul_eq_zero.mp vanish).resolve_left (sub_ne_zero.mpr same)
    simp [h]

private theorem zero_column_of_square
    (d : K → ℂ) (A : Matrix K K ℂ) (self : A.IsHermitian)
    (square : A*A = A*diagonal d) {j : K} (zer : d j = 0) :
    ∀ i, A i j = 0 := by
  let v : K → ℂ := Pi.single j 1
  have hv : (diagonal d) *ᵥ v = 0 := by
    simp [v, zer]
  have hs : (Aᴴ*A) *ᵥ v = 0 := by
    rw [self.eq, square, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  have ha := (Matrix.conjTranspose_mul_self_mulVec_eq_zero A v).mp hs
  intro i
  simpa [v, Matrix.mulVec_single] using congrFun ha i

private theorem retain_supported_columns
    (d : K → ℂ) (A : Matrix K K ℂ) (self : A.IsHermitian)
    (square : A*A = A*diagonal d) :
    A * (diagonal d * diagonal (fun i => (d i)⁻¹)) = A := by
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  rw [Matrix.mul_diagonal]
  by_cases zer : d j = 0
  · simp [zer, zero_column_of_square d A self square zer i]
  · simp [zer]

/-- Recover an idempotent from a Hermitian summand whose product with
its complementary summand vanishes. Multiplication by the inverse on
the support does not change its rank. -/
theorem recover_projection_of_diagonal
    (d : K → ℂ) (A B : Matrix K K ℂ) (self : A.IsHermitian)
    (pair : A+B=diagonal d) (ab : A*B=0) (ba : B*A=0) :
    let S := diagonal (fun i => (d i)⁻¹)
    (S*A)*(S*A)=S*A ∧ (S*A).rank=A.rank := by
  dsimp only
  let T := diagonal d
  let S := diagonal (fun i => (d i)⁻¹)
  change (S*A)*(S*A)=S*A ∧ (S*A).rank=A.rank
  have square : A*A=A*T := by unfold T; rw [← pair, mul_add, ab, add_zero]
  have commuteT : T*A=A*T := by
    unfold T
    rw [← pair, add_mul, ba, add_zero, mul_add, ab, add_zero]
  have commuteS : S*A=A*S := commute_inv_diagonal d A commuteT
  have keep : A*(T*S)=A := retain_supported_columns d A self square
  have inverse : T*(S*A) = A := by
    rw [commuteS, ← mul_assoc, commuteT, mul_assoc, keep]
  refine ⟨?_, le_antisymm (Matrix.rank_mul_le_right S A) ?_⟩
  · calc
      (S*A)*(S*A) = S*(A*(S*A)) := by rw [mul_assoc]
      _ = S*(A*(A*S)) := congrArg (fun M => S*(A*M)) commuteS
      _ = S*(A*A)*S := by simp only [mul_assoc]
      _ = S*A := by rw [square, mul_assoc, mul_assoc, keep]
  · calc
      A.rank = (T*(S*A)).rank := congrArg Matrix.rank inverse.symm
      _ ≤ (S*A).rank := Matrix.rank_mul_le_right _ _

end D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild

open Matrix
open scoped BigOperators ComplexConjugate

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- The rank obstruction for a Gram representation whose common pair
sum is diagonal. The statement includes singular common sums. -/
theorem diagonal_child_bound
    (k budget : ℕ) (d : K → ℂ) (nonzero : diagonal d ≠ 0)
    (A B : Fin 4 → Matrix K K ℂ)
    (hA : ∀ i, (A i).IsHermitian) (hB : ∀ i, (B i).IsHermitian)
    (pairs : ∀ i, A i+B i=diagonal d)
    (orthAB : ∀ i, A i*B i=0) (orthBA : ∀ i, B i*A i=0)
    (sumA : (∑ i, A i) = (4*(k:ℂ)/(2*(k:ℂ)+1)) • diagonal d)
    (rA : ∀ i, (A i).rank ≤ budget) (rB : ∀ i, (B i).rank ≤ budget) :
    k+1 ≤ budget := by
  classical
  let T := diagonal d
  let S := diagonal (fun i => (d i)⁻¹)
  let R := S*T
  let E : Fin 4 → Matrix K K ℂ := fun i => S*A i
  let F : Fin 4 → Matrix K K ℂ := fun i => S*B i
  have e (i : Fin 4) : E i*E i=E i ∧ (E i).rank=(A i).rank :=
    recover_projection_of_diagonal d (A i) (B i) (hA i) (pairs i) (orthAB i) (orthBA i)
  have f (i : Fin 4) : F i*F i=F i ∧ (F i).rank=(B i).rank :=
    recover_projection_of_diagonal d (B i) (A i) (hB i)
      (by rw [add_comm, pairs]) (orthBA i) (orthAB i)
  have rdiag : R = diagonal (fun i => if d i=0 then 0 else 1) := by
    unfold R S T
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    by_cases hi : d i=0 <;> simp [hi]
  have ridem : R*R=R := by
    rw [rdiag, Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    by_cases hi : d i=0 <;> simp [hi]
  have positive : 0 < R.rank := by
    have witness : ∃ i, d i ≠ 0 := by
      by_contra h
      push Not at h
      apply nonzero
      have dz : d = 0 := funext h
      rw [dz]
      ext i j
      simp [Matrix.diagonal_apply]
    obtain ⟨i, hi⟩ := witness
    rw [rdiag, Matrix.rank_diagonal]
    exact Fintype.card_pos_iff.mpr ⟨⟨i, by simp [hi]⟩⟩
  have paired (i : Fin 4) : E i+F i=R := by
    change S*A i+S*B i = S*T
    rw [← mul_add, pairs]
  have expressed :
      (∑ i, E i) = (4*(k:ℂ)/(2*(k:ℂ)+1)) • R := by
    unfold E R
    rw [← Finset.mul_sum, sumA, Matrix.mul_smul]
  have rankTrE (i : Fin 4) := trace_of_idempotent (e i).1
  have rankTrF (i : Fin 4) := trace_of_idempotent (f i).1
  have rankTrR := trace_of_idempotent ridem
  have equality := congrArg Matrix.trace expressed
  simp only [Matrix.trace_sum, Matrix.trace_smul, rankTrE, rankTrR, smul_eq_mul] at equality
  have hz : 2*(k:ℂ)+1 ≠ 0 := by
    exact_mod_cast (by positivity : (0:ℝ)<2*(k:ℝ)+1).ne'
  have trace_mul : (2*k+1)*(∑ i, (E i).rank) = (4*k)*R.rank := by
    have h := (eq_div_iff hz).mp (show (∑ i, ((E i).rank:ℂ)) =
        (4*(k:ℂ)*(R.rank:ℂ))/(2*(k:ℂ)+1) by
      rw [equality]
      ring)
    exact_mod_cast (mul_comm (2*(k:ℂ)+1) _).trans h
  let i : Fin 4 := 0
  have hpair := congrArg Matrix.trace (paired i)
  simp only [Matrix.trace_add, rankTrE, rankTrF, rankTrR] at hpair
  have hnat : (E i).rank + (F i).rank = R.rank := by exact_mod_cast hpair
  exact child_bound_of_trace positive trace_mul hnat
    (by rw [(e i).2]; exact rA i) (by rw [(f i).2]; exact rB i)

end D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild

open Matrix
open scoped BigOperators ComplexConjugate

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- The lower bound depends on the nonzero support of the common sum
and applies to every positive Gram factorization. -/
theorem hermitian_child_bound
    (k budget : ℕ) (T : Matrix K K ℂ) (hT : T.IsHermitian) (nonzero : T ≠ 0)
    (A B : Fin 4 → Matrix K K ℂ)
    (hA : ∀ i, (A i).IsHermitian) (hB : ∀ i, (B i).IsHermitian)
    (pairs : ∀ i, A i+B i=T)
    (orthAB : ∀ i, A i*B i=0) (orthBA : ∀ i, B i*A i=0)
    (sumA : (∑ i, A i) = (4*(k:ℂ)/(2*(k:ℂ)+1)) • T)
    (rA : ∀ i, (A i).rank ≤ budget) (rB : ∀ i, (B i).rank ≤ budget) :
    k+1 ≤ budget := by
  let U := hT.eigenvectorUnitary
  let e := Unitary.conjStarAlgAut ℂ (Matrix K K ℂ) (star U)
  let d := RCLike.ofReal (K := ℂ) ∘ hT.eigenvalues
  have diag : e T = diagonal d := hT.conjStarAlgAut_star_eigenvectorUnitary
  have diagNonzero : diagonal d ≠ 0 := by
    rw [← diag, ← map_zero e]
    exact e.injective.ne nonzero
  have self {M : Matrix K K ℂ} (hM : M.IsHermitian) : (e M).IsHermitian := by
    change star (e M) = e M
    rw [← map_star]
    exact congrArg e hM.eq
  have rank (M : Matrix K K ℂ) : (e M).rank ≤ M.rank := by
    unfold e
    rw [Unitary.conjStarAlgAut_apply]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  apply diagonal_child_bound k budget d diagNonzero (fun i => e (A i)) (fun i => e (B i))
  · exact fun i => self (hA i)
  · exact fun i => self (hB i)
  · intro i
    rw [← map_add, pairs i, diag]
  · intro i
    rw [← map_mul, orthAB i, map_zero]
  · intro i
    rw [← map_mul, orthBA i, map_zero]
  · rw [← map_sum, sumA, map_smul, diag]
  · exact fun i => (rank (A i)).trans (rA i)
  · exact fun i => (rank (B i)).trans (rB i)

end D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild

open Matrix
open scoped BigOperators ComplexConjugate ComplexOrder
open D5.S3.Quantum.Measurements.FiniteMemoryHistoryCapacity (zero_trace_mul_eq_zero)

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild

/-- The rank obstruction transfers from a normalized source family
to any positive Gram factorization with the same trace pairings. -/
theorem lower_bound_of_matching_gram {d : ℕ} {J : Type*} [Fintype J]
    (k budget : ℕ) (A : CellLabel → Matrix (Fin d) (Fin d) ℂ)
    (source : CellLabel → Matrix J J ℂ)
    (positive : ∀ a, (A a).PosSemidef)
    (rank : ∀ a, (A a).rank ≤ budget)
    (selfSource : ∀ a, (source a).IsHermitian)
    (gram : ∀ a b, trace (A a*A b)=trace (source a*source b))
    (pairSource : ∀ i, pairSum source i=pairSum source 0)
    (sumSource : plusSum source = (4*(k:ℝ)/(2*(k:ℝ)+1)) • pairSum source 0)
    (pairNonzero : pairSum source 0 ≠ 0)
    (orthSource : ∀ i, trace (source (i,false) * source (i,true)) = 0) :
    k+1 ≤ budget := by
  let T := pairSum A 0
  have self (a : CellLabel) := (positive a).isHermitian
  obtain ⟨pairs, linear, nonzero⟩ :=
    transport_pair_relations A source _ self selfSource gram pairSource sumSource pairNonzero
  have hT : T.IsHermitian := (self (0,false)).add (self (0,true))
  have AB (i : Fin 4) : A (i,false) * A (i,true) = 0 :=
    zero_trace_mul_eq_zero _ _ (positive _) (positive _) ((gram _ _).trans (orthSource i))
  have BA (i : Fin 4) : A (i,true) * A (i,false) = 0 := by
    have h := congrArg Matrix.conjTranspose (AB i)
    rwa [Matrix.conjTranspose_mul, (self (i,true)).eq, (self (i,false)).eq,
      Matrix.conjTranspose_zero] at h
  apply hermitian_child_bound k budget T hT nonzero
    (fun i => A (i,false)) (fun i => A (i,true))
  · exact fun i => self _
  · exact fun i => self _
  · exact pairs
  · exact AB
  · exact BA
  · change plusSum A = _
    rw [linear]
    ext i j
    simp [T, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  · exact fun i => rank _
  · exact fun i => rank _

end D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild
