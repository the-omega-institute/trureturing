/- GID: D5/S3/Quantum/Foundation/PureStateTraceDistance
   generality: G
   mirror-B: D5/B/S3/Quantum/Foundation/PureStateTraceDistance
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The distance from a finite density matrix to its nearest pure state is the mass outside its largest eigenvalue. -/

import D5.S3.Quantum.Foundation.FiniteTraceDistance
import D5.S3.Weil.ZetaLinear.RankTrace
import Mathlib.Tactic

namespace D5.S3.Quantum.Foundation.PureStateTraceDistance
open _root_.Matrix
open D5.S3.Quantum.Foundation.FiniteTraceDistance
open scoped ComplexOrder MatrixOrder
noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The sign change across an orthogonal projector witnesses the trace
distance lower bound in terms of the missed probability. -/
private theorem projection_trace_lower (ρ P : Matrix n n ℂ)
    (hρ : ρ.trace = 1) (hP : P.trace = 1)
    (herm : P.IsHermitian) (idem : P*P=P) :
    1-(P*ρ).trace.re ≤ traceNorm (ρ-P)/2 := by
  let U : Matrix n n ℂ := 1 - (2:ℂ) • P
  have hU : U.IsHermitian := isHermitian_one.sub (herm.smul (by simp [IsSelfAdjoint]))
  have sq : U*U=1 := by
    dsimp [U]
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,
      Matrix.smul_mul,Matrix.mul_smul,idem]
    module
  have mem : U ∈ unitaryGroup n ℂ := by
    apply Matrix.mem_unitaryGroup_iff.mpr
    change U * Uᴴ = 1
    rw [hU.eq]
    exact sq
  have hprod : U*(ρ-P) = ρ+P-(2:ℂ) • (P*ρ) := by
    dsimp [U]
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.smul_mul, idem]
    module
  have calcTrace : (U*(ρ-P)).trace.re = 2*(1-(P*ρ).trace.re) := by
    rw [hprod, Matrix.trace_sub,Matrix.trace_add, Matrix.trace_smul, hρ, hP]
    simp [smul_eq_mul, Complex.mul_re]
    ring
  have le := (traceNorm_eq_max_re_tr_U (ρ-P)).2
    (show (U*(ρ-P)).trace.re ∈ {x : ℝ | ∃ V : unitaryGroup n ℂ,
      (V.val*(ρ-P)).trace.re=x} from ⟨⟨U,mem⟩,rfl⟩)
  rw [calcTrace] at le
  linarith

end

noncomputable section
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Removing a spectral projector leaves an orthogonal positive remainder.
For a trace-one state the distance to that projector equals the missing mass. -/
private theorem orthogonal_trace_distance (ρ P B : Matrix n n ℂ) (c : ℝ)
    (state : ρ = c • P + B) (ht : ρ.trace = 1)
    (hp : P.PosSemidef) (hP : P.trace = 1) (hb : B.PosSemidef) (orth : B*P=0)
    (hc : c ≤ 1) :
    traceNorm (ρ-P)/2 = 1-c := by
  have restNonneg : 0 ≤ 1-c := sub_nonneg.mpr hc
  have restPos : ((1-c) • P).PosSemidef := hp.smul restNonneg
  have zero : B * ((1-c) • P) = 0 := by rw [Matrix.mul_smul, orth, smul_zero]
  have split : ρ-P = B-(1-c) • P := by
    rw [state, sub_smul, one_smul]
    abel
  have traceB : B.trace.re = 1-c := by
    rw [state, Matrix.trace_add, Matrix.trace_smul, hP] at ht
    have he := congrArg Complex.re ht
    simp [Complex.real_smul, Complex.add_re] at he
    linarith
  have traceP : (((1-c) • P).trace).re = 1-c := by
    rw [Matrix.trace_smul,hP]
    simp [Complex.real_smul]
  rw [split, traceNorm_sub_orthogonal B _ hb restPos zero, traceB, traceP]
  ring

end

noncomputable section
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A bound by a scalar matrix gives a uniform lower bound on the distance
from every rank-one orthogonal projector of trace one. -/
theorem scalar_upper_bound_forces_distance (ρ P : Matrix n n ℂ) (c : ℝ)
    (hρ : ρ.trace = 1) (hP : P.trace = 1)
    (positive : P.PosSemidef) (idem : P*P=P)
    (bound : (c • (1 : Matrix n n ℂ)-ρ).PosSemidef) :
    1-c ≤ traceNorm (ρ-P)/2 := by
  have pair := RHLinalg.trace_mul_nonneg_of_posSemidef positive bound
  change 0 ≤ (P * (c • (1 : Matrix n n ℂ) - ρ)).trace.re at pair
  have expanded : (P*(c • (1 : Matrix n n ℂ)-ρ)).trace.re = c - (P*ρ).trace.re := by
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,Matrix.trace_sub,
      Matrix.trace_smul, hP]
    simp [Complex.real_smul]
  rw [expanded] at pair
  exact (by linarith : 1-c ≤ 1-(P*ρ).trace.re).trans
    (projection_trace_lower ρ P hρ hP positive.isHermitian idem)

end

noncomputable section
variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem diagonalizing_conjugation
    (U : Matrix.unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    (Unitary.conjStarAlgAut ℂ _ U A).trace = A.trace := by
  rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self,
    Matrix.one_mul]

private theorem diagonalizing_preserves_positive
    (U : Matrix.unitaryGroup n ℂ) (A : Matrix n n ℂ) (hA : A.PosSemidef) :
    (Unitary.conjStarAlgAut ℂ _ U A).PosSemidef := by
  rw [Unitary.conjStarAlgAut_apply]
  simpa only [Unitary.coe_star, ← Matrix.star_eq_conjTranspose, star_star] using
    hA.conjTranspose_mul_mul_same ((U : Matrix n n ℂ)ᴴ)

/-- A trace-one positive matrix has an orthogonal rank-one spectral
projector at distance one minus its largest eigenvalue. Every trace-one
orthogonal projector is at least that far away. -/
theorem top_projection_minimizes_trace_distance
    (ρ : Matrix n n ℂ) (pos : ρ.PosSemidef) (traceOne : ρ.trace = 1)
    (k : n) (largest : ∀ j, pos.isHermitian.eigenvalues j ≤ pos.isHermitian.eigenvalues k) :
    let c := pos.isHermitian.eigenvalues k
    (∃ P : Matrix n n ℂ, P.PosSemidef ∧ P.trace = 1 ∧ P*P=P ∧
      traceNorm (ρ-P)/2 = 1-c) ∧
    ∀ P : Matrix n n ℂ, P.PosSemidef → P.trace = 1 → P*P=P →
      1-c ≤ traceNorm (ρ-P)/2 := by
  let eigenvalue := pos.isHermitian.eigenvalues
  let c := eigenvalue k
  let U := pos.isHermitian.eigenvectorUnitary
  let Ψ := Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) U
  let p (j : n) : ℂ := if j=k then 1 else 0
  let b (j : n) : ℂ := if j=k then 0 else (eigenvalue j : ℂ)
  let P := Ψ (diagonal p)
  let B := Ψ (diagonal b)
  have eigen : ρ = Ψ (diagonal fun j => (eigenvalue j : ℂ)) := pos.isHermitian.spectral_theorem
  have Ppos : P.PosSemidef := diagonalizing_preserves_positive U _ <| posSemidef_diagonal_iff.mpr (by
    intro j
    by_cases h : j=k <;> simp [p,h])
  have Bpos : B.PosSemidef := diagonalizing_preserves_positive U _ <| posSemidef_diagonal_iff.mpr (by
    intro j
    by_cases h : j=k
    · simp [b,h]
    · simpa [b,h] using pos.eigenvalues_nonneg j)
  have Ptr : P.trace=1 := by
    change (Ψ (diagonal p)).trace = 1
    rw [diagonalizing_conjugation, Matrix.trace_diagonal]
    simp [p]
  have idem : P*P=P := by
    change Ψ (diagonal p) * Ψ (diagonal p) = Ψ (diagonal p)
    rw [← map_mul, Matrix.diagonal_mul_diagonal]
    congr
    funext i
    by_cases hi : i=k <;> simp [p,hi]
  have ortho : B*P=0 := by
    change Ψ (diagonal b) * Ψ (diagonal p) = 0
    rw [← map_mul, Matrix.diagonal_mul_diagonal, ← map_zero Ψ]
    apply congrArg Ψ
    rw [← Matrix.diagonal_zero]
    apply congrArg diagonal
    funext i
    by_cases hi : i=k <;> simp [b,p,hi]
  have mapReal (r : ℝ) (A : Matrix n n ℂ) : Ψ (r • A) = r • Ψ A := by
    change Ψ ((r : ℂ) • A) = (r : ℂ) • Ψ A
    exact map_smul Ψ (r : ℂ) A
  have repr : ρ = c • P+B := by
    have before : diagonal (fun j => (eigenvalue j : ℂ)) = c • diagonal p + diagonal b := by
      ext i j : 1
      by_cases hij : i = j
      · subst j
        by_cases hi : i = k <;> simp [b, p, hi, c, Complex.real_smul]
      · simp [Matrix.diagonal_apply_ne _ hij]
    rw [eigen,before,map_add, mapReal]
  have c1 : c≤1 := by
    have same := congrArg Complex.re traceOne
    rw [pos.isHermitian.trace_eq_sum_eigenvalues] at same
    simp only [Complex.re_sum,Complex.one_re] at same
    calc
      c ≤ ∑ j, eigenvalue j := Finset.single_le_sum (fun j _ => pos.eigenvalues_nonneg j) (Finset.mem_univ k)
      _ = 1 := same
  refine ⟨⟨P,Ppos,Ptr,idem,orthogonal_trace_distance ρ P B c repr traceOne Ppos Ptr Bpos ortho c1⟩, ?_⟩
  have cUpper : (c • (1:Matrix n n ℂ)-ρ).PosSemidef := by
    have difference : c • (1:Matrix n n ℂ)-ρ =
        Ψ (diagonal fun j => (c-eigenvalue j : ℝ)) := by
      have inside : (c • (1:Matrix n n ℂ))-diagonal (fun j => (eigenvalue j : ℂ)) =
          diagonal (fun j => ((c-eigenvalue j : ℝ) : ℂ)) := by
        ext i j : 1
        by_cases hij : i = j
        · subst j
          simp [Complex.real_smul]
        · simp [Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij]
      rw [← inside,map_sub,mapReal,map_one,← eigen]
    rw [difference]
    exact diagonalizing_preserves_positive U _ <|
      posSemidef_diagonal_iff.mpr (fun j => by simpa using sub_nonneg.mpr (largest j))
  intro Q hQ traceQ idemQ
  exact scalar_upper_bound_forces_distance ρ Q c traceOne traceQ hQ idemQ cUpper

end
end D5.S3.Quantum.Foundation.PureStateTraceDistance
