/- GID: D5/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateFiniteReturns/ReturnInertia
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Quadratic return identities and rational inertia under invertible Hermitian congruence. -/

import D5.S3.Quantum.AURICOmega.NativeClock.ReflectionMemoryReturns
import D5.S3.Weil.Pick.DiagonalSignNegativeIndex
import D5.S3.Weil.Pick.InvertibleHermitianInertiaPullback
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic
import Mathlib.Topology.Instances.Real.Lemmas

/-! Quadratic return identities and rational inertia under invertible Hermitian congruence. -/

namespace D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.NativeRotations

open Matrix

private def trigramSign (j : Fin 8) (place : ℕ) : ℚ :=
  if j.val / place % 2 = 0 then -1 else 1

def rotation (j : Fin 8) : Matrix (Fin 3) (Fin 3) ℚ :=
  let x := trigramSign j 4
  let y := trigramSign j 2
  let z := trigramSign j 1
  !![0, (x*y-z)/2, (x*z+y)/2;
     (y*x+z)/2, 0, (y*z-x)/2;
     (z*x-y)/2, (z*y+x)/2, 0]

end D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.NativeRotations


namespace D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.ReturnNorm

open Matrix Filter
open scoped BigOperators Topology

noncomputable def frobeniusSquared {n : Type} [Fintype n] (A : Matrix n n ℝ) : ℝ :=
  ∑ i, ∑ j, A i j ^ 2

theorem frobeniusSquared_nonneg {n : Type} [Fintype n] (A : Matrix n n ℝ) :
    0 ≤ frobeniusSquared A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem frobeniusSquared_eq_zero {n : Type} [Fintype n] (A : Matrix n n ℝ) :
    frobeniusSquared A = 0 ↔ A = 0 := by
  constructor
  · intro h
    ext i j
    have zi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (A i j))).1 h i (Finset.mem_univ i)
    have zij := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => sq_nonneg (A i j))).1 zi j (Finset.mem_univ j)
    have hmul : A i j * A i j = 0 := by simpa [pow_two] using zij
    exact (mul_eq_zero.mp hmul).elim id id
  · rintro rfl
    simp [frobeniusSquared]

/-- The finite sum of squared coordinates takes limits to the squared norm of the limit. -/
theorem frobeniusSquared_tendsto {α n : Type} [Fintype n] {f : Filter α}
    {A : α → Matrix n n ℝ} {B : Matrix n n ℝ}
    (entry : ∀ i j, Tendsto (fun x => A x i j) f (𝓝 (B i j))) :
    Tendsto (fun x => frobeniusSquared (A x)) f (𝓝 (frobeniusSquared B)) := by
  unfold frobeniusSquared
  exact tendsto_finsetSum _ fun i _ =>
    tendsto_finsetSum _ fun j _ => (entry i j).pow 2

end D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.ReturnNorm


namespace D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.ReturnBlocks

open Matrix Filter D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.ReturnNorm
open scoped BigOperators Topology
open D5.S3.Quantum.AURICOmega.NativeClock.ReflectionMemoryReturns

theorem trace_square_eq {n : Type} [Fintype n] {A : Matrix n n ℝ}
    (symmetric : Aᵀ = A) : trace (A * A) = frobeniusSquared A := by
  unfold trace frobeniusSquared
  simp only [diag_apply, mul_apply, pow_two]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show A j i = A i j from congrFun (congrFun symmetric i) j]

theorem paired_is_symmetric {n : Type} (A : Matrix n n ℝ) :
    (oneStep A)ᵀ = oneStep A := by
  simp [oneStep, add_comm]

theorem paired_trace {n : Type} [Fintype n] (A : Matrix n n ℝ) :
    trace (oneStep A) = trace A := by
  simp [oneStep, trace_add]
  ring

theorem independent_square {n : Type} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) : twoStep 0 A = oneStep A * oneStep A := by
  unfold twoStep oneStep
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  simp only [add_zero, sub_zero, add_mul, mul_add]
  module

/-- At zero sign correlation the independent second step squares the paired channel blocks. -/
theorem return_identities {l r k : Type} [Fintype l] [Fintype r] [Fintype k]
    (L : Matrix l l ℝ) (R : Matrix r r ℝ) (K : Matrix k k ℝ)
    (lSymm : Lᵀ = L) (rSymm : Rᵀ = R) (kSymm : Kᵀ = K)
    (lTrace : trace L = 0) (rTrace : trace R = 0) (kTrace : trace K = 0) :
    bellReturn 16 L R K = 1/16 ∧ 1/4 + trace K/12 = 1/4 ∧
    bellReturn 16 (L*L) (R*R) (K*K) - bellReturn 16 L R K =
      (frobeniusSquared L + frobeniusSquared R + frobeniusSquared K)/16 ∧
    (1/4 + trace (K*K)/12) - (1/4 + trace K/12) = frobeniusSquared K/12 := by
  simp [bellReturn, lTrace, rTrace, kTrace, trace_square_eq lSymm, trace_square_eq rSymm,
    trace_square_eq kSymm]
  ring

/-- Equality of Bell returns forces all three traceless blocks to vanish. -/
theorem bell_gap_zero {l r k : Type} [Fintype l] [Fintype r] [Fintype k]
    (L : Matrix l l ℝ) (R : Matrix r r ℝ) (K : Matrix k k ℝ) :
    (frobeniusSquared L + frobeniusSquared R + frobeniusSquared K)/16 = 0 ↔
      L = 0 ∧ R = 0 ∧ K = 0 := by
  constructor
  · intro h
    have hL := frobeniusSquared_nonneg L
    have hR := frobeniusSquared_nonneg R
    have hK := frobeniusSquared_nonneg K
    exact ⟨(frobeniusSquared_eq_zero L).1 (by linarith),
      (frobeniusSquared_eq_zero R).1 (by linarith), (frobeniusSquared_eq_zero K).1 (by linarith)⟩
  · rintro ⟨rfl, rfl, rfl⟩
    simp [frobeniusSquared]

end D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.ReturnBlocks


namespace D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.InertiaCore

open Matrix RHLinalg
open D5.S3.Weil.Pick.InvertibleHermitianInertiaPullback
open D5.S3.Weil.Pick.DiagonalSignNegativeIndex

noncomputable def complexify {n : Type} (A : Matrix n n ℚ) : Matrix n n ℂ :=
  A.map (Rat.castHom ℂ)

private theorem complexify_mul {n : Type} [Fintype n] (A B : Matrix n n ℚ) :
    complexify (A * B) = complexify A * complexify B := Matrix.map_mul

private theorem complexify_transpose {n : Type} (A : Matrix n n ℚ) :
    complexify Aᵀ = (complexify A)ᴴ := by
  ext i j
  change ((A j i : ℚ) : ℂ) = star ((A j i : ℚ) : ℂ)
  simp

private theorem complexify_diag {n : Type} [DecidableEq n] (w : n → ℚ) :
    complexify (diagonal w) = realDiagonal (fun i => (w i : ℝ)) := by
  ext i j
  by_cases same : i = j
  · subst j
    simp [complexify, realDiagonal]
  · simp [complexify, realDiagonal, diagonal_apply_ne _ same]

theorem complexify_hermitian {n : Type} {A : Matrix n n ℚ} (symm : Aᵀ = A) :
    (complexify A).IsHermitian := by
  change (complexify A)ᴴ = complexify A
  rw [← complexify_transpose, symm]

/-- A rational invertible congruence provides a kernel-checkable negative-index certificate. -/
theorem negative_index_of_congruence {n : Type} [Fintype n] [DecidableEq n]
    (A B C : Matrix n n ℚ) (w : n → ℚ) (symm : Aᵀ = A) (unit : B * C = 1)
    (congruence : Bᵀ * A * B = diagonal w) :
    negIndex (complexify_hermitian symm) =
      negativeWeightCount (fun i => (w i : ℝ)) := by
  have unitC : complexify B * complexify C = 1 := by
    rw [← complexify_mul, unit]
    exact Matrix.map_one (n := n) (Rat.castHom ℂ) (map_zero _) (map_one _)
  have detEq : (complexify B).det * (complexify C).det = 1 := by
    rw [← Matrix.det_mul, unitC, Matrix.det_one]
  have detUnit : IsUnit (complexify B).det :=
    isUnit_iff_ne_zero.mpr (fun h => by simp [h] at detEq)
  have eq : (complexify B)ᴴ * complexify A * complexify B =
      realDiagonal (fun i => (w i : ℝ)) := by
    rw [← complexify_transpose, ← complexify_mul, ← complexify_mul, congruence, complexify_diag]
  have h := (inertia_invariant_of_isUnit_det (complexify_hermitian symm)
    (complexify B) detUnit).2
  rw [← h]
  have target : ∀ (M : Matrix n n ℂ) (hermitian : M.IsHermitian),
      M = realDiagonal (fun i => (w i : ℝ)) →
      negIndex hermitian = negativeWeightCount (fun i => (w i : ℝ)) := by
    intro M hermitian e
    subst M
    exact real_diagonal_negIndex_eq_negative_count _
  exact target _ _ eq

end D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.InertiaCore
