/- GID: D5/S3/Quantum/AURICOmega/FiniteCopyReadout/TensorProbe
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/FiniteCopyReadout/TensorProbe
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The finite-copy flat-ray amplitudes form a polynomial Kraus pencil. -/

import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic

noncomputable section
open scoped Matrix Polynomial BigOperators ComplexConjugate ComplexOrder
namespace FiniteCopyTensorProbe
open Polynomial

variable {I O K : Type*} [Fintype I] [DecidableEq I] [Fintype K]

private def degreeOf {N : ℕ} (base : I) (t : Fin N → I) : ℕ :=
  (Finset.univ.filter (fun n => t n ≠ base)).card

private theorem degreeOf_le {N : ℕ} (base : I) (t : Fin N → I) : degreeOf base t ≤ N := by
  exact (Finset.card_filter_le _ _).trans (by simp)

def packet {N : ℕ} (base : I) (z : ℂ) (t : Fin N → I) : ℂ := z ^ degreeOf base t

/-- A flat coordinate ray raised to the tensor power has an amplitude
polynomial whose exponent counts the labels unequal to the base label. -/
theorem packet_is_tensor {N : ℕ} (base : I) (z : ℂ) (t : Fin N → I) :
    packet base z t = ∏ i, if t i = base then 1 else z := by
  rw [packet, degreeOf, ← Finset.prod_const]
  rw [Finset.prod_filter]
  exact Finset.prod_congr rfl fun i _ => by by_cases hi : t i = base <;> simp [hi]

/-- At zero phase only the repeated basis label survives. -/
theorem packet_zero {N : ℕ} (base : I) (t : Fin N → I) :
    packet base 0 t = if t = (fun _ => base) then 1 else 0 := by
  by_cases eq : t = (fun _ => base)
  · subst t
    simp [packet, degreeOf]
  · have nz : degreeOf base t ≠ 0 := by
      intro empty
      apply eq
      ext i
      by_contra h
      have mem : i ∈ Finset.univ.filter (fun n => t n ≠ base) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      have positive : 0 < degreeOf base t := Finset.card_pos.mpr ⟨i,mem⟩
      rw [empty] at positive
      exact (Nat.lt_irrefl 0) positive
    simp [packet, eq, zero_pow nz]

def pencil {N : ℕ} (A : K → Matrix O (Fin N → I) ℂ) (base : I) : Matrix O K ℂ[X] :=
  fun r k => ∑ t, C (A k r t) * X^(degreeOf base t)

theorem pencil_degree {N : ℕ} (A : K → Matrix O (Fin N → I) ℂ) (base : I) (r : O) (k : K) :
    (pencil A base r k).natDegree ≤ N := by
  apply natDegree_sum_le_of_forall_le
  intro t _
  exact (natDegree_C_mul_X_pow_le _ _).trans (degreeOf_le base t)

/-- Each coefficient polynomial evaluates to the actual Kraus action on the
flat tensor ray. -/
theorem evaluate_pencil {N : ℕ} (A : K → Matrix O (Fin N → I) ℂ) (base : I) (z : ℂ) :
    (pencil A base).map (Polynomial.eval z) = fun r k => ((A k).mulVec (packet base z)) r := by
  ext r k
  simp [pencil, Matrix.mulVec, dotProduct, packet, eval_finsetSum]

private theorem packet_nonzero {N : ℕ} (base : I) (z : ℂ) : (packet (N := N) base z) ≠ 0 := by
  intro zero
  have h := congrFun zero (fun _ => base)
  simp [packet, degreeOf] at h

def rawDensity {J : Type*} (v : J → ℂ) : Matrix J J ℂ := Matrix.vecMulVec v (star v)

theorem raw_packet_nonzero {N : ℕ} (base : I) (z : ℂ) : rawDensity (packet (N := N) base z) ≠ 0 := by
  intro zero
  have h := congrArg (fun M : Matrix (Fin N → I) (Fin N → I) ℂ => M (fun _ => base) (fun _ => base)) zero
  simp [rawDensity, Matrix.vecMulVec_apply, Pi.star_apply, packet, degreeOf] at h

/-- The output of the unnormalized pure probe is the product of the evaluated
Kraus pencil and its adjoint. -/
theorem kraus_on_pure_probe {N : ℕ} (A : K → Matrix O (Fin N → I) ℂ) (base : I) (z : ℂ) :
    let B := (pencil A base).map (Polynomial.eval z)
    (∑ k, A k * rawDensity (packet base z) * (A k)ᴴ) = B * Bᴴ := by
  rw [evaluate_pencil]
  have adjoint_action (M : Matrix O (Fin N → I) ℂ) (v : (Fin N → I) → ℂ) :
      (star v) ᵥ* Mᴴ = star (M *ᵥ v) := by
    ext j
    change (∑ t, star (v t) * star (M j t)) = conj (∑ t, M j t * v t)
    simp only [map_sum, map_mul]
    exact Finset.sum_congr rfl fun t _ => mul_comm _ _
  simp only [rawDensity, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, adjoint_action]
  ext r s
  simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply]
  change _ = ∑ k, (A k *ᵥ packet base z) r * star ((A k *ᵥ packet base z) s)
  rfl

end FiniteCopyTensorProbe
