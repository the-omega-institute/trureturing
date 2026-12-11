/- GID: D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveRetainedMoment
   generality: I
   mirror-B: D5/B/S3/Quantum/Information/GramGeometry/RealFiveByFiveRetainedMoment
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveRetainedMoment.retained_energy_estimate_of_skewProjection; premises=D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveRetainedMoment.second_moment,D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveRetainedMoment.fourth_moment
   digest: Fourth moments of twelve directions and bilinear compression of real retained blocks with both trace squares. -/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix
open scoped BigOperators Matrix

namespace D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveRetainedMoment

/-- An increasing pair of coordinates and the sign of its second entry. -/
abbrev Direction := {p : Fin 4 × Fin 4 // p.1 < p.2} × Bool

private theorem card_direction : Fintype.card Direction = 12 := by decide

private def integralDirection (d : Direction) (i : Fin 4) : ℤ :=
  (if i = d.1.val.1 then 1 else 0) +
    (if i = d.1.val.2 then if d.2 then 1 else -1 else 0)

/-- Coordinates of the unit representative with positive first entry. -/
noncomputable def direction (d : Direction) (i : Fin 4) : ℝ :=
  (integralDirection d i : ℝ) / Real.sqrt 2

/-- The Kronecker delta on the four coordinate indices. -/
private def delta {R : Type*} [Zero R] [One R] (i j : Fin 4) : R :=
  if i = j then 1 else 0

private theorem integral_second : ∀ i j : Fin 4,
    ∑ d, integralDirection d i * integralDirection d j = 6 * delta i j := by
  decide

private theorem integral_fourth : ∀ i j k l : Fin 4,
    ∑ d, integralDirection d i * integralDirection d j *
        integralDirection d k * integralDirection d l =
      2 * (delta i j * delta k l + delta i k * delta j l + delta i l * delta j k) := by
  decide

private theorem sqrt_two_sq : Real.sqrt 2 ^ 2 = 2 :=
  Real.sq_sqrt (by norm_num)

/-- The uniformly averaged second moment of the twelve directions is `I / 4`. -/
private theorem second_moment (i j : Fin 4) :
    (∑ d, direction d i * direction d j) / 12 = delta i j / 4 := by
  have h := congrArg (fun n : ℤ => (n : ℝ)) (integral_second i j)
  push_cast [delta] at h
  have hterm (d : Direction) :
      direction d i * direction d j =
        ((integralDirection d i : ℝ) * (integralDirection d j : ℝ)) / 2 := by
    rw [direction, direction, div_mul_div_comm, ← pow_two, sqrt_two_sq]
  simp only [hterm, div_eq_mul_inv, ← Finset.sum_mul, delta, h]
  ring

/-- The uniformly averaged fourth moment is the sum of the three delta pairings over 24. -/
private theorem fourth_moment (i j k l : Fin 4) :
    (∑ d, direction d i * direction d j * direction d k * direction d l) / 12 =
      (delta i j * delta k l + delta i k * delta j l + delta i l * delta j k) / 24 := by
  have h := congrArg (fun n : ℤ => (n : ℝ)) (integral_fourth i j k l)
  push_cast [delta] at h
  have hdenom : Real.sqrt 2 * Real.sqrt 2 * Real.sqrt 2 * Real.sqrt 2 = 4 := by
    calc
      _ = (Real.sqrt 2 ^ 2) ^ 2 := by ring
      _ = 4 := by norm_num [sqrt_two_sq]
  have hterm (d : Direction) :
      direction d i * direction d j * direction d k * direction d l =
        ((integralDirection d i : ℝ) * (integralDirection d j : ℝ) *
          (integralDirection d k : ℝ) * (integralDirection d l : ℝ)) / 4 := by
    simp only [direction, div_mul_div_comm, hdenom]
  simp only [hterm, div_eq_mul_inv, ← Finset.sum_mul, delta, h]
  ring


private abbrev M4 := Matrix (Fin 4) (Fin 4) ℝ

private theorem quadratic_expand (A : M4) (v : Fin 4 → ℝ) :
    v ⬝ᵥ (A *ᵥ v) = ∑ i, ∑ j, A i j * (v i * v j) := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  congr 1
  funext i
  congr 1
  funext j
  ring

/-- Bilinear contraction of the fourth moment with two arbitrary real matrices. -/
theorem average_quadratic_mul (A B : M4) :
    (∑ d, (direction d ⬝ᵥ (A *ᵥ direction d)) *
      (direction d ⬝ᵥ (B *ᵥ direction d))) / 12 =
    (A.trace * B.trace + (∑ i, ∑ j, A i j * B i j) +
      (∑ i, ∑ j, A i j * B j i)) / 24 := by
  calc
    _ = ∑ i, ∑ j, ∑ k, ∑ l, (A i j * B k l) *
        ((∑ d, direction d i * direction d j * direction d k * direction d l) / 12) := by
      have hexpand (d : Direction) :
          (direction d ⬝ᵥ (A *ᵥ direction d)) * (direction d ⬝ᵥ (B *ᵥ direction d)) =
            ∑ i, ∑ j, ∑ k, ∑ l, (A i j * B k l) *
              (direction d i * direction d j * direction d k * direction d l) := by
        simp only [quadratic_expand, Finset.sum_mul]
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun j _ => ?_
        refine Finset.sum_congr rfl fun k _ => ?_
        exact Finset.sum_congr rfl fun l _ => by ring
      simp only [hexpand, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      exact Finset.sum_congr rfl fun d _ => by ring
    _ = _ := by
      simp only [fourth_moment]
      simp only [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
      congr 1
      simp only [mul_add, Finset.sum_add_distrib]
      simp [delta, Matrix.trace, mul_ite, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_comm

local notation "F[" A "]" => Matrix.trace (Matrix.transpose A * A)
local notation "S[" A "]" => ((1 / 2 : ℝ) • (A + Matrix.transpose A))
local notation "K[" A "]" => ((1 / 2 : ℝ) • (A - Matrix.transpose A))

private theorem sym_transpose (A : M4) : S[A]ᵀ = S[A] := by
  simp [add_comm]

private theorem skew_transpose (A : M4) : K[A]ᵀ = -K[A] := by
  rw [transpose_smul, transpose_sub, transpose_transpose, ← neg_sub A Aᵀ, smul_neg]

private theorem sym_add_skew (A : M4) : S[A] + K[A] = A := by
  module

private theorem energy_add (A B : M4) (h : (Aᵀ * B).trace = 0) :
    F[A + B] = F[A] + F[B] := by
  have h' : (Bᵀ * A).trace = 0 := by
    simpa using (trace_transpose (Aᵀ * B)).trans h
  simp [add_mul, mul_add, h, h']

private theorem sym_mul_skew_trace (A B : M4) (hA : Aᵀ = A) (hB : Bᵀ = -B) :
    (A * B).trace = 0 := by
  have h : -(A * B).trace = (A * B).trace := by
    simpa only [transpose_mul, hA, hB, neg_mul, trace_neg, trace_mul_comm B A] using
      trace_transpose (A * B)
  linarith

private theorem square_eq_neg_one (J : M4) (hJ : Jᵀ = -J) (hiso : Jᵀ * J = 1) :
    J * J = -1 := by
  rw [hJ, neg_mul] at hiso
  exact neg_eq_iff_eq_neg.mp hiso

/-- The anticommuting skew projection vanishes exactly on the commuting part. -/
private theorem skewProjection_eq_zero_iff (J T : M4) (hJ : Jᵀ = -J) (hiso : Jᵀ * J = 1) :
    (1 / 2 : ℝ) • (K[T] + J * K[T] * J) = 0 ↔ Commute J K[T] := by
  have hs := square_eq_neg_one J hJ hiso
  have h2 : (1 / 2 : ℝ) ≠ 0 := by norm_num
  rw [smul_eq_zero, or_iff_right h2, add_eq_zero_iff_eq_neg]
  constructor
  · intro h
    change J * K[T] = K[T] * J
    have h' := congrArg (fun M : M4 => M * J) h
    simpa only [mul_assoc, hs, mul_neg, mul_one, neg_mul, neg_neg] using h'.symm
  · intro h
    rw [h.eq, mul_assoc, hs, mul_neg, mul_one, neg_neg]

/-- The two symmetric readouts capture the entire retained energy once its
skew part commutes with a skew orthogonal reference. -/
private theorem skew_commuting_energy (J T : M4) (hJ : Jᵀ = -J) (hiso : Jᵀ * J = 1)
    (hcomm : Commute J K[T]) :
    F[T] ≤ F[S[T]] + F[S[Jᵀ * T]] := by
  have hright : J * Jᵀ = 1 := by
    rw [hJ, mul_neg, square_eq_neg_one J hJ hiso, neg_neg]
  let A := S[T]
  let B := K[T]
  let C := Jᵀ * B
  have hA : Aᵀ = A := sym_transpose T
  have hB : Bᵀ = -B := skew_transpose T
  have hsplit : A + B = T := sym_add_skew T
  have hC : Cᵀ = C := by
    dsimp [C]
    rw [transpose_mul, transpose_transpose, hB, hJ, neg_mul, neg_mul, hcomm.eq]
  have hCJ : J * C = C * J := by
    dsimp [C]
    rw [← mul_assoc, hright, one_mul, mul_assoc, ← hcomm.eq, ← mul_assoc, hiso, one_mul]
  have hSA : S[Jᵀ * A] = (1 / 2 : ℝ) • (A * J - J * A) := by
    rw [transpose_mul, transpose_transpose, hA, hJ, neg_mul, sub_eq_add_neg, add_comm]
  have horth : ((S[Jᵀ * A])ᵀ * C).trace = 0 := by
    rw [sym_transpose, hSA, smul_mul_assoc, trace_smul, sub_mul, trace_sub]
    have heq : (A * J * C).trace = (J * A * C).trace := by
      rw [mul_assoc, hCJ, ← mul_assoc, trace_mul_cycle]
    rw [heq, sub_self, smul_zero]
  have hsum : S[Jᵀ * T] = S[Jᵀ * A] + C := by
    rw [← hsplit, mul_add, transpose_add, add_add_add_comm, smul_add]
    change S[Jᵀ * A] + S[C] = S[Jᵀ * A] + C
    rw [hC]
    module
  have hFC : F[C] = F[B] := by
    simp only [C, transpose_mul, transpose_transpose, mul_assoc]
    rw [← mul_assoc J Jᵀ B, hright, one_mul]
  have hFT : F[T] = F[A] + F[B] := by
    rw [← hsplit, energy_add _ _ (by rw [hA]; exact sym_mul_skew_trace A B hA hB)]
  have hnonneg : 0 ≤ F[S[Jᵀ * A]] := by
    simp only [trace, diag, mul_apply, transpose_apply]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _
  rw [hFT, hsum, energy_add _ _ horth, hFC]
  linarith

private theorem energy_eq_entries (A : M4) :
    F[A] = ∑ i, ∑ j, A i j * A i j := by
  simp only [trace, diag, mul_apply, transpose_apply]
  exact Finset.sum_comm

private theorem trace_square_eq_entries (A : M4) :
    (A * A).trace = ∑ i, ∑ j, A i j * A j i := by
  simp only [trace, diag, mul_apply]

private theorem two_sym_energy (A : M4) :
    2 * F[S[A]] = F[A] + (A * A).trace := by
  have h : S[A]ᵀ * S[A] =
      (1 / 4 : ℝ) • (A * A + A * Aᵀ + Aᵀ * A + Aᵀ * Aᵀ) := by
    rw [sym_transpose, smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num]
    congr 1
    noncomm_ring
  have htr : (Aᵀ * Aᵀ).trace = (A * A).trace := by
    simpa only [transpose_mul] using trace_transpose (A * A)
  rw [h, trace_smul, trace_add, trace_add, trace_add, htr, trace_mul_comm A Aᵀ]
  simp only [smul_eq_mul]
  ring

local notation "v₀" => direction
local notation "Q[" M "," d "]" => ((M *ᵥ v₀ d) ⬝ᵥ (M *ᵥ v₀ d))
local notation "R[" M "," T "," d "]" => ((M *ᵥ v₀ d) ⬝ᵥ (T *ᵥ v₀ d))
local notation "q₀[" T "," d "]" => (v₀ d ⬝ᵥ (T *ᵥ v₀ d))

private theorem sum_quadratic_sq (A : M4) :
    (∑ d, q₀[A,d] ^ 2) = F[S[A]] + A.trace ^ 2 / 2 := by
  have h := average_quadratic_mul A A
  rw [← energy_eq_entries, ← trace_square_eq_entries] at h
  simp only [← pow_two] at h
  rw [pow_two A] at h
  linarith only [h, two_sym_energy A]

private theorem readout_eq_quadratic (A T : M4) (v : Fin 4 → ℝ) :
    (A *ᵥ v) ⬝ᵥ (T *ᵥ v) = v ⬝ᵥ ((Aᵀ * T) *ᵥ v) := by
  rw [← mulVec_mulVec, dotProduct_mulVec v Aᵀ, vecMul_transpose]

private theorem sum_apply_energy (T : M4) : (∑ d, Q[T,d]) = 3 * F[T] := by
  have h (A : M4) : (∑ d, q₀[A,d]) = 3 * A.trace := by
    calc
      _ = ∑ i, ∑ j, A i j * ∑ d, direction d i * direction d j := by
        simp only [dotProduct, mulVec, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        exact Finset.sum_congr rfl fun d _ => by ring
      _ = _ := by
        have hm (i j : Fin 4) : (∑ d, direction d i * direction d j) =
            if i = j then (3 : ℝ) else 0 := by
          have hd := second_moment i j
          change (∑ d, direction d i * direction d j) / 12 =
            (if i = j then 1 else 0) / 4 at hd
          split_ifs at hd ⊢ <;> linarith
        simp [hm, mul_ite, trace, diag, Finset.mul_sum, mul_comm]
  simpa only [readout_eq_quadratic] using h (Tᵀ * T)

private theorem dot_sq_le (u v : Fin 4 → ℝ) :
    (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  simpa only [dotProduct, ← pow_two] using
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v)

private theorem young_sq (x y t : ℝ) (ht : 0 < t) :
    (x + y) ^ 2 ≤ (1 + t) * x ^ 2 + (1 + 1 / t) * y ^ 2 := by
  apply le_of_mul_le_mul_right _ ht
  field_simp
  nlinarith [sq_nonneg (t * x - y)]

/-- The weighted Young estimate with both nonnegative trace-square terms
retained. The zero projection directly supplies the skew geometry. -/
theorem retained_energy_estimate_of_skewProjection (D U J T : M4) (ε q t : ℝ)
    (ht : 0 < t) (hJ : Jᵀ = -J) (hiso : Jᵀ * J = 1)
    (hproj : (1 / 2 : ℝ) • (K[T] + J * K[T] * J) = 0)
    (hdeficit : 8 - F[D] - F[U] ≤ ε)
    (hgram : ∀ d, R[D,T,d] ^ 2 + R[U,T,d] ^ 2 ≤ 2 - Q[D,d] - Q[U,d])
    (herror : ∀ d,
      ((v₀ d - D *ᵥ v₀ d) ⬝ᵥ (v₀ d - D *ᵥ v₀ d)) +
        ((J *ᵥ v₀ d - U *ᵥ v₀ d) ⬝ᵥ (J *ᵥ v₀ d - U *ᵥ v₀ d)) ≤ q) :
    (1 - 3 * (1 + 1 / t) * q) * F[T] +
      (T.trace ^ 2 + (Jᵀ * T).trace ^ 2) / 2 ≤ 3 * (1 + t) * ε := by
  have hcomm := (skewProjection_eq_zero_iff J T hJ hiso).mp hproj
  have hgeom := skew_commuting_energy J T hJ hiso hcomm
  have hpt (d : Direction) : q₀[T,d] ^ 2 + R[J,T,d] ^ 2 ≤
      (1 + t) * (2 - Q[D,d] - Q[U,d]) + ((1 + 1 / t) * q) * Q[T,d] := by
    have h1 := dot_sq_le (v₀ d - D *ᵥ v₀ d) (T *ᵥ v₀ d)
    have h2 := dot_sq_le (J *ᵥ v₀ d - U *ᵥ v₀ d) (T *ᵥ v₀ d)
    rw [sub_dotProduct] at h1 h2
    have hQ : 0 ≤ Q[T,d] :=
      Finset.sum_nonneg fun i _ => mul_self_nonneg ((T *ᵥ v₀ d) i)
    have he : (q₀[T,d] - R[D,T,d]) ^ 2 + (R[J,T,d] - R[U,T,d]) ^ 2 ≤
        q * Q[T,d] := by
      refine (add_le_add h1 h2).trans ?_
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (herror d) hQ
    have hy₁ := young_sq R[D,T,d] (q₀[T,d] - R[D,T,d]) t ht
    have hy₂ := young_sq R[U,T,d] (R[J,T,d] - R[U,T,d]) t ht
    rw [add_comm R[D,T,d], sub_add_cancel] at hy₁
    rw [add_comm R[U,T,d], sub_add_cancel] at hy₂
    have hg := mul_le_mul_of_nonneg_left (hgram d) (by linarith) (a := 1 + t)
    have hp := mul_le_mul_of_nonneg_left he (by positivity) (a := 1 + 1 / t)
    refine (add_le_add hy₁ hy₂).trans ?_
    rw [add_add_add_comm, ← mul_add, ← mul_add, mul_assoc (1 + 1 / t)]
    exact add_le_add hg hp
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun d _ => hpt d)
  have hbase : (∑ d : Direction, (2 - Q[D,d] - Q[U,d])) ≤ 3 * ε := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_direction,
      nsmul_eq_mul, Nat.cast_ofNat, sum_apply_energy]
    linarith only [hdeficit]
  have hbase' := mul_le_mul_of_nonneg_left hbase (by linarith) (a := 1 + t)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  simp only [readout_eq_quadratic J T, sum_quadratic_sq, sum_apply_energy] at hsum
  nlinarith only [hgeom, hsum, hbase']

end D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveRetainedMoment
