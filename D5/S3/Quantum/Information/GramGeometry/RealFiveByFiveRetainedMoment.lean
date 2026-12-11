/- GID: D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveRetainedMoment
   generality: I
   mirror-B: D5/B/S3/Quantum/Information/GramGeometry/RealFiveByFiveRetainedMoment
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveRetainedMoment.retained_energy_estimate_of_skewProjection; premises=D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveRetainedMoment.second_moment,D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveRetainedMoment.fourth_moment
   digest: Fourth moments of twelve directions and bilinear compression of real retained blocks with both trace squares. -/

import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Block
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

private abbrev Coeff := Fin 5 → ℝ
private abbrev BlockIndex := Fin 4 ⊕ Unit
private abbrev Pencil := Coeff →ₗ[ℝ] Matrix BlockIndex BlockIndex ℝ

local notation "block[" A "," z "]" => Matrix.toBlocks₁₁ (A z)
local notation "δ[" D "," U "," d "]" => (2 - Q[D,d] - Q[U,d])

private theorem direction_dot_self (d : Direction) : direction d ⬝ᵥ direction d = 1 := by
  classical
  rcases d with ⟨⟨⟨i, j⟩, hij⟩, sign⟩
  change i < j at hij
  have hne := ne_of_lt hij
  have hsqrt : Real.sqrt (2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have hsq : Real.sqrt (2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpoint (k : Fin 4) :
      direction (⟨(i, j), hij⟩, sign) k * direction (⟨(i, j), hij⟩, sign) k =
        (if k = i then (1 / 2 : ℝ) else 0) + (if k = j then (1 / 2 : ℝ) else 0) := by
    change
      ((((if k = i then (1 : ℤ) else 0) +
        (if k = j then if sign then 1 else -1 else 0) : ℤ) : ℝ) / Real.sqrt 2) *
      ((((if k = i then (1 : ℤ) else 0) +
        (if k = j then if sign then 1 else -1 else 0) : ℤ) : ℝ) / Real.sqrt 2) = _
    by_cases hi : k = i
    · subst k
      simp [hne]
      field_simp
      nlinarith only [hsq]
    · by_cases hj : k = j
      · subst k
        cases sign <;> simp [hi] <;> field_simp <;> nlinarith only [hsq]
      · simp [hi, hj]
  norm_num [dotProduct, hpoint, Finset.sum_add_distrib]

/-- The contraction bound of the common alignment descends to its retained evaluation. -/
private theorem retained_eval_cap (A : Pencil)
    (hcap : ∀ (z : Coeff) (y : BlockIndex → ℝ),
      (A z *ᵥ y) ⬝ᵥ (A z *ᵥ y) ≤ (z ⬝ᵥ z) * (y ⬝ᵥ y))
    (x : Fin 4 → ℝ) (z : Coeff) :
    ((A z).toBlocks₁₁ *ᵥ x) ⬝ᵥ ((A z).toBlocks₁₁ *ᵥ x) ≤ (z ⬝ᵥ z) * (x ⬝ᵥ x) := by
  let padded : BlockIndex → ℝ := Sum.elim x 0
  let out := A z *ᵥ padded
  have hpad : padded ⬝ᵥ padded = x ⬝ᵥ x := by
    simp [padded, dotProduct, Fintype.sum_sum_type]
  have hret : out ∘ Sum.inl = (A z).toBlocks₁₁ *ᵥ x := by
    funext i
    simp [out, padded, mulVec, dotProduct, Fintype.sum_sum_type, toBlocks₁₁]
  have hout : out ⬝ᵥ out = (out ∘ Sum.inl) ⬝ᵥ (out ∘ Sum.inl) +
      (∑ u : Unit, out (.inr u) * out (.inr u)) := by
    simp [dotProduct, Fintype.sum_sum_type]
  have hborder : 0 ≤ ∑ u : Unit, out (.inr u) * out (.inr u) :=
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have h := hcap z padded
  change out ⬝ᵥ out ≤ _ at h
  rw [hout, hret, hpad] at h
  linarith only [h, hborder]

/-- On the span of two orthogonal unit coefficients, the determinant of
the contraction's defect form is nonnegative. -/
private theorem cross_sq_le_defect_minor (F : Coeff →ₗ[ℝ] (Fin 4 → ℝ))
    (hF : ∀ z, F z ⬝ᵥ F z ≤ z ⬝ᵥ z)
    (a c : Coeff) (ha : a ⬝ᵥ a = 1) (hc : c ⬝ᵥ c = 1) (hac : a ⬝ᵥ c = 0) :
    (F a ⬝ᵥ F c) ^ 2 ≤ (1 - F a ⬝ᵥ F a) * (1 - F c ⬝ᵥ F c) := by
  have hquadratic (s : ℝ) :
      0 ≤ (1 - F c ⬝ᵥ F c) * (s * s) + (-2 * (F a ⬝ᵥ F c)) * s +
        (1 - F a ⬝ᵥ F a) := by
    have h := hF (a + s • c)
    simp only [map_add, map_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, dotProduct_comm (F c) (F a), dotProduct_comm c a,
      ha, hc, hac, mul_zero, add_zero, zero_add, mul_one] at h
    linarith only [h]
  have h := discrim_le_zero hquadratic
  unfold discrim at h
  linarith only [h]

/-- The two principal minors for the source and test coefficient pairs share
the test defect `1 - Q[T,d]`. -/
theorem pointwise_gram_with_test_defect_of_aligned_pencil
    (d : Direction) (c : Coeff) (A : Pencil)
    (hcap : ∀ z y, (A z *ᵥ y) ⬝ᵥ (A z *ᵥ y) ≤ (z ⬝ᵥ z) * (y ⬝ᵥ y))
    (a b : Coeff) (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) (hc : c ⬝ᵥ c = 1)
    (hac : a ⬝ᵥ c = 0) (hbc : b ⬝ᵥ c = 0) :
    R[block[A,a],block[A,c],d] ^ 2 + R[block[A,b],block[A,c],d] ^ 2 ≤
      δ[block[A,a],block[A,b],d] * (1 - Q[block[A,c],d]) := by
  let x := direction d
  let F : Coeff →ₗ[ℝ] (Fin 4 → ℝ) := {
    toFun := fun z => Matrix.toBlocks₁₁ (A z) *ᵥ x
    map_add' := fun z w => by
      rw [map_add]
      exact add_mulVec _ _ _
    map_smul' := fun r z => by
      rw [map_smul]
      change (r • (A z).toBlocks₁₁) *ᵥ x = r • ((A z).toBlocks₁₁ *ᵥ x)
      exact smul_mulVec r _ _ }
  have hF : ∀ z, F z ⬝ᵥ F z ≤ z ⬝ᵥ z :=
    fun z => by
      have h := retained_eval_cap A hcap x z
      rw [show x ⬝ᵥ x = 1 from direction_dot_self d, mul_one] at h
      exact h
  change (F a ⬝ᵥ F c) ^ 2 + (F b ⬝ᵥ F c) ^ 2 ≤
    (2 - F a ⬝ᵥ F a - F b ⬝ᵥ F b) * (1 - F c ⬝ᵥ F c)
  linarith only [cross_sq_le_defect_minor F hF a c ha hc hac,
    cross_sq_le_defect_minor F hF b c hb hc hbc]

/-- The strengthened Gram premise retains the mixed direction moment in the
weighted Young estimate, together with both trace squares. -/
theorem retained_energy_estimate_with_test_defect (D U J T : M4) (ε q t : ℝ)
    (ht : 0 < t) (hJ : Jᵀ = -J) (hiso : Jᵀ * J = 1)
    (hproj : (1 / 2 : ℝ) • (K[T] + J * K[T] * J) = 0)
    (hdeficit : 8 - F[D] - F[U] ≤ ε)
    (hgram : ∀ d, R[D,T,d] ^ 2 + R[U,T,d] ^ 2 ≤ δ[D,U,d] * (1 - Q[T,d]))
    (herror : ∀ d,
      ((v₀ d - D *ᵥ v₀ d) ⬝ᵥ (v₀ d - D *ᵥ v₀ d)) +
        ((J *ᵥ v₀ d - U *ᵥ v₀ d) ⬝ᵥ (J *ᵥ v₀ d - U *ᵥ v₀ d)) ≤ q) :
    (1 - 3 * (1 + 1 / t) * q) * F[T] +
      (T.trace ^ 2 + (Jᵀ * T).trace ^ 2) / 2 +
      (1 + t) * (∑ d : Direction, δ[D,U,d] * Q[T,d]) ≤ 3 * (1 + t) * ε := by
  have hcomm := (skewProjection_eq_zero_iff J T hJ hiso).mp hproj
  have hgeom := skew_commuting_energy J T hJ hiso hcomm
  have hpt (d : Direction) : q₀[T,d] ^ 2 + R[J,T,d] ^ 2 +
      (1 + t) * (δ[D,U,d] * Q[T,d]) ≤
        (1 + t) * δ[D,U,d] + ((1 + 1 / t) * q) * Q[T,d] := by
    have h1 := dot_sq_le (v₀ d - D *ᵥ v₀ d) (T *ᵥ v₀ d)
    have h2 := dot_sq_le (J *ᵥ v₀ d - U *ᵥ v₀ d) (T *ᵥ v₀ d)
    rw [sub_dotProduct] at h1 h2
    have hQ : 0 ≤ Q[T,d] :=
      Finset.sum_nonneg fun i _ => mul_self_nonneg ((T *ᵥ v₀ d) i)
    have he : (q₀[T,d] - R[D,T,d]) ^ 2 + (R[J,T,d] - R[U,T,d]) ^ 2 ≤ q * Q[T,d] := by
      refine (add_le_add h1 h2).trans ?_
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (herror d) hQ
    have hy₁ := young_sq R[D,T,d] (q₀[T,d] - R[D,T,d]) t ht
    have hy₂ := young_sq R[U,T,d] (R[J,T,d] - R[U,T,d]) t ht
    rw [add_comm R[D,T,d], sub_add_cancel] at hy₁
    rw [add_comm R[U,T,d], sub_add_cancel] at hy₂
    have hg := mul_le_mul_of_nonneg_left (hgram d) (by positivity) (a := 1 + t)
    have hp := mul_le_mul_of_nonneg_left he (by positivity) (a := 1 + 1 / t)
    linarith only [hy₁, hy₂, hg, hp]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun d _ => hpt d)
  have hbase : (∑ d : Direction, δ[D,U,d]) ≤ 3 * ε := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      card_direction, nsmul_eq_mul, Nat.cast_ofNat, sum_apply_energy]
    linarith only [hdeficit]
  have hbase' := mul_le_mul_of_nonneg_left hbase (by positivity) (a := 1 + t)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  simp only [readout_eq_quadratic J T, sum_quadratic_sq,
    sum_apply_energy] at hsum
  nlinarith only [hgeom, hsum, hbase']


local notation "L[" D "," U "]" => ((2 : ℝ) • (1 : M4) - Dᵀ * D - Uᵀ * U)

/-- The mixed correction is a contraction of the inherited fourth moment. -/
private theorem sum_deficit_mul_test_energy_eq_trace (D U T : M4) :
    let L := L[D,U]
    let H := Tᵀ * T
    (∑ d : Direction, δ[D,U,d] * Q[T,d]) =
      (L.trace * H.trace + 2 * (L * H).trace) / 2 := by
  let L := L[D,U]
  let H := Tᵀ * T
  have hleft (d : Direction) : q₀[L,d] = δ[D,U,d] := by
    simp only [L, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, direction_dot_self, mul_one, ← readout_eq_quadratic]
  have hright (d : Direction) : q₀[H,d] = Q[T,d] :=
    (readout_eq_quadratic T T (v₀ d)).symm
  have hH : Hᵀ = H := by simp [H, transpose_mul]
  have hentry (i j : Fin 4) : H i j = H j i := by
    exact (congrFun (congrFun hH j) i)
  have hentries : (∑ i, ∑ j, L i j * H i j) = (L * H).trace := by
    simp only [trace, diag, mul_apply]
    exact Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by rw [hentry i j]
  have hcross : (∑ i, ∑ j, L i j * H j i) = (L * H).trace := by
    simp only [trace, diag, mul_apply]
  have h := average_quadratic_mul L H
  rw [hentries, hcross] at h
  simp only [hleft, hright] at h
  linarith only [h]

/-- The actual trace deficit supplies a scalar lower bound for the mixed correction. -/
private theorem trace_deficit_mul_energy_le_mixed_of_aligned_pencil
    (A : Pencil)
    (hcap : ∀ z y, (A z *ᵥ y) ⬝ᵥ (A z *ᵥ y) ≤ (z ⬝ᵥ z) * (y ⬝ᵥ y))
    (a b : Coeff) (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) (T : M4) :
    let D := (A a).toBlocks₁₁
    let U := (A b).toBlocks₁₁
    (8 - F[D] - F[U]) * F[T] / 2 ≤ ∑ d : Direction, δ[D,U,d] * Q[T,d] := by
  let D := (A a).toBlocks₁₁
  let U := (A b).toBlocks₁₁
  let L := L[D,U]
  have hform (x : Fin 4 → ℝ) : 0 ≤ x ⬝ᵥ (L *ᵥ x) := by
    simp only [L, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, ← readout_eq_quadratic]
    have hA := retained_eval_cap A hcap x a
    have hB := retained_eval_cap A hcap x b
    rw [ha, one_mul] at hA
    rw [hb, one_mul] at hB
    linarith only [hA, hB]
  have hprod : 0 ≤ (L * (Tᵀ * T)).trace := by
    rw [trace_mul_cycle']
    exact Finset.sum_nonneg fun i _ => hform (T i)
  have htrace : L.trace = 8 - F[D] - F[U] := by
    norm_num [L, trace_sub, trace_smul]
  change (8 - F[D] - F[U]) * F[T] / 2 ≤ _
  rw [sum_deficit_mul_test_energy_eq_trace]
  change _ ≤ (L.trace * F[T] + 2 * (L * (Tᵀ * T)).trace) / 2
  rw [htrace]
  linarith only [hprod]

/-- The aligned-pencil estimate with the additional scalar energy coefficient
from the actual trace deficit. -/
theorem retained_energy_estimate_with_trace_deficit_of_aligned_pencil
    (c : Coeff) (A : Pencil)
    (hcap : ∀ z y, (A z *ᵥ y) ⬝ᵥ (A z *ᵥ y) ≤ (z ⬝ᵥ z) * (y ⬝ᵥ y))
    (a b : Coeff) (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) (hc : c ⬝ᵥ c = 1)
    (hac : a ⬝ᵥ c = 0) (hbc : b ⬝ᵥ c = 0)
    (J : M4) (ε q t : ℝ) (ht : 0 < t) (hJ : Jᵀ = -J) (hiso : Jᵀ * J = 1)
    (hproj : let T := (A c).toBlocks₁₁
      (1 / 2 : ℝ) • (K[T] + J * K[T] * J) = 0)
    (hdeficit : 8 - F[(A a).toBlocks₁₁] - F[(A b).toBlocks₁₁] ≤ ε)
    (herror : ∀ d,
      ((v₀ d - (A a).toBlocks₁₁ *ᵥ v₀ d) ⬝ᵥ (v₀ d - (A a).toBlocks₁₁ *ᵥ v₀ d)) +
      ((J *ᵥ v₀ d - (A b).toBlocks₁₁ *ᵥ v₀ d) ⬝ᵥ (J *ᵥ v₀ d - (A b).toBlocks₁₁ *ᵥ v₀ d)) ≤ q) :
    (1 - 3 * (1 + 1 / t) * q + (1 + t) * (8 - F[block[A,a]] - F[block[A,b]]) / 2) *
      F[block[A,c]] +
      ((block[A,c]).trace ^ 2 + (Jᵀ * block[A,c]).trace ^ 2) / 2 ≤ 3 * (1 + t) * ε := by
  have hexact := retained_energy_estimate_with_test_defect
    (A a).toBlocks₁₁ (A b).toBlocks₁₁ J (A c).toBlocks₁₁ ε q t ht hJ hiso hproj hdeficit
    (fun d => pointwise_gram_with_test_defect_of_aligned_pencil d c A hcap a b ha hb hc hac hbc) herror
  have hlower := trace_deficit_mul_energy_le_mixed_of_aligned_pencil A hcap a b ha hb (A c).toBlocks₁₁
  dsimp only at hlower
  have h := mul_le_mul_of_nonneg_left hlower (by positivity) (a := 1 + t)
  linarith only [hexact, h]


section SignedFourthMoment

private abbrev M5 := Matrix (Fin 5) (Fin 5) ℝ
private abbrev Frame := Matrix (Fin 5) (Fin 4) ℝ
private abbrev Vec5 := Fin 5 → ℝ

private def TwoSliceCap (P W : M5) : Prop :=
  ∀ x y : Vec5, (x ⬝ᵥ (P *ᵥ y)) ^ 2 + (x ⬝ᵥ (W *ᵥ y)) ^ 2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y)

private noncomputable def defectP (P : M5) : M5 := 1 - P * P
private noncomputable def defectW (H K : M5) : M5 := 1 - H * H - Kᵀ * K
private noncomputable def signedDefect (H K : M5) : M5 := H * K - K * H
private noncomputable def covariance (P H : M5) : M5 := (1 / 2 : ℝ) • (P * H + H * P)
private noncomputable def anisotropy (P K : M5) : M5 := (1 / 2 : ℝ) • (P * K - K * P)

private noncomputable def compress (V : Frame) (A : M5) : M4 := Vᵀ * A * V

private noncomputable def moment (A B : M4) : ℝ :=
  A.trace * B.trace + 2 * (A * B).trace

private theorem coefficient_minor (P W : M5) (hc : TwoSliceCap P W) (y : Vec5) :
    ((P *ᵥ y) ⬝ᵥ (W *ᵥ y)) ^ 2 ≤
      (y ⬝ᵥ y - (P *ᵥ y) ⬝ᵥ (P *ᵥ y)) * (y ⬝ᵥ y - (W *ᵥ y) ⬝ᵥ (W *ᵥ y)) := by
  let p := P *ᵥ y
  let w := W *ᵥ y
  have hnorm (r : ℝ) : (r • p + w) ⬝ᵥ (r • p + w) ≤ (r^2 + 1) * (y ⬝ᵥ y) := by
    let z := r • p + w
    let q := z ⬝ᵥ z
    have hq : q = r * (z ⬝ᵥ p) + z ⬝ᵥ w := by
      conv_lhs => unfold q; arg 2; unfold z
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hs : q^2 ≤ (r^2 + 1) * ((z ⬝ᵥ p)^2 + (z ⬝ᵥ w)^2) := by
      rw [hq]
      nlinarith only [sq_nonneg (z ⬝ᵥ p - r * (z ⬝ᵥ w))]
    have hh := mul_le_mul_of_nonneg_left (hc z y) (show 0 ≤ r^2 + 1 by positivity)
    have hbound : q^2 ≤ (r^2 + 1) * (q * (y ⬝ᵥ y)) := hs.trans hh
    change q ≤ _
    by_contra! h
    have hy : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun i _ => mul_self_nonneg (y i)
    have hpos : 0 < q := (mul_nonneg (by positivity) hy).trans_lt h
    exact (not_lt_of_ge hbound) (by
      simpa only [pow_two, mul_left_comm, mul_assoc] using mul_lt_mul_of_pos_left h hpos)
  have hquad (r : ℝ) :
      0 ≤ (y ⬝ᵥ y - p ⬝ᵥ p) * (r * r) + (-2 * (p ⬝ᵥ w)) * r + (y ⬝ᵥ y - w ⬝ᵥ w) := by
    have h := hnorm r
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, dotProduct_comm w p] at h
    linarith only [h]
  have hd := discrim_le_zero hquad
  unfold discrim at hd
  linarith only [hd]

private theorem transpose_cap (P W : M5) (hP : Pᵀ = P) (hc : TwoSliceCap P W) :
    TwoSliceCap P Wᵀ := by
  intro x y
  rw [show x ⬝ᵥ (P *ᵥ y) = y ⬝ᵥ (P *ᵥ x) by
    simpa only [hP] using dotProduct_transpose_mulVec P x y,
    dotProduct_transpose_mulVec W x y, mul_comm (x ⬝ᵥ x)]
  exact hc y x

/-- The two actual signs of the coefficient defect give a single absolute-value bound. -/
private theorem pointwise_signed (P H K : M5) (hP : Pᵀ = P) (hH : Hᵀ = H) (hK : Kᵀ = -K)
    (hc : TwoSliceCap P (H + K)) (y : Vec5) :
    let q := fun A : M5 => y ⬝ᵥ (A *ᵥ y)
    q (covariance P H)^2 + q (anisotropy P K)^2 +
      |2 * q (covariance P H) * q (anisotropy P K) + q (defectP P) * q (signedDefect H K)| ≤
      q (defectP P) * q (defectW H K) := by
  let p := P *ᵥ y
  let h := H *ᵥ y
  let k := K *ᵥ y
  have hp (A : M5) : y ⬝ᵥ ((P * A) *ᵥ y) = p ⬝ᵥ (A *ᵥ y) := by
    rw [← mulVec_mulVec, ← dotProduct_transpose_mulVec, hP, dotProduct_comm (A *ᵥ y)]
  have hh (A : M5) : y ⬝ᵥ ((H * A) *ᵥ y) = h ⬝ᵥ (A *ᵥ y) := by
    rw [← mulVec_mulVec, ← dotProduct_transpose_mulVec, hH, dotProduct_comm (A *ᵥ y)]
  have hk (A : M5) : y ⬝ᵥ ((K * A) *ᵥ y) = -(k ⬝ᵥ (A *ᵥ y)) := by
    rw [← mulVec_mulVec, ← dotProduct_transpose_mulVec, hK, neg_mulVec, dotProduct_neg, dotProduct_comm (A *ᵥ y)]
  have hk' : y ⬝ᵥ ((Kᵀ * K) *ᵥ y) = k ⬝ᵥ k := by
    rw [← mulVec_mulVec, ← dotProduct_transpose_mulVec, transpose_transpose]
  have hplus := coefficient_minor P (H + K) hc y
  have hminus := coefficient_minor P (H + K)ᵀ (transpose_cap P (H + K) hP hc) y
  rw [transpose_add, hH, hK, ← sub_eq_add_neg, sub_mulVec] at hminus
  rw [add_mulVec] at hplus
  change (p ⬝ᵥ (h + k))^2 ≤ _ at hplus
  change (p ⬝ᵥ (h - k))^2 ≤ _ at hminus
  dsimp only
  simp only [covariance, anisotropy, defectP, defectW, signedDefect,
    smul_mulVec, dotProduct_smul, smul_eq_mul, add_mulVec, sub_mulVec,
    dotProduct_add, dotProduct_sub, one_mulVec, hp, hh, hk, hk',
    show P *ᵥ y = p from rfl, show H *ᵥ y = h from rfl, show K *ᵥ y = k from rfl]
  have half (a : ℝ) : (1 / 2) * (a + a) = a := by ring
  simp only [dotProduct_comm h p, dotProduct_comm k p, dotProduct_comm k h,
    sub_neg_eq_add, half, ← two_mul (h ⬝ᵥ k)]
  have hbound : |2 * (p ⬝ᵥ h) * (p ⬝ᵥ k) + (y ⬝ᵥ y - p ⬝ᵥ p) * (2 * (h ⬝ᵥ k))| ≤
      (y ⬝ᵥ y - p ⬝ᵥ p) * (y ⬝ᵥ y - h ⬝ᵥ h - k ⬝ᵥ k) -
        ((p ⬝ᵥ h)^2 + (p ⬝ᵥ k)^2) := by
    change (p ⬝ᵥ (h + k))^2 ≤
      (y ⬝ᵥ y - p ⬝ᵥ p) * (y ⬝ᵥ y - (h + k) ⬝ᵥ (h + k)) at hplus
    change (p ⬝ᵥ (h - k))^2 ≤
      (y ⬝ᵥ y - p ⬝ᵥ p) * (y ⬝ᵥ y - (h - k) ⬝ᵥ (h - k)) at hminus
    simp only [dotProduct_add, dotProduct_sub, add_dotProduct, sub_dotProduct,
      dotProduct_comm k h] at hplus hminus
    exact abs_le.mpr ⟨by linarith only [hminus], by linarith only [hplus]⟩
  simpa only [add_comm] using (le_sub_iff_add_le.mp hbound)

private theorem quad_compress (V : Frame) (A : M5) (v : Fin 4 → ℝ) :
    v ⬝ᵥ (compress V A *ᵥ v) = (V *ᵥ v) ⬝ᵥ (A *ᵥ (V *ᵥ v)) := by
  rw [compress, Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_transpose_mulVec,
    ← mulVec_mulVec, dotProduct_comm]

private theorem sum_quadratic_mul (A B : M4) (hB : Bᵀ = B) :
    (∑ d : Direction, (direction d ⬝ᵥ (A *ᵥ direction d)) *
      (direction d ⬝ᵥ (B *ᵥ direction d))) = moment A B / 2 := by
  have hs (i j : Fin 4) : B i j = B j i := by
    simpa only [transpose_apply] using (congrFun (congrFun hB i) j).symm
  have h := average_quadratic_mul A B
  have ht : (A * B).trace = ∑ i, ∑ j, A i j * B j i := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  have he : (∑ i, ∑ j, A i j * B i j) = (A * B).trace := by
    rw [ht]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hs i j]
  rw [he, ← ht] at h
  unfold moment
  linarith only [h]

private theorem transpose_compress (V : Frame) (A : M5) (hA : Aᵀ = A) :
    (compress V A)ᵀ = compress V A := by
  simp only [compress, transpose_mul, transpose_transpose, hA, Matrix.mul_assoc]

/-- Signed fourth-moment inequality in the coordinates of a four-plane.
For an orthonormal frame V the corresponding orthogonal projector is V * Vᵀ.
The compression inequality itself holds for any V. -/
private theorem signed_fourth_moment (P H K : M5) (hP : Pᵀ = P) (hH : Hᵀ = H) (hK : Kᵀ = -K)
    (hc : TwoSliceCap P (H + K)) (V : Frame) :
    let L := compress V (defectP P)
    let S := compress V (defectW H K)
    let T := compress V (signedDefect H K)
    let M := compress V (covariance P H)
    let N := compress V (anisotropy P K)
    moment M M + moment N N + |2 * moment M N + moment L T| ≤ moment L S := by
  intro L S T M N
  have hS : Sᵀ = S := transpose_compress V _ (by
    simp only [defectW, transpose_sub, transpose_one, transpose_mul, hH, transpose_transpose])
  have hT : Tᵀ = T := transpose_compress V _ (by
    simp only [signedDefect, transpose_sub, transpose_mul, hH, hK, neg_mul, mul_neg]
    abel)
  have hM : Mᵀ = M := transpose_compress V _ (by
    simp [covariance, transpose_mul, hP, hH, add_comm])
  have hN : Nᵀ = N := transpose_compress V _ (by
    simp only [anisotropy, transpose_smul, transpose_sub, transpose_mul, hP, hK, neg_mul,
      mul_neg]
    congr 1
    abel)
  let q := fun (A : M4) (d : Direction) => direction d ⬝ᵥ (A *ᵥ direction d)
  have hpoint (d : Direction) :
      q M d ^ 2 + q N d ^ 2 + |2 * q M d * q N d + q L d * q T d| ≤ q L d * q S d := by
    simpa only [q, L, S, T, M, N, quad_compress] using
      pointwise_signed P H K hP hH hK hc (V *ᵥ direction d)
  have hplus (d : Direction) :
      q M d * q M d + q N d * q N d + (2 * (q M d * q N d) + q L d * q T d) ≤
        q L d * q S d := by
    linarith only [hpoint d, le_abs_self (2 * q M d * q N d + q L d * q T d)]
  have hminus (d : Direction) :
      q M d * q M d + q N d * q N d - (2 * (q M d * q N d) + q L d * q T d) ≤
        q L d * q S d := by
    linarith only [hpoint d, neg_le_abs (2 * q M d * q N d + q L d * q T d)]
  have hp := Finset.sum_le_sum (s := Finset.univ) (fun d _ => hplus d)
  have hm := Finset.sum_le_sum (s := Finset.univ) (fun d _ => hminus d)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, q,
    sum_quadratic_mul M M hM, sum_quadratic_mul N N hN, sum_quadratic_mul M N hN,
    sum_quadratic_mul L T hT, sum_quadratic_mul L S hS] at hp hm
  have hb : |2 * moment M N + moment L T| ≤ moment L S - (moment M M + moment N N) :=
    abs_le.mpr ⟨by linarith only [hm], by linarith only [hp]⟩
  simpa only [add_comm] using (le_sub_iff_add_le.mp hb)

private noncomputable def projectorMoment (R A B : M5) : ℝ :=
  (R * A * R).trace * (R * B * R).trace + 2 * (R * A * R * B * R).trace

/-- The frame and projector formulas agree for an orthonormal frame. -/
private theorem moment_eq_projector (V : Frame) (hV : Vᵀ * V = 1) (A B : M5) :
    moment (compress V A) (compress V B) = projectorMoment (V * Vᵀ) A B := by
  let R := V * Vᵀ
  have hR : R * R = R := by
    simp only [R, Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ V Vᵀ, hV]
    rw [Matrix.one_mul]
  have tr (X : M5) : (compress V X).trace = (X * R).trace := by
    simpa only [compress, R, Matrix.mul_assoc] using Matrix.trace_mul_comm Vᵀ (X * V)
  have sandwich (X : M5) : (R * X * R).trace = (X * R).trace := by
    rw [Matrix.trace_mul_cycle, hR, Matrix.trace_mul_comm R X]
  have mul_compress : compress V A * compress V B = compress V (A * R * B) := by
    simp only [compress, R, Matrix.mul_assoc]
  have tr_mul : (R * A * R * B * R).trace = (A * R * B * R).trace := by
    simpa only [Matrix.mul_assoc] using sandwich (A * R * B)
  change moment (compress V A) (compress V B) = projectorMoment R A B
  unfold moment projectorMoment
  rw [mul_compress, tr, tr, tr, sandwich, sandwich, tr_mul]

/-- The full two-slice product cap bounds the signed mixed fourth moment on an orthogonal four-plane. -/
theorem signed_fourth_moment_projector (P H K : Matrix (Fin 5) (Fin 5) ℝ)
    (hP : Pᵀ = P) (hH : Hᵀ = H) (hK : Kᵀ = -K)
    (hc : ∀ x y : Fin 5 → ℝ,
      (x ⬝ᵥ (P *ᵥ y)) ^ 2 + (x ⬝ᵥ ((H + K) *ᵥ y)) ^ 2 ≤
        (x ⬝ᵥ x) * (y ⬝ᵥ y))
    (V : Matrix (Fin 5) (Fin 4) ℝ) (hV : Vᵀ * V = 1) :
    let R := V * Vᵀ
    let B := fun A C : Matrix (Fin 5) (Fin 5) ℝ =>
      (R * A * R).trace * (R * C * R).trace + 2 * (R * A * R * C * R).trace
    let L := 1 - P * P
    let S := 1 - H * H - Kᵀ * K
    let T := H * K - K * H
    let M := (1 / 2 : ℝ) • (P * H + H * P)
    let N := (1 / 2 : ℝ) • (P * K - K * P)
    B M M + B N N + |2 * B M N + B L T| ≤ B L S := by
  change projectorMoment (V * Vᵀ) (covariance P H) (covariance P H) +
    projectorMoment (V * Vᵀ) (anisotropy P K) (anisotropy P K) +
      |2 * projectorMoment (V * Vᵀ) (covariance P H) (anisotropy P K) +
        projectorMoment (V * Vᵀ) (defectP P) (signedDefect H K)| ≤
    projectorMoment (V * Vᵀ) (defectP P) (defectW H K)
  simpa only [moment_eq_projector V hV] using signed_fourth_moment P H K hP hH hK hc V

end SignedFourthMoment

end D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveRetainedMoment
