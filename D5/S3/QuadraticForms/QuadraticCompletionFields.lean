/- GID: D5/S3/QuadraticForms/QuadraticCompletionFields
   generality: I
   mirror-B: D5/B/S3/QuadraticForms/QuadraticCompletionFields
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Explicit quadratic Gram pencil, masked PSD uniqueness and irrational annihilator obstruction. -/
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Order.Star.Real
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
open Matrix
open scoped Matrix BigOperators
noncomputable section
namespace D5.S3.QuadraticForms.QuadraticCompletionFields

def exchange : Matrix (Fin 6) (Fin 6) ℝ :=
  !![0,1,0,0,0,0; 1,0,0,0,0,0; 0,0,0,1,0,0;
     0,0,1,0,0,0; 0,0,0,0,0,1; 0,0,0,0,1,0]

/-- The exact polynomial parameterization; its conjugate is obtained by changing t to -t. -/
def kernelColumns (t : ℝ) : Matrix (Fin 6) (Fin 2) ℝ :=
  !![0,1; t^2+(t^2-6)*t,0; t,-1-t; -2*t^2-2*t,-2*t; t,2; -2*t^2+2*t,t^2-t]

def pairedForm (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-8*t^3, 2*t^2*(2*t-1); 2*t^2*(2*t-1), 8*t^2]

theorem exchange_gram (t : ℝ) :
    (kernelColumns t).transpose * exchange * kernelColumns t = pairedForm t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [kernelColumns, exchange, pairedForm, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_succ] <;> ring

theorem conjugate_cross_zero (t : ℝ) :
    (kernelColumns t).transpose * exchange * kernelColumns (-t) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [kernelColumns, exchange, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_succ] <;> ring

theorem pairedForm_det (t : ℝ) :
    (pairedForm t).det = -4*t^4*(4*t^2+12*t+1) := by
  rw [Matrix.det_fin_two]
  norm_num [pairedForm]
  ring

def partner (i : Fin 6) : Fin 6 := ![1,0,3,2,5,4] i

theorem partner_involutive : Function.Involutive partner := by
  intro i
  fin_cases i <;> decide

def stressEntry (t : ℝ) (i j : Fin 6) : ℝ :=
  kernelColumns t i 0 * kernelColumns t j 0 +
    t * kernelColumns t i 1 * kernelColumns t j 1

theorem stress_mask_zero (t : ℝ) (i : Fin 6) :
    stressEntry t i (partner i) = 0 := by
  fin_cases i <;> norm_num [stressEntry, kernelColumns, partner] <;> ring

theorem kernel_row_nonzero (t : ℝ) (ht : 2 < t) (i : Fin 6) :
    ∃ j : Fin 2, kernelColumns t i j ≠ 0 := by
  fin_cases i
  · exact ⟨1, by norm_num [kernelColumns]⟩
  · refine ⟨0, ?_⟩
    have h : t^2+(t^2-6)*t = t*(t+3)*(t-2) := by ring
    change t^2+(t^2-6)*t ≠ 0
    rw [h]
    exact mul_ne_zero (mul_ne_zero (by linarith) (by linarith)) (by linarith)
  · exact ⟨0, by change t ≠ 0; linarith⟩
  · exact ⟨1, by change -2*t ≠ 0; linarith⟩
  · exact ⟨0, by change t ≠ 0; linarith⟩
  · refine ⟨1, ?_⟩
    change t^2-t ≠ 0
    have h : t^2-t = t*(t-1) := by ring
    rw [h]
    exact mul_ne_zero (by linarith) (by linarith)


/-- The literal K2,2,2 observation mask: diagonal and all positions except partners. -/
def Agrees (G Y : Matrix (Fin 6) (Fin 6) ℝ) : Prop :=
  ∀ i j, j ≠ partner i → Y i j = G i j

def exposure (Y : Matrix (Fin 6) (Fin 6) ℝ) (t : ℝ) : ℝ :=
  dotProduct (fun i => kernelColumns t i 0) (Y *ᵥ (fun i => kernelColumns t i 0)) +
    t * dotProduct (fun i => kernelColumns t i 1) (Y *ᵥ (fun i => kernelColumns t i 1))

theorem exposure_eq_sum (Y : Matrix (Fin 6) (Fin 6) ℝ) (t : ℝ) :
    exposure Y t = ∑ i, ∑ j, Y i j * stressEntry t i j := by
  simp only [exposure, dotProduct, Matrix.mulVec, stressEntry, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem exposure_agrees (G Y : Matrix (Fin 6) (Fin 6) ℝ) (t : ℝ)
    (h : Agrees G Y) : exposure Y t = exposure G t := by
  rw [exposure_eq_sum, exposure_eq_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j = partner i
  · subst j
    rw [stress_mask_zero, mul_zero, mul_zero]
  · rw [h i j hj]

theorem kernelColumns_mulVec_eq_zero {Y : Matrix (Fin 6) (Fin 6) ℝ}
    {t : ℝ} (h : Y * kernelColumns t = 0) (j : Fin 2) :
    Y *ᵥ (fun i => kernelColumns t i j) = 0 := by
  ext i
  have hh := congrFun (congrFun h i) j
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hh

theorem exposure_zero_of_kernel (G : Matrix (Fin 6) (Fin 6) ℝ) (t : ℝ)
    (h : G * kernelColumns t = 0) : exposure G t = 0 := by
  simp [exposure, kernelColumns_mulVec_eq_zero h 0, kernelColumns_mulVec_eq_zero h 1]

theorem kernel_of_exposure_zero (Y : Matrix (Fin 6) (Fin 6) ℝ) (t : ℝ)
    (ht : 0 < t) (hY : Y.PosSemidef) (h : exposure Y t = 0) :
    Y * kernelColumns t = 0 := by
  let x0 : Fin 6 → ℝ := fun i => kernelColumns t i 0
  let x1 : Fin 6 → ℝ := fun i => kernelColumns t i 1
  have h0 : 0 ≤ dotProduct x0 (Y *ᵥ x0) := by
    simpa [x0] using hY.dotProduct_mulVec_nonneg x0
  have h1 : 0 ≤ dotProduct x1 (Y *ᵥ x1) := by
    simpa [x1] using hY.dotProduct_mulVec_nonneg x1
  change dotProduct x0 (Y *ᵥ x0) + t * dotProduct x1 (Y *ᵥ x1) = 0 at h
  have e0 : dotProduct x0 (Y *ᵥ x0) = 0 := by nlinarith
  have e1 : dotProduct x1 (Y *ᵥ x1) = 0 := by
    by_contra hn
    have hp : 0 < dotProduct x1 (Y *ᵥ x1) := lt_of_le_of_ne h1 (Ne.symm hn)
    linarith [mul_pos ht hp]
  have z0 : Y *ᵥ x0 = 0 := hY.dotProduct_mulVec_zero_iff.mp (by simpa using e0)
  have z1 : Y *ᵥ x1 = 0 := hY.dotProduct_mulVec_zero_iff.mp (by simpa using e1)
  ext i j
  fin_cases j
  · exact congrFun z0 i
  · exact congrFun z1 i


theorem eq_of_agrees_kernel {G Y : Matrix (Fin 6) (Fin 6) ℝ} (t : ℝ)
    (ht : 2 < t) (h : Agrees G Y) (hG : G * kernelColumns t = 0)
    (hY : Y * kernelColumns t = 0) : Y = G := by
  have hz : (Y-G) * kernelColumns t = 0 := by rw [Matrix.sub_mul, hY, hG, sub_self]
  ext i j
  by_cases hj : j = partner i
  · subst j
    obtain ⟨k, hk⟩ := kernel_row_nonzero t ht (partner i)
    have hzero := congrFun (congrFun hz i) k
    rw [Matrix.mul_apply] at hzero
    have hsum : (∑ x : Fin 6, (Y-G) i x * kernelColumns t x k) =
        (Y-G) i (partner i) * kernelColumns t (partner i) k := by
      refine Finset.sum_eq_single (partner i) ?_ ?_
      · intro b _ hb
        simp [Matrix.sub_apply, h i b hb]
      · simp
    rw [hsum, Matrix.zero_apply, Matrix.sub_apply] at hzero
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right hk)
  · exact h i j hj

/-- Every PSD completion of the literal mask equals the exposed matrix.
The premise is an actual annihilating Gram pencil, not a guessed rank bound. -/
theorem unique_psd_completion (G Y : Matrix (Fin 6) (Fin 6) ℝ) (t : ℝ)
    (ht : 2 < t) (hG : G * kernelColumns t = 0)
    (hY : Y.PosSemidef) (h : Agrees G Y) : Y = G := by
  have hzero : exposure Y t = 0 := (exposure_agrees G Y t h).trans (exposure_zero_of_kernel G t hG)
  exact eq_of_agrees_kernel t ht h hG (kernel_of_exposure_zero Y t (by linarith) hY hzero)

def realCast (B : Matrix (Fin 6) (Fin 6) ℚ) : Matrix (Fin 6) (Fin 6) ℝ :=
  fun i j => (B i j : ℝ)

def pencil (B : Matrix (Fin 6) (Fin 6) ℚ) (t : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  realCast B + t • exchange

theorem missing_entry_pencil (B : Matrix (Fin 6) (Fin 6) ℚ) (t : ℝ) (i : Fin 6) :
    pencil B t i (partner i) = (B i (partner i) : ℝ) + t := by
  fin_cases i <;> simp [pencil, realCast, exchange, partner]

theorem specified_entry_pencil (B : Matrix (Fin 6) (Fin 6) ℚ) (t : ℝ)
    (i j : Fin 6) (h : j ≠ partner i) :
    pencil B t i j = (B i j : ℝ) := by
  fin_cases i <;> fin_cases j <;>
    first | exact (h rfl).elim | simp [pencil, realCast, exchange]

/-- Conditional on the exact pencil being PSD and annihilating the explicit kernel,
the literal rational mask has no rational PSD completion for any irrational t. -/
theorem no_rational_completion_of_pencil (B : Matrix (Fin 6) (Fin 6) ℚ) (t : ℝ)
    (ht : 2 < t) (hirr : Irrational t)
    (hG : pencil B t * kernelColumns t = 0)
    (C : Matrix (Fin 6) (Fin 6) ℚ) (hC : (realCast C).PosSemidef)
    (hmask : ∀ i j, j ≠ partner i → C i j = B i j) : False := by
  have ha : Agrees (pencil B t) (realCast C) := by
    intro i j hj
    rw [specified_entry_pencil B t i j hj, realCast, hmask i j hj]
  have he := unique_psd_completion (pencil B t) (realCast C) t ht hG hC ha
  have hm := congrFun (congrFun he 0) (partner 0)
  rw [missing_entry_pencil B t 0] at hm
  change (C 0 (partner 0) : ℝ) = (B 0 (partner 0) : ℝ) + t at hm
  apply hirr.ne_rat (C 0 (partner 0) - B 0 (partner 0))
  push_cast
  linarith


theorem realCast_mul (A B : Matrix (Fin 6) (Fin 6) ℚ) :
    realCast (A * B) = realCast A * realCast B := by
  ext i j
  simp [realCast, Matrix.mul_apply]

theorem mul_exchange_apply (A : Matrix (Fin 6) (Fin 6) ℝ) (i j : Fin 6) :
    (A * exchange) i j = A i (partner j) := by
  fin_cases j <;> simp [exchange, partner, Matrix.mul_apply, Fin.sum_univ_succ]

/-- Rational left annihilators are impossible whenever the missing affine
parameter is irrational. This does not require positivity or a rank premise. -/
theorem no_rational_left_annihilator
    (B Z : Matrix (Fin 6) (Fin 6) ℚ) (t : ℝ) (hirr : Irrational t)
    (h : realCast Z * pencil B t = 0) : Z = 0 := by
  have he : realCast Z * pencil B t =
      realCast (Z * B) + t • (realCast Z * exchange) := by
    rw [pencil, Matrix.mul_add, Matrix.mul_smul, realCast_mul]
  rw [he] at h
  ext i j
  have hh := congrFun (congrFun h i) (partner j)
  change ((Z*B) i (partner j) : ℝ) + t * ((realCast Z * exchange) i (partner j)) = 0 at hh
  rw [mul_exchange_apply, partner_involutive j] at hh
  change ((Z*B) i (partner j) : ℝ) + t * (Z i j : ℝ) = 0 at hh
  change Z i j = 0
  by_contra hn
  have hnR : (Z i j : ℝ) ≠ 0 := by exact_mod_cast hn
  apply hirr.ne_rat (-((Z*B) i (partner j)) / (Z i j))
  push_cast
  exact (eq_div_iff hnR).mpr (by linarith)


section LiteralRationalFamily

variable {K : Type*} [CommRing K]

def den (d : K) : K := 16*d^2-136*d+1

def numer (d : K) : Matrix (Fin 6) (Fin 6) K :=
  !![-4*(d-9)*(16*d^2-143*d-12), -4*d^2+41*d-264,
       -4*(d-9)*(4*d^2-25*d-5), (d-9)*(8*d^2-54*d-35),
       (d-9)*(20*d^2-261*d-14), 2*(d-9)*(4*d+25);
     -4*d^2+41*d-264, -4*(4*d+37), 4*(4*d^2-25*d-26),
       179-28*d, 8*(7*d+10), 20*d-253;
     -4*(d-9)*(4*d^2-25*d-5), 4*(4*d^2-25*d-26),
       8*(d-9)*(4*d+1), -24*d^2+194*d+125,
       2*(d-9)*(8*d^2-22*d-3), 2*(8*d^2-54*d-89);
     (d-9)*(8*d^2-54*d-35), 179-28*d, -24*d^2+194*d+125,
       24*(d-9), 36*d^2-281*d-95, 2*(d-9)*(4*d-17);
     (d-9)*(20*d^2-261*d-14), 8*(7*d+10), 2*(d-9)*(8*d^2-22*d-3),
       36*d^2-281*d-95, 4*(d-9)*(4*d^2+29*d+1), -20*d^2+173*d+136;
     2*(d-9)*(4*d+25), 20*d-253, 2*(8*d^2-54*d-89),
       2*(d-9)*(4*d-17), -20*d^2+173*d+136, 48*(d-9)]

end LiteralRationalFamily

def rationalBase (d : ℚ) : Matrix (Fin 6) (Fin 6) ℚ :=
  (den d)⁻¹ • numer d

theorem den_nonzero (t : ℝ) (hlo : 2 < t) (hhi : t < 5/2) :
    den (t^2) ≠ 0 := by
  have hd0 : 4 < t^2 := by nlinarith
  have hd1 : t^2 < 25/4 := by nlinarith
  have hp : 0 < (t^2-4)*(25/4-t^2) := mul_pos (by linarith) (by linarith)
  rw [den]
  nlinarith

set_option maxHeartbeats 1000000 in
theorem numer_kernel (t : ℝ) :
    numer (t^2) * kernelColumns t = (-t * den (t^2)) • (exchange * kernelColumns t) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [numer, kernelColumns, den, exchange, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

theorem realCast_rationalBase (d : ℚ) :
    realCast (rationalBase d) = (den (d : ℝ))⁻¹ • numer (d : ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [rationalBase, realCast, den, numer]

theorem rationalBase_kernel (d : ℚ) (t : ℝ) (hdt : (d : ℝ) = t^2)
    (hlo : 2 < t) (hhi : t < 5/2) :
    pencil (rationalBase d) t * kernelColumns t = 0 := by
  have hn := den_nonzero t hlo hhi
  rw [pencil, realCast_rationalBase, hdt, Matrix.add_mul, Matrix.smul_mul,
    Matrix.smul_mul, numer_kernel, smul_smul]
  have hs : (den (t^2))⁻¹ * (-t * den (t^2)) = -t := by field_simp
  rw [hs, ← add_smul, neg_add_cancel, zero_smul]

/-- For each rational d=t² in the interval, all PSD completions are forced
onto the explicitly rational-coefficient pencil, and irrational t excludes rational entries. -/
theorem rational_family_no_rational (d : ℚ) (t : ℝ) (hdt : (d : ℝ) = t^2)
    (hlo : 2 < t) (hhi : t < 5/2) (hirr : Irrational t)
    (C : Matrix (Fin 6) (Fin 6) ℚ) (hC : (realCast C).PosSemidef)
    (hmask : ∀ i j, j ≠ partner i → C i j = rationalBase d i j) : False :=
  no_rational_completion_of_pencil (rationalBase d) t hlo hirr
    (rationalBase_kernel d t hdt hlo hhi) C hC hmask

#print axioms exchange_gram
#print axioms conjugate_cross_zero
#print axioms pairedForm_det
#print axioms partner_involutive
#print axioms stress_mask_zero
#print axioms kernel_row_nonzero
#print axioms exposure_eq_sum
#print axioms exposure_agrees
#print axioms kernelColumns_mulVec_eq_zero
#print axioms exposure_zero_of_kernel
#print axioms kernel_of_exposure_zero
#print axioms eq_of_agrees_kernel
#print axioms unique_psd_completion
#print axioms missing_entry_pencil
#print axioms specified_entry_pencil
#print axioms no_rational_completion_of_pencil
#print axioms realCast_mul
#print axioms mul_exchange_apply
#print axioms no_rational_left_annihilator
#print axioms den_nonzero
#print axioms numer_kernel
#print axioms realCast_rationalBase
#print axioms rationalBase_kernel
#print axioms rational_family_no_rational

end D5.S3.QuadraticForms.QuadraticCompletionFields
