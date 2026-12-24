/- GID: D5/S3/Geometry/UnitQuaternions/RationalPlanarHarmonics/SharpSupport
   generality: G
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/RationalPlanarHarmonics/SharpSupport
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A rational law with twice as many distinct phases and positive rational weights cancels the prescribed harmonics. -/

import D5.S3.Geometry.UnitQuaternions.RationalPlanarHarmonics.DyadicObstruction
import D5.S3.Geometry.UnitQuaternions.RationalPlanarHarmonics.RationalPerturbation
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

set_option autoImplicit false

open Complex Polynomial
open scoped BigOperators ComplexConjugate

namespace D5.S3.Geometry.UnitQuaternions.RationalPlanarHarmonics

private def upperPhase {m : ℕ} (q : Fin (m+1) → ℚ) (j : Fin (m+1)) : ℂ :=
  Complex.mk (firstCoord (K := ℚ) q j) (secondCoord (K := ℚ) q j)

private def phase {m : ℕ} (q : Fin (m+1) → ℚ) (p : SignedNode m) : ℂ :=
  if p.2.val = 0 then upperPhase q p.1 else conj (upperPhase q p.1)

private theorem phase_rational {m : ℕ} (q : Fin (m+1) → ℚ) (p : SignedNode m) :
    rationalUnit (phase q p) := by
  unfold phase
  split
  · exact ⟨firstCoord (K := ℚ) q p.1, secondCoord (K := ℚ) q p.1, on_circle q p.1, rfl⟩
  · refine ⟨firstCoord (K := ℚ) q p.1, -secondCoord (K := ℚ) q p.1, ?_, ?_⟩
    · simpa only [neg_sq] using on_circle q p.1
    · apply Complex.ext <;> simp [upperPhase]

private theorem real_coordinate {m : ℕ} (q : Fin (m+1) → ℚ) (p : SignedNode m) :
    (phase q p).re = firstCoord (K := ℚ) q p.1 := by
  unfold phase
  split <;> simp [upperPhase]

private theorem phase_injective {m : ℕ} (q : Fin (m+1) → ℚ)
    (distinct : Function.Injective (firstCoord (K := ℚ) q))
    (upper : ∀ j : Fin (m+1), j.val ≠ 0 ∧ j.val ≠ m → 0 < q j) :
    Function.Injective (phase q) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ equal
  have re := congrArg Complex.re equal
  rw [real_coordinate, real_coordinate] at re
  have ij : i = j := distinct (by exact_mod_cast re)
  subst j
  have av := a.isLt
  have bv := b.isLt
  have ab : a = b := by
    apply Fin.ext
    by_cases az : a.val = 0 <;> by_cases bz : b.val = 0
    · exact az.trans bz.symm
    · have h := arm_interior (⟨i,b⟩ : SignedNode m) bz
      have interior : i.val ≠ 0 ∧ i.val ≠ m := ⟨h.1.ne',h.2.ne⟩
      have y : (0 : ℝ) < (secondCoord (K := ℚ) q i : ℝ) := by
        exact_mod_cast second_pos q i interior (upper i interior)
      have im := congrArg Complex.im equal
      simp only [phase, ite_eq_left az, ite_eq_right bz, upperPhase, conj_im] at im
      linarith
    · have h := arm_interior (⟨i,a⟩ : SignedNode m) az
      have interior : i.val ≠ 0 ∧ i.val ≠ m := ⟨h.1.ne',h.2.ne⟩
      have y : (0 : ℝ) < (secondCoord (K := ℚ) q i : ℝ) := by
        exact_mod_cast second_pos q i interior (upper i interior)
      have im := congrArg Complex.im equal
      simp only [phase, ite_eq_right az, ite_eq_left bz, upperPhase, conj_im] at im
      linarith
    · unfold armCount at av bv
      split at av <;> split at bv <;> omega
  subst b
  rfl

private theorem re_chebyshev (z : ℂ) (unit : ‖z‖ = 1) (k : ℕ) :
    (z^k).re = (Chebyshev.T ℝ (k : ℤ)).eval z.re := by
  have zne : z ≠ 0 := by intro zero; rw [zero, norm_zero] at unit; exact zero_ne_one unit
  have polar : exp (arg z * I) = z := by
    simpa only [unit, ofReal_one, one_mul] using norm_mul_exp_arg_mul_I z
  have scalar : Real.cos (arg z) = z.re := by rw [cos_arg zne, unit, div_one]
  calc
    _ = Real.cos (k * arg z) := by
      nth_rw 1 [← polar]
      rw [← exp_nat_mul]
      rw [show (k : ℂ) * (arg z * I) = ((k * arg z : ℝ) : ℂ) * I by push_cast; ring]
      exact exp_ofReal_mul_I_re _
    _ = _ := by rw [← scalar, Chebyshev.T_real_cos, Int.cast_natCast]

private theorem upper_norm {m : ℕ} (q : Fin (m+1) → ℚ) (j : Fin (m+1)) :
    ‖upperPhase q j‖ = 1 := by
  have h := on_circle q j
  have cast : (firstCoord (K := ℚ) q j : ℝ)^2 + (secondCoord (K := ℚ) q j : ℝ)^2 = 1 := by
    exact_mod_cast h
  have sq : ‖upperPhase q j‖^2 = 1 := by
    rw [← normSq_eq_norm_sq, normSq_apply]
    simpa only [upperPhase, pow_two] using cast
  nlinarith [norm_nonneg (upperPhase q j)]

private theorem grouped_power {m : ℕ} (q : Fin (m+1) → ℚ) (j : Fin (m+1)) (k : ℕ) :
    (∑ a : Fin (armCount m j), (phase q ⟨j,a⟩)^k) =
      (armCount m j : ℂ) *
        (((Chebyshev.T ℝ (k : ℤ)).eval (firstCoord (K := ℚ) q j : ℝ) : ℝ) : ℂ) := by
  let z := upperPhase q j
  have cheb := re_chebyshev z (upper_norm q j) k
  change (z^k).re = (Chebyshev.T ℝ (k : ℤ)).eval (firstCoord (K := ℚ) q j : ℝ) at cheb
  rw [← cheb]
  by_cases endpt : j.val = 0 ∨ j.val = m
  · have hsize : armCount m j = 1 := by unfold armCount; rw [ite_eq_left endpt]
    have real : z = ((firstCoord (K := ℚ) q j : ℝ) : ℂ) := by
      apply Complex.ext
      · rfl
      · unfold z upperPhase secondCoord
        simp only [ite_eq_left endpt, Rat.cast_zero, ofReal_im]
    have fixed : conj z = z := by rw [real, conj_ofReal]
    have re_eq : (((z^k).re : ℝ) : ℂ) = z^k := by
      rw [real, ← ofReal_pow, ofReal_re]
    have constant (a : Fin (armCount m j)) : phase q ⟨j,a⟩ = z := by
      change (if a.val=0 then z else conj z) = z
      rw [fixed, ite_self]
    simp only [constant, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, re_eq]
  · have hsize : armCount m j = 2 := by unfold armCount; rw [ite_eq_right endpt]
    change (∑ a : Fin (armCount m j), (if a.val = 0 then z else conj z)^k) = _
    rw [hsize, Fin.sum_univ_two]
    simpa only [Fin.val_zero, ite_true, Fin.val_one, one_ne_zero, ite_false,
      Nat.cast_ofNat, ← map_pow, ofReal_mul, ofReal_ofNat] using add_conj (z^k)

private theorem cast_cheb (x : ℚ) (k : ℕ) :
    (Chebyshev.T ℝ (k : ℤ)).eval (x : ℝ) =
      (((Chebyshev.T ℚ (k : ℤ)).eval x : ℚ) : ℝ) := by
  let cast := Rat.castHom ℝ
  change (Chebyshev.T ℝ (k : ℤ)).eval (cast x) = cast ((Chebyshev.T ℚ (k : ℤ)).eval x)
  rw [← Chebyshev.map_T cast, eval_map_apply]

private noncomputable def phaseWeight {m : ℕ} (q : Fin (m+1) → ℚ) (p : SignedNode m) : ℚ :=
  weights (firstCoord (K := ℚ) q) p.1 / armCount m p.1

private theorem phase_weights_moment {m : ℕ} (q : Fin (m+1) → ℚ)
    (distinct : Function.Injective (firstCoord (K := ℚ) q)) (k : ℕ) (bounded : k ≤ m) :
    moment (phase q) (fun p => (phaseWeight q p : ℝ)) k = if k=0 then 1 else 0 := by
  let idx : Fin (m+1) := ⟨k, Nat.lt_succ_of_le bounded⟩
  have solve := weights_solve (firstCoord (K := ℚ) q) (evaluation_det_ne_zero distinct) idx
  have sum_cast := congrArg (fun r : ℚ => ((r : ℝ) : ℂ)) solve
  simp only [Rat.cast_sum, Rat.cast_mul, ofReal_sum, ofReal_mul] at sum_cast
  unfold moment
  rw [Fintype.sum_sigma]
  calc
    _ = ∑ j : Fin (m+1), ((((Chebyshev.T ℚ (k : ℤ)).eval (firstCoord (K := ℚ) q j) : ℚ) : ℝ) : ℂ) *
        (((weights (firstCoord (K := ℚ) q) j : ℚ) : ℝ) : ℂ) := by
      apply Finset.sum_congr rfl
      intro j _
      have hn : (armCount m j : ℂ) ≠ 0 := by exact_mod_cast (arm_positive m j).ne'
      change (∑ a : Fin (armCount m j), ((phaseWeight q ⟨j,a⟩ : ℝ) : ℂ) * (phase q ⟨j,a⟩)^k) = _
      simp only [phaseWeight, Rat.cast_div, ofReal_div, Rat.cast_natCast, ofReal_natCast]
      rw [← Finset.mul_sum, grouped_power, cast_cheb]
      field_simp
    _ = _ := by
      change _ = (if idx.val=0 then 1 else 0)
      simpa only [idx, target, apply_ite, Rat.cast_one, Rat.cast_zero, ofReal_one, ofReal_zero] using sum_cast

/-- Rational unit phases with positive rational weights attain the sharp support size. -/
theorem attain (m : ℕ) (positive : 0 < m) :
    ∃ (z : Fin (2*m) → ℂ) (w : Fin (2*m) → ℚ),
      Function.Injective z ∧ (∀ i, rationalUnit (z i)) ∧ (∀ i, 0 < w i) ∧
      moment z (fun i => (w i : ℝ)) 0 = 1 ∧
      ∀ k, 0 < k → k ≤ m → moment z (fun i => (w i : ℝ)) k = 0 := by
  obtain ⟨q,distinct,positiveW,upper⟩ := rational_perturbation positive
  let e := (rootsEquiv m positive).symm
  let z (i : Fin (2*m)) := phase q (e i)
  let w (i : Fin (2*m)) := phaseWeight q (e i)
  have preservation (k : ℕ) :
      moment z (fun i => (w i : ℝ)) k = moment (phase q) (fun p => (phaseWeight q p : ℝ)) k :=
    e.sum_comp (fun p => (((phaseWeight q p : ℚ) : ℝ) : ℂ) * (phase q p)^k)
  refine ⟨z,w,(phase_injective q distinct upper).comp e.injective,fun i => phase_rational q (e i),?_,?_,?_⟩
  · intro i
    apply div_pos (positiveW (e i).1)
    exact_mod_cast arm_positive m (e i).1
  · rw [preservation, phase_weights_moment q distinct 0 (Nat.zero_le m), ite_eq_left rfl]
  · intro k h0 hm
    rw [preservation, phase_weights_moment q distinct k hm, ite_eq_right h0.ne']

end D5.S3.Geometry.UnitQuaternions.RationalPlanarHarmonics
