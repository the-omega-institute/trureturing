/- GID: D5/S3/Quantum/Dynamics/CompleteGraphProducts/PairFloor
   generality: I
   mirror-B: D5/B/S3/Quantum/Dynamics/CompleteGraphProducts/PairFloor
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: An exact pair return floor supports the direct triple cutoff. -/

import D5.S3.Quantum.Dynamics.ProjectionProbabilityFlow
import D5.S3.Quantum.Dynamics.EnergyEigenstateStationarity
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic

set_option autoImplicit false

noncomputable section
open Matrix
open scoped Matrix Kronecker Matrix.Norms.L2Operator

namespace D5.S3.Quantum.Dynamics.CompleteGraphProducts

open D5.S3.Quantum.Dynamics.ProjectionProbabilityFlow (hamiltonianGenerator hamiltonianPropagator)
open D5.S3.Quantum.Dynamics.EnergyEigenstateStationarity (exp_mulVec_of_eigenvector)

def clique (a : ℕ) : Matrix (Fin (a + 1)) (Fin (a + 1)) ℂ :=
  (⊤ : SimpleGraph (Fin (a + 1))).adjMatrix ℂ

/-- The adjacency matrix of the direct product, with factor orders `a + 1` and `b + 1`. -/
def direct (a b : ℕ) : Matrix (Fin (a + 1) × Fin (b + 1)) (Fin (a + 1) × Fin (b + 1)) ℂ :=
  clique a ⊗ₖ clique b

def phase (t : ℝ) (e : ℂ) : ℂ := Complex.exp (Complex.I * (t : ℂ) * e)

lemma phase_add (t : ℝ) (e f : ℂ) :
    phase t (e + f) = phase t e * phase t f := by
  simp only [phase, mul_add, Complex.exp_add]

lemma phase_norm (t e : ℝ) : ‖phase t e‖ = 1 := by
  simp [phase, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

private lemma phase_pow (t : ℝ) (e : ℂ) (n : ℕ) :
    phase t e ^ n = phase t ((n : ℂ) * e) := by
  rw [phase, ← Complex.exp_nat_mul, phase]
  congr 1
  ring

private def avg (a : ℕ) : Matrix (Fin (a + 1)) (Fin (a + 1)) ℂ :=
  of fun _ _ => ((a : ℂ) + 1)⁻¹

def proj (a : ℕ) (s : Bool) : Matrix (Fin (a + 1)) (Fin (a + 1)) ℂ :=
  if s then avg a else 1 - avg a

def eig (a : ℕ) (s : Bool) : ℂ := if s then a else -1

def wt (a : ℕ) (s : Bool) : ℂ := if s then 1 else a

private lemma avg_idem (a : ℕ) : avg a * avg a = avg a := by
  have hn : (a : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero a
  ext i j
  simp [avg, Matrix.mul_apply, nsmul_eq_mul, Nat.cast_add]
  field_simp

private lemma clique_eq (a : ℕ) : clique a = ((a : ℂ) + 1) • avg a - 1 := by
  have hn : (a : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero a
  rw [clique, SimpleGraph.adjMatrix_top]
  ext i j
  by_cases hij : i = j <;> simp [avg, hij, hn]

lemma clique_mul_proj (a : ℕ) (s : Bool) : clique a * proj a s = eig a s • proj a s := by
  have h : clique a * avg a = (a : ℂ) • avg a := by
    rw [clique_eq, sub_mul, one_mul, Matrix.smul_mul, avg_idem, add_smul, one_smul,
      add_sub_cancel_right]
  cases s
  · simp only [proj, eig, Bool.false_eq_true, ite_false, mul_sub, mul_one, h, neg_smul, one_smul]
    rw [clique_eq, add_smul, one_smul]
    abel
  · simpa [proj, eig] using h

lemma proj_diag (a : ℕ) (s : Bool) (u : Fin (a + 1)) :
    proj a s u u = wt a s / ((a : ℂ) + 1) := by
  have hn : (a : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero a
  cases s
  · simp [proj, avg, wt]
    field_simp
    ring
  · simp [proj, avg, wt, one_div]

lemma projector_sum (a : ℕ) : ∑ s : Bool, proj a s = 1 := by
  simp [proj]

lemma exp_col_of_eigenmatrix {V : Type} [Fintype V] [DecidableEq V]
    (A P : Matrix V V ℂ) (e : ℂ) (h : A * P = e • P) (t : ℝ) (u : V) :
    hamiltonianPropagator A (-t) *ᵥ P.col u = phase t e • P.col u := by
  change NormedSpace.exp ((-t) • hamiltonianGenerator A) *ᵥ P.col u =
    Complex.exp (Complex.I * (t : ℂ) * e) • P.col u
  apply exp_mulVec_of_eigenvector
  have hcol : A *ᵥ P.col u = e • P.col u := by
    rw [← Matrix.mulVec_single_one, Matrix.mulVec_mulVec, h,
      Matrix.smul_mulVec, Matrix.mulVec_single_one]
  rw [hamiltonianGenerator, Matrix.smul_mulVec, Matrix.smul_mulVec, hcol]
  rw [smul_smul (-Complex.I) e]
  change (↑(-t) : ℂ) • ((-Complex.I * e) • P.col u) =
    (Complex.I * (t : ℂ) * e) • P.col u
  rw [smul_smul, Complex.ofReal_neg]
  have he : -(t : ℂ) * (-Complex.I * e) = Complex.I * (t : ℂ) * e := by ring
  rw [he]

lemma direct_diag (a b : ℕ) (u : Fin (a + 1) × Fin (b + 1)) (t : ℝ) :
    hamiltonianPropagator (direct a b) (-t) u u =
      (phase t ((a : ℂ) * b) + b * phase t (-(a : ℂ)) +
        a * phase t (-(b : ℂ)) + (a : ℂ) * b * phase t 1) /
        (((a : ℂ) + 1) * ((b : ℂ) + 1)) := by
  let P (s r : Bool) := proj a s ⊗ₖ proj b r
  have hs : (∑ s : Bool, ∑ r : Bool, P s r) = 1 := by
    simp only [Fintype.sum_bool, P, ← Matrix.kronecker_add, ← Matrix.add_kronecker]
    simpa only [Fintype.sum_bool, projector_sum, Matrix.one_kronecker_one]
      using (show (∑ s : Bool, proj a s) ⊗ₖ (∑ r : Bool, proj b r) = 1 by
        rw [projector_sum, projector_sum, Matrix.one_kronecker_one])
  have hp (s r : Bool) : direct a b * P s r = (eig a s * eig b r) • P s r := by
    change (clique a ⊗ₖ clique b) * (proj a s ⊗ₖ proj b r) = _
    rw [← Matrix.mul_kronecker_mul, clique_mul_proj, clique_mul_proj,
      Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
  have he : (Pi.single u 1 : _ → ℂ) = ∑ s : Bool, ∑ r : Bool, (P s r).col u := by
    funext v
    have h := congrArg (fun M : Matrix _ _ ℂ => M v u) hs
    simpa [Matrix.sum_apply, Matrix.one_apply, Pi.single_apply, eq_comm] using h.symm
  have h := congrFun (congrArg ((hamiltonianPropagator (direct a b) (-t)).mulVec) he) u
  simp only [Matrix.mulVec_single_one, Matrix.mulVec_sum, exp_col_of_eigenmatrix _ _ _ (hp _ _),
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply] at h
  rw [h]
  simp only [P, Matrix.kroneckerMap_apply, proj_diag, Fintype.sum_bool, wt, eig,
    Bool.false_eq_true, ite_false, ite_true, mul_one, neg_one_mul, mul_neg]
  have ha : (a : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero a
  have hb : (b : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero b
  field_simp
  ring

private lemma phase_rotated (a b : ℕ) (u : Fin (a + 1) × Fin (b + 1)) (t : ℝ) :
    phase t (-1) * hamiltonianPropagator (direct a b) (-t) u u =
      ((a : ℂ) * b + b * phase t (-((a : ℂ) + 1)) + a * phase t (-((b : ℂ) + 1)) +
        phase t ((a : ℂ) * b - 1)) / (((a : ℂ) + 1) * ((b : ℂ) + 1)) := by
  rw [direct_diag, ← mul_div_assoc]
  congr 1
  have hstep (e : ℂ) : phase t (-1) * phase t e = phase t (e - 1) := by
    rw [← phase_add]
    congr 1
    ring
  calc
    _ = (phase t (-1) * phase t ((a : ℂ) * b)) +
          b * (phase t (-1) * phase t (-(a : ℂ))) +
          a * (phase t (-1) * phase t (-(b : ℂ))) +
          (a : ℂ) * b * (phase t (-1) * phase t 1) := by ring
    _ = _ := by
      rw [hstep, hstep, hstep, hstep]
      rw [sub_self, show phase t 0 = 1 by simp [phase]]
      rw [show -(a : ℂ) - 1 = -((a : ℂ) + 1) by ring,
        show -(b : ℂ) - 1 = -((b : ℂ) + 1) by ring]
      ring

private lemma square_phase_bound {z : ℂ} (hz : ‖z‖ = 1) : ‖(2 + z) ^ 2‖ ≥ 1 := by
  have h := norm_sub_norm_le (2 : ℂ) (-z)
  simp only [norm_neg, hz, sub_neg_eq_add] at h
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [h2] at h
  rw [norm_pow]
  nlinarith [sq_nonneg (‖2 + z‖ - 1)]

private lemma unit_dist_sq {z : ℂ} (hz : ‖z‖ = 1) :
    ‖z + 1‖ ^ 2 = 2 + 2 * z.re := by
  have hs : Complex.normSq z = 1 := by rw [← Complex.sq_norm, hz, one_pow]
  rw [Complex.normSq_apply] at hs
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, add_zero]
  nlinarith

private lemma mixed_phase_bound {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    (12 : ℝ) / 59 ≤ ‖6 + 3 * z ^ 3 + 2 * z ^ 4 + w‖ := by
  let A := ‖z ^ 3 + 1‖
  let B := ‖z ^ 4 + 1‖
  have hdist : ‖z - 1‖ ≤ A + B := by
    have h := norm_sub_le (z ^ 4 + 1) (z * (z ^ 3 + 1))
    rw [norm_mul, hz, one_mul] at h
    have he : z ^ 4 + 1 - z * (z ^ 3 + 1) = -(z - 1) := by ring
    rw [he, norm_neg] at h
    linarith [h]
  have hle : ‖z ^ 3 - 1‖ ≤ 3 * ‖z - 1‖ := by
    have he : z ^ 3 - 1 = (z - 1) * (z ^ 2 + z + 1) := by ring
    have hs : ‖z ^ 2 + z + 1‖ ≤ 3 := by
      have h1 := norm_add_le (z ^ 2 + z) (1 : ℂ)
      have h2 := norm_add_le (z ^ 2) z
      simp only [norm_one, norm_pow, hz, one_pow] at h1 h2
      linarith
    rw [he, norm_mul]
    nlinarith [mul_nonneg (norm_nonneg (z - 1)) (sub_nonneg.mpr hs)]
  have hlin : 2 ≤ 4 * A + 3 * B := by
    have h := norm_sub_le (z ^ 3 + 1) (z ^ 3 - 1)
    have he : z ^ 3 + 1 - (z ^ 3 - 1) = 2 := by ring
    rw [he] at h
    norm_num at h
    change 2 ≤ A + ‖z ^ 3 - 1‖ at h
    linarith
  have hq : (12 : ℝ) / 59 ≤ 3 / 2 * A ^ 2 + B ^ 2 := by
    nlinarith [sq_nonneg (9 * A - 8 * B),
      mul_nonneg (sub_nonneg.mpr hlin) (by linarith : 0 ≤ (4 * A + 3 * B) + 2)]
  have ha : A ^ 2 = 2 + 2 * (z ^ 3).re := unit_dist_sq (by simp [norm_pow, hz])
  have hb : B ^ 2 = 2 + 2 * (z ^ 4).re := unit_dist_sq (by simp [norm_pow, hz])
  have hwr : -1 ≤ w.re := by
    have h := Complex.abs_re_le_norm w
    rw [hw] at h
    exact (abs_le.mp h).1
  have hRe := (le_abs_self _).trans
    (Complex.abs_re_le_norm (6 + 3 * z ^ 3 + 2 * z ^ 4 + w))
  simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    zero_mul, sub_zero] at hRe
  linarith

private lemma rotated_norm (a b : ℕ) (u : Fin (a + 1) × Fin (b + 1)) (t : ℝ) :
    ‖hamiltonianPropagator (direct a b) (-t) u u‖ =
      ‖(a : ℂ) * b + b * phase t (-((a : ℂ) + 1)) + a * phase t (-((b : ℂ) + 1)) +
        phase t ((a : ℂ) * b - 1)‖ / (((a : ℝ) + 1) * ((b : ℝ) + 1)) := by
  have h := congrArg norm (phase_rotated a b u t)
  have h1 : ‖phase t (-1)‖ = 1 := by exact_mod_cast phase_norm t (-1)
  have hcast (k : ℕ) : ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 := by
    simpa only [Nat.cast_succ] using Complex.norm_natCast (n := k + 1)
  simpa only [norm_mul, norm_div, h1, one_mul, hcast] using h

private lemma phase_norm_neg_nat (t : ℝ) (a : ℕ) : ‖phase t (-(a : ℂ))‖ = 1 := by
  exact_mod_cast phase_norm t (-(a : ℝ))

private lemma phase_norm_ab_sub (t : ℝ) (a b : ℕ) :
    ‖phase t ((a : ℂ) * b - 1)‖ = 1 := by
  exact_mod_cast phase_norm t ((a : ℝ) * b - 1)

private lemma dominance (a b : ℕ) (u : Fin (a + 1) × Fin (b + 1)) (t : ℝ) :
    ((a : ℝ) * b - (a + b + 1)) / (((a : ℝ) + 1) * ((b : ℝ) + 1)) ≤
      ‖hamiltonianPropagator (direct a b) (-t) u u‖ := by
  rw [rotated_norm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  let x := (b : ℂ) * phase t (-((a : ℂ) + 1))
  let y := (a : ℂ) * phase t (-((b : ℂ) + 1))
  let w := phase t ((a : ℂ) * b - 1)
  have hx : ‖x‖ = (b : ℝ) := by
    simp only [x, norm_mul, Complex.norm_natCast, ← Nat.cast_add_one, phase_norm_neg_nat, mul_one]
  have hy : ‖y‖ = (a : ℝ) := by
    simp only [y, norm_mul, Complex.norm_natCast, ← Nat.cast_add_one, phase_norm_neg_nat, mul_one]
  have hw : ‖w‖ = 1 := phase_norm_ab_sub t a b
  have h₁ := norm_add_le x y
  have h₂ := norm_add_le (x + y) w
  have h₃ := norm_sub_norm_le ((a : ℂ) * b) (-(x + y + w))
  rw [norm_neg, sub_neg_eq_add, norm_mul, Complex.norm_natCast, Complex.norm_natCast] at h₃
  simp only [hx, hy, hw] at h₁ h₂
  change _ ≤ ‖(a : ℂ) * b + x + y + w‖
  rw [add_assoc ((a : ℂ) * b) x y, add_assoc ((a : ℂ) * b) (x + y) w]
  linarith

private lemma three_three_norm (u : Fin 3 × Fin 3) (t : ℝ) :
    ‖hamiltonianPropagator (direct 2 2) (-t) u u‖ = ‖(2 + phase t 3) ^ 2‖ / 9 := by
  rw [rotated_norm]
  norm_num
  have h : phase t (-3) * phase t 3 = 1 := by
    rw [← phase_add]
    simp [phase]
  have he : 4 + 2 * phase t (-3) + 2 * phase t (-3) + phase t 3 =
      phase t (-3) * (2 + phase t 3) ^ 2 := by
    linear_combination -(4 + phase t 3) * h
  rw [he, norm_mul, show ‖phase t (-3)‖ = 1 by simpa using phase_norm t (-3), one_mul, norm_pow]

private lemma three_three_floor (u : Fin 3 × Fin 3) :
    (∀ t : ℝ, (1 : ℝ) / 9 ≤ ‖hamiltonianPropagator (direct 2 2) (-t) u u‖) ∧
    ∃ t : ℝ, 0 < t ∧ ‖hamiltonianPropagator (direct 2 2) (-t) u u‖ = 1 / 9 := by
  constructor
  · intro t
    rw [three_three_norm]
    exact div_le_div_of_nonneg_right
      (square_phase_bound (by simpa using phase_norm t 3)) (by norm_num)
  · refine ⟨Real.pi / 3, by positivity, ?_⟩
    rw [three_three_norm]
    have h : phase (Real.pi / 3) 3 = -1 := by
      unfold phase
      rw [Complex.ofReal_div]
      convert Complex.exp_pi_mul_I using 2
      norm_num
      ring
    rw [h]
    norm_num

private lemma three_four_floor (u : Fin 3 × Fin 4) (t : ℝ) :
    (1 : ℝ) / 59 ≤ ‖hamiltonianPropagator (direct 2 3) (-t) u u‖ := by
  rw [rotated_norm]
  norm_num
  have h₃ : phase t (-1) ^ 3 = phase t (-3) := by simpa using phase_pow t (-1) 3
  have h₄ : phase t (-1) ^ 4 = phase t (-4) := by simpa using phase_pow t (-1) 4
  rw [← h₃, ← h₄]
  have h := mixed_phase_bound
    (z := phase t (-1)) (w := phase t 5)
    (by simpa using phase_norm t (-1)) (by simpa using phase_norm t 5)
  linarith

private lemma reverse_norm (a b : ℕ) (u : Fin (a + 1) × Fin (b + 1)) (t : ℝ) :
    ‖hamiltonianPropagator (direct a b) (-t) u u‖ =
      ‖hamiltonianPropagator (direct b a) (-t) (u.2, u.1) (u.2, u.1)‖ := by
  rw [direct_diag, direct_diag]
  congr 1
  ring

lemma phase_pair (t e : ℝ) :
    phase t e + phase t (-(e : ℂ)) = 2 * (Real.cos (e * t) : ℂ) := by
  rw [Complex.ofReal_cos, Complex.two_cos]
  push_cast
  unfold phase
  congr 2 <;> ring

private lemma two_zero (b : ℕ) (hb : 1 ≤ b) (u : Fin 2 × Fin (b + 1)) :
    ∃ t : ℝ, 0 < t ∧ hamiltonianPropagator (direct 1 b) (-t) u u = 0 := by
  let f := fun t : ℝ => Real.cos ((b : ℝ) * t) + b * Real.cos t
  have hc : Continuous f := by fun_prop
  have hzero : f 0 = 1 + b := by simp [f]
  have hpi : f Real.pi ≤ 0 := by
    dsimp [f]
    rw [Real.cos_pi]
    have h := Real.cos_le_one ((b : ℝ) * Real.pi)
    have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
    linarith
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' Real.pi_pos.le hc.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (f Real.pi) (f 0) from ⟨hpi, by rw [hzero]; positivity⟩)
  have ht' : 0 < t := by
    refine lt_of_le_of_ne ht.1 (Ne.symm ?_)
    intro ht0
    rw [ht0, hzero] at hft
    linarith [Nat.cast_nonneg (α := ℝ) b]
  refine ⟨t, ht', ?_⟩
  rw [direct_diag]
  norm_num
  have h₁ : phase t (b : ℂ) + phase t (-(b : ℂ)) =
      2 * (Real.cos ((b : ℝ) * t) : ℂ) := by exact_mod_cast phase_pair t (b : ℝ)
  have h₂ : phase t 1 + phase t (-1) = 2 * (Real.cos t : ℂ) := by simpa using phase_pair t 1
  have hnum : phase t (b : ℂ) + b * phase t (-1) + phase t (-(b : ℂ)) +
      b * phase t 1 = 2 * (f t : ℂ) := by
    dsimp [f]
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_natCast]
    linear_combination h₁ + (b : ℂ) * h₂
  rw [hnum, hft]
  simp

/-- The two-factor direct product is sedentary exactly when both orders exceed two.
The exceptional pairs have explicit uniform bounds, and the bound for two triangles is attained. -/
theorem direct_product_sedentariness (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (u : Fin (a + 1) × Fin (b + 1)) :
    ((∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t →
        C ≤ ‖hamiltonianPropagator (direct a b) (-t) u u‖) ↔ 2 ≤ a ∧ 2 ≤ b) ∧
    (∀ t : ℝ, ((a : ℝ) * b - (a + b + 1)) / (((a : ℝ) + 1) * ((b : ℝ) + 1)) ≤
      ‖hamiltonianPropagator (direct a b) (-t) u u‖) ∧
    (a = 2 → b = 2 →
      (∀ t : ℝ, (1 : ℝ) / 9 ≤ ‖hamiltonianPropagator (direct a b) (-t) u u‖) ∧
      ∃ t : ℝ, 0 < t ∧ ‖hamiltonianPropagator (direct a b) (-t) u u‖ = 1 / 9) ∧
    ((a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) →
      ∀ t : ℝ, (1 : ℝ) / 59 ≤ ‖hamiltonianPropagator (direct a b) (-t) u u‖) := by
  have h33 (h₁ : a = 2) (h₂ : b = 2) :
      (∀ t : ℝ, (1 : ℝ) / 9 ≤ ‖hamiltonianPropagator (direct a b) (-t) u u‖) ∧
      ∃ t : ℝ, 0 < t ∧ ‖hamiltonianPropagator (direct a b) (-t) u u‖ = 1 / 9 := by
    subst a b
    exact three_three_floor u
  have h34 (h : (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)) (t : ℝ) :
      (1 : ℝ) / 59 ≤ ‖hamiltonianPropagator (direct a b) (-t) u u‖ := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact three_four_floor u t
    · rw [reverse_norm]
      exact three_four_floor (u.2, u.1) t
  refine ⟨?_, dominance a b u, h33, h34⟩
  constructor
  · rintro ⟨C, hC, hbound⟩
    by_contra h
    push Not at h
    by_cases ha' : 2 ≤ a
    · have he : b = 1 := by have := h ha'; omega
      subst b
      obtain ⟨t, ht, hz⟩ := two_zero a ha (u.2, u.1)
      simpa [reverse_norm a 1 u t, hz, hC.not_ge] using hbound t ht
    · have he : a = 1 := by omega
      subst a
      obtain ⟨t, ht, hz⟩ := two_zero b hb u
      simpa [hz, hC.not_ge] using hbound t ht
  · rintro ⟨ha', hb'⟩
    rcases (show (a = 2 ∧ b = 2) ∨ ((a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)) ∨
        (a - 1) * (b - 1) ≥ 3 by
      by_cases h₁ : a = 2
      · subst a
        simp
        omega
      · by_cases h₂ : b = 2
        · subst b
          simp
          omega
        · right
          right
          calc
            3 ≤ 2 * 2 := by decide
            _ ≤ (a - 1) * (b - 1) := Nat.mul_le_mul (by omega) (by omega)) with h | h | h
    · exact ⟨1 / 9, by norm_num, fun t _ => (h33 h.1 h.2).1 t⟩
    · exact ⟨1 / 59, by norm_num, fun t _ => h34 h t⟩
    · let C := ((a : ℝ) * b - (a + b + 1)) / (((a : ℝ) + 1) * ((b : ℝ) + 1))
      have hnum : (0 : ℝ) < (a : ℝ) * b - (a + b + 1) := by
        have hcast : (3 : ℝ) ≤ ((a : ℝ) - 1) * ((b : ℝ) - 1) := by
          exact_mod_cast (show 3 ≤ (a - 1) * (b - 1) from h)
        nlinarith
      exact ⟨C, div_pos hnum (by positivity), fun t _ => dominance a b u t⟩


end D5.S3.Quantum.Dynamics.CompleteGraphProducts
