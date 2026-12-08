/- GID: D5/S3/Geometry/UnitQuaternions/RationalPlanarHarmonics/RationalPerturbation
   generality: G
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/RationalPlanarHarmonics/RationalPerturbation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Conjugation-symmetric rational perturbations retain positive rational moment-solving weights. -/

import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic
import Mathlib.Data.Fintype.Sigma
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Topology.Algebra.Order.Archimedean

set_option autoImplicit false

open Function Polynomial Matrix
open scoped BigOperators
open Complex Polynomial
open Function Filter Set
open scoped Topology

namespace D5.S3.Geometry.UnitQuaternions.RationalPlanarHarmonics

open Polynomial.Chebyshev (T)

noncomputable def evaluation {K : Type*} [CommRing K] {n : ℕ} (x : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun k j => (T K (k.val : ℤ)).eval (x j)

def target {K : Type*} [Zero K] [One K] {n : ℕ} (k : Fin n) : K :=
  if k.val = 0 then 1 else 0

theorem evaluation_det_ne_zero {K : Type*} [Field K] [NeZero (2 : K)] {n : ℕ}
    {x : Fin n → K} (distinct : Injective x) :
    (evaluation x).det ≠ 0 := by
  let P (k : Fin n) := T K (k.val : ℤ)
  have degree (k : Fin n) : (P k).natDegree = k := by simp [P, Chebyshev.natDegree_T]
  have lead (k : Fin n) : (P k).leadingCoeff ≠ 0 := by
    change (T K (k.val : ℤ)).leadingCoeff ≠ 0
    rw [Chebyshev.leadingCoeff_T]
    exact pow_ne_zero _ (NeZero.ne _)
  let Q (k : Fin n) := C ((P k).leadingCoeff⁻¹) * P k
  have qdeg (k : Fin n) : (Q k).natDegree = k := by
    change (C ((P k).leadingCoeff⁻¹) * P k).natDegree = k.val
    rw [natDegree_C_mul (inv_ne_zero (lead k)), degree]
  have monic (k : Fin n) : (Q k).Monic := by
    show (C ((P k).leadingCoeff⁻¹) * P k).leadingCoeff = 1
    rw [leadingCoeff_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr (inv_ne_zero (lead k)))]
    exact inv_mul_cancel₀ (lead k)
  have factor :
      Matrix.of (fun i j : Fin n => (Q j).eval (x i)) =
      (evaluation x)ᵀ * Matrix.diagonal (fun j => (P j).leadingCoeff⁻¹) := by
    ext i j
    rw [Matrix.mul_diagonal]
    simp [Q, evaluation, P, mul_comm]
  intro zero
  have nonzero : (Matrix.vandermonde x).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr distinct
  apply nonzero
  rw [Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde x Q qdeg monic, factor,
    Matrix.det_mul, Matrix.det_transpose, zero, zero_mul]

noncomputable def weights {K : Type*} [Field K] {n : ℕ} (x : Fin n → K) (i : Fin n) : K :=
  ((evaluation x).cramer target i) / (evaluation x).det

theorem weights_solve {K : Type*} [Field K] {n : ℕ} (x : Fin n → K)
    (det : (evaluation x).det ≠ 0) (k : Fin n) :
    (∑ i : Fin n, (T K (k.val : ℤ)).eval (x i) * weights x i) = target k := by
  have cramer := congrFun (Matrix.mulVec_cramer (evaluation x) target) k
  change (∑ i : Fin n, (T K (k.val : ℤ)).eval (x i) * (evaluation x).cramer target i) =
    (evaluation x).det * target k at cramer
  simp only [weights, ← mul_div_assoc, ← Finset.sum_div, cramer]
  exact mul_div_cancel_left₀ _ det

private theorem weights_unique {K : Type*} [Field K] {n : ℕ} (x : Fin n → K)
    (det : (evaluation x).det ≠ 0) (w : Fin n → K)
    (solution : ∀ k : Fin n, (∑ i : Fin n, (T K (k.val : ℤ)).eval (x i) * w i) = target k) :
    w = weights x := by
  have unique := Matrix.eq_zero_of_mulVec_eq_zero det
    (v := w - weights x) (by
      rw [Matrix.mulVec_sub]
      ext k
      change (∑ i : Fin n, (T K (k.val : ℤ)).eval (x i) * w i) -
        (∑ i : Fin n, (T K (k.val : ℤ)).eval (x i) * weights x i) = 0
      rw [solution k, weights_solve x det k, sub_self])
  exact sub_eq_zero.mp unique

private theorem continuous_weights {n : ℕ} {x : Fin n → ℝ} (det : (evaluation x).det ≠ 0)
    (i : Fin n) : ContinuousAt (fun f : Fin n → ℝ => weights f i) x := by
  have ce : Continuous (evaluation : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) :=
    continuous_matrix fun k j => (T ℝ (k.val : ℤ)).continuous.comp (continuous_apply j)
  have vector : Continuous (fun f : Fin n → ℝ => (evaluation f).cramer (target : Fin n → ℝ)) :=
    ce.matrix_cramer continuous_const
  have numerator := (continuous_apply i).comp vector
  exact numerator.continuousAt.div ce.matrix_det.continuousAt det

private theorem cast_weights {n : ℕ} (x : Fin n → ℚ) (i : Fin n) :
    ((weights x i : ℚ) : ℝ) = weights (fun j => (x j : ℝ)) i := by
  let e := Rat.castHom ℝ
  have table : (evaluation x).map e = evaluation (fun j => (x j : ℝ)) := by
    ext k j
    change e ((T ℚ (k.val : ℤ)).eval (x j)) =
      (T ℝ (k.val : ℤ)).eval (e (x j))
    rw [← Chebyshev.map_T e, Polynomial.eval_map_apply]
  have vec (j : Fin n) : e (target j : ℚ) = (target j : ℝ) := by simp [target, apply_ite]
  have denominator : e (evaluation x).det = (evaluation (fun j => (x j : ℝ))).det :=
    (e.map_det _).trans (congrArg Matrix.det table)
  have numerator : e ((evaluation x).cramer target i) =
      (evaluation (fun j => (x j : ℝ))).cramer target i := by
    rw [Matrix.cramer_apply, Matrix.cramer_apply, e.map_det]
    change (((evaluation x).updateCol i (target : Fin n → ℚ)).map e).det = _
    rw [Matrix.map_updateCol, table]
    congr 2
    exact funext vec
  change e (weights x i) = _
  simp only [weights, map_div₀, numerator, denominator]

def armCount (m : ℕ) (j : Fin (m+1)) : ℕ :=
  if j.val = 0 ∨ j.val = m then 1 else 2

abbrev SignedNode (m : ℕ) := Σ j : Fin (m+1), Fin (armCount m j)

theorem arm_positive (m : ℕ) (j : Fin (m+1)) : 0 < armCount m j := by
  unfold armCount
  split <;> decide

theorem arm_interior {m : ℕ} (p : SignedNode m) (h : p.2.val ≠ 0) :
    0 < p.1.val ∧ p.1.val < m := by
  have bound := p.1.isLt
  have arm := p.2.isLt
  unfold armCount at arm
  split at arm <;> omega

private def rootIndex (m : ℕ) (positive : 0 < m) (p : SignedNode m) : Fin (2*m) :=
  ⟨if p.2.val = 0 then p.1.val else 2*m-p.1.val, by
    have bound := p.1.isLt
    split
    · omega
    · have interior := arm_interior p (by assumption)
      omega⟩

private theorem root_early_iff {m : ℕ} (positive : 0 < m) (p : SignedNode m) :
    (rootIndex m positive p).val ≤ m ↔ p.2.val = 0 := by
  have bound := p.1.isLt
  change (if p.2.val = 0 then p.1.val else 2*m-p.1.val) ≤ m ↔ _
  split
  · omega
  · have interior := arm_interior p (by assumption)
    omega

noncomputable def rootsEquiv (m : ℕ) (positive : 0 < m) : SignedNode m ≃ Fin (2*m) :=
  Equiv.ofBijective (rootIndex m positive) (by
    constructor
    · rintro ⟨i, s⟩ ⟨j, t⟩ same
      have sameVal := congrArg Fin.val same
      have roots : ((rootIndex m positive ⟨i,s⟩).val ≤ m) ↔
          (rootIndex m positive ⟨j,t⟩).val ≤ m := by rw [same]
      have arms : s.val = 0 ↔ t.val = 0 :=
        (root_early_iff positive ⟨i,s⟩).symm.trans (roots.trans (root_early_iff positive ⟨j,t⟩))
      have first_eq : i = j := by
        apply Fin.ext
        change (if s.val=0 then i.val else 2*m-i.val) =
          (if t.val=0 then j.val else 2*m-j.val) at sameVal
        by_cases h : s.val = 0
        · rw [ite_eq_left h, ite_eq_left (arms.mp h)] at sameVal
          exact sameVal
        · rw [ite_eq_right h, ite_eq_right (fun ht => h (arms.mpr ht))] at sameVal
          have l := i.isLt
          have r := j.isLt
          omega
      subst j
      have second_eq : s = t := by
        apply Fin.ext
        have su := s.isLt
        have tu := t.isLt
        by_cases h : s.val = 0
        · exact h.trans (arms.mp h).symm
        · have not_t : t.val ≠ 0 := fun ht => h (arms.mpr ht)
          unfold armCount at su tu
          split at su <;> split at tu <;> omega
      subst t
      rfl
    · intro i
      have bound := i.isLt
      by_cases small : i.val ≤ m
      · let j : Fin (m+1) := ⟨i.val, by omega⟩
        let s : Fin (armCount m j) := ⟨0, arm_positive m j⟩
        refine ⟨⟨j,s⟩,Fin.ext ?_⟩
        simp [rootIndex,j,s]
      · let j : Fin (m+1) := ⟨2*m-i.val, by omega⟩
        have endpoints : ¬(j.val=0 ∨ j.val=m) := by dsimp [j]; omega
        let s : Fin (armCount m j) := ⟨1, by
          unfold armCount
          rw [ite_eq_right endpoints]
          decide⟩
        refine ⟨⟨j,s⟩,Fin.ext ?_⟩
        simp only [rootIndex,s, j, one_ne_zero, ↓reduceIte]
        omega)

private noncomputable def angle (m j : ℕ) : ℝ := j * Real.pi / m
private noncomputable def seedReal (m : ℕ) (j : Fin (m+1)) : ℝ := Real.cos (angle m j.val)
private noncomputable def seedWeight (m : ℕ) (j : Fin (m+1)) : ℝ := armCount m j / (2 * (m : ℝ))

private theorem angle_range {m : ℕ} (positive : 0 < m) (j : Fin (m+1)) :
    angle m j.val ∈ Set.Icc 0 Real.pi := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast positive
  have jle : (j.val : ℝ) ≤ m := by exact_mod_cast (Nat.le_of_lt_succ j.isLt)
  constructor
  · unfold angle
    positivity
  · rw [angle, div_le_iff₀ m0]
    nlinarith [mul_le_mul_of_nonneg_right jle Real.pi_pos.le]

private theorem seed_distinct {m : ℕ} (positive : 0 < m) : Function.Injective (seedReal m) := by
  intro i j equal
  have axis := Real.strictAntiOn_cos.injOn (angle_range positive i) (angle_range positive j) equal
  apply Fin.ext
  have c0 : (m : ℝ) ≠ 0 := by exact_mod_cast positive.ne'
  have h0 := (div_left_inj' c0).mp axis
  have ht := (mul_left_inj' Real.pi_ne_zero).mp h0
  exact_mod_cast ht

private theorem seed_positive {m : ℕ} (positive : 0 < m) (j : Fin (m+1)) :
    0 < seedWeight m j := by
  unfold seedWeight
  apply div_pos
  · exact_mod_cast arm_positive m j
  · have : (0 : ℝ) < m := by exact_mod_cast positive
    positivity

private noncomputable def ζ (m : ℕ) : ℂ := exp (2 * (Real.pi : ℂ) * I / ((2*m : ℕ) : ℂ))

private theorem re_power {m : ℕ} (positive : 0 < m) (k i : ℕ) :
    ((ζ m ^ k)^i).re = Real.cos (k * angle m i) := by
  have hm : (m : ℂ) ≠ 0 := by exact_mod_cast positive.ne'
  rw [ζ, ← exp_nat_mul, ← exp_nat_mul]
  have exponent : (i : ℂ) * ((k : ℂ) * (2 * (Real.pi : ℂ) * I / ((2*m : ℕ) : ℂ))) =
      ((k * angle m i : ℝ) : ℂ) * I := by
    simp only [angle, ofReal_mul, ofReal_div, ofReal_natCast, Nat.cast_mul, Nat.cast_ofNat]
    field_simp
  rw [exponent, exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  simp only [add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]

private theorem regular_cos_sum {m : ℕ} (positive : 0 < m) {k : ℕ} (hd : k < 2*m) :
    (∑ i : Fin (2*m), Real.cos (k * angle m i.val)) =
      if k = 0 then (2 * (m : ℝ)) else 0 := by
  by_cases zero : k = 0
  · simp [zero, Fintype.card_fin]
  · have hp : IsPrimitiveRoot (ζ m) (2*m) :=
      Complex.isPrimitiveRoot_exp (2*m) (by omega)
    have nontrivial : ζ m ^ k ≠ 1 := by
      intro yes
      have lower := Nat.le_of_dvd (Nat.pos_of_ne_zero zero) ((hp.pow_eq_one_iff_dvd k).mp yes)
      omega
    have period : (ζ m ^ k) ^ (2*m) = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, hp.pow_eq_one, one_pow]
    have S : (∑ i ∈ Finset.range (2*m), (ζ m ^ k)^i) = 0 := by
      exact (mul_eq_zero.mp (by rw [geom_sum_mul, period, sub_self])).resolve_right (sub_ne_zero.mpr nontrivial)
    have realZero := congrArg Complex.reCLM S
    rw [map_sum, map_zero, Finset.sum_range] at realZero
    rw [ite_eq_right zero]
    simpa only [Complex.reCLM_apply, re_power positive] using realZero

private theorem folded_angle {m : ℕ} (positive : 0 < m) (p : SignedNode m) (k : ℕ) :
    Real.cos (k * angle m p.1.val) = Real.cos (k * angle m (rootsEquiv m positive p).val) := by
  change Real.cos (k * angle m p.1.val) =
    Real.cos (k * angle m (rootIndex m positive p).val)
  by_cases h : p.2.val = 0
  · simp [rootIndex,h]
  · have jbound := p.1.isLt
    have hsub : p.1.val ≤ 2*m := by omega
    have m0 : (m : ℝ) ≠ 0 := by exact_mod_cast positive.ne'
    have x : (k : ℝ) * angle m (2*m-p.1.val) =
        (k : ℝ) * (2*Real.pi) - (k : ℝ) * angle m p.1.val := by
      unfold angle
      rw [Nat.cast_sub hsub]
      push_cast
      field_simp
    rw [show (rootIndex m positive p).val = 2*m-p.1.val by simp [rootIndex,h],
      x, Real.cos_nat_mul_two_pi_sub]

private theorem seed_solve {m : ℕ} (positive : 0 < m) (k : Fin (m+1)) :
    (∑ j : Fin (m+1), (Chebyshev.T ℝ (k.val : ℤ)).eval (seedReal m j) * seedWeight m j) = target k := by
  have htop : k.val < 2*m := by have := k.isLt; omega
  have D : (2 * (m : ℝ)) ≠ 0 := by
    have : (0 : ℝ) < m := by exact_mod_cast positive
    positivity
  have F :
      (∑ p : SignedNode m, Real.cos (k.val * angle m p.1.val)) =
        ∑ i : Fin (2*m), Real.cos (k.val * angle m i.val) :=
    Fintype.sum_equiv (rootsEquiv m positive) _ _ (fun p => folded_angle positive p k.val)
  have collapse :
      (∑ p : SignedNode m, Real.cos (k.val * angle m p.1.val)) =
        ∑ j : Fin (m+1), Real.cos (k.val * angle m j.val) * (armCount m j : ℝ) := by
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro j _
    simp [Fintype.card_fin, mul_comm]
  simp only [seedReal, Chebyshev.T_real_cos, Int.cast_natCast, seedWeight, ← mul_div_assoc,
    ← Finset.sum_div, ← collapse, F, regular_cos_sum positive htop, target]
  by_cases h : k.val = 0 <;> simp [h, D]

def firstCoord {K : Type*} [Field K] {m : ℕ} (p : Fin (m+1) → K) (j : Fin (m+1)) : K :=
  if j.val = 0 then 1 else
    if j.val = m then -1 else (1-p j^2)/(1+p j^2)

def secondCoord {K : Type*} [Field K] {m : ℕ} (p : Fin (m+1) → K) (j : Fin (m+1)) : K :=
  if j.val = 0 ∨ j.val = m then 0 else (2*p j)/(1+p j^2)

private theorem first_cast {m : ℕ} (p : Fin (m+1) → ℚ) (j : Fin (m+1)) :
    ((firstCoord p j : ℚ) : ℝ) = firstCoord (fun k => (p k : ℝ)) j := by
  unfold firstCoord
  split_ifs <;> push_cast <;> rfl

private theorem second_cast {m : ℕ} (p : Fin (m+1) → ℚ) (j : Fin (m+1)) :
    ((secondCoord p j : ℚ) : ℝ) = secondCoord (fun k => (p k : ℝ)) j := by
  unfold secondCoord
  split_ifs <;> push_cast <;> rfl

theorem on_circle {m : ℕ} (p : Fin (m+1) → ℚ) (j : Fin (m+1)) :
    firstCoord p j ^ 2 + secondCoord p j ^ 2 = 1 := by
  unfold firstCoord secondCoord
  by_cases first : j.val=0
  · simp [first]
  by_cases last : j.val=m
  · simp [last]
  simp only [ite_eq_right first, ite_eq_right last, ite_eq_right (not_or.mpr ⟨first,last⟩)]
  have positive : (0 : ℚ) < 1+p j^2 := by positivity
  field_simp
  ring

theorem second_pos {m : ℕ} (p : Fin (m+1) → ℚ) (j : Fin (m+1))
    (interior : j.val ≠ 0 ∧ j.val ≠ m) (pos : 0 < p j) : 0 < secondCoord p j := by
  unfold secondCoord
  rw [ite_eq_right (not_or.mpr interior)]
  positivity

private noncomputable def seedParameter (m : ℕ) (j : Fin (m+1)) : ℝ :=
  Real.tan (angle m j.val / 2)

private theorem interior_angle {m : ℕ} (positive : 0 < m) {j : Fin (m+1)}
    (interior : j.val ≠ 0 ∧ j.val ≠ m) :
    angle m j.val ∈ Ioo 0 Real.pi := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast positive
  have j0 : (0 : ℝ) < j.val := by exact_mod_cast Nat.pos_of_ne_zero interior.1
  have jlt : (j.val : ℝ) < m := by
    exact_mod_cast lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) interior.2
  constructor
  · unfold angle
    positivity
  · rw [angle, div_lt_iff₀ m0, mul_comm Real.pi]
    exact mul_lt_mul_of_pos_right jlt Real.pi_pos

private theorem seed_coordinate {m : ℕ} (positive : 0 < m) :
    firstCoord (seedParameter m) = seedReal m := by
  have m0 : (m : ℝ) ≠ 0 := by exact_mod_cast positive.ne'
  funext j
  by_cases zero : j.val = 0
  · simp [firstCoord, seedReal, angle, zero]
  by_cases last : j.val = m
  · unfold firstCoord seedReal angle
    rw [ite_eq_right zero, ite_eq_left last, last, mul_comm, mul_div_cancel_right₀ _ m0, Real.cos_pi]
  have inside := interior_angle positive ⟨zero,last⟩
  have nonend : Real.cos (angle m j.val) ≠ -1 := by
    have less := Real.strictAntiOn_cos (angle_range positive j) ⟨Real.pi_pos.le, le_rfl⟩ inside.2
    rw [Real.cos_pi] at less
    exact ne_of_gt less
  unfold firstCoord seedReal seedParameter
  rw [ite_eq_right zero, ite_eq_right last]
  exact (Real.cos_eq_two_mul_tan_half_div_one_sub_tan_half_sq _ nonend).symm

private theorem first_continuous (m : ℕ) :
    Continuous (firstCoord : (Fin (m+1) → ℝ) → Fin (m+1) → ℝ) := by
  apply continuous_pi
  intro j
  unfold firstCoord
  split
  · exact continuous_const
  split
  · exact continuous_const
  · apply Continuous.div
    · fun_prop
    · fun_prop
    · intro p
      positivity

theorem rational_perturbation {m : ℕ} (positive : 0 < m) :
    ∃ q : Fin (m+1) → ℚ, Injective (firstCoord q) ∧
      (∀ j : Fin (m+1), 0 < weights (firstCoord q) j) ∧
      ∀ j : Fin (m+1), j.val ≠ 0 ∧ j.val ≠ m → 0 < q j := by
  let p := seedParameter m
  have coordinate : firstCoord p = seedReal m := seed_coordinate positive
  have distinct : Injective (firstCoord p) := coordinate ▸ seed_distinct positive
  have det : (evaluation (firstCoord p)).det ≠ 0 := evaluation_det_ne_zero distinct
  have distribution : weights (firstCoord p) = seedWeight m := by
    rw [coordinate]
    exact (weights_unique _ (evaluation_det_ne_zero (seed_distinct positive)) _
      (seed_solve positive)).symm
  have probability : ∀ᶠ t in 𝓝 p, ∀ j : Fin (m+1), 0 < weights (firstCoord t) j := by
    refine Filter.eventually_all.mpr fun j => ?_
    have wpos : 0 < weights (firstCoord p) j := by rw [distribution]; exact seed_positive positive j
    have cont : ContinuousAt (fun t : Fin (m+1) → ℝ => weights (firstCoord t) j) p :=
      (continuous_weights det j).comp (first_continuous m).continuousAt
    exact cont.eventually (Ioi_mem_nhds wpos)
  have separation : ∀ᶠ t in 𝓝 p, Injective (firstCoord t) := by
    have eventually_distinct : ∀ᶠ t in 𝓝 p, ∀ i j : Fin (m+1), i ≠ j →
        firstCoord t i ≠ firstCoord t j := by
      refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => ?_
      by_cases different : i = j
      · exact Filter.Eventually.of_forall fun _ h => (h different).elim
      have nzero : firstCoord p i - firstCoord p j ≠ 0 := sub_ne_zero.mpr (distinct.ne different)
      have hc : Continuous (fun t : Fin (m+1) → ℝ => firstCoord t i - firstCoord t j) :=
        ((continuous_apply i).comp (first_continuous m)).sub
          ((continuous_apply j).comp (first_continuous m))
      have neighborhood : ∀ᶠ t in 𝓝 p, firstCoord t i - firstCoord t j ≠ 0 :=
        hc.continuousAt.eventually (isOpen_ne.mem_nhds nzero)
      exact neighborhood.mono fun _ h _ => sub_ne_zero.mp h
    exact eventually_distinct.mono fun _ h i j hEq => by
      by_contra hNe
      exact (h i j hNe hEq)
  have upper : ∀ᶠ t in 𝓝 p, ∀ j : Fin (m+1), j.val ≠ 0 ∧ j.val ≠ m → 0 < t j := by
    refine Filter.eventually_all.mpr fun j => ?_
    by_cases inside : j.val ≠ 0 ∧ j.val ≠ m
    · have angles := interior_angle positive inside
      have h : 0 < p j := Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith [angles.1]) (by linarith [angles.2])
      exact ((continuous_apply j).continuousAt.eventually (Ioi_mem_nhds h)).mono fun _ ht _ => ht
    · exact Filter.Eventually.of_forall fun _ h => (inside h).elim
  let embed (q : Fin (m+1) → ℚ) : Fin (m+1) → ℝ := fun j => (q j : ℝ)
  have dense : DenseRange embed :=
    DenseRange.piMap (fun (_ : Fin (m+1)) => (Rat.denseRange_cast : DenseRange ((↑) : ℚ → ℝ)))
  have event := separation.and (probability.and upper)
  obtain ⟨_, h, q, rfl⟩ := (mem_closure_iff_nhds.mp (dense p)) _ event
  have good : Injective (firstCoord (embed q)) ∧ (∀ j, 0 < weights (firstCoord (embed q)) j) ∧
      ∀ j : Fin (m+1), j.val ≠ 0 ∧ j.val ≠ m → 0 < embed q j := h
  have cast_row : (fun j => ((firstCoord q j : ℚ) : ℝ)) = firstCoord (embed q) :=
    funext (first_cast q)
  refine ⟨q,?_,?_,?_⟩
  · intro i j equal
    apply good.1
    rw [← cast_row]
    exact congrArg ((↑) : ℚ → ℝ) equal
  · intro j
    have h := good.2.1 j
    rw [← cast_row, ← cast_weights] at h
    exact_mod_cast h
  · intro j cond
    have h := good.2.2 j cond
    change (0 : ℝ) < (q j : ℝ) at h
    exact_mod_cast h

end D5.S3.Geometry.UnitQuaternions.RationalPlanarHarmonics
