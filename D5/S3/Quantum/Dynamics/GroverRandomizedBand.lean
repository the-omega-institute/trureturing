/- GID: D5/S3/Quantum/Dynamics/GroverRandomizedBand
   generality: G
   mirror-B: D5/B/S3/Quantum/Dynamics/GroverRandomizedBand
   mirror-E: none(waiver:kernel-checked-proof)
   anchors: []
   utility: none
   digest: The unique minimax lottery for ordinary Grover on a symmetric angle band. -/

/-
proof_shape: minimax: content.
proof_shape: minimax_zero: bind-only, by the singleton lottery and the degree-one case of T.
escape_witness: the alternating Lagrange nodes give nonzero positive signed weights at 1/a.
Equality in their weighted bound fixes the entire polynomial. A finite dilation expansion
gives nonnegative weights in the ordinary odd Chebyshev basis.
admission_basis: escape-witness for Quantum Geometry Chapter 15.1 (#43971).
direct_frozen_dependencies: D5/S3/Quantum/Dynamics/GroverBandMinimax owns pointSuccess.
-/

import D5.S3.Quantum.Dynamics.GroverBandMinimax
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Lagrange

/-! # Random iteration counts on a symmetric Grover angle band -/

noncomputable section

namespace D5.S3.Quantum.Dynamics.GroverRandomizedBand

open Finset Polynomial Polynomial.Chebyshev Real Set
open scoped Polynomial

/-- The Lagrange weight for evaluating at an exterior point. -/
private def exteriorWeight (d : ℕ) (z : ℝ) (i : ℕ) : ℝ :=
  (Lagrange.basis (Finset.range (d + 1)) (node d) i).eval z

private theorem exteriorWeight_sign {d i : ℕ} (hi : i ≤ d) {z : ℝ} (hz : 1 < z) :
    0 < (-1) ^ i * exteriorWeight d z i := by
  simp only [exteriorWeight, Lagrange.basis, eval_prod, Lagrange.basisDivisor,
    eval_mul, eval_C, eval_sub, eval_X, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  rw [← mul_assoc]
  apply mul_pos _ (Finset.prod_pos fun j _ => sub_pos.mpr ((cos_le_one _).trans_lt hz))
  have h := inv_pos.mpr (zero_lt_prod_node_sub_node hi)
  rwa [mul_inv, ← inv_pow, inv_neg_one] at h

private theorem sumNodes_exteriorWeight {d : ℕ} {P : ℝ[X]} (hP : P.degree ≤ d) (z : ℝ) :
    sumNodes d (exteriorWeight d z) P = P.eval z := by
  let s := Finset.range (d + 1)
  have hdeg : P.degree < s.card := by
    simpa [s] using hP.trans_lt (show (d : WithBot ℕ) < (↑(d + 1) : WithBot ℕ) by exact_mod_cast Nat.lt_succ_self d)
  have heq := congrArg (eval z) (Lagrange.eq_interpolate (strictAntiOn_node d).injOn hdeg)
  simpa [sumNodes, exteriorWeight, Lagrange.interpolate_apply, eval_finsetSum,
    Nat.range_succ_eq_Iic, s] using heq.symm

private theorem exterior_bound {d : ℕ} {P : ℝ[X]} {z : ℝ} (hz : 1 < z)
    (hP : P.degree ≤ d) (hb : ∀ x ∈ Set.Icc (-1) 1, |P.eval x| ≤ 1) :
    P.eval z ≤ (T ℝ d).eval z ∧ (P.eval z = (T ℝ d).eval z ↔ P = T ℝ d) := by
  have hc : ∀ i ≤ d, 0 < (-1) ^ i * exteriorWeight d z i :=
    fun _ hi => exteriorWeight_sign hi hz
  have ht : (T ℝ d).degree ≤ d := by simp
  constructor
  · simpa only [sumNodes_exteriorWeight hP, sumNodes_exteriorWeight ht] using
      sumNodes_le_sumNodes_T (fun i hi => (hc i hi).le) hb
  · simpa only [sumNodes_exteriorWeight hP, sumNodes_exteriorWeight ht] using
      sumNodes_eq_sumNodes_T_iff hc hP hb

private theorem chebyshevLeadingUnit (i : ℕ) :
    IsUnit ((chebyshevTSequence ℝ) i).leadingCoeff := by
  change IsUnit (T ℝ (i : ℤ)).leadingCoeff
  rw [leadingCoeff_T]
  exact isUnit_iff_ne_zero.mpr (by positivity)

private def chebyshevBasis : Module.Basis ℕ ℝ ℝ[X] :=
  (chebyshevTSequence ℝ).basis chebyshevLeadingUnit

@[simp] private theorem chebyshevBasis_apply (i : ℕ) :
    chebyshevBasis i = T ℝ (i : ℤ) := by
  rw [chebyshevBasis, Polynomial.Sequence.basis_eq_self]
  rfl

private def HasNonnegativeCoefficients (P : ℝ[X]) : Prop :=
  ∀ i, 0 ≤ chebyshevBasis.repr P i

private theorem nonnegative_T (n : ℕ) : HasNonnegativeCoefficients (T ℝ (n : ℤ)) := by
  intro i
  rw [← chebyshevBasis_apply, Module.Basis.repr_self, Finsupp.single_apply]
  split <;> positivity

private theorem nonnegative_sum {ι : Type*} {s : Finset ι} {P : ι → ℝ[X]}
    (hP : ∀ i ∈ s, HasNonnegativeCoefficients (P i)) :
    HasNonnegativeCoefficients (∑ i ∈ s, P i) := by
  intro j
  simp only [map_sum, Finsupp.finsetSum_apply]
  exact Finset.sum_nonneg fun i hi => hP i hi j

private theorem nonnegative_smul {c : ℝ} (hc : 0 ≤ c) {P : ℝ[X]}
    (hP : HasNonnegativeCoefficients P) : HasNonnegativeCoefficients (c • P) := by
  intro j
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
  exact mul_nonneg hc (hP j)

private theorem nonnegative_iterate_derivative (n k : ℕ) :
    HasNonnegativeCoefficients (derivative^[k] (T ℝ (n : ℤ))) := by
  obtain ⟨l, _, hl⟩ := (Finsupp.mem_span_image_iff_linearCombination ℕ).mp
    (T_iterate_derivative_mem_span_T (R := ℝ) n k)
  rw [← hl, Finsupp.linearCombination_apply]
  apply nonnegative_sum
  intro i _
  change HasNonnegativeCoefficients ((l i : ℕ) • T ℝ (i : ℤ))
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  exact nonnegative_smul (Nat.cast_nonneg _) (nonnegative_T i)

private theorem nonnegative_X_mul_T (n : ℕ) :
    HasNonnegativeCoefficients (X * T ℝ (n : ℤ)) := by
  cases n with
  | zero => simpa [← T_one] using nonnegative_T 1
  | succ n =>
    have h := T_mul_T ℝ 1 (n + 1 : ℤ)
    rw [T_one, show (1 : ℤ) + (n + 1) = ((n + 2 : ℕ) : ℤ) by push_cast; ring,
      show (1 : ℤ) - (n + 1) = -(n : ℤ) by ring, T_neg] at h
    have he : X * T ℝ ((n + 1 : ℕ) : ℤ) =
        (2⁻¹ : ℝ) • (T ℝ ((n + 2 : ℕ) : ℤ) + T ℝ (n : ℤ)) := by
      have h' := congrArg (fun P : ℝ[X] => (2⁻¹ : ℝ) • P) h
      rw [← h', ← smul_mul_assoc, ← smul_mul_assoc]
      have ht : (2⁻¹ : ℝ) • (2 : ℝ[X]) = 1 := by
        rw [Algebra.smul_def]
        change Polynomial.C (2⁻¹ : ℝ) * Polynomial.C 2 = 1
        rw [← map_mul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), map_one]
      simp [ht]
    rw [he]
    apply nonnegative_smul (by norm_num)
    intro i
    rw [map_add, Finsupp.add_apply]
    exact add_nonneg (nonnegative_T (n + 2) i) (nonnegative_T n i)

private theorem nonnegative_X_mul {P : ℝ[X]} (hP : HasNonnegativeCoefficients P) :
    HasNonnegativeCoefficients (X * P) := by
  nth_rw 1 [← chebyshevBasis.linearCombination_repr (x := P)]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.mul_sum]
  apply nonnegative_sum
  intro i _
  rw [mul_smul_comm, chebyshevBasis_apply]
  exact nonnegative_smul (hP i) (nonnegative_X_mul_T i)

private theorem nonnegative_X_pow_mul {P : ℝ[X]} (hP : HasNonnegativeCoefficients P) (k : ℕ) :
    HasNonnegativeCoefficients (X ^ k * P) := by
  induction k with
  | zero => simpa using hP
  | succ k ih => simpa only [pow_succ', mul_assoc] using nonnegative_X_mul ih

private theorem dilation_eq_taylor (P : ℝ[X]) (t : ℝ) :
    P.comp (C (1 + t) * X) =
      ∑ r ∈ Finset.range (P.natDegree + 1),
        (t ^ r / (r.factorial : ℝ)) • (X ^ r * (derivative^[r] P)) := by
  apply Polynomial.funext
  intro x
  simp only [eval_comp, eval_C, eval_X, eval_finsetSum, eval_smul, eval_mul,
    eval_pow, smul_eq_mul]
  rw [show (1 + t) * x = t * x + x by ring, ← taylor_eval x P (t * x)]
  rw [eval_eq_sum_range' (show (P.taylor x).natDegree < P.natDegree + 1 by
    rw [natDegree_taylor]; omega)]
  apply Finset.sum_congr rfl
  intro r _
  rw [taylor_coeff, ← factorial_smul_hasseDeriv, LinearMap.smul_apply, eval_smul]
  have hf : (r.factorial : ℝ) ≠ 0 := by positivity
  rw [nsmul_eq_mul, mul_pow]
  field_simp

private theorem nonnegative_dilation (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    HasNonnegativeCoefficients ((T ℝ (n : ℤ)).comp (C (1 + t) * X)) := by
  rw [dilation_eq_taylor]
  exact nonnegative_sum fun r _ =>
    nonnegative_smul (by positivity) (nonnegative_X_pow_mul (nonnegative_iterate_derivative n r) r)

private theorem repr_zero_of_natDegree_lt {P : ℝ[X]} {i : ℕ} (hi : P.natDegree < i) :
    chebyshevBasis.repr P i = 0 := by
  have hP : P ∈ Submodule.span ℝ ((chebyshevTSequence ℝ) '' Set.Iic P.natDegree) := by
    rw [Polynomial.Sequence.span_degreeLE (chebyshevTSequence ℝ)
      (fun j _ => chebyshevLeadingUnit j)]
    exact Polynomial.mem_degreeLE.mpr P.degree_le_natDegree
  obtain ⟨l, hsupport, hl⟩ := (Finsupp.mem_span_image_iff_linearCombination ℝ).mp hP
  have hl' : Finsupp.linearCombination ℝ chebyshevBasis l = P := by
    have hb : (chebyshevBasis : ℕ → ℝ[X]) = chebyshevTSequence ℝ :=
      _root_.funext fun j => chebyshevBasis_apply j
    rw [hb, hl]
  rw [← hl', Module.Basis.repr_linearCombination]
  exact (Finsupp.mem_supported' ℝ l).mp hsupport i (by simpa using hi)

private theorem sum_chebyshev_repr {P : ℝ[X]} {s : Finset ℕ}
    (hs : ∀ i, i ∉ s → chebyshevBasis.repr P i = 0) :
    (∑ i ∈ s, chebyshevBasis.repr P i • T ℝ (i : ℤ)) = P := by
  have hrepr : Finsupp.onFinset s (chebyshevBasis.repr P) (fun i => by
      contrapose!; exact hs i) = chebyshevBasis.repr P := by
    ext i
    simp only [Finsupp.onFinset_apply]
  conv_rhs => rw [← chebyshevBasis.linearCombination_repr (x := P), ← hrepr,
    Finsupp.linearCombination_onFinset]
  simp only [chebyshevBasis_apply]

private theorem repr_even_eq_zero {P : ℝ[X]} (hn : HasNonnegativeCoefficients P)
    (hodd : P.eval (-1) = -P.eval 1) {i : ℕ} (hi : Even i) :
    chebyshevBasis.repr P i = 0 := by
  by_cases hdeg : P.natDegree < i
  · exact repr_zero_of_natDegree_lt hdeg
  let s := Finset.range (P.natDegree + 1)
  have hm : i ∈ s := Finset.mem_range_succ_iff.mpr (le_of_not_gt hdeg)
  have hs := sum_chebyshev_repr (P := P) (s := s) fun j hj =>
    repr_zero_of_natDegree_lt (by simpa [s, Nat.lt_succ_iff] using hj)
  have hsum : ∑ j ∈ s, chebyshevBasis.repr P j * (1 + (-1 : ℝ) ^ j) = 0 := by
    have hp : P.eval 1 + P.eval (-1) = 0 := by linarith
    rw [← hs] at hp
    simp only [eval_finsetSum, eval_smul, T_eval_neg, T_eval_one,
      Int.cast_negOnePow_natCast, smul_eq_mul, mul_one, ← Finset.sum_add_distrib] at hp
    rw [← hp]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have terms : ∀ j ∈ s, 0 ≤ chebyshevBasis.repr P j * (1 + (-1 : ℝ) ^ j) := by
    intro j _
    refine mul_nonneg (hn j) ?_
    rcases Nat.even_or_odd j with he | ho
    · rw [he.neg_one_pow]
      norm_num
    · rw [ho.neg_one_pow]
      norm_num
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg terms).mp hsum i hm
  rw [hi.neg_one_pow] at hterm
  linarith

private def oddIndex {N : ℕ} (i : Fin (N + 1)) : ℕ := 2 * i.val + 1

private theorem oddIndex_injective (N : ℕ) : Function.Injective (@oddIndex N) := by
  intro i j hij
  apply Fin.ext
  dsimp [oddIndex] at hij
  omega

/-- Chebyshev polynomial of the randomized ordinary iteration count. -/
def lotteryPolynomial {N : ℕ} (w : Fin (N + 1) → ℝ) : ℝ[X] :=
  ∑ i, w i • T ℝ (oddIndex i : ℤ)

private theorem lotteryPolynomial_repr {N : ℕ} (w : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    chebyshevBasis.repr (lotteryPolynomial w) (oddIndex i) = w i := by
  simp only [lotteryPolynomial, map_sum, Finsupp.finsetSum_apply, map_smul,
    Finsupp.smul_apply, ← chebyshevBasis_apply, Module.Basis.repr_self,
    Finsupp.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [(oddIndex_injective N).ne hj]
  · simp

private theorem lotteryPolynomial_injective (N : ℕ) :
    Function.Injective (@lotteryPolynomial N) := by
  intro w u h
  funext i
  simpa only [lotteryPolynomial_repr] using
    congrArg (fun P => chebyshevBasis.repr P (oddIndex i)) h

private theorem lotteryPolynomial_neg {N : ℕ} (w : Fin (N + 1) → ℝ) (x : ℝ) :
    (lotteryPolynomial w).eval (-x) = -(lotteryPolynomial w).eval x := by
  simp only [lotteryPolynomial, eval_finsetSum, eval_smul, T_eval_neg,
    Int.cast_negOnePow_natCast, smul_eq_mul]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hi : Odd (oddIndex i) := ⟨i.val, by unfold oddIndex; omega⟩
  rw [hi.neg_one_pow]
  ring

private theorem lotteryPolynomial_natDegree {N : ℕ} (w : Fin (N + 1) → ℝ) :
    (lotteryPolynomial w).natDegree ≤ 2 * N + 1 := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  refine (natDegree_smul_le _ _).trans ?_
  rw [natDegree_T, Int.natAbs_natCast]
  unfold oddIndex
  omega

private def dilated (d : ℕ) (a : ℝ) : ℝ[X] :=
  (T ℝ (d : ℤ)).comp (Polynomial.C a⁻¹ * X)

/-- The optimal weights are the odd Chebyshev coefficients after exterior normalization. -/
def optimalWeights (N : ℕ) (a : ℝ) (i : Fin (N + 1)) : ℝ :=
  chebyshevBasis.repr (dilated (2 * N + 1) a) (oddIndex i) /
    (T ℝ ((2 * N + 1 : ℕ) : ℤ)).eval a⁻¹

private theorem dilated_repr (N : ℕ) {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    lotteryPolynomial
      (fun (i : Fin (N + 1)) => chebyshevBasis.repr (dilated (2 * N + 1) a) (oddIndex i)) =
      dilated (2 * N + 1) a := by
  let P := dilated (2 * N + 1) a
  have hd : P.natDegree ≤ 2 * N + 1 := by
    dsimp only [P, dilated]
    refine natDegree_comp_le.trans ?_
    rw [natDegree_C_mul_X _ (inv_ne_zero ha.ne'), natDegree_T, Int.natAbs_natCast, mul_one]
  have hnn : HasNonnegativeCoefficients P := by
    have hinv : 1 ≤ a⁻¹ := (one_le_inv₀ ha).2 ha1.le
    simpa [P, dilated, show 1 + (a⁻¹ - 1) = a⁻¹ by ring] using
      nonnegative_dilation (2 * N + 1) (t := a⁻¹ - 1) (sub_nonneg.mpr hinv)
  have ho : P.eval (-1) = -P.eval 1 := by
    simp [P, dilated, eval_comp, T_eval_neg]
  unfold lotteryPolynomial
  let f (j : ℕ) := chebyshevBasis.repr P j • T ℝ (j : ℤ)
  change ∑ i ∈ (Finset.univ : Finset (Fin (N + 1))), f (oddIndex i) = P
  rw [← Finset.sum_image (f := f) (fun _ _ _ _ h => oddIndex_injective N h)]
  refine sum_chebyshev_repr fun j hj => ?_
  by_cases he : Even j
  · exact repr_even_eq_zero hnn ho he
  · apply repr_zero_of_natDegree_lt
    have hg : 2 * N + 1 < j := by
      by_contra! h
      obtain ⟨k, hk⟩ := (Nat.even_or_odd j).resolve_left he
      have hb : k < N + 1 := by omega
      exact hj (Finset.mem_image.mpr ⟨⟨k, hb⟩, Finset.mem_univ _, by
        dsimp [oddIndex]; omega⟩)
    exact hd.trans_lt hg

/-- A probability distribution over zero through N ordinary iterations. -/
def IsLottery {N : ℕ} (w : Fin (N + 1) → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1

/-- Success averaged over the iteration count, which is chosen before the run. -/
def success {N : ℕ} (w : Fin (N + 1) → ℝ) (θ : ℝ) : ℝ :=
  ∑ i, w i * GroverBandMinimax.pointSuccess (oddIndex i) θ

private theorem lotteryPolynomial_eval_one {N : ℕ} (w : Fin (N + 1) → ℝ) :
    (lotteryPolynomial w).eval 1 = ∑ i, w i := by
  simp [lotteryPolynomial, eval_finsetSum, eval_smul]

private theorem success_eq {N : ℕ} {w : Fin (N + 1) → ℝ} (hw : IsLottery w) (θ : ℝ) :
    success w θ = (1 - (lotteryPolynomial w).eval (Real.cos (2 * θ))) / 2 := by
  simp only [success, lotteryPolynomial, eval_finsetSum, eval_smul, smul_eq_mul,
    GroverBandMinimax.pointSuccess, T_real_cos]
  rw [← hw.2, ← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  rw [show (oddIndex i : ℝ) * (2 * θ) = 2 * ((oddIndex i : ℝ) * θ) by ring,
    Real.cos_two_mul]
  rw [show Real.cos ((oddIndex i : ℝ) * θ) ^ 2 =
    1 - Real.sin ((oddIndex i : ℝ) * θ) ^ 2 by linarith [Real.sin_sq_add_cos_sq ((oddIndex i : ℝ) * θ)]]
  ring

private theorem halfWidth_pos {h : ℝ} (hh : 0 < h) (hh' : h < π / 4) :
    0 < Real.sin (2 * h) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])

private theorem halfWidth_lt_one {h : ℝ} (hh : 0 < h) (hh' : h < π / 4) :
    Real.sin (2 * h) < 1 := by
  rw [← Real.sin_pi_div_two]
  exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) le_rfl (by linarith)

private theorem angle_to_interval {h θ : ℝ} (hh : h < π / 4)
    (hθ : θ ∈ Set.Icc (π / 4 - h) (π / 4 + h)) :
    Real.cos (2 * θ) ∈ Set.Icc (-Real.sin (2 * h)) (Real.sin (2 * h)) := by
  have hz : -(2 * h) ≤ π / 2 - 2 * θ ∧ π / 2 - 2 * θ ≤ 2 * h :=
    ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  have hleft : -(2 * h) ∈ Set.Icc (-(π / 2)) (π / 2) :=
    ⟨by linarith, by linarith [hθ.1, hθ.2, Real.pi_pos]⟩
  have hright : 2 * h ∈ Set.Icc (-(π / 2)) (π / 2) :=
    ⟨by linarith [hθ.1, hθ.2, Real.pi_pos], by linarith⟩
  have hmid : π / 2 - 2 * θ ∈ Set.Icc (-(π / 2)) (π / 2) :=
    ⟨hleft.1.trans hz.1, hz.2.trans hright.2⟩
  rw [← Real.sin_pi_div_two_sub]
  exact ⟨by simpa only [Real.sin_neg] using Real.monotoneOn_sin hleft hmid hz.1,
    Real.monotoneOn_sin hmid hright hz.2⟩

private theorem interval_to_angle {h x : ℝ} (hh : 0 < h) (hh' : h < π / 4)
    (hx : x ∈ Set.Icc (-Real.sin (2 * h)) (Real.sin (2 * h))) :
    ∃ θ ∈ Set.Icc (π / 4 - h) (π / 4 + h), Real.cos (2 * θ) = x := by
  have hsin : Real.arcsin (Real.sin (2 * h)) = 2 * h :=
    Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith)
  have hlow := Real.arcsin_le_arcsin hx.1
  have hhigh := Real.arcsin_le_arcsin hx.2
  rw [Real.arcsin_neg, hsin] at hlow
  rw [hsin] at hhigh
  refine ⟨π / 4 - Real.arcsin x / 2, ⟨by linarith, by linarith⟩, ?_⟩
  rw [← Real.sin_pi_div_two_sub, show π / 2 - 2 * (π / 4 - Real.arcsin x / 2) =
    Real.arcsin x by ring]
  exact Real.sin_arcsin (by linarith [hx.1, Real.sin_le_one (2 * h)])
    (hx.2.trans (Real.sin_le_one _))

private theorem chebyshev_abs_le_one (d : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1) 1) :
    |(T ℝ (d : ℤ)).eval x| ≤ 1 := by
  rw [← Real.cos_arccos hx.1 hx.2, T_real_cos]
  exact Real.abs_cos_le_one _

private theorem chebyshev_eval_inv_pos (d : ℕ) {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    0 < (T ℝ (d : ℤ)).eval a⁻¹ := by
  have hz : 1 < a⁻¹ := (one_lt_inv₀ ha).2 ha'
  have e := (exterior_bound (d := d) (P := 1) hz (by simp) (by simp)).1
  exact zero_lt_one.trans_le (by simpa using e)

private theorem dilated_at_one (d : ℕ) (a : ℝ) :
    (dilated d a).eval 1 = (T ℝ (d : ℤ)).eval a⁻¹ := by
  simp [dilated, eval_comp]

private theorem optimalPolynomial (N : ℕ) {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    lotteryPolynomial (optimalWeights N a) =
      ((T ℝ ((2 * N + 1 : ℕ) : ℤ)).eval a⁻¹)⁻¹ • dilated (2 * N + 1) a := by
  rw [← dilated_repr N ha ha']
  unfold lotteryPolynomial
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← smul_assoc]
  congr 1
  simp [optimalWeights, div_eq_mul_inv, mul_comm]

private theorem optimal_isLottery (N : ℕ) {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    IsLottery (optimalWeights N a) := by
  have hd := chebyshev_eval_inv_pos (2 * N + 1) ha ha'
  have hn : HasNonnegativeCoefficients (dilated (2 * N + 1) a) := by
    simpa [dilated, show 1 + (a⁻¹ - 1) = a⁻¹ by ring] using
      nonnegative_dilation (2 * N + 1) (t := a⁻¹ - 1)
        (sub_nonneg.mpr ((one_le_inv₀ ha).2 ha'.le))
  refine ⟨fun i => div_nonneg (hn _) hd.le, ?_⟩
  rw [← lotteryPolynomial_eval_one, optimalPolynomial N ha ha', eval_smul, dilated_at_one,
    smul_eq_mul, inv_mul_cancel₀ hd.ne']

/-- The largest success probability guaranteed uniformly on the symmetric band. -/
def guarantee (N : ℕ) (h : ℝ) : ℝ :=
  (1 - ((T ℝ ((2 * N + 1 : ℕ) : ℤ)).eval (Real.sin (2 * h))⁻¹)⁻¹) / 2

private theorem optimal_attains (N : ℕ) {h : ℝ} (hh : 0 < h) (hh' : h < π / 4) :
    (∀ θ ∈ Set.Icc (π / 4 - h) (π / 4 + h),
      guarantee N h ≤ success (optimalWeights N (Real.sin (2 * h))) θ) ∧
    (∃ θ ∈ Set.Icc (π / 4 - h) (π / 4 + h),
      success (optimalWeights N (Real.sin (2 * h))) θ = guarantee N h) := by
  let a := Real.sin (2 * h)
  let d := 2 * N + 1
  let D := (T ℝ (d : ℤ)).eval a⁻¹
  have ha : 0 < a := halfWidth_pos hh hh'
  have ha' : a < 1 := halfWidth_lt_one hh hh'
  have hD : 0 < D := chebyshev_eval_inv_pos d ha ha'
  have hexp (θ : ℝ) : success (optimalWeights N a) θ =
      (1 - D⁻¹ * (T ℝ (d : ℤ)).eval (a⁻¹ * Real.cos (2 * θ))) / 2 := by
    rw [success_eq (optimal_isLottery N ha ha'), optimalPolynomial N ha ha']
    simp [D, d, dilated, eval_comp, eval_smul]
  change (∀ θ ∈ Set.Icc (π / 4 - h) (π / 4 + h),
      (1 - D⁻¹) / 2 ≤ success (optimalWeights N a) θ) ∧ _
  constructor
  · intro θ hθ
    have hx := angle_to_interval hh' hθ
    have hs : a⁻¹ * Real.cos (2 * θ) ∈ Set.Icc (-1) 1 := by
      constructor
      · calc
          -1 = a⁻¹ * -a := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left hx.1 (inv_nonneg.mpr ha.le)
      · calc
          _ ≤ a⁻¹ * a := mul_le_mul_of_nonneg_left hx.2 (inv_nonneg.mpr ha.le)
          _ = 1 := inv_mul_cancel₀ ha.ne'
    have hb := (abs_le.mp (chebyshev_abs_le_one d hs)).2
    rw [hexp]
    linarith [mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hD.le)]
  · obtain ⟨θ, hθ, hcos⟩ := interval_to_angle hh hh' (x := a) ⟨by linarith, le_rfl⟩
    refine ⟨θ, hθ, ?_⟩
    rw [hexp, hcos, inv_mul_cancel₀ ha.ne', T_eval_one, mul_one]
    rfl

private theorem eq_optimal_of_guarantee (N : ℕ) {h : ℝ} (hh : 0 < h) (hh' : h < π / 4)
    {w : Fin (N + 1) → ℝ} (hw : IsLottery w)
    (hwg : ∀ θ ∈ Set.Icc (π / 4 - h) (π / 4 + h), guarantee N h ≤ success w θ) :
    w = optimalWeights N (Real.sin (2 * h)) := by
  let a := Real.sin (2 * h)
  let d := 2 * N + 1
  let D := (T ℝ (d : ℤ)).eval a⁻¹
  let q := lotteryPolynomial w
  let P := D • q.comp (Polynomial.C a * X)
  have ha : 0 < a := halfWidth_pos hh hh'
  have ha' : a < 1 := halfWidth_lt_one hh hh'
  have hD : 0 < D := chebyshev_eval_inv_pos d ha ha'
  have hbound {x : ℝ} (hx : x ∈ Set.Icc (-a) a) : q.eval x ≤ D⁻¹ := by
    obtain ⟨θ, hθ, hcos⟩ := interval_to_angle hh hh' hx
    have ht := hwg θ hθ
    rw [success_eq hw, hcos] at ht
    change (1 - D⁻¹) / 2 ≤ (1 - q.eval x) / 2 at ht
    linarith
  have habs {x : ℝ} (hx : x ∈ Set.Icc (-a) a) : |q.eval x| ≤ D⁻¹ := by
    have hnx : -x ∈ Set.Icc (-a) a := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hn := hbound hnx
    rw [show q.eval (-x) = -q.eval x from lotteryPolynomial_neg w x] at hn
    exact abs_le.mpr ⟨by linarith, hbound hx⟩
  have hP : P.degree ≤ d := by
    apply degree_le_of_natDegree_le
    exact (natDegree_smul_le D _).trans (natDegree_comp_le.trans (by
      rw [natDegree_C_mul_X _ ha.ne', mul_one]
      exact lotteryPolynomial_natDegree w))
  have hPeval (y : ℝ) : P.eval y = D * q.eval (a * y) := by
    simp [P, eval_comp, eval_smul]
  have hPb (y : ℝ) (hy : y ∈ Set.Icc (-1) 1) : |P.eval y| ≤ 1 := by
    have haxy : a * y ∈ Set.Icc (-a) a := by
      constructor
      · simpa using mul_le_mul_of_nonneg_left hy.1 ha.le
      · simpa using mul_le_mul_of_nonneg_left hy.2 ha.le
    rw [hPeval, abs_mul, abs_of_pos hD]
    calc
      _ ≤ D * D⁻¹ := mul_le_mul_of_nonneg_left (habs haxy) hD.le
      _ = 1 := mul_inv_cancel₀ hD.ne'
  have hPext : P.eval a⁻¹ = D := by
    rw [hPeval, mul_inv_cancel₀ ha.ne', lotteryPolynomial_eval_one, hw.2, mul_one]
  have hPT : P = T ℝ (d : ℤ) :=
    (exterior_bound ((one_lt_inv₀ ha).2 ha') hP hPb).2.mp hPext
  apply lotteryPolynomial_injective N
  rw [optimalPolynomial N ha ha']
  apply Polynomial.funext
  intro x
  have he := congrArg (eval (a⁻¹ * x)) hPT
  rw [hPeval, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul] at he
  change q.eval x = (D⁻¹ • dilated d a).eval x
  rw [eval_smul, smul_eq_mul, dilated, eval_comp, eval_mul, eval_C, eval_X, ← he,
    ← mul_assoc, inv_mul_cancel₀ hD.ne', one_mul]

/-- The optimal lottery attains its uniform guarantee, and only it attains that guarantee. -/
theorem minimax (N : ℕ) {h : ℝ} (hh : 0 < h) (hh' : h < π / 4) :
    let w := optimalWeights N (Real.sin (2 * h))
    let band := Set.Icc (π / 4 - h) (π / 4 + h)
    IsLottery w ∧
    (∀ θ ∈ band, guarantee N h ≤ success w θ) ∧
    (∃ θ ∈ band, success w θ = guarantee N h) ∧
    (∀ u, IsLottery u →
      ((∀ θ ∈ band, guarantee N h ≤ success u θ) ↔ u = w)) := by
  obtain ⟨hbound, hatt⟩ := optimal_attains N hh hh'
  exact ⟨optimal_isLottery N (halfWidth_pos hh hh') (halfWidth_lt_one hh hh'),
    hbound, hatt, fun u hu => ⟨eq_optimal_of_guarantee N hh hh' hu,
      fun he => he.symm ▸ hbound⟩⟩

/-- With zero allowed iterations the lottery is deterministic and the guarantee is the endpoint value. -/
theorem minimax_zero {h : ℝ} (hh : 0 < h) (hh' : h < π / 4) :
    optimalWeights 0 (Real.sin (2 * h)) 0 = 1 ∧
      guarantee 0 h = (1 - Real.sin (2 * h)) / 2 := by
  constructor
  · simpa [IsLottery] using (minimax 0 hh hh').1.2
  · simp [guarantee]

end D5.S3.Quantum.Dynamics.GroverRandomizedBand
