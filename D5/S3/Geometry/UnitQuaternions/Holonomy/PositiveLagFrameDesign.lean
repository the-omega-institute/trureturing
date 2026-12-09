/- GID: D5/S3/Geometry/UnitQuaternions/Holonomy/PositiveLagFrameDesign
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/Holonomy/PositiveLagFrameDesign
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Triangular positive-lag sampling uniquely minimizes worst-case clock conditioning. -/

import D5.S3.Zeros.Repulsion.FejerNearCollisionBound
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Polynomial
open scoped BigOperators ENNReal

namespace D5.S3.Geometry.UnitQuaternions.Holonomy.PositiveLagFrameDesign

noncomputable def polynomial (n : ℕ) (weight : ℕ → ℝ) (θ : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, weight k * Real.cos ((k + 1 : ℕ) * θ)

noncomputable def minimumGain (x : ℝ) : ℝ :=
  min |(1 + x) / 2| (min |(2 + x) / 3| |(1 + 2*x) / 3|)

noncomputable def condition (x : ℝ) : WithTop ℝ :=
  if minimumGain x = 0 then ⊤ else ((minimumGain x)⁻¹ : ℝ)

theorem minimumGain_formula {x : ℝ} (lo : -(1/2 : ℝ) ≤ x) (hi : x ≤ 1) :
    minimumGain x = (1 + 2*x)/3 := by
  have a : 0 ≤ (1+x)/2 := by linarith
  have b : 0 ≤ (2+x)/3 := by linarith
  have c : 0 ≤ (1+2*x)/3 := by linarith
  unfold minimumGain
  rw [abs_of_nonneg a, abs_of_nonneg b, abs_of_nonneg c,
    min_eq_right (show (1+2*x)/3 ≤ (2+x)/3 by linarith),
    min_eq_right (show (1+2*x)/3 ≤ (1+x)/2 by linarith)]

theorem condition_eq {x : ℝ} (lo : -(1/2 : ℝ) < x) (hi : x ≤ 1) :
    condition x = (((1+2*x)/3)⁻¹ : ℝ) := by
  unfold condition
  have good : 0 < (1+2*x)/3 := by linarith
  rw [minimumGain_formula lo.le hi, ite_eq_right good.ne']

theorem singular_gain : condition (-(1/2 : ℝ)) = ⊤ := by
  unfold condition
  rw [minimumGain_formula le_rfl (by norm_num)]
  norm_num

private theorem poly_continuous (n : ℕ) (weight : ℕ → ℝ) : Continuous (polynomial n weight) := by
  unfold polynomial
  exact continuous_finsetSum _ (fun k _ => continuous_const.mul
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)))

private theorem poly_unit (n : ℕ) (weight : ℕ → ℝ)
    (pos : ∀ k ∈ Finset.range n, 0 ≤ weight k)
    (mass : ∑ k ∈ Finset.range n, weight k = 1) (θ : ℝ) :
    polynomial n weight θ ≤ 1 := by
  unfold polynomial
  rw [← mass]
  exact Finset.sum_le_sum fun k hk => by
    simpa using mul_le_mul_of_nonneg_left (Real.cos_le_one ((k+1 : ℕ)*θ)) (pos k hk)

/-- A uniform condition bound on two-point laws is equivalent to the scalar
trigonometric lower bound at every phase. -/
theorem uniform_condition_iff (n : ℕ) (hn : 3 ≤ n) (weight : ℕ → ℝ)
    (pos : ∀ k ∈ Finset.range n, 0 ≤ weight k)
    (mass : ∑ k ∈ Finset.range n, weight k = 1) :
    (∀ θ : ℝ, condition (polynomial n weight θ) ≤ ((3*n/(n-2) : ℝ) : WithTop ℝ)) ↔
      ∀ θ : ℝ, -(1/(n : ℝ)) ≤ polynomial n weight θ := by
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have npos : (0 : ℝ) < n := by linarith
  have edge : -(1/2 : ℝ) < -(1/(n : ℝ)) := by
    apply neg_lt_neg
    exact (div_lt_div_iff₀ npos (by norm_num)).2 (by linarith)
  have edge_inv : (((1+2*(-(1/(n : ℝ))))/3)⁻¹ : ℝ) = 3*n/(n-2) := by
    have h : (n : ℝ)-2 ≠ 0 := by linarith
    have hn2 : (0 : ℝ) < n - 2 := by linarith
    rw [show 1+2*(-(1/(n : ℝ))) = ((n : ℝ)-2)/n by field_simp ; ring]
    field_simp [npos.ne', hn2.ne']
  have base : polynomial n weight 0 = 1 := by simp [polynomial, mass]
  constructor
  · intro bound θ
    by_contra! low
    let γ : ℝ := max (-(1/2 : ℝ)) (polynomial n weight θ)
    let x := (γ - 1/(n : ℝ))/2
    have gammaLow : γ < -(1/(n : ℝ)) := max_lt edge low
    have lx : γ < x := by dsimp [x]; linarith
    have xr : x < -(1/(n : ℝ)) := by dsimp [x]; linarith
    have xa : -(1/2 : ℝ) < x := (le_max_left _ _).trans_lt lx
    have xb : x ≤ 1 := by linarith [div_pos zero_lt_one npos]
    have at_one : polynomial n weight (1*θ) ≤ x := by
      simpa using ((le_max_right (-(1/2 : ℝ)) (polynomial n weight θ)).trans lx.le)
    have at_zero : x ≤ polynomial n weight (0*θ) := by simpa [base] using xb
    have mapped := intermediate_value_Icc' (show (0 : ℝ) ≤ 1 by norm_num)
      ((poly_continuous n weight).comp (continuous_id.mul continuous_const)).continuousOn
      (show x ∈ Set.Icc (polynomial n weight (1*θ)) (polynomial n weight (0*θ)) from ⟨at_one, at_zero⟩)
    obtain ⟨u, _, hu⟩ := mapped
    have h := bound (u*θ)
    change polynomial n weight (u*θ) = x at hu
    rw [hu, condition_eq xa xb, ← edge_inv, WithTop.coe_le_coe] at h
    have v : 0 < (1+2*x)/3 := by linarith
    have small : (1+2*x)/3 < (1+2*(-(1/(n : ℝ))))/3 := by linarith
    exact (not_lt_of_ge h) (inv_strictAntiOn (Set.mem_Ioi.2 v) (Set.mem_Ioi.2 (v.trans small)) small)
  · intro lower θ
    have floor := lower θ
    have hi := poly_unit n weight pos mass θ
    rw [condition_eq (edge.trans_le floor) hi, ← edge_inv, WithTop.coe_le_coe]
    exact inv_anti₀ (by linarith) (by linarith)

noncomputable def phase (θ : ℝ) (j : ℕ) : ℂ := Complex.exp (((j : ℝ)*θ : ℝ)*Complex.I)

noncomputable def phasorSum (n : ℕ) (θ : ℝ) : ℂ := ∑ j ∈ Finset.range (n+1), phase θ j

noncomputable def harmonics (n : ℕ) (θ : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, ((n : ℝ) - k) * Real.cos ((k+1 : ℕ)*θ)

private theorem phase_re (θ : ℝ) (j : ℕ) : (phase θ j).re = Real.cos (j*θ) := by
  exact Complex.exp_ofReal_mul_I_re _

private theorem normSq_fejer (n : ℕ) (θ : ℝ) :
    Complex.normSq (phasorSum n θ) = (n+1 : ℕ) + 2*harmonics n θ := by
  change Complex.normSq (D5.S3.Zeros.Repulsion.FejerNearCollisionBound.exponentialSum (n+1) θ) = _
  rw [D5.S3.Zeros.Repulsion.FejerNearCollisionBound.normSq_exponentialSum, harmonics, Nat.add_sub_cancel]
  congr 2
  apply Finset.sum_congr rfl
  intro k _
  push_cast
  ring

noncomputable def triangle (n k : ℕ) : ℝ :=
  2 * ((n : ℝ) - k) / ((n : ℝ) * (n+1 : ℕ))

private theorem denominator_pos {n : ℕ} (hn : 0 < n) :
    0 < (n:ℝ) * (n+1 : ℕ) := by positivity

theorem triangle_nonnegative (n k : ℕ) (hk : k < n) : 0 ≤ triangle n k := by
  unfold triangle
  have h : (k : ℝ) ≤ n := by exact_mod_cast hk.le
  positivity

private theorem triangleSum_integer (n : ℕ) :
    (∑ k ∈ Finset.range n, 2 * ((n : ℝ) - k)) = (n:ℝ) * (n+1 : ℕ) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ]
      push_cast
      have e : (∑ k ∈ Finset.range n, 2 * ((n : ℝ)+1-k)) =
          (∑ k ∈ Finset.range n, 2 * ((n:ℝ)-k)) + 2*n := by
        rw [← show (∑ _ ∈ Finset.range n, (2:ℝ)) = 2*n by simp [mul_comm],
          ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k _
        ring
      rw [e, ih]
      push_cast
      ring

theorem triangle_normalized {n : ℕ} (hn : 0 < n) :
    (∑ k ∈ Finset.range n, triangle n k) = 1 := by
  unfold triangle
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [triangleSum_integer, mul_inv_cancel₀ (denominator_pos hn).ne']

theorem triangle_positive_square {n : ℕ} (hn : 0 < n) (θ : ℝ) :
    1/(n:ℝ) + (∑ k ∈ Finset.range n, triangle n k * Real.cos ((k+1 : ℕ)*θ)) =
      Complex.normSq (phasorSum n θ) / ((n:ℝ) * (n+1 : ℕ)) := by
  have split : (∑ k ∈ Finset.range n, triangle n k * Real.cos ((k+1 : ℕ)*θ)) =
      2 * harmonics n θ / ((n:ℝ) * (n+1 : ℕ)) := by
    rw [harmonics, Finset.mul_sum]
    simp only [div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    unfold triangle
    ring
  rw [split, normSq_fejer]
  have n0 := (denominator_pos hn).ne'
  have n1 : (n:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have np : ((n+1 : ℕ):ℝ) ≠ 0 := by positivity
  field_simp [n0, n1, np]

private theorem phase_power (θ : ℝ) (j : ℕ) : phase θ j = phase θ 1 ^ j := by
  unfold phase
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem nonzero_phasor_of_nonidentity (n : ℕ) (θ : ℝ)
    (witness : Real.cos (((n+1 : ℕ):ℝ)*θ) ≠ 1) : phasorSum n θ ≠ 0 := by
  intro zero
  have geom := geom_sum_mul (phase θ 1) (n+1)
  change (∑ j ∈ Finset.range (n+1), phase θ j) = 0 at zero
  have convertSum : (∑ j ∈ Finset.range (n+1), phase θ j) =
      ∑ j ∈ Finset.range (n+1), phase θ 1 ^ j :=
    Finset.sum_congr rfl (fun j _ => phase_power θ j)
  rw [convertSum] at zero
  rw [zero, zero_mul] at geom
  have last : phase θ 1 ^ (n+1) = 1 := sub_eq_zero.mp geom.symm
  rw [← phase_re θ (n+1), phase_power, last, Complex.one_re] at witness
  exact witness rfl

private theorem harmonic_weight_summable (mass : ℕ → ℝ) (frequency : ℕ → ℝ)
    (hMass : Summable mass) (pos : ∀ j, 0 ≤ mass j) (t : ℝ) :
    Summable (fun j => mass j * Real.cos (frequency j*t)) := by
  refine hMass.of_norm_bounded ?_
  intro j
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pos j)]
  exact mul_le_of_le_one_right (pos j) (Real.abs_cos_le_one _)

/-- A single positive clock atom off the root set makes the triangular floor strict. -/
theorem weighted_floor_strict (n : ℕ) (hn : 0 < n) (frequency mass : ℕ → ℝ)
    (hMass : Summable mass) (pos : ∀ j, 0 < mass j) (hunit : ∑' j, mass j = 1)
    (s : ℝ) (witness : ∃ j, Real.cos (((n+1:ℕ):ℝ)*(frequency j*s)) ≠ 1) :
    -(1/(n:ℝ)) < ∑ k ∈ Finset.range n, triangle n k *
      ∑' j, mass j * Real.cos (frequency j*((k+1 : ℕ)*s)) := by
  let cell := fun j : ℕ => mass j * (1/(n:ℝ) +
    ∑ k ∈ Finset.range n, triangle n k * Real.cos ((k+1:ℕ)*(frequency j*s)))
  have identity (j : ℕ) : cell j = mass j * (1/(n:ℝ)) +
      ∑ k ∈ Finset.range n, (triangle n k * (mass j * Real.cos (frequency j*((k+1:ℕ)*s)))) := by
    unfold cell
    rw [mul_add, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [show (k+1:ℕ)*(frequency j*s) = frequency j*((k+1:ℕ)*s) by ring]
    ring
  have summableTerm (k : ℕ) : Summable (fun j : ℕ =>
      triangle n k * (mass j * Real.cos (frequency j*((k+1:ℕ)*s)))) :=
    (harmonic_weight_summable mass frequency hMass (fun j => (pos j).le) _).mul_left _
  have summableTerms (S : Finset ℕ) : Summable (fun j : ℕ => ∑ k ∈ S,
      triangle n k * (mass j * Real.cos (frequency j*((k+1:ℕ)*s)))) := by
    induction S using Finset.cons_induction_on with
    | empty => simp
    | cons x S hx ih =>
      simpa only [Finset.sum_cons] using (summableTerm x).add ih
  have hs : Summable cell := by
    have eq : cell = _ := funext identity
    rw [eq]
    exact (hMass.mul_right _).add (summableTerms _)
  have hnonneg (j : ℕ) : 0 ≤ cell j := by
    unfold cell
    rw [triangle_positive_square hn]
    exact mul_nonneg (pos j).le (div_nonneg (Complex.normSq_nonneg _) (denominator_pos hn).le)
  obtain ⟨j,hj⟩ := witness
  have hstrict : 0 < cell j := by
    unfold cell
    rw [triangle_positive_square hn]
    exact mul_pos (pos j) (div_pos (Complex.normSq_pos.2 (nonzero_phasor_of_nonidentity n _ hj))
      (denominator_pos hn))
  have total : 0 < ∑' j, cell j := hstrict.trans_le (hs.le_tsum j fun k _ => hnonneg k)
  simp_rw [identity] at total
  rw [Summable.tsum_add (hMass.mul_right _) (summableTerms _),
    tsum_mul_right, hunit, one_mul, Summable.tsum_finsetSum (fun k _ => summableTerm k)] at total
  simp_rw [tsum_mul_left] at total
  linarith

noncomputable def seed (n : ℕ) : ℝ := 2 * Real.pi / (n+1 : ℕ)

noncomputable def root (n : ℕ) : ℂ := Complex.exp ((seed n : ℂ) * Complex.I)

private theorem primitive (n : ℕ) : IsPrimitiveRoot (root n) (n+1) := by
  unfold root seed
  push_cast
  convert Complex.isPrimitiveRoot_exp (n+1) (by omega) using 2
  push_cast
  ring

private theorem root_cos (n j k : ℕ) : ((root n ^ k)^j).re =
    Real.cos ((k:ℝ)*((j:ℝ)*seed n)) := by
  rw [← pow_mul]
  unfold root
  rw [← Complex.exp_nat_mul]
  rw [show (((k*j : ℕ):ℂ) * ((seed n : ℂ)*Complex.I)) =
    ((↑((k:ℝ)*((j:ℝ)*seed n)) : ℂ) * Complex.I) by push_cast; ring]
  exact Complex.exp_ofReal_mul_I_re _

/-- All the allowed positive harmonics average to the same value on the
nonidentity roots of unity. -/
theorem nonidentity_root_mean (n : ℕ) (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    (∑ j ∈ Finset.range n, Real.cos ((k:ℝ)*((j+1 : ℕ)*seed n))) / n = -(1/(n:ℝ)) := by
  let p := root n ^ k
  have p1 : p ≠ 1 := (primitive n).pow_ne_one_of_pos_of_lt (by omega) (by omega)
  have pN : p^(n+1) = 1 := by
    dsimp [p]
    rw [← pow_mul, Nat.mul_comm, pow_mul, (primitive n).pow_eq_one, one_pow]
  have geom : ∑ j ∈ Finset.range (n+1), p^j = 0 := by
    have h := geom_sum_mul p (n+1)
    rw [pN, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr p1)
  have positiveSum : (∑ j ∈ Finset.range n, p^(j+1)) = -1 := by
    rw [Finset.sum_range_succ', pow_zero] at geom
    exact eq_neg_of_add_eq_zero_left geom
  have realSum := congrArg Complex.re positiveSum
  simp only [Complex.re_sum, Complex.neg_re, Complex.one_re, p, root_cos] at realSum
  rw [realSum]
  ring


/-- A degree at most twice the number of double roots allows no further distinct root. -/
private theorem zero_of_double_roots_and_base (P : ℂ[X]) (roots : Finset ℂ) (z : ℂ)
    (different : z ∉ roots) (degreeBound : P.natDegree ≤ 2 * roots.card)
    (base : P.IsRoot z) (repeated : ∀ a ∈ roots, P.IsRoot a ∧ P.derivative.IsRoot a) :
    P = 0 := by
  classical
  by_contra nonzero
  have baseCount : 1 ≤ P.roots.count z := by
    simpa only [Nat.succ_le_iff, Nat.zero_add, Multiset.count_pos] using
      (Polynomial.mem_roots nonzero).2 base
  have otherCounts (a : ℂ) (ha : a ∈ roots) : 2 ≤ P.roots.count a := by
    rw [Polynomial.count_roots]
    exact (Polynomial.one_lt_rootMultiplicity_iff_isRoot nonzero).2 (repeated a ha)
  have rootsSubset : insert z roots ⊆ P.roots.toFinset := by
    intro a ha
    rw [Multiset.mem_toFinset, Polynomial.mem_roots nonzero]
    rcases Finset.mem_insert.mp ha with rfl | h
    · exact base
    · exact (repeated a h).1
  have repeatedCounts : (∑ a ∈ roots, (2 : ℕ)) ≤ ∑ a ∈ roots, P.roots.count a :=
    Finset.sum_le_sum otherCounts
  rw [Finset.sum_const, smul_eq_mul] at repeatedCounts
  have lower : 2 * roots.card + 1 ≤ ∑ a ∈ insert z roots, P.roots.count a := by
    rw [Finset.sum_insert different]
    omega
  have upper : (∑ a ∈ insert z roots, P.roots.count a) ≤ P.natDegree := by
    calc
      _ ≤ ∑ a ∈ P.roots.toFinset, P.roots.count a := Finset.sum_le_sum_of_subset rootsSubset
      _ = P.roots.card := Multiset.toFinset_sum_count_eq _
      _ ≤ P.natDegree := Polynomial.card_roots' _
  omega


noncomputable def lagPolynomial (n : ℕ) (w : ℕ → ℝ) : ℂ[X] :=
  C (2 / (n : ℂ)) * X^n + ∑ k ∈ Finset.range n,
    C (w k : ℂ) * (X^(n + (k+1)) + X^(n - (k+1)))

private theorem coeff_lagPolynomial (n : ℕ) (w : ℕ → ℝ) (m : ℕ) :
    (lagPolynomial n w).coeff m = (if n = m then 2/(n : ℂ) else 0) +
      ∑ k ∈ Finset.range n, ((w k : ℂ) *
        ((if n+(k+1)=m then 1 else 0) + (if n-(k+1)=m then 1 else 0))) := by
  simp only [lagPolynomial, coeff_add, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  simp only [eq_comm (a := m), mul_ite, mul_one, mul_zero]

private theorem coefficient_above_center (n : ℕ) (w : ℕ → ℝ) (k : ℕ) (hk : k < n) :
    (lagPolynomial n w).coeff (n+k+1) = (w k : ℂ) := by
  rw [coeff_lagPolynomial]
  simp only [show n ≠ n+k+1 by omega, ite_false, zero_add]
  rw [Finset.sum_eq_single k]
  · simp [show n-(k+1) ≠ n+(k+1) by omega, Nat.add_assoc]
  · intro j hj hne
    have plus : n+(j+1) ≠ n+k+1 := by omega
    have minus : n-(j+1) ≠ n+k+1 := by omega
    simp [plus, minus]
  · intro h
    exact False.elim (h (Finset.mem_range.mpr hk))

private theorem degree_bound (n : ℕ) (w : ℕ → ℝ) : (lagPolynomial n w).natDegree ≤ 2*n := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.2
  intro m hm
  rw [coeff_lagPolynomial]
  simp only [show n ≠ m by omega, ite_false, zero_add]
  apply Finset.sum_eq_zero
  intro k hk
  have small := Finset.mem_range.mp hk
  have plus : n+(k+1) ≠ m := by omega
  have minus : n-(k+1) ≠ m := by omega
  simp [plus, minus]

private theorem value_at_one (n : ℕ) (w : ℕ → ℝ) :
    (lagPolynomial n w).eval 1 = 2 / (n : ℂ) + 2 * ∑ k ∈ Finset.range n, (w k : ℂ) := by
  simp only [lagPolynomial, eval_add, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one,
    eval_finsetSum, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  ring

noncomputable def circlePhase (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I)


private theorem circlePhase_add (x y : ℝ) : circlePhase (x+y) = circlePhase x * circlePhase y := by
  simp [circlePhase, Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem circlePhase_pow (θ : ℝ) (j : ℕ) : circlePhase θ ^ j = circlePhase ((j:ℝ)*θ) := by
  unfold circlePhase
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem circlePhase_pair (x : ℝ) : circlePhase x + circlePhase (-x) = 2 * (Real.cos x : ℂ) := by
  rw [circlePhase, circlePhase, Complex.ofReal_neg, ← Complex.two_cos, Complex.ofReal_cos]

/-- The algebraic polynomial evaluates to the shifted cosine polynomial on the unit circle. -/
private theorem eval_circlePhase (n : ℕ) (w : ℕ → ℝ) (θ : ℝ) :
    (lagPolynomial n w).eval (circlePhase θ) =
      2 * circlePhase θ ^ n * ((1/(n:ℝ) + polynomial n w θ : ℝ) : ℂ) := by
  unfold lagPolynomial polynomial
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_finsetSum,
    Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast,
    Complex.ofReal_sum, Complex.ofReal_mul]
  have term (k : ℕ) (hk : k ∈ Finset.range n) :
      (w k : ℂ) * (circlePhase θ ^ (n+(k+1)) + circlePhase θ ^ (n-(k+1))) =
        (2 * circlePhase θ ^ n) * ((w k : ℂ) * ↑(Real.cos ((k+1 : ℕ)*θ))) := by
    have le : k+1 ≤ n := Finset.mem_range.mp hk
    rw [pow_add, circlePhase_pow θ (k+1), circlePhase_pow θ (n-(k+1)), Nat.cast_sub le, sub_mul,
      sub_eq_add_neg, circlePhase_add, ← circlePhase_pow θ n, ← mul_add, circlePhase_pair]
    ring
  rw [Finset.sum_congr rfl term, ← Finset.mul_sum]
  ring

private theorem hasDerivAt_circlePhase (θ : ℝ) :
    HasDerivAt circlePhase (circlePhase θ * Complex.I) θ := by
  let linear : ℝ →L[ℝ] ℂ := Complex.I • Complex.ofRealCLM
  have h := (Complex.hasDerivAt_exp (linear θ)).comp_hasFDerivAt θ linear.hasFDerivAt
  convert h.hasDerivAt using 1
  · funext x
    simp [circlePhase, linear, mul_comm]
  · simp [circlePhase, linear, mul_comm]

private theorem cosineSum_derivative (n : ℕ) (w : ℕ → ℝ) (θ : ℝ) :
    HasDerivAt (polynomial n w)
      (∑ k ∈ Finset.range n, w k * (-Real.sin ((k+1 : ℕ)*θ) * (k+1 : ℕ))) θ := by
  unfold polynomial
  refine HasDerivAt.fun_sum (fun k _ => ?_)
  exact ((Real.hasDerivAt_cos ((k+1 : ℕ)*θ)).comp θ
    ((hasDerivAt_id θ).const_mul ((k+1 : ℕ):ℝ))).const_mul (w k) |>.congr_deriv (by ring)

/-- Nonnegativity on the whole circle makes every vanishing circlePhase a double polynomial root. -/
private theorem double_root_from_circlePhase_minimum (n : ℕ) (w : ℕ → ℝ) (θ : ℝ)
    (pos : ∀ x : ℝ, 0 ≤ 1/(n:ℝ) + polynomial n w x)
    (zero : 1/(n:ℝ) + polynomial n w θ = 0) :
    (lagPolynomial n w).IsRoot (circlePhase θ) ∧ (lagPolynomial n w).derivative.IsRoot (circlePhase θ) := by
  have value : (lagPolynomial n w).eval (circlePhase θ) = 0 := by
    rw [eval_circlePhase, zero, Complex.ofReal_zero, mul_zero]
  refine ⟨value, ?_⟩
  have derivative := (cosineSum_derivative n w θ).const_add (1/(n:ℝ))
  have minimum : IsLocalMin (fun x => 1/(n:ℝ) + polynomial n w x) θ := by
    apply Filter.Eventually.of_forall
    intro x
    change 1/(n:ℝ) + polynomial n w θ ≤ 1/(n:ℝ) + polynomial n w x
    rw [zero]
    exact pos x
  rw [minimum.hasDerivAt_eq_zero derivative] at derivative
  have embedded := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ derivative
  have factor := ((hasDerivAt_circlePhase θ).pow n).const_mul (2 : ℂ)
  have right := factor.mul embedded
  have left := ((lagPolynomial n w).hasDerivAt (circlePhase θ)).comp_hasFDerivAt θ
    (hasDerivAt_circlePhase θ).hasFDerivAt |>.hasDerivAt
  have eqF : (fun x => (lagPolynomial n w).eval (circlePhase x)) =
      fun x => (2 * circlePhase x ^ n) * Complex.ofRealCLM (1/(n:ℝ) + polynomial n w x) := by
    funext x
    exact eval_circlePhase n w x
  have leftFormula : HasDerivAt (fun x => (lagPolynomial n w).eval (circlePhase x))
      ((lagPolynomial n w).derivative.eval (circlePhase θ) * (circlePhase θ * Complex.I)) θ := by
    simpa [Function.comp_def, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm] using left
  rw [eqF] at leftFormula
  have h := leftFormula.unique right
  have zeroReal : (n:ℝ)⁻¹ + polynomial n w θ = 0 := by simpa [one_div] using zero
  have zeroComplex : (n:ℂ)⁻¹ + (polynomial n w θ : ℂ) = 0 := by
    simpa only [Complex.ofReal_add, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_zero]
      using congrArg Complex.ofReal zeroReal
  have zeroProduct : (lagPolynomial n w).derivative.eval (circlePhase θ) * (circlePhase θ * Complex.I) = 0 := by
    simpa [zeroComplex] using h
  have circlePhase0 : circlePhase θ ≠ 0 := Complex.exp_ne_zero _
  exact (mul_eq_zero.mp zeroProduct).resolve_right (mul_ne_zero circlePhase0 Complex.I_ne_zero)

private theorem clock_value (n : ℕ) (w : ℕ → ℝ)
    (hw : ∑ k ∈ Finset.range n, w k = 1) :
    ∑ j ∈ Finset.range n, polynomial n w ((j+1 : ℕ)*seed n) = -1 := by
  simp only [polynomial]
  rw [Finset.sum_comm]
  calc
    _ = ∑ k ∈ Finset.range n, w k * (-1) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [← Finset.mul_sum]
      have km := Finset.mem_range.mp hk
      have e := nonidentity_root_mean n (k+1) (by omega) (by omega)
      congr 1
      have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      apply (div_left_inj' hn).1
      simpa [neg_div] using e
    _ = -1 := by
      simp only [mul_neg, mul_one, Finset.sum_neg_distrib, hw]

private theorem clock_phase_pow (n j : ℕ) :
    circlePhase ((j+1 : ℕ)*seed n) = root n ^ (j+1) :=
  (circlePhase_pow (seed n) (j+1)).symm

private theorem pointwise_floor_equality (n : ℕ) (w : ℕ → ℝ)
    (hw : ∑ k ∈ Finset.range n, w k = 1)
    (h : ∀ θ : ℝ, 0 ≤ 1/(n:ℝ) + polynomial n w θ) (j : ℕ) (hj : j < n) :
    1/(n:ℝ) + polynomial n w ((j+1:ℕ)*seed n) = 0 := by
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have exactSum : ∑ i ∈ Finset.range n, (1/(n:ℝ) + polynomial n w ((i+1:ℕ)*seed n)) = 0 := by
    rw [Finset.sum_add_distrib, clock_value n w hw, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
    ; ring
  have point := Finset.single_le_sum (f := fun i : ℕ =>
    1/(n:ℝ) + polynomial n w ((i+1:ℕ)*seed n)) (fun i _ => h _) (Finset.mem_range.mpr hj)
  exact le_antisymm (point.trans_eq exactSum) (h _)

/-- Two normalized laws meeting the uniform cosine floor have identical weights. -/
private theorem unique_floor_weights (n : ℕ) (w v : ℕ → ℝ)
    (hw : ∑ k ∈ Finset.range n, w k = 1) (hv : ∑ k ∈ Finset.range n, v k = 1)
    (floorW : ∀ θ : ℝ, 0 ≤ 1/(n:ℝ) + polynomial n w θ)
    (floorV : ∀ θ : ℝ, 0 ≤ 1/(n:ℝ) + polynomial n v θ) :
    ∀ k < n, w k = v k := by
  classical
  let roots := (Finset.range n).image (fun j => root n ^ (j+1))
  have rootsCard : roots.card = n := by
    unfold roots
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj e
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    have eq := (primitive n).pow_inj (i := i+1) (j := j+1) (by omega) (by omega) e
    omega
  have root1 : (1:ℂ) ∉ roots := by
    rintro r
    obtain ⟨j, hj, e⟩ := Finset.mem_image.mp r
    have jm := Finset.mem_range.mp hj
    exact (primitive n).pow_ne_one_of_pos_of_lt (l := j+1) (by omega) (by omega) e
  have base : (lagPolynomial n w - lagPolynomial n v).IsRoot 1 := by
    change (lagPolynomial n w - lagPolynomial n v).eval 1 = 0
    rw [eval_sub, value_at_one, value_at_one, ← Complex.ofReal_sum, ← Complex.ofReal_sum,
      hw, hv, sub_self]
  have repeated (z : ℂ) (hz : z ∈ roots) :
      (lagPolynomial n w - lagPolynomial n v).IsRoot z ∧
        (lagPolynomial n w - lagPolynomial n v).derivative.IsRoot z := by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
    have jm := Finset.mem_range.mp hj
    rw [← clock_phase_pow]
    have a := double_root_from_circlePhase_minimum n w _ floorW (pointwise_floor_equality n w hw floorW j jm)
    have b := double_root_from_circlePhase_minimum n v _ floorV (pointwise_floor_equality n v hv floorV j jm)
    change (lagPolynomial n w - lagPolynomial n v).eval _ = 0 ∧
      (lagPolynomial n w - lagPolynomial n v).derivative.eval _ = 0
    rw [eval_sub, derivative_sub, eval_sub]
    exact ⟨sub_eq_zero.mpr (a.1.trans b.1.symm), sub_eq_zero.mpr (a.2.trans b.2.symm)⟩
  have deg : (lagPolynomial n w - lagPolynomial n v).natDegree ≤ 2*roots.card := by
    rw [rootsCard]
    simpa using natDegree_sub_le_of_le (degree_bound n w) (degree_bound n v)
  have eq := sub_eq_zero.mp (zero_of_double_roots_and_base _ roots 1 root1 deg base repeated)
  intro k hk
  have both := congrArg (fun P : ℂ[X] => P.coeff (n+k+1)) eq
  simpa [coefficient_above_center n w k hk, coefficient_above_center n v k hk] using both

noncomputable def cosineAt (μ : Measure ℝ) (t : ℝ) :=
  ∫ γ : ℝ, Real.cos (γ*t) ∂μ


noncomputable def pooled (n : ℕ) (w : ℕ → ℝ) (μ : Measure ℝ) (s : ℝ) :=
  ∑ k ∈ Finset.range n, w k * cosineAt μ ((k+1 : ℕ)*s)

private theorem cosine_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    Integrable (fun γ : ℝ => Real.cos (γ*t)) μ := by
  apply Integrable.of_bound
    (Real.continuous_cos.comp (continuous_id.mul continuous_const)).aestronglyMeasurable 1
  exact Filter.Eventually.of_forall fun γ => Real.norm_eq_abs _ ▸ Real.abs_cos_le_one (γ*t)

set_option maxHeartbeats 500000 in
/-- Independent delay pooling integrates the finite trigonometric polynomial. -/
theorem pooled_eq_integral (n : ℕ) (w : ℕ → ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ] (s : ℝ) :
    pooled n w μ s = ∫ γ : ℝ, polynomial n w (γ*s) ∂μ := by
  unfold pooled polynomial
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k _
    unfold cosineAt
    rw [← integral_const_mul]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro γ
    change w k * Real.cos (γ*((k+1 : ℕ)*s)) = w k * Real.cos ((k+1 : ℕ)*(γ*s))
    congr 2
    ring
  · intro k _
    have eq : (fun γ : ℝ => w k * Real.cos ((k+1 : ℕ)*(γ*s))) =
        fun γ : ℝ => w k * Real.cos (γ*((k+1 : ℕ)*s)) := by funext γ; congr 2; ring
    rw [eq]
    exact (cosine_integrable μ _).const_mul (w k)

private theorem cosineSum_integrable (n : ℕ) (w : ℕ → ℝ) (μ : Measure ℝ)
    [IsFiniteMeasure μ] (s : ℝ) : Integrable (fun γ => polynomial n w (γ*s)) μ := by
  unfold polynomial
  refine integrable_finsetSum _ fun k _ => ?_
  have eq : (fun γ : ℝ => w k * Real.cos ((k+1 : ℕ)*(γ*s))) =
      fun γ : ℝ => w k * Real.cos (γ*((k+1 : ℕ)*s)) := by funext γ; congr 2; ring
  rw [eq]
  exact (cosine_integrable μ _).const_mul (w k)

private theorem pooled_between (n : ℕ) (w : ℕ → ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (s a b : ℝ) (bounds : ∀ θ : ℝ, a ≤ polynomial n w θ ∧ polynomial n w θ ≤ b) :
    a ≤ pooled n w μ s ∧ pooled n w μ s ≤ b := by
  rw [pooled_eq_integral]
  have integrable := cosineSum_integrable n w μ s
  constructor
  · have h := integral_mono (integrable_const a) integrable (fun γ => (bounds (γ*s)).1)
    simpa using h
  · have h := integral_mono integrable (integrable_const b) (fun γ => (bounds (γ*s)).2)
    simpa using h

def Symmetric (μ : Measure ℝ) : Prop := μ.map (fun x => -x) = μ

noncomputable def paired (θ : ℝ) : Measure ℝ :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac θ + Measure.dirac (-θ))

instance paired_probability (θ : ℝ) : IsProbabilityMeasure (paired θ) where
  measure_univ := by
    unfold paired
    simp [Measure.smul_apply, Measure.add_apply]
    rw [← two_mul, ENNReal.mul_inv_cancel] <;> norm_num

private theorem paired_symmetric (θ : ℝ) : Symmetric (paired θ) := by
  unfold Symmetric paired
  rw [Measure.map_smul, Measure.map_add _ _ measurable_neg,
    Measure.map_dirac' measurable_neg, Measure.map_dirac' measurable_neg, neg_neg, add_comm]
  exact measurable_neg.aemeasurable

private theorem paired_cos_at (θ t : ℝ) : cosineAt (paired θ) t = Real.cos (θ*t) := by
  unfold cosineAt paired
  have hθ : Integrable (fun γ : ℝ => Real.cos (γ*t)) (Measure.dirac θ) := cosine_integrable _ _
  have hneg : Integrable (fun γ : ℝ => Real.cos (γ*t)) (Measure.dirac (-θ)) := cosine_integrable _ _
  rw [integral_smul_measure, integral_add_measure hθ hneg, integral_dirac, integral_dirac,
    neg_mul, Real.cos_neg]
  norm_num
  ring

theorem all_phases_realize (n : ℕ) (w : ℕ → ℝ) (θ : ℝ) :
    ∃ (μ : Measure ℝ), IsProbabilityMeasure μ ∧ Symmetric μ ∧
      pooled n w μ 1 = polynomial n w θ := by
  refine ⟨paired θ, inferInstance, paired_symmetric θ, ?_⟩
  unfold pooled polynomial
  apply Finset.sum_congr rfl
  intro k _
  rw [paired_cos_at, mul_one, mul_comm θ]

noncomputable def averagedPairs (n : ℕ) (points : ℕ → ℝ) : Measure ℝ :=
  (n : ℝ≥0∞)⁻¹ • ∑ j ∈ Finset.range n, paired (points j)

theorem averagedPairs_probability (n : ℕ) (hn : n ≠ 0) (points : ℕ → ℝ) :
    IsProbabilityMeasure (averagedPairs n points) where
  measure_univ := by
    unfold averagedPairs
    rw [Measure.smul_apply, Measure.finsetSum_apply]
    simp [ENNReal.inv_mul_cancel, hn]

private theorem sum_paired_symmetric (s : Finset ℕ) (points : ℕ → ℝ) :
    Symmetric (∑ j ∈ s, paired (points j)) := by
  unfold Symmetric
  induction s using Finset.cons_induction_on with
  | empty => simp
  | cons j s hj ih =>
    rw [Finset.sum_cons, Measure.map_add _ _ measurable_neg, paired_symmetric (points j), ih]

theorem averagedPairs_symmetric (n : ℕ) (points : ℕ → ℝ) : Symmetric (averagedPairs n points) := by
  unfold Symmetric averagedPairs
  rw [Measure.map_smul]
  · exact congrArg ((n : ℝ≥0∞)⁻¹ • ·) (sum_paired_symmetric (Finset.range n) points)
  · exact measurable_neg.aemeasurable

theorem averagedPairs_cosine (n : ℕ) (points : ℕ → ℝ) (t : ℝ) :
    cosineAt (averagedPairs n points) t =
      (∑ j ∈ Finset.range n, Real.cos (points j*t))/(n:ℝ) := by
  unfold cosineAt averagedPairs
  rw [integral_smul_measure, integral_finsetSum_measure]
  · change ((n:ℝ≥0∞)⁻¹).toReal • (∑ j ∈ Finset.range n, cosineAt (paired (points j)) t) = _
    simp only [paired_cos_at, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
    rw [div_eq_mul_inv, mul_comm]
  · intro j _
    exact cosine_integrable _ _

noncomputable def rootClock (n : ℕ) : Measure ℝ :=
  averagedPairs n (fun j => ((j + 1 : ℕ) : ℝ) * seed n)

theorem rootClock_reads_floor (n : ℕ) (hn : 0 < n) (w : ℕ → ℝ)
    (hw : ∑ k ∈ Finset.range n, w k = 1) :
    pooled n w (rootClock n) 1 = -(1 / (n : ℝ)) := by
  unfold pooled
  calc
    _ = ∑ k ∈ Finset.range n, w k * (-(1 / (n : ℝ))) := by
      apply Finset.sum_congr rfl
      intro k hk
      unfold rootClock
      rw [averagedPairs_cosine, mul_one]
      congr 1
      have mean := nonidentity_root_mean n (k + 1) (by omega)
        (by simpa using Nat.succ_le_of_lt (Finset.mem_range.mp hk))
      convert mean using 4 ; ring
    _ = -(1 / (n : ℝ)) := by rw [← Finset.sum_mul, hw, one_mul]

private theorem endpoint_condition (n : ℕ) (hn : 3 ≤ n) :
    condition (-(1 / (n : ℝ))) = ((3 * (n : ℝ) / (n - 2) : ℝ) : WithTop ℝ) := by
  have large : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have npos : (0 : ℝ) < n := by linarith
  have small : 1 / (n : ℝ) < 1/2 := by
    rw [div_lt_div_iff₀ npos (by norm_num : (0 : ℝ) < 2)]
    linarith
  rw [condition_eq (by linarith : -(1/2 : ℝ) < -(1/(n:ℝ)))
    (by linarith [div_nonneg zero_le_one npos.le] : -(1/(n:ℝ)) ≤ 1)]
  congr 1
  rw [show 1 + 2 * (-(1 / (n : ℝ))) = ((n : ℝ) - 2) / n by field_simp ; ring]
  have denom : ((n : ℝ) - 2) ≠ 0 := by linarith
  field_simp [npos.ne', denom]

def MeetsBound (n : ℕ) (w : ℕ → ℝ) : Prop :=
  ∀ μ : Measure ℝ, IsProbabilityMeasure μ → Symmetric μ → ∀ s : ℝ,
    condition (pooled n w μ s) ≤ ((3 * (n : ℝ) / (n - 2) : ℝ) : WithTop ℝ)

theorem triangular_minimax_weights (n : ℕ) (hn : 3 ≤ n) (w : ℕ → ℝ)
    (positive : ∀ k ∈ Finset.range n, 0 ≤ w k) (mass : ∑ k ∈ Finset.range n, w k = 1) :
    MeetsBound n w ↔ ∀ k < n, w k = triangle n k := by
  have npos : 0 < n := by omega
  have triangleFloor (θ : ℝ) : 0 ≤ 1/(n:ℝ) + polynomial n (triangle n) θ := by
    change 0 ≤ 1/(n:ℝ) + ∑ k ∈ Finset.range n, triangle n k * Real.cos ((k+1 : ℕ)*θ)
    rw [triangle_positive_square npos]
    exact div_nonneg (Complex.normSq_nonneg (phasorSum n θ)) (by positivity)
  constructor
  · intro h
    have floor := (uniform_condition_iff n hn w positive mass).mp fun θ => by
      obtain ⟨μ, probability, symmetric, realization⟩ := all_phases_realize n w θ
      have bound := h μ probability symmetric 1
      rw [realization] at bound
      exact bound
    exact unique_floor_weights n w (triangle n) mass (triangle_normalized npos)
      (fun θ => by have := floor θ; change 0 ≤ 1/(n:ℝ) + polynomial n w θ; linarith)
      (fun θ => triangleFloor θ)
  · intro heq μ probability _ s
    let := probability
    have polyEq (θ : ℝ) : polynomial n w θ = polynomial n (triangle n) θ := by
      unfold polynomial
      apply Finset.sum_congr rfl
      intro k hk
      rw [heq k (Finset.mem_range.mp hk)]
    have polyUnit (θ : ℝ) : polynomial n w θ ≤ 1 := by
      unfold polynomial
      rw [← mass]
      exact Finset.sum_le_sum fun k hk => by
        simpa using mul_le_mul_of_nonneg_left (Real.cos_le_one ((k+1:ℕ)*θ)) (positive k hk)
    have bounds := pooled_between n w μ s (-(1/(n:ℝ))) 1 fun θ =>
      ⟨by rw [polyEq]; linarith [triangleFloor θ],
        polyUnit θ⟩
    have large : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have npositive : (0 : ℝ) < n := by linarith
    have floorAboveHalf : -(1/2 : ℝ) < -(1/(n:ℝ)) := by
      apply neg_lt_neg
      exact (div_lt_div_iff₀ npositive (by norm_num)).mpr (by linarith)
    let x := pooled n w μ s
    have xl : -(1/2 : ℝ) < x := floorAboveHalf.trans_le bounds.1
    have xu : x ≤ 1 := bounds.2
    rw [← endpoint_condition n hn, condition_eq xl xu,
      condition_eq floorAboveHalf
        (by linarith [div_nonneg zero_le_one npositive.le] : -(1/(n:ℝ)) ≤ 1),
      WithTop.coe_le_coe]
    exact inv_anti₀ (by linarith) (by dsimp [x]; linarith [bounds.1])

theorem minimax_attaining_clock (n : ℕ) (hn : 3 ≤ n) (w : ℕ → ℝ)
    (mass : ∑ k ∈ Finset.range n, w k = 1) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ Symmetric μ ∧
      condition (pooled n w μ 1) = ((3 * (n : ℝ) / (n - 2) : ℝ) : WithTop ℝ) := by
  refine ⟨rootClock n, averagedPairs_probability n (by omega) _,
    averagedPairs_symmetric n _, ?_⟩
  rw [rootClock_reads_floor n (by omega) w mass, endpoint_condition n hn]

theorem one_or_two_singular (n : ℕ) (small : n = 1 ∨ n = 2) (w : ℕ → ℝ)
    (mass : ∑ k ∈ Finset.range n, w k = 1) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ Symmetric μ ∧ condition (pooled n w μ 1) = ⊤ := by
  rcases small with rfl | rfl
  · obtain ⟨μ, hp, hs, hμ⟩ := all_phases_realize 1 w (2*Real.pi/3)
    have w0 : w 0 = 1 := by simpa [Finset.sum_range_one] using mass
    have cosine : Real.cos (2*Real.pi/3) = -(1/2 : ℝ) := by
      rw [show 2*Real.pi/3 = Real.pi - Real.pi/3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    refine ⟨μ, hp, hs, ?_⟩
    rw [hμ, show polynomial 1 w (2*Real.pi/3) = -(1/2 : ℝ) by
      simp [polynomial, w0, cosine], singular_gain]
  · refine ⟨rootClock 2, averagedPairs_probability 2 (by decide) _,
      averagedPairs_symmetric 2 _, ?_⟩
    rw [rootClock_reads_floor 2 (by decide) w mass]
    norm_num [singular_gain]

/-- An equally timed clock retains one sign at the origin and weights every
positive delay by its corresponding cosine. -/
noncomputable def commonLiftScore (n : ℕ) (a : ℕ → ℝ) (θ : ℝ) : ℝ :=
  a 0 + polynomial n (fun k => a (k+1)) θ

/-- Nonnegativity of an equally timed score forces the sharp origin weight. -/
theorem common_lift_origin_floor (n : ℕ) (a : ℕ → ℝ)
    (mass : ∑ k ∈ Finset.range (n+1), a k = 1)
    (stable : ∀ θ, 0 ≤ commonLiftScore n a θ) :
    1/((n:ℝ)+1) ≤ a 0 := by
  have mass' : a 0+(∑ k ∈ Finset.range n, a (k+1))=1 := by
    rw [Finset.sum_range_succ'] at mass
    linarith
  have sumNonnegative : 0 ≤ ∑ j ∈ Finset.range n, commonLiftScore n a ((j+1:ℕ)*seed n) :=
    Finset.sum_nonneg fun j _ => stable _
  have sumTail :
      (∑ j ∈ Finset.range n, polynomial n (fun k => a (k+1)) ((j+1:ℕ)*seed n)) =
        -(∑ k ∈ Finset.range n, a (k+1)) := by
    simp only [polynomial]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    rw [← Finset.mul_sum]
    have kn := Finset.mem_range.mp hk
    have nn : (n:ℝ) ≠ 0 := by exact_mod_cast (show n≠0 by omega)
    have mean := nonidentity_root_mean n (k+1) (by omega) (by omega)
    have total :
        ∑ j ∈ Finset.range n, Real.cos ((k+1:ℕ)*((j+1:ℕ)*seed n)) = -1 := by
      apply (div_left_inj' nn).1
      simpa [neg_div] using mean
    rw [total, mul_neg, mul_one]
  simp only [commonLiftScore, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, sumTail] at sumNonnegative
  apply (div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)).2
  linarith

/-- Only the normalized Fejér weights attain the sharp origin floor, and
the corresponding score is nonnegative at every phase. -/
theorem common_lift_origin_equality (n : ℕ) (hn : 0 < n) (a : ℕ → ℝ)
    (mass : ∑ k ∈ Finset.range (n+1), a k = 1)
    (origin : a 0=1/((n:ℝ)+1)) :
    (∀ θ, 0 ≤ commonLiftScore n a θ) ↔
      ∀ k : ℕ, 1 ≤ k → k ≤ n → a k = 2*((n:ℝ)+1-k)/((n:ℝ)+1)^2 := by
  have np : (0:ℝ)<n := by exact_mod_cast hn
  have np1 : 0 < (n:ℝ)+1 := by positivity
  let scale := ((n:ℝ)+1)/n
  have sc : 0 < scale := div_pos np1 np
  let w (k : ℕ) := scale * a (k+1)
  have normal : ∑ k ∈ Finset.range n, w k=1 := by
    have sums : (∑ k ∈ Finset.range n, a (k+1))=1-a 0 := by
      rw [Finset.sum_range_succ'] at mass
      linarith
    simp only [w, ← Finset.mul_sum, sums, origin, scale]
    field_simp [np.ne',np1.ne']
    ring
  have constant : scale*a 0=1/(n:ℝ) := by
    rw [origin]
    dsimp [scale]
    field_simp [np.ne',np1.ne']
  have scaled (θ : ℝ) : scale*commonLiftScore n a θ=1/(n:ℝ)+polynomial n w θ := by
    rw [commonLiftScore,mul_add, constant]
    unfold polynomial
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    change scale * (a (k + 1) * _) = (scale * a (k + 1)) * _
    ring
  have triangleFloor (θ : ℝ) : 0 ≤ 1/(n:ℝ)+polynomial n (triangle n) θ := by
    rw [polynomial, triangle_positive_square hn]
    exact div_nonneg (Complex.normSq_nonneg _) (by positivity)
  constructor
  · intro stable k kp kn
    have floorW (θ : ℝ) : 0 ≤ 1/(n:ℝ)+polynomial n w θ := by
      rw [← scaled]
      exact mul_nonneg sc.le (stable θ)
    have r := unique_floor_weights n w (triangle n) normal (triangle_normalized hn) floorW triangleFloor (k-1) (by omega)
    change scale * a (k-1+1) = triangle n (k-1) at r
    rw [show k-1+1=k by omega] at r
    unfold triangle at r
    push_cast [Nat.cast_sub kp] at r
    dsimp [scale] at r
    field_simp [np.ne', np1.ne'] at r ⊢
    nlinarith
  · intro coeff θ
    have wEq (j : ℕ) (hj : j<n) : w j=triangle n j := by
      change scale * a (j+1)=triangle n j
      rw [coeff (j+1) (by omega) (by omega),triangle]
      dsimp [scale]
      push_cast
      field_simp [np.ne',np1.ne']
      ring
    have floor : 0 ≤ scale*commonLiftScore n a θ := by
      rw [scaled]
      have pEq : polynomial n w θ=polynomial n (triangle n) θ := by
        unfold polynomial
        apply Finset.sum_congr rfl
        intro j hj
        rw [wEq j (Finset.mem_range.mp hj)]
      rw [pEq]
      exact triangleFloor θ
    exact nonneg_of_mul_nonneg_right floor sc

/-- Each of the 64 ordered pairs of trigram labels schedules one exposure
at the ordinary absolute difference of its two labels. -/
theorem eight_exposure_address_counts (d : Fin 8) :
    (Finset.univ.filter fun p : Fin 8 × Fin 8 =>
      p.1.val-p.2.val+(p.2.val-p.1.val)=d.val).card =
      (![8,14,12,10,8,6,4,2] : Fin 8 → ℕ) d := by
  fin_cases d <;> decide

/-- Normalized exposure weights for the ordinary difference of two trigram labels. -/
noncomputable def eightExposureWeight (k : ℕ) : ℝ :=
  ((Finset.univ.filter fun p : Fin 8 × Fin 8 =>
    p.1.val-p.2.val+(p.2.val-p.1.val)=k).card : ℝ) / 64

/-- The equally spaced eight-exposure schedule from all ordered addresses is normalized,
has nonnegative cosine score at every phase, and attains the sharp origin share. -/
theorem eight_exposure_schedule_attains :
    (∑ k ∈ Finset.range (7+1), eightExposureWeight k) = 1 ∧
      (∀ θ, 0 ≤ commonLiftScore 7 eightExposureWeight θ) ∧
      eightExposureWeight 0 = 1/8 := by
  have counts (d : Fin 8) :
      eightExposureWeight d.val = ((![8,14,12,10,8,6,4,2] : Fin 8 → ℕ) d : ℝ) / 64 := by
    unfold eightExposureWeight
    rw [eight_exposure_address_counts d]
  have weights (k : ℕ) (hk : k < 8) :
      eightExposureWeight k = ((![8,14,12,10,8,6,4,2] : Fin 8 → ℕ) ⟨k,hk⟩ : ℝ) / 64 :=
    counts ⟨k,hk⟩
  have w0 : eightExposureWeight 0 = 8/64 := by simpa using weights 0 (by decide)
  have w1 : eightExposureWeight 1 = 14/64 := by simpa using weights 1 (by decide)
  have w2 : eightExposureWeight 2 = 12/64 := by simpa using weights 2 (by decide)
  have w3 : eightExposureWeight 3 = 10/64 := by simpa using weights 3 (by decide)
  have w4 : eightExposureWeight 4 = 8/64 := by simpa using weights 4 (by decide)
  have w5 : eightExposureWeight 5 = 6/64 := by simpa using weights 5 (by decide)
  have w6 : eightExposureWeight 6 = 4/64 := by simpa using weights 6 (by decide)
  have w7 : eightExposureWeight 7 = 2/64 := by simpa using weights 7 (by decide)
  have mass : (∑ k ∈ Finset.range (7+1), eightExposureWeight k) = 1 := by
    norm_num [Finset.sum_range_succ, w0, w1, w2, w3, w4, w5, w6, w7]
  have origin : eightExposureWeight 0 = 1/8 := by rw [w0]; norm_num
  refine ⟨mass, ?_, origin⟩
  apply (common_lift_origin_equality 7 (by decide) eightExposureWeight mass (by norm_num; exact origin)).mpr
  intro k lower upper
  interval_cases k <;> norm_num [w1, w2, w3, w4, w5, w6, w7]

end D5.S3.Geometry.UnitQuaternions.Holonomy.PositiveLagFrameDesign
