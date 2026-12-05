/- GID: D5/S3/Analytic/ShiftedXiPoisson/NymanUniformFourthGap
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/NymanUniformFourthGap
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.Complex.Exponential]
   utility: none
   digest: Bound the normalized fourth-gap lattice error uniformly in the geometric rate. -/

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import D5.S3.Analytic.ShiftedXiPoisson.NymanSimplexEndpoint
import D5.S3.Analytic.ShiftedXiPoisson.NymanSimplexGapMass
import D5.S3.Analytic.ShiftedXiPoisson.NymanThreeGapSplitting

/-! The homogeneous lattice sum is a simplex integral of a power of an affine function.
The exact moment identity uses independent exponential coordinates and radial
factorization. Retaining the decaying fourth-coordinate weight in the difference
of powers gives a cutoff-uniform estimate.
-/

set_option autoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.NymanUniformFourthGap

open Real Set Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology

open NymanFiniteGapMovingDepth (positiveRemainder reciprocalProduct)
open NymanThreeGapSplitting (homogeneous_cons rate triangle simplexExp)
open NymanSimplexGapMass (weighted_exponential_integral_factorization)
open NymanFiniteScaleTail (tetrahedronAverage tetrahedronAverage_eq tetrahedronExp)
open NymanSimplexEndpoint (tetrahedronAverage_endpoint_limit)
open NymanCriticalPairing (positiveRemainder_perm)
open D5.S3.Geometry.AlphaGeometry.PositiveSimplexGeometryAndMixing
  (chart chart_castSucc chart_last)
open D5.S3.Quantum.Measurement.ConditionalSubentropyGuessingBound
  (simplexCoords simplexMeasure simplexCoords_eq_Ak simplexCoords_isCompact simplex_volume normalizedGamma_pow_moment)

private theorem expMeasure_one_pow_moment (k : ℕ) :
    (∫ x : ℝ, x ^ k ∂expMeasure 1) = (k.factorial : ℝ) := by
  simpa [expMeasure] using normalizedGamma_pow_moment 0 k

private theorem expMeasure_one_weighted_pow_integrable (a : ℝ) (k : ℕ) :
    Integrable (fun x : ℝ => (a * x) ^ k) (expMeasure 1) := by
  have h : Integrable (fun x : ℝ => x ^ k) (expMeasure 1) := by
    apply Integrable.of_integral_ne_zero
    rw [expMeasure_one_pow_moment]
    positivity
  simpa only [mul_pow] using h.const_mul (a ^ k)

private theorem weighted_exponential_pow (n : ℕ) (a : Fin n → ℝ) (k : ℕ) :
    Integrable (fun x : Fin n → ℝ => (∑ i, a i * x i) ^ k)
      (Measure.pi (fun _ => expMeasure 1)) ∧
    (∫ x : Fin n → ℝ, (∑ i, a i * x i) ^ k ∂Measure.pi (fun _ => expMeasure 1)) =
      (k.factorial : ℝ) * positiveRemainder (List.ofFn a) k 0 := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure (by norm_num)
  induction n generalizing k with
  | zero =>
    cases k <;> simp [positiveRemainder, reciprocalProduct]
  | succ n ih =>
    let μ := expMeasure 1
    let ν := Measure.pi (fun _ : Fin n => μ)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have he : MeasurePreserving e (Measure.pi (fun _ => μ)) (μ.prod ν) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0
    let b (i : Fin n) := a i.succ
    let L (x : Fin n → ℝ) := ∑ i, b i * x i
    let F (p : ℝ × (Fin n → ℝ)) := (a 0 * p.1 + L p.2) ^ k
    let term (j : ℕ) (p : ℝ × (Fin n → ℝ)) :=
      (a 0 * p.1) ^ j * (L p.2 ^ (k - j)) * (k.choose j : ℝ)
    have hcomp : (fun x : Fin (n + 1) → ℝ => (∑ i, a i * x i) ^ k) = F ∘ e := by
      funext x
      rw [Fin.sum_univ_succ]
      rfl
    have hF : F = fun p => ∑ j ∈ Finset.range (k + 1), term j p := by
      funext p
      exact add_pow _ _ _
    have hterm (j : ℕ) : Integrable (term j) (μ.prod ν) :=
      ((expMeasure_one_weighted_pow_integrable (a 0) j).mul_prod
        (ih b (k - j)).1).mul_const _
    rw [hcomp]
    constructor
    · apply he.integrable_comp_of_integrable
      rw [hF]
      exact integrable_finsetSum _ fun j _ => hterm j
    · change (∫ x, F (e x) ∂Measure.pi (fun _ => μ)) = _
      rw [he.integral_comp' F, hF, integral_finsetSum _ (fun j _ => hterm j),
        List.ofFn_succ, homogeneous_cons, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have hchoose : (k.choose j : ℝ) * j.factorial * (k - j).factorial = k.factorial := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjk
      have hright : (∫ x, L x ^ (k - j) ∂ν) =
          ((k - j).factorial : ℝ) * positiveRemainder (List.ofFn b) (k - j) 0 :=
        (ih b (k - j)).2
      dsimp only [term]
      rw [integral_mul_const,
        integral_prod_mul (fun x : ℝ => (a 0 * x) ^ j) (fun x => L x ^ (k - j)),
        hright]
      simp only [mul_pow, integral_const_mul, μ, expMeasure_one_pow_moment]
      linear_combination (a 0 ^ j * positiveRemainder (List.ofFn b) (k - j) 0) * hchoose

/-- The coordinate simplex integral of a power recovers the complete homogeneous polynomial. -/
private theorem positiveRemainder_eq_simplex_power (n k : ℕ) (a : Fin (n + 1) → ℝ) :
    positiveRemainder (List.ofFn a) k 0 =
      (((n + k).factorial : ℝ) / k.factorial) *
        ∫ x in simplexCoords (n + 1), (∑ i, a i * (chart (n := n + 1)) x i) ^ k := by
  have hfactor := weighted_exponential_integral_factorization n a
    (fun t => t ^ k) (fun t => t ^ k) (by fun_prop) (by fun_prop)
    (fun t _ z => mul_pow t z k)
  rw [(weighted_exponential_pow (n + 1) a k).2, normalizedGamma_pow_moment] at hfactor
  unfold simplexMeasure at hfactor
  rw [← simplexCoords_eq_Ak, integral_smul_measure] at hfactor
  simp only [Nat.add_sub_cancel, ENNReal.toReal_natCast, smul_eq_mul] at hfactor
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  have hk : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp [hn, hk] at hfactor ⊢
  linear_combination hfactor

/-- The exact affine power identity on the tetrahedron in coordinate volume. -/
private theorem positiveRemainder_four_eq_simplex_power (k : ℕ) (z₀ z₁ z₂ z₃ : ℝ) :
    positiveRemainder [z₀, z₁, z₂, z₃] k 0 =
      ((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3) *
        ∫ x : Fin 3 → ℝ in simplexCoords 4,
          (z₀ * x 0 + z₁ * x 1 + z₂ * x 2 + z₃ * (1 - (x 0 + x 1 + x 2))) ^ k := by
  let a : Fin 4 → ℝ := ![z₀, z₁, z₂, z₃]
  have ha : List.ofFn a = [z₀, z₁, z₂, z₃] := by
    simp [a, List.ofFn_succ]
  have hchart (x : Fin 3 → ℝ) :
      (∑ i, a i * chart (n := 4) x i) =
        z₀ * x 0 + z₁ * x 1 + z₂ * x 2 + z₃ * (1 - (x 0 + x 1 + x 2)) := by
    rw [Fin.sum_univ_castSucc, chart_last (m := 3)]
    simp [a, chart_castSucc, Fin.sum_univ_three]
  have hfactor : (((3 + k).factorial : ℝ) / k.factorial) =
      ((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3) := by
    rw [show 3 + k = ((k + 1) + 1) + 1 by omega]
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  simpa only [ha, hchart, hfactor] using positiveRemainder_eq_simplex_power 3 k a

private theorem normalized_pow_exp_error (k : ℕ) {u t B : ℝ}
    (hu₁ : -1 ≤ u) (hu₂ : u ≤ 1)
    (huAbs : |u| ≤ (B + t) / ((k : ℝ) + 1))
    (hku : ((k : ℝ) + 1) * u ≤ B - t) :
    |(1 + u) ^ (k + 1) - exp (((k : ℝ) + 1) * u)| ≤
      ((B + t) ^ 2 / ((k : ℝ) + 1)) * exp (B + 1 - t) := by
  have hpos : 0 < (k : ℝ) + 1 := by positivity
  have hbase : 1 + u ≤ exp u := by simpa [add_comm] using Real.add_one_le_exp u
  have hbase₀ : 0 ≤ 1 + u := by linarith
  have hu : |u| ≤ 1 := abs_le.mpr ⟨hu₁, hu₂⟩
  have hquad : |1 + u - exp u| ≤ u ^ 2 := by
    rw [abs_sub_comm]
    convert Real.abs_exp_sub_one_sub_id_le hu using 2
    ring
  have hsplit : exp (((k : ℝ) + 1) * u) = (exp u) ^ (k + 1) := by
    rw [← Nat.cast_succ, exp_nat_mul]
  have hpow : |(1 + u) ^ (k + 1) - (exp u) ^ (k + 1)| ≤
      |1 + u - exp u| * ((k : ℝ) + 1) * exp ((k : ℝ) * u) := by
    simpa only [abs_of_nonneg hbase₀, abs_of_pos (exp_pos u), max_eq_right hbase,
      Nat.add_sub_cancel, exp_nat_mul, Nat.cast_succ] using
      (abs_pow_sub_pow_le (a := 1 + u) (b := exp u) (n := k + 1))
  have ht : (k : ℝ) * u ≤ B + 1 - t := by nlinarith
  have hsize : |u| ^ 2 ≤ ((B + t) / ((k : ℝ) + 1)) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) huAbs _
  rw [sq_abs] at hsize
  calc
    _ ≤ |1 + u - exp u| * ((k : ℝ) + 1) * exp ((k : ℝ) * u) := by
      rw [hsplit]
      exact hpow
    _ ≤ u ^ 2 * ((k : ℝ) + 1) * exp ((k : ℝ) * u) := by
      gcongr
    _ ≤ ((B + t) / ((k : ℝ) + 1)) ^ 2 * ((k : ℝ) + 1) * exp (B + 1 - t) := by
      gcongr
    _ = _ := by field_simp

private theorem weighted_exp_difference {v w E K : ℝ}
    (hE : E / K ≤ 1) (herr : |v - w| ≤ E / K) :
    |exp v - exp w| ≤ exp w * (2 * (E / K)) := by
  have hx : exp v - exp w = exp w * (exp (v - w) - 1) := by
    rw [mul_sub, mul_one, ← exp_add]
    ring_nf
  rw [hx, abs_mul, abs_exp]
  gcongr
  exact (abs_exp_sub_one_le (herr.trans hE)).trans (by gcongr)

private theorem affineBarycentricPower_error (k : ℕ) (a x : Fin 3 → ℝ) {h r M : ℝ}
    (hx : ∀ i, 0 ≤ x i) (hh : 0 ≤ h) (hsum : ∑ i, x i = 1 - h)
    (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hM : 0 ≤ M) (ha : ∀ i, |a i| ≤ M)
    (hK₁ : 2 * M ≤ (k : ℝ) + 1) (hK₂ : M ^ 2 ≤ (k : ℝ) + 1) :
    let K := (k : ℝ) + 1
    let t := K * (1 - r) * h
    let S := ∑ i, x i * a i
    let Z := (∑ i, x i * exp (a i / K)) + h * r
    |Z ^ (k + 1) - exp (S - t)| ≤
      ((2 * M + t) ^ 2 + 2 * M ^ 2) / K * exp (2 * M + 1 - t) := by
  classical
  dsimp only
  set K := (k : ℝ) + 1 with hK
  set t := K * (1 - r) * h with ht
  set S := ∑ i, x i * a i with hS
  set Z := (∑ i, x i * exp (a i / K)) + h * r with hZ
  have hKpos : 0 < K := by rw [hK]; positivity
  have hsumle : ∑ i, x i ≤ 1 := by linarith
  have hh₁ : h ≤ 1 := by
    linarith [Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => hx i)]
  have ht₀ : 0 ≤ t := by rw [ht]; positivity
  have hae : ∀ i, |a i / K| ≤ 1 := by
    intro i
    rw [abs_div, abs_of_pos hKpos, div_le_iff₀ hKpos]
    simpa only [one_mul] using (ha i).trans (by linarith)
  let U := ∑ i, x i * (exp (a i / K) - 1)
  have hU : |U| ≤ 2 * M / K := by
    calc
      _ ≤ ∑ i, |x i * (exp (a i / K) - 1)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, x i * (2 * M / K) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul, abs_of_nonneg (hx i)]
        exact mul_le_mul_of_nonneg_left
          ((abs_exp_sub_one_le (hae i)).trans (by
            rw [abs_div, abs_of_pos hKpos, mul_div_assoc]
            gcongr
            exact ha i)) (hx i)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_of_le_one_left (by positivity) hsumle
  have hshift : Z - 1 = U - t / K := by
    dsimp [U]
    rw [hZ, ht, show K * (1 - r) * h / K = (1 - r) * h by field_simp]
    simp only [mul_sub, Finset.sum_sub_distrib, mul_one]
    rw [hsum]
    ring
  have hZ₀ : 0 ≤ Z := by
    rw [hZ]
    exact add_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hx i) (exp_nonneg _))
      (mul_nonneg hh hr)
  have hmax : K * (Z - 1) ≤ 2 * M - t := by
    rw [hshift, mul_sub, mul_div_cancel₀ _ hKpos.ne']
    exact sub_le_sub_right (by
      rw [mul_comm, ← le_div_iff₀ hKpos]
      exact (le_abs_self U).trans hU) _
  have hupper : Z - 1 ≤ 1 := by
    have hleft := (le_div_iff₀ hKpos).mpr (show (Z - 1) * K ≤ 2 * M - t by
      rw [mul_comm]
      exact hmax)
    have hright : (2 * M - t) / K ≤ 1 := by
      rw [div_le_iff₀ hKpos, one_mul]
      exact (sub_le_self _ ht₀).trans hK₁
    exact hleft.trans hright
  have habs : |Z - 1| ≤ (2 * M + t) / K := by
    rw [hshift, add_div]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (div_nonneg ht₀ hKpos.le)]
    exact add_le_add hU le_rfl
  have hpower := normalized_pow_exp_error k (u := Z - 1) (t := t) (B := 2 * M)
    (by linarith) hupper habs hmax
  rw [show 1 + (Z - 1) = Z by ring] at hpower
  have hSmax : S ≤ M := by
    calc
      _ ≤ ∑ i, x i * M := by
        exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          ((le_abs_self _).trans (ha i)) (hx i)
      _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_of_le_one_left hM hsumle
  have hrem : |K * (Z - 1) - (S - t)| ≤ M ^ 2 / K := by
    have heq : K * (Z - 1) - (S - t) =
        K * ∑ i, x i * (exp (a i / K) - 1 - a i / K) := by
      rw [hshift, mul_sub, mul_div_cancel₀ _ hKpos.ne']
      dsimp [U]
      simp only [mul_sub, Finset.sum_sub_distrib]
      have hterm : ∑ i, x i * (a i / K) = S / K := by
        rw [hS, div_eq_mul_inv, Finset.sum_mul]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      rw [hterm, mul_div_cancel₀ _ hKpos.ne']
      ring
    rw [heq, abs_mul, abs_of_pos hKpos]
    calc
      _ ≤ K * ∑ i, |x i * (exp (a i / K) - 1 - a i / K)| := by
        apply mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hKpos.le
      _ ≤ K * ∑ i, x i * (M / K) ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hKpos.le
        rw [abs_mul, abs_of_nonneg (hx i)]
        refine mul_le_mul_of_nonneg_left ((abs_exp_sub_one_sub_id_le (hae i)).trans ?_) (hx i)
        rw [← sq_abs, abs_div, abs_of_pos hKpos]
        gcongr
        exact ha i
      _ ≤ K * (M / K) ^ 2 := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) hsumle) hKpos.le
      _ = _ := by field_simp
  have hclose := weighted_exp_difference (v := K * (Z - 1)) (w := S - t)
    (show M ^ 2 / K ≤ 1 by rw [div_le_iff₀ hKpos, one_mul]; exact hK₂) hrem
  have hexp : exp (S - t) ≤ exp (2 * M + 1 - t) := exp_le_exp.mpr (by linarith)
  calc
    _ ≤ |Z ^ (k + 1) - exp (K * (Z - 1))| +
          |exp (K * (Z - 1)) - exp (S - t)| := abs_sub_le _ _ _
    _ ≤ ((2 * M + t) ^ 2 / K) * exp (2 * M + 1 - t) +
          exp (S - t) * (2 * (M ^ 2 / K)) := add_le_add hpower hclose
    _ ≤ ((2 * M + t) ^ 2 / K) * exp (2 * M + 1 - t) +
          exp (2 * M + 1 - t) * (2 * (M ^ 2 / K)) := by
      gcongr
    _ = _ := by ring

private theorem weighted_quadratic_exp_le (M t : ℝ) (ht : 0 ≤ t) :
    (((2 * M + t) ^ 2 + 2 * M ^ 2)) * exp (2 * M + 1 - t) ≤
      ((10 * M ^ 2 + 16) * exp (2 * M + 1)) * exp (-t / 2) := by
  have hpoly : (2 * M + t) ^ 2 + 2 * M ^ 2 ≤ 10 * M ^ 2 + 2 * t ^ 2 := by
    nlinarith [sq_nonneg (2 * M - t)]
  have h₁ : t ^ 2 ≤ 8 * exp (t / 2) := by
    nlinarith [quadratic_le_exp_of_nonneg (x := t / 2) (by positivity)]
  have h₂ : 1 ≤ exp (t / 2) := one_le_exp (by positivity)
  have hexp : (2 * M + 1 - t) + t / 2 = (2 * M + 1) + (-t / 2) := by ring
  calc
    _ ≤ (10 * M ^ 2 + 2 * t ^ 2) * exp (2 * M + 1 - t) :=
      mul_le_mul_of_nonneg_right hpoly (exp_nonneg _)
    _ ≤ (10 * M ^ 2 * exp (t / 2) + 16 * exp (t / 2)) * exp (2 * M + 1 - t) := by
      apply mul_le_mul_of_nonneg_right _ (exp_nonneg _)
      apply add_le_add
      · simpa only [mul_one] using mul_le_mul_of_nonneg_left h₂
          (show 0 ≤ 10 * M ^ 2 by positivity)
      · linarith
    _ = _ := by
      rw [← add_mul, mul_assoc, ← exp_add, add_comm (t / 2), hexp, exp_add]
      ring

private theorem zero_face_average_le_one {a : ℝ} (ha : 0 ≤ a) :
    tetrahedronAverage 0 0 0 (-a) ≤ 1 := by
  have hcompact := simplexCoords_isCompact 4
  have hcont : Continuous (tetrahedronExp 0 0 0 (-a)) := by
    unfold tetrahedronExp
    fun_prop
  have hconst : IntegrableOn (fun _ : Fin 3 → ℝ => (1 : ℝ)) (simplexCoords 4) :=
    continuous_const.continuousOn.integrableOn_compact hcompact
  have hle : ∀ x ∈ simplexCoords 4, tetrahedronExp 0 0 0 (-a) x ≤ 1 := by
    intro x hx
    rcases hx with ⟨_, hsum⟩
    rw [Fin.sum_univ_three] at hsum
    unfold tetrahedronExp
    simp only [mul_zero, add_zero, zero_add]
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hsum) (neg_nonpos.mpr ha)
  have h := setIntegral_mono_on (hcont.continuousOn.integrableOn_compact hcompact)
    hconst hcompact.measurableSet hle
  have hv : volume (simplexCoords 4) = (6 : ℝ≥0∞)⁻¹ := by
    simpa [Nat.factorial_succ] using simplex_volume 3
  have hc : (∫ _ : Fin 3 → ℝ in simplexCoords 4, (1 : ℝ)) = 1 / 6 := by
    rw [setIntegral_const, measureReal_def, hv, ENNReal.toReal_inv]
    norm_num
  rw [hc] at h
  rw [tetrahedronAverage_eq]
  linarith

private theorem zero_face_average_weighted_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℝ, 0 ≤ a →
      (1 + a) * tetrahedronAverage 0 0 0 (-(a / 2)) ≤ C := by
  let L : ℝ := 2 * (∫ u in triangle, simplexExp 0 0 0 u)
  have htop := tetrahedronAverage_endpoint_limit 0 0 0
  have he : ∀ᶠ a : ℝ in atTop, a * tetrahedronAverage 0 0 0 (-a) / 3 < L + 1 :=
    (tendsto_order.mp htop).2 _ (by dsimp [L]; linarith)
  rcases eventually_atTop.mp he with ⟨T, hT⟩
  let R : ℝ := max 1 (2 * T)
  have hR : 1 ≤ R := le_max_left _ _
  refine ⟨max (1 + R) (12 * (L + 1)), le_trans (by linarith) (le_max_left _ _), ?_⟩
  intro a ha
  by_cases hra : R ≤ a
  · have ht : T ≤ a / 2 := by
      linarith [(le_max_right (1 : ℝ) (2 * T)).trans hra]
    have hA : 0 ≤ tetrahedronAverage 0 0 0 (-(a / 2)) := by
      rw [tetrahedronAverage_eq]
      apply mul_nonneg (by norm_num)
      exact integral_nonneg fun _ => Real.exp_nonneg _
    have hlimit := hT (a / 2) ht
    calc
      _ ≤ (2 * a) * tetrahedronAverage 0 0 0 (-(a / 2)) :=
        mul_le_mul_of_nonneg_right (by linarith) hA
      _ = 12 * ((a / 2) * tetrahedronAverage 0 0 0 (-(a / 2)) / 3) := by ring
      _ ≤ 12 * (L + 1) := by linarith
      _ ≤ _ := le_max_right _ _
  · calc
      _ ≤ (1 + a) * 1 :=
        mul_le_mul_of_nonneg_left (zero_face_average_le_one (by positivity)) (by positivity)
      _ ≤ 1 + R := by linarith [not_le.mp hra]
      _ ≤ _ := le_max_left _ _

private noncomputable def uniformPower (a : Fin 3 → ℝ) (k : ℕ) (r : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  ((∑ i, x i * exp (a i / (k : ℝ))) + (1 - ∑ i, x i) * r) ^ k

private theorem uniformPower_continuous (a : Fin 3 → ℝ) (k : ℕ) (r : ℝ) :
    Continuous (uniformPower a k r) := by
  unfold uniformPower
  fun_prop

private theorem tetrahedron_with_fin_exp (a x : Fin 3 → ℝ) (l : ℝ) :
    tetrahedronExp (a 0) (a 1) (a 2) (-l) x =
      exp ((∑ i, x i * a i) - l * (1 - ∑ i, x i)) := by
  simp only [tetrahedronExp, Fin.sum_univ_three]
  congr 1
  ring

private theorem uniformPower_pointwise (a x : Fin 3 → ℝ) (k : ℕ) (r M : ℝ)
    (hk : 0 < k) (hr : 0 ≤ r) (hr' : r ≤ 1) (hM : 0 ≤ M)
    (ha : ∀ i, |a i| ≤ M) (hK₁ : 2 * M ≤ (k : ℝ)) (hK₂ : M ^ 2 ≤ (k : ℝ))
    (hx : x ∈ simplexCoords 4) :
    let l := (k : ℝ) * (1 - r)
    |uniformPower a k r x - tetrahedronExp (a 0) (a 1) (a 2) (-l) x| ≤
      ((10 * M ^ 2 + 16) * exp (2 * M + 1)) / k *
        tetrahedronExp 0 0 0 (-(l / 2)) x := by
  dsimp only
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [tetrahedron_with_fin_exp]
  let h : ℝ := 1 - ∑ i, x i
  let l : ℝ := (↑(k + 1) : ℝ) * (1 - r)
  let t : ℝ := l * h
  have hh : 0 ≤ h := sub_nonneg.mpr hx.2
  have ht : 0 ≤ t := by dsimp [t,l]; positivity
  simp only [Nat.cast_succ] at hK₁ hK₂
  have hKpos : 0 < (↑(k + 1) : ℝ) := by positivity
  have hsum : ∑ i, x i = 1 - h := by dsimp [h]; ring
  have hp := affineBarycentricPower_error k a x hx.1 hh hsum hr hr' hM ha hK₁ hK₂
  have hterm :
      tetrahedronExp 0 0 0 (-(l / 2)) x = exp (-t / 2) := by
    unfold tetrahedronExp
    simp only [mul_zero, add_zero, zero_add]
    dsimp [t, h]
    rw [Fin.sum_univ_three]
    congr 1
    ring
  have hp' : |uniformPower a (k + 1) r x -
        exp ((∑ i, x i * a i) - t)| ≤
      ((2 * M + t) ^ 2 + 2 * M ^ 2) / (↑(k + 1) : ℝ) * exp (2 * M + 1 - t) := by
    simpa only [uniformPower, h, l, t, Nat.cast_succ] using hp
  rw [hterm]
  refine hp'.trans ?_
  have he := div_le_div_of_nonneg_right (weighted_quadratic_exp_le M t ht) hKpos.le
  convert he using 1 <;> ring

private theorem exponentialSimplex_pointwise_bound (a x : Fin 3 → ℝ) {l M : ℝ}
    (hl : 0 ≤ l) (hM : 0 ≤ M) (ha : ∀ i, |a i| ≤ M) (hx : x ∈ simplexCoords 4) :
    tetrahedronExp (a 0) (a 1) (a 2) (-l) x ≤
      exp M * tetrahedronExp 0 0 0 (-(l / 2)) x := by
  have hS : (∑ i, x i * a i) ≤ M := by
    calc
      _ ≤ ∑ i, x i * M := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans (ha i)) (hx.1 i)
      _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_of_le_one_left hM hx.2
  have hh : 0 ≤ 1 - (∑ i, x i) := sub_nonneg.mpr hx.2
  have hh' : l / 2 * (1 - (∑ i, x i)) ≤ l * (1 - (∑ i, x i)) :=
    mul_le_mul_of_nonneg_right (by linarith) hh
  rw [tetrahedron_with_fin_exp a x l]
  have he : tetrahedronExp 0 0 0 (-(l / 2)) x =
      exp (-(l / 2 * (1 - ∑ i, x i))) := by
    unfold tetrahedronExp
    simp only [Fin.sum_univ_three, mul_zero, add_zero, zero_add, mul_neg]
    rw [mul_comm]
  rw [he, ← exp_add, exp_le_exp]
  linarith

private theorem uniformPower_le_exp (a x : Fin 3 → ℝ) (k : ℕ) {r M : ℝ}
    (hk : 0 < k) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hM : 0 ≤ M) (ha : ∀ i, |a i| ≤ M) (hx : x ∈ simplexCoords 4) :
    0 ≤ uniformPower a k r x ∧ uniformPower a k r x ≤ exp M := by
  let h : ℝ := 1 - ∑ i, x i
  have hN : 0 ≤ h := sub_nonneg.mpr hx.2
  have hK : 0 < (k : ℝ) := by exact_mod_cast hk
  have hZ : 0 ≤ (∑ i, x i * exp (a i / (k : ℝ))) + h * r :=
    add_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hx.1 i) (exp_nonneg _))
      (mul_nonneg hN hr)
  have hrE : r ≤ exp (M / (k : ℝ)) :=
    hr'.trans (one_le_exp (div_nonneg hM hK.le))
  have hsum :
      (∑ i, x i * exp (a i / (k : ℝ))) ≤ (∑ i, x i) * exp (M / (k : ℝ)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hx.1 i)
    exact exp_le_exp.mpr (div_le_div_of_nonneg_right ((le_abs_self _).trans (ha i)) hK.le)
  have hZE : (∑ i, x i * exp (a i / (k : ℝ))) + h * r ≤ exp (M / (k : ℝ)) := by
    calc
      _ ≤ (∑ i, x i) * exp (M / (k : ℝ)) + h * exp (M / (k : ℝ)) :=
        add_le_add hsum (mul_le_mul_of_nonneg_left hrE hN)
      _ = _ := by
        rw [← add_mul, show (∑ i, x i) + h = 1 by dsimp [h]; ring, one_mul]
  unfold uniformPower
  refine ⟨pow_nonneg hZ _, (pow_le_pow_left₀ hZ hZE _).trans_eq ?_⟩
  rw [← exp_nat_mul, mul_div_cancel₀ _ hK.ne']

private theorem tetrahedron_volume_real : (volume (simplexCoords 4)).toReal = 1 / 6 := by
  have hv : volume (simplexCoords 4) = (6 : ℝ≥0∞)⁻¹ := by
    simpa [Nat.factorial_succ] using simplex_volume 3
  rw [hv, ENNReal.toReal_inv]
  norm_num

private theorem uniformPower_integral_error (a : Fin 3 → ℝ) {M : ℝ}
    (hM : 0 ≤ M) (ha : ∀ i, |a i| ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (r : ℝ), 0 < k → 0 ≤ r → r ≤ 1 →
      let l := (k : ℝ) * (1 - r)
      (1 + l) * |(∫ x in simplexCoords 4, uniformPower a k r x) -
        (∫ x in simplexCoords 4, tetrahedronExp (a 0) (a 1) (a 2) (-l) x)| ≤ C / k := by
  obtain ⟨B, hB, hbound⟩ := zero_face_average_weighted_bound
  let R : ℝ := 1 + 2 * M + M ^ 2
  let C₁ : ℝ := (10 * M ^ 2 + 16) * exp (2 * M + 1)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  refine ⟨C₁ * B / 6 + R * (1 + R) * (exp M / 6), by positivity, ?_⟩
  intro k r hk hr hr'
  dsimp only
  set l := (k : ℝ) * (1 - r) with hl_def
  have hl : 0 ≤ l := by rw [hl_def]; positivity
  have hlk : l ≤ (k : ℝ) := by
    rw [hl_def]
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  have hK : 0 < (k : ℝ) := by exact_mod_cast hk
  let P := uniformPower a k r
  let E := tetrahedronExp (a 0) (a 1) (a 2) (-l)
  let Q := tetrahedronExp 0 0 0 (-(l / 2))
  have hs := simplexCoords_isCompact 4
  have hP : Continuous P := uniformPower_continuous _ _ _
  have hE : Continuous E := by dsimp [E]; unfold tetrahedronExp; fun_prop
  have hQ : Continuous Q := by dsimp [Q]; unfold tetrahedronExp; fun_prop
  have hPint : IntegrableOn P (simplexCoords 4) :=
    hP.continuousOn.integrableOn_compact hs
  have hEint : IntegrableOn E (simplexCoords 4) :=
    hE.continuousOn.integrableOn_compact hs
  have hQint : IntegrableOn Q (simplexCoords 4) :=
    hQ.continuousOn.integrableOn_compact hs
  have hrew : (∫ x in simplexCoords 4, P x) - (∫ x in simplexCoords 4, E x) =
      ∫ x in simplexCoords 4, (P x - E x) := (integral_sub hPint hEint).symm
  change (1 + l) * |(∫ x in simplexCoords 4, P x) -
    (∫ x in simplexCoords 4, E x)| ≤ _
  rw [hrew]
  have hins : IntegrableOn (fun x => |P x - E x|) (simplexCoords 4) :=
    (hP.sub hE).abs.continuousOn.integrableOn_compact hs
  rcases le_total R (k : ℝ) with hlarge | hsmall
  · have hloc : ∀ x ∈ simplexCoords 4, |P x - E x| ≤ C₁ / k * Q x := by
      intro x hx
      exact uniformPower_pointwise a x k r M hk hr hr' hM ha (by dsimp [R] at hlarge; nlinarith [sq_nonneg M])
        (by dsimp [R] at hlarge; nlinarith [sq_nonneg M]) hx
    have h := setIntegral_mono_on hins (hQint.const_mul (C₁ / k)) hs.measurableSet hloc
    rw [integral_const_mul] at h
    have hB' := hbound l hl
    rw [tetrahedronAverage_eq] at hB'
    change (1 + l) * (6 * (∫ x in simplexCoords 4, Q x)) ≤ B at hB'
    calc
      _ ≤ (1 + l) * (C₁ / k * (∫ x in simplexCoords 4, Q x)) :=
        mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans h) (by positivity)
      _ = C₁ / k / 6 * ((1 + l) * (6 * (∫ x in simplexCoords 4, Q x))) := by ring
      _ ≤ (C₁ * B / 6) / k := by
        convert mul_le_mul_of_nonneg_left hB' (show 0 ≤ C₁ / (k : ℝ) / 6 by positivity) using 1
        ring
      _ ≤ _ := div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hK.le
  · have hloc : ∀ x ∈ simplexCoords 4, |P x - E x| ≤ exp M := by
      intro x hx
      have hp := uniformPower_le_exp a x k hk hr hr' hM ha hx
      have he := exponentialSimplex_pointwise_bound a x hl hM ha hx
      have hq : Q x ≤ 1 := by
        dsimp [Q]
        unfold tetrahedronExp
        simp only [mul_zero, add_zero, zero_add]
        have hx' := hx.2
        rw [Fin.sum_univ_three] at hx'
        apply exp_le_one_iff.mpr
        exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx') (by linarith)
      have he₁ : E x ≤ exp M := he.trans (mul_le_of_le_one_right (exp_nonneg _) hq)
      have he₀ : 0 ≤ E x := exp_nonneg _
      apply abs_le.mpr
      constructor <;> linarith [hp.1, hp.2]
    have hc : IntegrableOn (fun _ : Fin 3 → ℝ => exp M) (simplexCoords 4) :=
      continuous_const.continuousOn.integrableOn_compact hs
    have h := setIntegral_mono_on hins hc hs.measurableSet hloc
    rw [setIntegral_const, measureReal_def, tetrahedron_volume_real, smul_eq_mul] at h
    have h1 : (1 + l) ≤ 1 + R := by linarith [hlk.trans hsmall]
    calc
      _ ≤ (1 + l) * (1 / 6 * exp M) :=
        mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans h) (by positivity)
      _ ≤ (1 + R) * (exp M / 6) := by
        rw [show 1 / 6 * exp M = exp M / 6 by ring]
        gcongr
      _ ≤ R * (1 + R) * (exp M / 6) / k := by
        apply (le_div_iff₀ hK).mpr
        have hh := mul_le_mul_of_nonneg_right hsmall (show 0 ≤ (1 + R) * (exp M / 6) by positivity)
        convert hh using 1 <;> ring
      _ ≤ _ := div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hK.le

private noncomputable def uniformNormalization (k : ℕ) : ℝ :=
  ((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3) / (k : ℝ) ^ 3

private theorem uniformNormalization_bounds (k : ℕ) (hk : 0 < k) :
    0 ≤ uniformNormalization k ∧
      uniformNormalization k ≤ 24 ∧ |uniformNormalization k - 1| ≤ 23 / (k : ℝ) := by
  have hK : 0 < (k : ℝ) := by exact_mod_cast hk
  have hK₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk
  let v : ℝ := 1 / (k : ℝ)
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hv' : v ≤ 1 := by dsimp [v]; exact div_le_one_of_le₀ hK₁ hK.le
  have h2 : v ^ 2 ≤ v := by
    simpa [pow_two] using mul_le_of_le_one_right hv hv'
  have h3 : v ^ 3 ≤ v := by
    rw [pow_succ v 2]
    exact (mul_le_of_le_one_right (sq_nonneg _) hv').trans h2
  have he : uniformNormalization k = 1 + 6 * v + 11 * v ^ 2 + 6 * v ^ 3 := by
    dsimp [uniformNormalization, v]
    field_simp
    ring
  have h3₀ : 0 ≤ v ^ 3 := pow_nonneg hv _
  rw [he]
  refine ⟨by positivity, by linarith, ?_⟩
  rw [abs_of_nonneg (by linarith [sq_nonneg v])]
  have h23 : 23 / (k : ℝ) = 23 * v := by dsimp [v]; ring
  rw [h23]
  linarith

private theorem weighted_exponential_integral_bound (a : Fin 3 → ℝ) {M : ℝ}
    (hM : 0 ≤ M) (ha : ∀ i, |a i| ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℝ, 0 ≤ l →
      (1 + l) * |∫ x in simplexCoords 4, tetrahedronExp (a 0) (a 1) (a 2) (-l) x| ≤ C := by
  obtain ⟨B, hB, hBbound⟩ := zero_face_average_weighted_bound
  refine ⟨exp M * B / 6, by positivity, ?_⟩
  intro l hl
  let E := tetrahedronExp (a 0) (a 1) (a 2) (-l)
  let Q := tetrahedronExp 0 0 0 (-(l / 2))
  have hE : Continuous E := by dsimp [E]; unfold tetrahedronExp; fun_prop
  have hQ : Continuous Q := by dsimp [Q]; unfold tetrahedronExp; fun_prop
  have hs := simplexCoords_isCompact 4
  have hEint : IntegrableOn E (simplexCoords 4) := hE.continuousOn.integrableOn_compact hs
  have hQint : IntegrableOn Q (simplexCoords 4) := hQ.continuousOn.integrableOn_compact hs
  have h := setIntegral_mono_on hEint (hQint.const_mul (exp M)) hs.measurableSet
    (fun x hx => exponentialSimplex_pointwise_bound a x hl hM ha hx)
  rw [integral_const_mul] at h
  have hB' := hBbound l hl
  rw [tetrahedronAverage_eq] at hB'
  change (1 + l) * (6 * (∫ x in simplexCoords 4, Q x)) ≤ B at hB'
  change (1 + l) * |∫ x in simplexCoords 4, E x| ≤ _
  rw [abs_of_nonneg (integral_nonneg fun _ => exp_nonneg _)]
  calc
    _ ≤ (1 + l) * (exp M * (∫ x in simplexCoords 4, Q x)) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = exp M / 6 * ((1 + l) * (6 * (∫ x in simplexCoords 4, Q x))) := by ring
    _ ≤ _ := by
      convert mul_le_mul_of_nonneg_left hB' (show 0 ≤ exp M / 6 by positivity) using 1
      ring

private theorem uniformPower_normalized_integral_error (a : Fin 3 → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (r : ℝ), 0 < k → 0 ≤ r → r ≤ 1 →
      let l := (k : ℝ) * (1 - r)
      (1 + l) * |uniformNormalization k * (∫ x in simplexCoords 4, uniformPower a k r x) -
        tetrahedronAverage (a 0) (a 1) (a 2) (-l) / 6| ≤ C / k := by
  let M : ℝ := ∑ i, |a i|
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have ha : ∀ i, |a i| ≤ M := fun i =>
    Finset.single_le_sum (f := fun j => |a j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  obtain ⟨C, hC, hCbound⟩ := uniformPower_integral_error a hM ha
  obtain ⟨D, hD, hDbound⟩ := weighted_exponential_integral_bound a hM ha
  refine ⟨24 * C + 23 * D, by positivity, ?_⟩
  intro k r hk hr hr'
  dsimp only
  set l := (k : ℝ) * (1 - r) with hl_def
  have hl : 0 ≤ l := by rw [hl_def]; positivity
  let P : ℝ := ∫ x in simplexCoords 4, uniformPower a k r x
  let E : ℝ := ∫ x in simplexCoords 4, tetrahedronExp (a 0) (a 1) (a 2) (-l) x
  let s := uniformNormalization k
  obtain ⟨hs, hs', hsδ⟩ := uniformNormalization_bounds k hk
  have hC' := hCbound k r hk hr hr'
  have hD' := hDbound l hl
  change (1 + l) * |P - E| ≤ C / k at hC'
  change (1 + l) * |E| ≤ D at hD'
  rw [tetrahedronAverage_eq]
  change (1 + l) * |s * P - 6 * E / 6| ≤ _
  rw [show 6 * E / 6 = E by ring,
    show s * P - E = s * (P - E) + (s - 1) * E by ring]
  calc
    _ ≤ (1 + l) * (|s * (P - E)| + |(s - 1) * E|) :=
      mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
    _ = s * ((1 + l) * |P - E|) + |s - 1| * ((1 + l) * |E|) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hs]
      ring
    _ ≤ 24 * (C / k) + (23 / (k : ℝ)) * D := by
      apply add_le_add
      · exact mul_le_mul hs' hC' (by positivity) (by norm_num)
      · exact mul_le_mul hsδ hD' (by positivity) (by positivity)
    _ = _ := by ring

/-- The uniform comparison for the zero-spectral-argument four-rate lattice sum. -/
theorem fourthGap_uniform_lattice_error (a : Fin 3 → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (r : ℝ), 0 < k → 0 ≤ r → r ≤ 1 →
      let lam := (k : ℝ) * (1 - r)
      (1 + lam) * |positiveRemainder [r, rate (a 0) k, rate (a 1) k, rate (a 2) k] k 0 /
        (k : ℝ) ^ 3 - tetrahedronAverage (a 0) (a 1) (a 2) (-lam) / 6| ≤ C / k := by
  obtain ⟨C, hC, hEstimate⟩ := uniformPower_normalized_integral_error a
  refine ⟨C, hC, ?_⟩
  intro k r hk hr hr'
  let tail := [rate (a 0) k, rate (a 1) k, rate (a 2) k]
  have hp : (r :: tail).Perm (tail ++ [r]) :=
    List.perm_append_comm (l₁ := [r]) (l₂ := tail)
  have hnonneg : ∀ x ∈ r :: tail, 0 ≤ x := by simp [tail, rate, hr, exp_nonneg]
  have hShift := positiveRemainder_perm hp hnonneg 0 le_rfl k
  have hPower (x : Fin 3 → ℝ) :
      ((rate (a 0) k * x 0 + rate (a 1) k * x 1 + rate (a 2) k * x 2 +
          r * (1 - (x 0 + x 1 + x 2))) ^ k) = uniformPower a k r x := by
    simp only [uniformPower, Fin.sum_univ_three, rate]
    congr 1
    ring
  have h := positiveRemainder_four_eq_simplex_power k (rate (a 0) k) (rate (a 1) k)
    (rate (a 2) k) r
  simp only [hPower] at h
  change positiveRemainder [r, rate (a 0) k, rate (a 1) k, rate (a 2) k] k 0 =
    positiveRemainder [rate (a 0) k, rate (a 1) k, rate (a 2) k, r] k 0 at hShift
  rw [hShift, h]
  simpa only [uniformNormalization, mul_div_right_comm] using hEstimate k r hk hr hr'

end D5.S3.Analytic.ShiftedXiPoisson.NymanUniformFourthGap
