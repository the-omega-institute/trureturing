/- GID: D5/S0/Certificates/KorskyTaylorCancellationRefutation
   generality: I
   mirror-B: D5/B/S0/Certificates/KorskyTaylorCancellationRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: [mathlib/module/Mathlib.Analysis.SpecialFunctions.Pow.Real, mathlib/module/Mathlib.Algebra.Polynomial.Roots]
   utility: kind=certified-instance; basis=refutes=gid:D5/S0/Certificates/KorskyTaylorCancellationRefutation.claim; result=D5/S0/Certificates/KorskyTaylorCancellationRefutation.result; claim=D5/S0/Certificates/KorskyTaylorCancellationRefutation.claim
   digest: The displayed Taylor-cancellation formula in Korsky's Conjecture 5.1 fails at d = k = 3. -/

/- proof_shape: content
   escape_witness: The cubic expansion with a controlled remainder and the shift-moment
   recurrence force the coefficient at order M^(-5) to be a negative weighted sum of squares
   after the first three moments vanish. The cubic witnesses are preregistered in #44756.
   admission_basis: escape-witness -/

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Int.Interval
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators

namespace D5.S0.Certificates.KorskyTaylorCancellationRefutation

noncomputable section

/-- The two nonlinear terms at the unshifted argument, with an eighth-order bound. -/
private theorem unshifted_error (v : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {X Y : ℝ}, 1 ≤ X → Y ^ 3 = X ^ 3 + v →
      |X ^ 8 * (Y - (X + v / (3 * X ^ 2) - v ^ 2 / (9 * X ^ 5)))| ≤ C := by
  let R : ℝ := 4 * |v| / 3
  let K : ℝ := R ^ 2 + R ^ 3 / 3
  have hR : 0 ≤ R := by dsimp [R]; positivity
  refine ⟨K * (2 * R) + R ^ 3 / 3, by dsimp [K]; positivity, ?_⟩
  intro X Y hX hcube
  have hXp : 0 < X := by linarith
  have hX0 : X ≠ 0 := hXp.ne'
  let t : ℝ := Y - X
  let b : ℝ := X ^ 2 * t
  let c : ℝ := v / 3
  have hfactor : t * (Y ^ 2 + X * Y + X ^ 2) = v := by
    dsimp [t]
    calc
      (Y - X) * (Y ^ 2 + X * Y + X ^ 2) = Y ^ 3 - X ^ 3 := by ring
      _ = v := by rw [hcube]; ring
  have hden : 3 * X ^ 2 / 4 ≤ Y ^ 2 + X * Y + X ^ 2 := by
    nlinarith [sq_nonneg (Y + X / 2)]
  have hden0 : 0 ≤ Y ^ 2 + X * Y + X ^ 2 :=
    (by positivity : 0 ≤ 3 * X ^ 2 / 4).trans hden
  have hb : |b| ≤ R := by
    have h := mul_le_mul_of_nonneg_left hden (abs_nonneg t)
    have habs : |t| * (Y ^ 2 + X * Y + X ^ 2) = |v| := by
      simpa only [abs_mul, abs_of_nonneg hden0] using congrArg abs hfactor
    rw [habs] at h
    dsimp [b, R]
    rw [abs_mul, abs_of_nonneg (sq_nonneg X)]
    linarith
  have hc : |c| ≤ R := by
    dsimp [c, R]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    linarith [abs_nonneg v]
  -- The cube equation in the scaled variable b = X² (Y - X).
  have heq : (b - c) * X ^ 3 = -b ^ 2 - b ^ 3 / (3 * X ^ 3) := by
    dsimp [b, c, t]
    field_simp
    linear_combination hcube
  have hX3 : 1 ≤ X ^ 3 := by
    simpa using (pow_le_pow_left₀ (by norm_num : 0 ≤ (1 : ℝ)) hX 3)
  have hb2 : |b| ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (abs_nonneg b) hb 2
  have hb3 : |b| ^ 3 ≤ R ^ 3 := pow_le_pow_left₀ (abs_nonneg b) hb 3
  have hb3div : |b ^ 3 / (3 * X ^ 3)| ≤ R ^ 3 / 3 := by
    have hX3pos : 0 < 3 * X ^ 3 := by positivity
    rw [abs_div, abs_pow, abs_of_pos hX3pos]
    apply (div_le_iff₀ hX3pos).2
    calc
      |b| ^ 3 ≤ R ^ 3 := hb3
      _ ≤ R ^ 3 / 3 * (3 * X ^ 3) := by
        calc
          R ^ 3 = R ^ 3 * 1 := by ring
          _ ≤ R ^ 3 * X ^ 3 := mul_le_mul_of_nonneg_left hX3 (by positivity)
          _ = _ := by ring
  have hfirst : |(b - c) * X ^ 3| ≤ K := by
    rw [heq, sub_eq_add_neg]
    calc
      |-(b ^ 2) + -(b ^ 3 / (3 * X ^ 3))| ≤ |b| ^ 2 + |b ^ 3 / (3 * X ^ 3)| := by
        rw [← abs_pow, ← abs_neg (b ^ 2), ← abs_neg (b ^ 3 / (3 * X ^ 3))]
        exact abs_add_le ..
      _ ≤ K := add_le_add hb2 hb3div
  have hsum : |b + c| ≤ 2 * R := by
    calc
      |b + c| ≤ |b| + |c| := abs_add_le b c
      _ ≤ 2 * R := by linarith
  have hsecond : X ^ 8 * (Y - (X + v / (3 * X ^ 2) - v ^ 2 / (9 * X ^ 5))) =
      -((b - c) * X ^ 3) * (b + c) - b ^ 3 / 3 := by
    calc
      _ = ((b - c) * X ^ 3 + c ^ 2) * X ^ 3 := by
        dsimp [b, c, t]
        field_simp
        ring
      _ = (-b ^ 2 - b ^ 3 / (3 * X ^ 3) + c ^ 2) * X ^ 3 := by rw [heq]
      _ = _ := by
        field_simp
        ring
  rw [hsecond, sub_eq_add_neg]
  calc
    |(-((b - c) * X ^ 3)) * (b + c) + -(b ^ 3 / 3)| ≤
        |(b - c) * X ^ 3| * |b + c| + |b| ^ 3 / 3 := by
      calc
        _ ≤ |(-((b - c) * X ^ 3)) * (b + c)| + |-(b ^ 3 / 3)| := abs_add_le ..
        _ = _ := by
          rw [abs_mul (-((b - c) * X ^ 3)), abs_neg ((b - c) * X ^ 3),
            abs_neg (b ^ 3 / 3), abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    _ ≤ K * (2 * R) + R ^ 3 / 3 :=
      add_le_add (mul_le_mul hfirst hsum (abs_nonneg _) (by dsimp [K]; positivity))
        (div_le_div_of_nonneg_right hb3 (by norm_num))

/-- The expansion through order `M⁻⁵` for a fixed shift and perturbation. -/
private def cubicApprox (u v M : ℝ) : ℝ :=
  M + u + v / (3 * M ^ 2) - 2 * v * u / (3 * M ^ 3) + v * u ^ 2 / M ^ 4 -
    (4 * v * u ^ 3 / 3 + v ^ 2 / 9) / M ^ 5

private theorem shift_error (u v M : ℝ) (hM : 2 * |u| + 2 ≤ M) :
    |M ^ 6 * ((M + u + v / (3 * (M + u) ^ 2) - v ^ 2 / (9 * (M + u) ^ 5)) -
      cubicApprox u v M)| ≤ 28 * (|v| / 3 * |u| ^ 4) + 992 * (v ^ 2 / 9 * |u|) := by
  have hMp : 0 < M := by linarith [abs_nonneg u]
  have hX : 0 < M + u := by linarith [neg_abs_le u, abs_nonneg u]
  let q : ℝ := 1 + u / M
  have hu_lower : -(1 / 2) ≤ u / M := by
    apply (le_div_iff₀ hMp).2
    linarith [neg_abs_le u]
  have hu_upper : u / M ≤ 1 / 2 := by
    apply (div_le_iff₀ hMp).2
    linarith [le_abs_self u]
  have hq_lower : 1 / 2 ≤ q := by dsimp [q]; linarith
  have hq_upper : q ≤ 3 / 2 := by dsimp [q]; linarith
  have hq_two : q ≤ 2 := by linarith
  have hqp : 0 < q := by linarith
  have hid : M ^ 6 * ((M + u + v / (3 * (M + u) ^ 2) - v ^ 2 / (9 * (M + u) ^ 5)) -
      cubicApprox u v M) =
      v / 3 * u ^ 4 * ((4 * q + 1) / q ^ 2) +
        v ^ 2 / 9 * u * ((q ^ 4 + q ^ 3 + q ^ 2 + q + 1) / q ^ 5) := by
    dsimp [cubicApprox, q]
    have hM0 := hMp.ne'
    have hX0 := hX.ne'
    field_simp
    ring
  have htwo : |(4 * q + 1) / q ^ 2| ≤ 28 := by
    have hq2 : (1 / 2 : ℝ) ^ 2 ≤ q ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hq_lower 2
    rw [abs_of_nonneg (by positivity)]
    apply (div_le_iff₀ (by positivity)).2
    linarith
  have hfive : |(q ^ 4 + q ^ 3 + q ^ 2 + q + 1) / q ^ 5| ≤ 992 := by
    have hq2 := pow_le_pow_left₀ hqp.le hq_two 2
    have hq3 := pow_le_pow_left₀ hqp.le hq_two 3
    have hq4 := pow_le_pow_left₀ hqp.le hq_two 4
    have hq5 : (1 / 2 : ℝ) ^ 5 ≤ q ^ 5 :=
      pow_le_pow_left₀ (by norm_num) hq_lower 5
    rw [abs_of_nonneg (by positivity)]
    apply (div_le_iff₀ (by positivity)).2
    linarith
  have hfirst : |v / 3 * u ^ 4| = |v| / 3 * |u| ^ 4 := by
    rw [abs_mul, abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  have hsecond : |v ^ 2 / 9 * u| = v ^ 2 / 9 * |u| := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ v ^ 2 / 9)]
  rw [hid]
  calc
    _ ≤ |(v / 3 * u ^ 4) * ((4 * q + 1) / q ^ 2)| +
        |(v ^ 2 / 9 * u) * ((q ^ 4 + q ^ 3 + q ^ 2 + q + 1) / q ^ 5)| := abs_add_le ..
    _ = (|v| / 3 * |u| ^ 4) * |(4 * q + 1) / q ^ 2| +
        (v ^ 2 / 9 * |u|) * |(q ^ 4 + q ^ 3 + q ^ 2 + q + 1) / q ^ 5| := by
      rw [abs_mul (v / 3 * u ^ 4) _, abs_mul (v ^ 2 / 9 * u) _, hfirst, hsecond]
    _ ≤ (|v| / 3 * |u| ^ 4) * 28 + (v ^ 2 / 9 * |u|) * 992 :=
      add_le_add
        (mul_le_mul_of_nonneg_left htwo (by positivity))
        (mul_le_mul_of_nonneg_left hfive (by positivity))
    _ = _ := by ring

private theorem positive_error (u v : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {M Y : ℝ}, 2 * |u| + 2 ≤ M → Y ^ 3 = (M + u) ^ 3 + v →
      |M ^ 6 * (Y - cubicApprox u v M)| ≤ C := by
  obtain ⟨K, hK, hK_bound⟩ := unshifted_error v
  let S : ℝ := 28 * (|v| / 3 * |u| ^ 4) + 992 * (v ^ 2 / 9 * |u|)
  refine ⟨64 * K + S, by dsimp [S]; positivity, ?_⟩
  intro M Y hM hcube
  let X : ℝ := M + u
  have hM0 : 0 ≤ M := by linarith [abs_nonneg u]
  have hX : 1 ≤ X := by dsimp [X]; linarith [neg_abs_le u, abs_nonneg u]
  have hXp : 0 < X := by linarith
  have hMX : M ≤ 2 * X := by dsimp [X]; linarith [neg_abs_le u]
  have hratio : M ^ 6 / X ^ 8 ≤ 64 := by
    apply (div_le_iff₀ (by positivity : 0 < X ^ 8)).2
    calc
      M ^ 6 ≤ (2 * X) ^ 6 := pow_le_pow_left₀ hM0 hMX 6
      _ = 64 * (X ^ 6 * 1) := by ring
      _ ≤ 64 * (X ^ 6 * X ^ 2) := by
        have hX2 : 1 ≤ X ^ 2 := by
          simpa using (pow_le_pow_left₀ (by norm_num : 0 ≤ (1 : ℝ)) hX 2)
        gcongr
      _ = _ := by ring
  let P : ℝ := X + v / (3 * X ^ 2) - v ^ 2 / (9 * X ^ 5)
  have hroot_bound : |M ^ 6 * (Y - P)| ≤ 64 * K := by
    have hid : M ^ 6 * (Y - P) = (M ^ 6 / X ^ 8) * (X ^ 8 * (Y - P)) := by
      have hX0 := hXp.ne'
      field_simp
    rw [hid, abs_mul, abs_of_nonneg (by positivity : 0 ≤ M ^ 6 / X ^ 8)]
    exact mul_le_mul hratio (hK_bound hX hcube) (abs_nonneg _) (by norm_num)
  calc
    |M ^ 6 * (Y - cubicApprox u v M)| =
        |M ^ 6 * (Y - P) + M ^ 6 * (P - cubicApprox u v M)| := by
      congr 1
      ring
    _ ≤ |M ^ 6 * (Y - P)| + |M ^ 6 * (P - cubicApprox u v M)| := abs_add_le ..
    _ ≤ 64 * K + S := add_le_add hroot_bound (shift_error u v M hM)

/-- A two-sided sixth-order error bound for any real solution of the cube equation. -/
private theorem shifted_error (u v : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {M Y : ℝ}, 2 * |u| + 2 ≤ |M| →
      Y ^ 3 = (M + u) ^ 3 + v → |M ^ 6 * (Y - cubicApprox u v M)| ≤ C := by
  obtain ⟨Cpos, hCpos, hpos⟩ := positive_error u v
  obtain ⟨Cneg, _, hneg⟩ := positive_error (-u) (-v)
  refine ⟨max Cpos Cneg, hCpos.trans (le_max_left ..), ?_⟩
  intro M Y hM hcube
  by_cases h : 0 ≤ M
  · rw [abs_of_nonneg h] at hM
    exact (hpos hM hcube).trans (le_max_left ..)
  · have hlt : M < 0 := lt_of_not_ge h
    rw [abs_of_neg hlt] at hM
    have hM' : 2 * |(-u)| + 2 ≤ -M := by simpa only [abs_neg] using hM
    have hcube' : (-Y) ^ 3 = (-M + -u) ^ 3 + -v := by
      linear_combination -hcube
    have hpoly : cubicApprox (-u) (-v) (-M) = -cubicApprox u v M := by
      have hM0 := hlt.ne
      unfold cubicApprox
      field_simp
      ring
    have herr : (-M) ^ 6 * (-Y - cubicApprox (-u) (-v) (-M)) =
        -(M ^ 6 * (Y - cubicApprox u v M)) := by rw [hpoly]; ring
    have hh := hneg hM' hcube'
    rw [herr, abs_neg] at hh
    exact hh.trans (le_max_right ..)

/-- The signed real cube root on the entire real line. -/
private def cubeRoot (x : ℝ) : ℝ :=
  if 0 ≤ x then x ^ (1 / 3 : ℝ) else -((-x) ^ (1 / 3 : ℝ))

private theorem cubeRoot_cube (x : ℝ) : cubeRoot x ^ 3 = x := by
  have hc (y : ℝ) (hy : 0 ≤ y) : (y ^ (1 / 3 : ℝ)) ^ 3 = y := by
    rw [← Real.rpow_mul_natCast hy]
    norm_num
  unfold cubeRoot
  split_ifs with h
  · exact hc x h
  · rw [show (-((-x) ^ (1 / 3 : ℝ))) ^ 3 = -(((-x) ^ (1 / 3 : ℝ)) ^ 3) by ring,
      hc (-x) (by linarith), neg_neg]

/-- The cube root is the unique real solution of the cube equation. -/
private theorem eq_cubeRoot {x y : ℝ} (hy : y ^ 3 = x) : y = cubeRoot x := by
  have h := cubeRoot_cube x
  have hfactor : (y - cubeRoot x) * (y ^ 2 + y * cubeRoot x + cubeRoot x ^ 2) = 0 := by
    linear_combination hy - h
  rcases mul_eq_zero.mp hfactor with heq | heq
  · exact sub_eq_zero.mp heq
  · apply sub_eq_zero.mp
    apply sq_eq_zero_iff.mp
    nlinarith [sq_nonneg (y + cubeRoot x / 2), sq_nonneg (y - cubeRoot x)]

private def moment {k : ℕ} (w u : Fin k → ℝ) (j : ℕ) : ℝ :=
  ∑ i, w i * u i ^ j

private def squareSum {k : ℕ} (A v : Fin k → ℝ) : ℝ :=
  ∑ i, A i * v i ^ 2

private def shiftPolynomial {k : ℕ} (u : Fin k → ℝ) : Polynomial ℝ :=
  ∏ i, (Polynomial.X - Polynomial.C (u i))

/-- The monic product over the shift indices gives this recurrence even when shifts coincide. -/
private theorem moment_recurrence {k : ℕ} (w u : Fin k → ℝ) (m : ℕ) :
    (∑ j ∈ Finset.range k, (shiftPolynomial u).coeff j * moment w u (m + j)) +
      moment w u (m + k) = 0 := by
  let p := shiftPolynomial u
  have hdeg : p.natDegree = k := by
    change (∏ i, (Polynomial.X - Polynomial.C (u i))).natDegree = k
    rw [Polynomial.natDegree_prod_of_monic Finset.univ _ (fun i _ => Polynomial.monic_X_sub_C (u i))]
    simp
  have hmonic : p.Monic := Polynomial.monic_prod_X_sub_C u Finset.univ
  have hlead : p.coeff k = 1 := hdeg ▸ hmonic.coeff_natDegree
  have heval (i : Fin k) :
      (∑ j ∈ Finset.range k, p.coeff j * u i ^ j) + u i ^ k = 0 := by
    have hroot : p.eval (u i) = 0 := by
      change (∏ a, (Polynomial.X - Polynomial.C (u a))).eval (u i) = 0
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    simpa [Polynomial.eval_eq_sum_range, hdeg, Finset.sum_range_succ, hlead] using hroot
  have hweighted (i : Fin k) :
      (∑ j ∈ Finset.range k, p.coeff j * (w i * u i ^ (m + j))) +
        w i * u i ^ (m + k) = 0 := by
    calc
      _ = (w i * u i ^ m) * ((∑ j ∈ Finset.range k, p.coeff j * u i ^ j) + u i ^ k) := by
        rw [mul_add, Finset.mul_sum]
        simp only [pow_add]
        congr 1
        · apply Finset.sum_congr rfl
          intro j _
          ring
        · ring
      _ = 0 := by rw [heval i, mul_zero]
  change (∑ j ∈ Finset.range k, p.coeff j * moment w u (m + j)) + moment w u (m + k) = 0
  calc
    _ = ∑ i, ((∑ j ∈ Finset.range k, p.coeff j * (w i * u i ^ (m + j))) +
        w i * u i ^ (m + k)) := by
      simp only [moment, Finset.mul_sum, Finset.sum_add_distrib]
      rw [Finset.sum_comm]
    _ = 0 := Finset.sum_eq_zero fun i _ => hweighted i

private theorem moment_eq_zero_of_initial {k : ℕ} (w u : Fin k → ℝ)
    (h : ∀ j < k, moment w u j = 0) (j : ℕ) : moment w u j = 0 := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hj : j < k
    · exact h j hj
    · have hsplit : j - k + k = j := Nat.sub_add_cancel (Nat.le_of_not_gt hj)
      have hsum : (∑ b ∈ Finset.range k,
          (shiftPolynomial u).coeff b * moment w u (j - k + b)) = 0 := by
        apply Finset.sum_eq_zero
        intro b hb
        rw [ih (j - k + b) (by have := Finset.mem_range.mp hb; omega), mul_zero]
      simpa [hsum, hsplit] using moment_recurrence w u (j - k)

private theorem perturbations_eq_zero_of_squareSum {k : ℕ} {A v : Fin k → ℝ}
    (hA : ∀ i, 0 < A i) (h : squareSum A v = 0) : ∀ i, v i = 0 := by
  intro i
  have hterm : A i * v i ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hA j).le (sq_nonneg _))).mp
      h i (Finset.mem_univ i)
  have hv := (mul_eq_zero.mp hterm).resolve_left (hA i).ne'
  exact (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp hv

/-- The coefficient multiplying the moment of order `j` at order `M^(-(d-1+j))`. -/
private def linearFactor (d j : ℕ) : ℝ :=
  (d : ℝ)⁻¹ * (-1 : ℝ) ^ j * (Nat.choose (d - 2 + j) j : ℝ)

/-- The coefficient of the quadratic perturbation at order `M^(-(2*d-1))`. -/
private def quadraticFactor (d : ℕ) : ℝ :=
  (d : ℝ)⁻¹ * ((d : ℝ)⁻¹ - 1) / 2

/-- The coefficient at order `M^(-(d-1+j))` for `j ≤ d`. -/
private def taylorCoefficient {k : ℕ} (d : ℕ) (A u v : Fin k → ℝ) (j : ℕ) : ℝ :=
  linearFactor d j * moment (A * v) u j +
    if j = d then quadraticFactor d * squareSum A v else 0

private theorem linearFactor_ne_zero {d : ℕ} (hd : 2 ≤ d) (j : ℕ) : linearFactor d j ≠ 0 := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hchoose : 0 < (Nat.choose (d - 2 + j) j : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_left j (d - 2))
  exact mul_ne_zero (mul_ne_zero (inv_ne_zero hdR.ne') (pow_ne_zero _ (by norm_num)))
    hchoose.ne'

private theorem quadraticFactor_ne_zero {d : ℕ} (hd : 2 ≤ d) : quadraticFactor d ≠ 0 := by
  have hdR : 1 < (d : ℝ) := by exact_mod_cast (show 1 < d by omega)
  have hinv : (d : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hdR
  have hpos : 0 < (d : ℝ) := by linarith
  exact div_ne_zero (mul_ne_zero (inv_ne_zero hpos.ne') (sub_ne_zero.mpr hinv.ne))
    (by norm_num)

/-- Vanishing through the first quadratic contribution kills all the perturbations. -/
private theorem perturbations_eq_zero_of_taylor_block {d k : ℕ} (hd : 2 ≤ d) (hkd : k ≤ d)
    {A u v : Fin k → ℝ} (hA : ∀ i, 0 < A i)
    (hvanish : ∀ j ≤ d, taylorCoefficient d A u v j = 0) : ∀ i, v i = 0 := by
  have hinitial (j : ℕ) (hj : j < k) : moment (A * v) u j = 0 := by
    have hjd : j < d := lt_of_lt_of_le hj hkd
    have h := hvanish j hjd.le
    rw [taylorCoefficient, ite_eq_right hjd.ne, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (linearFactor_ne_zero hd j)
  have hm := moment_eq_zero_of_initial (A * v) u hinitial d
  have h := hvanish d le_rfl
  rw [taylorCoefficient, ite_eq_left rfl, hm, mul_zero, zero_add] at h
  exact perturbations_eq_zero_of_squareSum hA
    ((mul_eq_zero.mp h).resolve_left (quadraticFactor_ne_zero hd))

/-- The first `n` coefficients, evaluated at the inverse variable. -/
private def inversePolynomial (c : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, c j * x ^ j

private theorem inversePolynomial_succ (c : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    inversePolynomial c (n + 1) x = c 0 + x * inversePolynomial (fun j => c (j + 1)) n x := by
  unfold inversePolynomial
  rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero, mul_one, add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_succ]
  ring

private theorem abs_inversePolynomial_le (c : ℕ → ℝ) (n : ℕ) {x : ℝ}
    (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    |inversePolynomial c n x| ≤ ∑ j ∈ Finset.range n, |c j| := by
  unfold inversePolynomial
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [abs_mul, abs_of_nonneg (pow_nonneg hx j)]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hx hx1)

private theorem firstCoefficient_eq_zero {c : ℕ → ℝ} {C : ℝ} {n : ℕ}
    (h : ∀ B : ℝ, ∃ M : ℝ, B ≤ M ∧ 1 ≤ M ∧
      |inversePolynomial c (n + 1) M⁻¹| ≤ C * (M⁻¹) ^ (n + 1)) : c 0 = 0 := by
  by_contra hc
  have hpos : 0 < |c 0| := abs_pos.mpr hc
  let K := |C| + ∑ j ∈ Finset.range n, |c (j + 1)|
  obtain ⟨M, hM, hM1, herror⟩ := h ((K + 1) / |c 0|)
  have hMpos : 0 < M := zero_lt_one.trans_le hM1
  have hx : 0 < M⁻¹ := inv_pos.mpr hMpos
  have hx1 : M⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM1
  have hprefix : |inversePolynomial c (n + 1) M⁻¹| ≤ |C| * M⁻¹ := by
    refine herror.trans ?_
    have hp := pow_le_pow_of_le_one hx.le hx1 (show 1 ≤ n + 1 by omega)
    rw [pow_one] at hp
    exact mul_le_mul (le_abs_self C) hp (pow_nonneg hx.le _) (abs_nonneg C)
  have htail : |M⁻¹ * inversePolynomial (fun j => c (j + 1)) n M⁻¹| ≤
      M⁻¹ * (∑ j ∈ Finset.range n, |c (j + 1)|) := by
    rw [abs_mul, abs_of_pos hx]
    exact mul_le_mul_of_nonneg_left (abs_inversePolynomial_le _ _ hx.le hx1) hx.le
  have hsmall : |c 0| ≤ K * M⁻¹ := by
    calc
      |c 0| = |inversePolynomial c (n + 1) M⁻¹ -
          M⁻¹ * inversePolynomial (fun j => c (j + 1)) n M⁻¹| := by
        rw [inversePolynomial_succ, add_sub_cancel_right]
      _ ≤ |inversePolynomial c (n + 1) M⁻¹| +
          |M⁻¹ * inversePolynomial (fun j => c (j + 1)) n M⁻¹| := by
        simpa only [sub_eq_add_neg, abs_neg] using
          abs_add_le (inversePolynomial c (n + 1) M⁻¹)
            (-(M⁻¹ * inversePolynomial (fun j => c (j + 1)) n M⁻¹))
      _ ≤ K * M⁻¹ := by
        convert add_le_add hprefix htail using 1
        dsimp [K]
        ring
  have hupper := mul_le_mul_of_nonneg_right hsmall hMpos.le
  rw [mul_assoc, inv_mul_cancel₀ hMpos.ne', mul_one] at hupper
  have hlower := (div_le_iff₀ hpos).mp hM
  linarith

/-- An inverse-power polynomial bounded by the next power on an unbounded set has zero
coefficients. The same constant `C` works along the entire set. -/
private theorem coefficients_eq_zero_of_bounded_error {n : ℕ} {c : ℕ → ℝ} {C : ℝ}
    (h : ∀ B : ℝ, ∃ M : ℝ, B ≤ M ∧ 1 ≤ M ∧
      |inversePolynomial c n M⁻¹| ≤ C * (M⁻¹) ^ n) :
    ∀ j < n, c j = 0 := by
  induction n generalizing c with
  | zero =>
    intro j hj
    omega
  | succ n ih =>
    have h0 := firstCoefficient_eq_zero h
    have ht : ∀ B : ℝ, ∃ M : ℝ, B ≤ M ∧ 1 ≤ M ∧
        |inversePolynomial (fun j => c (j + 1)) n M⁻¹| ≤ C * (M⁻¹) ^ n := by
      intro B
      obtain ⟨M, hM, hM1, hbound⟩ := h B
      refine ⟨M, hM, hM1, ?_⟩
      have hx : 0 < M⁻¹ := inv_pos.mpr (zero_lt_one.trans_le hM1)
      rw [inversePolynomial_succ, h0, zero_add, abs_mul, abs_of_pos hx, pow_succ'] at hbound
      exact le_of_mul_le_mul_left (by simpa only [mul_left_comm C M⁻¹] using hbound) hx
    intro j hj
    cases j with
    | zero => exact h0
    | succ j => exact ih ht j (by omega)


private def affineCoefficients (a b : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then a else if j = 1 then b else 0

private theorem inversePolynomial_affine (a b x : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    inversePolynomial (affineCoefficients a b) n x = a + b * x := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 1 := ⟨n - 2, by omega⟩
  rw [inversePolynomial_succ, inversePolynomial_succ]
  simp [affineCoefficients, inversePolynomial]
  ring

private theorem inversePolynomial_sub (c b : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    inversePolynomial (fun j => c j - b j) n x =
      inversePolynomial c n x - inversePolynomial b n x := by
  simp only [inversePolynomial, sub_mul, Finset.sum_sub_distrib]

/-- The displayed asymptotic along an unbounded set of positive integers.
The coefficients of the affine polynomial are allowed to be arbitrary reals. -/
private def conjecturedFormula (F : ℝ → ℝ) (a b lam : ℝ) (e : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ B : ℝ, ∃ M : ℤ, B ≤ (M : ℝ) ∧ 1 ≤ (M : ℝ) ∧
    |F M - (a * M + b + lam * ((M : ℝ)⁻¹) ^ e)| ≤ C * ((M : ℝ)⁻¹) ^ (e + 1)

/-- Comparison with a claimed formula extracts all coefficients before its first correction. -/
private theorem coefficients_eq_affine_of_conjecturedFormula {F : ℝ → ℝ} {a b lam K T : ℝ}
    {e n : ℕ} (hn : 2 ≤ n) (hne : n ≤ e + 1)
    {c : ℕ → ℝ} (hExpansion : ∀ M : ℝ, T ≤ M → 1 ≤ M →
      |M⁻¹ * F M - inversePolynomial c n M⁻¹| ≤ K * (M⁻¹) ^ n)
    (hFormula : conjecturedFormula F a b lam e) :
    ∀ j < n, c j = (if j = 0 then a else if j = 1 then b else 0) := by
  obtain ⟨C, hC, hFormula⟩ := hFormula
  have h := coefficients_eq_zero_of_bounded_error
    (n := n) (c := fun j => c j - affineCoefficients a b j) (C := K + (C + |lam|)) ?_
  · intro j hj
    exact sub_eq_zero.mp (h j hj)
  intro B
  obtain ⟨M, hM, hM1, herror⟩ := hFormula (max B T)
  let x : ℝ := (M : ℝ)⁻¹
  have hMpos : 0 < (M : ℝ) := zero_lt_one.trans_le hM1
  have hx : 0 < x := inv_pos.mpr hMpos
  have hx1 : x ≤ 1 := inv_le_one_of_one_le₀ hM1
  have hxM : x * (M : ℝ) = 1 := inv_mul_cancel₀ hMpos.ne'
  have hExpansionM := hExpansion M ((le_max_right B T).trans hM) hM1
  have hscale := mul_le_mul_of_nonneg_left herror hx.le
  change x * |F M - (a * M + b + lam * x ^ e)| ≤ x * (C * x ^ (e + 1)) at hscale
  rw [← abs_of_pos hx, ← abs_mul] at hscale
  rw [abs_of_pos hx] at hscale
  have hrew : x * (F M - (a * M + b + lam * x ^ e)) =
      (x * F M - (a + b * x)) - lam * x ^ (e + 1) := by
    rw [pow_succ, mul_sub, mul_add, mul_add, mul_left_comm x a, hxM, mul_one]
    ring
  rw [hrew] at hscale
  have hnorm : |x * F M - (a + b * x)| ≤ (C + |lam|) * x ^ n := by
    have hnext : x ^ (e + 1) ≤ x ^ n := pow_le_pow_of_le_one hx.le hx1 hne
    have ht : |lam * x ^ (e + 1)| ≤ |lam| * x ^ n := by
      rw [abs_mul, abs_of_pos (pow_pos hx _)]
      exact mul_le_mul_of_nonneg_left hnext (abs_nonneg _)
    calc
      |x * F M - (a + b * x)| =
          |(x * F M - (a + b * x) - lam * x ^ (e + 1)) + lam * x ^ (e + 1)| := by
        rw [sub_add_cancel]
      _ ≤ |x * F M - (a + b * x) - lam * x ^ (e + 1)| + |lam * x ^ (e + 1)| :=
        abs_add_le ..
      _ ≤ C * x ^ n + |lam| * x ^ n := by
        refine add_le_add (hscale.trans ?_) ht
        rw [mul_left_comm x C]
        exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (pow_nonneg hx.le _) hx1).trans
          hnext) hC
      _ = _ := by ring
  refine ⟨M, (le_max_left B T).trans hM, hM1, ?_⟩
  change |inversePolynomial (fun j => c j - affineCoefficients a b j) n x| ≤
    (K + (C + |lam|)) * x ^ n
  rw [inversePolynomial_sub, inversePolynomial_affine a b x hn, add_mul]
  have hdiff : inversePolynomial c n x - (a + b * x) =
      -(x * F M - inversePolynomial c n x) + (x * F M - (a + b * x)) := by ring
  rw [hdiff]
  exact (abs_add_le ..).trans (by simpa only [abs_neg] using add_le_add hExpansionM hnorm)

/-- An eventually affine function has no fixed nonzero inverse-power correction
with an error one order smaller. -/
private theorem not_conjecturedFormula_of_eventually_affine {F : ℝ → ℝ} {a b lam T : ℝ}
    {e : ℕ} (hlam : lam ≠ 0) (hAffine : ∀ M ≥ T, F M = a * M + b) :
    ¬ conjecturedFormula F a b lam e := by
  rintro ⟨C, _, hFormula⟩
  have hlampos : 0 < |lam| := abs_pos.mpr hlam
  obtain ⟨M, hM, hM1, hbound⟩ := hFormula (max T ((C + 1) / |lam|))
  have hMpos : 0 < (M : ℝ) := zero_lt_one.trans_le hM1
  let x : ℝ := (M : ℝ)⁻¹
  have hx : 0 < x := inv_pos.mpr hMpos
  rw [hAffine M ((le_max_left _ _).trans hM)] at hbound
  change |a * M + b - (a * M + b + lam * x ^ e)| ≤ C * x ^ (e + 1) at hbound
  rw [sub_add_cancel_left, abs_neg, abs_mul, abs_of_pos (pow_pos hx _), pow_succ,
    ← mul_assoc, mul_right_comm C] at hbound
  have hc := le_of_mul_le_mul_right hbound (pow_pos hx e)
  have hupper := mul_le_mul_of_nonneg_right hc hMpos.le
  change |lam| * (M : ℝ) ≤ (C * (M : ℝ)⁻¹) * M at hupper
  rw [mul_assoc, inv_mul_cancel₀ hMpos.ne', mul_one] at hupper
  have hlower := (div_le_iff₀ hlampos).mp ((le_max_right T _).trans hM)
  linarith

/-- The actual weighted root sum on the positive tail of the base parameter. -/
private def rootSum {k : ℕ} (d : ℕ) (A u v : Fin k → ℝ) (M : ℝ) : ℝ :=
  ∑ i, A i * Real.rpow ((M + u i) ^ d + v i) ((d : ℝ)⁻¹)

private def rootExpansionCoefficients {k : ℕ} (d : ℕ) (A u v : Fin k → ℝ) (j : ℕ) : ℝ :=
  if j = 0 then ∑ i, A i
  else if j = 1 then ∑ i, A i * u i
  else if d ≤ j then taylorCoefficient d A u v (j - d)
  else 0

/-- Analytic input after dividing the root sum by `M`.
The last retained coefficient comes from order `M^(-(2*d-1))` before division. -/
private def hasRootTaylorBlock {k : ℕ} (d : ℕ) (A u v : Fin k → ℝ) : Prop :=
  ∃ K T : ℝ, 0 ≤ K ∧ ∀ M : ℝ, T ≤ M → 1 ≤ M →
    |M⁻¹ * rootSum d A u v M -
      inversePolynomial (rootExpansionCoefficients d A u v) (2 * d + 1) M⁻¹| ≤
      K * (M⁻¹) ^ (2 * d + 1)

private theorem rootSum_eq_affine_of_perturbations_eq_zero {d k : ℕ} (hd : d ≠ 0)
    {A u v : Fin k → ℝ} (hv : ∀ i, v i = 0) :
    ∃ T : ℝ, ∀ M ≥ T, rootSum d A u v M = (∑ i, A i) * M + ∑ i, A i * u i := by
  refine ⟨∑ i, |u i|, ?_⟩
  intro M hM
  rw [rootSum, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hu : -u i ≤ M := (neg_le_abs _).trans
    ((Finset.single_le_sum (fun j _ => abs_nonneg (u j)) (Finset.mem_univ i)).trans hM)
  have hroot : Real.rpow ((M + u i) ^ d) ((d : ℝ)⁻¹) = M + u i :=
    Real.pow_rpow_inv_natCast (by linarith) hd
  rw [hv i, add_zero, hroot, mul_add]

/-- The exact displayed formula is impossible for `3 ≤ k ≤ d`, given the indicated
Taylor bound for the actual roots. This theorem consumes that analytic input. -/
private theorem not_conjecturedFormula_of_taylorBlock {d k : ℕ} (hk : 3 ≤ k) (hkd : k ≤ d)
    {A u v : Fin k → ℝ} (hA : ∀ i, 0 < A i) (hTaylor : hasRootTaylorBlock d A u v)
    {a b lam : ℝ} (hlam : lam ≠ 0) :
    ¬ conjecturedFormula (rootSum d A u v) a b lam (d * k - 1) := by
  intro hFormula
  obtain ⟨K, T, _, hTaylor⟩ := hTaylor
  have hd : 2 ≤ d := by omega
  have hmul : d * 3 ≤ d * k := Nat.mul_le_mul_left d hk
  have hcoeff := coefficients_eq_affine_of_conjecturedFormula
    (n := 2 * d + 1) (by omega) (by omega) hTaylor hFormula
  have hvanish (j : ℕ) (hj : j ≤ d) : taylorCoefficient d A u v j = 0 := by
    have h := hcoeff (d + j) (by omega)
    simpa only [rootExpansionCoefficients, ite_eq_right (show d + j ≠ 0 by omega),
      ite_eq_right (show d + j ≠ 1 by omega), ite_eq_left (show d ≤ d + j by omega),
      show d + j - d = j by omega] using h
  have hv := perturbations_eq_zero_of_taylor_block hd hkd hA hvanish
  have ha : (∑ i, A i) = a := by
    simpa [rootExpansionCoefficients] using hcoeff 0 (by omega)
  have hb : (∑ i, A i * u i) = b := by
    simpa [rootExpansionCoefficients] using hcoeff 1 (by omega)
  obtain ⟨U, hU⟩ := rootSum_eq_affine_of_perturbations_eq_zero (by omega : d ≠ 0) hv
  rw [ha, hb] at hU
  exact not_conjecturedFormula_of_eventually_affine hlam hU hFormula

private theorem cubic_not_conjecturedFormula_of_taylorBlock {A u v : Fin 3 → ℝ}
    (hA : ∀ i, 0 < A i) (hTaylor : hasRootTaylorBlock 3 A u v)
    {a b lam : ℝ} (hlam : lam ≠ 0) :
    ¬ conjecturedFormula (rootSum 3 A u v) a b lam 8 :=
  not_conjecturedFormula_of_taylorBlock (by decide) (by decide) hA hTaylor hlam

private theorem cubic_prefix_eq {M : ℝ} (hM : M ≠ 0) (A u v : Fin 3 → ℝ) :
    inversePolynomial (rootExpansionCoefficients 3 A u v) 7 M⁻¹ =
      M⁻¹ * ∑ i, A i * cubicApprox (u i) (v i) M := by
  norm_num [inversePolynomial, Finset.sum_range_succ, rootExpansionCoefficients,
    taylorCoefficient, linearFactor, quadraticFactor, Nat.choose, cubicApprox, moment,
    squareSum, Fin.sum_univ_three]
  field_simp [hM]
  ring

private theorem cubic_hasRootTaylorBlock (A u v : Fin 3 → ℝ) (hA : ∀ i, 0 < A i) :
    hasRootTaylorBlock 3 A u v := by
  choose C hC hError using fun i : Fin 3 => shifted_error (u i) (v i)
  let threshold (i : Fin 3) : ℝ := 2 * |u i| + |v i| + 2
  have hThreshold (i : Fin 3) : 0 ≤ threshold i := by dsimp [threshold]; positivity
  refine ⟨∑ i, A i * C i, ∑ i, threshold i,
    Finset.sum_nonneg (fun i _ => mul_nonneg (hA i).le (hC i)), ?_⟩
  intro M hM hM1
  have hMpos : 0 < M := zero_lt_one.trans_le hM1
  let Y (i : Fin 3) := Real.rpow ((M + u i) ^ 3 + v i) ((3 : ℝ)⁻¹)
  have hEach (i : Fin 3) : |M ^ 6 * (Y i - cubicApprox (u i) (v i) M)| ≤ C i := by
    have hi : threshold i ≤ M :=
      (Finset.single_le_sum (fun j _ => hThreshold j) (Finset.mem_univ i)).trans hM
    have hAbs : 2 * |u i| + 2 ≤ |M| := by
      rw [abs_of_pos hMpos]
      dsimp [threshold] at hi
      linarith [abs_nonneg (v i)]
    have hBase : 1 + |v i| ≤ M + u i := by
      dsimp [threshold] at hi
      linarith [neg_abs_le (u i), abs_nonneg (u i)]
    have hBaseOne : 1 ≤ M + u i := by linarith [abs_nonneg (v i)]
    have hRadicand : 0 ≤ (M + u i) ^ 3 + v i := by
      have hp := le_self_pow₀ hBaseOne (show 3 ≠ 0 by decide)
      linarith [neg_abs_le (v i)]
    have hCube : Y i ^ 3 = (M + u i) ^ 3 + v i := by
      exact Real.rpow_inv_natCast_pow hRadicand (by decide : 3 ≠ 0)
    exact hError i hAbs hCube
  have hweighted : |∑ i, A i * (M ^ 6 * (Y i - cubicApprox (u i) (v i) M))| ≤
      ∑ i, A i * C i := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i _
    rw [abs_mul, abs_of_pos (hA i)]
    exact mul_le_mul_of_nonneg_left (hEach i) (hA i).le
  change |M⁻¹ * rootSum 3 A u v M -
    inversePolynomial (rootExpansionCoefficients 3 A u v) 7 M⁻¹| ≤
    (∑ i, A i * C i) * (M⁻¹) ^ 7
  rw [cubic_prefix_eq hMpos.ne']
  have hscale : M⁻¹ * rootSum 3 A u v M -
      M⁻¹ * ∑ i, A i * cubicApprox (u i) (v i) M =
      (M⁻¹) ^ 7 * ∑ i, A i * (M ^ 6 * (Y i - cubicApprox (u i) (v i) M)) := by
    change M⁻¹ * (∑ i, A i * Y i) - M⁻¹ * (∑ i, A i * cubicApprox (u i) (v i) M) = _
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    field_simp [hMpos.ne']
  rw [hscale, abs_mul, abs_of_pos (pow_pos (inv_pos.mpr hMpos) _), mul_comm]
  exact mul_le_mul_of_nonneg_right hweighted (pow_nonneg (inv_nonneg.mpr hMpos.le) _)

/-- For three cubes, the displayed formula in Conjecture 5.1 fails even with real parameters
and a real affine polynomial. -/
private theorem cubic_refutes_displayed_formula {A u v : Fin 3 → ℝ}
    (hA : ∀ i, 0 < A i) {a b lam : ℝ} (hlam : lam ≠ 0) :
    ¬ conjecturedFormula (rootSum 3 A u v) a b lam 8 :=
  cubic_not_conjecturedFormula_of_taylorBlock hA (cubic_hasRootTaylorBlock A u v hA) hlam

/-- The displayed formula in Conjecture 5.1 of arXiv:2605.27233v1, p. 8.
The set contains integers at which the real radicals are defined and an absolute
remainder bound holds. An even root is nonnegative and has nonnegative radicand.
An odd root is signed. An integer-valued affine polynomial has integer slope
and intercept, as is seen by evaluation at one and zero. -/
def claim : Prop :=
  ∀ d k : ℕ, 2 ≤ d → 1 ≤ k →
    ∃ A u v : Fin k → ℤ, (∀ i, 0 < A i) ∧
      ∃ (a b : ℤ) (lam C : ℝ), lam ≠ 0 ∧ 0 ≤ C ∧
        Set.Infinite {M : ℤ | M ≠ 0 ∧ ∃ y : Fin k → ℝ,
          (∀ i, y i ^ d = ((M : ℝ) + u i) ^ d + v i ∧
            (Even d → 0 ≤ ((M : ℝ) + u i) ^ d + v i ∧ 0 ≤ y i)) ∧
          |(∑ i, (A i : ℝ) * y i) -
            ((a : ℝ) * M + b + lam * ((M : ℝ)⁻¹) ^ (d * k - 1))| ≤
            C * (|(M : ℝ)|⁻¹) ^ (d * k)}

/-- On the positive tail, the unique real solution of the cube equation is
the positive-base power appearing in the Taylor estimate. -/
private theorem sum_eq_rootSum_of_cubes {A u v y : Fin 3 → ℝ} {M : ℝ}
    (hM : 1 + ∑ i, (|u i| + |v i|) ≤ M)
    (hy : ∀ i, y i ^ 3 = (M + u i) ^ 3 + v i) :
    (∑ i, A i * y i) = rootSum 3 A u v M := by
  unfold rootSum
  apply Finset.sum_congr rfl
  intro i _
  have hterm := Finset.single_le_sum
    (fun j _ => add_nonneg (abs_nonneg (u j)) (abs_nonneg (v j))) (Finset.mem_univ i)
  have hbase : 1 + |v i| ≤ M + u i := by linarith [neg_abs_le (u i)]
  have hpow := le_self_pow₀ (show 1 ≤ M + u i by linarith [abs_nonneg (v i)])
    (show 3 ≠ 0 by decide)
  have hrad : 0 ≤ (M + u i) ^ 3 + v i := by linarith [neg_abs_le (v i)]
  rw [eq_cubeRoot (hy i), cubeRoot, ite_eq_left hrad]
  norm_num

/-- The three-term cubic case refutes the universal Taylor-cancellation formula. -/
theorem result : Not claim := by
  intro h
  obtain ⟨A, u, v, hA, a, b, lam, C, hlam, hC, hInf⟩ := h 3 3 (by decide) (by decide)
  let A' : Fin 3 → ℝ := fun i => A i
  let u' : Fin 3 → ℝ := fun i => u i
  let v' : Fin 3 → ℝ := fun i => v i
  have hA' (i : Fin 3) : 0 < A' i := by
    change (0 : ℝ) < (A i : ℝ)
    exact_mod_cast hA i
  let s : Set ℤ := {M | M ≠ 0 ∧ ∃ y : Fin 3 → ℝ,
    (∀ i, y i ^ 3 = ((M : ℝ) + u' i) ^ 3 + v' i ∧
      (Even (3 : ℕ) → 0 ≤ ((M : ℝ) + u' i) ^ 3 + v' i ∧ 0 ≤ y i)) ∧
    |(∑ i, A' i * y i) - ((a : ℝ) * M + b + lam * ((M : ℝ)⁻¹) ^ 8)| ≤
      C * (|(M : ℝ)|⁻¹) ^ 9}
  change s.Infinite at hInf
  let T : ℝ := 1 + ∑ i, (|u' i| + |v' i|)
  have hT : 1 ≤ T := by
    dsimp [T]
    exact le_add_of_nonneg_right
      (Finset.sum_nonneg fun i _ => add_nonneg (abs_nonneg (u' i)) (abs_nonneg (v' i)))
  by_cases hAbove : BddAbove s
  · apply cubic_refutes_displayed_formula (u := fun i => -u' i) (v := fun i => -v' i)
      hA' (a := a) (b := -(b : ℝ)) (neg_ne_zero.mpr hlam)
    refine ⟨C, hC, ?_⟩
    intro B
    obtain ⟨N, hN⟩ := exists_int_ge (max B T)
    have hBelow : ¬ BddBelow s := fun hBelow => hInf (hBelow.finite_of_bddAbove hAbove)
    obtain ⟨M, hMs, hMN⟩ := not_bddBelow_iff.mp hBelow (-N)
    obtain ⟨_, y, hy, herror⟩ := hMs
    let X : ℤ := -M
    have hNX : (N : ℝ) ≤ (X : ℝ) := by
      exact_mod_cast (show N ≤ X by dsimp [X]; omega)
    have hTX := (le_max_right B T).trans (hN.trans hNX)
    have hX1 := hT.trans hTX
    have hXp : 0 < (X : ℝ) := zero_lt_one.trans_le hX1
    have hcast : (M : ℝ) = -(X : ℝ) := by simp [X]
    have hy' (i : Fin 3) : (-y i) ^ 3 = ((X : ℝ) + -u' i) ^ 3 + -v' i := by
      have hc := (hy i).1
      rw [hcast] at hc
      linear_combination -hc
    have hsum := sum_eq_rootSum_of_cubes (A := A') (u := fun i => -u' i) (v := fun i => -v' i)
      (y := fun i => -y i) (by simpa only [abs_neg] using hTX) hy'
    have hsum' : rootSum 3 A' (fun i => -u' i) (fun i => -v' i) X =
        -(∑ i, A' i * y i) := by
      rw [← hsum, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    refine ⟨X, (le_max_left B T).trans (hN.trans hNX), hX1, ?_⟩
    rw [hsum']
    calc
      _ = abs (-((∑ i, A' i * y i) -
          ((a : ℝ) * (-(X : ℝ)) + b + lam * ((-(X : ℝ))⁻¹) ^ 8))) := by
        rw [inv_neg]
        congr 1
        ring
      _ ≤ _ := by
        rw [abs_neg]
        simpa only [hcast, abs_neg, abs_of_pos hXp] using herror
  · apply cubic_refutes_displayed_formula (u := u') (v := v') hA'
      (a := a) (b := b) hlam
    refine ⟨C, hC, ?_⟩
    intro B
    obtain ⟨N, hN⟩ := exists_int_ge (max B T)
    obtain ⟨M, hMs, hNM⟩ := not_bddAbove_iff.mp hAbove N
    obtain ⟨_, y, hy, herror⟩ := hMs
    have hNM' : (N : ℝ) ≤ (M : ℝ) := by exact_mod_cast hNM.le
    have hTM := (le_max_right B T).trans (hN.trans hNM')
    have hM1 := hT.trans hTM
    refine ⟨M, (le_max_left B T).trans (hN.trans hNM'), hM1, ?_⟩
    have hsum := sum_eq_rootSum_of_cubes (A := A') hTM (fun i => (hy i).1)
    simpa only [hsum, abs_of_pos (zero_lt_one.trans_le hM1)] using herror

end

end D5.S0.Certificates.KorskyTaylorCancellationRefutation
