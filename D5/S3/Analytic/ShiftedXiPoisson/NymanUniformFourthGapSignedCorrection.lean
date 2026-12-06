/- GID: D5/S3/Analytic/ShiftedXiPoisson/NymanUniformFourthGapSignedCorrection
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/NymanUniformFourthGapSignedCorrection
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Bound the signed fourth-gap lattice remainder at every admissible scale. -/

import D5.S3.Analytic.ShiftedXiPoisson.NymanBoundedFourthGapCorrection

/-! # Uniform signed fourth-gap lattice correction -/

set_option autoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.NymanUniformFourthGapSignedCorrection

open scoped BigOperators

/-- Quadratic control of the power remainder when both bases share a cap. -/
private theorem power_taylor_cap (n : ℕ) {z t u : ℝ}
    (hz : 0 ≤ z) (ht : 0 ≤ t) (hzu : z ≤ u) (htu : t ≤ u) :
    |z ^ (n + 2) - t ^ (n + 2) - ((n : ℝ) + 2) * t ^ (n + 1) * (z - t)| ≤
      (((n : ℝ) + 2) * (n + 1) / 2) * (z - t) ^ 2 * u ^ n := by
  have hu : 0 ≤ u := hz.trans hzu
  induction n with
  | zero =>
    norm_num
    rw [show z ^ 2 - t ^ 2 - 2 * t * (z - t) = (z - t) ^ 2 by ring]
    rw [abs_of_nonneg (sq_nonneg (z - t))]
  | succ n ih =>
    push_cast
    have hrec :
        z ^ (n + 1 + 2) - t ^ (n + 1 + 2) - ((n : ℝ) + 1 + 2) * t ^ (n + 1 + 1) * (z - t) =
          z * (z ^ (n + 2) - t ^ (n + 2) - ((n : ℝ) + 2) * t ^ (n + 1) * (z - t)) +
            ((n : ℝ) + 2) * t ^ (n + 1) * (z - t) ^ 2 := by
      simp only [show n + 1 + 2 = (n + 2) + 1 by omega, pow_succ _ (n + 2),
        pow_succ _ (n + 1)]
      ring
    rw [hrec]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hz, abs_of_nonneg (by positivity :
      0 ≤ ((n : ℝ) + 2) * t ^ (n + 1) * (z - t)^2)]
    have htcap := pow_le_pow_left₀ ht htu (n + 1)
    have hfactor : 0 ≤ (((n : ℝ) + 2) * (n + 1) / 2) * (z - t) ^ 2 * u ^ n := by positivity
    calc
      _ ≤ u * ((((n : ℝ) + 2) * (n + 1) / 2) * (z - t) ^ 2 * u ^ n) +
          ((n : ℝ) + 2) * u ^ (n + 1) * (z - t) ^ 2 := by
        exact add_le_add (mul_le_mul hzu ih (abs_nonneg _) hu)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htcap (by positivity))
            (sq_nonneg _))
      _ = (((n : ℝ) + 1 + 2) * (n + 1 + 1) / 2) * (z - t) ^ 2 * u ^ (n + 1) := by
        rw [pow_succ u n]
        ring

open Real Finset

private theorem exp_taylor_bound (x : ℝ) (n : ℕ) :
    |exp x - ∑ m ∈ range n, x ^ m / m.factorial| ≤ |x| ^ n * exp |x| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (x : ℂ) n
  rw [Complex.norm_real, Real.norm_eq_abs] at h
  have he :
      Complex.exp (x : ℂ) - ∑ m ∈ range n, (x : ℂ) ^ m / (m.factorial : ℂ) =
        ((exp x - ∑ m ∈ range n, x ^ m / (m.factorial : ℝ) : ℝ) : ℂ) := by
    push_cast
    simp
  rw [he, Complex.norm_real, Real.norm_eq_abs] at h
  exact h

private theorem exp_linear_error (x : ℝ) :
    |exp x - (1 + x)| ≤ |x| ^ 2 * exp |x| := by
  simpa [Finset.sum_range_succ, add_comm] using exp_taylor_bound x 2

private theorem exp_quadratic_error (x : ℝ) :
    |exp x - (1 + x + x^2 / 2)| ≤ |x| ^ 3 * exp |x| := by
  simpa [Finset.sum_range_succ, Nat.factorial, Nat.reduceMul] using exp_taylor_bound x 3

private theorem exp_linear_difference (x : ℝ) :
    |exp x - 1| ≤ |x| * exp |x| := by
  simpa [Finset.sum_range_succ, pow_one] using exp_taylor_bound x 1

private theorem power_taylor_exp_cap {k : ℕ} (hk : 0 < k) {z a cap : ℝ}
    (hz : 0 ≤ z) (hzcap : z ≤ exp (cap / k)) (ha : a ≤ cap) (hcap : -1 ≤ cap / k) :
    |z ^ k - exp a - (k : ℝ) * exp (a - a / k) * (z - exp (a / k))| ≤
      (k : ℝ) ^ 2 * (z - exp (a / k)) ^ 2 * exp (cap + 2) := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hecap : exp (a / k) ≤ exp (cap / k) :=
    exp_le_exp.mpr (div_le_div_of_nonneg_right ha (by positivity))
  rcases k with _ | (_ | n)
  · simp at hk
  · simp only [Nat.zero_add, Nat.cast_one, div_one, pow_one, sub_self, exp_zero, one_mul, abs_zero]
    positivity
  · have hcast : ((n + 1 + 1 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
    let q := exp (a / (n + 1 + 1 : ℕ))
    let u := exp (cap / (n + 1 + 1 : ℕ))
    have hp := power_taylor_cap n (z := z) (t := q) (u := u)
      hz (exp_nonneg _) hzcap hecap
    have hq : q ^ (n + 2) = exp a := by
      dsimp [q]
      rw [← exp_nat_mul]
      congr 1
      rw [show n + 2 = n + 1 + 1 by omega]
      field_simp
    have hq' : q ^ (n + 1) = exp (a - a / (n + 1 + 1 : ℕ)) := by
      dsimp [q]
      rw [← exp_nat_mul]
      congr 1
      field_simp
      push_cast
      ring
    have hu : u ^ n ≤ exp (cap + 2) := by
      dsimp [u]
      rw [← exp_nat_mul, exp_le_exp]
      have he : (n : ℝ) * (cap / (n + 1 + 1 : ℕ)) = cap - 2 * (cap / (n + 1 + 1 : ℕ)) := by
        field_simp
        push_cast
        ring
      linarith
    rw [show n + 1 + 1 = n + 2 by omega, hq, hq'] at hp
    change |z ^ (n + 2) - exp a - ((n + 1 + 1 : ℕ) : ℝ) *
      exp (a - a / (n + 1 + 1 : ℕ)) * (z - q)| ≤
      ((n + 1 + 1 : ℕ) : ℝ) ^ 2 * (z - q) ^ 2 * exp (cap + 2)
    rw [hcast] at hp ⊢
    apply hp.trans
    refine mul_le_mul (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) hu (by positivity) (by positivity)
    nlinarith

private theorem quartic_exp_damping {w : ℝ} (hw : 0 ≤ w) :
    w ^ 4 ≤ 384 * exp (w / 2) := by
  have h := Real.sum_le_exp_of_nonneg (x := w / 2) (by positivity) 5
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  nlinarith [sq_nonneg w, pow_nonneg hw 3]

private theorem abs_power_exp_linear_error {k : ℕ} (hk : 0 < k)
    {z A Δ M t B C v : ℝ} (hz : 0 ≤ z) (htk : t ≤ k)
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hv : 1 ≤ v)
    (hcap : z ≤ exp ((M - t) / k)) (ha : A ≤ M - t)
    (ha1 : |A / (k : ℝ)| ≤ B) (ha2 : |A / (k : ℝ)| ≤ v / k)
    (hdelta : |Δ| ≤ C * v ^ 2)
    (hclose : |z - exp (A / (k : ℝ))| ≤ C * v ^ 2 / (k : ℝ) ^ 2)
    (hmatch : |z - exp (A / (k : ℝ)) - Δ / (k : ℝ) ^ 2| ≤ C * v ^ 3 / (k : ℝ) ^ 3) :
    |z ^ k - exp A * (1 + Δ / (k : ℝ))| ≤
      ((C ^ 2 * exp (M + 2) + 2 * C * exp (M + B)) * v ^ 4 * exp (-t)) / (k : ℝ) ^ 2 := by
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk
  let q := exp (A / (k : ℝ))
  let D := z - q
  have hshift : -1 ≤ (M - t) / (k : ℝ) := by rw [le_div_iff₀ hk0]; linarith
  have htaylor := power_taylor_exp_cap hk hz hcap ha hshift
  change |z ^ k - exp A - (k : ℝ) * exp (A - A / (k : ℝ)) * D| ≤ _ at htaylor
  have hD : D ^ 2 ≤ (C * v ^ 2 / (k : ℝ) ^ 2) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hclose 2
  have hp :
      |z ^ k - exp A - (k : ℝ) * exp (A - A / (k : ℝ)) * D| ≤
        (C ^ 2 * exp (M + 2) * v ^ 4 * exp (-t)) / (k : ℝ) ^ 2 := by
    refine htaylor.trans ?_
    calc
      _ ≤ (k : ℝ) ^ 2 * (C * v ^ 2 / (k : ℝ) ^ 2) ^ 2 * exp (M - t + 2) := by
        gcongr
      _ = _ := by
        rw [show M - t + 2 = (M + 2) + (-t) by ring, exp_add]
        field_simp
  have heA : exp A ≤ exp (M - t) := exp_le_exp.mpr ha
  have hneg : exp (-(A / (k : ℝ))) ≤ exp B := by
    exact exp_le_exp.mpr ((neg_le_abs _).trans ha1)
  have heDiff : |exp (-(A / (k : ℝ))) - 1| ≤ (v / (k : ℝ)) * exp B := by
    refine (exp_linear_difference _).trans ?_
    rw [abs_neg]
    exact mul_le_mul ha2 (exp_le_exp.mpr ha1) (by positivity) (by positivity)
  have hlin :
      |(k : ℝ) * exp (A - A / (k : ℝ)) * D - exp A * (Δ / (k : ℝ))| ≤
        (2 * C * exp (M + B) * v ^ 3 * exp (-t)) / (k : ℝ) ^ 2 := by
    have heq : (k : ℝ) * exp (A - A / (k : ℝ)) * D - exp A * (Δ / (k : ℝ)) =
        (k : ℝ) * exp A *
          (exp (-(A / (k : ℝ))) * (D - Δ / (k : ℝ) ^ 2) +
            (exp (-(A / (k : ℝ))) - 1) * (Δ / (k : ℝ) ^ 2)) := by
      rw [sub_eq_add_neg A, exp_add]
      field_simp
      ring
    rw [heq, abs_mul, abs_of_nonneg (mul_nonneg hk0.le (exp_nonneg _))]
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)).trans ?_
    rw [abs_mul (exp _), abs_mul (exp _ - 1), abs_of_pos (exp_pos _), abs_div Δ,
      abs_of_nonneg (sq_nonneg (k : ℝ))]
    calc
      _ ≤ (k : ℝ) * exp (M - t) *
          (exp B * (C * v ^ 3 / (k : ℝ) ^ 3) +
            (v / (k : ℝ)) * exp B * (C * v ^ 2 / (k : ℝ) ^ 2)) := by
        gcongr
      _ = _ := by
        rw [sub_eq_add_neg M, exp_add, exp_add M B]
        field_simp
        ring
  have hv₀ : 0 ≤ v := by linarith
  have hv34 : v ^ 3 ≤ v ^ 4 := by
    rw [pow_succ v 3]
    exact le_mul_of_one_le_right (by positivity) hv
  rw [show z ^ k - exp A * (1 + Δ / (k : ℝ)) =
      (z ^ k - exp A - (k : ℝ) * exp (A - A / (k : ℝ)) * D) +
        ((k : ℝ) * exp (A - A / (k : ℝ)) * D - exp A * (Δ / (k : ℝ))) by ring]
  refine (abs_add_le _ _).trans ((add_le_add hp hlin).trans ?_)
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  calc
    _ ≤ C ^ 2 * exp (M + 2) * v ^ 4 * exp (-t) +
      2 * C * exp (M + B) * v ^ 4 * exp (-t) := by gcongr
    _ = _ := by ring

open NymanBoundedFourthGapCorrection (sum_weighted_abs_le uniformNormalization_signed_bound)
open NymanUniformFourthGap (uniformPower uniformNormalization uniformNormalization_bounds)

/-- The signed affine-power error retains exponential decay in the fourth coordinate. -/
private theorem affine_power_signed_damped (a : Fin 3 → ℝ) {M : ℝ} (hM : 1 ≤ M)
    (ha : ∀ i, |a i| ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (lam : ℝ) (x : Fin 3 → ℝ), 0 < k →
      0 ≤ lam → lam ≤ (k : ℝ) → (∀ i, 0 ≤ x i) → (∑ i, x i) ≤ 1 →
      let slack := 1 - ∑ i, x i
      let leading := (∑ i, x i * a i) - lam * slack
      let correction := ((∑ i, x i * (a i)^2) - leading ^ 2) / 2
      |uniformPower a k (1 - lam / k) x - exp leading * (1 + correction / k)| ≤
        C / (k : ℝ) ^ 2 * exp (-(lam * slack) / 2) ∧
      exp leading ≤ C * exp (-(lam * slack) / 2) ∧
      |exp leading * correction| ≤ C * exp (-(lam * slack) / 2) := by
  let exponentCap := M * exp M
  let B := M + 1
  let D := 2 * exp B + 1
  let R := D ^ 2 * exp (exponentCap + 2) + 2 * D * exp (exponentCap + B)
  let W := 384 * exp (M / 2)
  have hM0 : 0 ≤ M := by linarith
  have hMC : M ≤ exponentCap := by
    dsimp [exponentCap]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (one_le_exp hM0) hM0
  have hD0 : 0 ≤ D := by dsimp [D]; positivity
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  have hW0 : 0 ≤ W := by dsimp [W]; positivity
  refine ⟨(R + exp M * (1 + D)) * W, by positivity, ?_⟩
  intro k lam x hk hlam hlamk hx hsum
  dsimp only
  let K := (k : ℝ)
  let h := 1 - ∑ i, x i
  let t := lam * h
  let v := M + t
  let A := (∑ i, x i * a i) - t
  let Q := ((∑ i, x i * (a i)^2) - A^2) / 2
  let z := (∑ i, x i * exp (a i / K)) + h * (1 - lam / K)
  have hk0 : 0 < K := by
    change 0 < (k : ℝ)
    exact_mod_cast hk
  have hk1 : 1 ≤ K := by
    change 1 ≤ (k : ℝ)
    exact_mod_cast hk
  have hh : 0 ≤ h := sub_nonneg.mpr hsum
  have hh1 : h ≤ 1 := sub_le_self _ (Finset.sum_nonneg fun i _ => hx i)
  have ht : 0 ≤ t := mul_nonneg hlam hh
  have htk : t ≤ K := (mul_le_of_le_one_right hlam hh1).trans hlamk
  have hv : 1 ≤ v := by dsimp [v]; linarith
  have hv0 : 0 ≤ v := by linarith
  have hMv : M ≤ v := le_add_of_nonneg_right ht
  have hs : |∑ i, x i * a i| ≤ M :=
    (sum_weighted_abs_le hx ha).trans (mul_le_of_le_one_left hM0 hsum)
  have haCap : A ≤ M - t := sub_le_sub_right ((le_abs_self _).trans hs) _
  have haAbs : |A| ≤ v := by
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg ht]
    exact add_le_add hs le_rfl
  have hav : |A / K| ≤ v / K := by
    rw [abs_div, abs_of_pos hk0]
    exact div_le_div_of_nonneg_right haAbs hk0.le
  have hvB : v / K ≤ B := by
    dsimp [v, B]
    rw [add_div]
    exact add_le_add (div_le_self hM0 hk1) ((div_le_one hk0).2 htk)
  have hz : 0 ≤ z := add_nonneg
    (Finset.sum_nonneg fun i _ => mul_nonneg (hx i) (exp_nonneg _))
    (mul_nonneg hh (sub_nonneg.mpr ((div_le_one hk0).2 hlamk)))
  have he₀ (i : Fin 3) : |a i / K| ≤ M / K := by
    rw [abs_div, abs_of_pos hk0]
    exact div_le_div_of_nonneg_right (ha i) hk0.le
  have he (i : Fin 3) : |a i / K| ≤ M := (he₀ i).trans (div_le_self hM0 hk1)
  have hzcap : z ≤ exp ((exponentCap - t) / K) := by
    have hExp (i : Fin 3) : exp (a i / K) ≤ 1 + exponentCap / K := by
      have hp := (exp_linear_difference (a i / K)).trans
        (mul_le_mul (he₀ i) (exp_le_exp.mpr (he i)) (by positivity) (by positivity))
      have hp' := (le_abs_self (exp (a i / K) - 1)).trans hp
      dsimp [exponentCap]
      linarith only [hp', show M / K * exp M = M * exp M / K by ring]
    calc
      _ ≤ (∑ i, x i * (1 + exponentCap / K)) + h * (1 - lam / K) :=
        add_le_add (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hExp i) (hx i)) le_rfl
      _ = 1 + (∑ i, x i) * (exponentCap / K) - t / K := by
        rw [← Finset.sum_mul]
        dsimp [h, t]
        ring
      _ ≤ 1 + (exponentCap - t) / K := by
        rw [sub_div]
        have hS := mul_le_of_le_one_left (show 0 ≤ exponentCap / K by dsimp [exponentCap]; positivity) hsum
        linarith only [hS]
      _ ≤ _ := by simpa only [add_comm _ (1 : ℝ)] using Real.add_one_le_exp ((exponentCap - t) / K)
  have hQ : |Q| ≤ D * v ^ 2 := by
    have hi : (∑ i, x i * (a i)^2) ≤ v ^ 2 := by
      calc
        _ ≤ ∑ i, x i * v ^ 2 := by
          apply Finset.sum_le_sum
          intro i _
          rw [← sq_abs (a i)]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ((ha i).trans hMv) 2) (hx i)
        _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_of_le_one_left (sq_nonneg _) hsum
    have hi0 : 0 ≤ ∑ i, x i * (a i)^2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hx i) (sq_nonneg _)
    have hA2 : A ^ 2 ≤ v ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) haAbs 2
    dsimp [Q]
    rw [abs_div, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
    refine (div_le_div_of_nonneg_right (abs_sub _ _) (by norm_num)).trans ?_
    rw [abs_of_nonneg hi0, abs_of_nonneg (sq_nonneg A)]
    have hD1 : 1 ≤ D := by dsimp [D]; linarith [exp_nonneg B]
    exact (show ((∑ i, x i * (a i)^2) + A ^ 2) / 2 ≤ v ^ 2 by linarith).trans
      (le_mul_of_one_le_left (sq_nonneg _) hD1)
  have hlin :
      |z - (1 + A / K)| ≤ exp B * (v / K) ^ 2 := by
    let e (i : Fin 3) := exp (a i / K) - (1 + a i / K)
    have heq : z - (1 + A / K) = ∑ i, x i * e i := by
      simp only [z, A, t, h, e, Fin.sum_univ_three]
      ring
    have hei (i : Fin 3) : |e i| ≤ exp B * (v / K) ^ 2 := by
      refine (exp_linear_error _).trans ?_
      have hb := (he₀ i).trans (div_le_div_of_nonneg_right hMv hk0.le)
      rw [mul_comm (exp B)]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hb 2)
        (exp_le_exp.mpr (hb.trans hvB)) (exp_nonneg _) (by positivity)
    rw [heq]
    exact (sum_weighted_abs_le hx hei).trans (mul_le_of_le_one_left (by positivity) hsum)
  have hquad :
      |z - (1 + A / K + (∑ i, x i * (a i)^2) / (2 * K^2))| ≤ exp B * (v / K) ^ 3 := by
    let e (i : Fin 3) := exp (a i / K) - (1 + a i / K + (a i / K)^2 / 2)
    have heq : z - (1 + A / K + (∑ i, x i * (a i)^2) / (2 * K^2)) =
        ∑ i, x i * e i := by
      simp only [z, A, t, h, e, Fin.sum_univ_three]
      field_simp
      ring
    have hei (i : Fin 3) : |e i| ≤ exp B * (v / K) ^ 3 := by
      refine (exp_quadratic_error _).trans ?_
      have hb := (he₀ i).trans (div_le_div_of_nonneg_right hMv hk0.le)
      rw [mul_comm (exp B)]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hb 3)
        (exp_le_exp.mpr (hb.trans hvB)) (exp_nonneg _) (by positivity)
    rw [heq]
    exact (sum_weighted_abs_le hx hei).trans (mul_le_of_le_one_left (by positivity) hsum)
  have hclose : |z - exp (A / K)| ≤ D * v ^ 2 / K ^ 2 := by
    have hE : |exp (A / K) - (1 + A / K)| ≤ exp B * (v / K) ^ 2 := by
      refine (exp_linear_error _).trans ?_
      rw [mul_comm (exp B)]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hav 2)
        (exp_le_exp.mpr (hav.trans hvB)) (exp_nonneg _) (by positivity)
    refine (abs_sub_le _ (1 + A / K) _).trans ?_
    rw [abs_sub_comm (1 + A / K)]
    refine (add_le_add hlin hE).trans ?_
    rw [← add_mul, mul_div_assoc, ← div_pow]
    exact mul_le_mul_of_nonneg_right (by dsimp [D]; linarith only []) (sq_nonneg _)
  have hmatch : |z - exp (A / K) - Q / K ^ 2| ≤ D * v ^ 3 / K ^ 3 := by
    have hE : |exp (A / K) - (1 + A / K + (A / K)^2 / 2)| ≤ exp B * (v / K) ^ 3 := by
      refine (exp_quadratic_error _).trans ?_
      rw [mul_comm (exp B)]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hav 3)
        (exp_le_exp.mpr (hav.trans hvB)) (exp_nonneg _) (by positivity)
    have heq : z - exp (A / K) - Q / K ^ 2 =
        (z - (1 + A / K + (∑ i, x i * (a i)^2) / (2 * K^2))) -
          (exp (A / K) - (1 + A / K + (A / K)^2 / 2)) := by
      dsimp [Q]
      field_simp
      ring
    rw [heq]
    refine (abs_sub _ _).trans ((add_le_add hquad hE).trans ?_)
    rw [← add_mul, mul_div_assoc, ← div_pow]
    exact mul_le_mul_of_nonneg_right (by dsimp [D]; linarith only []) (by positivity)
  have hp := abs_power_exp_linear_error hk hz htk hD0 (hM0.trans hMC) hv
    hzcap (haCap.trans (sub_le_sub_right hMC _)) (hav.trans hvB) hav hQ hclose hmatch
  have hv₂ : v ^ 2 ≤ v ^ 4 := by
    rw [show v ^ 4 = v ^ 2 * v ^ 2 by ring]
    exact le_mul_of_one_le_right (sq_nonneg _) (by nlinarith only [hv])
  have hv₄ : 1 ≤ v ^ 4 := one_le_pow₀ hv
  have hW : v ^ 4 * exp (-t) ≤ W * exp (-t / 2) := by
    refine (mul_le_mul_of_nonneg_right (quartic_exp_damping hv0) (exp_nonneg _)).trans_eq ?_
    rw [mul_assoc, ← exp_add]
    dsimp [v, W]
    rw [show (M + t) / 2 + -t = M / 2 + -t / 2 by ring, exp_add]
    ring
  change |z ^ k - exp A * (1 + Q / K)| ≤ _ ∧ exp A ≤ _ ∧ |exp A * Q| ≤ _
  have hc : R ≤ R + exp M * (1 + D) := le_add_of_nonneg_right (by positivity)
  have hc' : exp M ≤ R + exp M * (1 + D) := by
    nlinarith only [hR0, mul_nonneg (exp_nonneg M) hD0]
  have hc'' : exp M * D ≤ R + exp M * (1 + D) := by
    nlinarith only [hR0, exp_nonneg M]
  refine ⟨hp.trans ?_, ?_, ?_⟩
  · change R * v ^ 4 * exp (-t) / K ^ 2 ≤ _
    calc
      _ = R / K ^ 2 * (v ^ 4 * exp (-t)) := by ring
      _ ≤ ((R + exp M * (1 + D)) / K ^ 2) * (W * exp (-t / 2)) := by
        gcongr
      _ = _ := by ring
  · calc
      _ ≤ exp (M - t) := exp_le_exp.mpr haCap
      _ ≤ exp M * (v ^ 4 * exp (-t)) := by
        rw [sub_eq_add_neg M, exp_add]
        apply mul_le_mul_of_nonneg_left _ (exp_nonneg M)
        exact le_mul_of_one_le_left (exp_nonneg _) hv₄
      _ ≤ (R + exp M * (1 + D)) * (W * exp (-t / 2)) := by gcongr
      _ = _ := by ring
  · rw [abs_mul, abs_of_pos (exp_pos _)]
    calc
      _ ≤ exp (M - t) * (D * v ^ 2) :=
        mul_le_mul (exp_le_exp.mpr haCap) hQ (abs_nonneg _) (exp_nonneg _)
      _ ≤ (exp M * D) * (v ^ 4 * exp (-t)) := by
        rw [sub_eq_add_neg M, exp_add]
        calc
          _ ≤ exp M * exp (-t) * (D * v ^ 4) := by gcongr
          _ = _ := by ring
      _ ≤ (R + exp M * (1 + D)) * (W * exp (-t / 2)) := by gcongr
      _ = _ := by ring


open MeasureTheory
open NymanFiniteGapMovingDepth (positiveRemainder)
open NymanCriticalPairing (positiveRemainder_perm)
open NymanThreeGapSplitting (rate)
open NymanUniformFourthGap (positiveRemainder_four_eq_simplex_power uniformPower_continuous
  zero_face_average_weighted_bound)
open NymanFiniteScaleTail (tetrahedronExp tetrahedronAverage_eq)
open D5.S3.Quantum.Measurement.ConditionalSubentropyGuessingBound
  (simplexCoords simplexCoords_isCompact)

private theorem normalized_signed_damped {k : ℕ} (hk : 0 < k)
    {power leading correction C damping : ℝ}
    (hlead₀ : 0 ≤ leading) (hlead : leading ≤ C * damping)
    (hcorr : |leading * correction| ≤ C * damping)
    (hpower : |power - leading * (1 + correction / k)| ≤
      C / (k : ℝ) ^ 2 * damping) :
    |uniformNormalization k * power - leading * (1 + (6 + correction) / k)| ≤
      (64 * C) / (k : ℝ) ^ 2 * damping := by
  let s := uniformNormalization k
  obtain ⟨hs, hsBound, hsErr⟩ := uniformNormalization_bounds k hk
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk
  have hNorm := uniformNormalization_signed_bound k hk
  change |s - 1 - 6 / (k : ℝ)| ≤ _ at hNorm
  have hEq : s * power - leading * (1 + (6 + correction) / k) =
      s * (power - leading * (1 + correction / k)) +
        leading * (s - 1 - 6 / k) + (leading * correction) * ((s - 1) / k) := by ring
  change |s * power - _| ≤ _
  rw [hEq]
  refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl |>.trans ?_)
  rw [abs_mul s, abs_mul leading, abs_mul (leading * correction), abs_of_nonneg hs,
    abs_of_nonneg hlead₀, abs_div (s - 1), abs_of_pos hk0]
  have hS : |s - 1| / (k : ℝ) ≤ 23 / (k : ℝ)^2 := by
    convert div_le_div_of_nonneg_right hsErr hk0.le using 1
    rw [div_div, pow_two]
  calc
    _ ≤ 24 * (C / (k : ℝ)^2 * damping) + (C * damping) * (17 / (k : ℝ)^2) +
        (C * damping) * (23 / (k : ℝ)^2) := by
      apply add_le_add
      · exact add_le_add (mul_le_mul hsBound hpower (abs_nonneg _) (by norm_num))
          (mul_le_mul hlead hNorm (abs_nonneg _) (by linarith))
      · exact mul_le_mul hcorr hS (by positivity) (by linarith [abs_nonneg (leading * correction)])
    _ = _ := by ring

/-- The signed fourth-gap lattice expansion at zero spectral argument, with the
normal slack damping integrated uniformly through the two endpoint rates. -/
theorem fourthGap_uniform_lattice_signed_correction (a : Fin 3 → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (lam : ℝ), 0 < k →
      0 ≤ lam → lam ≤ (k : ℝ) →
      let r := 1 - lam / (k : ℝ)
      let linear := fun x : Fin 3 → ℝ => (∑ i, x i * a i) - lam * (1 - ∑ i, x i)
      let quadratic := fun x : Fin 3 → ℝ => ((∑ i, x i * (a i)^2) - (linear x)^2) / 2
      (1 + lam) *
        |positiveRemainder [r, rate (a 0) k, rate (a 1) k, rate (a 2) k] k 0 / (k : ℝ)^3 -
          ((∫ x in simplexCoords 4, exp (linear x)) +
           (∫ x in simplexCoords 4, exp (linear x) * (6 + quadratic x)) / (k : ℝ))| ≤
        C / (k : ℝ)^2 ∧
        (1 + lam) * (∫ x in simplexCoords 4,
          |uniformNormalization k * uniformPower a k r x -
            exp (linear x) * (1 + (6 + quadratic x) / (k : ℝ))|) ≤ C / (k : ℝ)^2 := by
  let M := 1 + ∑ i, |a i|
  have hsum : 0 ≤ ∑ i, |a i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hM : 1 ≤ M := by dsimp [M]; linarith
  have ha : ∀ i, |a i| ≤ M := by
    intro i
    have h := Finset.single_le_sum (f := fun j => |a j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    dsimp [M]
    linarith
  obtain ⟨C, hC, hbound⟩ := affine_power_signed_damped a hM ha
  obtain ⟨D, hD, hDamping⟩ := zero_face_average_weighted_bound
  let K := 64 * C
  refine ⟨K * D / 6, by dsimp [K]; positivity, ?_⟩
  intro k lam hk hlam hlamk
  dsimp only
  let r := 1 - lam / (k : ℝ)
  let F := fun x : Fin 3 → ℝ => (∑ i, x i * a i) - lam * (1 - ∑ i, x i)
  let Q := fun x : Fin 3 → ℝ => ((∑ i, x i * (a i)^2) - (F x)^2) / 2
  let P := fun x : Fin 3 → ℝ => uniformNormalization k * uniformPower a k r x
  let T := fun x : Fin 3 → ℝ => exp (F x) * (1 + (6 + Q x) / (k : ℝ))
  let E := fun x : Fin 3 → ℝ => exp (F x)
  let B := fun x : Fin 3 → ℝ => exp (F x) * (6 + Q x)
  let W := tetrahedronExp 0 0 0 (-(lam / 2))
  have hcompact := simplexCoords_isCompact 4
  have hWarp (x : Fin 3 → ℝ) : W x = exp (-(lam * (1 - ∑ i, x i)) / 2) := by
    simp only [W, tetrahedronExp, Fin.sum_univ_three, mul_zero, add_zero, zero_add]
    congr 1
    ring
  have hpoint : ∀ x ∈ simplexCoords 4, |P x - T x| ≤ (K / (k : ℝ)^2) * W x := by
    intro x hx
    have hcoords : (∀ i, 0 ≤ x i) ∧ (∑ i, x i) ≤ 1 := hx
    obtain ⟨hp, hF, hQ⟩ := hbound k lam x hk hlam hlamk hcoords.1 hcoords.2
    rw [hWarp]
    exact normalized_signed_damped hk (exp_nonneg _) hF hQ hp
  have hPint : IntegrableOn P (simplexCoords 4) :=
    ((uniformPower_continuous a k r).const_mul _).continuousOn.integrableOn_compact hcompact
  have hEint : IntegrableOn E (simplexCoords 4) := by
    have hc : Continuous E := by unfold E F; fun_prop
    exact hc.continuousOn.integrableOn_compact hcompact
  have hBint : IntegrableOn B (simplexCoords 4) := by
    have hc : Continuous B := by unfold B Q F; fun_prop
    exact hc.continuousOn.integrableOn_compact hcompact
  have hWint : IntegrableOn W (simplexCoords 4) := by
    have hc : Continuous W := by unfold W tetrahedronExp; fun_prop
    exact hc.continuousOn.integrableOn_compact hcompact
  have hT : T = fun x => E x + B x / (k : ℝ) := by
    funext x
    dsimp [T, E, B]
    ring
  have hTint : IntegrableOn T (simplexCoords 4) := by
    rw [hT]
    exact hEint.add (hBint.div_const _)
  have hTint_eq : (∫ x in simplexCoords 4, T x) =
      (∫ x in simplexCoords 4, E x) + (∫ x in simplexCoords 4, B x) / (k : ℝ) := by
    rw [hT, integral_add hEint (hBint.div_const _), integral_div]
  have hweight := hDamping lam hlam
  rw [tetrahedronAverage_eq] at hweight
  change (1 + lam) * (6 * ∫ x in simplexCoords 4, W x) ≤ D at hweight
  have hL1 : (1 + lam) * (∫ x in simplexCoords 4, |P x - T x|) ≤
      (K * D / 6) / (k : ℝ)^2 := by
    have hmajor : (∫ x in simplexCoords 4, |P x - T x|) ≤
        K / (k : ℝ)^2 * ∫ x in simplexCoords 4, W x := by
      calc
        _ ≤ ∫ x in simplexCoords 4, (K / (k : ℝ)^2) * W x :=
          setIntegral_mono_on (hPint.sub hTint).abs
            (hWint.const_mul _) hcompact.measurableSet hpoint
        _ = _ := integral_const_mul _ _
    calc
      _ ≤ (1 + lam) * (K / (k : ℝ)^2 * ∫ x in simplexCoords 4, W x) :=
        mul_le_mul_of_nonneg_left hmajor (by positivity)
      _ = (K / (k : ℝ)^2 / 6) * ((1 + lam) * (6 * ∫ x in simplexCoords 4, W x)) := by ring
      _ ≤ (K / (k : ℝ)^2 / 6) * D := mul_le_mul_of_nonneg_left hweight (by dsimp [K]; positivity)
      _ = _ := by ring
  have hint :
      (1 + lam) * |(∫ x in simplexCoords 4, P x) - (∫ x in simplexCoords 4, T x)| ≤
        (K * D / 6) / (k : ℝ)^2 := by
    rw [← integral_sub hPint hTint]
    refine (mul_le_mul_of_nonneg_left ?_ (show 0 ≤ 1 + lam by positivity)).trans hL1
    simpa only [Real.norm_eq_abs] using
      (norm_integral_le_integral_norm (μ := volume.restrict (simplexCoords 4)) (fun x => P x - T x))
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk
  have hr : 0 ≤ r := sub_nonneg.mpr ((div_le_one hk0).2 hlamk)
  let tail := [rate (a 0) k, rate (a 1) k, rate (a 2) k]
  have hp : (r :: tail).Perm (tail ++ [r]) :=
    List.perm_append_comm (l₁ := [r]) (l₂ := tail)
  have hnonneg : ∀ x ∈ r :: tail, 0 ≤ x := by simp [tail, rate, hr, exp_nonneg]
  have hperm := positiveRemainder_perm hp hnonneg 0 le_rfl k
  have hpow (x : Fin 3 → ℝ) :
      (rate (a 0) k * x 0 + rate (a 1) k * x 1 + rate (a 2) k * x 2 +
        r * (1 - (x 0 + x 1 + x 2))) ^ k = uniformPower a k r x := by
    simp only [uniformPower, rate, Fin.sum_univ_three]
    congr 1
    ring
  have hExact := positiveRemainder_four_eq_simplex_power k (rate (a 0) k)
    (rate (a 1) k) (rate (a 2) k) r
  simp only [hpow] at hExact
  have hId : positiveRemainder (r :: tail) k 0 / (k : ℝ)^3 = ∫ x in simplexCoords 4, P x := by
    rw [hperm]
    change positiveRemainder [rate (a 0) k, rate (a 1) k, rate (a 2) k, r] k 0 /
      (k : ℝ)^3 = _
    rw [hExact]
    dsimp only [P]
    rw [integral_const_mul]
    dsimp [uniformNormalization]
    ring
  rw [hTint_eq, ← hId] at hint
  exact ⟨hint, hL1⟩

end D5.S3.Analytic.ShiftedXiPoisson.NymanUniformFourthGapSignedCorrection
