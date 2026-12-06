/- GID: D5/S3/Analytic/ShiftedXiPoisson/NymanUniformFourthGapSpectralCorrection
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/NymanUniformFourthGapSpectralCorrection
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Bound the signed spectral fourth-gap error with its scale weight. -/

import D5.S3.Analytic.ShiftedXiPoisson.NymanBoundedFourthGapSpectralCorrection
import D5.S3.Analytic.ShiftedXiPoisson.NymanUniformFourthGapSignedCorrection

/-! # Uniform signed fourth-gap spectral correction -/

set_option autoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.NymanUniformFourthGapSpectralCorrection

open Real Set Finset MeasureTheory
open scoped BigOperators

open NymanThreeGapSplitting (rate triangle simplexExp)
open NymanFiniteGapMovingDepth (positiveRemainder positiveRemainder_nonneg)
open NymanCriticalPairing (positiveRemainder_perm)
open NymanUniformFourthGap (uniformPower zero_face_average_weighted_bound)
open NymanUniformFourthGapSignedCorrection
  (affine_power_signed_damped fourthGap_uniform_lattice_signed_correction)
open NymanBoundedFourthGapSpectralCorrection
  (face_power_identity scaled_cons_step rate_floor signed_resolvent_transfer)
open NymanFourthGapSpectralCorrection (rate_first_order rate_second_order rate_normalized_le)
open NymanFourthGapSpectralTransfer (weighted_cons_bound)
open NymanSimplexEndpointRate (triangle_weighted_bound)
open D5.S3.Quantum.Measurement.ConditionalSubentropyGuessingBound
  (simplexCoords simplexCoords_isCompact)

private theorem shifted_face_power (b c : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (lam x y : ℝ), 0 < k →
      0 ≤ lam → lam ≤ (k : ℝ) → 0 ≤ x → 0 ≤ y → x + y ≤ 1 →
      let h := 1 - (x + y)
      let A := b * x + c * y - lam * h
      let Z := rate b k * x + rate c k * y + (1 - lam / k) * h
      |Z ^ (k + 1) - exp A| ≤ C / (k : ℝ) * exp (-(lam * h) / 2) ∧
      exp A ≤ C * exp (-(lam * h) / 2) := by
  let a : Fin 3 → ℝ := ![b, c, 0]
  let M := |b| + |c| + 1
  let D := M + M ^ 2 * exp M
  have hM : 1 ≤ M := by dsimp [M]; linarith [abs_nonneg b, abs_nonneg c]
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have ha : ∀ i, |a i| ≤ M := by
    intro i
    fin_cases i <;> simp [a, M] <;> linarith [abs_nonneg b, abs_nonneg c]
  have hD : 0 ≤ D := by dsimp [D]; positivity
  obtain ⟨C, hC, hpoint⟩ := affine_power_signed_damped a hM ha
  let K := (1 + D) * (2 * C) + exp M * (D + 2)
  refine ⟨K + C, by positivity, ?_⟩
  intro k lam x y hk hl hlk hx hy hxy
  dsimp only
  let h := 1 - (x + y)
  let t := lam * h
  let A := b * x + c * y - t
  let Z := rate b k * x + rate c k * y + (1 - lam / k) * h
  let Q := (x * b ^ 2 + y * c ^ 2 - A ^ 2) / 2
  let W := exp (-t / 2)
  have hh : 0 ≤ h := sub_nonneg.mpr hxy
  have ht : 0 ≤ t := mul_nonneg hl hh
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hr : 0 ≤ 1 - lam / (k : ℝ) := sub_nonneg.mpr ((div_le_one hk0).mpr hlk)
  have hz : 0 ≤ Z := by dsimp [Z, rate]; positivity
  have hcoords : ∀ i : Fin 3, 0 ≤ (![x, y, 0] : Fin 3 → ℝ) i := by
    intro i
    fin_cases i <;> simp [hx, hy]
  have hs : (∑ i : Fin 3, (![x, y, 0] : Fin 3 → ℝ) i) ≤ 1 := by
    simpa [Fin.sum_univ_three] using hxy
  let v : Fin 3 → ℝ := ![x, y, 0]
  have hv0 : v 0 = x := rfl
  have hv1 : v 1 = y := rfl
  have hv2 : v 2 = 0 := rfl
  have ha0 : a 0 = b := rfl
  have ha1 : a 1 = c := rfl
  have hp := hpoint k lam v hk hl hlk hcoords hs
  simp only [Fin.sum_univ_three, hv0, hv1, hv2, ha0, ha1, zero_mul, add_zero,
    mul_comm x b, mul_comm y c] at hp
  obtain ⟨hpowRaw, hExp, hQ⟩ := hp
  change exp A ≤ C * W at hExp
  change |exp A * Q| ≤ C * W at hQ
  have hpow : |Z ^ k - exp A * (1 + Q / k)| ≤ C / (k : ℝ)^2 * W := by
    simpa [uniformPower, Fin.sum_univ_three, hv0, hv1, hv2, ha0, ha1, Z, A, Q, t, h, W, rate, mul_comm] using hpowRaw
  have hbase : |Z ^ k - exp A| ≤ 2 * C / (k : ℝ) * W := by
    have heq : Z ^ k - exp A = (Z ^ k - exp A * (1 + Q / k)) + (exp A * Q) / k := by ring
    rw [heq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_of_pos hk0]
    calc
      _ ≤ C / (k : ℝ)^2 * W + (C * W) / k :=
        add_le_add hpow (div_le_div_of_nonneg_right hQ hk0.le)
      _ ≤ C / (k : ℝ) * W + (C * W) / k := by
        gcongr
        exact le_self_pow₀ hk1 (by norm_num)
      _ = _ := by ring
  have hrate (d : ℝ) (hd : |d| ≤ M) : |rate d k - 1| ≤ D / (k : ℝ) := by
    refine (rate_first_order d hk).trans (div_le_div_of_nonneg_right ?_ hk0.le)
    dsimp [D]
    gcongr
  have he : Z - 1 = x * (rate b k - 1) + y * (rate c k - 1) - t / k := by
    dsimp [Z, h, t]
    ring
  have hb : |b| ≤ M := by dsimp [M]; linarith [abs_nonneg c]
  have hc : |c| ≤ M := by dsimp [M]; linarith [abs_nonneg b]
  have hfaces : |x * (rate b k - 1) + y * (rate c k - 1)| ≤ D / (k : ℝ) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hx, abs_of_nonneg hy]
    calc
      _ ≤ x * (D / k) + y * (D / k) :=
        add_le_add (mul_le_mul_of_nonneg_left (hrate b hb) hx)
          (mul_le_mul_of_nonneg_left (hrate c hc) hy)
      _ = (x + y) * (D / k) := by ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) hxy
  have hZ1 : |Z - 1| ≤ (D + t) / (k : ℝ) := by
    rw [he, add_div]
    exact (abs_sub _ _).trans
      (add_le_add hfaces (by rw [abs_of_nonneg (div_nonneg ht hk0.le)]))
  have hZ : Z ≤ 1 + D := by
    have hz1 : Z - 1 ≤ D / (k : ℝ) := by
      rw [he]
      exact (sub_le_self _ (div_nonneg ht hk0.le)).trans ((le_abs_self _).trans hfaces)
    linarith [(div_le_self hD hk1 : D / (k : ℝ) ≤ D)]
  have hA : A ≤ M - t := by
    have hlin : b * x + c * y ≤ (x + y) * M := by
      rw [add_mul]
      simpa only [mul_comm M x, mul_comm M y] using
        add_le_add (mul_le_mul_of_nonneg_right ((le_abs_self b).trans hb) hx)
          (mul_le_mul_of_nonneg_right ((le_abs_self c).trans hc) hy)
    exact sub_le_sub_right (hlin.trans (mul_le_of_le_one_left hM0 hxy)) _
  have hslack : (D + t) * exp (-t / 2) ≤ D + 2 := by
    have h1 : exp (-t / 2) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    have h2 : t * exp (-t / 2) ≤ 2 := by
      have htExp : t ≤ 2 * exp (t / 2) := by linarith [add_one_le_exp (t / 2)]
      refine (mul_le_mul_of_nonneg_right htExp (exp_nonneg _)).trans_eq ?_
      rw [mul_assoc, ← exp_add, show t / 2 + -t / 2 = 0 by ring, exp_zero, mul_one]
    rw [add_mul]
    linarith [mul_le_of_le_one_right hD h1]
  have hE : exp A * |Z - 1| ≤ exp M * (D + 2) / (k : ℝ) * W := by
    calc
      _ ≤ exp (M - t) * ((D + t) / k) :=
        mul_le_mul (exp_le_exp.mpr hA) hZ1 (abs_nonneg _) (exp_nonneg _)
      _ = exp M * ((D + t) * exp (-t / 2)) / (k : ℝ) * W := by
        dsimp [W]
        have heq : exp (M - t) = exp M * (exp (-t / 2) * exp (-t / 2)) := by
          rw [← exp_add, ← exp_add]
          congr 1
          ring
        rw [heq]
        ring
      _ ≤ _ := by gcongr
  have hfactor : Z ^ (k + 1) - exp A = Z * (Z ^ k - exp A) + exp A * (Z - 1) := by
    rw [pow_succ]
    ring
  change |Z ^ (k + 1) - exp A| ≤ (K + C) / (k : ℝ) * W ∧ exp A ≤ (K + C) * W
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨?_, hExp.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK)
    (exp_nonneg _))⟩
  rw [hfactor]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hz, abs_of_pos (exp_pos A)]
  calc
    _ ≤ (1 + D) * (2 * C / (k : ℝ) * W) + exp M * (D + 2) / (k : ℝ) * W :=
      add_le_add (mul_le_mul hZ hbase (abs_nonneg _) (by positivity)) hE
    _ = K / (k : ℝ) * W := by dsimp [K]; ring
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_right hC

private theorem weighted_setIntegral_abs_le {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : IsCompact S) {f w : (Fin n → ℝ) → ℝ} (hf : Continuous f) (hw : Continuous w)
    {lam C D : ℝ} (hl : 0 ≤ lam) (hC : 0 ≤ C)
    (hpoint : ∀ x ∈ S, |f x| ≤ C * w x)
    (hW : (1 + lam) * (∫ x in S, w x) ≤ D) :
    (1 + lam) * |∫ x in S, f x| ≤ C * D := by
  have hfi : IntegrableOn f S := hf.continuousOn.integrableOn_compact hS
  have hwi : IntegrableOn w S := hw.continuousOn.integrableOn_compact hS
  calc
    _ ≤ (1 + lam) * (∫ x in S, |f x|) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (μ := volume.restrict S) f)
    _ ≤ (1 + lam) * (∫ x in S, C * w x) :=
      mul_le_mul_of_nonneg_left
        (setIntegral_mono_on hfi.abs (hwi.const_mul C) hS.measurableSet hpoint) (by positivity)
    _ = C * ((1 + lam) * (∫ x in S, w x)) := by rw [integral_const_mul]; ring
    _ ≤ C * D := mul_le_mul_of_nonneg_left hW hC

private theorem triangle_damping_bound {lam : ℝ} (hl : 0 ≤ lam) :
    (1 + lam) * (∫ x : Fin 2 → ℝ in simplexCoords 3,
      exp (-(lam * (1 - (x 0 + x 1))) / 2)) ≤ 4 := by
  have hs : simplexCoords 3 = triangle := by
    ext x
    change ((∀ i : Fin 2, 0 ≤ x i) ∧ (∑ i : Fin 2, x i) ≤ 1) ↔ _
    simp only [Fin.forall_fin_two, Fin.sum_univ_two, triangle, Set.mem_ofPred_eq]
    tauto
  rw [hs]
  have he (x : Fin 2 → ℝ) : exp (-(lam * (1 - (x 0 + x 1))) / 2) =
      simplexExp 0 0 (-(lam / 2)) x := by
    unfold simplexExp
    congr 1
    ring
  simp_rw [he]
  have h := triangle_weighted_bound 0 0 (lam / 2) (by positivity)
  simp only [abs_zero, add_zero, exp_zero, one_mul] at h
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
  have hd : 0 < 1 + lam / 2 := by positivity
  rw [← mul_div_assoc, div_le_iff₀ hd]
  linarith

private theorem shifted_face_zero (b c : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (lam : ℝ), 0 < k → 0 ≤ lam → lam ≤ k →
      let F := ∫ x : Fin 2 → ℝ in simplexCoords 3,
        exp (b * x 0 + c * x 1 - lam * (1 - (x 0 + x 1)))
      (1 + lam) * |positiveRemainder [rate b k, rate c k, 1 - lam / k] (k + 1) 0 /
        (k : ℝ)^2 - F| ≤ C / (k : ℝ) ∧ (1 + lam) * |F| ≤ C := by
  obtain ⟨C, hC, hpoint⟩ := shifted_face_power b c
  refine ⟨92 * C, by positivity, ?_⟩
  intro k lam hk hl hlk
  dsimp only
  let S := simplexCoords 3
  let r := 1 - lam / (k : ℝ)
  let P := fun x : Fin 2 → ℝ =>
    (rate b k * x 0 + rate c k * x 1 + r * (1 - (x 0 + x 1))) ^ (k + 1)
  let E := fun x : Fin 2 → ℝ => exp (b * x 0 + c * x 1 - lam * (1 - (x 0 + x 1)))
  let W := fun x : Fin 2 → ℝ => exp (-(lam * (1 - (x 0 + x 1))) / 2)
  let F := ∫ x in S, E x
  let N := ((k : ℝ) + 2) * ((k : ℝ) + 3) / (k : ℝ)^2
  change (1 + lam) * |positiveRemainder [rate b k, rate c k, r] (k + 1) 0 /
      (k : ℝ)^2 - F| ≤ _ ∧ (1 + lam) * |F| ≤ _
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hk1 : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hcP : Continuous P := by unfold P; fun_prop
  have hcE : Continuous E := by unfold E; fun_prop
  have hcW : Continuous W := by unfold W; fun_prop
  have hW := triangle_damping_bound hl
  have hcoords (x : Fin 2 → ℝ) (hx : x ∈ S) :
      0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 := by
    refine ⟨hx.1 0, hx.1 1, ?_⟩
    have hsum : (∑ i : Fin 2, x i) ≤ 1 := hx.2
    simpa only [Fin.sum_univ_two] using hsum
  have hF : (1 + lam) * |F| ≤ 4 * C := by
    refine (weighted_setIntegral_abs_le (simplexCoords_isCompact 3) hcE hcW hl hC ?_ hW).trans_eq
      (mul_comm C 4)
    intro x hx
    obtain ⟨hx0, hx1, hxsum⟩ := hcoords x hx
    rw [show |E x| = E x by exact abs_of_nonneg (exp_nonneg _)]
    exact (hpoint k lam (x 0) (x 1) hk hl hlk hx0 hx1 hxsum).2
  have hP : (1 + lam) * |(∫ x in S, P x) - F| ≤ 4 * C / (k : ℝ) := by
    rw [show (∫ x in S, P x) - F = ∫ x in S, P x - E x by
      exact (integral_sub (hcP.continuousOn.integrableOn_compact (simplexCoords_isCompact 3))
        (hcE.continuousOn.integrableOn_compact (simplexCoords_isCompact 3))).symm]
    refine (weighted_setIntegral_abs_le (simplexCoords_isCompact 3) (hcP.sub hcE) hcW
      hl (div_nonneg hC hkR.le) ?_ hW).trans_eq (by ring)
    intro x hx
    obtain ⟨hx0, hx1, hxsum⟩ := hcoords x hx
    exact (hpoint k lam (x 0) (x 1) hk hl hlk hx0 hx1 hxsum).1
  have hNorm : 0 ≤ N ∧ N ≤ 12 ∧ |N - 1| ≤ 11 / (k : ℝ) := by
    have hInv : 1 / (k : ℝ) ≤ 1 := (div_le_one hkR).mpr hk1
    have hN : N = 1 + 5 / (k : ℝ) + 6 / (k : ℝ)^2 := by dsimp [N]; field_simp; ring
    have hTail : 6 / (k : ℝ)^2 ≤ 6 / (k : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) hkR (le_self_pow₀ hk1 (by norm_num))
    have h1 : 1 ≤ N := by
      rw [hN]
      linarith [show 0 ≤ (5 : ℝ) / k by positivity, show 0 ≤ (6 : ℝ) / (k : ℝ)^2 by positivity]
    refine ⟨zero_le_one.trans h1, ?_, ?_⟩
    · linarith [show 5 / (k : ℝ) = 5 * (1 / (k : ℝ)) by ring,
        show 6 / (k : ℝ) = 6 * (1 / (k : ℝ)) by ring]
    · rw [abs_of_nonneg (sub_nonneg.mpr h1), hN]
      linarith [show 11 / (k : ℝ) = 5 / (k : ℝ) + 6 / (k : ℝ) by ring]
  have hId : positiveRemainder [rate b k, rate c k, r] (k + 1) 0 / (k : ℝ)^2 =
      N * (∫ x in S, P x) := by
    rw [face_power_identity]
    dsimp [N, S, P]
    push_cast
    ring
  refine ⟨?_, hF.trans (by linarith)⟩
  rw [hId, show N * (∫ x in S, P x) - F =
    N * ((∫ x in S, P x) - F) + (N - 1) * F by ring]
  calc
    _ ≤ (1 + lam) * (|N * ((∫ x in S, P x) - F)| + |(N - 1) * F|) :=
      mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
    _ = N * ((1 + lam) * |(∫ x in S, P x) - F|) +
        |N - 1| * ((1 + lam) * |F|) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hNorm.1]
      ring
    _ ≤ 12 * (4 * C / (k : ℝ)) + (11 / (k : ℝ)) * (4 * C) :=
      add_le_add (mul_le_mul hNorm.2.1 hP (by positivity) (by norm_num))
        (mul_le_mul hNorm.2.2 hF (by positivity) (by positivity))
    _ = _ := by ring

private theorem shifted_pair_weighted_spectral_cap (c : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (lam s : ℝ), 0 < k → 0 ≤ lam → lam ≤ k → 0 ≤ s →
      let r := 1 - lam / (k : ℝ)
      (1 + lam) * |(1 + s) * positiveRemainder [rate c k, r] (k + 2) s| ≤ C * k := by
  let B := Real.exp (3 * |c|)
  refine ⟨9 * Real.exp |c| * B, by dsimp [B]; positivity, ?_⟩
  intro k lam s hk hl hlk hs
  dsimp only
  let r := 1 - lam / (k : ℝ)
  let n := k + 2
  change (1 + lam) * |(1 + s) * positiveRemainder [rate c k, r] n s| ≤ _
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hkOne : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hn : 0 < n := by dsimp [n]; omega
  have hnk : (n : ℝ) ≤ 3 * (k : ℝ) := by
    simp only [n, Nat.cast_add, Nat.cast_ofNat]
    linarith
  have hr : 0 ≤ r := sub_nonneg.mpr ((div_le_one hkR).mpr hlk)
  have hrOne : r ≤ 1 := sub_le_self _ (div_nonneg hl hkR.le)
  have hpos : ∀ u ∈ [rate c k, r], 0 ≤ u := by simp [rate, Real.exp_nonneg, hr]
  have hsingleton (i : ℕ) (hi : i ≤ n) : positiveRemainder [rate c k] i 0 ≤ B := by
    rw [NymanTwoGapSplitting.singleton]
    simp only [zero_mul, add_zero, inv_one, mul_one]
    dsimp [rate, B]
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hiR : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast hi
    calc
      _ ≤ (i : ℝ) * (|c| / (k : ℝ)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (le_abs_self c) hkR.le)
          (Nat.cast_nonneg i)
      _ ≤ (3 * (k : ℝ)) * (|c| / (k : ℝ)) :=
        mul_le_mul_of_nonneg_right (hiR.trans hnk) (by positivity)
      _ = _ := by field_simp
  have hdefect : (k : ℝ) * (1 - r) = lam := by
    rw [show 1 - r = lam / (k : ℝ) by dsimp [r]; ring]
    field_simp
  have hkn : (k : ℝ) ≤ n := by simp [n, Nat.cast_add]
  have hweight : 1 + lam ≤ 1 + (n : ℝ) * (1 - r) := by
    rw [← hdefect]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hkn (sub_nonneg.mpr hrOne))
  have hzero : (1 + lam) * positiveRemainder [rate c k, r] n 0 ≤ 9 * (k : ℝ) * B := by
    calc
      _ ≤ (1 + (n : ℝ) * (1 - r)) * positiveRemainder [rate c k, r] n 0 :=
        mul_le_mul_of_nonneg_right hweight (positiveRemainder_nonneg _ hpos 0 le_rfl _)
      _ ≤ 3 * (n : ℝ) * B := by
        rw [positiveRemainder_perm (List.Perm.swap r (rate c k) []) hpos 0 le_rfl n]
        exact weighted_cons_bound n hn r hr hrOne [rate c k] B hsingleton
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
  rw [abs_of_nonneg (mul_nonneg (by positivity)
    (positiveRemainder_nonneg _ hpos s hs _))]
  calc
    _ ≤ (1 + lam) * (Real.exp |c| * positiveRemainder [rate c k, r] n 0) :=
      mul_le_mul_of_nonneg_left (rate_normalized_le c hk [r] (by simp [hr]) n hs) (by positivity)
    _ = Real.exp |c| * ((1 + lam) * positiveRemainder [rate c k, r] n 0) := by ring
    _ ≤ Real.exp |c| * (9 * (k : ℝ) * B) := mul_le_mul_of_nonneg_left hzero (Real.exp_nonneg _)
    _ = _ := by ring

private theorem shifted_face_spectral (b c : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (lam s : ℝ), 0 < k → 0 ≤ lam → lam ≤ k → 0 ≤ s →
      let F := ∫ x : Fin 2 → ℝ in simplexCoords 3,
        exp (b * x 0 + c * x 1 - lam * (1 - (x 0 + x 1)))
      (1 + lam) * |(1 + s) * positiveRemainder [rate b k, rate c k, 1 - lam / k]
        (k + 1) s / (k : ℝ)^2 - F| ≤ C / (k : ℝ) ∧ (1 + lam) * |F| ≤ C := by
  obtain ⟨C₀, hC₀, hface⟩ := shifted_face_zero b c
  obtain ⟨C₂, hC₂, hpair⟩ := shifted_pair_weighted_spectral_cap c
  let D := |b| + |b| ^ 2 * exp |b|
  let K := (C₀ + D * C₀ + C₂) / exp (-|b|)
  have hK : 0 ≤ K := by dsimp [K, D]; positivity
  refine ⟨K + C₀, by positivity, ?_⟩
  intro k lam s hk hl hlk hs
  dsimp only
  let r := 1 - lam / (k : ℝ)
  let w := 1 + lam
  let q := s / (1 + s)
  let H := 1 + q * (rate b k - 1)
  let Y := (1 + s) * positiveRemainder [rate b k, rate c k, r] (k + 1) s / (k : ℝ)^2
  let Z := positiveRemainder [rate b k, rate c k, r] (k + 1) 0 / (k : ℝ)^2
  let W := (1 + s) * positiveRemainder [rate c k, r] (k + 2) s
  let F := ∫ x : Fin 2 → ℝ in simplexCoords 3,
    exp (b * x 0 + c * x 1 - lam * (1 - (x 0 + x 1)))
  change w * |Y - F| ≤ _ ∧ w * |F| ≤ _
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hr : 0 ≤ r := sub_nonneg.mpr ((div_le_one hkR).mpr hlk)
  have hp : ∀ u ∈ [rate b k, rate c k, r], 0 ≤ u := by simp [rate, exp_nonneg, hr]
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hfloor : exp (-|b|) ≤ H := rate_floor b hk hq hq1
  have hH : 0 < H := (exp_pos _).trans_le hfloor
  have hlink : H * Y = Z - q * W / (k : ℝ)^2 := by
    exact scaled_cons_step (rate b k) [rate c k, r] (k + 1) (pow_ne_zero _ hkR.ne') hp hs
  have hstep : H * (Y - F) = (Z - F) - q * (rate b k - 1) * F - q * W / (k : ℝ)^2 := by
    rw [mul_sub, hlink]
    dsimp [H]
    ring
  have hzero : w * |Z - F| ≤ C₀ / (k : ℝ) := (hface k lam hk hl hlk).1
  have hF : w * |F| ≤ C₀ := (hface k lam hk hl hlk).2
  have hW : w * |W| ≤ C₂ * (k : ℝ) := hpair k lam s hk hl hlk hs
  have hd : |rate b k - 1| ≤ D / (k : ℝ) := rate_first_order b hk
  have hQ : |q| ≤ 1 := by rwa [abs_of_nonneg hq]
  have hrate : w * |q * (rate b k - 1) * F| ≤ D * C₀ / (k : ℝ) := by
    rw [abs_mul, abs_mul]
    calc
      _ = |q| * (|rate b k - 1| * (w * |F|)) := by ring
      _ ≤ 1 * ((D / (k : ℝ)) * C₀) := by gcongr
      _ = _ := by ring
  have hrem : w * |q * W / (k : ℝ)^2| ≤ C₂ / (k : ℝ) := by
    rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg (k : ℝ))]
    calc
      _ = |q| * (w * |W|) / (k : ℝ)^2 := by ring
      _ ≤ 1 * (C₂ * (k : ℝ)) / (k : ℝ)^2 := by gcongr
      _ = _ := by field_simp
  have hbound : H * (w * |Y - F|) ≤ (C₀ + D * C₀ + C₂) / (k : ℝ) := by
    calc
      _ = w * |H * (Y - F)| := by rw [abs_mul, abs_of_pos hH]; ring
      _ ≤ w * |Z - F| + w * |q * (rate b k - 1) * F| + w * |q * W / (k : ℝ)^2| := by
        rw [hstep, ← mul_add, ← mul_add]
        apply mul_le_mul_of_nonneg_left _ hw
        exact (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      _ ≤ _ := (add_le_add (add_le_add hzero hrate) hrem).trans_eq (by ring)
  have hwY : 0 ≤ w * |Y - F| := mul_nonneg hw (abs_nonneg _)
  have hprod := (mul_le_mul_of_nonneg_right hfloor hwY).trans hbound
  have hresult : w * |Y - F| ≤ K / (k : ℝ) := by
    refine ((le_div_iff₀ (exp_pos (-|b|))).2 (by simpa only [mul_comm] using hprod)).trans_eq ?_
    dsimp [K]
    ring
  exact ⟨hresult.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right hC₀) hkR.le),
    hF.trans (le_add_of_nonneg_left hK)⟩

private theorem tetrahedron_weighted_caps (a : Fin 3 → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (lam : ℝ), 0 < k → 0 ≤ lam → lam ≤ k →
      let A := fun x : Fin 3 → ℝ => (∑ i, x i * a i) - lam * (1 - ∑ i, x i)
      let Q := fun x : Fin 3 → ℝ => ((∑ i, x i * (a i)^2) - (A x)^2) / 2
      (1 + lam) * |∫ x in simplexCoords 4, exp (A x)| ≤ C ∧
      (1 + lam) * |∫ x in simplexCoords 4, exp (A x) * (6 + Q x)| ≤ C := by
  let M := 1 + ∑ i, |a i|
  have hM : 1 ≤ M := le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => abs_nonneg (a i)))
  have ha (i : Fin 3) : |a i| ≤ M := by
    have hb := Finset.single_le_sum (f := fun j => |a j|)
      (fun j _ => abs_nonneg (a j)) (Finset.mem_univ i)
    dsimp [M]
    linarith
  obtain ⟨C, hC, hpoint⟩ := affine_power_signed_damped a hM ha
  obtain ⟨D, hD, hdamp⟩ := zero_face_average_weighted_bound
  refine ⟨7 * C * (D / 6), by positivity, ?_⟩
  intro k lam hk hl hlk
  dsimp only
  let A := fun x : Fin 3 → ℝ => (∑ i, x i * a i) - lam * (1 - ∑ i, x i)
  let Q := fun x : Fin 3 → ℝ => ((∑ i, x i * (a i)^2) - (A x)^2) / 2
  let E := fun x : Fin 3 → ℝ => exp (A x)
  let J := fun x : Fin 3 → ℝ => E x * (6 + Q x)
  let W := fun x : Fin 3 → ℝ => exp (-(lam * (1 - ∑ i, x i)) / 2)
  have hcE : Continuous E := by unfold E A; fun_prop
  have hcJ : Continuous J := by unfold J E Q A; fun_prop
  have hcW : Continuous W := by unfold W; fun_prop
  have hW : (1 + lam) * (∫ x in simplexCoords 4, W x) ≤ D / 6 := by
    have h := hdamp lam hl
    rw [NymanFiniteScaleTail.tetrahedronAverage_eq] at h
    have hEq (x : Fin 3 → ℝ) :
        NymanFiniteScaleTail.tetrahedronExp 0 0 0 (-(lam / 2)) x = W x := by
      simp only [W, NymanFiniteScaleTail.tetrahedronExp, Fin.sum_univ_three, mul_zero,
        add_zero, zero_add]
      congr 1
      ring
    simp_rw [hEq] at h
    linarith
  change (1 + lam) * |∫ x in simplexCoords 4, E x| ≤ _ ∧
    (1 + lam) * |∫ x in simplexCoords 4, J x| ≤ _
  refine ⟨?_, ?_⟩
  · refine (weighted_setIntegral_abs_le (simplexCoords_isCompact 4) hcE hcW hl hC ?_ hW).trans ?_
    · intro x hx
      rw [show |E x| = E x by exact abs_of_nonneg (exp_nonneg _)]
      exact (hpoint k lam x hk hl hlk hx.1 hx.2).2.1
    · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · refine weighted_setIntegral_abs_le (simplexCoords_isCompact 4) hcJ hcW
      hl (mul_nonneg (by norm_num) hC) ?_ hW
    intro x hx
    obtain ⟨_, h, hq⟩ := hpoint k lam x hk hl hlk hx.1 hx.2
    change E x ≤ C * W x at h
    change |E x * Q x| ≤ C * W x at hq
    have hE : 0 ≤ E x := exp_nonneg _
    rw [show J x = 6 * E x + E x * Q x by dsimp [J]; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (mul_nonneg (by norm_num) hE)]
    linarith

/-- The fourth-gap signed correction keeps the inverse-scale weight for every nonnegative
spectral argument. Both exponential faces use the original cutoff. -/
theorem fourthGap_uniform_spectral_signed_correction (a : Fin 3 → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (lam s : ℝ), 0 < k → 0 ≤ lam → lam ≤ k → 0 ≤ s →
      let r := 1 - lam / (k : ℝ)
      let A := fun x : Fin 3 → ℝ => (∑ i, x i * a i) - lam * (1 - ∑ i, x i)
      let Q := fun x : Fin 3 → ℝ => ((∑ i, x i * (a i)^2) - (A x)^2) / 2
      let I := ∫ x in simplexCoords 4, exp (A x)
      let L := ∫ x in simplexCoords 4, exp (A x) * (6 + Q x)
      let F := ∫ x : Fin 2 → ℝ in simplexCoords 3,
        exp (a 1 * x 0 + a 2 * x 1 - lam * (1 - (x 0 + x 1)))
      let q := s / (1 + s)
      (1 + lam) * |(1 + s) * positiveRemainder [r, rate (a 0) k, rate (a 1) k, rate (a 2) k]
        k s / (k : ℝ)^3 - (I + (L - q * (a 0 * I + F)) / (k : ℝ))| ≤
        C / (k : ℝ)^2 := by
  obtain ⟨C₀, hC₀, hzero⟩ := fourthGap_uniform_lattice_signed_correction a
  obtain ⟨C₁, hC₁, hface⟩ := shifted_face_spectral (a 1) (a 2)
  obtain ⟨C₂, hC₂, hcaps⟩ := tetrahedron_weighted_caps a
  let E := |a 0| ^ 2 * exp |a 0|
  let D := |a 0| + E
  let T := C₂ + (|a 0| * C₂ + C₁)
  refine ⟨(C₀ + C₁ + E * C₂ + D * T) / exp (-|a 0|), by dsimp [E, D, T]; positivity, ?_⟩
  intro k lam s hk hl hlk hs
  dsimp only
  let w := 1 + lam
  let r := 1 - lam / (k : ℝ)
  let x := rate (a 0) k
  let tail := [rate (a 1) k, rate (a 2) k, r]
  let rs := [r, rate (a 0) k, rate (a 1) k, rate (a 2) k]
  let A := fun t : Fin 3 → ℝ => (∑ i, t i * a i) - lam * (1 - ∑ i, t i)
  let Q := fun t : Fin 3 → ℝ => ((∑ i, t i * (a i)^2) - (A t)^2) / 2
  let I := ∫ t in simplexCoords 4, exp (A t)
  let L := ∫ t in simplexCoords 4, exp (A t) * (6 + Q t)
  let F := ∫ t : Fin 2 → ℝ in simplexCoords 3,
    exp (a 1 * t 0 + a 2 * t 1 - lam * (1 - (t 0 + t 1)))
  let q := s / (1 + s)
  let X := (1 + s) * positiveRemainder rs k s / (k : ℝ)^3
  let U := positiveRemainder rs k 0 / (k : ℝ)^3
  let Y := (1 + s) * positiveRemainder tail (k + 1) s / (k : ℝ)^2
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hr : 0 ≤ r := sub_nonneg.mpr ((div_le_one hkR).mpr hlk)
  have hpos : ∀ u ∈ rs, 0 ≤ u := by simp [rs, rate, hr, exp_nonneg]
  have hpos' : ∀ u ∈ x :: tail, 0 ≤ u := by simp [x, tail, rate, hr, exp_nonneg]
  have hperm : rs.Perm (x :: tail) := List.perm_append_comm (l₁ := [r])
    (l₂ := [rate (a 0) k, rate (a 1) k, rate (a 2) k])
  have hLink : (1 + q * (x - 1)) * X = U - q * Y / (k : ℝ) := by
    unfold X U
    rw [positiveRemainder_perm hperm hpos s hs, positiveRemainder_perm hperm hpos 0 le_rfl]
    have h := scaled_cons_step x tail k (pow_ne_zero 3 hkR.ne') hpos' hs
    dsimp only at h
    change (1 + q * (x - 1)) * ((1 + s) * positiveRemainder (x :: tail) k s / (k : ℝ)^3) = _ at h
    rw [h]
    dsimp [Y, q]
    ring
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hU : w * |U - (I + L / (k : ℝ))| ≤ C₀ / (k : ℝ)^2 := (hzero k lam hk hl hlk).1
  have hY : w * |Y - F| ≤ C₁ / (k : ℝ) := (hface k lam s hk hl hlk hs).1
  have hF : w * |F| ≤ C₁ := (hface k lam s hk hl hlk hs).2
  have hI : w * |I| ≤ C₂ := (hcaps k lam hk hl hlk).1
  have hL : w * |L| ≤ C₂ := (hcaps k lam hk hl hlk).2
  have hT : w * |L - q * (a 0 * I + F)| ≤ T := by
    have hAF : w * |a 0 * I + F| ≤ |a 0| * C₂ + C₁ := by
      refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hw).trans ?_
      rw [abs_mul]
      calc
        _ = |a 0| * (w * |I|) + w * |F| := by ring
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hI (abs_nonneg _)) hF
    refine (mul_le_mul_of_nonneg_left (abs_sub _ _) hw).trans ?_
    rw [abs_mul, abs_of_nonneg hq]
    calc
      _ = w * |L| + q * (w * |a 0 * I + F|) := by ring
      _ ≤ C₂ + 1 * (|a 0| * C₂ + C₁) := by gcongr
      _ = T := by dsimp [T]; ring
  have hU' : |w * U - (w * I + w * L / (k : ℝ))| ≤ C₀ / (k : ℝ)^2 := by
    rw [show w * U - (w * I + w * L / (k : ℝ)) = w * (U - (I + L / (k : ℝ))) by ring,
      abs_mul, abs_of_nonneg hw]
    exact hU
  have hY' : |w * Y - w * F| ≤ C₁ / (k : ℝ) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hw]
    exact hY
  have hI' : |w * I| ≤ C₂ := by rwa [abs_mul, abs_of_nonneg hw]
  have hT' : |w * L - q * (a 0 * (w * I) + w * F)| ≤ T := by
    rw [show w * L - q * (a 0 * (w * I) + w * F) = w * (L - q * (a 0 * I + F)) by ring,
      abs_mul, abs_of_nonneg hw]
    exact hT
  have hLink' : (1 + q * (x - 1)) * (w * X) = w * U - q * (w * Y) / (k : ℝ) := by
    rw [mul_left_comm, hLink]
    ring
  have h := signed_resolvent_transfer hkR hq hq1 (exp_pos _) (rate_floor (a 0) hk hq hq1)
    hLink' hU' hY' (rate_second_order (a 0) hk) (rate_first_order (a 0) hk) hI' hT'
  rw [show w * X - (w * I + (w * L - q * (a 0 * (w * I) + w * F)) / (k : ℝ)) =
    w * (X - (I + (L - q * (a 0 * I + F)) / (k : ℝ))) by ring, abs_mul, abs_of_nonneg hw] at h
  exact h

end D5.S3.Analytic.ShiftedXiPoisson.NymanUniformFourthGapSpectralCorrection
