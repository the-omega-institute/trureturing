/- GID: D5/S3/Analytic/ShiftedXiPoisson/NymanBoundedFourthGapFixedTailCorrection
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/NymanBoundedFourthGapFixedTailCorrection
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Compute the fixed-tail shift of the signed bounded-scale fourth-gap spectrum. -/

import D5.S3.Analytic.ShiftedXiPoisson.NymanBoundedFourthGapSpectralCorrection
import D5.S3.Analytic.ShiftedXiPoisson.NymanFourthGapFixedTailCorrection
/-! The cutoff second difference is bounded linearly in the original cutoff.
Its bound gives a uniform backward affine approximation, which the finite tail
recurrence propagates while adding the geometric first moment. -/

set_option autoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.NymanBoundedFourthGapFixedTailCorrection

open Real Finset
open NymanFiniteGapMovingDepth
  (positiveRemainder positiveRemainder_nonneg)
open NymanThreeGapSplitting (homogeneous_cons rate)
open NymanFourthGapSpectralCorrection (rate_normalized_le)
open NymanTwoGapSplitting (singleton)

private theorem homogeneous_cap {m : ℝ} (hm : 0 ≤ m) (tail : List ℝ)
    (head : ℝ) (htail : ∀ t ∈ head :: tail, 0 ≤ t ∧ t ≤ m) (n : ℕ) :
    positiveRemainder (head :: tail) n 0 ≤ ((n : ℝ) + 1) ^ tail.length * m ^ n := by
  induction tail generalizing head n with
  | nil =>
    rw [singleton]
    simp only [zero_mul, add_zero, inv_one, mul_one, List.length_nil, pow_zero, one_mul]
    have hh := htail head (List.mem_cons_self ..)
    exact pow_le_pow_left₀ hh.1 hh.2 _
  | cons t tail ih =>
    have hh := htail head (List.mem_cons_self ..)
    have ht (x : ℝ) (hx : x ∈ t :: tail) := htail x (List.mem_cons_of_mem _ hx)
    rw [homogeneous_cons]
    calc
      _ ≤ ∑ _j ∈ range (n + 1), ((n : ℝ) + 1) ^ tail.length * m ^ n := by
        apply sum_le_sum
        intro j hj
        have hjn := Nat.le_of_lt_succ (mem_range.mp hj)
        have hhead := pow_le_pow_left₀ hh.1 hh.2 j
        have horder : ((n - j : ℕ) : ℝ) + 1 ≤ (n : ℝ) + 1 := by
          exact add_le_add (by exact_mod_cast Nat.sub_le n j) le_rfl
        have hp := pow_le_pow_left₀ (by positivity) horder tail.length
        have htailBound := (ih t ht (n - j)).trans
          (mul_le_mul_of_nonneg_right hp (pow_nonneg hm _))
        calc
          _ ≤ m ^ j * (((n : ℝ) + 1) ^ tail.length * m ^ (n - j)) :=
            mul_le_mul hhead htailBound
              (positiveRemainder_nonneg _ (fun x hx => (ht x hx).1) 0 le_rfl _)
              (pow_nonneg hm _)
          _ = _ := by
            rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le hjn]
      _ = _ := by
        simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
          List.length_cons, pow_succ]
        ring

private theorem spectral_rate_cap {a M s : ℝ} {k n : ℕ} (hk : 0 < k)
    (hn : n ≤ k + 2) (ha : |a| ≤ M) (hs : 0 ≤ s) (tail : List ℝ)
    (htail : ∀ t ∈ tail, 0 ≤ t ∧ t ≤ exp (M / k)) :
    |(1 + s) * positiveRemainder (rate a k :: tail) n s| ≤
      (4 : ℝ) ^ tail.length * exp (4 * M) * (k : ℝ) ^ tail.length := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hkOne : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hM : 0 ≤ M := (abs_nonneg _).trans ha
  have hx : rate a k ≤ exp (M / k) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ((le_abs_self a).trans ha) hkR.le)
  have hpos : ∀ t ∈ rate a k :: tail, 0 ≤ t ∧ t ≤ exp (M / k) := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | h
    · exact ⟨exp_nonneg _, hx⟩
    · exact htail t h
  have hzero := homogeneous_cap (exp_nonneg (M / k)) tail (rate a k) hpos n
  have hnR : (n : ℝ) ≤ (k : ℝ) + 2 := by exact_mod_cast hn
  have hcount : ((n : ℝ) + 1) ^ tail.length ≤ (4 * (k : ℝ)) ^ tail.length :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have hpower : exp (M / (k : ℝ)) ^ n ≤ exp (3 * M) := by
    rw [← exp_nat_mul]
    apply exp_le_exp.mpr
    calc
      _ ≤ (3 * (k : ℝ)) * (M / (k : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by field_simp
  rw [abs_of_nonneg (mul_nonneg (by positivity)
    (positiveRemainder_nonneg _ (fun t ht => (hpos t ht).1) s hs n))]
  calc
    _ ≤ exp |a| * positiveRemainder (rate a k :: tail) n 0 :=
      rate_normalized_le a hk tail (fun t ht => (htail t ht).1) n hs
    _ ≤ exp M * ((4 * (k : ℝ)) ^ tail.length * exp (3 * M)) :=
      mul_le_mul (exp_le_exp.mpr ha)
        (hzero.trans (mul_le_mul hcount hpower (by positivity) (by positivity)))
        (positiveRemainder_nonneg _ (fun t ht => (hpos t ht).1) 0 le_rfl n) (exp_nonneg _)
    _ = _ := by rw [mul_pow, show 4 * M = M + 3 * M by ring, exp_add]; ring

open NymanCriticalPairing (positiveRemainder_perm)
open NymanFourthGapSpectralCorrection (rate_first_order)
open NymanFourthGapFixedTailCorrection (forwardDifference spectralRemainder positiveRemainder_secondDifference
  spectralRemainder_slope_from_one backward_affine_approximation affine_tail_bound
  tailMass tailShift affine_tail_zero_error)

private theorem bounded_second_difference {M a b c r s : ℝ} {k n : ℕ}
    (ha : |a| ≤ M) (hb : |b| ≤ M) (hc : |c| ≤ M)
    (hk : 0 < k) (hn : n ≤ k) (hr : 0 ≤ r) (hr1 : r ≤ 1) (hs : 0 ≤ s) :
    let B := M + M^2 * exp M
    |forwardDifference (forwardDifference
      (spectralRemainder [rate a k, rate b k, r, rate c k] s)) n| ≤
      (64 * B^2 + 32 * B + 4) * exp (4*M) * (k : ℝ) := by
  dsimp only
  let x := rate a k
  let y := rate b k
  let z := rate c k
  let B := M + M^2 * exp M
  let G := exp (4 * M)
  have hM : 0 ≤ M := (abs_nonneg _).trans ha
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have he (d : ℝ) (hd : |d| ≤ M) : 0 ≤ rate d k ∧ rate d k ≤ exp (M / k) :=
    ⟨exp_nonneg _, exp_le_exp.mpr
      (div_le_div_of_nonneg_right ((le_abs_self d).trans hd) hkR.le)⟩
  have hrM : 0 ≤ r ∧ r ≤ exp (M / k) :=
    ⟨hr, hr1.trans (one_le_exp (by positivity))⟩
  have hfour : |spectralRemainder [x,y,r,z] s n| ≤ 64 * G * (k : ℝ)^3 := by
    have h := spectral_rate_cap hk (hn.trans (by omega)) ha hs [y,r,z]
      (by simp [he b hb, he c hc, hrM, y, z])
    norm_num [spectralRemainder, G, x] at h ⊢
    exact h
  have hthree : |spectralRemainder [y,r,z] s (n + 1)| ≤ 16 * G * (k : ℝ)^2 := by
    have h := spectral_rate_cap hk (show n+1 ≤ k+2 by omega) hb hs [r,z]
      (by simp [he c hc, hrM, z])
    norm_num [spectralRemainder, G, y] at h ⊢
    exact h
  have htwo : |spectralRemainder [r,z] s (n + 2)| ≤ 4 * G * (k : ℝ) := by
    have h := spectral_rate_cap hk (show n+2 ≤ k+2 by omega) hc hs [r] (by simp [hrM])
    have hp := positiveRemainder_perm (List.Perm.swap z r [])
      (show ∀ t ∈ [r,z], 0 ≤ t by simp [hr, z, rate, exp_nonneg]) s hs (n+2)
    rw [spectralRemainder, hp]
    simpa [G, z] using h
  have hrate (d : ℝ) (hd : |d| ≤ M) : |rate d k - 1| ≤ B / (k : ℝ) := by
    refine (rate_first_order d hk).trans (div_le_div_of_nonneg_right ?_ hkR.le)
    exact add_le_add hd (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hd 2)
      (exp_le_exp.mpr hd) (exp_nonneg _) (sq_nonneg _))
  have hx2 : |(x - 1)^2| ≤ (B / (k : ℝ))^2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hrate a ha) _
  have hxy : |x + y - 2| ≤ 2 * B / (k : ℝ) := by
    rw [show x + y - 2 = (x - 1) + (y - 1) by ring]
    exact ((abs_add_le _ _).trans (add_le_add (hrate a ha) (hrate b hb))).trans_eq (by ring)
  have hid : forwardDifference (forwardDifference (spectralRemainder [x,y,r,z] s)) n =
      (x - 1)^2 * spectralRemainder [x,y,r,z] s n +
      (x + y - 2) * spectralRemainder [y,r,z] s (n+1) +
      spectralRemainder [r,z] s (n+2) := by
    have h := positiveRemainder_secondDifference x y r z s n
    unfold spectralRemainder forwardDifference at *
    linear_combination (1+s) * h
  rw [hid]
  calc
    _ ≤ |(x - 1)^2 * spectralRemainder [x,y,r,z] s n +
        (x + y - 2) * spectralRemainder [y,r,z] s (n+1)| +
          |spectralRemainder [r,z] s (n+2)| := abs_add_le _ _
    _ ≤ |(x - 1)^2 * spectralRemainder [x,y,r,z] s n| +
        |(x + y - 2) * spectralRemainder [y,r,z] s (n+1)| +
        |spectralRemainder [r,z] s (n+2)| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ (B / (k : ℝ))^2 * (64 * G * (k : ℝ)^3) +
        (2 * B / (k : ℝ)) * (16 * G * (k : ℝ)^2) + 4 * G * (k : ℝ) := by
      rw [abs_mul, abs_mul]
      exact add_le_add (add_le_add
        (mul_le_mul hx2 hfour (abs_nonneg _) (sq_nonneg _))
        (mul_le_mul hxy hthree (abs_nonneg _) (by dsimp [B]; positivity))) htwo
    _ = _ := by dsimp only [G]; field_simp; ring

open MeasureTheory
open D5.S3.Quantum.Measurement.ConditionalSubentropyGuessingBound (simplexCoords)
open NymanBoundedFourthGapSpectralCorrection
  (fourthGap_bounded_spectral_signed_correction)

private theorem slope_from_error {f : ℝ → ℕ → ℝ} {k : ℕ} {u slope e C₀ C₂ s : ℝ}
    (hs : 0 ≤ s) (he : 0 ≤ e) (hC₂ : 0 ≤ C₂)
    (hzero : |f 0 k - u| ≤ C₀ * e)
    (hone : |f 1 k - (u - slope / 2)| ≤ C₀ * e)
    (hcurv : ∀ t ≥ 0, |forwardDifference (forwardDifference (f t)) k| ≤ C₂ * e)
    (hidentity : forwardDifference (f s) k =
      2 * (f 0 k - f 1 k) + (1 / 2 : ℝ) * forwardDifference (forwardDifference (f 1)) k -
        (s / (1 + s)) * forwardDifference (forwardDifference (f s)) k) :
    |forwardDifference (f s) k - slope| ≤ (4 * C₀ + 2 * C₂) * e := by
  have hbase : |2 * (f 0 k - f 1 k) - slope| ≤ 4 * C₀ * e := by
    rw [show 2 * (f 0 k - f 1 k) - slope = 2 * ((f 0 k - u) - (f 1 k - (u - slope/2))) by ring,
      abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hzero hone))
      (by norm_num)).trans_eq (by ring)
  have hhalf : |(1/2 : ℝ) * forwardDifference (forwardDifference (f 1)) k| ≤ C₂*e/2 := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]
    exact (mul_le_mul_of_nonneg_left (hcurv 1 zero_le_one) (by norm_num)).trans_eq (by ring)
  have hlast : |(s / (1+s)) * forwardDifference (forwardDifference (f s)) k| ≤ C₂*e := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ s / (1+s))]
    exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one (by positivity)).mpr (by linarith))).trans
      (hcurv s hs)
  rw [hidentity, show 2 * (f 0 k - f 1 k) + (1/2 : ℝ) *
      forwardDifference (forwardDifference (f 1)) k - (s / (1+s)) *
      forwardDifference (forwardDifference (f s)) k - slope =
      (2 * (f 0 k - f 1 k) - slope) + (1/2 : ℝ) *
      forwardDifference (forwardDifference (f 1)) k - (s / (1+s)) *
      forwardDifference (forwardDifference (f s)) k by ring]
  refine ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add hbase hhalf)) hlast)).trans ?_
  nlinarith [mul_nonneg hC₂ he]

private theorem shifted_bounded_base (a : Fin 3 → ℝ) (cutoff : ℝ) (hcutoff : 0 ≤ cutoff) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k i : ℕ) (lam s : ℝ), 0 < k → i ≤ k →
      0 ≤ lam → lam ≤ cutoff → lam ≤ k → 0 ≤ s →
      let r := 1 - lam / (k : ℝ)
      let A := fun t : Fin 3 → ℝ => (∑ j, t j * a j) - lam * (1 - ∑ j, t j)
      let B := fun t : Fin 3 → ℝ => ((∑ j, t j * (a j)^2) - (A t)^2) / 2
      let I := ∫ t in simplexCoords 4, exp (A t)
      let L := ∫ t in simplexCoords 4, exp (A t) * (6 + B t)
      let F := ∫ t : Fin 2 → ℝ in simplexCoords 3,
        exp (a 1 * t 0 + a 2 * t 1 - lam * (1 - (t 0 + t 1)))
      let H := a 0 * I + F
      let q := s / (1 + s)
      |(1+s) * positiveRemainder [r, rate (a 0) k, rate (a 1) k, rate (a 2) k]
        (k-i) s / (k : ℝ)^3 - (I + (L - (q + (i : ℝ)) * H) / (k : ℝ))| ≤
        C / (k : ℝ)^2 * (1 + (i : ℝ))^2 := by
  let M := ∑ j, |a j|
  have hM : 0 ≤ M := sum_nonneg fun _ _ => abs_nonneg _
  have ha (j : Fin 3) : |a j| ≤ M :=
    single_le_sum (f := fun t => |a t|) (fun _ _ => abs_nonneg _) (mem_univ j)
  let B₀ := M + M^2 * exp M
  let C₂ := (64 * B₀^2 + 32 * B₀ + 4) * exp (4*M)
  have hC₂ : 0 ≤ C₂ := by dsimp [C₂, B₀]; positivity
  obtain ⟨C₀, hC₀, hbase⟩ := fourthGap_bounded_spectral_signed_correction a cutoff hcutoff
  let C₁ := 4*C₀ + 2*C₂
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  refine ⟨C₀+C₁+C₂, by positivity, ?_⟩
  intro k i lam s hk hi hl hcut hlk hs
  dsimp only
  let K := (k : ℝ)
  have hK : 0 < K := by dsimp [K]; exact_mod_cast hk
  let r := 1 - lam / K
  let A := fun t : Fin 3 → ℝ => (∑ j, t j * a j) - lam * (1 - ∑ j, t j)
  let B := fun t : Fin 3 → ℝ => ((∑ j, t j * (a j)^2) - (A t)^2) / 2
  let I := ∫ t in simplexCoords 4, exp (A t)
  let L := ∫ t in simplexCoords 4, exp (A t) * (6 + B t)
  let F := ∫ t : Fin 2 → ℝ in simplexCoords 3,
    exp (a 1 * t 0 + a 2 * t 1 - lam * (1 - (t 0 + t 1)))
  let H := a 0 * I + F
  let e := (K ^ 2)⁻¹
  let u := I + L / K
  let slope := H / K
  let q (t : ℝ) := t / (1 + t)
  let Q := [rate (a 0) k, rate (a 1) k, r, rate (a 2) k]
  let f (t : ℝ) (n : ℕ) := spectralRemainder Q t n / K ^ 3
  have hr : 0 ≤ r := sub_nonneg.mpr ((div_le_one hK).2 hlk)
  have hr1 : r ≤ 1 := sub_le_self _ (div_nonneg hl hK.le)
  have hpos : ∀ t ∈ Q, 0 ≤ t := by simp [Q, rate, exp_nonneg, hr]
  have hperm (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
      positiveRemainder Q n t =
        positiveRemainder [r, rate (a 0) k, rate (a 1) k, rate (a 2) k] n t :=
    positiveRemainder_perm (((List.Perm.swap r (rate (a 1) k) [rate (a 2) k]).cons
      (rate (a 0) k)).trans (List.Perm.swap r (rate (a 0) k)
        [rate (a 1) k, rate (a 2) k])) hpos t ht n
  have hmain (t : ℝ) (ht : 0 ≤ t) : |f t k - (u - q t * slope)| ≤ C₀*e := by
    have hh := hbase k lam t hk hl hcut hlk ht
    change |(1+t) * positiveRemainder [r, rate (a 0) k, rate (a 1) k, rate (a 2) k]
      k t / K^3 - (I + (L - q t * H) / K)| ≤ C₀ / K^2 at hh
    rw [show u - q t * slope = I + (L - q t * H) / K by dsimp [u, slope]; ring]
    simpa only [f, spectralRemainder, hperm k t ht, q, e, K, div_eq_mul_inv] using hh
  have hcurv (t : ℝ) (ht : 0 ≤ t) (n : ℕ) (hn : n ≤ k) :
      |forwardDifference (forwardDifference (f t)) n| ≤ C₂*e := by
    have hh := bounded_second_difference (ha 0) (ha 1) (ha 2) hk hn hr hr1 ht
    have heq : forwardDifference (forwardDifference (f t)) n =
        forwardDifference (forwardDifference (spectralRemainder Q t)) n / K^3 := by
      dsimp [f, forwardDifference]
      ring
    rw [heq, abs_div, abs_of_pos (pow_pos hK _)]
    have hc : |forwardDifference (forwardDifference (spectralRemainder Q t)) n| ≤
        C₂ * K := hh
    refine (div_le_div_of_nonneg_right hc (pow_nonneg hK.le 3)).trans_eq ?_
    dsimp only [e]
    field_simp
  have hidentity : forwardDifference (f s) k =
      2 * (f 0 k - f 1 k) + (1/2 : ℝ) * forwardDifference (forwardDifference (f 1)) k -
        (s / (1+s)) * forwardDifference (forwardDifference (f s)) k := by
    have hh := spectralRemainder_slope_from_one Q hpos s hs k
    dsimp [f, forwardDifference] at hh ⊢
    linear_combination hh / K^3
  have hzero : |f 0 k - u| ≤ C₀*e := by simpa [q] using hmain 0 le_rfl
  have hone : |f 1 k - (u - slope/2)| ≤ C₀*e := by
    have hh := hmain 1 zero_le_one
    rwa [show q 1 * slope = slope / 2 by norm_num [q]; ring] at hh
  have he : 0 ≤ e := inv_nonneg.mpr (sq_nonneg K)
  have hslope := slope_from_error hs he hC₂ hzero hone (fun t ht => hcurv t ht k le_rfl) hidentity
  have hh := backward_affine_approximation (f s) k he hC₀ hC₁ hC₂
    (hmain s hs) hslope (hcurv s hs) i hi
  have heq : u - q s * slope - (i : ℝ) * slope =
      I + (L - (q s + (i : ℝ)) * H) / K := by dsimp [u, slope]; ring
  rw [heq] at hh
  change |(1+s) * positiveRemainder [r, rate (a 0) k, rate (a 1) k, rate (a 2) k]
    (k-i) s / K^3 - (I + (L - (q s + (i : ℝ)) * H) / K)| ≤
    (C₀+C₁+C₂) / K^2 * (1 + (i : ℝ))^2
  simpa only [f, spectralRemainder, hperm (k-i) s hs, q, e, K, div_eq_mul_inv] using hh

open NymanFiniteGapMovingDepth (reciprocalProduct)
open NymanBoundedFourthGapSpectralCorrection (tetrahedron_integral_caps shifted_face_zero)

private theorem bounded_order_zero_cap (a b c : ℝ) (T : List ℝ)
    (hT : ∀ t ∈ T, 0 ≤ t) {k : ℕ} (hk : 0 < k) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    |(1+s) * positiveRemainder (T ++ [r,rate a k,rate b k,rate c k]) 0 s /
      (k : ℝ)^3| ≤ exp |a| := by
  let x := rate a k
  let xs := [rate b k,rate c k] ++ T
  have hxs : ∀ t ∈ xs, 0 ≤ t := by
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl | rfl <;> unfold rate <;> positivity
    · exact hT t ht
  have hb : ∀ t ∈ [r,x,rate b k,rate c k], 0 ≤ t := by simp [x,rate,exp_nonneg,hr]
  have hpos : ∀ t ∈ T ++ [r,x,rate b k,rate c k], 0 ≤ t := by
    intro t ht
    exact (List.mem_append.mp ht).elim (hT t) (hb t)
  have hp : List.Perm (T ++ [r,x,rate b k,rate c k]) (x::r::xs) :=
    List.Perm.trans List.perm_append_comm ((List.Perm.swap x r [rate b k,rate c k]).append_right T)
  rw [positiveRemainder_perm hp hpos s hs 0]
  have ht : ∀ t ∈ r::xs, 0 ≤ t := by simpa using And.intro hr hxs
  have hnonneg : 0 ≤ positiveRemainder (x::r::xs) 0 s := by
    apply positiveRemainder_nonneg _ _ s hs 0
    intro t hp
    exact (List.mem_cons.mp hp).elim (fun h => h ▸ exp_nonneg _) (ht t)
  have hle := rate_normalized_le a hk (r::xs) ht 0 hs
  have hz : positiveRemainder (x::r::xs) 0 0 = 1 := by simp [positiveRemainder.eq_1,reciprocalProduct]
  rw [hz,mul_one] at hle
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [abs_of_nonneg (div_nonneg (mul_nonneg (by positivity) hnonneg) (by positivity))]
  exact (div_le_self (mul_nonneg (by positivity) hnonneg)
    (one_le_pow₀ hkR)).trans hle

theorem fourthGap_bounded_fixed_tail_signed_correction (a : Fin 3 → ℝ) (cutoff : ℝ)
    (hcutoff : 0 ≤ cutoff) (T : List ℝ) (hT : ∀ t ∈ T, 0 ≤ t ∧ t < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k i : ℕ) (lam s : ℝ), 0 < k → i ≤ k →
      0 ≤ lam → lam ≤ cutoff → lam ≤ k → 0 ≤ s →
      let r := 1 - lam / (k : ℝ)
      let A := fun t : Fin 3 → ℝ => (∑ j, t j * a j) - lam * (1 - ∑ j, t j)
      let B := fun t : Fin 3 → ℝ => ((∑ j, t j * (a j)^2) - (A t)^2) / 2
      let I := ∫ t in simplexCoords 4, exp (A t)
      let L := ∫ t in simplexCoords 4, exp (A t) * (6 + B t)
      let F := ∫ t : Fin 2 → ℝ in simplexCoords 3,
        exp (a 1 * t 0 + a 2 * t 1 - lam * (1 - (t 0 + t 1)))
      let H := a 0 * I + F
      let q := s / (1 + s)
      let M := (T.map fun t => (1-t)⁻¹).prod
      let μ := (T.map fun t => t/(1-t)).sum
      |(1+s) * positiveRemainder (T ++ [r,rate (a 0) k,rate (a 1) k,rate (a 2) k])
        (k-i) s / (k : ℝ)^3 - M * (I + (L - (q + (i : ℝ) + μ) * H) / (k : ℝ))| ≤
        C / (k : ℝ)^2 * (1 + (i : ℝ))^2 := by
  induction T with
  | nil => simpa using shifted_bounded_base a cutoff hcutoff
  | cons t T ih =>
    obtain ⟨ht, ht'⟩ := hT t (List.mem_cons_self ..)
    have hrest (x : ℝ) (hx : x ∈ T) := hT x (List.mem_cons_of_mem _ hx)
    obtain ⟨C, hC, happrox⟩ := ih hrest
    let E := exp |a 0|
    let M := tailMass T
    let μ := tailShift T
    let R := cutoff + ∑ j, |a j|
    let Hmax := |M| * (|a 0| * (exp R / 6) + exp R / 2)
    let D := E + (E + C) / (1-t) + t * Hmax / (1-t)^2
    let C' := (2 * (C + D) / (1-t)) * (6 / (1-t))^2
    have hden : 0 < 1-t := sub_pos.mpr ht'
    have hD : 0 ≤ D := by dsimp [D,E,Hmax]; positivity
    refine ⟨C', by dsimp [C']; positivity, ?_⟩
    intro k i lam s hk hi hl hlim hlk hs
    dsimp only
    let K := (k : ℝ)
    have hkR : 0 < K := by dsimp [K]; exact_mod_cast hk
    have hkOne : 1 ≤ K := by dsimp [K]; exact_mod_cast hk
    let r := 1 - lam / K
    let A := fun x : Fin 3 → ℝ => (∑ j, x j * a j) - lam * (1 - ∑ j, x j)
    let B := fun x : Fin 3 → ℝ => ((∑ j, x j * (a j)^2) - (A x)^2) / 2
    let I := ∫ x in simplexCoords 4, exp (A x)
    let L := ∫ x in simplexCoords 4, exp (A x) * (6 + B x)
    let F := ∫ x : Fin 2 → ℝ in simplexCoords 3,
      exp (a 1 * x 0 + a 2 * x 1 - lam * (1 - (x 0 + x 1)))
    let H := a 0 * I + F
    let q := s / (1+s)
    let e := (K ^ 2)⁻¹
    let u := M * (I + (L - (q + K + μ) * H) / K)
    let v := M * H / K
    let Q := [r,rate (a 0) k,rate (a 1) k,rate (a 2) k]
    let f (n : ℕ) := (1+s) * positiveRemainder (T ++ Q) n s / K^3
    let g (n : ℕ) := (1+s) * positiveRemainder ((t::T) ++ Q) n s / K^3
    have he : 0 ≤ e := inv_nonneg.mpr (sq_nonneg K)
    have hweight : 1 ≤ e * (1+K)^2 := by
      rw [show e * (1+K)^2 = (1+K)^2 / K^2 by dsimp [e]; ring]
      exact (one_le_div (sq_pos_of_pos hkR)).2
        (pow_le_pow_left₀ hkR.le (le_add_of_nonneg_left zero_le_one) 2)
    have hr : 0 ≤ r := sub_nonneg.mpr ((div_le_one hkR).2 hlk)
    have hfg (n : ℕ) : g (n+1) = f (n+1) + t * g n := by
      dsimp [g,f]
      rw [positiveRemainder.eq_3]
      ring
    have heq (n : ℕ) (hn : n ≤ k) :
        M * (I + (L - (q + ((k-n : ℕ) : ℝ) + μ) * H) / K) = u + v * (n : ℝ) := by
      rw [Nat.cast_sub hn]
      dsimp [u,v,K]
      ring
    have hf (n : ℕ) (hn : n ≤ k) : |f n - (u+v*(n:ℝ))| ≤ C*e*(1+((k-n:ℕ):ℝ))^2 := by
      have hh := happrox k (k-n) lam s hk (Nat.sub_le ..) hl hlim hlk hs
      dsimp only at hh
      rw [Nat.sub_sub_self hn] at hh
      change |f n - M * (I + (L - (q + ((k-n : ℕ) : ℝ) + μ) * H) / K)| ≤
        C / K^2 * (1 + ((k-n : ℕ) : ℝ))^2 at hh
      rw [heq n hn] at hh
      simpa only [e, div_eq_mul_inv] using hh
    have hf₀ : |f 0| ≤ E := bounded_order_zero_cap _ _ _ T
      (fun x hx => (hrest x hx).1) hk hr hs
    have hg₀ : |g 0| ≤ E := bounded_order_zero_cap _ _ _ (t::T)
      (fun x hx => (hT x hx).1) hk hr hs
    have huv := hf 0 (Nat.zero_le _)
    simp only [Nat.cast_zero,mul_zero,add_zero,Nat.sub_zero] at huv
    have hsum : 0 ≤ ∑ j, |a j| := sum_nonneg fun _ _ => abs_nonneg _
    have hR : 0 ≤ R := add_nonneg hcutoff hsum
    have ha (j : Fin 3) : |a j| ≤ R :=
      (single_le_sum (f := fun x => |a x|) (fun _ _ => abs_nonneg _) (mem_univ j)).trans
        (le_add_of_nonneg_left hcutoff)
    have hlR : lam ≤ R := hlim.trans (le_add_of_nonneg_right hsum)
    have hI : |I| ≤ exp R / 6 := (tetrahedron_integral_caps a ha hl hlR).1
    have hF : |F| ≤ exp R / 2 := (shifted_face_zero hR (ha 1) (ha 2) hk hl hlR hlk).2
    have hH : |H| ≤ |a 0| * (exp R / 6) + exp R / 2 := by
      refine (abs_add_le _ _).trans (add_le_add ?_ hF)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hI (abs_nonneg _)
    have hv : |v| ≤ Hmax := by
      dsimp only [v,Hmax]
      rw [abs_div,abs_of_pos hkR,abs_mul]
      exact (div_le_self (by positivity) hkOne).trans
        (mul_le_mul_of_nonneg_left hH (abs_nonneg _))
    have hzero : |g 0 - (u/(1-t)-t*v/(1-t)^2)| ≤ D*e*(1+K)^2 :=
      (affine_tail_zero_error (exp_nonneg _) ht ht' hweight (f 0) (g 0) hf₀ hg₀ huv).trans (by
        dsimp only [D]
        gcongr)
    have hmodel : (u+v*((k-i:ℕ):ℝ))/(1-t)-t*v/(1-t)^2 =
        tailMass (t::T)*(I+(L-(q+(i:ℝ)+tailShift (t::T))*H)/K) := by
      rw [Nat.cast_sub hi]
      dsimp only [u,v,tailMass,tailShift,List.map_cons,List.prod_cons,List.sum_cons]
      change (M*(I+(L-(q+K+μ)*H)/K)+M*H/K*(K-(i:ℝ)))/(1-t)-t*(M*H/K)/(1-t)^2 =
        (1-t)⁻¹*M*(I+(L-(q+(i:ℝ)+(t/(1-t)+μ))*H)/K)
      field_simp [hden.ne',hkR.ne']
      ring
    have hres := affine_tail_bound ht ht' he hC hD k f g hfg hf hzero (k-i) (Nat.sub_le ..)
    rw [hmodel,Nat.sub_sub_self hi] at hres
    change |g (k-i) - tailMass (t::T)*(I+(L-(q+(i:ℝ)+tailShift (t::T))*H)/K)| ≤
      C' / K^2 * (1+(i:ℝ))^2
    simpa only [e,C',div_eq_mul_inv] using hres

end D5.S3.Analytic.ShiftedXiPoisson.NymanBoundedFourthGapFixedTailCorrection
