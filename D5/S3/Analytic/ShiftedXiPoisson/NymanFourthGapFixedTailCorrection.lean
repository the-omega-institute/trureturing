/- GID: D5/S3/Analytic/ShiftedXiPoisson/NymanFourthGapFixedTailCorrection
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/NymanFourthGapFixedTailCorrection
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Algebra.Ring.GeomSum]
   utility: none
   digest: Determine the signed cutoff correction after fixed geometric tails and order shifts. -/

import D5.S3.Analytic.ShiftedXiPoisson.NymanFourthGapSpectralCorrection

/-! The geometric mass and the first count moment of the tail determine the signed correction. -/

set_option autoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.NymanFourthGapFixedTailCorrection

open NymanFiniteGapMovingDepth (positiveRemainder reciprocalProduct positiveRemainder_difference
  positiveRemainder_nonneg)
open NymanThreeGapSplitting (rate envelope triangle simplexExp homogeneous_pair_le
  homogeneous_triple_le)
open NymanTwoGapFixedTail (remainder_cons_bound)
open NymanCriticalPairing (positiveRemainder_perm)
open NymanFourthGapSpectralCorrection (fourthGap_spectral_first_correction rate_first_order
  rate_normalized_le)

local notation "P" => positiveRemainder

private theorem rates_mesh_three (a : ℝ) {k : ℕ} (hk : 0 < k) :
    rate (3*a) (3*k) = rate a k := by
  unfold rate
  push_cast
  congr 1
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  field_simp

private theorem singleton_bound (a : ℝ) {k m : ℕ} (hk : 0 < k) (hm : m ≤ 3*k) :
    P [rate a k] m 0 ≤ Real.exp (3*|a|) := by
  rw [NymanTwoGapSplitting.singleton]
  simp only [zero_mul, add_zero, inv_one, mul_one, rate, ← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hmR : (m : ℝ) ≤ 3*(k : ℝ) := by exact_mod_cast hm
  have ha : a / (k:ℝ) ≤ |a| / (k:ℝ) := div_le_div_of_nonneg_right (le_abs_self _) hkR.le
  calc
    _ ≤ (m : ℝ) * (|a| / (k:ℝ)) := mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _)
    _ ≤ (3*(k:ℝ)) * (|a| / (k:ℝ)) := mul_le_mul_of_nonneg_right hmR (by positivity)
    _ = _ := by field_simp

private theorem weighted_head_cap (a : ℝ) (xs : List ℝ) {k : ℕ} (hk : 0 < k)
    (hxs : ∀ x ∈ xs, 0 ≤ x) {r s M : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (hs : 0 ≤ s)
    (hM : 1 ≤ M) (hbound : ∀ m ≤ 3*k, P (rate a k :: xs) m 0 ≤ M)
    (m : ℕ) (hm : m ≤ 3*k) :
    (1-r)*(1+s)*P (rate a k :: r :: xs) m s ≤ Real.exp |a| * M := by
  have hx : 0 ≤ rate a k := by unfold rate; positivity
  have hrxs : ∀ x ∈ r::xs, 0 ≤ x := by simpa using And.intro hr hxs
  have hpos : ∀ x ∈ rate a k :: r :: xs, 0 ≤ x := by simpa using And.intro hx hrxs
  have hpos' : ∀ x ∈ rate a k :: xs, 0 ≤ x := by simpa using And.intro hx hxs
  have hperm := positiveRemainder_perm (List.Perm.swap r (rate a k) xs) hpos 0 le_rfl m
  have hcap := remainder_cons_bound hr hr' le_rfl (rate a k :: xs) hpos' hM (3*k) hbound m hm
  have hden : 0 < 1-r := sub_pos.mpr hr'
  rw [mul_assoc]
  calc
    _ ≤ (1-r)*(Real.exp |a| * P (rate a k :: r :: xs) m 0) :=
      mul_le_mul_of_nonneg_left (rate_normalized_le a hk (r::xs) hrxs m hs) hden.le
    _ = Real.exp |a| * ((1-r)*P (r :: rate a k :: xs) m 0) := by rw [hperm]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by
      rw [mul_comm]
      exact (le_div_iff₀ hden).1 hcap) (Real.exp_nonneg _)

set_option autoImplicit false

/-- Forward difference in the remainder order with the rates held fixed. -/
private def forwardDifference (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  f (n + 1) - f n

private noncomputable def spectralRemainder (rates : List ℝ) (s : ℝ) (n : ℕ) : ℝ :=
  (1 + s) * positiveRemainder rates n s

private theorem positiveRemainder_secondDifference (x y r z s : ℝ) (n : ℕ) :
    forwardDifference (forwardDifference (fun m => positiveRemainder [x, y, r, z] m s)) n =
      (x - 1)^2 * positiveRemainder [x, y, r, z] n s +
        (x + y - 2) * positiveRemainder [y, r, z] (n + 1) s +
        positiveRemainder [r, z] (n + 2) s := by
  have hx (m : ℕ) :
      positiveRemainder [x, y, r, z] (m + 1) s =
        positiveRemainder [y, r, z] (m + 1) s + x * positiveRemainder [x, y, r, z] m s := by
    rw [positiveRemainder.eq_3]
  have hy :
      positiveRemainder [y, r, z] (n + 2) s =
        positiveRemainder [r, z] (n + 2) s + y * positiveRemainder [y, r, z] (n + 1) s := by
    rw [positiveRemainder.eq_3]
  unfold forwardDifference
  linear_combination hx (n + 1) + (x - 2) * hx n + hy

private theorem spectralRemainder_difference (rates : List ℝ) (hr : ∀ r ∈ rates, 0 ≤ r)
    (s : ℝ) (hs : 0 ≤ s) (n : ℕ) :
    spectralRemainder rates s n - spectralRemainder rates 0 n =
      -(s / (1 + s)) * forwardDifference (spectralRemainder rates s) n := by
  have h := positiveRemainder_difference rates hr s hs n
  have hden : 1 + s ≠ 0 := by positivity
  have hq : (s / (1 + s)) * (1 + s) = s := div_mul_cancel₀ _ hden
  simp only [spectralRemainder, forwardDifference, add_zero, one_mul]
  rw [← mul_sub, ← mul_assoc, neg_mul, hq]
  linear_combination -h

private theorem spectralRemainder_slope_difference (rates : List ℝ) (hr : ∀ r ∈ rates, 0 ≤ r)
    (s : ℝ) (hs : 0 ≤ s) (n : ℕ) :
    forwardDifference (spectralRemainder rates s) n -
        forwardDifference (spectralRemainder rates 0) n =
      -(s / (1 + s)) * forwardDifference (forwardDifference (spectralRemainder rates s)) n := by
  have hnext := spectralRemainder_difference rates hr s hs (n + 1)
  have hcurrent := spectralRemainder_difference rates hr s hs n
  unfold forwardDifference at hnext hcurrent ⊢
  linear_combination hnext - hcurrent

private theorem spectralRemainder_slope_one (rates : List ℝ) (hr : ∀ r ∈ rates, 0 ≤ r)
    (n : ℕ) :
    forwardDifference (spectralRemainder rates 1) n =
      2 * (spectralRemainder rates 0 n - spectralRemainder rates 1 n) := by
  have h := spectralRemainder_difference rates hr 1 zero_le_one n
  norm_num at h
  linear_combination 2 * h

private theorem spectralRemainder_slope_from_one (rates : List ℝ) (hr : ∀ r ∈ rates, 0 ≤ r)
    (s : ℝ) (hs : 0 ≤ s) (n : ℕ) :
    forwardDifference (spectralRemainder rates s) n =
      2 * (spectralRemainder rates 0 n - spectralRemainder rates 1 n) +
        (1 / 2 : ℝ) * forwardDifference (forwardDifference (spectralRemainder rates 1)) n -
        (s / (1 + s)) * forwardDifference (forwardDifference (spectralRemainder rates s)) n := by
  have hslope := spectralRemainder_slope_difference rates hr s hs n
  have hone := spectralRemainder_slope_difference rates hr 1 zero_le_one n
  norm_num at hone
  linear_combination hslope - hone + spectralRemainder_slope_one rates hr n

private theorem second_difference_cap (a b c : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k n : ℕ) (r s : ℝ), 0 < k → n ≤ k →
      0 ≤ r → r < 1 → 0 ≤ s →
      let f := spectralRemainder [rate a k, rate b k, r, rate c k] s
      |(1-r) * forwardDifference (forwardDifference f) n| ≤ C := by
  let EA := Real.exp |a|
  let EB := Real.exp |b|
  let EC := Real.exp |c|
  let M := envelope (3*a) (3*b) (3*c)
  let N := envelope (3*b) (3*c) (3*a)
  let U := Real.exp (3*|c|)
  let Aa := |a| + |a| ^ 2 * EA
  let Bb := |b| + |b| ^ 2 * EB
  have hM : 1 ≤ M := by
    dsimp [M, envelope]
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr ((abs_nonneg _).trans (le_max_left ..))
  have hN : 1 ≤ N := by
    dsimp [N, envelope]
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr ((abs_nonneg _).trans (le_max_left ..))
  have hU : 1 ≤ U := by
    dsimp [U]
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by positivity)
  refine ⟨Aa^2*(EA*(12^2*M)) + (Aa+Bb)*(EB*(12*N)) + EC*U, by
    dsimp [Aa, Bb, EA, EB, EC, M, N, U, envelope]; positivity, ?_⟩
  intro k n r s hk hn hr hr' hs
  let x := rate a k
  let y := rate b k
  let z := rate c k
  let W := (1-r)*(1+s)
  let K := (k : ℝ)
  have hK : 0 < K := by dsimp [K]; exact_mod_cast hk
  have hK1 : 1 ≤ K := by dsimp [K]; exact_mod_cast hk
  have hWs : 0 ≤ W := by dsimp [W]; positivity
  have hfour : ∀ t ∈ [x,y,r,z], 0 ≤ t := by simp [x,y,z,rate,Real.exp_nonneg,hr]
  have hthree : ∀ t ∈ [y,r,z], 0 ≤ t := by simp [y,z,rate,Real.exp_nonneg,hr]
  have htwo : ∀ t ∈ [r,z], 0 ≤ t := by simp [z,rate,Real.exp_nonneg,hr]
  have hk1 (m : ℕ) (hm : m ≤ 3*k) : ((m : ℝ)+1) ≤ 12*K := by
    have hmR : (m : ℝ) ≤ 3*K := by dsimp [K]; exact_mod_cast hm
    linarith
  have hfour0 : ∀ m ≤ 3*k, P [x,y,z] m 0 ≤ (12*K)^2*M := by
    intro m hm
    have h := homogeneous_triple_le (3*a) (3*b) (3*c) hm
    rw [rates_mesh_three a hk, rates_mesh_three b hk, rates_mesh_three c hk] at h
    refine h.trans ?_
    gcongr
    linarith [hk1 m hm]
  have hthree0 : ∀ m ≤ 3*k, P [y,z] m 0 ≤ 12*K*N := by
    intro m hm
    have h := homogeneous_pair_le (3*b) (3*c) (3*a) hm
    rw [rates_mesh_three b hk, rates_mesh_three c hk] at h
    refine h.trans ?_
    gcongr
    linarith [hk1 m hm]
  have hM' : 1 ≤ (12*K)^2*M := by
    calc
      1 = 1*1 := by ring
      _ ≤ _ := mul_le_mul (by nlinarith) hM zero_le_one (by positivity)
  have hN' : 1 ≤ 12*K*N := by
    calc
      1 = 1*1 := by ring
      _ ≤ _ := mul_le_mul (by linarith) hN zero_le_one (by positivity)
  have hpc : W*P [x,y,r,z] n s ≤ EA*((12*K)^2*M) := by
    have hp := positiveRemainder_perm ((List.Perm.swap r y [z]).cons x) hfour s hs n
    rw [hp]
    exact weighted_head_cap a [y,z] hk (by simp [y,z,rate,Real.exp_nonneg])
      hr hr' hs hM' hfour0 n (by omega)
  have hqc : W*P [y,r,z] (n+1) s ≤ EB*(12*K*N) :=
    weighted_head_cap b [z] hk (by simp [z,rate,Real.exp_nonneg])
      hr hr' hs hN' hthree0 (n+1) (by omega)
  have hrc : W*P [r,z] (n+2) s ≤ EC*U := by
    rw [positiveRemainder_perm (List.Perm.swap z r []) htwo s hs (n+2)]
    exact weighted_head_cap c [] hk (by simp) hr hr' hs hU
      (fun m hm => singleton_bound c hk hm) (n+2) (by omega)
  have hx : |x-1| ≤ Aa/K := rate_first_order a hk
  have hy : |y-1| ≤ Bb/K := rate_first_order b hk
  have hxy : |x+y-2| ≤ (Aa+Bb)/K := by
    calc
      _ = |(x-1)+(y-1)| := by ring_nf
      _ ≤ |x-1|+|y-1| := abs_add_le ..
      _ ≤ Aa/K+Bb/K := add_le_add hx hy
      _ = _ := by ring
  have hpc₀ := mul_nonneg hWs (positiveRemainder_nonneg _ hfour s hs n)
  have hqc₀ := mul_nonneg hWs (positiveRemainder_nonneg _ hthree s hs (n+1))
  have hrc₀ := mul_nonneg hWs (positiveRemainder_nonneg _ htwo s hs (n+2))
  have heq :
      (1-r)*forwardDifference (forwardDifference (spectralRemainder [x,y,r,z] s)) n =
        (x-1)^2*(W*P [x,y,r,z] n s) + (x+y-2)*(W*P [y,r,z] (n+1) s) +
        W*P [r,z] (n+2) s := by
    have h := positiveRemainder_secondDifference x y r z s n
    dsimp [spectralRemainder, forwardDifference, W] at h ⊢
    linear_combination ((1-r)*(1+s))*h
  change |(1-r)*forwardDifference (forwardDifference (spectralRemainder [x,y,r,z] s)) n| ≤ _
  rw [heq]
  have ha : |(x-1)^2*(W*P [x,y,r,z] n s)| ≤ Aa^2*(EA*(12^2*M)) := by
    rw [abs_mul, abs_pow, abs_of_nonneg hpc₀]
    calc
      _ ≤ (Aa/K)^2*(EA*((12*K)^2*M)) := by gcongr
      _ = _ := by field_simp [hK.ne']
  have hb : |(x+y-2)*(W*P [y,r,z] (n+1) s)| ≤ (Aa+Bb)*(EB*(12*N)) := by
    rw [abs_mul, abs_of_nonneg hqc₀]
    calc
      _ ≤ (Aa+Bb)/K*(EB*(12*K*N)) := by gcongr
      _ = _ := by field_simp [hK.ne']
  exact (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add ha hb))
    (by rwa [abs_of_nonneg hrc₀]))

private theorem backward_affine_approximation (f : ℕ → ℝ) (k : ℕ)
    {u h e C₀ C₁ C₂ : ℝ} (he : 0 ≤ e) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hbase : |f k - u| ≤ C₀*e)
    (hslope : |forwardDifference f k - h| ≤ C₁*e)
    (hsecond : ∀ n ≤ k, |forwardDifference (forwardDifference f) n| ≤ C₂*e) :
    ∀ i ≤ k, |f (k-i) - (u-(i : ℝ)*h)| ≤ (C₀+C₁+C₂)*e*(1+(i : ℝ))^2 := by
  let K := C₀+C₁+C₂
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hs : ∀ i ≤ k, |forwardDifference f (k-i)-h| ≤ (C₁+C₂*(i : ℝ))*e := by
    intro i
    induction i with
    | zero => simpa using hslope
    | succ i ih =>
      intro hi
      have hi' : i ≤ k := by omega
      let n := k-(i+1)
      have hn : k-i = n+1 := by dsimp [n]; omega
      have hprev := ih hi'
      rw [hn] at hprev
      have hdiff := hsecond n (Nat.sub_le ..)
      have hEq : forwardDifference f n - h =
          (forwardDifference f (n+1) - h) - forwardDifference (forwardDifference f) n := by
        dsimp [forwardDifference]
        ring
      change |forwardDifference f n-h| ≤ _
      rw [hEq]
      calc
        _ ≤ |forwardDifference f (n+1)-h|+|forwardDifference (forwardDifference f) n| :=
          by simpa only [sub_zero, zero_sub, abs_neg] using
            (abs_sub_le (forwardDifference f (n+1)-h) 0 (forwardDifference (forwardDifference f) n))
        _ ≤ (C₁+C₂*(i:ℝ))*e + C₂*e := add_le_add hprev hdiff
        _ = _ := by push_cast; ring
  intro i
  induction i with
  | zero =>
    intro _
    simp only [Nat.sub_zero, Nat.cast_zero, zero_mul, sub_zero, add_zero, one_pow, mul_one]
    exact hbase.trans (mul_le_mul_of_nonneg_right (by linarith) he)
  | succ i ih =>
    intro hi
    have hi' : i ≤ k := by omega
    let n := k-(i+1)
    have hn : k-i = n+1 := by dsimp [n]; omega
    have hprev := ih hi'
    rw [hn] at hprev
    have hslope' := hs (i+1) hi
    change |forwardDifference f n-h| ≤ _ at hslope'
    have hEq : f n - (u-((i+1:ℕ):ℝ)*h) =
        (f (n+1) - (u-(i:ℝ)*h)) - (forwardDifference f n-h) := by
      dsimp [forwardDifference]
      push_cast
      ring
    change |f n - (u-((i+1:ℕ):ℝ)*h)| ≤ _
    rw [hEq]
    have hiR : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    have hscalar : C₁+C₂*((i+1:ℕ):ℝ) ≤ K*(1+((i+1:ℕ):ℝ)) := by
      dsimp [K]; push_cast
      nlinarith [mul_nonneg hC₀ hiR, mul_nonneg hC₁ hiR]
    calc
      _ ≤ |f (n+1) - (u-(i:ℝ)*h)| + |forwardDifference f n-h| := by
        simpa only [sub_zero, zero_sub, abs_neg] using
          (abs_sub_le (f (n+1)-(u-(i:ℝ)*h)) 0 (forwardDifference f n-h))
      _ ≤ K*e*(1+(i:ℝ))^2 + (C₁+C₂*((i+1:ℕ):ℝ))*e := add_le_add hprev hslope'
      _ ≤ K*e*(1+(i:ℝ))^2 + (K*(1+((i+1:ℕ):ℝ)))*e := by gcongr
      _ ≤ K*e*(1+((i+1:ℕ):ℝ))^2 := by
        push_cast
        have hh := mul_nonneg (mul_nonneg hK he) (by linarith : 0 ≤ (i:ℝ)+1)
        nlinarith

private theorem base_order_correction (a b c : ℝ) :
    let A := ∫ u in triangle, simplexExp a b c u
    let L := fun x y : ℝ => ∫ t in (0 : ℝ)..1, Real.exp (x*t+y*(1-t))
    let S := L a b+L b c+L c a
    let D := L a b+c*A
    let H := a*A+L b c
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k i : ℕ) (r s : ℝ), 0 < k → i ≤ k →
      0 ≤ r → r < 1 → 0 ≤ s →
      let B := S/2-r/(1-r)*D-s/(1+s)*H
      |(1-r)*(1+s)*P [r,rate a k,rate b k,rate c k] (k-i) s/(k:ℝ)^2 -
        (A+(B-(i:ℝ)*H)/k)| ≤ C/((k:ℝ)*(1-r))^2*(1+(i:ℝ))^2 := by
  dsimp only
  let A := ∫ u in triangle, simplexExp a b c u
  let L := fun x y : ℝ => ∫ t in (0 : ℝ)..1, Real.exp (x*t+y*(1-t))
  let S := L a b+L b c+L c a
  let D := L a b+c*A
  let H := a*A+L b c
  obtain ⟨C₀,hC₀,hbase⟩ := fourthGap_spectral_first_correction a b c
  obtain ⟨C₂,hC₂,hcurv⟩ := second_difference_cap a b c
  let C₁ := 4*C₀+2*C₂
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  refine ⟨C₀+C₁+C₂, by positivity, ?_⟩
  intro k i r s hk hi hr hr' hs
  let K := (k:ℝ)
  let e := ((K*(1-r))^2)⁻¹
  let Q := [rate a k,rate b k,r,rate c k]
  let f (t : ℝ) (n : ℕ) := (1-r)*spectralRemainder Q t n/K^2
  let slope := H/K
  let u := A+(S/2-r/(1-r)*D)/K
  let q (t : ℝ) := t/(1+t)
  have hK : 0 < K := by dsimp [K]; exact_mod_cast hk
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hdelta : 0 < K*(1-r) := by positivity
  have hlambda : K*(1-r) ≤ K := by nlinarith [mul_nonneg hK.le hr]
  have hpos : ∀ t ∈ Q, 0 ≤ t := by simp [Q,rate,Real.exp_nonneg,hr]
  have hperm (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
      P Q n t = P [r,rate a k,rate b k,rate c k] n t := by
    exact positiveRemainder_perm (((List.Perm.swap r (rate b k) [rate c k]).cons (rate a k)).trans
      (List.Perm.swap r (rate a k) [rate b k,rate c k])) hpos t ht n
  have hmain (t : ℝ) (ht : 0 ≤ t) : |f t k-(u-q t*slope)| ≤ C₀*e := by
    have h := hbase k r t hk hr hr' ht
    dsimp only at h
    have hEq : u-q t*slope = A+(S/2-r/(1-r)*D-q t*H)/K := by dsimp [u,slope]; ring
    rw [hEq]
    simpa only [f,spectralRemainder,hperm k t ht,← mul_assoc,q,e,div_eq_mul_inv] using h
  have hcurvature (t : ℝ) (ht : 0 ≤ t) (n : ℕ) (hn : n ≤ k) :
      |forwardDifference (forwardDifference (f t)) n| ≤ C₂*e := by
    have h := hcurv k n r t hk hn hr hr' ht
    have hEq : forwardDifference (forwardDifference (f t)) n =
        ((1-r)*forwardDifference (forwardDifference (spectralRemainder Q t)) n)/K^2 := by
      dsimp [f,forwardDifference]
      ring
    rw [hEq,abs_div,abs_of_nonneg (sq_nonneg K)]
    calc
      _ ≤ C₂/K^2 := div_le_div_of_nonneg_right h (sq_nonneg _)
      _ ≤ C₂*e := by
        rw [← div_eq_mul_inv]
        exact div_le_div_of_nonneg_left hC₂ (by positivity) (pow_le_pow_left₀ hdelta.le hlambda _)
  have hzero := hmain 0 (by norm_num)
  have hone := hmain 1 (by norm_num)
  have hzero' : |f 0 k-u| ≤ C₀*e := by simpa [q] using hzero
  have hone' : |f 1 k-(u-slope/2)| ≤ C₀*e := by
    have hq : q 1 = (1/2 : ℝ) := by norm_num [q]
    rw [hq] at hone
    simpa only [div_eq_mul_inv, one_mul, mul_comm (2:ℝ)⁻¹] using hone
  have hnumer : |2*(f 0 k-f 1 k)-slope| ≤ (4*C₀)*e := by
    rw [show 2*(f 0 k-f 1 k)-slope = 2*((f 0 k-u)-(f 1 k-(u-slope/2))) by ring,
      abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    calc
      _ ≤ 2*(|f 0 k-u|+|f 1 k-(u-slope/2)|) :=
        mul_le_mul_of_nonneg_left (by
          simpa only [sub_zero, zero_sub, abs_neg] using (abs_sub_le (f 0 k-u) 0 (f 1 k-(u-slope/2))))
          (by norm_num)
      _ ≤ 2*(C₀*e+C₀*e) := by gcongr
      _ = _ := by ring
  have htransport := spectralRemainder_slope_from_one Q hpos s hs k
  have hdiff : forwardDifference (f s) k-slope =
      (2*(f 0 k-f 1 k)-slope) +
      (1/2)*forwardDifference (forwardDifference (f 1)) k -
      q s*forwardDifference (forwardDifference (f s)) k := by
    dsimp [f,forwardDifference,q] at htransport ⊢
    linear_combination ((1-r)/K^2)*htransport
  have hq₀ : 0 ≤ q s := by dsimp [q]; positivity
  have hq₁ : q s ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have hfac : |(1/2:ℝ)*forwardDifference (forwardDifference (f 1)) k| ≤ C₂*e := by
    rw [abs_mul,show |(1/2:ℝ)| = 1/2 by norm_num]
    exact (mul_le_mul_of_nonneg_left (hcurvature 1 (by norm_num) k le_rfl) (by norm_num)).trans
      (by nlinarith [mul_nonneg hC₂ he])
  have hqs : |q s*forwardDifference (forwardDifference (f s)) k| ≤ C₂*e := by
    rw [abs_mul,abs_of_nonneg hq₀]
    exact (mul_le_mul_of_nonneg_left (hcurvature s hs k le_rfl) hq₀).trans
      (mul_le_of_le_one_left (mul_nonneg hC₂ he) hq₁)
  have hslope : |forwardDifference (f s) k-slope| ≤ C₁*e := by
    rw [hdiff]
    calc
      _ ≤ |2*(f 0 k-f 1 k)-slope| + |(1/2:ℝ)*forwardDifference (forwardDifference (f 1)) k| +
          |q s*forwardDifference (forwardDifference (f s)) k| :=
        by
          rw [sub_eq_add_neg]
          exact (abs_add_le ..).trans (add_le_add (abs_add_le ..) (abs_neg _).le)
      _ ≤ (4*C₀)*e + C₂*e + C₂*e := add_le_add (add_le_add hnumer hfac) hqs
      _ = _ := by dsimp [C₁]; ring
  have hfinal := backward_affine_approximation (f s) k he hC₀ hC₁ hC₂ (hmain s hs) hslope
    (hcurvature s hs) i hi
  have hEq : u-q s*slope-(i:ℝ)*slope = A+(S/2-r/(1-r)*D-q s*H-(i:ℝ)*H)/K :=
    by dsimp [u,slope]; ring
  rw [hEq] at hfinal
  simpa only [f,spectralRemainder,hperm (k-i) s hs,← mul_assoc,q,e,div_eq_mul_inv] using hfinal

private theorem affine_tail_bound {t a b e C D : ℝ} (ht : 0 ≤ t) (ht' : t < 1)
    (he : 0 ≤ e) (hC : 0 ≤ C) (hD : 0 ≤ D) (k : ℕ) (f g : ℕ → ℝ)
    (hfg : ∀ n, g (n + 1) = f (n + 1) + t * g n)
    (hf : ∀ n ≤ k, |f n - (a + b * (n : ℝ))| ≤ C * e * (1 + ((k - n : ℕ) : ℝ))^2)
    (hg : |g 0 - (a / (1-t) - t*b/(1-t)^2)| ≤ D*e*(1+(k : ℝ))^2) :
    ∀ n ≤ k, |g n - ((a + b*(n : ℝ))/(1-t) - t*b/(1-t)^2)| ≤
      (2*(C+D)/(1-t)) * (6/(1-t))^2 * e * (1+((k-n : ℕ) : ℝ))^2 := by
  let J := 6/(1-t)
  let K := 2*(C+D)/(1-t)
  let G (n : ℕ) := (a + b*(n : ℝ))/(1-t) - t*b/(1-t)^2
  have hden : 0 < 1-t := sub_pos.mpr ht'
  have hJ : 1 ≤ J := by
    dsimp [J]
    exact (le_div_iff₀ hden).2 (by linarith)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hKD : D ≤ K := by
    dsimp [K]
    apply (le_div_iff₀ hden).2
    nlinarith [mul_nonneg ht hD]
  have hKC : C ≤ (1-t)/2*K := by
    dsimp [K]
    field_simp [hden.ne']
    nlinarith
  have hJden : (1-t)*J = 6 := by dsimp [J]; field_simp
  have hG (n : ℕ) : G (n+1) = a+b*((n+1 : ℕ) : ℝ) + t*G n := by
    dsimp [G]
    push_cast
    field_simp [hden.ne']
    ring
  have hbig : ∀ n ≤ k, |g n - G n| ≤ K*e*(J+((k-n : ℕ) : ℝ))^2 := by
    intro n
    induction n with
    | zero =>
      intro _
      simpa only [G, Nat.cast_zero, mul_zero, add_zero, Nat.sub_zero] using
        hg.trans (by
          gcongr)
    | succ n ih =>
      intro hn
      have hn' : n ≤ k := by omega
      let x := ((k-(n+1) : ℕ) : ℝ)
      let z := J+x
      have hx : 0 ≤ x := Nat.cast_nonneg _
      have hz : 1 ≤ z := by dsimp [z]; linarith
      have hsub : ((k-n : ℕ) : ℝ) = x+1 := by
        dsimp [x]
        rw [show k-n = (k-(n+1))+1 by omega, Nat.cast_add, Nat.cast_one]
      have hdenz : 6 ≤ (1-t)*z := by
        dsimp [z]
        rw [mul_add, hJden]
        linarith [mul_nonneg hden.le hx]
      have hgrow : t*(z+1)^2 ≤ (1+t)/2*z^2 := by
        have hsmall : t*(2*z+1) ≤ 3*z := by
          calc
            _ ≤ 1*(2*z+1) := mul_le_mul_of_nonneg_right ht'.le (by linarith)
            _ ≤ _ := by linarith
        have hlarge := mul_le_mul_of_nonneg_right hdenz (show 0 ≤ z by linarith)
        nlinarith
      have hf' := hf (n+1) hn
      change |f (n+1) - (a + b * ((n+1 : ℕ) : ℝ))| ≤ C*e*(1+x)^2 at hf'
      have hfc : C*e*(1+x)^2 ≤ ((1-t)/2*K)*e*z^2 := by
        dsimp [z]
        gcongr
      have hg' := ih hn'
      rw [hsub] at hg'
      have hg'' : t*|g n - G n| ≤ K*e*((1+t)/2*z^2) := by
        calc
          _ ≤ t*(K*e*(J+(x+1))^2) := mul_le_mul_of_nonneg_left hg' ht
          _ = K*e*(t*(z+1)^2) := by dsimp [z]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hgrow (mul_nonneg hK he)
      change |g (n+1) - G (n+1)| ≤ K*e*z^2
      rw [hfg, hG]
      have hEq : f (n+1) + t*g n - (a + b*((n+1 : ℕ) : ℝ) + t*G n) =
          (f (n+1) - (a+b*((n+1 : ℕ) : ℝ))) + t*(g n-G n) := by ring
      rw [hEq]
      calc
        _ ≤ |f (n+1) - (a+b*((n+1 : ℕ) : ℝ))| + |t*(g n-G n)| := abs_add_le .. 
        _ = |f (n+1) - (a+b*((n+1 : ℕ) : ℝ))| + t*|g n-G n| := by
          rw [abs_mul, abs_of_nonneg ht]
        _ ≤ ((1-t)/2*K)*e*z^2 + K*e*((1+t)/2*z^2) :=
          add_le_add (hf'.trans hfc) hg''
        _ = K*e*z^2 := by ring
  intro n hn
  change |g n - G n| ≤ K*J^2*e*(1+((k-n : ℕ) : ℝ))^2
  refine (hbig n hn).trans ?_
  let x := ((k-n : ℕ) : ℝ)
  have hx : 0 ≤ x := Nat.cast_nonneg _
  have hsum : J+x ≤ J*(1+x) := by nlinarith [mul_nonneg hx (show 0 ≤ J-1 by linarith)]
  calc
    K*e*(J+x)^2 ≤ K*e*(J*(1+x))^2 := by
      gcongr
    _ = K*J^2*e*(1+x)^2 := by ring

private noncomputable def tailMass (T : List ℝ) : ℝ := (T.map fun t => (1-t)⁻¹).prod
private noncomputable def tailShift (T : List ℝ) : ℝ := (T.map fun t => t/(1-t)).sum

private theorem normalized_zero_cap (a b c : ℝ) (T : List ℝ)
    (hT : ∀ t ∈ T, 0 ≤ t) {k : ℕ} (hk : 0 < k) {r s : ℝ}
    (hr : 0 ≤ r) (hr' : r < 1) (hs : 0 ≤ s) :
    |(1-r)*(1+s)*P (T++[r,rate a k,rate b k,rate c k]) 0 s/(k:ℝ)^2| ≤ Real.exp |a| := by
  let x := rate a k
  let xs := [rate b k,rate c k] ++ T
  have hx : 0 ≤ x := by dsimp [x,rate]; positivity
  have hxs : ∀ t ∈ xs, 0 ≤ t := by
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl | rfl <;> unfold rate <;> positivity
    · exact hT t ht
  have hb : ∀ t ∈ [r,x,rate b k,rate c k], 0 ≤ t := by simp [x,rate,Real.exp_nonneg,hr]
  have hpos : ∀ t ∈ T++[r,x,rate b k,rate c k], 0 ≤ t := by
    intro t ht
    exact (List.mem_append.mp ht).elim (hT t) (hb t)
  have hperm : List.Perm (T++[r,x,rate b k,rate c k]) (x::r::xs) :=
    List.Perm.trans (List.perm_append_comm) ((List.Perm.swap x r [rate b k,rate c k]).append_right T)
  rw [positiveRemainder_perm hperm hpos s hs 0]
  have hpos' : ∀ t ∈ x::r::xs, 0 ≤ t := by simpa using And.intro hx (And.intro hr hxs)
  have hle := rate_normalized_le a hk (r::xs) (by simpa using And.intro hr hxs) 0 hs
  have hz : P (x::r::xs) 0 0 = 1 := by simp [positiveRemainder.eq_1,reciprocalProduct]
  rw [hz,mul_one] at hle
  have hkR : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hgap : 0 ≤ 1-r := by linarith
  rw [abs_of_nonneg (by
    exact div_nonneg (mul_nonneg (by positivity) (positiveRemainder_nonneg _ hpos' s hs 0)) (sq_nonneg _))]
  apply (div_le_iff₀ (by positivity)).2
  calc
    _ = (1-r)*((1+s)*P (x::r::xs) 0 s) := by ring
    _ ≤ (1-r)*Real.exp |a| := mul_le_mul_of_nonneg_left hle hgap
    _ ≤ _ := by nlinarith [Real.exp_nonneg |a|,mul_nonneg hr (Real.exp_nonneg |a|),
      mul_nonneg (show 0 ≤ (k:ℝ)^2-1 by nlinarith) (Real.exp_nonneg |a|)]

private theorem affine_tail_zero_error {E C t e k a b : ℝ} (hE : 0 ≤ E)
    (ht : 0 ≤ t) (ht' : t < 1) (he : 1 ≤ e*(1+k)^2)
    (f g : ℝ) (hf : |f| ≤ E) (hg : |g| ≤ E)
    (ha : |f-a| ≤ C*e*(1+k)^2) :
    |g-(a/(1-t)-t*b/(1-t)^2)| ≤
      (E+(E+C)/(1-t)+t*|b|/(1-t)^2)*e*(1+k)^2 := by
  let η := e*(1+k)^2
  have hden : 0 < 1-t := sub_pos.mpr ht'
  have hEb : E ≤ E*η := by nlinarith [mul_nonneg hE (show 0 ≤ η-1 by linarith)]
  have ha' : |a| ≤ (E+C)*η := by
    have h := abs_sub_le a f 0
    simp only [sub_zero, abs_sub_comm a f] at h
    calc
      _ ≤ |f-a|+|f| := h
      _ ≤ C*e*(1+k)^2+E*η := add_le_add ha (hf.trans hEb)
      _ = _ := by dsimp [η]; ring
  have hmoment : t*|b|/(1-t)^2 ≤ (t*|b|/(1-t)^2)*η :=
    le_mul_of_one_le_right (by positivity) he
  have h : |g-(a/(1-t)-t*b/(1-t)^2)| ≤
      |g|+|a|/(1-t)+t*|b|/(1-t)^2 := by
    rw [show g-(a/(1-t)-t*b/(1-t)^2) = (g+(-(a/(1-t))))+t*b/(1-t)^2 by ring]
    apply (abs_add_le ..).trans
    rw [show |t*b/(1-t)^2| = t*|b|/(1-t)^2 by
      rw [abs_div,abs_of_nonneg (sq_nonneg (1-t)),abs_mul,abs_of_nonneg ht]]
    have h' := abs_add_le g (-(a/(1-t)))
    rw [abs_neg,abs_div,abs_of_nonneg hden.le] at h'
    exact add_le_add h' le_rfl
  refine h.trans ?_
  calc
    _ ≤ E*η+((E+C)*η)/(1-t)+(t*|b|/(1-t)^2)*η :=
      add_le_add (add_le_add (hg.trans hEb) (div_le_div_of_nonneg_right ha' hden.le)) hmoment
    _ = _ := by dsimp [η]; ring

theorem fourthGap_fixed_tail_first_correction (a b c : ℝ) (T : List ℝ)
    (hT : ∀ t ∈ T, 0 ≤ t ∧ t < 1) :
    let A := ∫ u in triangle, simplexExp a b c u
    let L := fun x y : ℝ => ∫ t in (0 : ℝ)..1, Real.exp (x*t+y*(1-t))
    let S := L a b+L b c+L c a
    let D := L a b+c*A
    let H := a*A+L b c
    let M := (T.map fun t => (1-t)⁻¹).prod
    let μ := (T.map fun t => t/(1-t)).sum
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k i : ℕ) (r s : ℝ), 0 < k → i ≤ k →
      0 ≤ r → r < 1 → 0 ≤ s →
      let B := S/2-r/(1-r)*D-s/(1+s)*H
      |(1-r)*(1+s)*P (T++[r,rate a k,rate b k,rate c k]) (k-i) s/(k:ℝ)^2 -
        M*(A+(B-((i:ℝ)+μ)*H)/k)| ≤ C/((k:ℝ)*(1-r))^2*(1+(i:ℝ))^2 := by
  dsimp only
  let A := ∫ u in triangle, simplexExp a b c u
  let L := fun x y : ℝ => ∫ t in (0 : ℝ)..1, Real.exp (x*t+y*(1-t))
  let S := L a b+L b c+L c a
  let D := L a b+c*A
  let H := a*A+L b c
  change ∃ C : ℝ, 0 ≤ C ∧ ∀ (k i : ℕ) (r s : ℝ), 0 < k → i ≤ k →
      0 ≤ r → r < 1 → 0 ≤ s →
      let B := S/2-r/(1-r)*D-s/(1+s)*H
      |(1-r)*(1+s)*P (T++[r,rate a k,rate b k,rate c k]) (k-i) s/(k:ℝ)^2 -
        tailMass T*(A+(B-((i:ℝ)+tailShift T)*H)/k)| ≤
          C/((k:ℝ)*(1-r))^2*(1+(i:ℝ))^2
  induction T with
  | nil =>
    simpa [tailMass,tailShift,A,L,S,D,H] using base_order_correction a b c
  | cons t T ih =>
    obtain ⟨ht,ht'⟩ := hT t (List.mem_cons_self ..)
    have hrest : ∀ x ∈ T, 0 ≤ x ∧ x < 1 := fun x hx => hT x (List.mem_cons_of_mem _ hx)
    obtain ⟨C,hC,happrox⟩ := ih hrest
    let E := Real.exp |a|
    let M := tailMass T
    let μ := tailShift T
    let C₀ := E+(E+C)/(1-t)+t*|M*H|/(1-t)^2
    let C₁ := (2*(C+C₀)/(1-t))*(6/(1-t))^2
    have htden : 0 < 1-t := sub_pos.mpr ht'
    have hE : 0 ≤ E := Real.exp_nonneg _
    have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
    have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
    refine ⟨C₁,hC₁,?_⟩
    intro k i r s hk hi hr hr' hs
    let K := (k:ℝ)
    let lam := K*(1-r)
    let e := (lam^2)⁻¹
    let B := S/2-r/(1-r)*D-s/(1+s)*H
    let u := M*(A+(B-(K+μ)*H)/K)
    let v := M*H/K
    let Q := [r,rate a k,rate b k,rate c k]
    let f (n : ℕ) := (1-r)*(1+s)*P (T++Q) n s/K^2
    let g (n : ℕ) := (1-r)*(1+s)*P ((t::T)++Q) n s/K^2
    have hkR : 0 < K := by dsimp [K]; exact_mod_cast hk
    have hkOne : 1 ≤ K := by dsimp [K]; exact_mod_cast hk
    have hlam : 0 < lam := by dsimp [lam]; positivity
    have hle : lam ≤ 1+K := by dsimp [lam]; nlinarith [mul_nonneg hkR.le hr]
    have he : 0 ≤ e := by dsimp [e]; positivity
    have hweight : 1 ≤ e*(1+K)^2 := by
      rw [show e*(1+K)^2 = (1+K)^2 / lam^2 by dsimp [e]; ring]
      exact (one_le_div (by positivity)).2 (pow_le_pow_left₀ hlam.le hle _)
    have hfg (n : ℕ) : g (n+1) = f (n+1)+t*g n := by
      dsimp [g,f]
      rw [positiveRemainder.eq_3]
      ring
    have hcast (n : ℕ) (hn : n ≤ k) : ((k-n:ℕ):ℝ) = K-(n:ℝ) :=
      Nat.cast_sub hn
    have heq (n : ℕ) (hn : n ≤ k) :
        M*(A+(B-((((k-n:ℕ):ℝ))+μ)*H)/K) = u+v*(n:ℝ) := by
      rw [hcast n hn]
      dsimp [u,v]
      ring
    have hf (n : ℕ) (hn : n ≤ k) :
        |f n-(u+v*(n:ℝ))| ≤ C*e*(1+((k-n:ℕ):ℝ))^2 := by
      have hh := happrox k (k-n) r s hk (Nat.sub_le ..) hr hr' hs
      dsimp only at hh
      rw [Nat.sub_sub_self hn] at hh
      change |f n-M*(A+(B-((((k-n:ℕ):ℝ))+μ)*H)/K)| ≤ _ at hh
      rw [heq n hn] at hh
      simpa only [div_eq_mul_inv,e,lam] using hh
    have hf₀ : |f 0| ≤ E := normalized_zero_cap a b c T
      (fun x hx => (hrest x hx).1) hk hr hr' hs
    have hg₀ : |g 0| ≤ E := normalized_zero_cap a b c (t::T)
      (fun x hx => (hT x hx).1) hk hr hr' hs
    have huv := hf 0 (Nat.zero_le _)
    simp only [Nat.cast_zero,mul_zero,add_zero,Nat.sub_zero] at huv
    have hv : |v| ≤ |M*H| := by
      dsimp [v]
      rw [abs_div,abs_of_pos hkR]
      exact div_le_self (abs_nonneg _) hkOne
    have hzero : |g 0-(u/(1-t)-t*v/(1-t)^2)| ≤ C₀*e*(1+K)^2 :=
      (affine_tail_zero_error hE ht ht' hweight (f 0) (g 0) hf₀ hg₀ huv).trans (by
        dsimp only [C₀]
        gcongr)
    have hmodel : (u+v*((k-i:ℕ):ℝ))/(1-t)-t*v/(1-t)^2 =
        tailMass (t::T)*(A+(B-((i:ℝ)+tailShift (t::T))*H)/K) := by
      rw [Nat.cast_sub hi]
      dsimp only [u,v,tailMass,tailShift,List.map_cons,List.prod_cons,List.sum_cons]
      change (M*(A+(B-(K+μ)*H)/K)+M*H/K*(K-(i:ℝ)))/(1-t)-t*(M*H/K)/(1-t)^2 =
        (1-t)⁻¹*M*(A+(B-((i:ℝ)+(t/(1-t)+μ))*H)/K)
      field_simp [htden.ne',hkR.ne']
      ring
    have hres := affine_tail_bound ht ht' he hC hC₀ k f g hfg hf hzero (k-i) (Nat.sub_le ..)
    rw [hmodel,Nat.sub_sub_self hi] at hres
    simpa only [C₁,div_eq_mul_inv,e,lam,g,Q,K,B] using hres

end D5.S3.Analytic.ShiftedXiPoisson.NymanFourthGapFixedTailCorrection
