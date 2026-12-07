/- GID: D5/S3/Analytic/ShiftedXiPoisson/NymanUniformFourthGapFixedTailCorrection
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/NymanUniformFourthGapFixedTailCorrection
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Preserve the fourth-gap scale weight under cutoff shifts and fixed tails. -/

import D5.S3.Analytic.ShiftedXiPoisson.NymanBoundedFourthGapFixedTailCorrection
import D5.S3.Analytic.ShiftedXiPoisson.NymanUniformFourthGapSpectralCorrection

/-! # Uniform signed fourth-gap correction with fixed tails -/

set_option autoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.NymanUniformFourthGapFixedTailCorrection
open Real
open NymanThreeGapSplitting (rate)
open NymanFourthGapFixedTailCorrection (forwardDifference spectralRemainder)
open NymanFourthGapFixedTailCorrection (second_difference_cap)
open NymanBoundedFourthGapFixedTailCorrection (bounded_second_difference slope_from_error)

private theorem weighted_second_difference (a b c : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k n : ℕ) (r s : ℝ), 0 < k → n ≤ k →
      0 ≤ r → r ≤ 1 → 0 ≤ s →
      let f := spectralRemainder [rate a k, rate b k, r, rate c k] s
      (1 + (k : ℝ) * (1 - r)) * |forwardDifference (forwardDifference f) n| ≤
        C * (k : ℝ) := by
  obtain ⟨D, hD, hDcap⟩ := second_difference_cap a b c
  let M := |a| + |b| + |c|
  let B := M + M^2 * exp M
  let E := (64 * B^2 + 32 * B + 4) * exp (4 * M)
  have ha : |a| ≤ M := by dsimp [M]; linarith [abs_nonneg b, abs_nonneg c]
  have hb : |b| ≤ M := by dsimp [M]; linarith [abs_nonneg a, abs_nonneg c]
  have hc : |c| ≤ M := by dsimp [M]; linarith [abs_nonneg a, abs_nonneg b]
  have hM : 0 ≤ M := (abs_nonneg a).trans ha
  have hE : 0 ≤ E := by dsimp [E, B]; positivity
  refine ⟨E + D, by positivity, ?_⟩
  intro k n r s hk hn hr hr1 hs
  dsimp only
  let z := forwardDifference (forwardDifference
    (spectralRemainder [rate a k, rate b k, r, rate c k] s)) n
  have hE' : |z| ≤ E * (k : ℝ) :=
    bounded_second_difference ha hb hc hk hn hr hr1 hs
  have hD' : (1 - r) * |z| ≤ D := by
    by_cases hr' : r < 1
    · have h := hDcap k n r s hk hn hr hr' hs
      dsimp only at h
      change |(1 - r) * z| ≤ D at h
      simpa only [abs_mul, abs_of_nonneg (sub_nonneg.mpr hr1)] using h
    · rw [le_antisymm hr1 (le_of_not_gt hr'), sub_self, zero_mul]
      exact hD
  calc
    _ = |z| + (k : ℝ) * ((1 - r) * |z|) := by dsimp [z]; ring
    _ ≤ E * (k : ℝ) + (k : ℝ) * D :=
      add_le_add hE' (mul_le_mul_of_nonneg_left hD' (Nat.cast_nonneg _))
    _ = _ := by ring


open Finset MeasureTheory
open NymanFiniteGapMovingDepth (positiveRemainder positiveRemainder_nonneg reciprocalProduct)
open NymanCriticalPairing (positiveRemainder_perm)
open NymanFourthGapFixedTailCorrection
  (spectralRemainder_slope_from_one backward_affine_approximation affine_tail_bound
   tailMass tailShift affine_tail_zero_error)
open NymanFourthGapSpectralCorrection (rate_normalized_le)
open NymanUniformFourthGapSpectralCorrection (fourthGap_uniform_spectral_signed_correction)
open D5.S3.Quantum.Measurement.ConditionalSubentropyGuessingBound (simplexCoords)
open NymanUniformFourthGapSpectralCorrection (tetrahedron_weighted_caps shifted_face_spectral)

private theorem shifted_weighted_base (a : Fin 3 → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k i : ℕ) (lam s : ℝ), 0 < k → i ≤ k →
      0 ≤ lam → lam ≤ k → 0 ≤ s →
      let r := 1 - lam / (k : ℝ)
      let A := fun t : Fin 3 → ℝ => (∑ j, t j * a j) - lam * (1 - ∑ j, t j)
      let B := fun t : Fin 3 → ℝ => ((∑ j, t j * (a j)^2) - (A t)^2) / 2
      let I := ∫ t in simplexCoords 4, exp (A t)
      let L := ∫ t in simplexCoords 4, exp (A t) * (6 + B t)
      let F := ∫ t : Fin 2 → ℝ in simplexCoords 3,
        exp (a 1 * t 0 + a 2 * t 1 - lam * (1 - (t 0 + t 1)))
      let H := a 0 * I + F
      let q := s / (1 + s)
      (1 + lam) * |(1+s) * positiveRemainder [r, rate (a 0) k, rate (a 1) k, rate (a 2) k]
        (k-i) s / (k : ℝ)^3 - (I + (L - (q + (i : ℝ)) * H) / (k : ℝ))| ≤
        C / (k : ℝ)^2 * (1 + (i : ℝ))^2 := by
  obtain ⟨C₀, hC₀, hbase⟩ := fourthGap_uniform_spectral_signed_correction a
  obtain ⟨C₂, hC₂, hdiff⟩ := weighted_second_difference (a 0) (a 1) (a 2)
  let C₁ := 4*C₀ + 2*C₂
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  refine ⟨C₀+C₁+C₂, by positivity, ?_⟩
  intro k i lam s hk hi hl hlk hs
  dsimp only
  let K := (k : ℝ)
  have hK : 0 < K := by dsimp [K]; exact_mod_cast hk
  let r := 1 - lam / K
  let w := 1 + lam
  have hw : 0 ≤ w := by dsimp [w]; positivity
  let A := fun t : Fin 3 → ℝ => (∑ j, t j * a j) - lam * (1 - ∑ j, t j)
  let B := fun t : Fin 3 → ℝ => ((∑ j, t j * (a j)^2) - (A t)^2) / 2
  let I := ∫ t in simplexCoords 4, exp (A t)
  let L := ∫ t in simplexCoords 4, exp (A t) * (6 + B t)
  let F := ∫ t : Fin 2 → ℝ in simplexCoords 3,
    exp (a 1 * t 0 + a 2 * t 1 - lam * (1 - (t 0 + t 1)))
  let H := a 0 * I + F
  let e := (K ^ 2)⁻¹
  let u := w * (I + L / K)
  let slope := w * H / K
  let q (t : ℝ) := t / (1 + t)
  let Q := [rate (a 0) k, rate (a 1) k, r, rate (a 2) k]
  let f (t : ℝ) (n : ℕ) := w * spectralRemainder Q t n / K ^ 3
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
    have hh := hbase k lam t hk hl hlk ht
    change w * |(1+t) * positiveRemainder [r, rate (a 0) k, rate (a 1) k, rate (a 2) k]
      k t / K^3 - (I + (L - q t * H) / K)| ≤ C₀ / K^2 at hh
    rw [show u - q t * slope = w * (I + (L - q t * H) / K) by dsimp [u, slope]; ring]
    simpa only [f, spectralRemainder, hperm k t ht, q, e, K, div_eq_mul_inv,
      mul_assoc, ← mul_sub, abs_mul, abs_of_nonneg hw] using hh
  have hcurv (t : ℝ) (ht : 0 ≤ t) (n : ℕ) (hn : n ≤ k) :
      |forwardDifference (forwardDifference (f t)) n| ≤ C₂*e := by
    have hh := hdiff k n r t hk hn hr hr1 ht
    dsimp only at hh
    have heq : forwardDifference (forwardDifference (f t)) n =
        w * forwardDifference (forwardDifference (spectralRemainder Q t)) n / K^3 := by
      dsimp [f, forwardDifference]
      ring
    rw [heq, abs_div, abs_of_pos (pow_pos hK _), abs_mul, abs_of_nonneg hw]
    have hW : 1 + (k : ℝ) * (1 - r) = w := by dsimp [w, r, K]; field_simp; ring
    rw [hW] at hh
    have hc : w * |forwardDifference (forwardDifference (spectralRemainder Q t)) n| ≤
        C₂ * K := hh
    refine (div_le_div_of_nonneg_right hc (pow_nonneg hK.le 3)).trans_eq ?_
    dsimp only [e]
    field_simp
  have hidentity : forwardDifference (f s) k =
      2 * (f 0 k - f 1 k) + (1/2 : ℝ) * forwardDifference (forwardDifference (f 1)) k -
        (s / (1+s)) * forwardDifference (forwardDifference (f s)) k := by
    have hh := spectralRemainder_slope_from_one Q hpos s hs k
    dsimp [f, forwardDifference] at hh ⊢
    linear_combination w * hh / K^3
  have hzero : |f 0 k - u| ≤ C₀*e := by simpa [q] using hmain 0 le_rfl
  have hone : |f 1 k - (u - slope/2)| ≤ C₀*e := by
    have hh := hmain 1 zero_le_one
    rwa [show q 1 * slope = slope / 2 by norm_num [q]; ring] at hh
  have he : 0 ≤ e := inv_nonneg.mpr (sq_nonneg K)
  have hslope := slope_from_error hs he hC₂ hzero hone (fun t ht => hcurv t ht k le_rfl) hidentity
  have hh := backward_affine_approximation (f s) k he hC₀ hC₁ hC₂
    (hmain s hs) hslope (hcurv s hs) i hi
  have heq : u - q s * slope - (i : ℝ) * slope =
      w * (I + (L - (q s + (i : ℝ)) * H) / K) := by dsimp [u, slope]; ring
  rw [heq] at hh
  change w * |(1+s) * positiveRemainder [r, rate (a 0) k, rate (a 1) k, rate (a 2) k]
    (k-i) s / K^3 - (I + (L - (q s + (i : ℝ)) * H) / K)| ≤
    (C₀+C₁+C₂) / K^2 * (1 + (i : ℝ))^2
  simpa only [f, spectralRemainder, hperm (k-i) s hs, q, e, K, div_eq_mul_inv,
    mul_assoc, ← mul_sub, abs_mul, abs_of_nonneg hw] using hh

/-- Tails of a fixed length and a common separation from one share the same error constant. -/
theorem fourthGap_uniform_fixed_tail_signed_correction (a : Fin 3 → ℝ) (δ : ℝ)
    (hδ : 0 < δ) (length : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : List ℝ), T.length = length →
      (∀ t ∈ T, 0 ≤ t ∧ t ≤ 1 - δ) → ∀ (k i : ℕ) (lam s : ℝ), 0 < k → i ≤ k →
      0 ≤ lam → lam ≤ k → 0 ≤ s →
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
      (1 + lam) * |(1+s) * positiveRemainder (T ++ [r,rate (a 0) k,rate (a 1) k,rate (a 2) k])
        (k-i) s / (k : ℝ)^3 - M * (I + (L - (q + (i : ℝ) + μ) * H) / (k : ℝ))| ≤
        C / (k : ℝ)^2 * (1 + (i : ℝ))^2 := by
  induction length with
  | zero =>
    obtain ⟨C, hC, hbase⟩ := shifted_weighted_base a
    refine ⟨C, hC, ?_⟩
    intro T hlen _
    have hnil : T = [] := List.length_eq_zero_iff.mp hlen
    subst T
    simpa using hbase
  | succ n ih =>
    obtain ⟨C, hC, happrox⟩ := ih
    obtain ⟨CI, hCI, hcapI⟩ := tetrahedron_weighted_caps a
    obtain ⟨CF, hCF, hcapF⟩ := shifted_face_spectral (a 1) (a 2)
    let E := 2 * exp |a 0|
    let Hbound := (δ⁻¹)^n * (|a 0| * CI + CF)
    let Dmax := E + (E + C) / δ + Hbound / δ^2
    let Cmax := (2 * (C + Dmax) / δ) * (6 / δ)^2
    have hDmax : 0 ≤ Dmax := by dsimp [Dmax, Hbound, E]; positivity
    refine ⟨Cmax, by dsimp [Cmax]; positivity, ?_⟩
    intro rates hlen hT
    cases rates with
    | nil => simp at hlen
    | cons t T =>
      have hlenT : T.length = n := by simpa using hlen
      obtain ⟨ht, htδ⟩ := hT t (List.mem_cons_self ..)
      have hrest (x : ℝ) (hx : x ∈ T) := hT x (List.mem_cons_of_mem _ hx)
      have hδden : δ ≤ 1 - t := by linarith
      have hden : 0 < 1 - t := hδ.trans_le hδden
      have ht' : t < 1 := by linarith
      let M := tailMass T
      let μ := tailShift T
      let Hmax := |M| * (|a 0| * CI + CF)
      let D := E + (E + C) / (1-t) + t * Hmax / (1-t)^2
      let C' := (2 * (C + D) / (1-t)) * (6 / (1-t))^2
      have hD : 0 ≤ D := by dsimp [D, E, Hmax]; positivity
      have hmassBound (xs : List ℝ) (hx : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1 - δ) :
          0 ≤ tailMass xs ∧ tailMass xs ≤ (δ⁻¹)^xs.length := by
        induction xs with
        | nil => simp [tailMass]
        | cons x xs ih =>
          have hxδ : δ ≤ 1 - x := by linarith [(hx x (List.mem_cons_self ..)).2]
          have hx0 : 0 < 1 - x := hδ.trans_le hxδ
          obtain ⟨hm0, hm⟩ := ih (fun y hy => hx y (List.mem_cons_of_mem _ hy))
          change 0 ≤ (1 - x)⁻¹ * tailMass xs ∧
            (1 - x)⁻¹ * tailMass xs ≤ δ⁻¹ ^ (xs.length + 1)
          refine ⟨mul_nonneg (inv_nonneg.mpr hx0.le) hm0, ?_⟩
          rw [pow_succ, mul_comm (δ⁻¹ ^ xs.length)]
          exact mul_le_mul (inv_anti₀ hδ hxδ) hm hm0 (inv_nonneg.mpr hδ.le)
      have hH : Hmax ≤ Hbound := by
        obtain ⟨hm0, hm⟩ := hmassBound T hrest
        dsimp [Hmax, Hbound]
        rw [abs_of_nonneg hm0]
        exact mul_le_mul_of_nonneg_right (hlenT ▸ hm) (by positivity)
      have hDle : D ≤ Dmax := by
        dsimp [D, Dmax]
        apply add_le_add
        · exact add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity) hδ hδden)
        · calc
            t * Hmax / (1 - t)^2 ≤ Hbound / (1 - t)^2 := by
              apply div_le_div_of_nonneg_right _ (by positivity)
              exact (mul_le_of_le_one_left (by dsimp [Hmax]; positivity) ht'.le).trans hH
            _ ≤ Hbound / δ^2 := div_le_div_of_nonneg_left
              (by dsimp [Hbound]; positivity) (sq_pos_of_pos hδ)
              (pow_le_pow_left₀ hδ.le hδden 2)
      have hClead : C' ≤ Cmax := by
        dsimp [C', Cmax]
        gcongr
      intro k i lam s hk hi hl hlk hs
      dsimp only
      let K := (k : ℝ)
      have hkR : 0 < K := by dsimp [K]; exact_mod_cast hk
      have hkOne : 1 ≤ K := by dsimp [K]; exact_mod_cast hk
      let r := 1 - lam / K
      let w := 1 + lam
      have hw : 0 ≤ w := by dsimp [w]; positivity
      let A := fun x : Fin 3 → ℝ => (∑ j, x j * a j) - lam * (1 - ∑ j, x j)
      let B := fun x : Fin 3 → ℝ => ((∑ j, x j * (a j)^2) - (A x)^2) / 2
      let I := ∫ x in simplexCoords 4, exp (A x)
      let L := ∫ x in simplexCoords 4, exp (A x) * (6 + B x)
      let F := ∫ x : Fin 2 → ℝ in simplexCoords 3,
        exp (a 1 * x 0 + a 2 * x 1 - lam * (1 - (x 0 + x 1)))
      let H := a 0 * I + F
      let q := s / (1+s)
      let e := (K ^ 2)⁻¹
      let u := w * (M * (I + (L - (q + K + μ) * H) / K))
      let v := w * (M * H) / K
      let Q := [r,rate (a 0) k,rate (a 1) k,rate (a 2) k]
      let f (n : ℕ) := w * ((1+s) * positiveRemainder (T ++ Q) n s / K^3)
      let g (n : ℕ) := w * ((1+s) * positiveRemainder ((t::T) ++ Q) n s / K^3)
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
          w * (M * (I + (L - (q + ((k-n : ℕ) : ℝ) + μ) * H) / K)) = u + v * (n : ℝ) := by
        rw [Nat.cast_sub hn]
        dsimp [u,v,K]
        ring
      have hf (n : ℕ) (hn : n ≤ k) : |f n - (u+v*(n:ℝ))| ≤ C*e*(1+((k-n:ℕ):ℝ))^2 := by
        have hh := happrox T hlenT hrest k (k-n) lam s hk (Nat.sub_le ..) hl hlk hs
        dsimp only at hh
        rw [Nat.sub_sub_self hn] at hh
        change w * |(1+s) * positiveRemainder (T ++ Q) n s / K^3 -
          M * (I + (L - (q + ((k-n : ℕ) : ℝ) + μ) * H) / K)| ≤
          C / K^2 * (1 + ((k-n : ℕ) : ℝ))^2 at hh
        rw [← abs_of_nonneg hw, ← abs_mul, mul_sub, heq n hn] at hh
        change |f n - (u + v * (n : ℝ))| ≤ _ at hh
        simpa only [e, div_eq_mul_inv] using hh
      have hcap (U : List ℝ) (hU : ∀ x ∈ U, 0 ≤ x) :
          |w * ((1+s) * positiveRemainder (U ++ Q) 0 s / K^3)| ≤ E := by
        let x := rate (a 0) k
        let R := U ++ [r, rate (a 1) k, rate (a 2) k]
        have hposR : ∀ u ∈ R, 0 ≤ u := by
          intro u hu
          rcases List.mem_append.mp hu with hu | hu
          · exact hU u hu
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
            rcases hu with rfl | rfl | rfl
            · exact hr
            · exact exp_nonneg _
            · exact exp_nonneg _
        have hperm : (U ++ Q).Perm (x :: R) := by
          simpa [Q, R, List.append_assoc, x] using
            (List.perm_middle (a := x) (l₁ := U ++ [r])
              (l₂ := [rate (a 1) k, rate (a 2) k]))
        have hposUR : ∀ u ∈ U ++ Q, 0 ≤ u := by
          intro u hu
          have hm := hperm.mem_iff.mp hu
          rcases List.mem_cons.mp hm with rfl | hm
          · exact exp_nonneg _
          · exact hposR u hm
        rw [positiveRemainder_perm hperm hposUR s hs 0]
        have hh : (1+s) * positiveRemainder (x :: R) 0 s ≤ exp |a 0| := by
          have h := rate_normalized_le (a 0) hk R hposR 0 hs
          simpa [positiveRemainder, reciprocalProduct, x] using h
        have hnn := positiveRemainder_nonneg (x :: R)
          (fun u hu => hposUR u (hperm.mem_iff.mpr hu)) s hs 0
        rw [abs_of_nonneg (by positivity)]
        have hW : w ≤ 2 * K := by dsimp [w, K]; linarith
        calc
          _ ≤ w * (exp |a 0| / K^3) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hh (by positivity)) hw
          _ ≤ (2 * K) * (exp |a 0| / K^3) := mul_le_mul_of_nonneg_right hW (by positivity)
          _ = E / K^2 := by dsimp [E]; field_simp
          _ ≤ E := div_le_self (by dsimp [E]; positivity) (one_le_pow₀ hkOne)
      have hf₀ : |f 0| ≤ E := hcap T (fun u hu => (hrest u hu).1)
      have hg₀ : |g 0| ≤ E := hcap (t :: T) (fun u hu => (hT u hu).1)
      have huv := hf 0 (Nat.zero_le _)
      simp only [Nat.cast_zero,mul_zero,add_zero,Nat.sub_zero] at huv
      have hI : w * |I| ≤ CI := (hcapI k lam hk hl hlk).1
      have hF : w * |F| ≤ CF := (hcapF k lam s hk hl hlk hs).2
      have hH : w * |H| ≤ |a 0| * CI + CF := by
        refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hw).trans ?_
        rw [abs_mul]
        calc
          _ = |a 0| * (w * |I|) + w * |F| := by ring
          _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hI (abs_nonneg _)) hF
      have hv : |v| ≤ Hmax := by
        dsimp only [v,Hmax]
        rw [abs_div, abs_of_pos hkR, abs_mul, abs_of_nonneg hw, abs_mul]
        have hh : w * (|M| * |H|) ≤ |M| * (|a 0| * CI + CF) := by
          rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left hH (abs_nonneg _)
        exact (div_le_self (by positivity) hkOne).trans hh
      have hzero : |g 0 - (u/(1-t)-t*v/(1-t)^2)| ≤ D*e*(1+K)^2 :=
        (affine_tail_zero_error (show 0 ≤ E by dsimp [E]; positivity) ht ht' hweight (f 0) (g 0) hf₀ hg₀ huv).trans (by
          dsimp only [D]
          gcongr)
      have hmodel : (u+v*((k-i:ℕ):ℝ))/(1-t)-t*v/(1-t)^2 =
          w * (tailMass (t::T)*(I+(L-(q+(i:ℝ)+tailShift (t::T))*H)/K)) := by
        rw [Nat.cast_sub hi]
        change (w * (M * (I+(L-(q+K+μ)*H)/K)) + w*(M*H)/K*(K-(i:ℝ)))/(1-t) -
            t*(w*(M*H)/K)/(1-t)^2 =
          w * ((1-t)⁻¹*M*(I+(L-(q+(i:ℝ)+(t/(1-t)+μ))*H)/K))
        field_simp [hden.ne',hkR.ne']
        ring
      have hres := affine_tail_bound ht ht' he hC hD k f g hfg hf hzero (k-i) (Nat.sub_le ..)
      rw [hmodel,Nat.sub_sub_self hi] at hres
      change w * |(1+s) * positiveRemainder ((t::T) ++ Q) (k-i) s / K^3 -
        tailMass (t::T)*(I+(L-(q+(i:ℝ)+tailShift (t::T))*H)/K)| ≤
        Cmax / K^2 * (1+(i:ℝ))^2
      rw [← abs_of_nonneg hw, ← abs_mul, mul_sub]
      change |g (k-i) - _| ≤ _
      have hBound := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hClead (sq_nonneg K)) (sq_nonneg (1 + (i : ℝ)))
      exact (by simpa only [e, C', div_eq_mul_inv] using hres :
        |g (k - i) - _| ≤ C' / K^2 * (1 + (i : ℝ))^2).trans hBound

end D5.S3.Analytic.ShiftedXiPoisson.NymanUniformFourthGapFixedTailCorrection
