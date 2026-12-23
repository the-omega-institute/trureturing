/- GID: D5/S3/Combinatorics/SquareTilings/BernoulliDifferences
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:symbolic-square-tiling-proof)
   anchors: []
   utility: none
   digest: Develop bernoulli differences for the enumeration of square tilings of the binary cube. -/

import Mathlib

/-! Develop bernoulli differences for the enumeration of square tilings of the binary cube. -/

namespace GKW

open scoped BigOperators

def gkwBernoulliMean (p : ℝ) : {n : ℕ} → ((Fin n → Bool) → ℝ) → ℝ
  | 0, f => f Fin.elim0
  | n + 1, f =>
      (1 - p) * gkwBernoulliMean p (fun x : Fin n → Bool => f (Fin.cons false x)) +
      p * gkwBernoulliMean p (fun x : Fin n → Bool => f (Fin.cons true x))

theorem gkwBernoulliMean_mono {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    {n : ℕ} (f g : (Fin n → Bool) → ℝ) (h : ∀ x, f x ≤ g x) :
    gkwBernoulliMean p f ≤ gkwBernoulliMean p g := by
  induction n with
  | zero => exact h _
  | succ n ih =>
    simp only [gkwBernoulliMean]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih _ _ fun x => h _) (sub_nonneg.mpr hp₁))
      (mul_le_mul_of_nonneg_left (ih _ _ fun x => h _) hp)

theorem gkwBernoulliMean_affine (p a b : ℝ) {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    gkwBernoulliMean p (fun x => a * f x + b) = a * gkwBernoulliMean p f + b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [gkwBernoulliMean, ih]
    ring

private theorem gkw_bernoulli_one_bit
    {p z : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) (hz : |z| ≤ 1) :
    (1 - p) * Real.exp (-p * z) + p * Real.exp ((1 - p) * z) ≤
      Real.exp (p * z ^ 2) := by
  have hApprox (v : ℝ) (hv : |v| ≤ 1) : Real.exp v ≤ 1 + v + v^2 := by
    linarith [(abs_le.mp (Real.abs_exp_sub_one_sub_id_le hv)).2]
  have hleft : |(-p) * z| ≤ 1 := by
    rw [abs_mul, abs_neg, abs_of_nonneg hp]
    exact (mul_le_mul_of_nonneg_right hp₁ (abs_nonneg z)).trans (by simpa using hz)
  have hright : |(1 - p) * z| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hp₁)]
    exact (mul_le_mul_of_nonneg_right (show 1 - p ≤ 1 by linarith) (abs_nonneg z)).trans
      (by simpa using hz)
  calc
    _ ≤ (1 - p) * (1 + (-p * z) + (-p * z)^2) +
          p * (1 + (1 - p) * z + ((1 - p) * z)^2) :=
      add_le_add (mul_le_mul_of_nonneg_left (hApprox _ hleft) (by linarith))
        (mul_le_mul_of_nonneg_left (hApprox _ hright) hp)
    _ = 1 + p * (1 - p) * z^2 := by ring
    _ ≤ 1 + p * z^2 := by
      have h₁ : p * (1 - p) ≤ p := by nlinarith [sq_nonneg p]
      linarith [mul_le_mul_of_nonneg_right h₁ (sq_nonneg z)]
    _ ≤ _ := by simpa only [add_comm] using Real.add_one_le_exp (p * z ^ 2)

theorem gkw_bernoulli_mgf
    {p tilt : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    {n : ℕ} (f : (Fin n → Bool) → ℝ) (c : Fin n → ℝ)
    (hc : ∀ i, 0 ≤ c i)
    (htilt : ∀ i, |tilt| * c i ≤ 1)
    (hDiff : ∀ i x y, (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ c i) :
    gkwBernoulliMean p (fun x => Real.exp (tilt * (f x - gkwBernoulliMean p f))) ≤
      Real.exp (p * tilt^2 * ∑ i, (c i)^2) := by
  induction n with
  | zero => simp [gkwBernoulliMean]
  | succ n ih =>
    let f₀ := fun x : Fin n → Bool => f (Fin.cons false x)
    let f₁ := fun x : Fin n → Bool => f (Fin.cons true x)
    let m₀ := gkwBernoulliMean p f₀
    let m₁ := gkwBernoulliMean p f₁
    let m := (1 - p) * m₀ + p * m₁
    let v := p * tilt^2 * ∑ i : Fin n, (c i.succ)^2
    have hDiffTail (b : Bool) (i : Fin n) (x y : Fin n → Bool)
        (hxy : ∀ j, j ≠ i → x j = y j) :
        |f (Fin.cons b x) - f (Fin.cons b y)| ≤ c i.succ := by
      apply hDiff i.succ
      intro j hj
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
      · simp
      · simpa using hxy k (fun h => hj (congrArg Fin.succ h))
    have h₀ : gkwBernoulliMean p (fun x => Real.exp (tilt * (f₀ x - m₀))) ≤ Real.exp v :=
      ih f₀ (c ∘ Fin.succ) (fun i => hc _) (fun i => htilt _) (hDiffTail false)
    have h₁ : gkwBernoulliMean p (fun x => Real.exp (tilt * (f₁ x - m₁))) ≤ Real.exp v :=
      ih f₁ (c ∘ Fin.succ) (fun i => hc _) (fun i => htilt _) (hDiffTail true)
    have hPoint (x : Fin n → Bool) : |f₁ x - f₀ x| ≤ c 0 := by
      apply hDiff 0 (Fin.cons true x) (Fin.cons false x)
      intro j hj
      exact Fin.cases (fun hc => (hc rfl).elim) (fun _ _ => by simp) j hj
    have hMean : |m₁ - m₀| ≤ c 0 := by
      apply abs_le.mpr
      obtain ⟨hLower, hUpper⟩ : -c 0 ≤ m₁ - m₀ ∧ m₁ - m₀ ≤ c 0 := by
        constructor
        · have hBound := gkwBernoulliMean_mono hp hp₁ f₀ (fun x => 1 * f₁ x + c 0)
              (fun x => by linarith [(abs_le.mp (hPoint x)).1])
          rw [gkwBernoulliMean_affine, one_mul] at hBound
          exact (by change -c 0 ≤ gkwBernoulliMean p f₁ - gkwBernoulliMean p f₀
                    linarith only [hBound])
        · have hBound := gkwBernoulliMean_mono hp hp₁ f₁ (fun x => 1 * f₀ x + c 0)
              (fun x => by linarith [(abs_le.mp (hPoint x)).2])
          rw [gkwBernoulliMean_affine, one_mul] at hBound
          exact (by change gkwBernoulliMean p f₁ - gkwBernoulliMean p f₀ ≤ c 0
                    linarith only [hBound])
      exact ⟨hLower, hUpper⟩
    have hZ : |tilt * (m₁ - m₀)| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left hMean (abs_nonneg _)).trans (htilt 0)
    have hShift (g : (Fin n → Bool) → ℝ) (a : ℝ) :
        gkwBernoulliMean p (fun x => Real.exp (tilt * (g x - m))) =
          Real.exp (tilt * (a - m)) * gkwBernoulliMean p (fun x => Real.exp (tilt * (g x - a))) := by
      have hEq (x : Fin n → Bool) :
          Real.exp (tilt * (g x - m)) = Real.exp (tilt * (a - m)) * Real.exp (tilt * (g x - a)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      simp_rw [hEq]
      simpa using gkwBernoulliMean_affine p (Real.exp (tilt * (a - m))) 0
        (fun x => Real.exp (tilt * (g x - a)))
    change (1 - p) * gkwBernoulliMean p (fun x => Real.exp (tilt * (f₀ x - m))) +
      p * gkwBernoulliMean p (fun x => Real.exp (tilt * (f₁ x - m))) ≤ _
    rw [hShift f₀ m₀, hShift f₁ m₁]
    have hm₀ : tilt * (m₀ - m) = -p * (tilt * (m₁ - m₀)) := by dsimp [m]; ring
    have hm₁ : tilt * (m₁ - m) = (1 - p) * (tilt * (m₁ - m₀)) := by dsimp [m]; ring
    rw [hm₀, hm₁]
    let z := tilt * (m₁ - m₀)
    have hVar : p * z^2 + v ≤ p * tilt^2 * ∑ i, (c i)^2 := by
      rw [Fin.sum_univ_succ]
      have hs : (m₁ - m₀)^2 ≤ (c 0)^2 := by
        rw [← sq_abs (m₁ - m₀)]
        gcongr
      have hMul := mul_le_mul_of_nonneg_left hs (show 0 ≤ p * tilt^2 by positivity)
      dsimp [v, z]
      nlinarith only [hMul]
    calc
      _ ≤ ((1 - p) * Real.exp (-p * z) + p * Real.exp ((1 - p) * z)) * Real.exp v := by
        rw [add_mul, mul_assoc, mul_assoc]
        gcongr
      _ ≤ Real.exp (p * z^2) * Real.exp v :=
        mul_le_mul_of_nonneg_right (gkw_bernoulli_one_bit hp hp₁ hZ) (Real.exp_nonneg _)
      _ = Real.exp (p * z^2 + v) := by rw [Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr hVar


theorem gkwBernoulliMean_add (p : ℝ) {n : ℕ} (f g : (Fin n → Bool) → ℝ) :
    gkwBernoulliMean p (fun x => f x + g x) =
      gkwBernoulliMean p f + gkwBernoulliMean p g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [gkwBernoulliMean, ih]
    ring

noncomputable def gkwBernoulliProb (p : ℝ) {n : ℕ} (event : (Fin n → Bool) → Prop) : ℝ :=
  open Classical in gkwBernoulliMean p (fun x => if event x then 1 else 0)

open Classical in
theorem gkw_bernoulli_tail
    {p tilt a : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) (htilt : 0 ≤ tilt)
    {n : ℕ} (f : (Fin n → Bool) → ℝ) (c : Fin n → ℝ)
    (hc : ∀ i, 0 ≤ c i)
    (hsmall : ∀ i, tilt * c i ≤ 1)
    (hDiff : ∀ i x y, (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ c i) :
    gkwBernoulliProb p (fun x => a ≤ |f x - gkwBernoulliMean p f|) ≤
      2 * Real.exp (p * tilt^2 * ∑ i, (c i)^2 - tilt * a) := by
  let m := gkwBernoulliMean p f
  let pos := fun x => Real.exp (tilt * (f x - m))
  let neg := fun x => Real.exp (-tilt * (f x - m))
  have pointwise (x : Fin n → Bool) :
      (if a ≤ |f x - m| then (1 : ℝ) else 0) ≤
        Real.exp (-tilt * a) * (pos x + neg x) := by
    split_ifs with h
    ·
      have hExp : Real.exp (tilt * a) ≤ pos x + neg x := by
        rcases le_or_gt 0 (f x - m) with hs | hs
        · rw [abs_of_nonneg hs] at h
          exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h htilt)).trans
            (le_add_of_nonneg_right (Real.exp_nonneg _))
        · rw [abs_of_neg hs] at h
          apply le_trans _ (le_add_of_nonneg_left (Real.exp_nonneg _))
          apply Real.exp_le_exp.mpr
          simpa only [neg_mul, mul_neg] using mul_le_mul_of_nonneg_left h htilt
      have hb := mul_le_mul_of_nonneg_left hExp (Real.exp_nonneg (-tilt * a))
      rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero] at hb
      simpa only [neg_mul] using hb
    · positivity
  have hDom := gkwBernoulliMean_mono hp hp₁ _ _ pointwise
  change gkwBernoulliProb p _ ≤ _ at hDom
  have hAffine := gkwBernoulliMean_affine p (Real.exp (-tilt * a)) 0
    (fun x => pos x + neg x)
  simp only [add_zero] at hAffine
  rw [hAffine, gkwBernoulliMean_add] at hDom
  have hPos : gkwBernoulliMean p pos ≤ Real.exp (p * tilt^2 * ∑ i, (c i)^2) :=
    gkw_bernoulli_mgf hp hp₁ f c hc (fun i => by simpa [abs_of_nonneg htilt] using hsmall i)
      hDiff
  have hNeg : gkwBernoulliMean p neg ≤ Real.exp (p * tilt^2 * ∑ i, (c i)^2) := by
    simpa only [neg_sq] using
      gkw_bernoulli_mgf (tilt := -tilt) hp hp₁ f c hc
        (fun i => by simpa [abs_of_nonneg htilt] using hsmall i) hDiff
  refine hDom.trans ((mul_le_mul_of_nonneg_left (add_le_add hPos hNeg)
    (Real.exp_nonneg _)).trans_eq ?_)
  rw [mul_add, ← Real.exp_add]
  have hexp : -tilt * a + p * tilt ^ 2 * ∑ i, (c i) ^ 2 =
      p * tilt ^ 2 * ∑ i, (c i) ^ 2 - tilt * a := by ring
  rw [hexp]
  ring


theorem gkw_bernoulli_concentration
    {p a bound variance : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (ha : 0 < a) (hb : 0 < bound) {n : ℕ}
    (f : (Fin n → Bool) → ℝ) (c : Fin n → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hcBound : ∀ i, c i ≤ bound)
    (hvariance : p * ∑ i, (c i)^2 ≤ variance)
    (hDiff : ∀ i x y, (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ c i) :
    gkwBernoulliProb p (fun x => a ≤ |f x - gkwBernoulliMean p f|) ≤
      2 * Real.exp (-(a ^ 2 / (4 * variance + 2 * a * bound))) := by
  have hV : 0 ≤ variance := (by positivity : 0 ≤ p * ∑ i, (c i)^2).trans hvariance
  let denom := 2 * variance + a * bound
  let tilt := a / denom
  have hdenom : 0 < denom := by dsimp [denom]; positivity
  have ht : 0 ≤ tilt := div_nonneg ha.le hdenom.le
  have htd : tilt * denom = a := div_mul_cancel₀ _ hdenom.ne'
  have hsmall (i : Fin n) : tilt * c i ≤ 1 := by
    apply (mul_le_mul_of_nonneg_left (hcBound i) ht).trans
    dsimp [tilt]
    rw [div_mul_eq_mul_div, div_le_one hdenom]
    dsimp [denom]
    linarith
  apply (gkw_bernoulli_tail hp hp₁ ht f c hc hsmall hDiff).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  have hHalf : tilt * variance ≤ a / 2 := by
    have htb : 0 ≤ tilt * (a * bound) := by positivity
    dsimp [denom] at htd
    nlinarith only [htb, htd]
  have hQuadratic := mul_le_mul_of_nonneg_left hvariance (sq_nonneg tilt)
  have hLinear := mul_le_mul_of_nonneg_left hHalf ht
  have hRhs : tilt * a / 2 = a ^ 2 / (4 * variance + 2 * a * bound) := by
    have hDen : 4 * variance + 2 * a * bound = 2 * denom := by dsimp [denom]; ring
    rw [hDen]
    dsimp [tilt]
    field_simp [hdenom.ne']
  rw [← hRhs]
  nlinarith only [hQuadratic, hLinear]

end GKW
