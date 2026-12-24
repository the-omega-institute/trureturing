/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedAnchorOnlyInfimum
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedAnchorOnlyInfimum
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.Calculus.Deriv.MeanValue]
   utility: none
   digest: With only anchor uncertainty, the infimum comes from the capped collision depth. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Sqrt

/-! The anchor-only inverse cost controls both the depth split and the deviation from
its optimal diagonal depth. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedAnchorOnlyInfimum

open Set
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition (transformedCost)

private noncomputable def diagonalProfile (m : ℝ) : ℝ :=
  (4 - 3 * m + 2 * m ^ 2) / (2 * m ^ 3 * (1 - m))

private theorem split_gap {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 1) :
    diagonalProfile ((a + b) / 2) + (b - a) ^ 2 / 8 ≤
      transformedCost 1 0 0 (a, b) := by
  let s := a + b
  let p := a * b
  let q := (s / 2) ^ 2
  let A := s * (s ^ 2 - 2 * s + 4)
  let H := fun r : ℝ => (A + 2 * (1 - s) * r) / r ^ 2
  have hposb := ha.trans hab
  have hs : 0 < s := by dsimp [s]; linarith
  have hs₂ : 0 < 2 - s := by dsimp [s]; linarith
  have hp : 0 < p := mul_pos ha hposb
  have hq : 0 < q := sq_pos_of_pos (half_pos hs)
  have hgap : q - p = (b - a) ^ 2 / 4 := by dsimp [q, p, s]; ring
  have hpq : p ≤ q := by linarith [sq_nonneg (b - a)]
  have hps : p ≤ s := by dsimp [p, s]; linarith [mul_le_of_le_one_right ha.le hb]
  have hp₁ : p ≤ 1 := (mul_le_of_le_one_right ha.le hb).trans (hab.le.trans hb)
  have hA : 3 * s ≤ A := by
    dsimp [A]
    nlinarith only [mul_nonneg hs.le (sq_nonneg (s - 1))]
  have hB (r : ℝ) (hr : 0 ≤ r) (hrs : r ≤ s) : 2 * s ≤ A + (1 - s) * r := by
    nlinarith only [hA, hrs, mul_nonneg hs₂.le hr]
  have hqs : q ≤ s := by
    have hm : s / 2 ≤ 1 := by linarith
    have := mul_le_of_le_one_right (half_pos hs).le hm
    dsimp [q]
    nlinarith only [this, hs]
  have hden : 0 < p ^ 2 * q ^ 2 := by positivity
  have hmain : 2 * (q - p) ≤ H p - H q := by
    have hcoeff : 2 * (p ^ 2 * q ^ 2) ≤
        q * (A + (1 - s) * p) + p * (A + (1 - s) * q) := by
      have hqTerm := mul_le_mul_of_nonneg_left (hB p hp.le hps) hq.le
      have hpTerm := mul_nonneg hp.le
        (show 0 ≤ A + (1 - s) * q by linarith only [hB q hq.le hqs, hs])
      have hqS := mul_le_mul_of_nonneg_left hqs hq.le
      have hpSq : p ^ 2 ≤ 1 := by simpa using (sq_le_sq₀ hp.le zero_le_one).2 hp₁
      have hproduct := mul_le_of_le_one_left (sq_nonneg q) hpSq
      nlinarith only [hqTerm, hpTerm, hqS, hproduct]
    have hfact : H p - H q =
        (q - p) * (q * (A + (1 - s) * p) + p * (A + (1 - s) * q)) /
          (p ^ 2 * q ^ 2) := by
      dsimp [H]
      field_simp [hp.ne', hq.ne']
      ring
    rw [hfact]
    exact (le_div_iff₀ hden).2 (by
      rw [mul_comm 2, mul_assoc]
      exact mul_le_mul_of_nonneg_left hcoeff (sub_nonneg.mpr hpq))
  have hcost : transformedCost 1 0 0 (a, b) = H p / (2 * (2 - s)) := by
    simp only [transformedCost, one_mul, zero_mul, add_zero]
    dsimp [H, p, A, s]
    field_simp [ha.ne', hposb.ne', show 2 - a - b ≠ 0 by dsimp [s] at hs₂; linarith,
      show 2 - (a + b) ≠ 0 by dsimp [s] at hs₂; linarith]
    ring
  have hdiag : diagonalProfile (s / 2) = H q / (2 * (2 - s)) := by
    dsimp [diagonalProfile, H, q, A]
    field_simp [hs.ne', show 1 - s / 2 ≠ 0 by linarith, hs₂.ne']
    ring
  have hupper : 2 * (2 - s) ≤ 4 := by linarith
  rw [hcost, hdiag]
  have h := (le_div_iff₀ (show 0 < 2 * (2 - s) by positivity)).2
    (show (b - a) ^ 2 / 8 * (2 * (2 - s)) ≤ H p - H q from
      (mul_le_mul_of_nonneg_left hupper (by positivity)).trans (by linarith [hmain, hgap]))
  rw [sub_div] at h
  linarith

private theorem diagonalProfile_deriv {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt diagonalProfile ((4 * x - 3) * (x ^ 2 - 2 * x + 4) /
      (2 * x ^ 4 * (1 - x) ^ 2)) x := by
  have hi := hasDerivAt_id x
  have hn := ((hasDerivAt_const x (4 : ℝ)).sub (hi.const_mul 3)).add
    ((hi.pow 2).const_mul 2)
  have hd := ((hi.pow 3).const_mul 2).mul ((hasDerivAt_const x (1 : ℝ)).sub hi)
  have hxpos := hx.1
  have hdiff := sub_pos.mpr hx.2
  have hden : 2 * x ^ 3 * (1 - x) ≠ 0 := by positivity
  convert hn.div hd hden using 1
  · rfl
  · simp only [id_eq, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Nat.cast_ofNat]
    field_simp [hxpos.ne', hdiff.ne']
    ring

private theorem derivative_factor_ge {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    3 / 2 ≤ (x ^ 2 - 2 * x + 4) / (2 * x ^ 4 * (1 - x) ^ 2) := by
  have hxPow : x ^ 4 ≤ 1 := by
    exact pow_le_one₀ hx.1.le hx.2.le
  have h1mx : 1 - x ≤ 1 := by linarith [hx.1]
  have hdiffPow : (1 - x) ^ 2 ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hx.2.le) h1mx
  have hxpos := hx.1
  have hdiff := sub_pos.mpr hx.2
  have hden : 0 < 2 * x ^ 4 * (1 - x) ^ 2 := by positivity
  apply (le_div_iff₀ hden).2
  have hproduct := mul_le_of_le_one_left (sq_nonneg (1 - x)) hxPow
  nlinarith only [hproduct, hdiffPow, sq_nonneg (x - 1)]

private theorem diagonal_gap {m u : ℝ}
    (hm : m ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Ioo (0 : ℝ) 1)
    (hu₃ : u ≤ 3 / 4) (hcap : m ≤ u ∨ u = 3 / 4) :
    diagonalProfile u + 3 * (m - u) ^ 2 ≤ diagonalProfile m := by
  let f := fun x : ℝ => diagonalProfile x - 3 * (x - u) ^ 2
  have hderiv {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt f (((4 * x - 3) * (x ^ 2 - 2 * x + 4) /
        (2 * x ^ 4 * (1 - x) ^ 2)) - 6 * (x - u)) x := by
    convert (diagonalProfile_deriv hx).sub
      ((((hasDerivAt_id x).sub_const u).pow 2).const_mul 3) using 1
    · rfl
    · simp only [id_eq, Nat.cast_ofNat]
      ring
  have hdiff : ∀ x ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ f x :=
    fun _ hx => (hderiv hx).differentiableAt
  have hleft (hmu : m ≤ u) : f u ≤ f m := by
    have hsub : Icc m u ⊆ Ioo (0 : ℝ) 1 := fun _ hx =>
      ⟨hm.1.trans_le hx.1, hx.2.trans_lt hu.2⟩
    apply (antitoneOn_of_deriv_nonpos (convex_Icc m u)
      (fun x hx => (hdiff x (hsub hx)).continuousAt.continuousWithinAt)
      (fun x hx => (hdiff x (hsub (interior_subset hx))).differentiableWithinAt)
      (fun x hx => ?_)) (left_mem_Icc.mpr hmu) (right_mem_Icc.mpr hmu) hmu
    have hx := interior_subset hx
    have hx' := hsub hx
    rw [(hderiv hx').deriv, mul_div_assoc]
    have hl := mul_le_mul_of_nonpos_left (derivative_factor_ge hx')
      (show 4 * x - 3 ≤ 0 by linarith [hx.2])
    linarith only [hl, hu₃]
  have hright (hum : u ≤ m) (he : u = 3 / 4) : f u ≤ f m := by
    have hsub : Icc u m ⊆ Ioo (0 : ℝ) 1 := fun _ hx =>
      ⟨hu.1.trans_le hx.1, hx.2.trans_lt hm.2⟩
    apply (monotoneOn_of_deriv_nonneg (convex_Icc u m)
      (fun x hx => (hdiff x (hsub hx)).continuousAt.continuousWithinAt)
      (fun x hx => (hdiff x (hsub (interior_subset hx))).differentiableWithinAt)
      (fun x hx => ?_)) (left_mem_Icc.mpr hum) (right_mem_Icc.mpr hum) hum
    have hx := interior_subset hx
    have hx' := hsub hx
    rw [(hderiv hx').deriv, mul_div_assoc]
    have hl := mul_le_mul_of_nonneg_left (derivative_factor_ge hx')
      (show 0 ≤ 4 * x - 3 by linarith [hx.1])
    linarith only [hl, he]
  have hmin : f u ≤ f m := by
    rcases le_or_gt m u with hmu | hum
    · exact hleft hmu
    · exact hright hum.le (hcap.resolve_left hum.not_ge)
  dsimp [f] at hmin
  linarith

open Filter
open scoped Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness (legalRatios)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedOuter (weightedCost)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
  (physicalDepth weightedCost_eq_transformed)

attribute [local irreducible] weightedCost

private noncomputable def depthRoot (w : ℝ) : ℝ := 1 - Real.sqrt (1 - w)

private theorem depthRoot_pos {w : ℝ} (hw : w ∈ Ioc (0 : ℝ) 1) :
    0 < depthRoot w := by
  unfold depthRoot
  refine sub_pos.mpr ?_
  simpa using Real.sqrt_lt_sqrt (sub_nonneg.mpr hw.2) (show 1 - w < 1 by linarith [hw.1])

private theorem depthRoot_le_one (w : ℝ) : depthRoot w ≤ 1 :=
  sub_le_self _ (Real.sqrt_nonneg _)

private theorem depthRoot_strict {w z : ℝ} (hwz : w < z) (hz : z ≤ 1) :
    depthRoot w < depthRoot z := by
  unfold depthRoot
  exact sub_lt_sub_left
    (Real.sqrt_lt_sqrt (sub_nonneg.mpr hz) (sub_lt_sub_left hwz 1)) 1

private theorem physicalDepth_depthRoot {w : ℝ} (hw : w ≤ 1) :
    physicalDepth (depthRoot w) = w := by
  dsimp [physicalDepth, depthRoot]
  nlinarith only [Real.sq_sqrt (sub_nonneg.mpr hw)]

private theorem physicalDepth_strict {a b : ℝ} (hab : a < b) (hb : b ≤ 1) :
    physicalDepth a < physicalDepth b := by
  unfold physicalDepth
  nlinarith only [mul_pos (sub_pos.mpr hab) (show 0 < 2 - a - b by linarith)]

private theorem depthRoot_continuous : Continuous depthRoot := by
  unfold depthRoot
  fun_prop

private theorem physicalDepth_continuous : Continuous physicalDepth := by
  unfold physicalDepth
  fun_prop

private theorem weightedCost_anchor_eq {α t x y : ℝ} (hα : 0 ≤ α)
    (ht : t ∈ Ioc (0 : ℝ) 1) (hz : (x, y) ∈ legalRatios) :
    weightedCost α 0 0 t x y =
      (t ^ 3 * α) * transformedCost 1 0 0 (depthRoot (t * x), depthRoot (t * y)) := by
  have hy : 0 < y := hz.1.trans hz.2.1
  have hty : t * y ≤ t := mul_le_of_le_one_right ht.1.le hz.2.2
  have hxy : t * x < t * y := mul_lt_mul_of_pos_left hz.2.1 ht.1
  have hpa := physicalDepth_depthRoot (hxy.le.trans (hty.trans ht.2))
  have hpb := physicalDepth_depthRoot (hty.trans ht.2)
  have ha := depthRoot_pos ⟨mul_pos ht.1 hz.1, hxy.le.trans (hty.trans ht.2)⟩
  have hab := depthRoot_strict hxy (hty.trans ht.2)
  have hb := depthRoot_le_one (t * y)
  have hbt := hpb ▸ hty
  have hx' : physicalDepth (depthRoot (t * x)) / t = x := by
    rw [hpa, mul_comm, mul_div_cancel_right₀ _ ht.1.ne']
  have hy' : physicalDepth (depthRoot (t * y)) / t = y := by
    rw [hpb, mul_comm, mul_div_cancel_right₀ _ ht.1.ne']
  have heq := weightedCost_eq_transformed hα le_rfl le_rfl ht ha hab hb hbt
  rw [hx', hy'] at heq
  rw [heq]
  simp only [transformedCost, zero_mul, add_zero, one_mul]
  ring

private theorem transformed_diagonal {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    transformedCost 1 0 0 (u, u) = diagonalProfile u := by
  have hu₀ := hu.1.ne'
  have hu₁ := (sub_pos.mpr hu.2).ne'
  have hden₁ : 2 - u - u ≠ 0 := by linarith [hu.2]
  simp only [transformedCost, diagonalProfile, zero_mul, add_zero, one_mul]
  field_simp [hu₀, hu₁, hden₁]
  ring

private theorem transformed_at_diagonal {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    ContinuousAt (transformedCost 1 0 0) (u, u) := by
  have hcost : transformedCost 1 0 0 = fun z : ℝ × ℝ =>
      ((1 - z.2) ^ 2 + 3) / (2 * z.1 ^ 2 * z.2 * (2 - z.1 - z.2)) +
      ((1 - z.1) ^ 2 + (1 - z.1) * (1 - z.2) + (1 - z.2) ^ 2 -
        (1 - z.1) - (1 - z.2) + 3) / (2 * z.1 * z.2 ^ 2 * (2 - z.1 - z.2)) := by
    funext z
    simp [transformedCost]
  rw [hcost]
  have hu₀ := hu.1.ne'
  have hden : 2 - u - u ≠ 0 := by linarith [hu.2]
  fun_prop (disch := simp [hu₀, hden])

private theorem tendsto_of_sq_sub {f : ℕ → ℝ} {u : ℝ}
    (h : Tendsto (fun n => (f n - u) ^ 2) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 u) := by
  have hroot := Real.continuous_sqrt.continuousAt.tendsto.comp h
  apply tendsto_iff_norm_sub_tendsto_zero.2
  simpa [Function.comp_def, Real.norm_eq_abs, Real.sqrt_sq_eq_abs] using hroot

private theorem anchor_cap_physical {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    physicalDepth (min (3 / 4) (depthRoot t)) = min t (15 / 16) := by
  have hd := physicalDepth_depthRoot ht.2
  have hthree : physicalDepth (3 / 4) = 15 / 16 := by norm_num [physicalDepth]
  rcases le_total (depthRoot t) (3 / 4) with h | h
  · rw [min_eq_right h, hd, min_eq_left]
    rw [← hd, ← hthree]
    exact h.eq_or_lt.elim (congrArg physicalDepth · |>.le)
      (fun hlt => (physicalDepth_strict hlt (by norm_num)).le)
  · rw [min_eq_left h, hthree, min_eq_right]
    rw [← hd, ← hthree]
    exact h.eq_or_lt.elim (congrArg physicalDepth · |>.le)
      (fun hlt => (physicalDepth_strict hlt (depthRoot_le_one t)).le)

private theorem anchor_design_gap {t x y : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    (hz : (x, y) ∈ legalRatios) :
    let u := min (3 / 4) (depthRoot t)
    let a := depthRoot (t * x)
    let b := depthRoot (t * y)
    diagonalProfile u + 3 * ((a + b) / 2 - u) ^ 2 + (b - a) ^ 2 / 8 ≤
      transformedCost 1 0 0 (a, b) := by
  dsimp only
  let u := min (3 / 4) (depthRoot t)
  let a := depthRoot (t * x)
  let b := depthRoot (t * y)
  have hty := mul_le_of_le_one_right ht.1.le hz.2.2
  have htx := mul_lt_mul_of_pos_left hz.2.1 ht.1
  have ha : 0 < a := depthRoot_pos ⟨mul_pos ht.1 hz.1, htx.le.trans (hty.trans ht.2)⟩
  have hab : a < b := depthRoot_strict htx (hty.trans ht.2)
  have hb : b ≤ 1 := depthRoot_le_one _
  have hbcap : b ≤ depthRoot t := hty.eq_or_lt.elim (congrArg depthRoot · |>.le)
    (fun h => (depthRoot_strict h ht.2).le)
  have hmean : (a + b) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hu : u ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min (by norm_num) (depthRoot_pos ht), (min_le_left _ _).trans_lt (by norm_num)⟩
  have hcap : (a + b) / 2 ≤ u ∨ u = 3 / 4 := by
    rcases le_total (depthRoot t) (3 / 4) with h | h
    · exact Or.inl (by dsimp [u]; rw [min_eq_right h]; linarith)
    · exact Or.inr (min_eq_left h)
  linarith only [diagonal_gap hmean hu (min_le_left _ _) hcap, split_gap ha hab hb]

private theorem legal_of_transformed {t a b : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    (ha : 0 < a) (hab : a < b) (hb : b ≤ 1) (hbt : physicalDepth b ≤ t) :
    (physicalDepth a / t, physicalDepth b / t) ∈ legalRatios := by
  have hpa : 0 < physicalDepth a := mul_pos ha (by linarith)
  exact ⟨div_pos hpa ht.1, div_lt_div_of_pos_right (physicalDepth_strict hab hb) ht.1,
    (div_le_iff₀ ht.1).2 (by simpa using hbt)⟩

/-- The original cost has the diagonal infimum, approached exactly at the capped collision depth. -/
theorem weighted_anchor_only_infimum {α t : ℝ} (hα : 0 < α)
    (ht : t ∈ Ioc (0 : ℝ) 1) :
    let u := min (3 / 4) (1 - Real.sqrt (1 - t))
    let L := (t ^ 3 * α) * ((4 - 3 * u + 2 * u ^ 2) / (2 * u ^ 3 * (1 - u)))
    let cost := fun p : ℝ × ℝ => weightedCost α 0 0 t p.1 p.2
    IsGLB (cost '' legalRatios) L ∧
      (∀ p ∈ legalRatios, L < cost p) ∧
      ∀ z : ℕ → ℝ × ℝ, (∀ n, z n ∈ legalRatios) →
        (Tendsto (cost ∘ z) atTop (𝓝 L) ↔
          Tendsto (fun n => (t * (z n).1, t * (z n).2)) atTop
            (𝓝 (min t (15 / 16), min t (15 / 16)))) := by
  dsimp only
  let u := min (3 / 4) (depthRoot t)
  let K := t ^ 3 * α
  let L := K * diagonalProfile u
  let cost := fun p : ℝ × ℝ => weightedCost α 0 0 t p.1 p.2
  have hK : 0 < K := mul_pos (pow_pos ht.1 _) hα
  have hu₃ : u ≤ 3 / 4 := min_le_left _ _
  have hu : u ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min (by norm_num) (depthRoot_pos ht), hu₃.trans_lt (by norm_num)⟩
  have hucap : physicalDepth u = min t (15 / 16) := anchor_cap_physical ht
  have hrootu : depthRoot (physicalDepth u) = u := by
    have hid : 1 - physicalDepth u = (1 - u) ^ 2 := by unfold physicalDepth; ring
    unfold depthRoot
    rw [hid, Real.sqrt_sq (sub_nonneg.mpr hu.2.le)]
    ring
  have hstrict (p : ℝ × ℝ) (hp : p ∈ legalRatios) : L < cost p := by
    obtain ⟨x, y⟩ := p
    have hy : t * y ≤ 1 := (mul_le_of_le_one_right ht.1.le hp.2.2).trans ht.2
    have hs := depthRoot_strict (mul_lt_mul_of_pos_left hp.2.1 ht.1) hy
    have hgap := anchor_design_gap ht hp
    dsimp only at hgap
    dsimp only [cost, L]
    rw [weightedCost_anchor_eq hα.le ht hp]
    apply mul_lt_mul_of_pos_left _ hK
    have hsplit := sq_pos_of_pos (sub_pos.mpr hs)
    nlinarith only [hgap, hsplit,
      sq_nonneg ((depthRoot (t * x) + depthRoot (t * y)) / 2 - u)]
  have hreverse {z : ℕ → ℝ × ℝ} (hz : ∀ n, z n ∈ legalRatios)
      (hd : Tendsto (fun n => (t * (z n).1, t * (z n).2)) atTop
        (𝓝 (physicalDepth u, physicalDepth u))) : Tendsto (cost ∘ z) atTop (𝓝 L) := by
    have hx := depthRoot_continuous.continuousAt.tendsto.comp (continuous_fst.continuousAt.tendsto.comp hd)
    have hy := depthRoot_continuous.continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp hd)
    have hxy : Tendsto (fun n => (depthRoot (t * (z n).1), depthRoot (t * (z n).2)))
        atTop (𝓝 (u, u)) := by simpa [Function.comp_def, hrootu] using hx.prodMk_nhds hy
    have hc := (transformed_at_diagonal hu).tendsto.comp hxy
    rw [transformed_diagonal hu] at hc
    exact (hc.const_mul K).congr fun n => (weightedCost_anchor_eq hα.le ht (hz n)).symm
  have hinf : IsGLB (cost '' legalRatios) L := by
    refine ⟨?_, ?_⟩
    · rintro l ⟨p, hp, rfl⟩
      exact (hstrict p hp).le
    · intro l hl
      let a (n : ℕ) : ℝ := u - u / (2 * ((n : ℝ) + 1))
      let z (n : ℕ) : ℝ × ℝ := (physicalDepth (a n) / t, physicalDepth u / t)
      have hlegal (n : ℕ) : z n ∈ legalRatios := by
        have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have hden : 0 < 2 * ((n : ℝ) + 1) := by positivity
        apply legal_of_transformed ht _ _ hu.2.le (hucap ▸ min_le_left _ _)
        · dsimp [a]
          apply sub_pos.mpr
          exact (div_lt_iff₀ hden).2 (by nlinarith only [hu.1, mul_nonneg hu.1.le hn])
        · exact sub_lt_self _ (div_pos hu.1 hden)
      have hd : Tendsto (fun n : ℕ => u / (2 * ((n : ℝ) + 1))) atTop (𝓝 0) := by
        have hone := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 2
        simpa [div_div, mul_comm, div_eq_mul_inv] using hone.const_mul u
      have ha : Tendsto a atTop (𝓝 u) := by simpa only [sub_zero] using hd.const_sub u
      have hp := physicalDepth_continuous.continuousAt.tendsto.comp ha
      have hdepth : Tendsto (fun n => (t * (z n).1, t * (z n).2)) atTop
          (𝓝 (physicalDepth u, physicalDepth u)) := by
        simpa [z, Function.comp_def, mul_div_cancel₀ _ ht.1.ne'] using
          (hp.prodMk_nhds (tendsto_const_nhds (f := atTop) (x := physicalDepth u)))
      exact ge_of_tendsto' (hreverse hlegal hdepth) fun n => hl (Set.mem_image_of_mem cost (hlegal n))
  refine ⟨hinf, hstrict, fun z hz => ⟨?_, ?_⟩⟩
  · intro hc
    let a (n : ℕ) := depthRoot (t * (z n).1)
    let b (n : ℕ) := depthRoot (t * (z n).2)
    let m (n : ℕ) := (a n + b n) / 2
    let e (n : ℕ) := (cost (z n) - L) / K
    have he : Tendsto e atTop (𝓝 0) := by
      change Tendsto (cost ∘ z) atTop (𝓝 L) at hc
      simpa only [Function.comp_def, sub_self, zero_div] using (hc.sub_const L).div_const K
    have hgap (n : ℕ) : 3 * (m n - u) ^ 2 + (b n - a n) ^ 2 / 8 ≤ e n := by
      have hg := anchor_design_gap ht (hz n)
      dsimp only at hg
      dsimp only [e, L, cost]
      rw [weightedCost_anchor_eq hα.le ht (hz n)]
      apply (le_div_iff₀ hK).2
      dsimp only [m, a, b]
      change (3 * ((depthRoot (t * (z n).1) + depthRoot (t * (z n).2)) / 2 - u) ^ 2 +
        (depthRoot (t * (z n).2) - depthRoot (t * (z n).1)) ^ 2 / 8) * K ≤
          K * transformedCost 1 0 0 (depthRoot (t * (z n).1), depthRoot (t * (z n).2)) -
            K * diagonalProfile u
      have hg' := mul_le_mul_of_nonneg_right hg hK.le
      dsimp [u] at hg' ⊢
      linarith only [hg']
    have hmean : Tendsto m atTop (𝓝 u) := by
      apply tendsto_of_sq_sub
      apply squeeze_zero (fun n => sq_nonneg _) ?_
        (by simpa only [zero_div] using he.div_const 3)
      intro n
      linarith only [hgap n, sq_nonneg (b n - a n)]
    have hsplit : Tendsto (fun n => b n - a n) atTop (𝓝 0) := by
      apply tendsto_of_sq_sub
      simp only [sub_zero]
      apply squeeze_zero (fun n => sq_nonneg _) ?_
        (by simpa only [mul_zero] using he.const_mul 8)
      intro n
      linarith only [hgap n, sq_nonneg (m n - u)]
    have ha : Tendsto a atTop (𝓝 u) := by
      have h := hmean.sub (hsplit.div_const 2)
      simp only [zero_div, sub_zero] at h
      exact h.congr fun n => by dsimp [m]; ring
    have hb : Tendsto b atTop (𝓝 u) := by
      have h := hmean.add (hsplit.div_const 2)
      simp only [zero_div, add_zero] at h
      exact h.congr fun n => by dsimp [m]; ring
    have hx' := physicalDepth_continuous.continuousAt.tendsto.comp ha
    have hy' := physicalDepth_continuous.continuousAt.tendsto.comp hb
    rw [← hucap]
    refine (hx'.prodMk_nhds hy').congr fun n => ?_
    have hy := (mul_le_of_le_one_right ht.1.le (hz n).2.2).trans ht.2
    have hx := (mul_le_mul_of_nonneg_left (hz n).2.1.le ht.1.le).trans hy
    exact Prod.ext (physicalDepth_depthRoot hx) (physicalDepth_depthRoot hy)
  · rw [← hucap]
    exact hreverse hz

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedAnchorOnlyInfimum
