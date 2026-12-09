/- GID: D5/S3/Geometry/Lorentz/WorldlineProperTimeMoments
   generality: G
   mirror-B: D5/B/S3/Geometry/Lorentz/WorldlineProperTimeMoments
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The exact proper-time interval and endpoint equality at prescribed velocity moments. -/

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Proper time at prescribed velocity moments -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Lorentz.WorldlineProperTimeMoments

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A weighted list pairs normalized coordinate durations with spatial velocities. -/
def weightedSum {F : Type*} [AddCommMonoid F] [SMul ℝ F]
    (p : List (ℝ × E)) (f : E → F) : F :=
  (p.map fun z => z.1 • f z.2).sum

/-- Nonnegative normalized durations and causal velocities. Zero durations may be erased. -/
def Causal (p : List (ℝ × E)) : Prop :=
  (∀ z ∈ p, 0 ≤ z.1 ∧ ‖z.2‖ ≤ 1) ∧ (p.map Prod.fst).sum = 1

/-- The Minkowski proper time of a unit coordinate-time leg at speed `r`. -/
def clock (r : ℝ) : ℝ := Real.sqrt (1 - r ^ 2)

/-- The total proper time per unit coordinate time. -/
def properTime (p : List (ℝ × E)) : ℝ := weightedSum p (fun v => clock ‖v‖)

/-- The sharp lower endpoint in the feasible moment class. -/
def lower (a s : ℝ) : ℝ :=
  if a ≤ s then 1 - s else (1 - a) * Real.sqrt ((1 - s) / (1 - 2 * a + s))

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
private theorem sum_cons {F : Type*} [AddCommMonoid F] [SMul ℝ F]
    (z : ℝ × E) (p : List (ℝ × E)) (f : E → F) :
    weightedSum (z :: p) f = z.1 • f z.2 + weightedSum p f := rfl

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
private theorem sum_affine (p : List (ℝ × E)) (f g : E → ℝ) (c b d : ℝ) :
    weightedSum p (fun v => c + b * f v + d * g v) =
      c * (p.map Prod.fst).sum + b * weightedSum p f + d * weightedSum p g := by
  induction p with
  | nil => simp [weightedSum]
  | cons z p ih =>
    simp only [sum_cons, List.map_cons, List.sum_cons, smul_eq_mul, ih]
    ring

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
private theorem sum_le_eq (p : List (ℝ × E)) (f g : E → ℝ)
    (h : ∀ z ∈ p, 0 ≤ z.1 ∧ f z.2 ≤ g z.2) :
    weightedSum p f ≤ weightedSum p g ∧
      (weightedSum p f = weightedSum p g ↔ ∀ z ∈ p, 0 < z.1 → f z.2 = g z.2) := by
  induction p with
  | nil => simp [weightedSum]
  | cons z p ih =>
    rcases ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) with ⟨hle, heq⟩
    have hz := h z (List.mem_cons_self)
    have hhead := mul_le_mul_of_nonneg_left hz.2 hz.1
    simp only [sum_cons, smul_eq_mul]
    refine ⟨add_le_add hhead hle, ?_⟩
    constructor
    · intro hs y hy hw
      rcases List.mem_cons.mp hy with rfl | hy
      · exact (mul_left_cancel₀ hw.ne' (by linarith : y.1 * f y.2 = y.1 * g y.2))
      · exact heq.mp (by linarith) y hy hw
    · intro hs
      have ht := heq.mpr (fun y hy => hs y (List.mem_cons_of_mem _ hy))
      by_cases hw : 0 < z.1
      · rw [hs z List.mem_cons_self hw, ht]
      · have hz0 : z.1 = 0 := by linarith [hz.1]
        simp [hz0, ht]

omit [InnerProductSpace ℝ E] in
private theorem square_mean (p : List (ℝ × E)) (hp : Causal p) (f : E → ℝ) :
    weightedSum p f ^ 2 ≤ weightedSum p (fun v => f v ^ 2) ∧
      (weightedSum p f ^ 2 = weightedSum p (fun v => f v ^ 2) ↔
        ∀ z ∈ p, 0 < z.1 → f z.2 = weightedSum p f) := by
  let c := weightedSum p f
  have h := sum_le_eq p (fun _ => 0) (fun v => (f v - c) ^ 2)
    (fun z hz => ⟨(hp.1 z hz).1, sq_nonneg _⟩)
  have hs : weightedSum p (fun v => (f v - c) ^ 2) =
      weightedSum p (fun v => f v ^ 2) - c ^ 2 := by
    have he : (fun v : E => (f v - c) ^ 2) =
        (fun v => c ^ 2 + (-2 * c) * f v + 1 * f v ^ 2) := by
      funext v
      ring
    rw [he, sum_affine, hp.2]
    change c ^ 2 * 1 + -2 * c * c + 1 * _ = _
    ring
  have hzero : weightedSum p (fun _ => (0 : ℝ)) = 0 := by simp [weightedSum]
  rw [hs, hzero] at h
  refine ⟨by linarith [h.1], ?_⟩
  constructor
  · intro he z hz hw
    have hsq := h.2.mp (by linarith) z hz hw
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq.symm)
  · intro he
    have hsq := h.2.mpr (fun z hz hw => by rw [he z hz hw]; simp [c])
    linarith

private theorem clock_sq {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    clock r ^ 2 = 1 - r ^ 2 :=
  Real.sq_sqrt (by nlinarith [mul_nonneg hr (sub_nonneg.mpr hr')])

private theorem clock_chord {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    1 - r ^ 2 ≤ clock r ∧ (1 - r ^ 2 = clock r ↔ r = 0 ∨ r = 1) := by
  have hsq := clock_sq hr hr'
  have hnon : 0 ≤ clock r := Real.sqrt_nonneg _
  have hunit : clock r ≤ 1 := by nlinarith
  refine ⟨by nlinarith [mul_nonneg hnon (sub_nonneg.mpr hunit)], ?_⟩
  constructor
  · intro he
    have hz : clock r * (clock r - 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hz with h | h
    · right
      nlinarith
    · left
      nlinarith
  · rintro (rfl | rfl) <;> norm_num [clock]

-- This is the tangent to sqrt ((1+r)/(1-r)) multiplied by (1-r).
-- Squaring on the positive part gives a factor (r-u)^2, including strictness.
private theorem clock_tangent {u r : ℝ} (hu : 0 < u) (hu' : u < 1)
    (hr : 0 ≤ r) (hr' : r ≤ 1) :
    let d := 1 - u ^ 2
    let k := 1 / ((1 - u) * clock u)
    k * ((1 - r) * (d + r - u)) ≤ clock r ∧
      (k * ((1 - r) * (d + r - u)) = clock r ↔ r = u ∨ r = 1) := by
  dsimp only
  let d := 1 - u ^ 2
  let b := 1 - u
  let c := clock u
  let q := (1 - r) * (d + r - u)
  have hb : 0 < b := by dsimp [b]; linarith
  have hc : 0 < c := by
    apply Real.sqrt_pos.2
    nlinarith [mul_pos hu (sub_pos.mpr hu')]
  have hbc : 0 < b * c := mul_pos hb hc
  change 1 / (b * c) * q ≤ clock r ∧
    (1 / (b * c) * q = clock r ↔ r = u ∨ r = 1)
  rw [one_div_mul_eq_div, div_le_iff₀ hbc, div_eq_iff hbc.ne']
  by_cases hnull : r = 1
  · subst r
    simp [q, clock]
  have htime : 0 < clock r := by
    apply Real.sqrt_pos.2
    nlinarith [mul_nonneg hr (sub_nonneg.mpr hr'), lt_of_le_of_ne hr' hnull]
  have hfactor : (clock r * (b * c)) ^ 2 - q ^ 2 =
      (1 - r) * (r - u) ^ 2 * ((d + r - u) + u * b) := by
    unfold q
    rw [mul_pow, mul_pow, clock_sq hr hr', show c ^ 2 = d from clock_sq hu.le hu'.le]
    dsimp [b, d]
    ring
  have heq : r = u → q = clock r * (b * c) := by
    intro h
    subst r
    have hs : c ^ 2 = d := clock_sq hu.le hu'.le
    change b * (d + u - u) = c * (b * c)
    rw [add_sub_cancel_right, ← hs]
    ring
  by_cases hru : r = u
  · simp [hru, heq hru]
  have hlt : q < clock r * (b * c) := by
    by_cases hq : 0 < d + r - u
    · have hpos := mul_pos
        (mul_pos (sub_pos.mpr (lt_of_le_of_ne hr' hnull)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hru)))
        (add_pos_of_pos_of_nonneg hq (mul_nonneg hu.le hb.le))
      rw [← hfactor] at hpos
      nlinarith [mul_pos htime hbc]
    · exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hr') (le_of_not_gt hq))
        (mul_pos htime hbc)
  exact ⟨hlt.le, by simp [hlt.ne, hru, hnull]⟩

open scoped RealInnerProductSpace

private theorem direction [Nontrivial E] (m : E) :
    ∃ e : E, ‖e‖ = 1 ∧ ‖m‖ • e = m := by
  by_cases hm : m = 0
  · obtain ⟨v, hv⟩ := exists_ne (0 : E)
    exact ⟨NormedSpace.normalize v, NormedSpace.norm_normalize hv, by simp [hm]⟩
  · exact ⟨NormedSpace.normalize m, NormedSpace.norm_normalize hm,
      NormedSpace.norm_smul_normalize m⟩

private theorem inner_mean (p : List (ℝ × E)) (e : E) :
    ⟪e, weightedSum p id⟫ = weightedSum p (fun v => ⟪e, v⟫) := by
  induction p with
  | nil => simp [weightedSum]
  | cons z p ih => simp [sum_cons, inner_add_right, real_inner_smul_right, ih]

private theorem projection_eq {e v : E} (he : ‖e‖ = 1) :
    ⟪e, v⟫ = ‖v‖ ↔ v = ‖v‖ • e := by
  constructor
  · intro h
    have hz : ‖v - ‖v‖ • e‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm e v, h,
        norm_smul, he, Real.norm_of_nonneg (norm_nonneg _)]
      ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))
  · intro h
    calc
      ⟪e, v⟫ = ⟪e, ‖v‖ • e⟫ := congrArg (fun x => ⟪e, x⟫) h
      _ = ‖v‖ := by rw [real_inner_smul_right, real_inner_self_eq_norm_sq, he]; ring

private theorem mean_speed [Nontrivial E] (p : List (ℝ × E)) (m : E)
    (hp : Causal p) (hm : weightedSum p id = m) :
    ‖m‖ ≤ weightedSum p (fun v => ‖v‖) ∧
      (‖m‖ = weightedSum p (fun v => ‖v‖) ↔
        ∀ z ∈ p, 0 < z.1 → z.2 = ‖z.2‖ • NormedSpace.normalize m) ∨ m = 0 := by
  by_cases hm0 : m = 0
  · exact Or.inr hm0
  · left
    let e := NormedSpace.normalize m
    have he : ‖e‖ = 1 := NormedSpace.norm_normalize hm0
    have hmean : weightedSum p (fun v => ⟪e, v⟫) = ‖m‖ := by
      rw [← inner_mean, hm]
      calc
        ⟪e, m⟫ = ⟪e, ‖m‖ • e⟫ := congrArg (fun x => ⟪e, x⟫)
          (NormedSpace.norm_smul_normalize m).symm
        _ = ‖m‖ := by rw [real_inner_smul_right, real_inner_self_eq_norm_sq, he]; ring
    have h := sum_le_eq p (fun v => ⟪e, v⟫) (fun v => ‖v‖)
      (fun z hz => ⟨(hp.1 z hz).1, by simpa [he] using real_inner_le_norm e z.2⟩)
    rw [hmean] at h
    exact ⟨h.1, h.2.trans ⟨fun H z hz hw => (projection_eq he).mp (H z hz hw),
      fun H z hz hw => (projection_eq he).mpr (H z hz hw)⟩⟩

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
private theorem sum_const (p : List (ℝ × E)) (c : ℝ) :
    weightedSum p (fun _ => c) = c * (p.map Prod.fst).sum := by
  simpa using sum_affine p (fun _ => 0) (fun _ => 0) c 0 0

private theorem moment_bounds [Nontrivial E] (p : List (ℝ × E)) (m : E) (s : ℝ)
    (hp : Causal p) (hm : weightedSum p id = m)
    (hs : weightedSum p (fun v => ‖v‖ ^ 2) = s) : ‖m‖ ^ 2 ≤ s ∧ s ≤ 1 := by
  have hn := (sum_le_eq p (fun _ => 0) (fun v => ‖v‖)
    (fun z hz => ⟨(hp.1 z hz).1, norm_nonneg _⟩)).1
  rw [sum_const, zero_mul] at hn
  have hmean : ‖m‖ ≤ weightedSum p (fun v => ‖v‖) := by
    rcases mean_speed p m hp hm with h | h
    · exact h.1
    · simpa [h] using hn
  have hsq := (square_mean p hp (fun v => ‖v‖)).1
  rw [hs] at hsq
  refine ⟨(pow_le_pow_left₀ (norm_nonneg _) hmean 2).trans hsq, ?_⟩
  have h := (sum_le_eq p (fun v => ‖v‖ ^ 2) (fun _ => 1) (fun z hz =>
    ⟨(hp.1 z hz).1, by simpa using pow_le_pow_left₀ (norm_nonneg z.2) (hp.1 z hz).2 2⟩)).1
  rwa [hs, sum_const, hp.2, one_mul] at h

omit [InnerProductSpace ℝ E] in
private theorem upper_bound (p : List (ℝ × E)) (s : ℝ) (hp : Causal p)
    (hs : weightedSum p (fun v => ‖v‖ ^ 2) = s) (hs1 : s ≤ 1) :
    properTime p ≤ Real.sqrt (1 - s) ∧
      (properTime p = Real.sqrt (1 - s) ↔ ∀ z ∈ p, 0 < z.1 → ‖z.2‖ ^ 2 = s) := by
  have hsq : weightedSum p (fun v => clock ‖v‖ ^ 2) = 1 - s := by
    have h := sum_le_eq p (fun v => clock ‖v‖ ^ 2) (fun v => 1 - ‖v‖ ^ 2)
      (fun z hz => ⟨(hp.1 z hz).1, (clock_sq (norm_nonneg _) (hp.1 z hz).2).le⟩)
    rw [h.2.mpr (fun z hz _ => clock_sq (norm_nonneg _) (hp.1 z hz).2)]
    convert
      sum_affine p (fun v => ‖v‖ ^ 2) (fun _ => 0) 1 (-1) 0 using 1 <;> simp [hp.2, hs, sub_eq_add_neg]
  have h := square_mean p hp (fun v => clock ‖v‖)
  rw [hsq] at h
  change properTime p ^ 2 ≤ 1 - s ∧
    (properTime p ^ 2 = 1 - s ↔ ∀ z ∈ p, 0 < z.1 → clock ‖z.2‖ = properTime p) at h
  have hn := (sum_le_eq p (fun _ => 0) (fun v => clock ‖v‖)
    (fun z hz => ⟨(hp.1 z hz).1, Real.sqrt_nonneg _⟩)).1
  rw [sum_const, zero_mul] at hn
  change 0 ≤ properTime p at hn
  have hroot := Real.sq_sqrt (sub_nonneg.mpr hs1)
  have hroot0 := Real.sqrt_nonneg (1 - s)
  refine ⟨by nlinarith [h.1], ?_⟩
  constructor
  · intro he z hz hw
    have H := h.2.mp (by rw [he, hroot]) z hz hw
    have hc := clock_sq (norm_nonneg z.2) (hp.1 z hz).2
    rw [H, he, hroot] at hc
    linarith
  · intro he
    have congr_positive (l : List (ℝ × E))
        (hw : ∀ z ∈ l, 0 ≤ z.1)
        (heq : ∀ z ∈ l, 0 < z.1 → clock ‖z.2‖ = Real.sqrt (1 - s)) :
        weightedSum l (fun v => clock ‖v‖) = weightedSum l (fun _ => Real.sqrt (1 - s)) := by
      induction l with
      | nil => rfl
      | cons z l ih =>
        rw [sum_cons, sum_cons, ih (fun y hy => hw y (List.mem_cons_of_mem _ hy))
          (fun y hy => heq y (List.mem_cons_of_mem _ hy))]
        by_cases hz : 0 < z.1
        · rw [heq z List.mem_cons_self hz]
        · have hz0 : z.1 = 0 := by linarith [hw z List.mem_cons_self]
          simp [hz0]
    unfold properTime
    rw [congr_positive p (fun z hz => (hp.1 z hz).1)
      (fun z hz hw => by simp [clock, he z hz hw]), sum_const, hp.2, mul_one]

omit [InnerProductSpace ℝ E] in
private theorem lower_chord (p : List (ℝ × E)) (s : ℝ) (hp : Causal p)
    (hs : weightedSum p (fun v => ‖v‖ ^ 2) = s) :
    1 - s ≤ properTime p ∧
      (properTime p = 1 - s ↔ ∀ z ∈ p, 0 < z.1 → ‖z.2‖ = 0 ∨ ‖z.2‖ = 1) := by
  have h := sum_le_eq p (fun v => 1 - ‖v‖ ^ 2) (fun v => clock ‖v‖)
    (fun z hz => ⟨(hp.1 z hz).1, (clock_chord (norm_nonneg _) (hp.1 z hz).2).1⟩)
  have hsum : weightedSum p (fun v => 1 - ‖v‖ ^ 2) = 1 - s := by
    convert sum_affine p (fun v => ‖v‖ ^ 2) (fun _ => 0) 1 (-1) 0 using 1 <;>
      simp [hp.2, hs, sub_eq_add_neg]
  rw [hsum] at h
  exact ⟨h.1, eq_comm.trans (h.2.trans
    ⟨fun H z hz hw => (clock_chord (norm_nonneg _) (hp.1 z hz).2).2.mp (H z hz hw),
     fun H z hz hw => (clock_chord (norm_nonneg _) (hp.1 z hz).2).2.mpr (H z hz hw)⟩)⟩

private theorem tangent_parameters {a s : ℝ}
    (ha : 0 ≤ a) (hvar : a ^ 2 ≤ s) (hs : s < a) :
    let u := (a - s) / (1 - a)
    a < 1 ∧ 0 < u ∧ u ≤ a ∧ s = a - u * (1 - a) := by
  dsimp only
  have ha' : a < 1 := by nlinarith
  have hb : 0 < 1 - a := by linarith
  refine ⟨ha', div_pos (sub_pos.mpr hs) hb, (div_le_iff₀ hb).2 (by nlinarith), ?_⟩
  rw [div_mul_cancel₀ _ hb.ne']
  ring

private theorem lower_tangent_value {a s u : ℝ} (ha : a < 1) (hu : 0 ≤ u) (hu' : u < 1)
    (hs : s = a - u * (1 - a)) (hbranch : s < a) :
    lower a s = (1 - a) * (clock u / (1 - u)) := by
  have hb : 0 < 1 - u := by linarith
  have hden : 1 - 2 * a + s = (1 - a) * (1 - u) := by rw [hs]; ring
  have hnum : 1 - s = (1 - a) * (1 + u) := by rw [hs]; ring
  have hc := clock_sq hu hu'.le
  have he : (1 - s) / (1 - 2 * a + s) = (clock u / (1 - u)) ^ 2 := by
    rw [hden, hnum, div_pow, hc]
    field_simp [ne_of_gt hb, ne_of_gt (sub_pos.mpr ha)]
    ring
  rw [lower, ite_eq_right (not_le.mpr hbranch), he,
    Real.sqrt_sq (show 0 ≤ clock u / (1 - u) from div_nonneg (Real.sqrt_nonneg _) hb.le)]

private theorem lower_tangent [Nontrivial E] (p : List (ℝ × E)) (m : E) (s : ℝ)
    (hp : Causal p) (hm : weightedSum p id = m)
    (hs : weightedSum p (fun v => ‖v‖ ^ 2) = s)
    (hv : ‖m‖ ^ 2 ≤ s) (hb : s < ‖m‖) :
    let u := (‖m‖ - s) / (1 - ‖m‖)
    lower ‖m‖ s ≤ properTime p ∧
      (properTime p = lower ‖m‖ s ↔
        ∀ z ∈ p, 0 < z.1 →
          (‖z.2‖ = u ∨ ‖z.2‖ = 1) ∧ z.2 = ‖z.2‖ • NormedSpace.normalize m) := by
  dsimp only
  let a := ‖m‖
  let u := (a - s) / (1 - a)
  let d := 1 - u ^ 2
  let k := 1 / ((1 - u) * clock u)
  let f : E → ℝ := fun v => k * ((1 - ‖v‖) * (d + ‖v‖ - u))
  obtain ⟨ha, hu, hua, hrel⟩ := tangent_parameters (norm_nonneg m) hv hb
  have hu' : u < 1 := lt_of_le_of_lt hua ha
  have hc : 0 < clock u := Real.sqrt_pos.2 (by nlinarith [mul_pos hu (sub_pos.mpr hu')])
  have hk : 0 < k := one_div_pos.mpr (mul_pos (sub_pos.mpr hu') hc)
  have hcoef : 0 < k * (1 - d + u) := by
    apply mul_pos hk
    dsimp [d]
    nlinarith
  rcases mean_speed p m hp hm with hmean | hm0
  · have hpoint z (hz : z ∈ p) := clock_tangent hu hu' (norm_nonneg z.2) (hp.1 z hz).2
    have H := sum_le_eq p f (fun v => clock ‖v‖)
      (fun z hz => ⟨(hp.1 z hz).1, (hpoint z hz).1⟩)
    have hsum : weightedSum p f =
        lower a s + k * (1 - d + u) * (weightedSum p (fun v => ‖v‖) - a) := by
      have hf : f = fun v => k * (d - u) + (k * (1 - d + u)) * ‖v‖ + (-k) * ‖v‖ ^ 2 := by
        funext v
        dsimp [f]
        ring
      rw [hf, sum_affine, hp.2, hs, lower_tangent_value ha hu.le hu' hrel hb]
      have hcancel : k * d = clock u / (1 - u) := by
        dsimp [k, d]
        rw [← clock_sq hu.le hu'.le]
        field_simp [hc.ne', (sub_pos.mpr hu').ne']
        rfl
      rw [← hcancel, hrel]
      ring
    rw [hsum] at H
    have hgap : 0 ≤ k * (1 - d + u) * (weightedSum p (fun v => ‖v‖) - a) :=
      mul_nonneg hcoef.le (sub_nonneg.mpr hmean.1)
    have Hle : lower a s + _ ≤ properTime p := H.1
    refine ⟨by change lower a s ≤ properTime p; linarith, ?_⟩
    constructor
    · intro he
      have hzero : weightedSum p (fun v => ‖v‖) = a := by
        by_contra Hne
        have hpos := mul_pos hcoef (sub_pos.mpr (lt_of_le_of_ne hmean.1 (Ne.symm Hne)))
        linarith
      have hsame : lower a s + k * (1 - d + u) * (weightedSum p (fun v => ‖v‖) - a) =
          properTime p := by rw [hzero, sub_self, mul_zero, add_zero, he]
      intro z hz hw
      exact ⟨(hpoint z hz).2.mp (H.2.mp hsame z hz hw), hmean.2.mp hzero.symm z hz hw⟩
    · intro he
      have hsame := H.2.mpr (fun z hz hw => (hpoint z hz).2.mpr (he z hz hw).1)
      have hzero := hmean.2.mpr (fun z hz hw => (he z hz hw).2)
      change a = _ at hzero
      rw [← hzero, sub_self, mul_zero, add_zero] at hsame
      exact hsame.symm
  · simp [hm0] at hv hb
    linarith

private theorem lift_signed (e : E) (he : ‖e‖ = 1) (l : List (ℝ × ℝ)) :
    let p := l.map (fun z => (z.1, z.2 • e))
    (l.map Prod.fst).sum = (p.map Prod.fst).sum ∧
    weightedSum p id = weightedSum l id • e ∧
    weightedSum p (fun v => ‖v‖ ^ 2) = weightedSum l (fun r => r ^ 2) ∧
    properTime p = weightedSum l clock := by
  dsimp only
  induction l with
  | nil => simp [weightedSum, properTime]
  | cons z l ih =>
    rcases ih with ⟨hw, hm, hs, ht⟩
    simp only [List.map_cons, List.sum_cons, sum_cons, properTime] at *
    rw [← hw, hm, hs, ht]
    simp [smul_smul, add_smul, norm_smul, he, Real.norm_eq_abs, sq_abs, clock]

private theorem upper_witness {a s : ℝ} (ha : 0 ≤ a) (hv : a ^ 2 ≤ s) (hs : s ≤ 1) :
    ∃ l : List (ℝ × ℝ), l.length ≤ 2 ∧ Causal l ∧
      weightedSum l id = a ∧ weightedSum l (fun r => r ^ 2) = s ∧
      weightedSum l clock = Real.sqrt (1 - s) := by
  have hs0 : 0 ≤ s := (sq_nonneg _).trans hv
  let r := Real.sqrt s
  have hr2 : r ^ 2 = s := Real.sq_sqrt hs0
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr1 : r ≤ 1 := by nlinarith
  have har : a ≤ r := by nlinarith
  by_cases hr0 : r = 0
  · have ha0 : a = 0 := by linarith
    have hs0 : s = 0 := by simpa [hr0] using hr2.symm
    exact ⟨[(1, 0)], by decide, by norm_num [Causal], by simp [weightedSum, ha0],
      by simp [weightedSum, hs0], by simp [weightedSum, clock, hs0]⟩
  let w := (1 + a / r) / 2
  have hw : 0 ≤ w := by dsimp [w]; linarith [div_nonneg ha hr]
  have hw1 : w ≤ 1 := by
    dsimp [w]
    linarith [(div_le_iff₀ (lt_of_le_of_ne hr (Ne.symm hr0))).2 (by simpa using har : a ≤ 1 * r)]
  refine ⟨[(w, r), (1 - w, -r)], by simp, ?_, ?_, ?_, ?_⟩
  · simp [Causal, Real.norm_eq_abs, abs_of_nonneg hr, hr1, hw, sub_nonneg.mpr hw1]
  · simp [weightedSum, w]
    field_simp [hr0]
    ring
  · simp [weightedSum, hr2]
    ring
  · simp [weightedSum, clock, hr2]
    ring

private theorem lower_witness {a s : ℝ} (ha : 0 ≤ a) (hv : a ^ 2 ≤ s) (hs : s ≤ 1) :
    ∃ l : List (ℝ × ℝ), l.length ≤ 3 ∧ Causal l ∧
      weightedSum l id = a ∧ weightedSum l (fun r => r ^ 2) = s ∧ weightedSum l clock = lower a s := by
  by_cases hbranch : a ≤ s
  · let x := (s + a) / 2
    let y := (s - a) / 2
    refine ⟨[(1 - s, 0), (x, 1), (y, -1)], by simp, ?_, ?_, ?_, ?_⟩
    · have hx : 0 ≤ x := by dsimp [x]; linarith
      have hy : 0 ≤ y := by dsimp [y]; linarith
      norm_num [Causal, sub_nonneg.mpr hs, hx, hy]
      dsimp [x, y]
      ring
    · norm_num [weightedSum, x, y]
      ring
    · norm_num [weightedSum, x, y]
      ring
    · norm_num [weightedSum, clock, lower, hbranch]
  · have hb := lt_of_not_ge hbranch
    let u := (a - s) / (1 - a)
    obtain ⟨ha', hu, hua, hrel⟩ := tangent_parameters ha hv hb
    have hrel' : s = a - u * (1 - a) := hrel
    have hu' : u < 1 := hua.trans_lt ha'
    have hd : 0 < 1 - u := sub_pos.mpr hu'
    let w := (1 - a) / (1 - u)
    have hw : 0 ≤ w := div_nonneg (sub_nonneg.mpr ha'.le) hd.le
    have hw1 : w ≤ 1 := (div_le_iff₀ hd).2 (by linarith)
    have hwprod : w * (1 - u) = 1 - a := div_mul_cancel₀ _ hd.ne'
    refine ⟨[(w, u), (1 - w, 1)], by norm_num, ?_, ?_, ?_, ?_⟩
    · have hnorm : |u| ≤ 1 := by rw [abs_of_nonneg (show 0 ≤ u from hu.le)]; exact hu'.le
      simp [Causal, hnorm, hw, sub_nonneg.mpr hw1]
    · simp [weightedSum]
      linarith
    · simp [weightedSum]
      nlinarith [congrArg (fun x : ℝ => x * (1 + u)) hwprod]
    · rw [lower_tangent_value ha' hu.le hu' hrel' hb]
      simp [weightedSum, show clock 1 = 0 by norm_num [clock], w]
      ring

private theorem mix_sum (l q : List (ℝ × ℝ)) (t : ℝ) (f : ℝ → ℝ) :
    weightedSum (l.map (fun z => ((1 - t) * z.1, z.2)) ++
      q.map (fun z => (t * z.1, z.2))) f =
        (1 - t) * weightedSum l f + t * weightedSum q f := by
  have hscale (p : List (ℝ × ℝ)) (c : ℝ) :
      weightedSum (p.map (fun z => (c * z.1, z.2))) f = c * weightedSum p f := by
    induction p with
    | nil => simp [weightedSum]
    | cons z p ih =>
      simp only [List.map_cons, sum_cons, smul_eq_mul, ih]
      ring
  unfold weightedSum at *
  rw [List.map_append, List.sum_append, hscale, hscale]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
private theorem mass (p : List (ℝ × E)) :
    weightedSum p (fun _ => (1 : ℝ)) = (p.map Prod.fst).sum := by
  rw [sum_const, one_mul]

private theorem signed_witness {a s h : ℝ} (ha : 0 ≤ a) (hv : a ^ 2 ≤ s) (hs : s ≤ 1)
    (hl : lower a s ≤ h) (hh : h ≤ Real.sqrt (1 - s)) :
    ∃ l : List (ℝ × ℝ), l.length ≤ 5 ∧ Causal l ∧
      weightedSum l id = a ∧ weightedSum l (fun r => r ^ 2) = s ∧ weightedSum l clock = h := by
  obtain ⟨l, hl3, hcl, hml, hsl, htl⟩ := lower_witness ha hv hs
  obtain ⟨q, hq2, hcq, hmq, hsq, htq⟩ := upper_witness ha hv hs
  by_cases he : lower a s = Real.sqrt (1 - s)
  · exact ⟨l, hl3.trans (by decide), hcl, hml, hsl, htl.trans (by linarith)⟩
  let t := (h - lower a s) / (Real.sqrt (1 - s) - lower a s)
  have hd := sub_pos.mpr (lt_of_le_of_ne (hl.trans hh) he)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hl) hd.le
  have ht1 : t ≤ 1 := (div_le_iff₀ hd).2 (by linarith)
  have htprod : t * (Real.sqrt (1 - s) - lower a s) = h - lower a s :=
    div_mul_cancel₀ _ hd.ne'
  refine ⟨l.map (fun z => ((1 - t) * z.1, z.2)) ++ q.map (fun z => (t * z.1, z.2)),
    ?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · simpa using Nat.add_le_add hl3 hq2
  · intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
      exact ⟨mul_nonneg (sub_nonneg.mpr ht1) (hcl.1 y hy).1, (hcl.1 y hy).2⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
      exact ⟨mul_nonneg ht (hcq.1 y hy).1, (hcq.1 y hy).2⟩
  · rw [← mass, mix_sum, mass, mass, hcl.2, hcq.2]
    ring
  · rw [mix_sum, hml, hmq]
    ring
  · rw [mix_sum, hsl, hsq]
    ring
  · rw [mix_sum, htl, htq]
    linarith

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
private theorem erase_zeros {F : Type*} [AddCommMonoid F] [Module ℝ F]
    (p : List (ℝ × E)) (hw : ∀ z ∈ p, 0 ≤ z.1) (f : E → F) :
    weightedSum (p.filter fun z => 0 < z.1) f = weightedSum p f := by
  induction p with
  | nil => rfl
  | cons z p ih =>
    have ht := ih (fun y hy => hw y (List.mem_cons_of_mem _ hy))
    by_cases h : 0 < z.1
    · simp [h, sum_cons, ht]
    · have hz : z.1 = 0 := by linarith [hw z List.mem_cons_self]
      simp [hz, sum_cons, ht]

private theorem collinear_witness (e : E) (he : ‖e‖ = 1) (l : List (ℝ × ℝ))
    (hl : Causal l) :
    ∃ p : List (ℝ × E), p.length ≤ l.length ∧ Causal p ∧
      (∀ z ∈ p, 0 < z.1 ∧ ∃ r : ℝ, z.2 = r • e) ∧
      weightedSum p id = weightedSum l id • e ∧
      weightedSum p (fun v => ‖v‖ ^ 2) = weightedSum l (fun r => r ^ 2) ∧
      properTime p = weightedSum l clock := by
  let q := l.map (fun z => (z.1, z.2 • e))
  let p := q.filter fun z => 0 < z.1
  obtain ⟨hw, hm, hs, ht⟩ := lift_signed e he l
  have hq z (hz : z ∈ q) : 0 ≤ z.1 ∧ ‖z.2‖ ≤ 1 := by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
    simpa [norm_smul, he] using hl.1 y hy
  have hf z (hz : z ∈ p) : z ∈ q ∧ 0 < z.1 := by
    simpa [p] using List.mem_filter.mp hz
  have hweights : ∀ z ∈ q, 0 ≤ z.1 := fun z hz => (hq z hz).1
  refine ⟨p, (List.length_filter_le _ _).trans (by simp [q]),
    ⟨fun z hz => hq z (hf z hz).1, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [← mass, erase_zeros q hweights (fun _ => (1 : ℝ)), mass, ← hw, hl.2]
  · intro z hz
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp (hf z hz).1
    exact ⟨(hf _ hz).2, y.2, rfl⟩
  · exact (erase_zeros q hweights id).trans hm
  · exact (erase_zeros q hweights (fun v => ‖v‖ ^ 2)).trans hs
  · unfold properTime at *
    exact (erase_zeros q hweights (fun v => clock ‖v‖)).trans ht

private theorem feasible [Nontrivial E] (m : E) (s : ℝ) :
    (∃ p : List (ℝ × E), Causal p ∧ weightedSum p id = m ∧
        weightedSum p (fun v => ‖v‖ ^ 2) = s) ↔
      ‖m‖ ^ 2 ≤ s ∧ s ≤ 1 := by
  constructor
  · rintro ⟨p, hp, hm, hs⟩
    exact moment_bounds p m s hp hm hs
  · rintro ⟨hv, hs⟩
    obtain ⟨e, he, hem⟩ := direction m
    obtain ⟨l, _, hcl, hml, hsl, _⟩ := upper_witness (norm_nonneg m) hv hs
    obtain ⟨p, _, hp, _, hmp, hsp, _⟩ := collinear_witness e he l hcl
    exact ⟨p, hp, hmp.trans (by rw [hml, hem]), hsp.trans hsl⟩

private theorem endpoints [Nontrivial E] (p : List (ℝ × E)) (m : E) (s : ℝ)
    (hp : Causal p) (hm : weightedSum p id = m)
    (hs : weightedSum p (fun v => ‖v‖ ^ 2) = s) :
    lower ‖m‖ s ≤ properTime p ∧ properTime p ≤ Real.sqrt (1 - s) ∧
      (properTime p = Real.sqrt (1 - s) ↔ ∀ z ∈ p, 0 < z.1 → ‖z.2‖ ^ 2 = s) ∧
      (properTime p = lower ‖m‖ s ↔ ∀ z ∈ p, 0 < z.1 →
        if ‖m‖ ≤ s then ‖z.2‖ = 0 ∨ ‖z.2‖ = 1 else
          (‖z.2‖ = (‖m‖ - s) / (1 - ‖m‖) ∨ ‖z.2‖ = 1) ∧
          z.2 = ‖z.2‖ • NormedSpace.normalize m) := by
  obtain ⟨hv, hs1⟩ := (feasible m s).mp ⟨p, hp, hm, hs⟩
  obtain ⟨hU, heU⟩ := upper_bound p s hp hs hs1
  by_cases hb : ‖m‖ ≤ s
  · obtain ⟨hL, heL⟩ := lower_chord p s hp hs
    exact ⟨by simpa [lower, hb] using hL, hU, heU, by simpa [lower, hb] using heL⟩
  · obtain ⟨hL, heL⟩ := lower_tangent p m s hp hm hs hv (lt_of_not_ge hb)
    exact ⟨hL, hU, heU, by simpa [hb] using heL⟩

private theorem attainable [Nontrivial E] (m : E) (s h : ℝ) :
    (‖m‖ ^ 2 ≤ s ∧ s ≤ 1 ∧ lower ‖m‖ s ≤ h ∧ h ≤ Real.sqrt (1 - s)) ↔
      ∃ e : E, ‖e‖ = 1 ∧ ∃ p : List (ℝ × E), p.length ≤ 5 ∧ Causal p ∧
        (∀ z ∈ p, 0 < z.1 ∧ ∃ r : ℝ, z.2 = r • e) ∧
        weightedSum p id = m ∧ weightedSum p (fun v => ‖v‖ ^ 2) = s ∧ properTime p = h := by
  constructor
  · rintro ⟨hv, hs, hl, hu⟩
    obtain ⟨e, he, hem⟩ := direction m
    obtain ⟨l, hl5, hcl, hml, hsl, htl⟩ := signed_witness (norm_nonneg m) hv hs hl hu
    obtain ⟨p, hp5, hp, hpos, hmp, hsp, htp⟩ := collinear_witness e he l hcl
    exact ⟨e, he, p, hp5.trans hl5, hp, hpos, hmp.trans (by rw [hml, hem]),
      hsp.trans hsl, htp.trans htl⟩
  · rintro ⟨e, _, p, _, hp, _, hm, hs, rfl⟩
    obtain ⟨hv, hs1⟩ := (feasible m s).mp ⟨p, hp, hm, hs⟩
    obtain ⟨hl, hu, _, _⟩ := endpoints p m s hp hm hs
    exact ⟨hv, hs1, hl, hu⟩

/-- The exact proper-time range at a fixed mean velocity and second speed moment,
with endpoint equality for every causal path and collinear witnesses of at most five legs. -/
theorem properTime_moments [Nontrivial E] (m : E) (s : ℝ) :
    (∀ h : ℝ, (‖m‖ ^ 2 ≤ s ∧ s ≤ 1 ∧ lower ‖m‖ s ≤ h ∧ h ≤ Real.sqrt (1 - s)) ↔
      ∃ e : E, ‖e‖ = 1 ∧ ∃ p : List (ℝ × E), p.length ≤ 5 ∧ Causal p ∧
        (∀ z ∈ p, 0 < z.1 ∧ ∃ r : ℝ, z.2 = r • e) ∧
        weightedSum p id = m ∧ weightedSum p (fun v => ‖v‖ ^ 2) = s ∧ properTime p = h) ∧
    ((∃ p : List (ℝ × E), Causal p ∧ weightedSum p id = m ∧
        weightedSum p (fun v => ‖v‖ ^ 2) = s) ↔ ‖m‖ ^ 2 ≤ s ∧ s ≤ 1) ∧
    (‖m‖ ^ 2 ≤ s → s ≤ 1 → lower ‖m‖ s ≤ Real.sqrt (1 - s)) ∧
    ∀ p : List (ℝ × E), Causal p → weightedSum p id = m →
      weightedSum p (fun v => ‖v‖ ^ 2) = s →
      lower ‖m‖ s ≤ properTime p ∧ properTime p ≤ Real.sqrt (1 - s) ∧
      (properTime p = Real.sqrt (1 - s) ↔ ∀ z ∈ p, 0 < z.1 → ‖z.2‖ ^ 2 = s) ∧
      (properTime p = lower ‖m‖ s ↔ ∀ z ∈ p, 0 < z.1 →
        if ‖m‖ ≤ s then ‖z.2‖ = 0 ∨ ‖z.2‖ = 1 else
          (‖z.2‖ = (‖m‖ - s) / (1 - ‖m‖) ∨ ‖z.2‖ = 1) ∧
          z.2 = ‖z.2‖ • NormedSpace.normalize m) := by
  refine ⟨attainable m s, feasible m s, ?_, fun p hp hm hs => endpoints p m s hp hm hs⟩
  intro hv hs
  obtain ⟨e, he, hem⟩ := direction m
  obtain ⟨l, _, hcl, hml, hsl, htl⟩ := lower_witness (norm_nonneg m) hv hs
  obtain ⟨p, _, hp, _, hmp, hsp, htp⟩ := collinear_witness e he l hcl
  have hupper := (endpoints p m s hp (hmp.trans (by rw [hml, hem])) (hsp.trans hsl)).2.1
  rwa [htp, htl] at hupper

end
end D5.S3.Geometry.Lorentz.WorldlineProperTimeMoments
