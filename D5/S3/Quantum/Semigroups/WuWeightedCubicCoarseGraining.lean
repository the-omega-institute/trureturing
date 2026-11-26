import OmegaBuild.Commands
import D5.S3.Quantum.Semigroups.WuCubicConditionalTensorization
import D5.S3.Quantum.Semigroups.WuCubicMatchedOccupation
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp coarsening of the weighted cubic edge comparison

The classical coefficient is determined by the minimum of the rescaled Hessian.
The stronger fine-scale coefficient fails under a merge of two spectator labels
of a single physical three-mode lowering jump.
-/

compile_only_with_mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter Set Matrix
open scoped BigOperators ComplexOrder MatrixOrder Topology

namespace D5.S3.Quantum.Semigroups.WuWeightedCubicCoarseGraining

open WuCubicMatchedOccupation (hellingerCoefficient cubicKernel finite_probability_comparison)
open WuCubicConditionalTensorization (trace_diagonal_overlap)

-- The pointwise deficit in WuCubicMatchedOccupation is private.
private def youngDeficit (p P Q : ℝ) : ℝ :=
  p * P + (1 - p) * Q - P ^ p * Q ^ (1 - p)

def generator (u v c t : ℝ) : ℝ :=
  u * youngDeficit (1 / 3) t 1 + v * youngDeficit (2 / 3) t 1 -
    c * youngDeficit (1 / 2) t 1

def threshold (u v : ℝ) : ℝ := 16 * Real.sqrt (u * v) / 9

private def youngSlope (p t : ℝ) : ℝ := p - p * t ^ (p - 1)

private theorem hasDerivAt_youngDeficit (p : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => youngDeficit p s 1) (youngSlope p t) t := by
  have h := ((hasDerivAt_id' t).const_mul p).add_const (1 - p)
  have hdiff := h.sub (Real.hasDerivAt_rpow_const (p := p) (Or.inl ht.ne'))
  change HasDerivAt (fun s => p * s + (1 - p) - s ^ p) (p * 1 - p * t ^ (p - 1)) t at hdiff
  simpa only [youngDeficit, youngSlope, Real.one_rpow, mul_one] using hdiff

private theorem hasDerivAt_youngSlope (p : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (youngSlope p) (p * (1 - p) * t ^ (p - 2)) t := by
  have h := (hasDerivAt_const t p).sub
    ((Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl ht.ne')).const_mul p)
  change HasDerivAt (youngSlope p) (0 - p * ((p - 1) * t ^ (p - 1 - 1))) t at h
  convert h using 1
  rw [show p - 1 - 1 = p - 2 by ring]
  ring

private def slope (u v c t : ℝ) : ℝ :=
  u * youngSlope (1 / 3) t + v * youngSlope (2 / 3) t - c * youngSlope (1 / 2) t

private theorem hasDerivAt_generator (u v c : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (generator u v c) (slope u v c t) t :=
  (((hasDerivAt_youngDeficit (1 / 3) ht).const_mul u).add
    ((hasDerivAt_youngDeficit (2 / 3) ht).const_mul v)).sub
      ((hasDerivAt_youngDeficit (1 / 2) ht).const_mul c)

private theorem hasDerivAt_deriv_generator (u v c : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (deriv (generator u v c))
      (t ^ (-3 / 2 : ℝ) *
        (2 / 9 * (u / t ^ (1 / 6 : ℝ) + v * t ^ (1 / 6 : ℝ)) - c / 4)) t := by
  have he : deriv (generator u v c) =ᶠ[𝓝 t] slope u v c := by
    filter_upwards [Ioi_mem_nhds ht] with x hx
    exact (hasDerivAt_generator u v c hx).deriv
  have h : HasDerivAt (slope u v c)
      (u * ((1 / 3 : ℝ) * (1 - 1 / 3) * t ^ (1 / 3 - 2 : ℝ)) +
        v * ((2 / 3 : ℝ) * (1 - 2 / 3) * t ^ (2 / 3 - 2 : ℝ)) -
        c * ((1 / 2 : ℝ) * (1 - 1 / 2) * t ^ (1 / 2 - 2 : ℝ))) t :=
    (((hasDerivAt_youngSlope (1 / 3) ht).const_mul u).add
      ((hasDerivAt_youngSlope (2 / 3) ht).const_mul v)).sub
        ((hasDerivAt_youngSlope (1 / 2) ht).const_mul c)
  convert h.congr_of_eventuallyEq he using 1
  rw [show (1 / 3 - 2 : ℝ) = -3 / 2 + -(1 / 6) by norm_num,
    show (2 / 3 - 2 : ℝ) = -3 / 2 + 1 / 6 by norm_num,
    show (1 / 2 - 2 : ℝ) = -3 / 2 by norm_num,
    Real.rpow_add ht (-3 / 2) (-(1 / 6)), Real.rpow_add ht (-3 / 2) (1 / 6),
    Real.rpow_neg ht.le (1 / 6)]
  ring

theorem deriv2_generator (u v c : ℝ) {t : ℝ} (ht : 0 < t) :
    deriv (deriv (generator u v c)) t =
      t ^ (-3 / 2 : ℝ) *
        (2 / 9 * (u / t ^ (1 / 6 : ℝ) + v * t ^ (1 / 6 : ℝ)) - c / 4) :=
  (hasDerivAt_deriv_generator u v c ht).deriv

private theorem rootWeight_gap {u v z : ℝ} (hu : 0 < u) (hv : 0 < v) (hz : 0 < z) :
    (u / z + v * z - 2 * Real.sqrt (u * v)) * z =
      (Real.sqrt u - Real.sqrt v * z) ^ 2 := by
  rw [Real.sqrt_mul hu.le]
  calc
    _ = u + v * z ^ 2 - 2 * Real.sqrt u * Real.sqrt v * z := by
      rw [sub_mul, add_mul, div_mul_cancel₀ _ hz.ne']
      ring
    _ = (Real.sqrt u) ^ 2 + (Real.sqrt v) ^ 2 * z ^ 2 -
        2 * Real.sqrt u * Real.sqrt v * z := by
      rw [Real.sq_sqrt hu.le, Real.sq_sqrt hv.le]
    _ = _ := by ring

/-- The rescaled curvature term attains its least value at `(u / v)^3`. -/
theorem rootWeight_minimum {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (∀ t : ℝ, 0 < t →
      2 * Real.sqrt (u * v) ≤ u / t ^ (1 / 6 : ℝ) + v * t ^ (1 / 6 : ℝ)) ∧
    u / ((u / v) ^ (3 : ℕ)) ^ (1 / 6 : ℝ) + v * ((u / v) ^ (3 : ℕ)) ^ (1 / 6 : ℝ) =
      2 * Real.sqrt (u * v) := by
  constructor
  · intro t ht
    have hz := Real.rpow_pos_of_pos ht (1 / 6 : ℝ)
    apply sub_nonneg.mp
    apply (mul_nonneg_iff_of_pos_right hz).mp
    rw [rootWeight_gap hu hv hz]
    exact sq_nonneg _
  · have hd := div_pos hu hv
    have hz : 0 < ((u / v) ^ (3 : ℕ)) ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos (pow_pos hd _) _
    have hroot : ((u / v) ^ (3 : ℕ)) ^ (1 / 6 : ℝ) = Real.sqrt u / Real.sqrt v := by
      rw [← Real.rpow_natCast_mul hd.le, show ((3 : ℕ) : ℝ) * (1 / 6) = 1 / 2 by norm_num,
        ← Real.sqrt_eq_rpow, Real.sqrt_div hu.le]
    apply sub_eq_zero.mp
    apply mul_right_cancel₀ hz.ne'
    rw [zero_mul, rootWeight_gap hu hv hz, hroot]
    have hcancel : Real.sqrt v * (Real.sqrt u / Real.sqrt v) = Real.sqrt u := by
      rw [mul_comm, div_mul_cancel₀ _ (Real.sqrt_pos.2 hv).ne']
    rw [hcancel, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0)]

theorem convexOn_generator_iff {u v c : ℝ} (hu : 0 < u) (hv : 0 < v) :
    ConvexOn ℝ (Ioi 0) (generator u v c) ↔ c ≤ threshold u v := by
  have hd : ∀ t ∈ Ioi (0 : ℝ), DifferentiableAt ℝ (generator u v c) t :=
    fun _ ht => (hasDerivAt_generator u v c ht).differentiableAt
  obtain ⟨hmin, heq⟩ := rootWeight_minimum hu hv
  constructor
  · intro h
    let t := (u / v) ^ (3 : ℕ)
    have ht : 0 < t := pow_pos (div_pos hu hv) _
    have hn : 0 ≤ deriv (deriv (generator u v c)) t := by
      rw [← derivWithin_of_mem_nhds (Ioi_mem_nhds ht)]
      exact (h.monotoneOn_deriv hd).derivWithin_nonneg
    rw [deriv2_generator u v c ht] at hn
    dsimp only [t] at hn
    rw [heq] at hn
    have hb := (mul_nonneg_iff_of_pos_left (Real.rpow_pos_of_pos ht _)).mp hn
    unfold threshold
    linarith
  · intro hc
    refine convexOn_of_deriv2_nonneg' (convex_Ioi 0)
      (fun t ht => (hd t ht).differentiableWithinAt)
      (fun t ht => (hasDerivAt_deriv_generator u v c ht).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    change 0 ≤ deriv (deriv (generator u v c)) t
    rw [deriv2_generator u v c ht]
    refine mul_nonneg (Real.rpow_nonneg ht.le _) ?_
    unfold threshold at hc
    linarith [hmin t ht]

/-- Push forward masses through a finite stochastic channel, indexed by input then output. -/
def aggregate {X Y : Type*} [Fintype X] (K : X → Y → ℝ) (P : X → ℝ) (y : Y) : ℝ :=
  ∑ x, P x * K x y

/-- The weighted cubic remainder in perspective form. A vacant output contributes zero. -/
def remainder {X : Type*} [Fintype X] (u v c : ℝ) (P Q : X → ℝ) : ℝ :=
  ∑ x, Q x * generator u v c (P x / Q x)

theorem remainder_aggregate_le {X Y : Type*} [Fintype X] [Fintype Y]
    {u v c : ℝ} (hu : 0 < u) (hv : 0 < v) (hc : c ≤ threshold u v)
    (K : X → Y → ℝ) (hK : ∀ x y, 0 ≤ K x y) (hKsum : ∀ x, ∑ y, K x y = 1)
    (P Q : X → ℝ) (hP : ∀ x, 0 < P x) (hQ : ∀ x, 0 < Q x) :
    remainder u v c (aggregate K P) (aggregate K Q) ≤ remainder u v c P Q := by
  have hconv := (convexOn_generator_iff hu hv).mpr hc
  have hcolumn (y : Y) :
      aggregate K Q y * generator u v c (aggregate K P y / aggregate K Q y) ≤
        ∑ x, (Q x * K x y) * generator u v c (P x / Q x) := by
    have hnonneg (x : X) : 0 ≤ Q x * K x y := mul_nonneg (hQ x).le (hK x y)
    have hZ : 0 ≤ aggregate K Q y := Finset.sum_nonneg (fun x _ => hnonneg x)
    rcases hZ.eq_or_lt with hz | hz
    · have hzero : ∀ x ∈ (Finset.univ : Finset X), Q x * K x y = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hnonneg x)).mp hz.symm
      simp only [← hz, zero_mul]
      exact le_of_eq (Finset.sum_eq_zero fun x hx => by rw [hzero x hx, zero_mul]).symm
    let w (x : X) := Q x * K x y / aggregate K Q y
    have hwSum : (∑ x, w x) = 1 := by
      simp only [w, ← Finset.sum_div]
      exact div_self hz.ne'
    have hMean : (∑ x, w x • (P x / Q x)) = aggregate K P y / aggregate K Q y := by
      change _ = (∑ x, P x * K x y) / aggregate K Q y
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      simp only [w, smul_eq_mul]
      field_simp [(hQ x).ne', hz.ne']
    have hj := hconv.map_sum_le (t := Finset.univ) (w := w) (p := fun x => P x / Q x)
      (fun x _ => div_nonneg (hnonneg x) hz.le) hwSum
      (fun x _ => div_pos (hP x) (hQ x))
    rw [hMean] at hj
    calc
      _ ≤ aggregate K Q y * (∑ x, w x • generator u v c (P x / Q x)) :=
        mul_le_mul_of_nonneg_left hj hz.le
      _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        simp only [w, smul_eq_mul]
        field_simp [hz.ne']
  unfold remainder
  calc
    _ ≤ ∑ y, ∑ x, (Q x * K x y) * generator u v c (P x / Q x) :=
      Finset.sum_le_sum (fun y _ => hcolumn y)
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      calc
        _ = (Q x * generator u v c (P x / Q x)) * ∑ y, K x y := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun y _ => by ring)
        _ = _ := by rw [hKsum, mul_one]

private theorem youngDeficit_perspective (p : ℝ) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q) :
    Q * youngDeficit p (P / Q) 1 = youngDeficit p P Q := by
  have hpow : 0 < Q ^ p := Real.rpow_pos_of_pos hQ _
  simp only [youngDeficit, Real.one_rpow, mul_one, Real.div_rpow hP.le hQ.le,
    Real.rpow_sub hQ, Real.rpow_one]
  field_simp [hQ.ne', hpow.ne']

private theorem sum_youngDeficit {X : Type*} [Fintype X]
    (P Q : X → ℝ) (hP : ∑ x, P x = 1) (hQ : ∑ x, Q x = 1) (p : ℝ) :
    (∑ x, youngDeficit p (P x) (Q x)) = 1 - ∑ x, P x ^ p * Q x ^ (1 - p) := by
  simp only [youngDeficit, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, hP, hQ, mul_one]
  ring

/-- The perspective sum is the difference of the two sides of the public fine-scale comparison. -/
theorem remainder_eq_affinities {X : Type*} [Fintype X]
    (P Q : X → ℝ) (hP : ∀ x, 0 < P x) (hQ : ∀ x, 0 < Q x)
    (hPsum : ∑ x, P x = 1) (hQsum : ∑ x, Q x = 1) (u v c : ℝ) :
    remainder u v c P Q =
      u * (1 - ∑ x, P x ^ (1 / 3 : ℝ) * Q x ^ (2 / 3 : ℝ)) +
      v * (1 - ∑ x, P x ^ (2 / 3 : ℝ) * Q x ^ (1 / 3 : ℝ)) -
      c * (1 - ∑ x, Real.sqrt (P x * Q x)) := by
  have hterm (x : X) : Q x * generator u v c (P x / Q x) =
      u * youngDeficit (1 / 3) (P x) (Q x) + v * youngDeficit (2 / 3) (P x) (Q x) -
      c * youngDeficit (1 / 2) (P x) (Q x) := by
    calc
      _ = u * (Q x * youngDeficit (1 / 3) (P x / Q x) 1) +
          v * (Q x * youngDeficit (2 / 3) (P x / Q x) 1) -
          c * (Q x * youngDeficit (1 / 2) (P x / Q x) 1) := by
        unfold generator
        ring
      _ = _ := by simp only [youngDeficit_perspective _ (hP x) (hQ x)]
  have hhalf (x : X) : P x ^ (1 / 2 : ℝ) * Q x ^ (1 / 2 : ℝ) =
      Real.sqrt (P x * Q x) := by
    rw [Real.sqrt_eq_rpow, Real.mul_rpow (hP x).le (hQ x).le]
  simp only [remainder, hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, sum_youngDeficit P Q hPsum hQsum,
    show (1 - 1 / 3 : ℝ) = 2 / 3 by norm_num,
    show (1 - 2 / 3 : ℝ) = 1 / 3 by norm_num,
    show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, hhalf]

theorem fine_remainder_nonneg {X : Type*} [Fintype X]
    (P Q : X → ℝ) (hP : ∀ x, 0 < P x) (hQ : ∀ x, 0 < Q x)
    (hPsum : ∑ x, P x = 1) (hQsum : ∑ x, Q x = 1)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    0 ≤ remainder u v (hellingerCoefficient u v) P Q := by
  rw [remainder_eq_affinities P Q hP hQ hPsum hQsum]
  exact sub_nonneg.mpr
    (finite_probability_comparison P Q (fun x => (hP x).le) (fun x => (hQ x).le)
      hPsum hQsum hu hv)

/-- Merge labels 0 and 1, keeping labels 2 and 3 separate. -/
def mergeLabels (i : Fin 4) (j : Fin 3) : ℝ :=
  if j = (![0, 0, 1, 2] : Fin 4 → Fin 3) i then 1 else 0

private theorem mergeLabels_nonneg (i : Fin 4) (j : Fin 3) : 0 ≤ mergeLabels i j := by
  unfold mergeLabels
  split <;> positivity

private theorem mergeLabels_sum (i : Fin 4) : ∑ j, mergeLabels i j = 1 := by
  unfold mergeLabels
  simp

private theorem aggregate_mergeLabels (M : Fin 4 → ℝ) (j : Fin 3) :
    aggregate mergeLabels M j = ![M 0 + M 1, M 2, M 3] j := by
  fin_cases j <;> norm_num [aggregate, mergeLabels, Fin.sum_univ_succ]

private theorem remainder_merge_sub (u v c : ℝ) (P Q : Fin 4 → ℝ) :
    remainder u v c (aggregate mergeLabels P) (aggregate mergeLabels Q) -
      remainder u v c P Q =
        (Q 0 + Q 1) * generator u v c ((P 0 + P 1) / (Q 0 + Q 1)) -
          (Q 0 * generator u v c (P 0 / Q 0) + Q 1 * generator u v c (P 1 / Q 1)) := by
  simp [remainder, aggregate_mergeLabels, Fin.sum_univ_succ]
  ring

private def pairLaw (x y : ℝ) : Fin 4 → ℝ :=
  ![x, y, (1 - x - y) / 2, (1 - x - y) / 2]

private theorem pairLaw_positive {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x + y < 1)
    (i : Fin 4) : 0 < pairLaw x y i := by
  fin_cases i <;> simp [pairLaw] <;> linarith

private theorem pairLaw_total (x y : ℝ) : ∑ i, pairLaw x y i = 1 := by
  simp [pairLaw, Fin.sum_univ_succ]

/-- Even the one fixed four-to-three merge tests the optimal coefficient on probability laws. -/
theorem merge_contracts_iff {u v c : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (∀ P Q : Fin 4 → ℝ, (∀ i, 0 < P i) → (∀ i, 0 < Q i) →
      (∑ i, P i) = 1 → (∑ i, Q i) = 1 →
      remainder u v c (aggregate mergeLabels P) (aggregate mergeLabels Q) ≤
        remainder u v c P Q) ↔ c ≤ threshold u v := by
  constructor
  · intro hmerge
    apply (convexOn_generator_iff hu hv).mp
    refine ⟨convex_Ioi 0, ?_⟩
    intro x hx y hy α β hα hβ hab
    change 0 < x at hx
    change 0 < y at hy
    simp only [smul_eq_mul]
    rcases hα.eq_or_lt with hα | hα
    · have hβone : β = 1 := by linarith
      simp [← hα, hβone]
    rcases hβ.eq_or_lt with hβ | hβ
    · have hαone : α = 1 := by linarith
      simp [← hβ, hαone]
    let m := α * x + β * y
    have hm : 0 < m := add_pos (mul_pos hα hx) (mul_pos hβ hy)
    let q := 1 / (2 * (1 + m))
    have hq : 0 < q := by dsimp [q]; positivity
    have hqDen : q * (2 * (1 + m)) = 1 := by
      exact div_mul_cancel₀ 1 (by positivity : 2 * (1 + m) ≠ 0)
    have hq₁ : q < 1 := by nlinarith [mul_pos hq hm]
    have hqm : q * m < 1 := by nlinarith
    have hQ : q * α + q * β = q := by rw [← mul_add, hab, mul_one]
    have hP : q * α * x + q * β * y = q * m := by dsimp [m]; ring
    let P := pairLaw (q * α * x) (q * β * y)
    let Q := pairLaw (q * α) (q * β)
    have hp := pairLaw_positive (mul_pos (mul_pos hq hα) hx) (mul_pos (mul_pos hq hβ) hy)
      (by rw [hP]; exact hqm)
    have hqpos := pairLaw_positive (mul_pos hq hα) (mul_pos hq hβ) (by rw [hQ]; exact hq₁)
    have h := sub_nonpos.mpr (hmerge P Q hp hqpos (pairLaw_total _ _) (pairLaw_total _ _))
    rw [remainder_merge_sub] at h
    change (q * α + q * β) * generator u v c
        ((q * α * x + q * β * y) / (q * α + q * β)) -
      ((q * α) * generator u v c ((q * α * x) / (q * α)) +
        (q * β) * generator u v c ((q * β * y) / (q * β))) ≤ 0 at h
    rw [hQ, hP, mul_div_cancel_left₀ _ hq.ne',
      mul_div_cancel_left₀ _ (mul_pos hq hα).ne',
      mul_div_cancel_left₀ _ (mul_pos hq hβ).ne'] at h
    change generator u v c m ≤ α * generator u v c x + β * generator u v c y
    apply (mul_le_mul_iff_right₀ hq).mp
    nlinarith only [h]
  · intro hc P Q hP hQ _ _
    exact remainder_aggregate_le hu hv hc mergeLabels mergeLabels_nonneg mergeLabels_sum P Q hP hQ

def lowRatio : ℝ := (7 / 5 : ℝ) ^ (6 : ℕ)
def highRatio : ℝ := (10 / 7 : ℝ) ^ (6 : ℕ)

private theorem rpow_sixth_pow (z : ℝ) (hz : 0 ≤ z) :
    (z ^ (6 : ℕ)) ^ (1 / 6 : ℝ) = z := by
  rw [← Real.rpow_natCast_mul hz, show ((6 : ℕ) : ℝ) * (1 / 6) = 1 by norm_num,
    Real.rpow_one]

private theorem fineCoefficient_two_mul {v : ℝ} (hv : 0 < v) :
    hellingerCoefficient (2 * v) v = (68 / 27) * v := by
  unfold hellingerCoefficient
  have h : 9 * (2 * v + v) ≠ 0 := by positivity
  field_simp [h, hv.ne']
  ring

theorem strictConcaveOn_fine_generator {v : ℝ} (hv : 0 < v) :
    StrictConcaveOn ℝ (Icc lowRatio highRatio)
      (generator (2 * v) v (hellingerCoefficient (2 * v) v)) := by
  have hlo : 0 < lowRatio := by norm_num [lowRatio]
  refine strictConcaveOn_of_deriv2_neg (convex_Icc _ _) ?_ ?_
  · intro t ht
    exact (hasDerivAt_generator _ _ _ (hlo.trans_le ht.1)).continuousAt.continuousWithinAt
  · intro t ht
    have hI : t ∈ Icc lowRatio highRatio := interior_subset ht
    have htpos : 0 < t := hlo.trans_le hI.1
    let z := t ^ (1 / 6 : ℝ)
    have hzlo : (7 / 5 : ℝ) ≤ z := by
      have h := Real.rpow_le_rpow hlo.le hI.1 (by norm_num : (0 : ℝ) ≤ 1 / 6)
      simpa only [lowRatio, rpow_sixth_pow (7 / 5) (by norm_num)] using h
    have hzhi : z ≤ (10 / 7 : ℝ) := by
      have h := Real.rpow_le_rpow htpos.le hI.2 (by norm_num : (0 : ℝ) ≤ 1 / 6)
      simpa only [highRatio, rpow_sixth_pow (10 / 7) (by norm_num)] using h
    have hz : 0 < z := Real.rpow_pos_of_pos htpos _
    have hquad : 6 * z ^ 2 - 17 * z + 12 < 0 := by
      have h := mul_neg_of_pos_of_neg (show 0 < 3 * z - 4 by linarith)
        (show 2 * z - 3 < 0 by linarith)
      nlinarith only [h]
    have hzbound : 2 / z + z < 17 / 6 := by
      apply (mul_lt_mul_iff_of_pos_right hz).mp
      rw [add_mul, div_mul_cancel₀ _ hz.ne']
      nlinarith only [hquad]
    change deriv (deriv (generator (2 * v) v (hellingerCoefficient (2 * v) v))) t < 0
    rw [deriv2_generator _ _ _ htpos, fineCoefficient_two_mul hv]
    apply mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos htpos _)
    change 2 / 9 * (2 * v / z + v * z) - 68 / 27 * v / 4 < 0
    have hb := mul_lt_mul_of_pos_left hzbound hv
    calc
      _ = (2 / 9 : ℝ) * (v * (2 / z + z) - v * (17 / 6)) := by ring
      _ < 0 := mul_neg_of_pos_of_neg (by norm_num) (sub_neg.mpr hb)

/-- The specified four spectator masses, with their first two likelihood ratios fixed. -/
def witnessP : Fin 4 → ℝ := pairLaw (lowRatio * (1 / 32)) (highRatio * (1 / 32))
def witnessQ : Fin 4 → ℝ := pairLaw (1 / 32) (1 / 32)

theorem witnessQ_eq : witnessQ = ![1 / 32, 1 / 32, 15 / 32, 15 / 32] := by
  funext i
  fin_cases i <;> norm_num [witnessQ, pairLaw]

theorem witness_laws :
    (∀ i, 0 < witnessP i) ∧ (∀ i, 0 < witnessQ i) ∧
      (∑ i, witnessP i) = 1 ∧ (∑ i, witnessQ i) = 1 := by
  refine ⟨pairLaw_positive ?_ ?_ ?_, pairLaw_positive ?_ ?_ ?_, pairLaw_total _ _,
    pairLaw_total _ _⟩ <;> norm_num [lowRatio, highRatio]

theorem fine_remainder_lt_merge {v : ℝ} (hv : 0 < v) :
    remainder (2 * v) v (hellingerCoefficient (2 * v) v) witnessP witnessQ <
      remainder (2 * v) v (hellingerCoefficient (2 * v) v)
        (aggregate mergeLabels witnessP) (aggregate mergeLabels witnessQ) := by
  have hlowhigh : lowRatio < highRatio := by norm_num [lowRatio, highRatio]
  let f := generator (2 * v) v (hellingerCoefficient (2 * v) v)
  have hjensen := (strictConcaveOn_fine_generator hv).2
  have h := hjensen
    (show lowRatio ∈ Icc lowRatio highRatio from ⟨le_rfl, hlowhigh.le⟩)
    (show highRatio ∈ Icc lowRatio highRatio from ⟨hlowhigh.le, le_rfl⟩)
    hlowhigh.ne (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)
  change (1 / 2 : ℝ) * f lowRatio + (1 / 2 : ℝ) * f highRatio <
    f ((1 / 2 : ℝ) * lowRatio + (1 / 2 : ℝ) * highRatio) at h
  apply sub_pos.mp
  rw [remainder_merge_sub]
  change 0 < ((1 / 32 : ℝ) + 1 / 32) *
      f ((lowRatio * (1 / 32) + highRatio * (1 / 32)) / ((1 / 32 : ℝ) + 1 / 32)) -
      ((1 / 32 : ℝ) * f (lowRatio * (1 / 32) / (1 / 32)) +
        (1 / 32 : ℝ) * f (highRatio * (1 / 32) / (1 / 32)))
  have hq : (1 / 32 : ℝ) ≠ 0 := by norm_num
  rw [mul_div_cancel_right₀ lowRatio hq, mul_div_cancel_right₀ highRatio hq]
  rw [show (lowRatio * (1 / 32) + highRatio * (1 / 32)) / ((1 / 32 : ℝ) + 1 / 32) =
    (1 / 2 : ℝ) * lowRatio + (1 / 2 : ℝ) * highRatio by ring]
  linarith only [h]

private theorem cubic_edge_gap {X : Type*} [Fintype X]
    (P Q : X → ℝ) (hP : ∀ i, 0 < P i) (hQ : ∀ i, 0 < Q i)
    (hPsum : ∑ i, P i = 1) (hQsum : ∑ i, Q i = 1)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (c : ℝ) :
    let u := x ^ (1 / 3 : ℝ) * y ^ (2 / 3 : ℝ)
    let v := x ^ (2 / 3 : ℝ) * y ^ (1 / 3 : ℝ)
    remainder u v c P Q =
      (∑ i, cubicKernel (x * P i) (y * Q i)) - cubicKernel x y -
        c * (1 - ∑ i, Real.sqrt (P i * Q i)) := by
  intro u v
  have hterm (i : X) : cubicKernel (x * P i) (y * Q i) = x * P i + y * Q i -
      u * (P i ^ (1 / 3 : ℝ) * Q i ^ (2 / 3 : ℝ)) -
      v * (P i ^ (2 / 3 : ℝ) * Q i ^ (1 / 3 : ℝ)) := by
    simp only [cubicKernel, Real.mul_rpow hx.le (hP i).le, Real.mul_rpow hy.le (hQ i).le,
      u, v]
    ring
  rw [remainder_eq_affinities P Q hP hQ hPsum hQsum]
  simp_rw [hterm]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hPsum, hQsum, mul_one, cubicKernel, u, v]
  ring

/-- The first factor is the jumped bit. Four spectator labels encode the other two bits. -/
abbrev Occupation := Fin 2 × Fin 4

/-- The signed lowering matrix of the first bit in the occupation eigenbasis. -/
def firstJump (sign : Fin 4 → Bool) : Matrix Occupation Occupation ℂ :=
  fun x y => if x.1 = 0 ∧ y.1 = 1 ∧ x.2 = y.2 then
    (if sign x.2 then -1 else 1) else 0

theorem firstJump_normSq (sign : Fin 4 → Bool) (x y : Occupation) :
    Complex.normSq (firstJump sign x y) =
      if x.1 = 0 ∧ y.1 = 1 ∧ x.2 = y.2 then 1 else 0 := by
  by_cases h : x.1 = 0 ∧ y.1 = 1 ∧ x.2 = y.2
  · simp only [firstJump, ite_eq_left h]
    cases sign x.2 <;> simp [Complex.normSq_neg, Complex.normSq_one]
  · simp [firstJump, h, Complex.normSq_zero]

/-- The first jump has the physical modular ratio for the product Gibbs density
with rate pair `(a, b)` and two uniformly distributed spectator bits. -/
theorem firstJump_modular {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (sign : Fin 4 → Bool) :
    ∃ D : Matrix Occupation Occupation ℂ, D.PosDef ∧ D.trace = 1 ∧
      D * firstJump sign * D⁻¹ = (a / b) • firstJump sign := by
  let d (x : Occupation) : ℝ := if x.1 = 0 then a / 4 else b / 4
  let D := diagonal fun x => (d x : ℂ)
  have hD : D.PosDef := by
    apply Matrix.posDef_diagonal_iff.mpr
    intro x
    have hx : 0 < d x := by
      dsimp [d]
      split <;> positivity
    exact_mod_cast hx
  refine ⟨D, hD, ?_, ?_⟩
  · have htrace : ∑ x, d x = 1 := by
      rw [Fintype.sum_prod_type, Fin.sum_univ_two]
      norm_num [d, Fin.sum_univ_succ]
      linarith
    change (diagonal (fun x => (d x : ℂ))).trace = 1
    rw [Matrix.trace_diagonal, ← Complex.ofReal_sum, htrace, Complex.ofReal_one]
  · have hcomm : D * firstJump sign = (a / b) • (firstJump sign * D) := by
      ext x y
      simp only [D, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, Complex.real_smul]
      by_cases h : x.1 = 0 ∧ y.1 = 1 ∧ x.2 = y.2
      · have hrow : d x = a / 4 := ite_eq_left h.1
        have hcol : d y = b / 4 := by simp [d, h.2.1]
        have hr : a / 4 = (a / b) * (b / 4) := by
          field_simp [hb.ne']
        rw [hrow, hcol, hr, Complex.ofReal_mul]
        ring
      · simp [firstJump, h]
    have hdet : IsUnit D.det := D.isUnit_iff_isUnit_det.mp hD.isUnit
    rw [hcomm, Matrix.smul_mul, Matrix.mul_nonsing_inv_cancel_right _ _ hdet]

private theorem sum_firstJump (sign : Fin 4 → Bool) (g : Occupation → Occupation → ℝ) :
    (∑ x, ∑ y, g x y * Complex.normSq (firstJump sign x y)) =
      ∑ i, g (0, i) (1, i) := by
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, firstJump_normSq, mul_ite]

def rowOccupation (a b : ℝ) : ℝ := a / (a + 8 * b)
def columnOccupation (a b : ℝ) : ℝ := 8 * b / (a + 8 * b)

def witnessMass (a b : ℝ) (x : Occupation) : ℝ :=
  if x.1 = 0 then rowOccupation a b * witnessP x.2 else columnOccupation a b * witnessQ x.2

def witnessDensity (a b : ℝ) : Matrix Occupation Occupation ℂ :=
  diagonal (fun x => (witnessMass a b x : ℂ))

/-- The density is faithful and the exact row and column occupations are physical traces. -/
theorem witnessDensity_occupations {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (sign : Fin 4 → Bool) :
    let ρ := witnessDensity a b
    let J := firstJump sign
    ρ.PosDef ∧ ρ.trace = 1 ∧
      (ρ * (J * Jᴴ)).trace.re = rowOccupation a b ∧
      (ρ * (Jᴴ * J)).trace.re = columnOccupation a b := by
  intro ρ J
  obtain ⟨hp, hq, hpsum, hqsum⟩ := witness_laws
  have hden : 0 < a + 8 * b := by positivity
  have hA : 0 < rowOccupation a b := div_pos ha hden
  have hB : 0 < columnOccupation a b := div_pos (by positivity) hden
  have hmass (x : Occupation) : 0 < witnessMass a b x := by
    unfold witnessMass
    split
    · exact mul_pos hA (hp x.2)
    · exact mul_pos hB (hq x.2)
  have hrow : ∑ i, witnessMass a b (0, i) = rowOccupation a b := by
    simp [witnessMass, ← Finset.mul_sum, hpsum]
  have hcol : ∑ i, witnessMass a b (1, i) = columnOccupation a b := by
    simp [witnessMass, ← Finset.mul_sum, hqsum]
  have hab : rowOccupation a b + columnOccupation a b = 1 := by
    unfold rowOccupation columnOccupation
    rw [← add_div, div_self hden.ne']
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Matrix.posDef_diagonal_iff.mpr
    intro i
    exact_mod_cast hmass i
  · change (diagonal (fun x => (witnessMass a b x : ℂ))).trace = 1
    rw [Matrix.trace_diagonal, ← Complex.ofReal_sum, Fintype.sum_prod_type,
      Fin.sum_univ_two, hrow, hcol, hab, Complex.ofReal_one]
  · have h := trace_diagonal_overlap (witnessMass a b) (fun _ => 1) J
    simp only [Complex.ofReal_one, Matrix.diagonal_one, mul_one] at h
    change (ρ * J * Jᴴ).trace.re = _ at h
    rw [Matrix.mul_assoc] at h
    rw [h, sum_firstJump sign (fun x _ => witnessMass a b x), hrow]
  · have h := trace_diagonal_overlap (fun _ => 1) (witnessMass a b) J
    simp only [Complex.ofReal_one, Matrix.diagonal_one, one_mul] at h
    change (J * ρ * Jᴴ).trace.re = _ at h
    rw [Matrix.trace_mul_cycle']
    rw [← Matrix.mul_assoc, h, sum_firstJump sign (fun _ y => witnessMass a b y), hcol]

private theorem physical_weights {x : ℝ} (hx : 0 < x) :
    x ^ (1 / 3 : ℝ) * (8 * x) ^ (2 / 3 : ℝ) =
      2 * (x ^ (2 / 3 : ℝ) * (8 * x) ^ (1 / 3 : ℝ)) := by
  have hpow (p r : ℝ) (h : ((3 : ℕ) : ℝ) * p = r) :
      (8 : ℝ) ^ p = (2 : ℝ) ^ r := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num,
      ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), h]
  have h₁ : (8 : ℝ) ^ (1 / 3 : ℝ) = 2 := by
    rw [hpow (1 / 3) 1 (by norm_num), Real.rpow_one]
  have h₂ : (8 : ℝ) ^ (2 / 3 : ℝ) = 4 := by
    rw [hpow (2 / 3) 2 (by norm_num), Real.rpow_two]
    norm_num
  have h8 : (0 : ℝ) ≤ 8 := by norm_num
  rw [Real.mul_rpow (z := 2 / 3) h8 hx.le, Real.mul_rpow (z := 1 / 3) h8 hx.le, h₁, h₂]
  ring

/-- The trace-normalized laws on the four active edges give the prescribed witness.
The exact remainder of their physical cubic cost strictly increases under the label merge. -/
theorem physical_fine_remainder_lt_merge {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (sign : Fin 4 → Bool) :
    let J := firstJump sign
    let ρ := witnessDensity a b
    let A := (ρ * (J * Jᴴ)).trace.re
    let B := (ρ * (Jᴴ * J)).trace.re
    let P (i : Fin 4) := Complex.normSq (J (0, i) (1, i)) * witnessMass a b (0, i) / A
    let Q (i : Fin 4) := Complex.normSq (J (0, i) (1, i)) * witnessMass a b (1, i) / B
    let u := (b * A) ^ (1 / 3 : ℝ) * (a * B) ^ (2 / 3 : ℝ)
    let v := (b * A) ^ (2 / 3 : ℝ) * (a * B) ^ (1 / 3 : ℝ)
    let c := hellingerCoefficient u v
    P = witnessP ∧ Q = witnessQ ∧ u = 2 * v ∧
    remainder u v c P Q =
      (∑ x, ∑ y, cubicKernel (b * witnessMass a b x) (a * witnessMass a b y) *
        Complex.normSq (J x y)) - cubicKernel (b * A) (a * B) -
        c * (1 - ∑ i, Real.sqrt (P i * Q i)) ∧
    remainder u v c P Q <
      remainder u v c (aggregate mergeLabels P) (aggregate mergeLabels Q) := by
  intro J ρ A B P Q u v c
  obtain ⟨_, _, hA, hB⟩ := witnessDensity_occupations ha hb sign
  change A = rowOccupation a b at hA
  change B = columnOccupation a b at hB
  have hden : 0 < a + 8 * b := by positivity
  have hApos : 0 < A := hA.symm ▸ div_pos ha hden
  have hBpos : 0 < B := hB.symm ▸ div_pos (by positivity : 0 < 8 * b) hden
  have hincidence (i : Fin 4) : Complex.normSq (J (0, i) (1, i)) = 1 := by
    change Complex.normSq (firstJump sign (0, i) (1, i)) = 1
    simp [firstJump_normSq]
  have hP : P = witnessP := by
    funext i
    change Complex.normSq (J (0, i) (1, i)) * witnessMass a b (0, i) / A = _
    have hmass : witnessMass a b (0, i) = A * witnessP i := by simp [witnessMass, hA]
    rw [hincidence, one_mul, hmass, mul_div_cancel_left₀ _ hApos.ne']
  have hQ : Q = witnessQ := by
    funext i
    change Complex.normSq (J (0, i) (1, i)) * witnessMass a b (1, i) / B = _
    have hmass : witnessMass a b (1, i) = B * witnessQ i := by simp [witnessMass, hB]
    rw [hincidence, one_mul, hmass, mul_div_cancel_left₀ _ hBpos.ne']
  have hX := mul_pos hb hApos
  have hY := mul_pos ha hBpos
  have hrate : a * B = 8 * (b * A) := by
    rw [hA, hB, rowOccupation, columnOccupation]
    ring
  have hweights : u = 2 * v := by
    dsimp only [u, v]
    rw [hrate]
    exact physical_weights hX
  have hv : 0 < v := mul_pos (Real.rpow_pos_of_pos hX _) (Real.rpow_pos_of_pos hY _)
  refine ⟨hP, hQ, hweights, ?_, ?_⟩
  · obtain ⟨hp, hq, hpsum, hqsum⟩ := witness_laws
    have h := cubic_edge_gap witnessP witnessQ hp hq hpsum hqsum hX hY c
    change remainder u v c witnessP witnessQ =
      (∑ i, cubicKernel ((b * A) * witnessP i) ((a * B) * witnessQ i)) -
        cubicKernel (b * A) (a * B) - c * (1 - ∑ i, Real.sqrt (witnessP i * witnessQ i)) at h
    have hcost :
        (∑ x, ∑ y, cubicKernel (b * witnessMass a b x) (a * witnessMass a b y) *
          Complex.normSq (J x y)) =
        ∑ i, cubicKernel ((b * A) * witnessP i) ((a * B) * witnessQ i) := by
      rw [sum_firstJump sign (fun x y =>
        cubicKernel (b * witnessMass a b x) (a * witnessMass a b y))]
      exact Finset.sum_congr rfl (fun i _ => by simp [witnessMass, hA, hB, mul_assoc])
    rw [hP, hQ, h, hcost]
  · change remainder u v (hellingerCoefficient u v) P Q <
      remainder u v (hellingerCoefficient u v) (aggregate mergeLabels P) (aggregate mergeLabels Q)
    rw [hP, hQ, hweights]
    exact fine_remainder_lt_merge hv

end D5.S3.Quantum.Semigroups.WuWeightedCubicCoarseGraining
