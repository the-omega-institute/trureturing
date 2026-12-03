/- GID: D5/S3/Analytic/Probability/ManoleHoFiniteSum
   generality: G
   mirror-B: D5/B/S3/Analytic/Probability/ManoleHoFiniteSum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact original finite-sum order-five witness and order-six identification. -/
module

public import D5.S3.Analytic.Probability.NormalizedCumulantInjectivity
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic.IntervalCases
public import Lean.Elab.Tactic.Omega

/-! # The original Manole--Ho finite sums

The coordinates are (x1,x2,y1,y2,y3), all real. The index predicates and
denominators are those of equation (2.2) of arXiv:2006.00704v1. The enclosing
rectangles only make the sets finite; `mem_A` and `mem_B` remove those bounds
without changing the original predicates. The bridge uses the first six
polynomial moments and their centered cumulants, without analytic densities.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open scoped BigOperators
open D5.S3.Analytic.Probability.NormalizedCumulantInjectivity

namespace D5.S3.Analytic.Probability.ManoleHoFiniteSum

/-- Coordinates in the original order (x1,x2,y1,y2,y3). -/
abbrev Coordinates := ℝ × ℝ × ℝ × ℝ × ℝ

/-- The first source index set, with an index written ((alpha1,alpha2),(beta1,beta2)). -/
def A (r ell : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (((Finset.range (ell + 1)) ×ˢ (Finset.range (ell / 2 + 1))) ×ˢ
    ((Finset.range (ell + 1)) ×ˢ (Finset.range (ell / 2 + 1)))).filter fun i =>
    i.1.1 + i.2.1 + 2 * i.1.2 + 2 * i.2.2 = ell ∧
    1 ≤ i.1.1 + i.1.2 ∧ i.1.1 + i.1.2 ≤ r ∧
    i.2.1 + i.2.2 ≤ r - (i.1.1 + i.1.2)

/-- The second source index set, with an index written (alpha1,alpha2). -/
def B (r ell : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (ell + 1)) ×ˢ (Finset.range (ell / 2 + 1))).filter fun i =>
    i.1 + 2 * i.2 = ell ∧ 1 ≤ i.1 + i.2 ∧ i.1 + i.2 ≤ r

private lemma mem_A (r ell a1 a2 b1 b2 : ℕ) :
    ((a1, a2), (b1, b2)) ∈ A r ell ↔
      a1 + b1 + 2 * a2 + 2 * b2 = ell ∧
      1 ≤ a1 + a2 ∧ a1 + a2 ≤ r ∧ b1 + b2 ≤ r - (a1 + a2) := by
  simp only [A, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

private lemma mem_B (r ell a1 a2 : ℕ) :
    (a1, a2) ∈ B r ell ↔ a1 + 2 * a2 = ell ∧ 1 ≤ a1 + a2 ∧ a1 + a2 ≤ r := by
  simp only [B, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

/-- The actual original finite sum, including both original upper index bounds. -/
def F (r ell : ℕ) (p : ℝ) (x : Coordinates) : ℝ :=
  let c := p / (1 - p)
  (1 - p) * (∑ i ∈ A r ell,
    c ^ i.1.1 * (c + 1) ^ i.2.1 * (-x.1) ^ i.1.1 * x.2.1 ^ i.2.1 *
      x.2.2.2.1 ^ i.1.2 * x.2.2.2.2 ^ i.2.2 /
      ((2 : ℝ) ^ (i.1.2 + i.2.2) * (i.1.1.factorial : ℝ) *
        (i.1.2.factorial : ℝ) * (i.2.1.factorial : ℝ) * (i.2.2.factorial : ℝ))) +
  p * (∑ i ∈ B r ell,
    x.1 ^ i.1 * x.2.2.1 ^ i.2 /
      ((2 : ℝ) ^ i.2 * (i.1.factorial : ℝ) * (i.2.factorial : ℝ)))

/-- Exactly the source notion of a nontrivial tuple. -/
def Nontrivial (x : Coordinates) : Prop :=
  x.1 ≠ 0 ∨ x.2.2.1 ≠ 0 ∨ x.2.2.2.1 ≠ 0

private lemma A_stable (r ell : ℕ) (h : ell ≤ r) : A r ell = A ell ell := by
  apply Finset.ext
  rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
  rw [mem_A, mem_A]
  omega

private lemma B_stable (r ell : ℕ) (h : ell ≤ r) : B r ell = B ell ell := by
  apply Finset.ext
  rintro ⟨a1, a2⟩
  rw [mem_B, mem_B]
  omega

-- These are polynomial moments, defined for signed as well as positive v.
private def moment : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 1
  | 1, u, _ => u
  | 2, u, v => u ^ 2 + v
  | 3, u, v => u ^ 3 + 3 * u * v
  | 4, u, v => u ^ 4 + 6 * u ^ 2 * v + 3 * v ^ 2
  | 5, u, v => u ^ 5 + 10 * u ^ 3 * v + 15 * u * v ^ 2
  | 6, u, v => u ^ 6 + 15 * u ^ 4 * v + 45 * u ^ 2 * v ^ 2 + 15 * v ^ 3
  | _, _, _ => 0

private def mix (p u v w z : ℝ) (n : ℕ) : ℝ :=
  p * moment n u v + (1 - p) * moment n w z

private def plusMoments (p : ℝ) (x : Coordinates) : ℕ → ℝ :=
  mix p x.1 x.2.2.1
    ((p / (1 - p) + 1) * x.2.1 - p / (1 - p) * x.1)
    (x.2.2.2.1 + x.2.2.2.2)

private def minusMoments (p : ℝ) (x : Coordinates) : ℕ → ℝ :=
  mix p 0 0 ((p / (1 - p) + 1) * x.2.1) x.2.2.2.2

-- The finite enumeration here is of degrees, never of weights or real coordinates.
-- After A_stable/B_stable every original r-bound is still accounted for.
set_option maxHeartbeats 2000000 in
private lemma finite_sum_eq (r ell : ℕ) (p : ℝ) (x : Coordinates)
    (h1 : 1 ≤ ell) (h6 : ell ≤ 6) (hr : ell ≤ r) :
    F r ell p x = (plusMoments p x ell - minusMoments p x ell) /
      (ell.factorial : ℝ) := by
  unfold F
  rw [A_stable r ell hr, B_stable r ell hr]
  interval_cases ell <;>
    norm_num [A, B, Finset.sum_filter, Finset.sum_product, Finset.sum_range_succ,
      plusMoments, minusMoments, mix, moment, Nat.factorial] <;> ring

private lemma moments_of_equations (p : ℝ) (x : Coordinates)
    (h : ∀ ell : ℕ, 1 ≤ ell → ell ≤ 6 → F 6 ell p x = 0) :
    ∀ n : ℕ, n ≤ 6 → plusMoments p x n = minusMoments p x n := by
  intro n hn
  by_cases hzero : n = 0
  · subst n
    simp [plusMoments, minusMoments, mix, moment]
  · have h1 : 1 ≤ n := by omega
    have heq := h n h1 hn
    rw [finite_sum_eq 6 n p x h1 hn hn] at heq
    have hf : (n.factorial : ℝ) ≠ 0 := by positivity
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp heq).resolve_right hf)

private def center (m : ℕ → ℝ) (t : ℝ) : ℕ → ℝ
  | 0 => m 0
  | 1 => m 1 - t * m 0
  | 2 => m 2 - 2 * t * m 1 + t ^ 2 * m 0
  | 3 => m 3 - 3 * t * m 2 + 3 * t ^ 2 * m 1 - t ^ 3 * m 0
  | 4 => m 4 - 4 * t * m 3 + 6 * t ^ 2 * m 2 - 4 * t ^ 3 * m 1 + t ^ 4 * m 0
  | 5 => m 5 - 5 * t * m 4 + 10 * t ^ 2 * m 3 - 10 * t ^ 3 * m 2 +
      5 * t ^ 4 * m 1 - t ^ 5 * m 0
  | 6 => m 6 - 6 * t * m 5 + 15 * t ^ 2 * m 4 - 20 * t ^ 3 * m 3 +
      15 * t ^ 4 * m 2 - 6 * t ^ 5 * m 1 + t ^ 6 * m 0
  | _ => 0

private lemma center_mix (p u v w z t : ℝ) (n : ℕ) (hn : n ≤ 6) :
    center (mix p u v w z) t n = mix p (u - t) v (w - t) z n := by
  interval_cases n <;> simp only [center, mix, moment] <;> ring

private def normalizedMoments (p d delta V : ℝ) : ℕ → ℝ :=
  mix p ((1 - p) * d) (V + (1 - p) * delta) (-p * d) (V - p * delta)

private def cumulant (m : ℕ → ℝ) : ℕ → ℝ
  | 3 => m 3
  | 4 => m 4 - 3 * (m 2) ^ 2
  | 5 => m 5 - 10 * m 2 * m 3
  | 6 => m 6 - 15 * m 2 * m 4 - 10 * (m 3) ^ 2 + 30 * (m 2) ^ 3
  | _ => 0

private def observation (a d delta : ℝ) : ℕ → ℝ
  | 3 => C3 a d delta
  | 4 => C4 a d delta
  | 5 => C5 a d delta
  | 6 => C6 a d delta
  | _ => 0

private lemma normalized_cumulant (p d delta V : ℝ) (j : ℕ)
    (h3 : 3 ≤ j) (h6 : j ≤ 6) :
    cumulant (normalizedMoments p d delta V) j =
      p * (1 - p) * observation (1 - 2 * p) d delta j := by
  interval_cases j <;>
    simp only [cumulant, normalizedMoments, mix, moment, observation, C3, C4, C5, C6] <;>
    ring

private lemma order_six_trivial (p : ℝ) (hp : 0 < p) (hpHalf : p < 1 / 2)
    (x : Coordinates) (h : ∀ ell : ℕ, 1 ≤ ell → ell ≤ 6 → F 6 ell p x = 0) :
    x.1 = 0 ∧ x.2.2.1 = 0 ∧ x.2.2.2.1 = 0 := by
  rcases x with ⟨x1, x2, y1, y2, y3⟩
  let x : Coordinates := (x1, x2, y1, y2, y3)
  have hraw := moments_of_equations p x h
  have hq : 1 - p ≠ 0 := by linarith
  have hb : p * (1 - p) ≠ 0 := mul_ne_zero (ne_of_gt hp) hq
  have ha : 1 - 2 * p ≠ 0 := by linarith
  let d := (x1 - x2) / (1 - p)
  let e := -x2 / (1 - p)
  let delta := y1 - y2 - y3
  let gamma := -y3
  let V := p * y1 + (1 - p) * (y2 + y3)
  let W := (1 - p) * y3
  have hpu : x1 - x2 = (1 - p) * d := by dsimp [d]; field_simp [hq] <;> ring
  have hpw : (p / (1 - p) + 1) * x2 - p / (1 - p) * x1 - x2 = -p * d := by
    dsimp [d]; field_simp [hq] <;> ring
  have hpv : y1 = V + (1 - p) * delta := by dsimp [V, delta]; ring
  have hpz : y2 + y3 = V - p * delta := by dsimp [V, delta]; ring
  have hmu : (0 : ℝ) - x2 = (1 - p) * e := by dsimp [e]; field_simp [hq] <;> ring
  have hmw : (p / (1 - p) + 1) * x2 - x2 = -p * e := by
    dsimp [e]; field_simp [hq] <;> ring
  have hmv : (0 : ℝ) = W + (1 - p) * gamma := by dsimp [W, gamma]; ring
  have hmz : y3 = W - p * gamma := by dsimp [W, gamma]; ring
  have hplus (n : ℕ) (hn : n ≤ 6) :
      center (plusMoments p x) x2 n = normalizedMoments p d delta V n := by
    change center (mix p x1 y1
      ((p / (1 - p) + 1) * x2 - p / (1 - p) * x1) (y2 + y3)) x2 n = _
    rw [center_mix p x1 y1 _ _ x2 n hn, hpu, hpw]
    change mix p ((1 - p) * d) y1 (-p * d) (y2 + y3) n = _
    simp only [normalizedMoments, hpv, hpz]
  have hminus (n : ℕ) (hn : n ≤ 6) :
      center (minusMoments p x) x2 n = normalizedMoments p e gamma W n := by
    change center (mix p 0 0 ((p / (1 - p) + 1) * x2) y3) x2 n = _
    rw [center_mix p 0 0 _ _ x2 n hn, hmu, hmw]
    change mix p ((1 - p) * e) 0 (-p * e) y3 n = _
    simp only [normalizedMoments, hmv, hmz]
  have hcenter (n : ℕ) (hn : n ≤ 6) :
      center (plusMoments p x) x2 n = center (minusMoments p x) x2 n := by
    have h0 := hraw 0 (by norm_num)
    have h1 := hraw 1 (by norm_num)
    have h2 := hraw 2 (by norm_num)
    have h3 := hraw 3 (by norm_num)
    have h4 := hraw 4 (by norm_num)
    have h5 := hraw 5 (by norm_num)
    have h6 := hraw 6 (by norm_num)
    interval_cases n <;> simp only [center, h0, h1, h2, h3, h4, h5, h6]
  have hm (n : ℕ) (hn : n ≤ 6) :
      normalizedMoments p d delta V n = normalizedMoments p e gamma W n :=
    (hplus n hn).symm.trans ((hcenter n hn).trans (hminus n hn))
  have hc (j : ℕ) (hj : 3 ≤ j) (hj6 : j ≤ 6) :
      observation (1 - 2 * p) d delta j = observation (1 - 2 * p) e gamma j := by
    have h2 := hm 2 (by norm_num)
    have h3 := hm 3 (by norm_num)
    have h4 := hm 4 (by norm_num)
    have h5 := hm 5 (by norm_num)
    have h6 := hm 6 (by norm_num)
    have hk : cumulant (normalizedMoments p d delta V) j =
        cumulant (normalizedMoments p e gamma W) j := by
      interval_cases j <;> simp only [cumulant, h2, h3, h4, h5, h6]
    rw [normalized_cumulant p d delta V j hj hj6,
      normalized_cumulant p e gamma W j hj hj6] at hk
    exact mul_left_cancel₀ hb hk
  have hphi : Phi (1 - 2 * p) (d, delta) = Phi (1 - 2 * p) (e, gamma) := by
    exact Prod.ext (hc 3 (by norm_num) (by norm_num))
      (Prod.ext (hc 4 (by norm_num) (by norm_num))
        (Prod.ext (hc 5 (by norm_num) (by norm_num)) (hc 6 (by norm_num) (by norm_num))))
  have hpairs := (phi_injective_iff (1 - 2 * p)).mpr ha hphi
  have hd := congrArg Prod.fst hpairs
  have hdelta := congrArg Prod.snd hpairs
  have hx1 : x1 = 0 := by
    dsimp [d, e] at hd
    have hlinear := (div_left_inj' hq).mp hd
    linarith only [hlinear]
  have hy12 : y1 = y2 := by dsimp [delta, gamma] at hdelta; linarith only [hdelta]
  have hy1 : y1 = 0 := by
    have h2 := hraw 2 (by norm_num)
    simp only [plusMoments, minusMoments, mix, moment, x] at h2
    rw [hx1, ← hy12] at h2
    nlinarith only [h2]
  exact ⟨hx1, hy1, hy12.symm.trans hy1⟩

private lemma order_five_witness (p : ℝ) (hpHalf : p < 1 / 2) :
    ∀ ell : ℕ, 1 ≤ ell → ell ≤ 5 →
      F 5 ell p (0, 0, 1, -p / (1 - p), (1 + p / (1 - p)) / 2) = 0 := by
  intro ell h1 h5
  have hq : 1 - p ≠ 0 := by linarith
  rw [finite_sum_eq 5 ell p _ h1 (by omega) h5]
  interval_cases ell <;>
    norm_num [plusMoments, minusMoments, mix, moment, Nat.factorial] <;>
    field_simp [hq] <;> ring

/-- For every original asymmetric weight, the original finite sums have a
nontrivial order-five solution and force exactly x1=y1=y2=0 at order six. -/
theorem original_order_exactly_six (p : ℝ) (hp : 0 < p) (hpHalf : p < 1 / 2) :
    (∃ x : Coordinates, Nontrivial x ∧
      ∀ ell : ℕ, 1 ≤ ell → ell ≤ 5 → F 5 ell p x = 0) ∧
    (∀ x : Coordinates, (∀ ell : ℕ, 1 ≤ ell → ell ≤ 6 → F 6 ell p x = 0) →
      x.1 = 0 ∧ x.2.2.1 = 0 ∧ x.2.2.2.1 = 0) := by
  constructor
  · refine ⟨(0, 0, 1, -p / (1 - p), (1 + p / (1 - p)) / 2), ?_,
      order_five_witness p hpHalf⟩
    norm_num [Nontrivial]
  · exact order_six_trivial p hp hpHalf

end D5.S3.Analytic.Probability.ManoleHoFiniteSum

end
