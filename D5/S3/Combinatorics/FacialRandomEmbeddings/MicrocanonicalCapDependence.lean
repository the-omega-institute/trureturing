/- GID: D5/S3/Combinatorics/FacialRandomEmbeddings/MicrocanonicalCapDependence
   generality: I
   mirror-B: D5/B/S3/Combinatorics/FacialRandomEmbeddings/MicrocanonicalCapDependence
   mirror-E: none(waiver:literal-signed-diamond-sampler)
   anchors: []
   utility: none
   digest: The three highest conditional cap counts of the signed diamond violate the independent Bernoulli constraint at every strict interior diagonal deficit. -/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace D5.S3.Combinatorics.FacialRandomEmbeddings.MicrocanonicalCapDependence

/-- Second elementary symmetric sum of the failure odds of independent trials. -/
def pairOdds : List ℚ → ℚ
  | [] => 0
  | x :: xs => x * xs.sum + pairOdds xs

theorem odds_square (xs : List ℚ) :
    xs.sum ^ 2 = (xs.map (fun t => t ^ 2)).sum + 2 * pairOdds xs := by
  induction xs with
  | nil => norm_num [pairOdds]
  | cons x xs ih =>
      simp only [List.sum_cons, List.map_cons, pairOdds]
      linarith only [ih, show (x + xs.sum)^2 = x^2 + 2*x*xs.sum + xs.sum^2 by ring]

private theorem list_cauchy (xs : List ℚ) :
    xs.sum^2 ≤ (xs.length : ℚ)*(xs.map (fun t => t^2)).sum := by
  induction xs with
  | nil => norm_num
  | cons a xs ih =>
    cases xs with
    | nil => simp
    | cons b ys =>
      let n : ℚ := ((b::ys).length : ℚ)
      let q : ℚ := ((b::ys).map (fun t => t^2)).sum
      let s : ℚ := (b::ys).sum
      change s^2 ≤ n*q at ih
      have hn : 0 < n := by dsimp [n]; positivity
      have hq : 0 ≤ (n+1)*(n*q-s^2) := mul_nonneg (by linarith) (by linarith)
      have ht : 0 ≤ (n*a-s)^2 := sq_nonneg _
      have hh : 0 ≤ n*((n+1)*(a^2+q)-(a+s)^2) := by
        calc
          0 ≤ (n+1)*(n*q-s^2)+(n*a-s)^2 := add_nonneg hq ht
          _ = _ := by ring
      have hm := nonneg_of_mul_nonneg_right hh hn
      have he : (↑((a::b::ys).length) : ℚ) = n+1 := by simp [n, Nat.cast_add]
      rw [he]
      change (a+s)^2 ≤ (n+1)*(a^2+q)
      linarith

/-- The two upper coefficients (normalized by the highest one) of an
independent product obey this inequality, regardless of inhomogeneity. -/
theorem independent_upper_constraint (xs : List ℚ) :
    2 * (xs.length : ℚ) * pairOdds xs ≤ ((xs.length : ℚ) - 1) * xs.sum ^ 2 := by
  have h := list_cauchy xs
  have e := congrArg (fun t : ℚ => (xs.length : ℚ)*t) (odds_square xs)
  nlinarith only [h,e]

/-- Coefficients of the through word with the constant weight eight divided
out. Division is exact in the rational coefficient ring. -/
def through (n d : ℕ) : ℚ :=
  match n with
  | 0 => if d = 0 then 1 else 0
  | n+1 => through n d
      + (if 3 ≤ d then 2*through n (d-3) else 0)
      + (if 4 ≤ d then through n (d-4) else 0)
      + (if 5 ≤ d then (7/4)*through n (d-5) else 0)

theorem normalized_through_low_diagonal (n : ℕ) :
    through n 0 = 1 ∧ through n 1 = 0 ∧ through n 2 = 0 ∧
    through n 3 = 2*n ∧ through n 4 = n ∧ through n 5 = (7/4)*n ∧
    through n 6 = 2*n*((n : ℚ)-1) ∧ through n 7 = 2*n*((n : ℚ)-1) ∧
    through n 10 = (49/32)*n*((n : ℚ)-1)+2*n*((n : ℚ)-1)*((n : ℚ)-2) := by
  induction n with
  | zero => norm_num [through]
  | succ n ih =>
    obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h10⟩ := ih
    simp only [through, show (3 : ℕ) ≤ 3 by decide, ite_true]
    norm_num [h0,h1,h2,h3,h4,h5,h6,h7,h10,Nat.cast_succ]
    exact ⟨by ring, by ring, by ring, by ring, by ring⟩

/-- Cancellation of the common falling factorial in the literal normalized
highest-coefficient chart. The residual-five through word is a single five;
residual ten is either two fives or a permutation of (3,3,4). -/
theorem literal_top_ratios (k m : ℚ) (a₁ a₂ : ℚ)
    (hm : 2 ≤ m)
    (h₁ : (m-1)*a₁ = (8/18)*k*((m-1)*(14/8)))
    (h₂ : (m*(m-1))*a₂ =
      (8/18)^2*k*(k-1)*
        (m*(m-1)/2*(14/8)^2 +
          m*(m-1)*(m-2)/2*(16/8)^2*(8/8))) :
    a₁ = 7*k/9 ∧ a₂ = k*(k-1)*(98+128*(m-2))/324 := by
  have p : 0 < m-1 := by linarith
  have q : 0 < m*(m-1) := mul_pos (by linarith) p
  constructor
  · apply mul_left_cancel₀ (ne_of_gt p)
    linear_combination h₁
  · apply mul_left_cancel₀ (ne_of_gt q)
    linear_combination h₂

theorem literal_strict_violation (k t : ℚ) (hk : 1 < k) (ht : 0 < t) :
    (k-1)*(7*k/9)^2 <
      2*k*(k*(k-1)*(98+128*t)/324) := by
  have h : 0 < (64/81 : ℚ)*k*k*(k-1)*t := by positivity
  linarith only [h, show
    2*k*(k*(k-1)*(98+128*t)/324) - (k-1)*(7*k/9)^2 =
      (64/81 : ℚ)*k*k*(k-1)*t by ring]

/-- At strict interior positions of a deficit diagonal, no normalized
upper count law of the literal form can be an independent product law. -/
theorem no_independent_cap_count (n k : ℕ) (hk : 4 ≤ k) (hn : k < n)
    (xs : List ℚ) (hsize : xs.length = k)
    (h₁ : xs.sum = 7*(k : ℚ)/9)
    (h₂ : pairOdds xs = (k : ℚ)*((k : ℚ)-1)*(98+128*((n : ℚ)-k))/324) :
    False := by
  have a := independent_upper_constraint xs
  rw [hsize,h₁,h₂] at a
  have b := literal_strict_violation (k : ℚ) ((n : ℚ)-k)
    (by exact_mod_cast (show 1 < k by omega)) (sub_pos.mpr (by exact_mod_cast hn))
  exact (not_lt_of_ge a) b


end D5.S3.Combinatorics.FacialRandomEmbeddings.MicrocanonicalCapDependence
