/- GID: D5/S3/Combinatorics/FacialRandomEmbeddings/UrnThreeSamplePlateaus
   generality: I
   mirror-B: D5/B/S3/Combinatorics/FacialRandomEmbeddings/UrnThreeSamplePlateaus
   mirror-E: none(waiver:specified-deficit-ten-three-sample-law)
   anchors: []
   utility: none
   digest: The exact rational urn-mixture optimum has unbounded consecutive-size plateaus, certified by Pell knots and deletion. -/
import D5.S3.Analytic.SeriesInequalities.OriginalRingEnvelopeScale
import D5.S3.Combinatorics.FacialRandomEmbeddings.UrnStrictConvexity
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

namespace D5.S3.Combinatorics.FacialRandomEmbeddings.UrnThreeSamplePlateaus

def c₂ (n : ℚ) := n*(n-1)/2
def c₃ (n : ℚ) := n*(n-1)*(n-2)/6

structure Count3 where
  p₀ : ℚ
  p₁ : ℚ
  p₂ : ℚ
  p₃ : ℚ
  deriving DecidableEq

@[ext] theorem Count3.ext' {x y : Count3}
    (h₀ : x.p₀=y.p₀) (h₁ : x.p₁=y.p₁) (h₂ : x.p₂=y.p₂) (h₃ : x.p₃=y.p₃) : x=y := by
  cases x; cases y; congr

def raw (n k : ℚ) : Count3 :=
  ⟨c₃ (n-k), k*c₂ (n-k), c₂ k*(n-k), c₃ k⟩

def scaled (n k : ℚ) : Count3 :=
  let z := raw n k
  ⟨z.p₀/c₃ n,z.p₁/c₃ n,z.p₂/c₃ n,z.p₃/c₃ n⟩

theorem cast_choose_three (n : ℕ) : (n.choose 3 : ℚ)=c₃ n := by
  by_cases h : 3≤n
  · have e := Nat.descFactorial_eq_factorial_mul_choose n 3
    rw [show n.descFactorial 3 = (n-2)*n.descFactorial 2 by
      exact Nat.descFactorial_succ n 2] at e
    have e' : (((n-2)*n.descFactorial 2 : ℕ):ℚ) =
        ((3:ℕ).factorial*n.choose 3 : ℕ) := by exact_mod_cast e
    rw [Nat.cast_mul,Nat.cast_sub (by omega : 2≤n),Nat.cast_descFactorial_two] at e'
    norm_num [c₃,Nat.factorial_succ] at e' ⊢
    nlinarith only [e']
  · interval_cases n <;> norm_num [c₃,Nat.choose]

/-- The four hypergeometric probabilities, indexed by the sampled cap count. -/
def literalRow (n k : ℕ) : Count3 :=
  ⟨((n-k).choose 3 : ℚ)/(n.choose 3 : ℚ),
   (k:ℚ)*((n-k).choose 2 : ℚ)/(n.choose 3 : ℚ),
   (k.choose 2 : ℚ)*((n-k:ℕ):ℚ)/(n.choose 3 : ℚ),
   (k.choose 3 : ℚ)/(n.choose 3 : ℚ)⟩

/-- The rational polynomial formulas evaluate to the literal urn probabilities. -/
theorem literal_scaled (n k : ℕ) (hk : k≤n) : scaled n k = literalRow n k := by
  have e : ((n-k:ℕ):ℚ)=(n:ℚ)-k := Nat.cast_sub hk
  simp [scaled, raw, literalRow, Nat.cast_choose_two, cast_choose_three, c₂, e]

def blend (w : ℚ) (x y : Count3) : Count3 :=
  ⟨w*x.p₀+(1-w)*y.p₀,w*x.p₁+(1-w)*y.p₁,w*x.p₂+(1-w)*y.p₂,w*x.p₃+(1-w)*y.p₃⟩

def mass (x : Count3) := x.p₀+x.p₁+x.p₂+x.p₃

def target : Count3 := ⟨1-63/160-81/320,63/160,81/320,0⟩

def tv (x y : Count3) :=
  (|x.p₀-y.p₀|+|x.p₁-y.p₁|+|x.p₂-y.p₂|+|x.p₃-y.p₃|)/2

def slope (n k : ℚ) := 1+2*(k-2)/(3*(n-k+1))
def offset (n k : ℚ) := 1-(k-2)*(k-1)/(3*(n-k)*(n-k+1))

def eval (S B : ℚ) (x : Count3) := (B-1)/S*x.p₁+(S-1)/S*x.p₂-(1/S)*x.p₃

theorem raw_mass (n k : ℚ) : mass (raw n k)=c₃ n := by
  unfold mass raw c₂ c₃; dsimp; ring

theorem scaled_mass (n k : ℚ) (hn : c₃ n≠0) : mass (scaled n k)=1 := by
  have h := raw_mass n k
  unfold mass scaled at *
  dsimp only at *
  field_simp
  linarith only [h]

theorem blend_mass (w : ℚ) (x y : Count3) (hx : mass x=1) (hy : mass y=1) :
    mass (blend w x y)=1 := by
  unfold mass blend at *; dsimp only at *
  calc
    _ = w*(x.p₀+x.p₁+x.p₂+x.p₃)+(1-w)*(y.p₀+y.p₁+y.p₂+y.p₃) := by ring
    _ = 1 := by rw [hx,hy]; ring

theorem eval_blend (S B w : ℚ) (x y : Count3) :
    eval S B (blend w x y) = w*eval S B x+(1-w)*eval S B y := by
  unfold eval blend; dsimp; ring

theorem supporting_factor (n k j : ℚ) (h : n-k≠0) (h' : n-k+1≠0) :
    (1-offset n k)*(raw n j).p₁+(1-slope n k)*(raw n j).p₂+(raw n j).p₃ =
      j*(j-k)*(j-k+1)*(n-1)*(n-2)/(6*(n-k)*(n-k+1)) := by
  unfold offset slope raw c₂ c₃; dsimp; field_simp; ring

theorem slope_pos_bounds (n k : ℚ) (hk : 2<k) (hk' : 0<n-k) (hk'' : k-2≤n-k) :
    1<slope n k ∧ 0<offset n k ∧ offset n k<1 := by
  have hd1 : 0<n-k+1 := by linarith
  have h1 : 0<k-2 := by linarith
  have h2 : 0<k-1 := by linarith
  have hnum : 0<(k-2)*(k-1) := mul_pos h1 h2
  have hden : 0<3*(n-k)*(n-k+1) := by positivity
  have hfd : (k-2)*(k-1)≤(n-k)*(n-k+1) :=
    mul_le_mul hk'' (by linarith) h2.le hk'.le
  have hlt : (k-2)*(k-1)<3*(n-k)*(n-k+1) := by nlinarith only [hfd,mul_pos hk' hd1]
  have hr0 := div_pos hnum hden
  have hr1 := (div_lt_one hden).mpr hlt
  have hs := div_pos (show 0<2*(k-2) by positivity) (show 0<3*(n-k+1) by positivity)
  unfold slope offset
  exact ⟨by linarith, by linarith, by linarith⟩

/-- For integer total-count rows there is no integer between the facing roots. -/
theorem integral_adjacent_nonneg (j k : ℕ) : 0 ≤ ((j:ℚ)-k)*((j:ℚ)-k+1) := by
  by_cases h : k≤j
  · have hh : (k:ℚ)≤j := by exact_mod_cast h
    exact mul_nonneg (by linarith) (by linarith)
  · have hh : ((j:ℚ)+1)≤k := by exact_mod_cast (show j+1≤k by omega)
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)

/-- The literal three-sample chord slack of a row, after normalizing its mass. -/
theorem normalized_chord_slack (n l j : ℚ) (hn : c₃ n ≠ 0)
    (h : n-l ≠ 0) (h' : n-l+1 ≠ 0) (hs : slope n l ≠ 0) :
    -eval (slope n l) (offset n l) (scaled n j) =
      j*(j-l)*(j-l+1)*(n-1)*(n-2)/(6*(n-l)*(n-l+1)*(c₃ n)*slope n l) := by
  have t := supporting_factor n l j h h'
  unfold eval scaled
  dsimp
  field_simp [hn,hs,h,h'] at t ⊢
  linarith only [t]

theorem urn_supporting (n k j : ℕ) (hn : 3≤n) (hk : 2<k) (hs : k<n)
    (hsl : (k:ℚ)-2≤(n:ℚ)-k) :
    eval (slope n k) (offset n k) (scaled n j) ≤ 0 ∧
    (j=0 ∨ j+1=k ∨ j=k → eval (slope n k) (offset n k) (scaled n j) = 0) := by
  have hnq : (3:ℚ)≤n := by exact_mod_cast hn
  have hkq : (2:ℚ)<k := by exact_mod_cast hk
  have hp : 0<(n:ℚ)-k := sub_pos.mpr (by exact_mod_cast hs)
  have hp' : 0<(n:ℚ)-k+1 := by linarith
  have hs0 : 0<slope n k := by have h := (slope_pos_bounds n k hkq hp hsl).1; linarith
  have hn0 : 0<(n:ℚ) := by linarith
  have hn1 : 0<(n:ℚ)-1 := by linarith
  have hn2 : 0<(n:ℚ)-2 := by linarith
  have hnc : 0<c₃ n := by unfold c₃; positivity
  have hnSlack := normalized_chord_slack n k j hnc.ne' hp.ne' hp'.ne' hs0.ne'
  have hf : eval (slope n k) (offset n k) (scaled n j) =
      -(j*((j:ℚ)-k)*((j:ℚ)-k+1)*((n:ℚ)-1)*((n:ℚ)-2)/
        (6*((n:ℚ)-k)*((n:ℚ)-k+1)*c₃ n*slope n k)) := by
    linarith only [hnSlack]
  rw [hf]
  constructor
  · have h0 := integral_adjacent_nonneg j k
    have hj : 0≤(j:ℚ) := by positivity
    have hprod : 0≤(j:ℚ)*((j:ℚ)-k)*((j:ℚ)-k+1) := by
      rw [mul_assoc]; exact mul_nonneg hj h0
    exact neg_nonpos.mpr (div_nonneg (by positivity) (by positivity))
  · intro h
    rcases h with (rfl|h|rfl)
    · simp
    · have hh : ((j:ℚ)-k+1)=0 := by exact
        (show (j:ℚ)+1=k by exact_mod_cast h) ▸ (by ring : (j:ℚ)-((j:ℚ)+1)+1=0)
      simp [hh]
    · simp

theorem weight_bound (w z : ℚ) (hw : 0≤w) (hw' : w≤1) :
    w*z≤(|z|+z)/2 := by
  by_cases hz : 0≤z
  · rw [abs_of_nonneg hz]
    nlinarith only [mul_le_mul_of_nonneg_right hw' hz]
  · rw [abs_of_nonpos (le_of_not_ge hz)]
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos hw (le_of_not_ge hz)]

theorem tv_dual (S B : ℚ) (x y : Count3)
    (hs : 1<S) (hb : 0<B) (hb' : B<1) (hx : mass x=1) (hy : mass y=1) :
    eval S B x-eval S B y≤tv x y := by
  have hs0 : 0<S := by linarith
  have w0 : 0≤1/S := by positivity
  have w0' : 1/S≤1 := (div_le_one hs0).mpr hs.le
  have w1 : 0≤B/S := by positivity
  have w1' : B/S≤1 := (div_le_one hs0).mpr (by linarith)
  have h0 := weight_bound (1/S) (x.p₀-y.p₀) w0 w0'
  have h1 := weight_bound (B/S) (x.p₁-y.p₁) w1 w1'
  have h2 := weight_bound 1 (x.p₂-y.p₂) (by norm_num) (by norm_num)
  have h3 := weight_bound 0 (x.p₃-y.p₃) (by norm_num) (by norm_num)
  have hm : (x.p₀-y.p₀)+(x.p₁-y.p₁)+(x.p₂-y.p₂)+(x.p₃-y.p₃)=0 := by unfold mass at *; linarith
  have ea : eval S B x-eval S B y =
      (1/S)*(x.p₀-y.p₀)+(B/S)*(x.p₁-y.p₁)+1*(x.p₂-y.p₂)+0*(x.p₃-y.p₃) := by
    have hh := congrArg (fun z : ℚ => z/S) hm
    unfold eval
    field_simp [hs0.ne'] at *
    nlinarith only [hh]
  rw [ea]
  unfold tv
  linarith only [h0,h1,h2,h3,hm]

/-- Convex hull of genuine integer-occupied urn rows at ambient size n. -/
inductive UrnHull (n : ℕ) : Count3 → Prop
  | row (j : ℕ) : j≤n → UrnHull n (literalRow n j)
  | mix (w : ℚ) (x y : Count3) : 0≤w → w≤1 → UrnHull n x → UrnHull n y →
      UrnHull n (blend w x y)

private theorem scaled_mem_urnHull {n j : ℕ} (hj : j ≤ n) :
    UrnHull n (scaled n j) := by
  rw [literal_scaled n j hj]
  exact UrnHull.row j hj

theorem hull_mass (n : ℕ) (hn : 3≤n) (x : Count3) (hx : UrnHull n x) : mass x=1 := by
  induction hx with
  | row j hj =>
    rw [← literal_scaled n j hj]
    apply scaled_mass
    have hq : (3:ℚ)≤n := by exact_mod_cast hn
    have h0 : 0<(n:ℚ) := by linarith
    have h1 : 0<(n:ℚ)-1 := by linarith
    have h2 : 0<(n:ℚ)-2 := by linarith
    exact ne_of_gt (by unfold c₃; positivity)
  | mix w x y hw hw' hx hy ihx ihy => exact blend_mass w x y ihx ihy

theorem hull_supporting (n k : ℕ) (hn : 3≤n) (hk : 2<k) (hs : k<n)
    (hsl : (k:ℚ)-2≤(n:ℚ)-k) (x : Count3) (hx : UrnHull n x) :
    eval (slope n k) (offset n k) x≤0 := by
  induction hx with
  | row j hj =>
    rw [← literal_scaled n j hj]
    exact (urn_supporting n k j hn hk hs hsl).1
  | mix w x y hw hw' hx hy ihx ihy =>
    rw [eval_blend]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hw ihx)
      (mul_nonpos_of_nonneg_of_nonpos (by linarith) ihy)

section UniformDeletion

open Finset
open scoped BigOperators
open D5.S3.Analytic.SeriesInequalities.HNPCorrectionLiftAdvantage (lift weight lift_compose)

private theorem choose_disjoint_swap (N a b : ℕ) :
    N.choose a * (N - a).choose b = N.choose b * (N - b).choose a := by
  calc
    _ = N.choose (a + b) * (a + b).choose a := by
      simpa only [Nat.add_sub_cancel_left] using
        (Nat.choose_mul (n := N) (k := a + b) (s := a) (by omega)).symm
    _ = N.choose (a + b) * (a + b).choose b := by rw [Nat.choose_symm_add]
    _ = _ := by
      simpa only [show a + b - b = a by omega] using
        (Nat.choose_mul (n := N) (k := a + b) (s := b) (by omega))

private theorem choose_intersection_balance (N L t j : ℕ) (hL : L ≤ N) (ht : t ≤ N)
    (hjL : j ≤ L) (hjt : j ≤ t) :
    (L.choose j) * (N - L).choose (t - j) * N.choose L =
      (t.choose j) * (N - t).choose (L - j) * N.choose t := by
  have h₁ := Nat.choose_mul (n := N) hjL
  have h₂ := Nat.choose_mul (n := N) hjt
  have hs := choose_disjoint_swap (N - j) (L - j) (t - j)
  rw [show N - j - (L - j) = N - L by omega,
    show N - j - (t - j) = N - t by omega] at hs
  calc
    _ = (N.choose L * L.choose j) * (N - L).choose (t - j) := by ac_rfl
    _ = N.choose j * ((N - j).choose (L - j) * (N - L).choose (t - j)) := by
      rw [h₁, Nat.mul_assoc]
    _ = N.choose j * ((N - j).choose (t - j) * (N - t).choose (L - j)) := by rw [hs]
    _ = (N.choose t * t.choose j) * (N - t).choose (L - j) := by
      rw [h₂, Nat.mul_assoc]
    _ = _ := by ac_rfl

private theorem lift_last_site (N t : ℕ) (ht0 : 0 < t) (ht : t ≤ N) (v : ℕ → ℝ) :
    (∑ i ∈ range (t + 1), ((N - 1).choose i : ℝ) *
        ((N - (N - 1)).choose (t - i) : ℝ) / (N.choose t : ℝ) * v i) =
      (t : ℝ) / N * v (t - 1) + (1 - (t : ℝ) / N) * v t := by
  have hn : 0 < N := by omega
  rw [show N - (N - 1) = 1 by omega, sum_range_succ]
  conv_lhs =>
    arg 1
    rw [show t = (t - 1) + 1 by omega, sum_range_succ]
  have hz :
      ∑ i ∈ range (t - 1), ((N - 1).choose i : ℝ) *
          ((1 : ℕ).choose (t - i) : ℝ) / (N.choose t : ℝ) * v i = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [Nat.choose_eq_zero_of_lt (show 1 < t - i by have := mem_range.mp hi; omega)]
    simp
  simp only [Nat.sub_add_cancel (show 1 ≤ t by omega)]
  rw [hz, zero_add, show t - (t - 1) = 1 by omega, Nat.sub_self]
  simp only [Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, mul_one]
  have hd : (N.choose t : ℝ) ≠ 0 := by exact_mod_cast Nat.choose_ne_zero ht
  have hn' : (N : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hleft : ((N - 1).choose (t - 1) : ℝ) / (N.choose t : ℝ) = (t : ℝ) / N := by
    have h := Nat.add_one_mul_choose_eq (N - 1) (t - 1)
    rw [show N - 1 + 1 = N by omega, show t - 1 + 1 = t by omega] at h
    have h' : (N : ℝ) * ((N - 1).choose (t - 1) : ℝ) = (N.choose t : ℝ) * t := by
      exact_mod_cast h
    apply (div_eq_div_iff hd hn').mpr
    simpa only [mul_comm] using h'
  have hright : ((N - 1).choose t : ℝ) / (N.choose t : ℝ) = 1 - (t : ℝ) / N := by
    have h := Nat.choose_mul_succ_eq (N - 1) t
    rw [show N - 1 + 1 = N by omega] at h
    have h' : ((N - 1).choose t : ℝ) * N = (N.choose t : ℝ) * (N - (t : ℝ)) := by
      exact_mod_cast (show (N - 1).choose t * N = N.choose t * (N - t) from h)
    rw [show (1 : ℝ) - (t : ℝ) / N = ((N : ℝ) - t) / N by field_simp]
    apply (div_eq_div_iff hd hn').mpr
    rw [mul_comm ((N : ℝ) - t)]
    exact h'
  rw [hleft, hright]

private noncomputable def selectedCount (N L t j : ℕ) : ℝ :=
  (t.choose j : ℝ) * ((N - t).choose (L - j) : ℝ) / (N.choose L : ℝ)

private theorem lift_indicator (N L t j : ℕ) (hL : L ≤ N)
    (ht : t ≤ N) (hj : j ≤ L) :
    lift N L t (fun i => if i = j then 1 else 0) = selectedCount N L t j := by
  unfold lift selectedCount
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', mem_range]
  by_cases hi : j ≤ t
  · rw [ite_eq_left (by omega)]
    unfold weight
    apply (div_eq_div_iff (by exact_mod_cast Nat.choose_ne_zero ht)
      (by exact_mod_cast Nat.choose_ne_zero hL)).mpr
    exact_mod_cast choose_intersection_balance N L t j hL ht hj hi
  · rw [ite_eq_right (by omega), Nat.choose_eq_zero_of_lt (by omega : t < j)]
    simp

private theorem deleted_sample_count (N t j : ℕ) (hn : 3 < N) (ht : t < N)
    (ht0 : 0 < t) (hj : j ≤ 3) :
    selectedCount N 3 t j =
      (t : ℝ) / N * selectedCount (N - 1) 3 (t - 1) j +
        (1 - (t : ℝ) / N) * selectedCount (N - 1) 3 t j := by
  let indicator : ℕ → ℝ := fun i => if i = j then 1 else 0
  have hl := lift_compose (N := N) (K := N - 1) (L := 3)
    (by omega) (by omega) ht.le indicator
  have ho := lift_last_site N t ht0 ht.le (fun i => lift (N - 1) 3 i indicator)
  change lift N (N - 1) t (fun i => lift (N - 1) 3 i indicator) = _ at ho
  rw [ho] at hl
  simp only [indicator] at hl
  rw [lift_indicator N 3 t j (by omega) ht.le hj,
    lift_indicator (N - 1) 3 (t - 1) j (by omega) (by omega) hj,
    lift_indicator (N - 1) 3 t j (by omega) (by omega) hj] at hl
  exact hl.symm

private def selectedCountRat (N L t j : ℕ) : ℚ :=
  (t.choose j : ℚ) * ((N - t).choose (L - j) : ℚ) / (N.choose L : ℚ)

private theorem deleted_sample_count_rat (N t j : ℕ) (hn : 3 < N) (ht : t < N)
    (ht0 : 0 < t) (hj : j ≤ 3) :
    selectedCountRat N 3 t j =
      (t : ℚ) / N * selectedCountRat (N - 1) 3 (t - 1) j +
        (1 - (t : ℚ) / N) * selectedCountRat (N - 1) 3 t j := by
  apply Rat.cast_injective (α := ℝ)
  simp only [selectedCountRat, Rat.cast_add, Rat.cast_mul, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast, Rat.cast_one]
  exact deleted_sample_count N t j hn ht ht0 hj

/-- Uniform deletion preserves the literal law of three draws. -/
theorem delete_uniform (n k : ℕ) (hn : 3 < n) (hk0 : 0 < k) (hk : k < n) :
    scaled n k = blend ((k : ℚ) / n) (scaled (n - 1 : ℕ) (k - 1 : ℕ))
      (scaled (n - 1 : ℕ) k) := by
  rw [literal_scaled n k hk.le, literal_scaled (n - 1) (k - 1) (by omega),
    literal_scaled (n - 1) k (by omega)]
  apply Count3.ext'
  · simpa [literalRow, blend, selectedCountRat] using
      deleted_sample_count_rat n k 0 hn hk hk0 (by decide)
  · simpa [literalRow, blend, selectedCountRat] using
      deleted_sample_count_rat n k 1 hn hk hk0 (by decide)
  · simpa [literalRow, blend, selectedCountRat] using
      deleted_sample_count_rat n k 2 hn hk hk0 (by decide)
  · simpa [literalRow, blend, selectedCountRat] using
      deleted_sample_count_rat n k 3 hn hk hk0 (by decide)

end UniformDeletion

theorem tv_match_first (S B : ℚ) (x : Count3)
    (hx : mass x=1) (ha : x.p₀=target.p₀) (hb : x.p₁=target.p₁)
    (ht : 0≤x.p₃) (hs : 1<S) :
    tv target x = eval S B target-eval S B x := by
  have E : target.p₂-x.p₂=x.p₃ := by
    unfold mass at hx
    norm_num [target] at ha hb ⊢
    linarith only [hx,ha,hb]
  have H : target.p₃=0 := rfl
  have hs0 : S≠0 := by linarith
  unfold tv eval
  rw [ha,hb,E,H,sub_self,sub_self,abs_zero,zero_sub,abs_neg,abs_of_nonneg ht]
  field_simp [hs0]
  nlinarith only [congrArg (fun y : ℚ => y*(S-1)) E]

/-- A synthetic chord supported at its exact two adjacent counts attains
the total-variation optimum, without a numerical root or approximation. -/
theorem exact_hull_tv (n k : ℕ) (hn : 3≤n) (hk : 2<k) (hs : k<n)
    (hsl : (k:ℚ)-2≤(n:ℚ)-k) (x : Count3) (hx : UrnHull n x)
    (ha : x.p₀=target.p₀) (hb : x.p₁=target.p₁) (hc : 0≤x.p₃)
    (he : eval (slope n k) (offset n k) x=0)
    (y : Count3) (hy : UrnHull n y) : tv target x≤tv target y := by
  have h := slope_pos_bounds (n:ℚ) (k:ℚ)
    (by exact_mod_cast hk) (sub_pos.mpr (by exact_mod_cast hs)) hsl
  rw [tv_match_first _ _ _ (hull_mass n hn x hx) ha hb hc h.1,he,sub_zero]
  have hm : mass target=1 := by norm_num [mass,target]
  have hd := tv_dual _ _ target y h.1 h.2.1 h.2.2 hm (hull_mass n hn y hy)
  have he' := hull_supporting n k hn hk hs hsl y hy
  linarith


theorem weight_strict (w z : ℚ) (hw : 0<w) (hw' : w<1) (hz : z≠0) :
    w*z<(|z|+z)/2 := by
  rcases lt_or_gt_of_ne hz with h|h
  · rw [abs_of_neg h]
    nlinarith only [mul_neg_of_pos_of_neg hw h]
  · rw [abs_of_pos h]
    nlinarith only [mul_lt_mul_of_pos_right hw' h]

/-- The interior coordinates of a TV dual witness must match at equality. -/
theorem tight_tv_first (S B : ℚ) (x y : Count3)
    (hs : 1<S) (hb : 0<B) (hb' : B<1) (hx : mass x=1) (hy : mass y=1)
    (he : eval S B x-eval S B y = tv x y) :
    x.p₀=y.p₀ ∧ x.p₁=y.p₁ := by
  have hs0 : 0<S := by linarith
  have w0 : 0<1/S := by positivity
  have w0' : 1/S<1 := (div_lt_one hs0).mpr hs
  have w1 : 0<B/S := by positivity
  have w1' : B/S<1 := (div_lt_one hs0).mpr (by linarith)
  have h0 := weight_bound (1/S) (x.p₀-y.p₀) w0.le w0'.le
  have h1 := weight_bound (B/S) (x.p₁-y.p₁) w1.le w1'.le
  have h2 := weight_bound 1 (x.p₂-y.p₂) (by norm_num) (by norm_num)
  have h3 := weight_bound 0 (x.p₃-y.p₃) (by norm_num) (by norm_num)
  have hm : (x.p₀-y.p₀)+(x.p₁-y.p₁)+(x.p₂-y.p₂)+(x.p₃-y.p₃)=0 := by unfold mass at *; linarith
  have ea : eval S B x-eval S B y =
      (1/S)*(x.p₀-y.p₀)+(B/S)*(x.p₁-y.p₁)+1*(x.p₂-y.p₂)+0*(x.p₃-y.p₃) := by
    have hh := congrArg (fun z : ℚ => z/S) hm
    unfold eval
    field_simp [hs0.ne'] at *
    nlinarith only [hh]
  rw [ea] at he
  unfold tv at he
  constructor
  · by_contra hn
    have hh := weight_strict _ _ w0 w0' (sub_ne_zero.mpr hn)
    linarith only [hh,h1,h2,h3,he,hm]
  · by_contra hn
    have hh := weight_strict _ _ w1 w1' (sub_ne_zero.mpr hn)
    linarith only [h0,hh,h2,h3,he,hm]

/-- The optimal observed law is unique: mass and the dual equality
determine the two tail entries once the interior coordinates match. -/
theorem exact_hull_tv_unique (n k : ℕ) (hn : 3≤n) (hk : 2<k) (hs : k<n)
    (hsl : (k:ℚ)-2≤(n:ℚ)-k) (x : Count3) (hx : UrnHull n x)
    (ha : x.p₀=target.p₀) (hb : x.p₁=target.p₁) (hc : 0≤x.p₃)
    (he : eval (slope n k) (offset n k) x=0)
    (y : Count3) (hy : UrnHull n y) (htv : tv target y≤tv target x) :
    y=x := by
  let S := slope n k
  let B := offset n k
  have h := slope_pos_bounds (n:ℚ) (k:ℚ)
    (by exact_mod_cast hk) (sub_pos.mpr (by exact_mod_cast hs)) hsl
  have hm : mass target=1 := by norm_num [mass,target]
  have mx := hull_mass n hn x hx
  have my := hull_mass n hn y hy
  have hxE := tv_match_first S B x mx ha hb hc h.1
  have dy := tv_dual S B target y h.1 h.2.1 h.2.2 hm my
  have hyE : eval S B y ≤ 0 := hull_supporting n k hn hk hs hsl y hy
  have he' : eval S B x=0 := he
  have hY : eval S B y=0 := by linarith
  have hD : eval S B target-eval S B y=tv target y := by linarith
  obtain ⟨a,b⟩ := tight_tv_first S B target y h.1 h.2.1 h.2.2 hm my hD
  have q0 : y.p₀=x.p₀ := a.symm.trans ha.symm
  have q1 : y.p₁=x.p₁ := b.symm.trans hb.symm
  have Hmass : y.p₂+y.p₃=x.p₂+x.p₃ := by unfold mass at mx my; linarith
  have hSlope : S≠0 := by have hh : 1<S := h.1; linarith
  have Hcost : (S-1)*y.p₂-y.p₃=(S-1)*x.p₂-x.p₃ := by
    have zz : eval S B y=eval S B x := hY.trans he'.symm
    unfold eval at zz
    rw [q1] at zz
    field_simp [hSlope] at zz
    linarith
  have hmul : S*(y.p₂-x.p₂)=0 := by nlinarith only [Hmass,Hcost]
  have q2 := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hSlope)
  exact Count3.ext' q0 q1 q2 (by linarith)

def knotPoly (d s : ℚ) := 14*s^2+(42*d+28)*s-27*d*(d+1)

theorem knot_mass_identity (d s : ℚ) (h : knotPoly d s=0) :
    let x := raw (d+s+2) (s+1)
    14*(x.p₁+x.p₂+x.p₃)=23*x.p₁ := by
  dsimp
  have E : let x := raw (d+s+2) (s+1)
      14*(x.p₁+x.p₂+x.p₃)-23*x.p₁=(s+1)/6*knotPoly d s := by
    unfold raw c₂ c₃ knotPoly; dsimp; ring
  dsimp only at E
  rw [h,mul_zero] at E
  exact sub_eq_zero.mp E

theorem zero_urn (n : ℚ) (hn : c₃ n≠0) : scaled n 0 = ⟨1,0,0,0⟩ := by
  apply Count3.ext' <;> simp [scaled,raw,c₂,c₃, show n*(n-1)*(n-2)/6≠0 from hn]

theorem raw_ratio0 (n k : ℚ) (hk : 0<k) (ha : 1<n-k) :
    (raw n k).p₀ / (raw n k).p₁=(n-k-2)/(3*k) := by
  have h1 : n-k≠0 := by linarith
  have h2 : n-k-1≠0 := by linarith
  unfold raw c₂ c₃; dsimp
  field_simp [hk.ne',h1,h2]
  ring

theorem plateau_at_knot_strong (d s : ℕ) (hd : 3≤d) (hs : 2≤s)
    (hle : s≤d) (hle' : d≤2*s) (h : knotPoly d s=0) :
    let n := d+s+2
    ∃ x, UrnHull n x ∧ UrnHull (n-1) x ∧
      (∀ y, UrnHull n y → tv target x≤tv target y) ∧
      (∀ y, UrnHull (n-1) y → tv target x≤tv target y) ∧
      (∀ y, UrnHull n y → tv target y≤tv target x → y=x) ∧
      (∀ y, UrnHull (n-1) y → tv target y≤tv target x → y=x) := by
  let n : ℕ := d+s+2
  let k : ℕ := s+1
  let c := scaled n k
  let z := scaled n 0
  let w := (63/160:ℚ)/c.p₁
  let x := blend w c z
  have hn : 3≤n := by omega
  have hnk : k<n := by omega
  have hnk' : k<n-1 := by omega
  have hk : 2<k := by omega
  have hnq : (3:ℚ)<n := by exact_mod_cast (show 3<n by omega)
  have hkq : (2:ℚ)<k := by exact_mod_cast hk
  have e : (n:ℚ)=(d:ℚ)+s+2 := by simp [n]
  have ek : (k:ℚ)=(s:ℚ)+1 := by simp [k]
  have H : 1<(n:ℚ)-k := by
    have dd : (3:ℚ)≤d := by exact_mod_cast hd
    linarith
  have hp0 : 0<(n:ℚ)-k := by linarith
  have hp1 : 0<(n:ℚ)-k-1 := by linarith
  have hn0 : 0<(n:ℚ) := by linarith
  have hn1 : 0<(n:ℚ)-1 := by linarith
  have hn2 : 0<(n:ℚ)-2 := by linarith
  have hn3 : 0<(n:ℚ)-3 := by linarith
  have hk0 : 0<(k:ℚ) := by linarith
  have hk1 : 0<(k:ℚ)-1 := by linarith
  have hk2 : 0<(k:ℚ)-2 := by linarith
  have hcN : 0<c₃ n := by unfold c₃; positivity
  have hcn : 0<c₃ (n-1:ℕ) := by
    rw [Nat.cast_sub (by omega : 1≤n), Nat.cast_one]
    unfold c₃
    have hh1 : 0<(n:ℚ)-1-1 := by linarith
    have hh2 : 0<(n:ℚ)-1-2 := by linarith
    positivity
  have hcp : 0<c.p₁ := by unfold c scaled raw c₂; dsimp; positivity
  have hcp3 : 0≤c.p₃ := by unfold c scaled raw c₃; dsimp; positivity
  have hw : 0≤w := by dsimp [w]; positivity
  have rawI := knot_mass_identity (d:ℚ) (s:ℚ) h
  dsimp only at rawI
  rw [←e,←ek] at rawI
  have eqC : 14*(c.p₁+c.p₂+c.p₃)=23*c.p₁ := by
    unfold c scaled
    dsimp only
    field_simp [hcN.ne']
    linarith only [rawI]
  have mc : mass c=1 := scaled_mass n k hcN.ne'
  have b0 : c.p₀/c.p₁<(2:ℚ)/3 := by
    have hraw : 0 < (raw n k).p₁ := by unfold raw c₂; dsimp; positivity
    have RR := raw_ratio0 (n:ℚ) (k:ℚ) hk0 H
    have hh : (c.p₀/c.p₁) = (raw n k).p₀/(raw n k).p₁ := by
      unfold c scaled; dsimp only; field_simp [hraw.ne',hcN.ne']
    rw [hh,RR]
    have dk : (d:ℚ)≤2*(s:ℚ) := by exact_mod_cast hle'
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith only [dk,e,ek]
  have hwc : w*c.p₁=63/160 := by dsimp [w]; field_simp
  have rawBd : (1:ℚ)/c.p₁<(97:ℚ)/42 := by
    rw [div_lt_iff₀ hcp]
    have hb0 := (div_lt_iff₀ hcp).mp b0
    unfold mass at mc
    linarith
  have hw' : w≤1 := by
    have hpos := mul_lt_mul_of_pos_left rawBd (by norm_num : (0:ℚ)<63/160)
    have he : w=(63/160:ℚ)*(1/c.p₁) := by dsimp [w]; ring
    rw [he]
    linarith only [hpos]
  have ez : z=⟨1,0,0,0⟩ := zero_urn n hcN.ne'
  have ezy : scaled (n-1:ℕ) 0=z := by
    rw [zero_urn _ hcn.ne',ez]
  have hx1 : x.p₁=target.p₁ := by simp [x,blend,ez,target,hwc]
  have hx3 : 0≤x.p₃ := by simpa [x,blend,ez] using mul_nonneg hw hcp3
  have hx0 : x.p₀=target.p₀ := by
    have ha : w*(c.p₁+c.p₂+c.p₃)= (207:ℚ)/320 := by
      have q := congrArg (fun a : ℚ => w*a) eqC
      nlinarith only [q,hwc]
    unfold mass at mc
    have q := congrArg (fun a : ℚ => w*a) mc
    dsimp [x,blend,target]
    rw [show z.p₀=1 by rw [ez]]
    nlinarith only [q,ha]
  have hCn : UrnHull n c := scaled_mem_urnHull (by omega)
  have hZn : UrnHull n z := scaled_mem_urnHull (j := 0) (Nat.zero_le n)
  have hxn : UrnHull n x := UrnHull.mix w c z hw hw' hCn hZn
  have hkN : (k:ℚ)-2≤(n:ℚ)-k := by
    have hh : (s:ℚ)≤d := by exact_mod_cast hle
    linarith
  have hkn : (k:ℚ)-2≤((n-1:ℕ):ℚ)-k := by
    rw [Nat.cast_sub (by omega : 1≤n), Nat.cast_one]
    have hh : (s:ℚ)≤d := by exact_mod_cast hle
    linarith
  have eN : eval (slope n k) (offset n k) x=0 := by
    dsimp only [x]
    rw [eval_blend,
      (urn_supporting n k k hn hk hnk hkN).2 (Or.inr (Or.inr rfl)),ez]
    simp [eval]
  let u : ℚ := (k:ℚ)/n
  have hu : 0≤u := by dsimp [u]; positivity
  have hu' : u≤1 := (div_le_one hn0).mpr (by exact_mod_cast hnk.le)
  have del : c = blend u (scaled (n-1:ℕ) (k-1:ℕ)) (scaled (n-1:ℕ) k) := by
    dsimp [c,u]
    exact delete_uniform n k (by omega) (by omega) hnk
  have hcn' : UrnHull (n-1) c := by
    rw [del]
    exact UrnHull.mix u _ _ hu hu' (scaled_mem_urnHull (by omega)) (scaled_mem_urnHull (by omega))
  have hzn' : UrnHull (n-1) z := by
    rw [←ezy]; exact scaled_mem_urnHull (j := 0) (Nat.zero_le (n - 1))
  have hxn' : UrnHull (n-1) x := UrnHull.mix w c z hw hw' hcn' hzn'
  have en : eval (slope (n-1:ℕ) k) (offset (n-1:ℕ) k) x=0 := by
    have hnn : 3≤n-1 := by omega
    dsimp only [x]
    rw [eval_blend, ez,del,eval_blend,
      (urn_supporting (n-1) k (k-1) hnn hk hnk' hkn).2 (Or.inr (Or.inl (by omega))),
      (urn_supporting (n-1) k k hnn hk hnk' hkn).2 (Or.inr (Or.inr rfl))]
    simp [eval]
  exact ⟨x,hxn,hxn',fun y hy => exact_hull_tv n k hn hk hnk hkN x hxn hx0 hx1 hx3 eN y hy,
    fun y hy => exact_hull_tv (n-1) k (by omega) hk hnk' hkn x hxn' hx0 hx1 hx3 en y hy,
    fun y hy ht => exact_hull_tv_unique n k hn hk hnk hkN x hxn hx0 hx1 hx3 eN y hy ht,
    fun y hy ht => exact_hull_tv_unique (n-1) k (by omega) hk hnk' hkn x hxn' hx0 hx1 hx3 en y hy ht⟩

end D5.S3.Combinatorics.FacialRandomEmbeddings.UrnThreeSamplePlateaus

namespace D5.S3.Combinatorics.FacialRandomEmbeddings.UrnThreeSamplePlateaus

open D5.S3.Combinatorics.FacialRandomEmbeddings.UrnStrictConvexity

theorem orbit_bounds (i : ℕ) :
    3≤(pellKnot i).1 ∧ 2≤(pellKnot i).2 ∧
    (pellKnot i).2≤(pellKnot i).1 ∧ (pellKnot i).1≤2*(pellKnot i).2 := by
  cases i with
  | zero => decide
  | succ i => simp only [pellKnot]; omega

/-- The very same law is the unique optimizer in both ambient hulls. -/
theorem unbounded_unique_tv_plateaus (bound : ℕ) :
    ∃ n x, bound≤n ∧ UrnHull n x ∧ UrnHull (n-1) x ∧
      (∀ y, UrnHull n y → tv target x≤tv target y) ∧
      (∀ y, UrnHull (n-1) y → tv target x≤tv target y) ∧
      (∀ y, UrnHull n y → tv target y≤tv target x → y=x) ∧
      (∀ y, UrnHull (n-1) y → tv target y≤tv target x → y=x) := by
  let ds := pellKnot bound
  obtain ⟨hd,hs,hp,hq⟩ := orbit_bounds bound
  have e : knotPoly ds.1 ds.2=0 := pell_zero bound
  obtain ⟨x,hx⟩ := plateau_at_knot_strong ds.1 ds.2 hd hs hp hq e
  exact ⟨ds.1+ds.2+2,x,knotAmbient_ge bound,hx⟩

/-- The supporting cubic vanishes at exactly the three exposed rows. -/
theorem urn_supporting_exact (n k j : ℕ) (hn : 3≤n) (hk : 2<k) (hs : k<n)
    (hsl : (k:ℚ)-2≤(n:ℚ)-k) :
    eval (slope n k) (offset n k) (scaled n j) = 0 ↔
      j=0 ∨ j+1=k ∨ j=k := by
  have hnq : (3:ℚ)≤n := by exact_mod_cast hn
  have hkq : (2:ℚ)<k := by exact_mod_cast hk
  have hp : 0<(n:ℚ)-k := sub_pos.mpr (by exact_mod_cast hs)
  have hp' : 0<(n:ℚ)-k+1 := by linarith
  have hs0 : 0<slope n k := by have h := (slope_pos_bounds n k hkq hp hsl).1; linarith
  have hn0 : 0<(n:ℚ) := by linarith
  have hn1 : 0<(n:ℚ)-1 := by linarith
  have hn2 : 0<(n:ℚ)-2 := by linarith
  have hnc : 0<c₃ n := by unfold c₃; positivity
  constructor
  · intro h
    have hh := normalized_chord_slack n k j hnc.ne' hp.ne' hp'.ne' hs0.ne'
    rw [h, neg_zero] at hh
    have hz : (j:ℚ)*((j:ℚ)-k)*((j:ℚ)-k+1)=0 := by
      have hzero := hh.symm
      simp only [div_eq_zero_iff,mul_eq_zero,
        hs0.ne',hnc.ne', hp.ne',hp'.ne',hn1.ne',hn2.ne',show (6:ℚ)≠0 by decide,or_false] at hzero ⊢
      exact hzero
    rcases mul_eq_zero.mp hz with h|h
    · rcases mul_eq_zero.mp h with h|h
      · left; exact_mod_cast h
      · right; right
        exact_mod_cast sub_eq_zero.mp h
    · right; left
      have ht : (j:ℚ)+1=k := by linarith
      exact_mod_cast ht
  · exact (urn_supporting n k j hn hk hs hsl).2

open scoped BigOperators in
def urnWeighted (n : ℕ) (w : ℕ → ℚ) : Count3 :=
  let J := Finset.range (n+1)
  ⟨∑ j ∈ J, w j*(scaled n j).p₀, ∑ j ∈ J, w j*(scaled n j).p₁,
   ∑ j ∈ J, w j*(scaled n j).p₂, ∑ j ∈ J, w j*(scaled n j).p₃⟩

open scoped BigOperators in
theorem eval_urnWeighted (n : ℕ) (S B : ℚ) (w : ℕ → ℚ) :
    eval S B (urnWeighted n w) = ∑ j ∈ Finset.range (n+1), w j*eval S B (scaled n j) := by
  unfold eval urnWeighted
  dsimp only
  simp only [Finset.mul_sum, ←Finset.sum_add_distrib, ←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring

/-- Every ambient mixture touching the exposed face uses only its three
physical occupancy counts; no hidden positive weights can cancel. -/
theorem exposed_weights_iff (n k : ℕ) (hn : 3≤n) (hk : 2<k) (hs : k<n)
    (hsl : (k:ℚ)-2≤(n:ℚ)-k) (w : ℕ → ℚ) (hw : ∀ j≤n, 0≤w j) :
    eval (slope n k) (offset n k) (urnWeighted n w) = 0 ↔
      ∀ j≤n, ¬(j=0 ∨ j+1=k ∨ j=k) → w j=0 := by
  rw [eval_urnWeighted]
  have hnp (j : ℕ) (hj : j∈Finset.range (n+1)) :
      w j*eval (slope n k) (offset n k) (scaled n j)≤0 := by
    exact mul_nonpos_of_nonneg_of_nonpos (hw j (by have z := Finset.mem_range.mp hj; omega))
      (urn_supporting n k j hn hk hs hsl).1
  rw [Finset.sum_eq_zero_iff_of_nonpos hnp]
  constructor
  · intro h j hj hnotsup
    have he := h j (Finset.mem_range.mpr (by omega))
    rcases mul_eq_zero.mp he with hzero|hval
    · exact hzero
    · exact False.elim (hnotsup ((urn_supporting_exact n k j hn hk hs hsl).mp hval))
  · intro h j hj
    by_cases hm : j=0 ∨ j+1=k ∨ j=k
    · rw [(urn_supporting_exact n k j hn hk hs hsl).mpr hm, mul_zero]
    · rw [h j (by have z := Finset.mem_range.mp hj; omega) hm,zero_mul]

/-- Exact determinant: the zero row and the two adjacent positive counts
are affinely independent in the two coordinates measured by the TV dual. -/
theorem exposed_minor_raw (n k : ℚ) :
    (raw n (k-1)).p₁ * (c₃ n-(raw n k).p₀) -
      (raw n k).p₁ * (c₃ n-(raw n (k-1)).p₀) =
      k*(k-1)*(n-k)*(n-2)*(3*n-k-1)/12 := by
  unfold raw c₂ c₃
  dsimp
  ring

theorem exposed_minor_pos (n k : ℚ) (hn : 3≤n) (hk : 2<k) (hk' : k<n) :
    (scaled n (k-1)).p₁ * (1-(scaled n k).p₀) -
      (scaled n k).p₁ * (1-(scaled n (k-1)).p₀) > 0 := by
  have hn0 : 0<n := by linarith
  have hn1 : 0<n-1 := by linarith
  have hn2 : 0<n-2 := by linarith
  have hnC : 0<c₃ n := by unfold c₃; positivity
  have hk0 : 0<k := by linarith
  have hk1 : 0<k-1 := by linarith
  have hd : 0<n-k := by linarith
  have hf : 0<3*n-k-1 := by linarith
  have e := exposed_minor_raw n k
  have h :
      (scaled n (k-1)).p₁ * (1-(scaled n k).p₀) -
        (scaled n k).p₁ * (1-(scaled n (k-1)).p₀) =
        (k*(k-1)*(n-k)*(n-2)*(3*n-k-1)/12)/(c₃ n)^2 := by
    unfold scaled
    dsimp only
    field_simp [hnC.ne']
    nlinarith only [e]
  rw [h]
  positivity

open scoped BigOperators in
theorem exposed_sum (n k : ℕ) (hk : 2<k) (hkn : k≤n)
    (w f : ℕ → ℚ) (hw : ∀ j≤n, ¬(j=0 ∨ j+1=k ∨ j=k) → w j=0) :
    (∑ j ∈ Finset.range (n+1), w j*f j) =
      w 0*f 0+w (k-1)*f (k-1)+w k*f k := by
  let K : Finset ℕ := {0,k-1,k}
  have hsub : K⊆Finset.range (n+1) := by
    intro a ha
    simp only [K,Finset.mem_insert,Finset.mem_singleton] at ha
    apply Finset.mem_range.mpr
    rcases ha with (rfl|rfl|rfl) <;> omega
  have he := Finset.sum_subset (f := fun j => w j*f j) hsub (fun j hj hjn => by
    have hnr : ¬(j=0 ∨ j+1=k ∨ j=k) := by
      intro h
      apply hjn
      simp only [K,Finset.mem_insert,Finset.mem_singleton]
      rcases h with (rfl|h|rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr rfl)
    have hj' := Finset.mem_range.mp hj
    rw [hw j (by omega) hnr,zero_mul])
  rw [←he]
  have h0 : 0≠k-1 := by omega
  have h1 : 0≠k := by omega
  have h2 : k-1≠k := by omega
  simp [K,h0,h1,h2,add_assoc]

open scoped BigOperators in
/-- A normalized finite mixture on the exposed face is identifiable from
its actual observed law, not merely up to some choice of ambient weights. -/
theorem exposed_mixture_identifiable (n k : ℕ) (hn : 3≤n) (hk : 2<k) (hs : k<n)
    (hsl : (k:ℚ)-2≤(n:ℚ)-k) (w v : ℕ → ℚ)
    (hw : ∀ j≤n, 0≤w j) (hv : ∀ j≤n, 0≤v j)
    (mw : (∑ j ∈ Finset.range (n+1), w j)=1)
    (mv : (∑ j ∈ Finset.range (n+1), v j)=1)
    (hwface : eval (slope n k) (offset n k) (urnWeighted n w)=0)
    (same : urnWeighted n w=urnWeighted n v) :
    ∀ j≤n, w j=v j := by
  have sw := (exposed_weights_iff n k hn hk hs hsl w hw).mp hwface
  have sv := (exposed_weights_iff n k hn hk hs hsl v hv).mp (same ▸ hwface)
  have qw := exposed_sum n k hk hs.le w (fun _ => 1) sw
  have qv := exposed_sum n k hk hs.le v (fun _ => 1) sv
  simp only [mul_one,mw,mv] at qw qv
  have hq : (3:ℚ)≤n := by exact_mod_cast hn
  have hn0 : 0<(n:ℚ) := by linarith
  have hn1 : 0<(n:ℚ)-1 := by linarith
  have hn2 : 0<(n:ℚ)-2 := by linarith
  have hC : 0<c₃ n := by unfold c₃; positivity
  have hz : scaled (n:ℚ) 0 = ⟨1,0,0,0⟩ := zero_urn _ hC.ne'
  let q := scaled (n:ℚ) ((k-1:ℕ):ℚ)
  let r := scaled (n:ℚ) (k:ℚ)
  have h₀ := congrArg Count3.p₀ same
  have h₁ := congrArg Count3.p₁ same
  change (∑ j ∈ Finset.range (n+1), w j*(scaled n j).p₀) =
    (∑ j ∈ Finset.range (n+1), v j*(scaled n j).p₀) at h₀
  change (∑ j ∈ Finset.range (n+1), w j*(scaled n j).p₁) =
    (∑ j ∈ Finset.range (n+1), v j*(scaled n j).p₁) at h₁
  rw [exposed_sum n k hk hs.le w _ sw,exposed_sum n k hk hs.le v _ sv] at h₀ h₁
  simp only [Nat.cast_zero,hz,mul_one,mul_zero,zero_add] at h₀ h₁
  change w 0+w (k-1)*q.p₀+w k*r.p₀=v 0+v (k-1)*q.p₀+v k*r.p₀ at h₀
  change w (k-1)*q.p₁+w k*r.p₁=v (k-1)*q.p₁+v k*r.p₁ at h₁
  let A := w (k-1)-v (k-1)
  let B := w k-v k
  have e₀ : A*(1-q.p₀)+B*(1-r.p₀)=0 := by dsimp [A,B]; nlinarith only [h₀,qw,qv]
  have e₁ : A*q.p₁+B*r.p₁=0 := by dsimp [A,B]; linarith only [h₁]
  let D := q.p₁*(1-r.p₀)-r.p₁*(1-q.p₀)
  have Dpos : 0<D := by
    have hh := exposed_minor_pos (n:ℚ) (k:ℚ) hq
      (by exact_mod_cast hk) (by exact_mod_cast hs)
    dsimp [D,q,r]
    rw [Nat.cast_sub (by omega : 1≤k),Nat.cast_one]
    exact hh
  have eA : A*D=0 := by
    dsimp [D]
    linear_combination (1-r.p₀)*e₁-r.p₁*e₀
  have eB : B*D=0 := by
    dsimp [D]
    linear_combination q.p₁*e₀-(1-q.p₀)*e₁
  have eqa : w (k-1)=v (k-1) := sub_eq_zero.mp ((mul_eq_zero.mp eA).resolve_right Dpos.ne')
  have eqb : w k=v k := sub_eq_zero.mp ((mul_eq_zero.mp eB).resolve_right Dpos.ne')
  have eqz : w 0=v 0 := by linarith
  intro j hj
  by_cases hj' : j=0 ∨ j+1=k ∨ j=k
  · rcases hj' with (rfl|h|rfl)
    · exact eqz
    · have e : j=k-1 := by omega
      rw [e]; exact eqa
    · exact eqb
  · rw [sw j hj hj',sv j hj hj']

#print axioms exposed_mixture_identifiable

#print axioms exposed_weights_iff
#print axioms exposed_minor_pos

#print axioms unbounded_unique_tv_plateaus
#print axioms literal_scaled
#print axioms delete_uniform

end D5.S3.Combinatorics.FacialRandomEmbeddings.UrnThreeSamplePlateaus
namespace D5.S3.Combinatorics.FacialRandomEmbeddings.UrnThreeSamplePlateaus.FourPellRays

def unitStep (z : ℤ × ℤ) : ℤ × ℤ :=
  (1574*z.1+15015*z.2, 165*z.1+1574*z.2)

def backStep (z : ℤ × ℤ) : ℤ × ℤ :=
  (1574*z.1-15015*z.2, 1574*z.2-165*z.1)

def ray (seed : ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => seed
  | n+1 => unitStep (ray seed n)

def IsSeed (x y : ℤ) : Prop :=
  (x=23 ∧ (y=2 ∨ y= -2)) ∨ (x=296 ∧ (y=31 ∨ y= -31))

def Residue (x : ℤ) : Prop := x % 39 = 23 ∨ x % 39 = 10

lemma inverse_step (z : ℤ × ℤ) : unitStep (backStep z) = z := by
  apply Prod.ext <;> simp only [unitStep,backStep] <;> ring

lemma back_norm (z : ℤ × ℤ) :
    (backStep z).1^2-91*(backStep z).2^2 = z.1^2-91*z.2^2 := by
  simp only [backStep]
  ring

lemma back_residue {x y : ℤ} (hr : Residue x) : Residue (backStep (x,y)).1 := by
  rcases hr with hr | hr
  · right
    change (1574*x-15015*y)%39=10
    omega
  · left
    change (1574*x-15015*y)%39=23
    omega

lemma small_seeds (x y : ℤ) (hx : 0 < x) (hy₁ : -38 ≤ y) (hy₂ : y ≤ 38)
    (hn : x^2-91*y^2=165) (hr : Residue x) : IsSeed x y := by
  have hy : y.natAbs ≤ 38 := by omega
  have hxn : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hx.le
  have hsq : x.toNat^2 = 165 + 91*y.natAbs^2 := by
    have hab : ((y.natAbs : ℤ)^2) = y^2 := by
      rcases le_total 0 y with h | h
      · have h' : (y.natAbs : ℤ) = y := by omega
        rw [h']
      · have h' : (y.natAbs : ℤ) = -y := by omega
        rw [h']; ring
    apply Int.ofNat_inj.mp
    push_cast
    push_cast at hab
    rw [hxn,hab]
    linarith only [hn]
  have hsqrt : Nat.sqrt (165+91*y.natAbs^2) = x.toNat := by
    rw [← hsq,Nat.sqrt_eq']
  have hf : x.toNat=16 ∧ y.natAbs=1 ∨ x.toNat=23 ∧ y.natAbs=2 ∨
      x.toNat=68 ∧ y.natAbs=7 ∨ x.toNat=296 ∧ y.natAbs=31 := by
    revert hsqrt hsq
    generalize y.natAbs = z at hy ⊢
    intro hsq hs
    rw [← hs] at hsq ⊢
    interval_cases z <;> revert hsq <;> decide +kernel
  unfold Residue at hr
  unfold IsSeed
  omega

lemma back_step_decreases (x y : ℤ) (hx : 0 < x) (hy : 38 < y)
    (hn : x^2-91*y^2=165) :
    0 < (backStep (x,y)).1 ∧ -38 ≤ (backStep (x,y)).2 ∧
      (backStep (x,y)).2 < y := by
  change 0 < 1574*x-15015*y ∧ -38 ≤ 1574*y-165*x ∧ 1574*y-165*x < y
  have hy₀ : 0 ≤ y := by omega
  have hp₁ : (1574*x)^2-(15015*y)^2 = y^2*91+408783540 := by
    linear_combination 2477476*hn
  have hp₂ : (165*x)^2-(1573*y)^2 = 3146*y^2+4492125 := by
    linear_combination 27225*hn
  have hp₃ : (1574*y+38)^2-(165*x)^2 = y^2+119624*y-4490681 := by
    linear_combination -27225*hn
  have H₁ : 0 < 1574*x-15015*y := by
    by_contra! h
    have k := mul_nonneg (show 0 ≤ 15015*y-1574*x by omega)
      (show 0 ≤ 15015*y+1574*x by omega)
    nlinarith only [hp₁,k,sq_nonneg y]
  have H₂ : -38 ≤ 1574*y-165*x := by
    by_contra! h
    have k := mul_nonneg (show 0 ≤ 165*x-(1574*y+38) by omega)
      (show 0 ≤ 165*x+(1574*y+38) by omega)
    nlinarith only [hp₃,k,sq_nonneg y,hy]
  have H₃ : 1574*y-165*x < y := by
    by_contra! h
    have k := mul_nonneg (show 0 ≤ 1573*y-165*x by omega)
      (show 0 ≤ 1573*y+165*x by omega)
    nlinarith only [hp₂,k,sq_nonneg y]
  exact ⟨H₁,H₂,H₃⟩

/-- Integer descent gives the complete list of reduced seed orbits, without
sqrt(91), real logarithms, or uniqueness of a fundamental Pell unit. -/
theorem four_seed_descent (x y : ℤ) (hx : 0 < x) (hy : -38 ≤ y)
    (hn : x^2-91*y^2=165) (hr : Residue x) :
    ∃ u v n, IsSeed u v ∧ ray (u,v) n = (x,y) := by
  let P := fun a : ℕ => ∀ x y : ℤ, y.toNat = a → 0 < x → -38 ≤ y →
    x^2-91*y^2=165 → Residue x → ∃ u v n, IsSeed u v ∧ ray (u,v) n = (x,y)
  have hall : ∀ a, P a := by
    intro a
    induction a using Nat.strong_induction_on with
    | h a ih =>
      intro x y ha hx hy hn hr
      by_cases hy₂ : y≤38
      · exact ⟨x,y,0,small_seeds x y hx hy hy₂ hn hr,rfl⟩
      · have hu := back_step_decreases x y hx (by omega) hn
        let z := backStep (x,y)
        have hsmall : z.2.toNat < a := by have hlt : z.2 < y := hu.2.2; omega
        have hnorm : z.1^2-91*z.2^2=165 := (back_norm (x,y)).trans hn
        have hres : Residue z.1 := back_residue hr
        obtain ⟨u,v,n,hs,he⟩ := ih z.2.toNat hsmall z.1 z.2 rfl hu.1 hu.2.1 hnorm hres
        exact ⟨u,v,n+1,hs,by rw [ray,he]; exact inverse_step (x,y)⟩
  exact hall y.toNat x y rfl hx hy hn hr

lemma ray_residue (u v : ℤ) (hs : IsSeed u v) (n : ℕ) :
    (ray (u,v) n).1 % 39 = if n%2=0 then 23 else 10 := by
  induction n with
  | zero =>
    rcases hs with (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> norm_num [ray]
  | succ n ih =>
    simp only [ray, unitStep]
    split at ih <;> split <;> omega

/-- Physical knots x≡23 (mod 39), y≥0 lie on one of four explicit rays
with even unit exponent. The formalized part is integer orbit necessity. -/
theorem four_even_rays (x y : ℤ) (hx : 0 < x) (hy : 0 ≤ y)
    (hn : x^2-91*y^2=165) (hr : x%39=23) :
    ∃ u v n, IsSeed u v ∧ ray (u,v) (2*n) = (x,y) := by
  obtain ⟨u,v,n,hs,he⟩ := four_seed_descent x y hx (by omega) hn (Or.inl hr)
  have hh := ray_residue u v hs n
  rw [he,hr] at hh
  have hn' : n=2*(n/2) := by split at hh <;> omega
  exact ⟨u,v,n/2,hs,by rwa [← hn']⟩

#print axioms four_even_rays


lemma ray_norm (u v : ℤ) (n : ℕ) :
    (ray (u,v) n).1^2-91*(ray (u,v) n).2^2 = u^2-91*v^2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ray]
    simp only [unitStep]
    linear_combination ih

/-- The arithmetic knot condition of the urn chord is exactly exhausted
by the four even unit rays, for the actual integer parameters d and s. -/
theorem knot_iff_four_rays (d s : ℕ) :
    knotPoly d s=0 ↔
      ∃ u v n, IsSeed u v ∧ ray (u,v) (2*n) = (39*(d:ℤ)+23,2*(s:ℤ)+3*(d:ℤ)+2) := by
  have hid : (39*(d:ℤ)+23)^2-91*(2*(s:ℤ)+3*(d:ℤ)+2)^2 =
      165-26*(14*(s:ℤ)^2+(42*(d:ℤ)+28)*(s:ℤ)-27*(d:ℤ)*((d:ℤ)+1)) := by ring
  constructor
  · intro h
    unfold knotPoly at h
    have h' : (14*(s:ℤ)^2+(42*(d:ℤ)+28)*(s:ℤ)-27*(d:ℤ)*((d:ℤ)+1))=0 := by
      exact_mod_cast h
    exact four_even_rays _ _ (by omega) (by omega) (by rw [hid,h']; ring) (by omega)
  · rintro ⟨u,v,n,hs,he⟩
    have h := ray_norm u v (2*n)
    rw [he] at h
    have hseed : u^2-91*v^2=165 := by
      rcases hs with ⟨rfl, rfl | rfl⟩ | ⟨rfl,rfl | rfl⟩ <;> norm_num
    simp only at h
    rw [hid,hseed] at h
    unfold knotPoly
    have h' : (14*(s:ℤ)^2+(42*(d:ℤ)+28)*(s:ℤ)-27*(d:ℤ)*((d:ℤ)+1))=0 := by omega
    exact_mod_cast h'

#print axioms knot_iff_four_rays

end D5.S3.Combinatorics.FacialRandomEmbeddings.UrnThreeSamplePlateaus.FourPellRays
