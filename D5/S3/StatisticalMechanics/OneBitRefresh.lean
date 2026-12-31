/- GID: D5/S3/StatisticalMechanics/OneBitRefresh
   generality: G
   mirror-B: D5/B/S3/StatisticalMechanics/OneBitRefresh
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Finite reversible refreshes guarantee a pointwise lower bound on logarithmic reward with arbitrarily small shortfall. -/

import D5.S3.StatisticalMechanics.OneBitImprovement
import Batteries.Tactic.OpenPrivate
import D5.S3.StatisticalMechanics.FiniteStateWorkCapacityRefutation
import Mathlib.Tactic.Module
import D5.S3.StatisticalMechanics.OneBitTransport
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod

/-! Finite reversible refreshes guarantee a pointwise lower bound on logarithmic reward with arbitrarily small shortfall.
Part of the finite-time construction for trureturing-research #495 and
trureturing-requests #4432, based on Merhav, arXiv:2611.33984v1, §7.3. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open D5.S3.StatisticalMechanics.OneBitImprovement
open D5.S3.StatisticalMechanics.OneBitTransport

open scoped BigOperators

namespace D5.S3.StatisticalMechanics.OneBitRefresh

variable {α : Type*} [Fintype α]

/-- The scalar logarithmic estimate, including the zero-mass case. -/
private theorem kl_term_le_sq_div_add_sub
    {x y d : ℝ} (hx : 0 ≤ x) (hd : 0 < d) (hy : d ≤ y) :
    x * Real.log (x / y) ≤ (x - y) ^ 2 / d + (x - y) := by
  have hy' : 0 < y := lt_of_lt_of_le hd hy
  have hquad : (x - y) ^ 2 / y ≤ (x - y) ^ 2 / d :=
    div_le_div_of_nonneg_left (sq_nonneg (x - y)) hd hy
  have hlog : x * Real.log (x / y) ≤ x * (x / y - 1) := by
    rcases hx.eq_or_lt with h | h
    · subst x
      simp
    · exact mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos h hy')) hx
  calc
    x * Real.log (x / y) ≤ x * (x / y - 1) := hlog
    _ = (x - y) ^ 2 / y + (x - y) := by
      field_simp [hy'.ne']
      <;> ring
    _ ≤ (x - y) ^ 2 / d + (x - y) :=
      add_le_add_left hquad _

/-- Relative entropy is bounded by the squared Euclidean distance
divided by a positive lower bound on the reference probabilities. -/
private theorem finite_kl_le_sum_sq_div
    (p q : α → ℝ) {d : ℝ}
    (hp : ∀ i, 0 ≤ p i)
    (hp_sum : ∑ i, p i = 1)
    (hq_sum : ∑ i, q i = 1)
    (hd : 0 < d)
    (hq : ∀ i, d ≤ q i) :
    (∑ i, p i * Real.log (p i / q i)) ≤
      ∑ i, (p i - q i) ^ 2 / d := by
  calc
    (∑ i, p i * Real.log (p i / q i)) ≤
        ∑ i, ((p i - q i) ^ 2 / d + (p i - q i)) := by
      exact Finset.sum_le_sum fun i _ =>
        kl_term_le_sq_div_add_sub (hp i) hd (hq i)
    _ = ∑ i, (p i - q i) ^ 2 / d := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        hp_sum, hq_sum, sub_self, add_zero]

/-- Every coordinate of a finite probability vector is at most one. -/
private theorem prob_coord_le_one
    (p : α → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hp_sum : ∑ i, p i = 1) (i : α) :
    p i ≤ 1 := by
  calc
    p i ≤ ∑ j, p j :=
      Finset.single_le_sum (f := p) (fun j _ => hp j)
        (Finset.mem_univ i)
    _ = 1 := hp_sum

/-- The squared Euclidean distance between arbitrary probability
vectors is at most two, with no positivity requirement on their support. -/
private theorem prob_sum_sq_sub_le_two
    (p q : α → ℝ)
    (hp : ∀ i, 0 ≤ p i)
    (hq : ∀ i, 0 ≤ q i)
    (hp_sum : ∑ i, p i = 1)
    (hq_sum : ∑ i, q i = 1) :
    (∑ i, (p i - q i) ^ 2) ≤ 2 := by
  calc
    (∑ i, (p i - q i) ^ 2) ≤ ∑ i, (p i + q i) := by
      apply Finset.sum_le_sum
      intro i _
      have hp1 := prob_coord_le_one p hp hp_sum i
      have hq1 := prob_coord_le_one q hq hq_sum i
      nlinarith [mul_nonneg (hp i) (hq i),
        mul_nonneg (hp i) (sub_nonneg.mpr hp1),
        mul_nonneg (hq i) (sub_nonneg.mpr hq1)]
    _ = 2 := by
      rw [Finset.sum_add_distrib, hp_sum, hq_sum]
      ring

/-- A single interpolation step whose displacement is the endpoint
displacement divided by the number of steps. -/
private theorem finite_kl_interpolation_step_le
    (p q u v : α → ℝ) {d n : ℝ}
    (hp : ∀ i, 0 ≤ p i)
    (hp_sum : ∑ i, p i = 1)
    (hq_sum : ∑ i, q i = 1)
    (hd : 0 < d)
    (hq : ∀ i, d ≤ q i)
    (hu : ∀ i, 0 ≤ u i)
    (hv : ∀ i, 0 ≤ v i)
    (hu_sum : ∑ i, u i = 1)
    (hv_sum : ∑ i, v i = 1)
    (hstep : ∀ i, p i - q i = (u i - v i) / n) :
    (∑ i, p i * Real.log (p i / q i)) ≤ 2 / (n ^ 2 * d) := by
  calc
    (∑ i, p i * Real.log (p i / q i)) ≤
        ∑ i, (p i - q i) ^ 2 / d :=
      finite_kl_le_sum_sq_div p q hp hp_sum hq_sum hd hq
    _ = ∑ i, (u i - v i) ^ 2 / (n ^ 2 * d) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hstep i, div_pow]
      ring
    _ = (∑ i, (u i - v i) ^ 2) / (n ^ 2 * d) := by
      rw [Finset.sum_div]
    _ ≤ 2 / (n ^ 2 * d) :=
      div_le_div_of_nonneg_right
        (prob_sum_sq_sub_le_two u v hu hv hu_sum hv_sum)
        (mul_nonneg (sq_nonneg _) hd.le)

open Finset Real

/-- A one-sided logarithmic estimate on the interval `[d, ∞)`. -/
private theorem interpolation_log_sub_le
    {x y d : ℝ} (hd : 0 < d) (hx : d ≤ x) (hy : d ≤ y) :
    Real.log x - Real.log y ≤ |x - y| / d := by
  have hx' : 0 < x := lt_of_lt_of_le hd hx
  have hy' : 0 < y := lt_of_lt_of_le hd hy
  calc
    Real.log x - Real.log y = Real.log (x / y) :=
      (Real.log_div hx'.ne' hy'.ne').symm
    _ ≤ x / y - 1 := Real.log_le_sub_one_of_pos (div_pos hx' hy')
    _ = (x - y) / y := by
      rw [sub_div, div_self hy'.ne']
    _ ≤ |x - y| / y :=
      div_le_div_of_nonneg_right (le_abs_self _) hy'.le
    _ ≤ |x - y| / d :=
      div_le_div_of_nonneg_left (abs_nonneg _) hd hy

/-- The logarithm is `1/d`-Lipschitz above a positive lower bound `d`. -/
private theorem interpolation_abs_log_sub_le
    {x y d : ℝ} (hd : 0 < d) (hx : d ≤ x) (hy : d ≤ y) :
    |Real.log x - Real.log y| ≤ |x - y| / d := by
  apply abs_le.mpr
  constructor
  · have h := interpolation_log_sub_le hd hy hx
    rw [abs_sub_comm y x] at h
    linarith
  · exact interpolation_log_sub_le hd hx hy

/-- Consecutive interpolation energies differ by at most `1/(n*d)`. -/
private theorem interpolation_abs_energy_sub_le
    {x y d : ℝ} {n : ℕ}
    (hd : 0 < d) (hx : d ≤ x) (hy : d ≤ y)
    (hstep : |x - y| ≤ 1 / (n : ℝ)) :
    |(-Real.log x) - (-Real.log y)| ≤ 1 / ((n : ℝ) * d) := by
  calc
    |(-Real.log x) - (-Real.log y)| = |Real.log x - Real.log y| := by
      rw [neg_sub_neg, abs_sub_comm]
    _ ≤ |x - y| / d := interpolation_abs_log_sub_le hd hx hy
    _ ≤ (1 / (n : ℝ)) / d :=
      div_le_div_of_nonneg_right hstep hd.le
    _ = 1 / ((n : ℝ) * d) := by ring

/-- The outgoing marginal differs from the equilibrium law by at most
`2 * exp (-T)` in the unnormalized ℓ¹ distance. -/
private theorem interpolation_marginal_l1_le
    (prev pi mu : α → ℝ) (T : ℝ)
    (hprev : ∀ b, 0 ≤ prev b)
    (hpi : ∀ b, 0 ≤ pi b)
    (hprev_sum : ∑ b, prev b = 1)
    (hpi_sum : ∑ b, pi b = 1)
    (hmu : ∀ b, mu b =
      Real.exp (-T) * prev b + (1 - Real.exp (-T)) * pi b) :
    ∑ b, |mu b - pi b| ≤ 2 * Real.exp (-T) := by
  have hexp : 0 ≤ Real.exp (-T) := (Real.exp_pos _).le
  calc
    ∑ b, |mu b - pi b|
        = ∑ b, Real.exp (-T) * |prev b - pi b| := by
          apply Finset.sum_congr rfl
          intro b _
          rw [hmu b]
          have heq :
              Real.exp (-T) * prev b + (1 - Real.exp (-T)) * pi b - pi b =
                Real.exp (-T) * (prev b - pi b) := by ring
          rw [heq, abs_mul, abs_of_nonneg hexp]
    _ ≤ ∑ b, Real.exp (-T) * (prev b + pi b) := by
      apply Finset.sum_le_sum
      intro b _
      apply mul_le_mul_of_nonneg_left _ hexp
      rw [abs_le]
      constructor <;> linarith [hprev b, hpi b]
    _ = 2 * Real.exp (-T) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, hprev_sum, hpi_sum]
      ring

/-- Absolute error in replacing the outgoing marginal by equilibrium
in a single interpolation energy increment. -/
private theorem interpolation_step_error_le
    (prev pi piNext mu : α → ℝ) (T d : ℝ) (n : ℕ)
    (hd : 0 < d)
    (hprev : ∀ b, 0 ≤ prev b)
    (hprev_sum : ∑ b, prev b = 1)
    (hpi_sum : ∑ b, pi b = 1)
    (hpi : ∀ b, d ≤ pi b)
    (hpiNext : ∀ b, d ≤ piNext b)
    (hstep : ∀ b, |pi b - piNext b| ≤ 1 / (n : ℝ))
    (hmu : ∀ b, mu b =
      Real.exp (-T) * prev b + (1 - Real.exp (-T)) * pi b) :
    |∑ b, (mu b - pi b) *
      ((-Real.log (pi b)) - (-Real.log (piNext b)))| ≤
        2 * Real.exp (-T) / ((n : ℝ) * d) := by
  have hl1 : ∑ b, |mu b - pi b| ≤ 2 * Real.exp (-T) :=
    interpolation_marginal_l1_le prev pi mu T hprev
      (fun b => hd.le.trans (hpi b)) hprev_sum hpi_sum hmu
  have hbound : 0 ≤ 1 / ((n : ℝ) * d) := by positivity
  calc
    |∑ b, (mu b - pi b) *
        ((-Real.log (pi b)) - (-Real.log (piNext b)))|
        ≤ ∑ b, |(mu b - pi b) *
          ((-Real.log (pi b)) - (-Real.log (piNext b)))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ b, |mu b - pi b| * (1 / ((n : ℝ) * d)) := by
      apply Finset.sum_le_sum
      intro b _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        (interpolation_abs_energy_sub_le hd (hpi b) (hpiNext b) (hstep b))
        (abs_nonneg _)
    _ = (∑ b, |mu b - pi b|) * (1 / ((n : ℝ) * d)) := by
      rw [Finset.sum_mul]
    _ ≤ (2 * Real.exp (-T)) * (1 / ((n : ℝ) * d)) :=
      mul_le_mul_of_nonneg_right hl1 hbound
    _ = 2 * Real.exp (-T) / ((n : ℝ) * d) := by ring

/-- The same error estimate expressed as a difference of expectations. -/
private theorem interpolation_step_expectation_error_le
    (prev pi piNext mu : α → ℝ) (T d : ℝ) (n : ℕ)
    (hd : 0 < d)
    (hprev : ∀ b, 0 ≤ prev b)
    (hprev_sum : ∑ b, prev b = 1)
    (hpi_sum : ∑ b, pi b = 1)
    (hpi : ∀ b, d ≤ pi b)
    (hpiNext : ∀ b, d ≤ piNext b)
    (hstep : ∀ b, |pi b - piNext b| ≤ 1 / (n : ℝ))
    (hmu : ∀ b, mu b =
      Real.exp (-T) * prev b + (1 - Real.exp (-T)) * pi b) :
    |(∑ b, mu b * ((-Real.log (pi b)) - (-Real.log (piNext b)))) -
      (∑ b, pi b * ((-Real.log (pi b)) - (-Real.log (piNext b))))| ≤
        2 * Real.exp (-T) / ((n : ℝ) * d) := by
  rw [← Finset.sum_sub_distrib]
  simp only [← sub_mul]
  exact interpolation_step_error_le prev pi piNext mu T d n hd hprev
    hprev_sum hpi_sum hpi hpiNext hstep hmu

/-- A single finite-time refresh suffices for a quantitative comparison of
consecutive logarithmic energies, uniformly in the incoming block. -/
private theorem refresh_gap
    [DecidableEq α] (p q u v : α → ℝ) (T d : ℝ) (n : ℕ)
    (hp_sum : ∑ b, p b = 1) (hq_sum : ∑ b, q b = 1)
    (hd : 0 < d) (hp : ∀ b, d ≤ p b) (hq : ∀ b, d ≤ q b)
    (hu : ∀ b, 0 ≤ u b) (hv : ∀ b, 0 ≤ v b)
    (hu_sum : ∑ b, u b = 1) (hv_sum : ∑ b, v b = 1)
    (hstep : ∀ b, p b - q b = (u b - v b) / (n : ℝ)) (x : α) :
    -(2 / ((n : ℝ) ^ 2 * d) + 2 * Real.exp (-T) / ((n : ℝ) * d)) ≤
      ∑ y, (Real.exp (-T) * (if x = y then 1 else 0) + (1 - Real.exp (-T)) * p y) *
        (-Real.log (p y) - -Real.log (q y)) := by
  have hδ (b : α) : |p b - q b| ≤ 1 / (n : ℝ) := by
    rw [hstep, abs_div, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    exact abs_sub_le_iff.mpr ⟨by linarith [prob_coord_le_one u hu hu_sum b, hv b],
      by linarith [prob_coord_le_one v hv hv_sum b, hu b]⟩
  let μ := fun y => Real.exp (-T) * (if x = y then 1 else 0) + (1 - Real.exp (-T)) * p y
  have he := interpolation_step_expectation_error_le
    (fun y => if x = y then 1 else 0) p q μ T d n hd
    (by intro b; split <;> simp) (by simp) hp_sum hp hq hδ (fun _ => rfl)
  have hk := finite_kl_interpolation_step_le p q u v
    (fun b => hd.le.trans (hp b)) hp_sum hq_sum hd hq hu hv hu_sum hv_sum hstep
  have hneg : (∑ y, p y * (-Real.log (p y) - -Real.log (q y))) =
      -(∑ y, p y * Real.log (p y / q y)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Real.log_div (hd.trans_le (hp b)).ne' (hd.trans_le (hq b)).ne']
    ring
  rw [hneg] at he
  dsimp only [μ] at he
  linarith only [hk, (abs_le.mp he).1]

end D5.S3.StatisticalMechanics.OneBitRefresh

open scoped BigOperators

namespace D5.S3.StatisticalMechanics.OneBitRefresh

variable {B : Type*} [Fintype B]

/-- The uniform law on a finite alphabet. -/
noncomputable def uniformLaw (B : Type*) [Fintype B] : B → ℝ :=
  fun _ => 1 / (Fintype.card B : ℝ)

/-- The affine interpolation from `pi` to the uniform law. -/
noncomputable def interpolation (pi : B → ℝ) (n i : ℕ) (b : B) : ℝ :=
  (1 - (i : ℝ) / (n : ℝ)) * pi b +
    ((i : ℝ) / (n : ℝ)) * uniformLaw B b

private theorem interpolation_zero (pi : B → ℝ) (n : ℕ) :
    interpolation pi n 0 = pi := by
  funext b
  simp [interpolation]

private theorem interpolation_end (pi : B → ℝ) {n : ℕ} (hn : 0 < n) :
    interpolation pi n n = uniformLaw B := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  funext b
  simp [interpolation, div_self hn']

/-- The displacement identity holds even beyond the interpolation interval. -/
private theorem interpolation_sub_succ (pi : B → ℝ) (n i : ℕ) (b : B) :
    interpolation pi n i b - interpolation pi n (i + 1) b =
      (pi b - uniformLaw B b) / (n : ℝ) := by
  unfold interpolation
  rw [Nat.cast_add, Nat.cast_one]
  ring

/-- Any common lower bound on the endpoints persists along the segment. -/
private theorem interpolation_floor (pi : B → ℝ) {d : ℝ}
    (hpi : ∀ b, d ≤ pi b)
    (hu : ∀ b, d ≤ uniformLaw B b)
    {n i : ℕ} (hn : 0 < n) (hi : i ≤ n) (b : B) :
    d ≤ interpolation pi n i b := by
  have hn' : (0 : ℝ) < n := by positivity
  have hi' : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast hi
  have ht : 0 ≤ (i : ℝ) / (n : ℝ) := by positivity
  have ht' : (i : ℝ) / (n : ℝ) ≤ 1 :=
    (div_le_iff₀ hn').mpr (by simpa using hi')
  calc
    d = (1 - (i : ℝ) / (n : ℝ)) * d +
        ((i : ℝ) / (n : ℝ)) * d := by ring
    _ ≤ interpolation pi n i b :=
      add_le_add
        (mul_le_mul_of_nonneg_left (hpi b) (sub_nonneg.mpr ht'))
        (mul_le_mul_of_nonneg_left (hu b) ht)

variable [Nonempty B]

private theorem uniformLaw_pos (b : B) : 0 < uniformLaw B b := by
  have hcard : 0 < Fintype.card B := Fintype.card_pos
  unfold uniformLaw
  positivity

private theorem uniformLaw_sum (B : Type*) [Fintype B] [Nonempty B] :
    ∑ b : B, uniformLaw B b = 1 := by
  have hcard : 0 < Fintype.card B := Fintype.card_pos
  have hcard' : (Fintype.card B : ℝ) ≠ 0 := by positivity
  unfold uniformLaw
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    one_div, mul_inv_cancel₀ hcard']

/-- The affine extension has total mass one at every natural index. -/
private theorem interpolation_sum (pi : B → ℝ)
    (hpi_sum : ∑ b, pi b = 1) (n i : ℕ) :
    ∑ b, interpolation pi n i b = 1 := by
  unfold interpolation
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    hpi_sum, uniformLaw_sum B]
  ring

/-- A single positive floor for both endpoints, independent of the mesh. -/
private theorem exists_common_endpoint_floor (pi : B → ℝ)
    (hpi : ∀ b, 0 < pi b) :
    ∃ d : ℝ, 0 < d ∧ (∀ b, d ≤ pi b) ∧
      (∀ b, d ≤ uniformLaw B b) := by
  obtain ⟨b₀, _, hb₀⟩ :=
    Finset.exists_min_image (Finset.univ : Finset B) pi
      Finset.univ_nonempty
  refine ⟨min (pi b₀) (uniformLaw B b₀),
    lt_min (hpi b₀) (uniformLaw_pos b₀), ?_, ?_⟩
  · intro b
    exact (min_le_left _ _).trans (hb₀ b (Finset.mem_univ b))
  · intro b
    exact min_le_right (pi b₀) (uniformLaw B b₀)

private theorem exists_stage_count_and_time (d η : ℝ) (hd : 0 < d) (hη : 0 < η) :
    ∃ (n : ℕ) (T : ℝ), 0 < n ∧ 0 ≤ T ∧
      (n : ℝ) * (2 / ((n : ℝ) ^ 2 * d) +
        2 * Real.exp (-T) / ((n : ℝ) * d)) ≤ η := by
  obtain ⟨n, hn⟩ := exists_nat_gt (4 / (η * d))
  have hden : 0 < η * d := mul_pos hη hd
  have hnR : 0 < (n : ℝ) :=
    lt_trans (by positivity : (0 : ℝ) < 4 / (η * d)) hn
  have hnN : 0 < n := by exact_mod_cast hnR
  have hnOne : (1 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt hnN)
  refine ⟨n, Real.log (n : ℝ), hnN, Real.log_nonneg hnOne, ?_⟩
  have hexp : Real.exp (-Real.log (n : ℝ)) = (n : ℝ)⁻¹ := by
    rw [Real.exp_neg, Real.exp_log hnR]
  have hbound : 4 < (n : ℝ) * (η * d) :=
    (div_lt_iff₀ hden).mp hn
  rw [hexp]
  calc
    (n : ℝ) * (2 / ((n : ℝ) ^ 2 * d) +
        2 * (n : ℝ)⁻¹ / ((n : ℝ) * d)) =
        4 / ((n : ℝ) * d) := by
          field_simp [hnR.ne', hd.ne'] <;> ring
    _ ≤ η := by
      apply (div_le_iff₀ (mul_pos hnR hd)).mpr
      linarith only [hbound]

end D5.S3.StatisticalMechanics.OneBitRefresh

namespace D5.S3.StatisticalMechanics.OneBitRefresh

open scoped Matrix Matrix.Norms.Operator

variable {X : Type*} [Fintype X] [DecidableEq X]

open private exp_smul_idempotent_real from D5.S3.StatisticalMechanics.FiniteStateWorkCapacityRefutation

private theorem exp_smul_sub_one_of_idempotent (K : Matrix X X ℝ)
    (hK : K * K = K) (t : ℝ) :
    NormedSpace.exp (t • (K - 1)) =
      Real.exp (-t) • (1 : Matrix X X ℝ) + (1 - Real.exp (-t)) • K := by
  have hid : IsIdempotentElem K := hK
  have hsmul : t • (K - 1) = (-t) • (1 - K) := by module
  rw [hsmul, exp_smul_idempotent_real _ hid.one_sub]
  module

open D5.S3.StatisticalMechanics.FiniteStateWorkCapacityRefutation
open scoped BigOperators Matrix.Norms.Operator

noncomputable section

variable {B : Type*} [Fintype B] [DecidableEq B]

def gibbsRefreshKernel (p : B → ℝ) :
    Matrix (B × Fin 1) (B × Fin 1) ℝ :=
  Matrix.of fun _ y => p y.1

def gibbsRefreshEnergy (p : B → ℝ) (x : B × Fin 1) : ℝ :=
  -Real.log (p x.1)

def gibbsRefreshRates (p : B → ℝ) :
    Matrix (B × Fin 1) (B × Fin 1) ℝ :=
  gibbsRefreshKernel p - 1

@[simp]
private theorem gibbsRefreshKernel_apply (p : B → ℝ) (x y : B × Fin 1) :
    gibbsRefreshKernel p x y = p y.1 := by
  rfl

private theorem gibbsRefreshKernel_rowSum (p : B → ℝ) (hsum : ∑ b, p b = 1)
    (x : B × Fin 1) :
    ∑ y, gibbsRefreshKernel p x y = 1 := by
  rw [Fintype.sum_prod_type]
  simp [Fin.sum_univ_one, hsum]

private theorem gibbsRefreshKernel_idempotent (p : B → ℝ)
    (hsum : ∑ b, p b = 1) :
    gibbsRefreshKernel p * gibbsRefreshKernel p = gibbsRefreshKernel p := by
  ext x y
  rw [Matrix.mul_apply]
  calc
    _ = ∑ z : B × Fin 1, gibbsRefreshKernel p x z * p y.1 := by
      rfl
    _ = (∑ z, gibbsRefreshKernel p x z) * p y.1 := by
      rw [Finset.sum_mul]
    _ = gibbsRefreshKernel p x y := by
      rw [gibbsRefreshKernel_rowSum p hsum x, one_mul,
        gibbsRefreshKernel_apply]

private theorem gibbsRefreshEnergy_exp_neg (p : B → ℝ) (hp : ∀ b, 0 < p b)
    (x : B × Fin 1) :
    Real.exp (-gibbsRefreshEnergy p x) = p x.1 := by
  rw [gibbsRefreshEnergy, neg_neg, Real.exp_log (hp x.1)]

private theorem gibbsRefreshRates_apply (p : B → ℝ) (x y : B × Fin 1) :
    gibbsRefreshRates p x y = p y.1 - (if x = y then 1 else 0) := by
  rw [gibbsRefreshRates, Matrix.sub_apply, gibbsRefreshKernel_apply,
    Matrix.one_apply]

private theorem gibbsRefreshRates_offDiagonal (p : B → ℝ)
    (x y : B × Fin 1) (hxy : x ≠ y) :
    gibbsRefreshRates p x y = p y.1 := by
  simp [gibbsRefreshRates_apply, hxy]

private theorem gibbsRefreshRates_offDiagonal_pos (p : B → ℝ)
    (hp : ∀ b, 0 < p b) (x y : B × Fin 1) (hxy : x ≠ y) :
    0 < gibbsRefreshRates p x y := by
  rw [gibbsRefreshRates_offDiagonal p x y hxy]
  exact hp y.1

private theorem gibbsRefreshRates_rowSum_zero (p : B → ℝ)
    (hsum : ∑ b, p b = 1) (x : B × Fin 1) :
    ∑ y, gibbsRefreshRates p x y = 0 := by
  simp only [gibbsRefreshRates, Matrix.sub_apply, Finset.sum_sub_distrib]
  rw [gibbsRefreshKernel_rowSum p hsum x]
  simp [Matrix.one_apply]

private theorem gibbsRefreshRates_balance (p : B → ℝ) (hp : ∀ b, 0 < p b)
    (x y : B × Fin 1) :
    gibbsRefreshRates p x y * Real.exp (-gibbsRefreshEnergy p x) =
      gibbsRefreshRates p y x * Real.exp (-gibbsRefreshEnergy p y) := by
  by_cases hxy : x = y
  · subst y
    rfl
  · rw [gibbsRefreshRates_offDiagonal p x y hxy,
      gibbsRefreshRates_offDiagonal p y x (Ne.symm hxy),
      gibbsRefreshEnergy_exp_neg p hp x,
      gibbsRefreshEnergy_exp_neg p hp y, mul_comm]

def gibbsRefreshGenerator (p : B → ℝ) (hp : ∀ b, 0 < p b)
    (hsum : ∑ b, p b = 1) : Generator (B × Fin 1) where
  rates := gibbsRefreshRates p
  energy := gibbsRefreshEnergy p
  offDiagonal_nonneg := fun x y hxy =>
    (gibbsRefreshRates_offDiagonal_pos p hp x y hxy).le
  rowSum_zero := gibbsRefreshRates_rowSum_zero p hsum
  balance := gibbsRefreshRates_balance p hp

@[simp]
private theorem gibbsRefreshGenerator_rates (p : B → ℝ) (hp : ∀ b, 0 < p b)
    (hsum : ∑ b, p b = 1) :
    (gibbsRefreshGenerator p hp hsum).rates = gibbsRefreshKernel p - 1 := by
  rfl

private theorem gibbsRefreshGenerator_exp (p : B → ℝ) (hp : ∀ b, 0 < p b)
    (hsum : ∑ b, p b = 1) (t : ℝ) :
    NormedSpace.exp (t • (gibbsRefreshGenerator p hp hsum).rates) =
      Real.exp (-t) • (1 : Matrix (B × Fin 1) (B × Fin 1) ℝ) +
        (1 - Real.exp (-t)) • gibbsRefreshKernel p := by
  rw [gibbsRefreshGenerator_rates]
  exact exp_smul_sub_one_of_idempotent (gibbsRefreshKernel p)
    (gibbsRefreshKernel_idempotent p hsum) t

private theorem gibbsRefreshGenerator_cycle_kernel (p : B → ℝ)
    (hp : ∀ b, 0 < p b) (hsum : ∑ b, p b = 1)
    (t : ℝ) (ht : 0 ≤ t) :
    ((gibbsRefreshGenerator p hp hsum).cycle t ht).kernel =
      Real.exp (-t) • (1 : Matrix (B × Fin 1) (B × Fin 1) ℝ) +
        (1 - Real.exp (-t)) • gibbsRefreshKernel p := by
  exact gibbsRefreshGenerator_exp p hp hsum t

private theorem gibbsRefreshGenerator_cycle_kernel_apply (p : B → ℝ)
    (hp : ∀ b, 0 < p b) (hsum : ∑ b, p b = 1)
    (t : ℝ) (ht : 0 ≤ t) (x y : B × Fin 1) :
    ((gibbsRefreshGenerator p hp hsum).cycle t ht).kernel x y =
      Real.exp (-t) * (if x = y then 1 else 0) +
        (1 - Real.exp (-t)) * p y.1 := by
  rw [gibbsRefreshGenerator_cycle_kernel
    p hp hsum t ht]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, gibbsRefreshKernel_apply]

end

end D5.S3.StatisticalMechanics.OneBitRefresh

namespace D5.S3.StatisticalMechanics.OneBitRefresh

open scoped BigOperators

variable {B R Stage : Type*}
  [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R]

/-- Summing a refresh row against a continuation preserves the memory coordinate. -/
private theorem refresh_row_sum_apply
    (P : B × R → B × R → ℝ) (p : B → ℝ) (T : ℝ)
    (x : B) (u : R)
    (hrow : ∀ y v, P (x, u) (y, v) =
      if u = v then
        Real.exp (-T) * (if x = y then 1 else 0) +
          (1 - Real.exp (-T)) * p y
      else 0)
    (F : B × R → ℝ) :
    (∑ z, P (x, u) z * F z) =
      ∑ y, (Real.exp (-T) * (if x = y then 1 else 0) +
        (1 - Real.exp (-T)) * p y) * F (y, u) := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro y _
  simp [hrow, ite_mul]

/-- A refresh row has total mass one. -/
private theorem refresh_block_row_mass
    (p : B → ℝ) (T : ℝ) (hp_sum : ∑ y, p y = 1) (x : B) :
    (∑ y, (Real.exp (-T) * (if x = y then 1 else 0) +
      (1 - Real.exp (-T)) * p y)) = 1 := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp_sum]
  simp

/-- One Bellman step for the finite-time interpolation cascade.
The memory potential is arbitrary and is carried through unchanged. -/
private theorem refresh_bellman_step
    (P : Stage → B × R → B × R → ℝ)
    (E : Stage → B × R → ℝ)
    (r : Stage) (p : ℕ → B → ℝ) (a b : B → ℝ)
    (T d M err : ℝ) (n i : ℕ) (φ : R → ℝ)
    (hi : i < n)
    (hp_sum : ∑ y, p i y = 1)
    (hq_sum : ∑ y, p (i + 1) y = 1)
    (hd : 0 < d)
    (hp : ∀ y, d ≤ p i y)
    (hq : ∀ y, d ≤ p (i + 1) y)
    (ha : ∀ y, 0 ≤ a y)
    (hb : ∀ y, 0 ≤ b y)
    (ha_sum : ∑ y, a y = 1)
    (hb_sum : ∑ y, b y = 1)
    (hstep : ∀ y, p i y - p (i + 1) y = (a y - b y) / (n : ℝ))
    (herr : 2 / ((n : ℝ) ^ 2 * d) +
      2 * Real.exp (-T) / ((n : ℝ) * d) ≤ err)
    (hE : ∀ z, E r z = -Real.log (p i z.1))
    (x : B) (u : R)
    (hrow : ∀ y v, P r (x, u) (y, v) =
      if u = v then
        Real.exp (-T) * (if x = y then 1 else 0) +
          (1 - Real.exp (-T)) * p i y
      else 0) :
    let V : ℕ → B × R → ℝ := fun j z =>
      Real.log M + Real.log (p j z.1) -
        ((n - j : ℕ) : ℝ) * err - φ z.2
    V i (x, u) ≤ beforeStage P E r (V (i + 1)) (x, u) := by
  let V : ℕ → B × R → ℝ := fun j z =>
    Real.log M + Real.log (p j z.1) -
      ((n - j : ℕ) : ℝ) * err - φ z.2
  change V i (x, u) ≤ beforeStage P E r (V (i + 1)) (x, u)
  let w : B → ℝ := fun y =>
    Real.exp (-T) * (if x = y then 1 else 0) +
      (1 - Real.exp (-T)) * p i y
  let Δ : B → ℝ := fun y =>
    -Real.log (p i y) - -Real.log (p (i + 1) y)
  have hw : ∑ y, w y = 1 :=
    refresh_block_row_mass (p i) T hp_sum x
  have hgap : -err ≤ ∑ y, w y * Δ y := by
    exact le_trans (neg_le_neg herr)
      (refresh_gap (p i) (p (i + 1)) a b T d n
        hp_sum hq_sum hd hp hq ha hb ha_sum hb_sum hstep x)
  have hcount :
      ((n - i : ℕ) : ℝ) = ((n - (i + 1) : ℕ) : ℝ) + 1 := by
    have hnat : n - i = n - (i + 1) + 1 := by
      rw [← Nat.sub_sub, Nat.sub_add_cancel (Nat.sub_pos_of_lt hi)]
    exact_mod_cast hnat
  have hpay (y : B) :
      E r (y, u) - E r (x, u) + V (i + 1) (y, u) =
        (V i (x, u) + err) + Δ y := by
    rw [hE, hE]
    dsimp only [V, Δ]
    rw [hcount]
    ring
  have hvalue :
      beforeStage P E r (V (i + 1)) (x, u) =
        (V i (x, u) + err) + ∑ y, w y * Δ y := by
    unfold beforeStage
    rw [refresh_row_sum_apply (P r) (p i) T x u hrow
      (fun z => E r z - E r (x, u) + V (i + 1) z)]
    change (∑ y, w y * (E r (y, u) - E r (x, u) + V (i + 1) (y, u))) =
      (V i (x, u) + err) + ∑ y, w y * Δ y
    simp only [hpay, mul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, hw, one_mul, ← Finset.sum_mul, hw, one_mul]
  rw [hvalue]
  linarith only [hgap]

end D5.S3.StatisticalMechanics.OneBitRefresh

noncomputable section

namespace D5.S3.StatisticalMechanics.OneBitRefresh

open D5.S3.StatisticalMechanics.FiniteStateWorkCapacityRefutation
open scoped Matrix.Norms.Operator

variable {B : Type*} [Fintype B] [DecidableEq B] [Nonempty B]

/-- The suffix consists only of singleton-memory generators. Its parameters
do not depend on the incoming state, the prefix generator or the terminal
potential. -/
theorem exists_refresh_tail (π : B → ℝ) (hπ : ∀ b, 0 < π b) (hs : ∑ b, π b = 1)
    (η : ℝ) (hη : 0 < η) :
    ∃ (n : ℕ) (T : ℝ) (H : Fin n → Generator (B × Fin 1)), 0 < n ∧ 0 ≤ T ∧
      ∀ (R : Type) [Fintype R] [DecidableEq R]
        (P : Fin (n+1) → B × R → B × R → ℝ)
        (E : Fin (n+1) → B × R → ℝ),
        (∀ i : Fin n, ∀ x y, 0 ≤ P i.succ x y) →
        (∀ i : Fin n, ∀ z, E i.succ z = (H i).energy (z.1, 0)) →
        (∀ i : Fin n, ∀ x u y v, P i.succ (x,u) (y,v) =
          if u = v then
            NormedSpace.exp (T • (H i).rates) (x, 0) (y, 0)
          else 0) →
        ∀ φ : R → ℝ, ∀ z : B × R,
          Real.log (Fintype.card B : ℝ) + Real.log (π z.1) - η - φ z.2 ≤
            (List.ofFn (fun i : Fin n => i.succ)).foldr
              (beforeStage P E) (fun w => -φ w.2) z := by
  obtain ⟨d, hd, hp, hu⟩ := exists_common_endpoint_floor π hπ
  obtain ⟨n, T, hn, hT, herr⟩ := exists_stage_count_and_time d η hd hη
  let p := interpolation π n
  let err := 2 / ((n : ℝ)^2 * d) + 2 * Real.exp (-T) / ((n : ℝ) * d)
  have hfloor (i : ℕ) (hi : i ≤ n) (b : B) : d ≤ p i b :=
    interpolation_floor π hp hu hn hi b
  have hpos (i : Fin n) (b : B) : 0 < p i.val b :=
    hd.trans_le (hfloor i.val i.isLt.le b)
  have hsum (i : ℕ) : ∑ y, p i y = 1 := interpolation_sum π hs n i
  let H := fun i : Fin n => gibbsRefreshGenerator (p i.val) (hpos i) (hsum i.val)
  refine ⟨n, T, H, hn, hT, ?_⟩
  intro R _ _ P E hP henergy hkernel φ z
  let M := (Fintype.card B : ℝ)
  let V := fun j : ℕ => fun w : B × R =>
    Real.log M + Real.log (p j w.1) - ((n - j : ℕ) : ℝ) * err - φ w.2
  have hE (i : Fin n) (x : B × R) : E i.succ x = -Real.log (p i.val x.1) := by
    exact henergy i x
  have hrow (i : Fin n) (x : B) (u : R) (y : B) (v : R) :
      P i.succ (x,u) (y,v) =
        if u = v then Real.exp (-T) * (if x = y then 1 else 0) +
          (1 - Real.exp (-T)) * p i.val y else 0 := by
    refine (hkernel i x u y v).trans ?_
    refine congrArg (fun z : ℝ => if u = v then z else 0) ?_
    have ha := gibbsRefreshGenerator_cycle_kernel_apply (p i.val) (hpos i)
      (hsum i.val) T hT (x,0) (y,0)
    simp only [Prod.mk.injEq, eq_self, and_true] at ha
    exact ha
  have hstep (i : Fin n) (w : B × R) :
      V i.val w ≤ beforeStage P E i.succ (V (i.val + 1)) w :=
    refresh_bellman_step P E i.succ p π (uniformLaw B) T d M err n i.val φ
      i.isLt (hsum _) (hsum _) hd (hfloor _ i.isLt.le) (hfloor _ i.isLt)
      (fun b => (hπ b).le) (fun b => (uniformLaw_pos b).le)
      hs (uniformLaw_sum B) (interpolation_sub_succ π n i.val)
      le_rfl (hE i) w.1 w.2 (hrow i w.1 w.2)
  have hv := bellman_le_foldr_ofFn P E (fun i : Fin n => i.succ) V hP hstep z
  have hvn : V n = fun w : B × R => -φ w.2 := by
    funext w
    simp [V, p, M, interpolation_end π hn, uniformLaw, Real.log_inv]
  rw [hvn] at hv
  refine le_trans ?_ hv
  simp only [V, p, M, err, interpolation_zero, Nat.sub_zero]
  linarith only [herr]

end D5.S3.StatisticalMechanics.OneBitRefresh
end
