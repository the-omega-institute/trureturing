/- GID: D5/S3/Analytic/Probability/AdaptiveTranscriptFisher
   generality: G
   mirror-B: D5/B/S3/Analytic/Probability/AdaptiveTranscriptFisher
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact finite feedback Fisher information and a two-point prefix-overlap deficit. -/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Fisher information of finite adaptive transcripts -/

set_option autoImplicit false

noncomputable section

open Filter
open scoped BigOperators Filter Topology

namespace D5.S3.Analytic.Probability.AdaptiveTranscriptFisher

universe u v w

variable {M : Type u} {O : M → Type v}

/-- The extensions list exactly the possible prefix/outcome pairs. Outcome alphabets
may vary with the measurement. The choice takes only the round and its observed prefix. -/
structure FeedbackPolicy (M : Type u) (O : M → Type v) where
  History : ℕ → Type w
  historyFintype : ∀ n, Fintype (History n)
  choose : ∀ n, History n → M
  empty : History 0 ≃ Unit
  extend : ∀ n, (Σ h : History n, O (choose n h)) ≃ History (n + 1)

instance (P : FeedbackPolicy.{u, v, w} M O) (n : ℕ) : Fintype (P.History n) :=
  P.historyFintype n

variable [∀ m, Fintype (O m)]

/-- Regularity of the actual outcome curves in the observed parameter, locally
at the point where Fisher information is evaluated. -/
structure RegularAt (law : (m : M) → ℝ → O m → ℝ) (θ : ℝ) : Prop where
  nonnegative : ∀ m x, ∀ᶠ t in 𝓝 θ, 0 ≤ law m t x
  sum_one : ∀ m, (fun t => ∑ x, law m t x) =ᶠ[𝓝 θ] fun _ => 1
  differentiable : ∀ m x, DifferentiableAt ℝ (fun t => law m t x) θ

/-- The log-mass score on positive mass, extended by zero at zero mass. -/
private def score {ι : Type*} (p : ℝ → ι → ℝ) (θ : ℝ) (x : ι) : ℝ :=
  deriv (fun t => p t x) θ / p θ x

/-- Finite classical Fisher information in the parameter of the supplied curve. -/
def fisher {ι : Type*} [Fintype ι] (p : ℝ → ι → ℝ) (θ : ℝ) : ℝ :=
  ∑ x, (deriv (fun t => p t x) θ) ^ 2 / p θ x

private theorem fisher_eq_score {ι : Type*} [Fintype ι] (p : ℝ → ι → ℝ) (θ : ℝ) :
    fisher p θ = ∑ x, p θ x * (score p θ x) ^ 2 := by
  unfold fisher score
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : p θ x = 0
  · simp [h]
  · field_simp [h]

variable (P : FeedbackPolicy.{u, v, w} M O) (law : (m : M) → ℝ → O m → ℝ)

/-- The actual prefix mass curve, formed by multiplying the outcome laws along
the common policy. The empty prefix has mass one. -/
def prefixMass : (n : ℕ) → ℝ → P.History n → ℝ
  | 0, _, _ => 1
  | n + 1, t, next =>
    let prev := (P.extend n).symm next
    prefixMass n t prev.1 * law (P.choose n prev.1) t prev.2

omit [∀ m, Fintype (O m)] in
@[simp] theorem prefixMass_extend (n : ℕ) (t : ℝ) (h : P.History n)
    (x : O (P.choose n h)) :
    prefixMass P law (n + 1) t (P.extend n ⟨h, x⟩) =
      prefixMass P law n t h * law (P.choose n h) t x := by
  exact congrArg
    (fun previous : Σ h : P.History n, O (P.choose n h) =>
      prefixMass P law n t previous.1 * law (P.choose n previous.1) t previous.2)
    ((P.extend n).symm_apply_apply ⟨h, x⟩)

private theorem sum_extended (n : ℕ) (f : P.History (n + 1) → ℝ) :
    (∑ next, f next) = ∑ h, ∑ x, f (P.extend n ⟨h, x⟩) := by
  let : ∀ h : P.History n, Fintype (O (P.choose n h)) := fun _ => inferInstance
  calc
    _ = ∑ z : (Σ h : P.History n, O (P.choose n h)), f (P.extend n z) :=
      (Equiv.sum_comp (P.extend n) f).symm
    _ = _ := Fintype.sum_sigma _

private theorem prefixMass_nonneg {θ : ℝ} (reg : RegularAt law θ) (n : ℕ) :
    ∀ h, 0 ≤ prefixMass P law n θ h := by
  induction n with
  | zero =>
      intro h
      exact zero_le_one
  | succ n ih =>
      intro next
      obtain ⟨⟨h, x⟩, rfl⟩ := (P.extend n).surjective next
      rw [prefixMass_extend]
      exact mul_nonneg (ih h) ((reg.nonnegative (P.choose n h) x).self_of_nhds)

/-- Summing over the next outcome gives the preceding prefix mass near the parameter. -/
theorem prefixMass_marginal {θ : ℝ} (reg : RegularAt law θ) (n : ℕ)
    (h : P.History n) :
    (fun t => ∑ x, prefixMass P law (n + 1) t (P.extend n ⟨h, x⟩)) =ᶠ[𝓝 θ]
      fun t => prefixMass P law n t h := by
  filter_upwards [reg.sum_one (P.choose n h)] with t hsum
  change (∑ x, law (P.choose n h) t x) = 1 at hsum
  simp only [prefixMass_extend, ← Finset.mul_sum, hsum, mul_one]

private theorem prefixMass_eventually_sum_one {θ : ℝ} (reg : RegularAt law θ) (n : ℕ) :
    (fun t => ∑ h, prefixMass P law n t h) =ᶠ[𝓝 θ] fun _ => 1 := by
  induction n with
  | zero =>
      refine Filter.Eventually.of_forall fun t => ?_
      change (∑ h, prefixMass P law 0 t h) = 1
      rw [← Equiv.sum_comp P.empty.symm (prefixMass P law 0 t)]
      simp only [prefixMass, Fintype.sum_unique]
  | succ n ih =>
      have hm : ∀ᶠ t in 𝓝 θ, ∀ h : P.History n,
          (∑ x, prefixMass P law (n + 1) t (P.extend n ⟨h, x⟩)) =
            prefixMass P law n t h :=
        Filter.eventually_all.mpr (prefixMass_marginal P law reg n)
      filter_upwards [ih, hm] with t ht hmarginal
      rw [sum_extended P n]
      simpa only [hmarginal] using ht

private theorem prefixMass_sum_one {θ : ℝ} (reg : RegularAt law θ) (n : ℕ) :
    (∑ h, prefixMass P law n θ h) = 1 :=
  (prefixMass_eventually_sum_one P law reg n).eq_of_nhds

private theorem prefixMass_differentiableAt {θ : ℝ} (reg : RegularAt law θ) (n : ℕ) :
    ∀ h : P.History n, DifferentiableAt ℝ (fun t => prefixMass P law n t h) θ := by
  induction n with
  | zero =>
      intro h
      simpa only [prefixMass] using (differentiableAt_const (x := θ) (1 : ℝ))
  | succ n ih =>
      intro next
      obtain ⟨⟨h, x⟩, rfl⟩ := (P.extend n).surjective next
      simp_rw [prefixMass_extend]
      exact (ih h).mul (reg.differentiable (P.choose n h) x)

private theorem weighted_prefixScore_extend {θ : ℝ} (reg : RegularAt law θ)
    (n : ℕ) (h : P.History n) (x : O (P.choose n h)) :
    prefixMass P law (n + 1) θ (P.extend n ⟨h, x⟩) *
        (score (prefixMass P law (n + 1)) θ (P.extend n ⟨h, x⟩)) ^ 2 =
      prefixMass P law n θ h * law (P.choose n h) θ x *
        (score (prefixMass P law n) θ h + score (law (P.choose n h)) θ x) ^ 2 := by
  by_cases hp : prefixMass P law n θ h = 0
  · simp [hp]
  by_cases hx : law (P.choose n h) θ x = 0
  · simp [hx]
  unfold score
  simp_rw [prefixMass_extend]
  rw [deriv_fun_mul (prefixMass_differentiableAt P law reg n h)
    (reg.differentiable (P.choose n h) x)]
  field_simp [hp, hx]

/-- Differentiating local normalization gives conditional mean zero. -/
private theorem conditional_score_mean_zero {θ : ℝ} (reg : RegularAt law θ) (m : M) :
    (∑ x, law m θ x * score (law m) θ x) = 0 := by
  have hsum : HasDerivAt (fun t => ∑ x, law m t x)
      (∑ x, deriv (fun t => law m t x) θ) θ :=
    HasDerivAt.fun_sum (fun x _ => (reg.differentiable m x).hasDerivAt)
  have hconst : HasDerivAt (fun t => ∑ x, law m t x) 0 θ :=
    (hasDerivAt_const θ (1 : ℝ)).congr_of_eventuallyEq (reg.sum_one m)
  calc
    _ = ∑ x, deriv (fun t => law m t x) θ := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : law m θ x = 0
      · have hmin : IsLocalMin (fun t => law m t x) θ := by
          filter_upwards [reg.nonnegative m x] with t ht
          simpa only [h] using ht
        simp [h, hmin.deriv_eq_zero]
      · rw [score, ← mul_div_assoc, mul_div_cancel_left₀ _ h]
    _ = 0 := hsum.unique hconst

private theorem centered_square {ι : Type*} [Fintype ι] (p s : ι → ℝ) (b : ℝ)
    (hn : ∑ x, p x = 1) (hz : ∑ x, p x * s x = 0) :
    (∑ x, p x * (b + s x) ^ 2) = b ^ 2 + ∑ x, p x * (s x) ^ 2 := by
  calc
    _ = (∑ x, p x * b ^ 2) + (∑ x, p x * s x) * (2 * b) +
          ∑ x, p x * (s x) ^ 2 := by
      simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = _ := by rw [← Finset.sum_mul, hn, hz, one_mul, zero_mul, add_zero]

/-- The Fisher information of the next outcome, averaged under the
length-`n` prefix law. -/
def stepFisher (n : ℕ) (θ : ℝ) : ℝ :=
  ∑ h, prefixMass P law n θ h * fisher (law (P.choose n h)) θ

/-- Fisher information of the actual complete transcript through `n` rounds. -/
def transcriptFisher (n : ℕ) (θ : ℝ) : ℝ :=
  fisher (prefixMass P law n) θ

private theorem transcriptFisher_succ {θ : ℝ} (reg : RegularAt law θ) (n : ℕ) :
    transcriptFisher P law (n + 1) θ =
      transcriptFisher P law n θ + stepFisher P law n θ := by
  calc
    _ = ∑ next, prefixMass P law (n + 1) θ next *
          (score (prefixMass P law (n + 1)) θ next) ^ 2 :=
      fisher_eq_score _ _
    _ = ∑ h, prefixMass P law n θ h *
          ((score (prefixMass P law n) θ h) ^ 2 + fisher (law (P.choose n h)) θ) := by
      rw [sum_extended P n]
      apply Finset.sum_congr rfl
      intro h _
      simp only [weighted_prefixScore_extend P law reg]
      rw [fisher_eq_score (law (P.choose n h)) θ]
      simp only [mul_assoc, ← Finset.mul_sum]
      rw [centered_square _ _ _ (reg.sum_one (P.choose n h)).eq_of_nhds
        (conditional_score_mean_zero law reg (P.choose n h))]
    _ = _ := by
      unfold transcriptFisher stepFisher
      rw [fisher_eq_score (prefixMass P law n) θ]
      simp only [mul_add, Finset.sum_add_distrib]

/-- The finite Fisher chain rule for a fixed history-to-choice policy. -/
theorem fisher_chain_rule {θ : ℝ} (reg : RegularAt law θ) (n : ℕ) :
    transcriptFisher P law n θ = ∑ i ∈ Finset.range n, stepFisher P law i θ := by
  induction n with
  | zero => simp [transcriptFisher, fisher, prefixMass, deriv_const]
  | succ n ih =>
      rw [transcriptFisher_succ P law reg n, ih, Finset.sum_range_succ]

/-- The common mass of the actual prefix distributions at two parameter values. -/
def prefixOverlap (n : ℕ) (θ₁ θ₂ : ℝ) : ℝ :=
  ∑ h, min (prefixMass P law n θ₁ h) (prefixMass P law n θ₂ h)

/-- Each possible setting has individual Fisher cap `Q` and average Fisher cap `C`. -/
structure OneCopyBounds (θ₁ θ₂ Q C : ℝ) : Prop where
  first_le : ∀ m, fisher (law m) θ₁ ≤ Q
  second_le : ∀ m, fisher (law m) θ₂ ≤ Q
  average_le : ∀ m, (fisher (law m) θ₁ + fisher (law m) θ₂) / 2 ≤ C

private theorem weighted_deficit_bound {p r I J Q C : ℝ}
    (hp : 0 ≤ p) (hr : 0 ≤ r) (hI : I ≤ Q) (hJ : J ≤ Q)
    (havg : (I + J) / 2 ≤ C) :
    (Q - C) * min p r ≤ (p * (Q - I) + r * (Q - J)) / 2 := by
  have hsum : Q - C ≤ ((Q - I) + (Q - J)) / 2 := by linarith only [havg]
  have hplus := mul_le_mul_of_nonneg_right (min_le_left p r) (sub_nonneg.mpr hI)
  have hminus := mul_le_mul_of_nonneg_right (min_le_right p r) (sub_nonneg.mpr hJ)
  calc
    _ ≤ (((Q - I) + (Q - J)) / 2) * min p r :=
      mul_le_mul_of_nonneg_right hsum (le_min hp hr)
    _ = (min p r * (Q - I) + min p r * (Q - J)) / 2 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (add_le_add hplus hminus) (by norm_num)

private theorem sum_weighted_deficit {θ : ℝ} (reg : RegularAt law θ) (n : ℕ) (Q : ℝ) :
    (∑ h, prefixMass P law n θ h * (Q - fisher (law (P.choose n h)) θ)) =
      Q - stepFisher P law n θ := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    prefixMass_sum_one P law reg, one_mul, stepFisher]

/-- The average deficit at one round is bounded below by the one-copy gap
times the overlap of the distributions *before* that round. -/
private theorem step_average_deficit_ge {θ₁ θ₂ Q C : ℝ} (first : RegularAt law θ₁)
    (second : RegularAt law θ₂) (bounds : OneCopyBounds law θ₁ θ₂ Q C) (n : ℕ) :
    (Q - C) * prefixOverlap P law n θ₁ θ₂ ≤
      Q - (stepFisher P law n θ₁ + stepFisher P law n θ₂) / 2 := by
  unfold prefixOverlap
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ h, (prefixMass P law n θ₁ h * (Q - fisher (law (P.choose n h)) θ₁) +
          prefixMass P law n θ₂ h * (Q - fisher (law (P.choose n h)) θ₂)) / 2 := by
      apply Finset.sum_le_sum
      intro h _
      exact weighted_deficit_bound (prefixMass_nonneg P law first n h)
        (prefixMass_nonneg P law second n h) (bounds.first_le (P.choose n h))
        (bounds.second_le (P.choose n h)) (bounds.average_le (P.choose n h))
    _ = _ := by
      rw [← Finset.sum_div, Finset.sum_add_distrib,
        sum_weighted_deficit P law first n Q, sum_weighted_deficit P law second n Q]
      ring

/-- The average Fisher deficit from `n * Q` is at least the setting gap
`Q - C` times the sum of the overlaps before the `n` rounds. -/
theorem averageTranscriptFisher_le {θ₁ θ₂ Q C : ℝ} (first : RegularAt law θ₁)
    (second : RegularAt law θ₂) (bounds : OneCopyBounds law θ₁ θ₂ Q C) (n : ℕ) :
    (transcriptFisher P law n θ₁ + transcriptFisher P law n θ₂) / 2 ≤
      (n : ℝ) * Q - (Q - C) * ∑ i ∈ Finset.range n, prefixOverlap P law i θ₁ θ₂ := by
  rw [fisher_chain_rule P law first n, fisher_chain_rule P law second n,
    ← Finset.sum_add_distrib, Finset.sum_div]
  calc
    _ ≤ ∑ i ∈ Finset.range n, (Q - (Q - C) * prefixOverlap P law i θ₁ θ₂) := by
      apply Finset.sum_le_sum
      intro i _
      linarith only [step_average_deficit_ge P law first second bounds i]
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp [nsmul_eq_mul]

end D5.S3.Analytic.Probability.AdaptiveTranscriptFisher
