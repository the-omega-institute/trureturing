/- GID: D5/S3/StatisticalMechanics/OneBitEvidence
   generality: G
   mirror-B: D5/B/S3/StatisticalMechanics/OneBitEvidence
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Minority segments force a quantitative empirical entropy gap. -/

import D5.S3.StatisticalMechanics.OneBitGain
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Pi

/-! Minority segments force a quantitative empirical entropy gap.
Part of the finite-time construction for trureturing-research #495 and
trureturing-requests #4432, based on Merhav, arXiv:2611.33984v1, §7.3. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open D5.S3.StatisticalMechanics.OneBitGain

namespace D5.S3.StatisticalMechanics.OneBitEvidence

private theorem pair_dispersion
    {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    (∑ i, ∑ j, (x i - x j)^2) =
      2 * ((Fintype.card ι : ℝ) * (∑ i, (x i)^2) -
        (∑ i, x i)^2) := by
  calc
    _ = ∑ i, ∑ j,
        ((x i)^2 + (x j)^2 - 2 * x i * x j) := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          ring
    _ = _ := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ← Finset.mul_sum, ← Finset.sum_mul]
          ring

private theorem dispersion_transfer
    {ι : Type*} [Fintype ι]
    (x y : ι → ℝ) (Q : ℝ)
    (h : ∀ i j, (y i - y j)^2 ≤ Q^2 * (x i - x j)^2) :
    (Fintype.card ι : ℝ) * (∑ i, (y i)^2) -
        (∑ i, y i)^2 ≤
      Q^2 * ((Fintype.card ι : ℝ) * (∑ i, (x i)^2) -
        (∑ i, x i)^2) := by
  have hs :
      (∑ i, ∑ j, (y i - y j)^2) ≤
        ∑ i, ∑ j, Q^2 * (x i - x j)^2 :=
    Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun j _ => h i j
  simp only [← Finset.mul_sum] at hs
  rw [pair_dispersion y, pair_dispersion x] at hs
  linarith

private theorem indicator_pair_gap
    (x z Q : ℝ)
    (hx : x ≠ 1 → 1 ≤ Q * (1 - x))
    (hz : z ≠ 1 → 1 ≤ Q * (1 - z)) :
    ((if x = 1 then (1 : ℝ) else 0) -
      (if z = 1 then (1 : ℝ) else 0))^2 ≤
      Q^2 * (x - z)^2 := by
  by_cases ex : x = 1
  · by_cases ez : z = 1
    · simp [ex, ez]
    · rw [if_pos ex, if_neg ez, ex]
      have h := hz ez
      nlinarith [sq_nonneg (Q * (1 - z) - 1)]
  · by_cases ez : z = 1
    · rw [if_neg ex, if_pos ez, ez]
      have h := hx ex
      nlinarith [sq_nonneg (Q * (1 - x) - 1)]
    · rw [if_neg ex, if_neg ez]
      simpa using mul_nonneg (sq_nonneg Q) (sq_nonneg (x - z))

private theorem empirical_coordinate_gap
    (c q : ℕ) (hq : 0 < q) (hc : c ≤ q)
    (hne : (c : ℝ) / (q : ℝ) ≠ 1) :
    1 ≤ (q : ℝ) * (1 - (c : ℝ) / (q : ℝ)) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hlt : c < q := by
    apply lt_of_le_of_ne hc
    intro he
    apply hne
    rw [he, div_self hqR.ne']
  have hstep : (c : ℝ) + 1 ≤ (q : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hlt
  rw [mul_sub, mul_one, mul_div_cancel₀ _ hqR.ne']
  linarith

private theorem binary_variance_bound
    {ι : Type*} [Fintype ι]
    (x y : ι → ℝ) (Q K : ℝ)
    (hy : ∀ i, (y i)^2 = y i)
    (hK : (∑ i, y i) = K)
    (hgap : ∀ i j,
      (y i - y j)^2 ≤ Q^2 * (x i - x j)^2) :
    K * ((Fintype.card ι : ℝ) - K) ≤
      Q^2 * ((Fintype.card ι : ℝ) * (∑ i, (x i)^2) -
        (∑ i, x i)^2) := by
  have h := dispersion_transfer x y Q hgap
  have hs : (∑ i, (y i)^2) = ∑ i, y i :=
    Finset.sum_congr rfl fun i _ => hy i
  rw [hs, hK] at h
  linarith

private theorem variance_to_entropy_slack
    (n Q T S k : ℝ)
    (hn : 0 < n) (hQ : 0 < Q)
    (hk : 0 ≤ k) (hminor : 2 * k ≤ n)
    (hv : k * (n - k) ≤ Q^2 * (n * T - S^2)) :
    (k / n) / (4 * Q) ≤
      Q / 2 * (T / n - (S / n)^2) := by
  have hhalf : k * n ≤ 2 * (k * (n - k)) := by
    nlinarith [mul_nonneg hk (sub_nonneg.mpr hminor)]
  have hmain : k * n ≤ 2 * (Q^2 * (n * T - S^2)) :=
    hhalf.trans (mul_le_mul_of_nonneg_left hv (by norm_num))
  field_simp
  nlinarith

private theorem minority_product
    (n K : ℝ) :
    min K (n - K) * (n - min K (n - K)) =
      K * (n - K) := by
  rcases le_total K (n - K) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    ring

end D5.S3.StatisticalMechanics.OneBitEvidence

namespace D5.S3.StatisticalMechanics.OneBitEvidence

open Set
open scoped BigOperators

private theorem concaveOn_neg_mul_log_add_sq_div_two :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1)
      (fun x : ℝ => -(x * Real.log x) + x ^ 2 / 2) := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos
    (f' := fun x : ℝ => -(Real.log x + 1) + x)
    (f'' := fun x : ℝ => -x⁻¹ + 1)
    (convex_Icc (0 : ℝ) 1) ?_ ?_ ?_ ?_
  · exact (Real.continuous_mul_log.neg.add
      ((continuous_id.pow 2).div_const 2)).continuousOn
  · intro x hx
    rw [interior_Icc] at hx
    have hx0 : x ≠ 0 := ne_of_gt hx.1
    have hd :
        HasDerivAt (fun y : ℝ => -(y * Real.log y) + y ^ 2 / 2)
          (-(Real.log x + 1) + x) x := by
      convert (Real.hasDerivAt_mul_log hx0).neg.add
        (((hasDerivAt_id' x).pow 2).div_const (2 : ℝ)) using 1
      norm_num
    exact hd.hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hx0 : x ≠ 0 := ne_of_gt hx.1
    have hd :
        HasDerivAt (fun y : ℝ => -(Real.log y + 1) + y)
          (-x⁻¹ + 1) x := by
      convert ((Real.hasDerivAt_log hx0).add_const (1 : ℝ)).neg.add
        (hasDerivAt_id' x) using 1
    exact hd.hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hi : 1 ≤ x⁻¹ := by
      rw [← one_div]
      exact (le_div_iff₀ hx.1).2 (by simpa using hx.2.le)
    linarith

private theorem uniform_neg_mul_log_jensen_gap
    {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (x : ι → ℝ) (hx : ∀ i ∈ s, x i ∈ Set.Icc (0 : ℝ) 1) :
    let μ := (∑ i ∈ s, x i) / (s.card : ℝ);
    -(μ * Real.log μ) -
        (∑ i ∈ s, -(x i * Real.log (x i))) / (s.card : ℝ) ≥
      ((∑ i ∈ s, (x i) ^ 2) / (s.card : ℝ) - μ ^ 2) / 2 := by
  have hn : 0 < (s.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hs
  have hw : ∀ _i ∈ s, 0 ≤ (s.card : ℝ)⁻¹ :=
    fun _ _ => inv_nonneg.mpr hn.le
  have hsum : (∑ _i ∈ s, (s.card : ℝ)⁻¹) = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hn.ne']
  have hj := concaveOn_neg_mul_log_add_sq_div_two.le_map_sum
    (w := fun _ : ι => (s.card : ℝ)⁻¹) (p := x) hw hsum hx
  simp only [smul_eq_mul, ← Finset.mul_sum] at hj
  rw [Finset.sum_add_distrib, ← Finset.sum_div] at hj
  simp only [mul_add] at hj
  simp only [← div_eq_inv_mul] at hj
  have hchange : (∑ i ∈ s, (x i) ^ 2) / 2 / (s.card : ℝ) =
      (∑ i ∈ s, (x i) ^ 2) / (s.card : ℝ) / 2 := by ring
  rw [hchange] at hj
  dsimp only
  linarith only [hj]

namespace VectorEntropy

noncomputable def entropy {α : Type*} [Fintype α] (p : α → ℝ) : ℝ :=
  ∑ a, -(p a) * Real.log (p a)

noncomputable def mean {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ :=
  (∑ i, x i) / (Fintype.card ι : ℝ)

noncomputable def variance {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ :=
  mean (fun i => (x i) ^ 2) - (mean x) ^ 2

private theorem variance_nonneg
    {ι : Type*} [Fintype ι] (x : ι → ℝ)
    (hn : 0 < (Fintype.card ι : ℝ)) :
    0 ≤ variance x := by
  have hp : 0 ≤ ∑ i, ∑ j, (x i - x j) ^ 2 :=
    Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => sq_nonneg _
  rw [pair_dispersion x] at hp
  unfold variance mean
  field_simp
  nlinarith

private theorem mean_entropy_eq_sum
    {ι α : Type*} [Fintype ι] [Fintype α]
    (t : ι → α → ℝ) :
    mean (fun i => entropy (t i)) =
      ∑ a, mean (fun i => -(t i a) * Real.log (t i a)) := by
  unfold mean entropy
  rw [Finset.sum_comm, Finset.sum_div]

private theorem vector_entropy_variance
    {ι α : Type*} [Fintype ι] [Fintype α]
    (t : ι → α → ℝ) (a : α)
    (hn : 0 < (Fintype.card ι : ℝ))
    (ht : ∀ i b, t i b ∈ Set.Icc (0 : ℝ) 1)
    (hscalar : ∀ x : ι → ℝ, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) →
      variance x / 2 ≤
        -(mean x) * Real.log (mean x) -
          mean (fun i => -(x i) * Real.log (x i))) :
    variance (fun i => t i a) / 2 ≤
      entropy (fun b => mean (fun i => t i b)) -
        mean (fun i => entropy (t i)) := by
  classical
  rw [mean_entropy_eq_sum]
  unfold entropy
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ b, variance (fun i => t i b) / 2 := by
      apply Finset.single_le_sum
        (f := fun b => variance (fun i => t i b) / 2)
      · intro b _
        exact div_nonneg (variance_nonneg _ hn) (by norm_num)
      · exact Finset.mem_univ a
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro b _
      exact hscalar (fun i => t i b) (fun i => ht i b)

private theorem vector_entropy_minority_slack
    {ι α : Type*} [Fintype ι] [Fintype α]
    (t : ι → α → ℝ) (a : α) (y : ι → ℝ) (Q K : ℝ)
    (hn : 0 < (Fintype.card ι : ℝ))
    (hQ : 0 < Q)
    (ht : ∀ i b, t i b ∈ Set.Icc (0 : ℝ) 1)
    (hy : ∀ i, (y i) ^ 2 = y i)
    (hK : (∑ i, y i) = K)
    (hgap : ∀ i j,
      (y i - y j) ^ 2 ≤ Q ^ 2 * (t i a - t j a) ^ 2) :
    (min K ((Fintype.card ι : ℝ) - K) /
        (Fintype.card ι : ℝ)) / (4 * Q) ≤
      Q * (entropy (fun b => mean (fun i => t i b)) -
        mean (fun i => entropy (t i))) := by
  let n : ℝ := Fintype.card ι
  let k : ℝ := min K (n - K)
  have hy0 (i : ι) : 0 ≤ y i := by
    rw [← hy i]
    exact sq_nonneg _
  have hy1 (i : ι) : y i ≤ 1 := by
    nlinarith [hy i, sq_nonneg (y i - 1)]
  have hK0 : 0 ≤ K := by
    rw [← hK]
    exact Finset.sum_nonneg fun i _ => hy0 i
  have hKn : K ≤ n := by
    rw [← hK]
    calc
      _ ≤ ∑ _i : ι, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => hy1 i
      _ = n := by simp [n]
  have hk : 0 ≤ k :=
    le_min hK0 (sub_nonneg.mpr hKn)
  have hminor : 2 * k ≤ n := by
    have h₁ : k ≤ K := min_le_left _ _
    have h₂ : k ≤ n - K := min_le_right _ _
    linarith
  have hprod : k * (n - k) = K * (n - K) := minority_product n K
  have hv :
      k * (n - k) ≤ Q ^ 2 *
        (n * (∑ i, (t i a) ^ 2) - (∑ i, t i a) ^ 2) := by
    rw [hprod]
    exact binary_variance_bound (fun i => t i a) y Q K hy hK hgap
  have hs := variance_to_entropy_slack n Q
    (∑ i, (t i a) ^ 2) (∑ i, t i a) k hn hQ hk hminor hv
  have hs₀ : (Finset.univ : Finset ι).Nonempty := by
    rw [← Finset.card_pos, Finset.card_univ]
    exact_mod_cast hn
  have he := vector_entropy_variance t a hn ht (by
    intro x hx
    have hj := uniform_neg_mul_log_jensen_gap Finset.univ hs₀ x (fun i _ => hx i)
    simpa only [variance, mean, Finset.card_univ, neg_mul] using hj)
  calc
    _ ≤ Q / 2 * variance (fun i => t i a) := hs
    _ = Q * (variance (fun i => t i a) / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he hQ.le

end VectorEntropy

end D5.S3.StatisticalMechanics.OneBitEvidence

open scoped BigOperators

namespace D5.S3.StatisticalMechanics.OneBitEvidence

noncomputable section

variable {A B : Type*} {q : ℕ} [DecidableEq A]

def freq (read : B → Fin q → A) (b : B) (a : A) : ℝ :=
  (∑ j : Fin q, if read b j = a then (1 : ℝ) else 0) / (q : ℝ)

private theorem freq_eq_card_div (read : B → Fin q → A) (b : B) (a : A) :
    freq read b a =
      ((Finset.univ.filter fun j : Fin q => read b j = a).card : ℝ) /
        (q : ℝ) := by
  unfold freq
  rw [← Finset.sum_filter]
  simp

private theorem freq_nonneg (read : B → Fin q → A) (b : B) (a : A) :
    0 ≤ freq read b a := by
  rw [freq_eq_card_div]
  positivity

private theorem freq_le_one (read : B → Fin q → A) (b : B) (a : A) :
    freq read b a ≤ 1 := by
  rw [freq_eq_card_div]
  by_cases hq : q = 0
  · simp [hq]
  · have hqR : (0 : ℝ) < (q : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hq
    have hc :
        (Finset.univ.filter fun j : Fin q => read b j = a).card ≤ q := by
      calc
        _ ≤ (Finset.univ : Finset (Fin q)).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        _ = q := by simp
    apply (div_le_iff₀ hqR).2
    rw [one_mul]
    exact_mod_cast hc

private theorem freq_gap (read : B → Fin q → A) (hq : 0 < q)
    (b : B) (a : A) (hne : freq read b a ≠ 1) :
    1 ≤ (q : ℝ) * (1 - freq read b a) := by
  let c := (Finset.univ.filter fun j : Fin q => read b j = a).card
  have hfreq : freq read b a = (c : ℝ) / (q : ℝ) :=
    freq_eq_card_div read b a
  rw [hfreq] at hne ⊢
  refine empirical_coordinate_gap c q hq ?_ hne
  unfold c
  exact le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (by simp)

def meanFreq (read : B → Fin q → A) (J : ℕ)
    (input : Fin J → B) (a : A) : ℝ :=
  (∑ i : Fin J, freq read (input i) a) / (J : ℝ)

private theorem meanFreq_eq_mass (read : B → Fin q → A) (J : ℕ)
    (input : Fin J → B) (a : A) :
    meanFreq read J input a =
      (∑ i : Fin J, ∑ j : Fin q,
        if read (input i) j = a then (1 : ℝ) else 0) /
          ((J : ℝ) * (q : ℝ)) := by
  unfold meanFreq freq
  rw [← Finset.sum_div]
  ring

private theorem meanFreq_one (read : B → Fin q → A) (b : B) (a : A) :
    meanFreq read 1 (fun _ => b) a = freq read b a := by
  simp [meanFreq]

variable [Fintype A]

def empiricalEntropy (t : A → ℝ) : ℝ :=
  -(∑ a : A, t a * Real.log (t a))

def targetEntropy (read : B → Fin q → A) (J : ℕ)
    (input : Fin J → B) : ℝ :=
  -(∑ a : A,
    let mass : ℝ := (∑ i : Fin J, ∑ j : Fin q,
      if read (input i) j = a then (1 : ℝ) else 0) /
        ((J : ℝ) * (q : ℝ))
    mass * Real.log mass)

private theorem targetEntropy_eq_meanFreq (read : B → Fin q → A) (J : ℕ)
    (input : Fin J → B) :
    targetEntropy read J input =
      empiricalEntropy (meanFreq read J input) := by
  unfold targetEntropy empiricalEntropy
  simp only [meanFreq_eq_mass]

private theorem targetEntropy_one (read : B → Fin q → A) (b : B) :
    targetEntropy read 1 (fun _ => b) =
      empiricalEntropy (freq read b) := by
  rw [targetEntropy_eq_meanFreq]
  have he : meanFreq read 1 (fun _ => b) = freq read b := by
    funext a
    exact meanFreq_one read b a
  rw [he]

open VectorEntropy

def indicator (read : B → Fin q → A) (a : A) (b : B) : ℝ :=
  if freq read b a = 1 then 1 else 0

theorem empirical_slack (read : B → Fin q → A) (hq : 0 < q)
    (a : A) (J : ℕ) (hJ : 0 < J) (input : Fin J → B) :
    let K := ∑ i, indicator read a (input i);
    (min K ((J : ℝ) - K) / (J : ℝ)) / (4 * (q : ℝ)) ≤
      (q : ℝ) * (targetEntropy read J input -
        (∑ i, targetEntropy read 1 (fun _ => input i)) / (J : ℝ)) := by
  let t := fun i => freq read (input i)
  let y := fun i => indicator read a (input i)
  have hn : 0 < (Fintype.card (Fin J) : ℝ) := by
    rw [Fintype.card_fin]
    exact_mod_cast hJ
  have hQ : 0 < (q : ℝ) := by exact_mod_cast hq
  have hv := vector_entropy_minority_slack t a y (q : ℝ) (∑ i, y i) hn hQ
    (fun i c => ⟨freq_nonneg read (input i) c, freq_le_one read (input i) c⟩)
    (by intro i; dsimp [y, indicator]; split <;> norm_num)
    rfl (fun i j => indicator_pair_gap _ _ _ (freq_gap read hq (input i) a)
      (freq_gap read hq (input j) a))
  rw [targetEntropy_eq_meanFreq]
  simp only [targetEntropy_one, empiricalEntropy]
  simpa only [entropy, mean, Fintype.card_fin, neg_mul, Finset.sum_neg_distrib,
    meanFreq, t, y]
    using hv

end

end D5.S3.StatisticalMechanics.OneBitEvidence

open scoped BigOperators

namespace D5.S3.StatisticalMechanics.OneBitEvidence

noncomputable section

variable {A B : Type*} {q J : ℕ} [DecidableEq A]

def classBit (read : B → Fin q → A) (a : A) (b : B) : Bool :=
  decide (freq read b a = 1)

private theorem label_mismatch_false (read : B → Fin q → A) (a : A) (b : B) :
    (if classBit read a b ≠ false then (1 : ℝ) else 0) =
      indicator read a b := by
  by_cases h : freq read b a = 1 <;> simp [classBit, indicator, h]

private theorem label_mismatch_true (read : B → Fin q → A) (a : A) (b : B) :
    (if classBit read a b ≠ true then (1 : ℝ) else 0) =
      1 - indicator read a b := by
  by_cases h : freq read b a = 1 <;> simp [classBit, indicator, h]

private theorem exists_majority_label (read : B → Fin q → A) (a : A)
    (input : Fin J → B) :
    let K := ∑ j, indicator read a (input j)
    ∃ i : Bool,
      (∑ j, if classBit read a (input j) ≠ i then (1 : ℝ) else 0) =
        min K ((J : ℝ) - K) := by
  let K := ∑ j, indicator read a (input j)
  change ∃ i : Bool,
    (∑ j, if classBit read a (input j) ≠ i then (1 : ℝ) else 0) =
      min K ((J : ℝ) - K)
  rcases le_total K ((J : ℝ) - K) with h | h
  · refine ⟨false, ?_⟩
    rw [min_eq_left h]
    simp only [label_mismatch_false, K]
  · refine ⟨true, ?_⟩
    rw [min_eq_right h]
    simp only [label_mismatch_true, Finset.sum_sub_distrib]
    simp [K]

private theorem sum_gain_of_mismatch (read : B → Fin q → A) (a : A)
    (input : Fin J → B) (i : Bool) (k : ℝ)
    (hk : (∑ j, if classBit read a (input j) ≠ i then (1 : ℝ) else 0) = k)
    (gainMatch gainMismatch : ℝ) :
    (∑ j, if classBit read a (input j) = i then gainMatch else gainMismatch) =
      ((J : ℝ) - k) * gainMatch + k * gainMismatch := by
  calc
    _ = ∑ j : Fin J,
        (gainMatch +
          (if classBit read a (input j) ≠ i then (1 : ℝ) else 0) *
            (gainMismatch - gainMatch)) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : classBit read a (input j) = i
      · simp [h]
      · simp [h] <;> ring
    _ = (J : ℝ) * gainMatch + k * (gainMismatch - gainMatch) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hk]
      simp
    _ = ((J : ℝ) - k) * gainMatch + k * gainMismatch := by
      ring

theorem exists_majority_label_gain (read : B → Fin q → A) (a : A)
    (input : Fin J → B) :
    let K := ∑ j, indicator read a (input j)
    let k := min K ((J : ℝ) - K)
    ∃ i : Bool,
      (∑ j, if classBit read a (input j) ≠ i then (1 : ℝ) else 0) = k ∧
      ∀ gainMatch gainMismatch : ℝ,
        (∑ j, if classBit read a (input j) = i then gainMatch else gainMismatch) =
          ((J : ℝ) - k) * gainMatch + k * gainMismatch := by
  obtain ⟨i, hi⟩ := exists_majority_label read a input
  exact ⟨i, hi, sum_gain_of_mismatch read a input i _ hi⟩

end

end D5.S3.StatisticalMechanics.OneBitEvidence

open scoped BigOperators

namespace D5.S3.StatisticalMechanics.OneBitEvidence

noncomputable section

variable {d p q : ℕ}

/-- The aligned reader in the pinned target. -/
def alignedRead (d p q : ℕ) (b : Fin (q * p) → Fin d)
    (i : Fin q) (j : Fin p) : Fin d :=
  b ⟨i.val * p + j.val, by
    calc
      i.val * p + j.val < i.val * p + p := Nat.add_lt_add_left j.isLt _
      _ = (i.val + 1) * p := (Nat.succ_mul i.val p).symm
      _ ≤ q * p := Nat.mul_le_mul_right p (Nat.succ_le_of_lt i.isLt)⟩

private theorem alignedRead_const (x : Fin d) (i : Fin q) :
    alignedRead d p q (fun _ => x) i = (fun _ : Fin p => x) := by
  rfl

private theorem alignedRead_freq_const (hq : 0 < q) (x : Fin d) :
    freq (alignedRead d p q) (fun _ => x) (fun _ => x) = 1 := by
  have hqR : (q : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hq)
  simp [freq, alignedRead_const, hqR]

private theorem alignedRead_freq_const_ne (hp : 0 < p) (x y : Fin d) (hxy : x ≠ y) :
    freq (alignedRead d p q) (fun _ => x) (fun _ => y) = 0 := by
  have hword : (fun _ : Fin p => x) ≠ (fun _ : Fin p => y) := by
    intro h
    exact hxy (congrFun h ⟨0, hp⟩)
  simp [freq, alignedRead_const, hword]

/-- The distinguished word consists entirely of the letter zero. -/
def alignedZeroWord (hd : 2 ≤ d) (p : ℕ) : Fin p → Fin d :=
  fun _ => ⟨0, lt_of_lt_of_le (by decide : 0 < 2) hd⟩

def alignedLabel (hd : 2 ≤ d) (p q : ℕ)
    (b : Fin (q * p) → Fin d) : Bool :=
  decide (freq (alignedRead d p q) b (alignedZeroWord hd p) = 1)

private theorem alignedLabel_true (hd : 2 ≤ d) (hq : 0 < q) :
    alignedLabel hd p q
      (fun _ => ⟨0, lt_of_lt_of_le (by decide : 0 < 2) hd⟩) = true := by
  unfold alignedLabel alignedZeroWord
  exact decide_eq_true (alignedRead_freq_const hq _)

private theorem alignedLabel_false (hd : 2 ≤ d) (hp : 0 < p) :
    alignedLabel hd p q
      (fun _ => ⟨1, lt_of_lt_of_le (by decide : 1 < 2) hd⟩) = false := by
  let x : Fin d := ⟨1, lt_of_lt_of_le (by decide : 1 < 2) hd⟩
  let y : Fin d := ⟨0, lt_of_lt_of_le (by decide : 0 < 2) hd⟩
  have hxy : x ≠ y := by
    intro h
    have hval : (1 : ℕ) = 0 := congrArg Fin.val h
    exact Nat.one_ne_zero hval
  change decide (freq (alignedRead d p q) (fun _ => x) (fun _ => y) = 1) = false
  rw [alignedRead_freq_const_ne hp x y hxy]
  simp

theorem alignedLabel_surjective (hd : 2 ≤ d) (hp : 0 < p) (hq : 0 < q) :
    Function.Surjective (alignedLabel hd p q) := by
  intro i
  cases i with
  | false =>
    exact ⟨_, alignedLabel_false hd hp⟩
  | true =>
    exact ⟨_, alignedLabel_true hd hq⟩

section Mass

variable {B : Type*} [Fintype B] (π : B → ℝ) (label : B → Bool)

private theorem oppositeMass_pos_of_surjective (hπ : ∀ b, 0 < π b)
    (hl : Function.Surjective label) (i : Bool) :
    0 < oppositeMass π label i := by
  obtain ⟨b, hb⟩ := hl (!i)
  have hne : label b ≠ i := by
    rw [hb]
    cases i <;> decide
  unfold oppositeMass
  apply Finset.sum_pos'
  · intro c _
    split
    · exact le_rfl
    · exact (hπ c).le
  · exact ⟨b, Finset.mem_univ b, by simpa [hne] using hπ b⟩

private theorem oppositeMass_false_add_true :
    oppositeMass π label false + oppositeMass π label true = ∑ b, π b := by
  unfold oppositeMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  cases label b <;> simp

theorem min_oppositeMass_bounds (hπ : ∀ b, 0 < π b)
    (hs : ∑ b, π b = 1) (hl : Function.Surjective label) :
    let r := min (oppositeMass π label false) (oppositeMass π label true)
    0 < r ∧ r ≤ 1 / 2 ∧ ∀ i : Bool, r ≤ oppositeMass π label i := by
  let r := min (oppositeMass π label false) (oppositeMass π label true)
  have hf : r ≤ oppositeMass π label false := min_le_left _ _
  have ht : r ≤ oppositeMass π label true := min_le_right _ _
  have hsum : oppositeMass π label false + oppositeMass π label true = 1 :=
    (oppositeMass_false_add_true π label).trans hs
  change 0 < r ∧ r ≤ 1 / 2 ∧ ∀ i : Bool, r ≤ oppositeMass π label i
  refine ⟨lt_min (oppositeMass_pos_of_surjective π label hπ hl false)
    (oppositeMass_pos_of_surjective π label hπ hl true), ?_, ?_⟩
  · linarith
  · intro i
    cases i
    · exact hf
    · exact ht

end Mass

end

end D5.S3.StatisticalMechanics.OneBitEvidence
