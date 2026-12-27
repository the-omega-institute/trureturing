/- GID: D5/S3/ObserverMemory/FeistelCells/InformationRate
   generality: G
   mirror-B: D5/B/S3/ObserverMemory/FeistelCells/InformationRate
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Masked ring cells reveal exactly d(3 + H(1/4))/4 bits per tick from time 2 on. -/

import D5.S3.ObserverMemory.FeistelCells.MaskedInformation

/-!
# The information per tick

On a ring with at least two axes the next public word `c + F (n, u)` has `d / 4` cyclic blocks `10`
on average over the private word `u`, whatever the public word `n` and the shift `c` are: two
cyclically adjacent axes are never both biased. The flux therefore has no influence on the mean
information per tick, not even with feedback.

* `mean_stepBits`: from time `2` on the mean of `stepBits n_t` is exactly `d (3 + H(1/4)) / 4` for
  every flux rule and every initial law, also conditionally on the public past.
* `information_per_tick`: every private word `u_t` with `t ≥ 2` is revealed to exactly
  `d (3 + H(1/4)) / 4` bits; the information about `u_1, …, u_T` is the mean of `stepBits n_1` plus
  `T - 1` times this number, so the information per tick differs from it by at most
  `d (1 - H(1/4)) / (4 T)`.
-/

set_option autoImplicit false

namespace D5.S3.ObserverMemory.FeistelCells.InformationRate

open D5.S3.Entropy.MutualInformation
open D5.S3.Entropy.Forgetting.CapacityMonotone
open D5.S3.ObserverMemory.FeistelCells.Indistinguishability
open D5.S3.ObserverMemory.FeistelCells.ReadingSpectrum
open D5.S3.ObserverMemory.FeistelCells.MaskedInformation

variable {d : ℕ} [NeZero d]

/-! ### The mean number of blocks after a step -/

/-- Two axes of a uniform private word are independent and uniform. -/
private lemma sum_two_axes {k l : ZMod d} (h : k ≠ l) (f : Fin 4 → Fin 4 → ℤ) :
    16 * ∑ u : Word d, f (u k) (u l) = 4 ^ d * ∑ a, ∑ b, f a b := by
  have h1 : ∀ a b : Fin 4, ∑ u : Word d, f (u k + a) (u l + b) = ∑ u : Word d, f (u k) (u l) := by
    intro a b
    refine Fintype.sum_equiv (Equiv.addRight (Pi.single k a + Pi.single l b : Word d)) _ _
      fun u => ?_
    simp only [Equiv.coe_addRight, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne h,
      Pi.single_eq_of_ne h.symm, add_zero, zero_add]
  have h2 : ∀ x y : Fin 4, ∑ a, ∑ b, f (x + a) (y + b) = ∑ a, ∑ b, f a b := by
    intro x y
    exact (Equiv.sum_comp (Equiv.addLeft x) fun a => ∑ b, f a (y + b)).trans
      (Finset.sum_congr rfl fun a _ => Equiv.sum_comp (Equiv.addLeft y) (f a))
  have h3 : ∑ a : Fin 4, ∑ b : Fin 4, ∑ u : Word d, f (u k + a) (u l + b) =
      16 * ∑ u : Word d, f (u k) (u l) := by
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => h1 a b]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have h4 : ∑ a : Fin 4, ∑ b : Fin 4, ∑ u : Word d, f (u k + a) (u l + b) =
      ∑ u : Word d, ∑ a, ∑ b, f (u k + a) (u l + b) := by
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
  rw [← h3, h4, Finset.sum_congr rfl fun u _ => h2 (u k) (u l), Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  rfl

/-- The bias of the bit `c + g`, `g` the gate of a uniform code that sees the bits `y`, `z`. -/
private def tilt (c y z : ZMod 2) : ℤ := if y = 1 ∧ z = 0 then (if c = 0 then 2 else -2) else 0

/-- The number of pairs of codes that put a block `10` on two adjacent axes. The product of the two
biases never occurs, because it would need both `z = 0` and `z = 1`. -/
private lemma card_block : ∀ c c' y z w : ZMod 2,
    (∑ a : Fin 4, ∑ b : Fin 4,
      if c + gate a y z = 1 ∧ c' + gate b z w = 0 then (1 : ℤ) else 0) =
      4 + tilt c y z - tilt c' z w := by decide

/-- Over the `4 ^ d` private words the next public word has `d / 4` blocks `10` on average. -/
private lemma sum_blocks_step (hd : 2 ≤ d) (n c : Bits d) :
    4 * ∑ u : Word d, (blocks (c + gates u n) : ℤ) = 4 ^ d * d := by
  have : Fact (1 < d) := ⟨hd⟩
  have hk : ∀ k : ZMod d, k ≠ k + 1 := fun k h => one_ne_zero (left_eq_add.1 h)
  have h1 : ∀ u : Word d, (blocks (c + gates u n) : ℤ) =
      ∑ k, if c k + gate (u k) (n (k + 1)) (n (k + 1 + 1)) = 1 ∧
        c (k + 1) + gate (u (k + 1)) (n (k + 1 + 1)) (n (k + 1 + 1 + 1)) = 0 then (1 : ℤ)
        else 0 := by
    intro u
    have e : ∀ k : ZMod d, k + 2 = k + 1 + 1 := fun k => by rw [add_assoc, one_add_one_eq_two]
    rw [blocks, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, Finset.card_filter]
    push_cast
    simp only [Pi.add_apply, gates, e]
  have h2 : ∀ k : ZMod d, 16 * ∑ u : Word d,
      (if c k + gate (u k) (n (k + 1)) (n (k + 1 + 1)) = 1 ∧
        c (k + 1) + gate (u (k + 1)) (n (k + 1 + 1)) (n (k + 1 + 1 + 1)) = 0 then (1 : ℤ)
        else 0) =
      4 ^ d * (4 + tilt (c k) (n (k + 1)) (n (k + 1 + 1)) -
        tilt (c (k + 1)) (n (k + 1 + 1)) (n (k + 1 + 1 + 1))) := by
    intro k
    rw [← card_block]
    exact sum_two_axes (hk k) fun a b => if c k + gate a (n (k + 1)) (n (k + 1 + 1)) = 1 ∧
      c (k + 1) + gate b (n (k + 1 + 1)) (n (k + 1 + 1 + 1)) = 0 then (1 : ℤ) else 0
  have h3 : ∑ k : ZMod d, tilt (c (k + 1)) (n (k + 1 + 1)) (n (k + 1 + 1 + 1)) =
      ∑ k : ZMod d, tilt (c k) (n (k + 1)) (n (k + 1 + 1)) :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod d))
      fun k => tilt (c k) (n (k + 1)) (n (k + 1 + 1))
  have h4 : 16 * ∑ u : Word d, (blocks (c + gates u n) : ℤ) = 4 ^ d * (4 * d) := by
    rw [Finset.sum_congr rfl fun u _ => h1 u, Finset.sum_comm, Finset.mul_sum,
      Finset.sum_congr rfl fun k _ => h2 k, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, h3, add_sub_cancel_right, Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul, mul_comm (d : ℤ)]
  linarith

private lemma sum_stepBits_step (hd : 2 ≤ d) (n c : Bits d) :
    ∑ u : Word d, stepBits (c + gates u n) = 4 ^ d * (d * (3 + quarterEntropy) / 4) := by
  have h1 : (4 : ℝ) * ∑ u : Word d, (blocks (c + gates u n) : ℝ) = 4 ^ d * d := by
    exact_mod_cast sum_blocks_step hd n c
  simp only [stepBits]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  linear_combination (-(1 - quarterEntropy) / 4) * h1

/-! ### The mean information of a step -/

variable {𝒜 : Type*} [Fintype 𝒜] {T : ℕ}

private lemma mean_past (hd : 2 ≤ d) (μ : 𝒜 × State d → ℝ) (σ : 𝒜 → List (Bits d) → Bits d)
    {t : ℕ} (ht : 1 ≤ t) (htT : t ≤ T)
    (φ : (𝒜 × Bits d) × (Fin (t + 1) → Bits d) × (Fin (t + 1) → Bits d) → ℝ) :
    ∑ ω : Sample 𝒜 d T,
        mass μ T ω * (φ (publicPast id σ t ω) * stepBits (position σ (t + 1) ω)) =
      (∑ ω : Sample 𝒜 d T, mass μ T ω * φ (publicPast id σ t ω)) *
        (d * (3 + quarterEntropy) / 4) := by
  obtain ⟨j, rfl⟩ : ∃ j, t = j + 1 := ⟨t - 1, by omega⟩
  let F : (𝒜 × Bits d) × (Fin (j + 1 + 1) → Bits d) × (Fin (j + 1 + 1) → Bits d) → Word d → ℝ :=
    fun x u => φ x * stepBits (x.2.1 ⟨j, by omega⟩ + gates u (x.2.1 (Fin.last (j + 1))) +
      x.2.2 (Fin.last (j + 1)))
  have h1 := pushforward_mul_sum (mass μ T)
    (fun ω => (publicPast id σ (j + 1) ω, privateWord (j + 1) ω)) fun q => F q.1 q.2
  have h2 := pushforward_mul_sum (mass μ T) (publicPast id σ (j + 1)) φ
  have h3 : ∀ ω : Sample 𝒜 d T,
      φ (publicPast id σ (j + 1) ω) * stepBits (position σ (j + 1 + 1) ω) =
        F (publicPast id σ (j + 1) ω) (privateWord (j + 1) ω) := by
    intro ω
    rw [masked_process.2]
    rfl
  have h4 : ∀ x, ∑ u, F x u = 4 ^ d * (φ x * (d * (3 + quarterEntropy) / 4)) := by
    intro x
    simp only [F]
    rw [← Finset.mul_sum]
    simp only [add_right_comm _ (gates _ _)]
    rw [sum_stepBits_step hd]
    ring
  simp only [h3]
  rw [← h2, Finset.sum_mul]
  refine h1.symm.trans ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h5 : ∀ u, pushforward (fun ω => (publicPast id σ (j + 1) ω, privateWord (j + 1) ω))
      (mass μ T) (x, u) * F x u = pushforward (publicPast id σ (j + 1)) (mass μ T) x / 4 ^ d *
        F x u := by
    intro u
    rw [((public_step_law μ id σ).2 (j + 1) ht htT).1 x u]
  refine (Finset.sum_congr rfl fun u _ => h5 u).trans ?_
  rw [← Finset.mul_sum, h4]
  field_simp

/-- **The mean information of a public step.** Let `d ≥ 2`. The flux may be any function of the
public past and of auxiliary randomness, and the weight `μ` of the auxiliary randomness and the
initial state is arbitrary. For `2 ≤ t ≤ T + 1` the mean of
`stepBits n_t = d - b(n_t) (1 - H(1/4))` is exactly `d (3 + H(1/4)) / 4`. This holds conditionally
as well: for `1 ≤ t ≤ T` and every function `φ` of the public past up to time `t` and of the
auxiliary randomness, the mean of `φ · stepBits n_(t+1)` is the mean of `φ` times
`d (3 + H(1/4)) / 4`. -/
theorem mean_stepBits (hd : 2 ≤ d) (μ : 𝒜 × State d → ℝ) (σ : 𝒜 → List (Bits d) → Bits d) :
    (∀ t : ℕ, 2 ≤ t → t ≤ T + 1 →
      ∑ ω : Sample 𝒜 d T, mass μ T ω * stepBits (position σ t ω) =
        (∑ x, μ x) * (d * (3 + quarterEntropy) / 4)) ∧
    ∀ t : ℕ, 1 ≤ t → t ≤ T →
      ∀ φ : (𝒜 × Bits d) × (Fin (t + 1) → Bits d) × (Fin (t + 1) → Bits d) → ℝ,
        ∑ ω : Sample 𝒜 d T,
            mass μ T ω * (φ (publicPast id σ t ω) * stepBits (position σ (t + 1) ω)) =
          (∑ ω : Sample 𝒜 d T, mass μ T ω * φ (publicPast id σ t ω)) *
            (d * (3 + quarterEntropy) / 4) := by
  refine ⟨fun t ht htT => ?_, fun t ht htT φ => mean_past hd μ σ ht htT φ⟩
  obtain ⟨j, rfl⟩ : ∃ j, t = j + 1 := ⟨t - 1, by omega⟩
  have h := mean_past (T := T) hd μ σ (t := j) (by omega) (by omega) fun _ => 1
  simp only [one_mul, mul_one] at h
  rw [h, (public_step_law (𝒢 := 𝒜) μ id σ).1]

/-! ### The information about the private words -/

/-- A block `10` occupies two axes, and different blocks are disjoint. -/
private lemma two_mul_blocks_le (n : Bits d) : 2 * blocks n ≤ d := by
  set s : Finset (ZMod d) := Finset.univ.filter fun k => n k = 1 ∧ n (k + 1) = 0 with hs
  have h1 : blocks n = s.card := by
    rw [blocks, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
  have h2 : Disjoint s (s.map (Equiv.addRight (1 : ZMod d)).toEmbedding) := by
    refine Finset.disjoint_left.2 fun k hk hk' => ?_
    obtain ⟨l, hl, rfl⟩ := Finset.mem_map.1 hk'
    have h3 : n (l + 1) = 1 := (Finset.mem_filter.1 hk).2.1
    rw [(Finset.mem_filter.1 hl).2.2] at h3
    exact absurd h3 (by decide)
  have h3 := (Finset.card_disjUnion _ _ h2).symm.trans_le (Finset.card_le_univ _)
  rw [Finset.card_map, ZMod.card] at h3
  omega

private lemma quarterEntropy_le_one : quarterEntropy ≤ 1 :=
  (div_le_one (Real.log_pos one_lt_two)).2 Real.binEntropy_le_log_two

private lemma abs_stepBits_sub_le (n : Bits d) :
    |stepBits n - d * (3 + quarterEntropy) / 4| ≤ d * (1 - quarterEntropy) / 4 := by
  have h1 : (2 : ℝ) * blocks n ≤ d := by exact_mod_cast two_mul_blocks_le n
  have h2 : (0 : ℝ) ≤ blocks n := Nat.cast_nonneg _
  have h3 : 0 ≤ 1 - quarterEntropy := sub_nonneg.2 quarterEntropy_le_one
  have h4 := mul_nonneg h2 h3
  have h5 := mul_nonneg (sub_nonneg.2 h1) h3
  rw [abs_le]
  constructor <;> rw [stepBits] <;> linarith

/-- The mean of a public step differs from `d (3 + H(1/4)) / 4` by at most `d (1 - H(1/4)) / 4`. -/
private lemma abs_mean_sub_le {μ : 𝒜 × State d → ℝ} (hμ : (∀ x, 0 ≤ μ x) ∧ ∑ x, μ x = 1)
    (σ : 𝒜 → List (Bits d) → Bits d) (t : ℕ) :
    |∑ ω : Sample 𝒜 d T, mass μ T ω * stepBits (position σ t ω) -
      d * (3 + quarterEntropy) / 4| ≤ d * (1 - quarterEntropy) / 4 := by
  have h0 : ∑ ω : Sample 𝒜 d T, mass μ T ω = 1 := by
    rw [(public_step_law (𝒢 := 𝒜) μ id σ).1, hμ.2]
  have h1 : ∀ ω : Sample 𝒜 d T, 0 ≤ mass μ T ω := fun ω => div_nonneg (hμ.1 _) (by positivity)
  have h2 : ∑ ω : Sample 𝒜 d T, mass μ T ω * stepBits (position σ t ω) -
      d * (3 + quarterEntropy) / 4 = ∑ ω : Sample 𝒜 d T, mass μ T ω *
        (stepBits (position σ t ω) - d * (3 + quarterEntropy) / 4) := by
    simp only [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, h0, one_mul]
  rw [h2]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ ω : Sample 𝒜 d T, |mass μ T ω * (stepBits (position σ t ω) -
        d * (3 + quarterEntropy) / 4)|
      ≤ ∑ ω : Sample 𝒜 d T, mass μ T ω * (d * (1 - quarterEntropy) / 4) := by
        refine Finset.sum_le_sum fun ω _ => ?_
        rw [abs_mul, abs_of_nonneg (h1 ω)]
        exact mul_le_mul_of_nonneg_left (abs_stepBits_sub_le _) (h1 ω)
    _ = d * (1 - quarterEntropy) / 4 := by rw [← Finset.sum_mul, h0, one_mul]

/-- **The information per tick.** Let `d ≥ 2`, let `μ` be a probability weight and let the flux be
any function of the public past and of auxiliary randomness. For `2 ≤ t < t' ≤ T + 1` the public
record up to time `t'` has exactly `d (3 + H(1/4)) / 4` bits of mutual information with the private
word `u_t`. For `T ≥ 1` the public record up to time `T + 1` has
`E[stepBits n_1] + (T - 1) d (3 + H(1/4)) / 4` bits of mutual information with `(u_1, …, u_T)`.
Divided by `T` this differs from `d (3 + H(1/4)) / 4` by at most `d (1 - H(1/4)) / (4 T)`. The bound
does not depend on the flux, on the initial law or on what is known of the auxiliary randomness, so
the information per tick tends to `d (3 + H(1/4)) / 4` bits uniformly in all these data. -/
theorem information_per_tick {𝒢 : Type*} [Fintype 𝒢] (hd : 2 ≤ d) (μ : 𝒜 × State d → ℝ)
    (hμ : (∀ x, 0 ≤ μ x) ∧ ∑ x, μ x = 1) (g : 𝒜 → 𝒢) (σ : 𝒜 → List (Bits d) → Bits d) :
    (∀ t t' : ℕ, 2 ≤ t → t < t' → t' ≤ T + 1 →
      mutualInformation
          (pushforward (fun ω => (publicPast g σ t' ω, privateWord t ω)) (mass μ T)) =
        d * (3 + quarterEntropy) / 4 * Real.log 2) ∧
    (1 ≤ T →
      mutualInformation
          (pushforward (fun ω => (publicPast g σ (T + 1) ω, privateHistory ω)) (mass μ T)) =
        (∑ ω : Sample 𝒜 d T, mass μ T ω * stepBits (position σ 1 ω) +
          (T - 1) * (d * (3 + quarterEntropy) / 4)) * Real.log 2 ∧
      |mutualInformation
          (pushforward (fun ω => (publicPast g σ (T + 1) ω, privateHistory ω)) (mass μ T)) /
          (T * Real.log 2) - d * (3 + quarterEntropy) / 4| ≤
        d * (1 - quarterEntropy) / (4 * T)) := by
  have hmean := (mean_stepBits (T := T) hd μ σ).1
  rw [hμ.2, one_mul] at hmean
  refine ⟨fun t t' ht htt htT => ?_, fun hT => ?_⟩
  · rw [((information_privateWords μ g σ).2 hμ).1 t t' (by omega) htt htT,
      hmean t ht (by omega)]
  · have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hT' : (0 : ℝ) < T := Nat.cast_pos.2 hT
    have h1 : mutualInformation
        (pushforward (fun ω => (publicPast g σ (T + 1) ω, privateHistory ω)) (mass μ T)) =
        (∑ ω : Sample 𝒜 d T, mass μ T ω * stepBits (position σ 1 ω) +
          (T - 1) * (d * (3 + quarterEntropy) / 4)) * Real.log 2 := by
      rw [((information_privateWords μ g σ).2 hμ).2, ← Finset.sum_mul,
        ← Finset.add_sum_Ioc_eq_sum_Icc hT, Finset.sum_congr rfl fun t ht =>
          hmean t (Finset.mem_Ioc.1 ht).1 ((Finset.mem_Ioc.1 ht).2.trans (Nat.le_succ T)),
        Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.cast_sub hT, Nat.cast_one]
    refine ⟨h1, ?_⟩
    have h2 : (∑ ω : Sample 𝒜 d T, mass μ T ω * stepBits (position σ 1 ω) +
        (T - 1) * (d * (3 + quarterEntropy) / 4)) * Real.log 2 / (T * Real.log 2) -
          d * (3 + quarterEntropy) / 4 =
        (∑ ω : Sample 𝒜 d T, mass μ T ω * stepBits (position σ 1 ω) -
          d * (3 + quarterEntropy) / 4) / T := by
      field_simp
      ring
    rw [h1, h2, abs_div, abs_of_pos hT', ← div_div]
    exact div_le_div_of_nonneg_right (abs_mean_sub_le hμ σ 1) hT'.le

end D5.S3.ObserverMemory.FeistelCells.InformationRate
