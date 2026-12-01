import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

/-! Finite pattern probabilities under fixed quotas in equally sized cosets. -/

namespace BalancedCosetProbability

open scoped BigOperators

/-- The number of fixed-size samples restricting to a prescribed subset of an
inspection window. The zero case handles prescriptions larger than the quota. -/
theorem card_restriction_fiber {α : Type*} [DecidableEq α]
    {ambient window chosen : Finset α} {quota : ℕ}
    (hw : window ⊆ ambient) (hc : chosen ⊆ window) :
    ((ambient.powersetCard quota).filter (fun sample => sample ∩ window = chosen)).card =
      if chosen.card ≤ quota then (ambient.card - window.card).choose (quota - chosen.card)
      else 0 := by
  have hsub : chosen ⊆ ambient \ (window \ chosen) := by
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨hw (hc hx), fun h => (Finset.mem_sdiff.mp h).2 hx⟩
  have hf :
      (ambient.powersetCard quota).filter (fun sample => sample ∩ window = chosen) =
        ((ambient \ (window \ chosen)).powersetCard quota).filter (chosen ⊆ ·) := by
    ext sample
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_sdiff]
    constructor
    · rintro ⟨⟨hs, hquota⟩, heq⟩
      refine ⟨⟨⟨hs, Finset.disjoint_left.mpr ?_⟩, hquota⟩, ?_⟩
      · intro x hx hxc
        exact (Finset.mem_sdiff.mp hxc).2
          (heq ▸ Finset.mem_inter.mpr ⟨hx, (Finset.mem_sdiff.mp hxc).1⟩)
      · rw [← heq]
        exact Finset.inter_subset_left
    · rintro ⟨⟨⟨hs, hd⟩, hquota⟩, hchosen⟩
      refine ⟨⟨hs, hquota⟩, Finset.Subset.antisymm ?_ (Finset.subset_inter hchosen hc)⟩
      intro x hx
      obtain ⟨hxs, hxw⟩ := Finset.mem_inter.mp hx
      by_contra hxc
      exact Finset.disjoint_left.mp hd hxs (Finset.mem_sdiff.mpr ⟨hxw, hxc⟩)
  rw [hf]
  split_ifs with hq
  · rw [Finset.card_filter_powersetCard_subset chosen _ quota hsub hq,
      Finset.card_sdiff_of_subset ((Finset.sdiff_subset : window \ chosen ⊆ window).trans hw),
      Finset.card_sdiff_of_subset hc]
    have hc' := Finset.card_le_card hc
    have hw' := Finset.card_le_card hw
    congr 1
    omega
  · apply Finset.card_filter_eq_zero_iff.mpr
    intro sample hs hcs
    exact hq ((Finset.card_le_card hcs).trans_eq (Finset.mem_powersetCard.mp hs).2)

/-- The cardinality of a joint restriction fiber in a product of fixed-size
sample spaces is the product of its single-coset counts. -/
theorem card_product_restriction_fiber {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (ambient window chosen : ι → Finset α) (quota : ι → ℕ)
    (hw : ∀ i, window i ⊆ ambient i) (hc : ∀ i, chosen i ⊆ window i) :
    ((Fintype.piFinset (fun i => (ambient i).powersetCard (quota i))).filter
      (fun sample => ∀ i, sample i ∩ window i = chosen i)).card =
      ∏ i, if (chosen i).card ≤ quota i then
        ((ambient i).card - (window i).card).choose (quota i - (chosen i).card)
        else 0 := by
  classical
  have hf :
      (Fintype.piFinset (fun i => (ambient i).powersetCard (quota i))).filter
        (fun sample => ∀ i, sample i ∩ window i = chosen i) =
      Fintype.piFinset (fun i => ((ambient i).powersetCard (quota i)).filter
        (fun sample => sample ∩ window i = chosen i)) := by
    ext sample
    simp only [Finset.mem_filter, Fintype.mem_piFinset, forall_and]
  rw [hf, Fintype.card_piFinset]
  exact Finset.prod_congr rfl (fun i _ => card_restriction_fiber (hw i) (hc i))

/-- A fixed inclusion/exclusion pattern with `included` specified elements in the
sample and `excluded` specified elements outside it has the displayed count. -/
theorem pattern_count_identity {size quota included excluded : ℕ}
    (hquota : quota ≤ size) (hi : included ≤ quota) (he : excluded ≤ size - quota) :
    (size - (included + excluded)).choose (quota - included) *
        size.descFactorial (included + excluded) =
      size.choose quota * quota.descFactorial included *
        (size - quota).descFactorial excluded := by
  have hpattern : included + excluded ≤ size := by omega
  have hrest : quota - included ≤ size - (included + excluded) := by omega
  have heq : size - (included + excluded) - (quota - included) = size - quota - excluded := by
    omega
  have hc₁ := Nat.choose_mul_factorial_mul_factorial hrest
  rw [heq] at hc₁
  have hc₂ := Nat.choose_mul_factorial_mul_factorial hquota
  have hd₁ := Nat.factorial_mul_descFactorial hpattern
  have hd₂ := Nat.factorial_mul_descFactorial hi
  have hd₃ := Nat.factorial_mul_descFactorial he
  let d := (quota - included).factorial * (size - quota - excluded).factorial
  have hd : 0 < d := Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  apply Nat.eq_of_mul_eq_mul_right hd
  calc
    _ = (size - (included + excluded)).factorial * size.descFactorial (included + excluded) := by
      dsimp [d]
      rw [← hc₁]
      ac_rfl
    _ = size.factorial := hd₁
    _ = size.choose quota * quota.factorial * (size - quota).factorial := hc₂.symm
    _ = _ := by
      dsimp [d]
      rw [← hd₂, ← hd₃]
      ac_rfl

/-- In one coset, a fixed pattern under sampling at a fixed quota is at most
the independent sampling probability times the falling-factorial loss. -/
theorem pattern_probability_le {size quota included excluded : ℕ}
    (hs : 0 < size) (hquota : quota ≤ size) (hi : included ≤ quota)
    (he : excluded ≤ size - quota) :
    ((size - (included + excluded)).choose (quota - included) : ℝ) /
      (size.choose quota : ℝ) ≤
      ((size : ℝ) ^ (included + excluded) / (size.descFactorial (included + excluded) : ℝ)) *
        ((quota : ℝ) / size) ^ included * (((size - quota : ℕ) : ℝ) / size) ^ excluded := by
  have hpattern : included + excluded ≤ size := by omega
  have hden : (0 : ℝ) < size.descFactorial (included + excluded) := by
    exact_mod_cast Nat.descFactorial_pos.mpr hpattern
  have hchoose : (0 : ℝ) < size.choose quota := by exact_mod_cast Nat.choose_pos hquota
  have hsR : (0 : ℝ) < size := by exact_mod_cast hs
  have hCount := pattern_count_identity hquota hi he
  have hCountR :
      ((size - (included + excluded)).choose (quota - included) : ℝ) *
          (size.descFactorial (included + excluded) : ℝ) =
        (size.choose quota : ℝ) * (quota.descFactorial included : ℝ) *
          ((size - quota).descFactorial excluded : ℝ) := by exact_mod_cast hCount
  have hfirst : (quota.descFactorial included : ℝ) ≤ (quota : ℝ) ^ included := by
    exact_mod_cast Nat.descFactorial_le_pow quota included
  have hsecond :
      ((size - quota).descFactorial excluded : ℝ) ≤ ((size - quota : ℕ) : ℝ) ^ excluded := by
    exact_mod_cast Nat.descFactorial_le_pow (size - quota) excluded
  calc
    _ = ((quota.descFactorial included : ℝ) * ((size - quota).descFactorial excluded : ℝ)) /
          (size.descFactorial (included + excluded) : ℝ) := by
      apply (div_eq_div_iff hchoose.ne' hden.ne').mpr
      rw [hCountR]
      ring
    _ ≤ ((quota : ℝ) ^ included * ((size - quota : ℕ) : ℝ) ^ excluded) /
          (size.descFactorial (included + excluded) : ℝ) :=
      div_le_div_of_nonneg_right
        (mul_le_mul hfirst hsecond (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))
        hden.le
    _ = _ := by
      rw [div_pow, div_pow, pow_add]
      field_simp

private theorem normalized_falling_factorial_lower {size : ℕ} (hs : 0 < size) :
    ∀ count ≤ size, 1 - (count : ℝ) ^ 2 / size ≤
      (size.descFactorial count : ℝ) / (size : ℝ) ^ count := by
  have hsR : (0 : ℝ) < size := by exact_mod_cast hs
  intro count
  induction count with
  | zero =>
      intro _
      simp
  | succ count ih =>
      intro hcount
      have hc : count ≤ size := (Nat.le_succ _).trans hcount
      have hcR : (count : ℝ) ≤ size := by exact_mod_cast hc
      have hsub : 0 ≤ 1 - (count : ℝ) / size := by
        exact sub_nonneg.mpr ((div_le_iff₀ hsR).mpr (by simpa using hcR))
      have hmul := mul_le_mul_of_nonneg_left (ih hc) hsub
      rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hc, Nat.cast_succ]
      have hratio :
          ((size : ℝ) - count) * (size.descFactorial count : ℝ) /
              (size : ℝ) ^ (count + 1) =
            (1 - (count : ℝ) / size) * ((size.descFactorial count : ℝ) / (size : ℝ) ^ count) := by
        rw [pow_succ]
        field_simp
      rw [hratio]
      refine le_trans ?_ hmul
      have hdiv : 0 ≤ (count : ℝ) / size := div_nonneg (Nat.cast_nonneg _) hsR.le
      have hsquare : 0 ≤ (count : ℝ) ^ 2 / size := div_nonneg (sq_nonneg _) hsR.le
      have hcross := mul_nonneg hdiv hsquare
      have hstep : 0 ≤ ((count : ℝ) + 1) / size := by positivity
      rw [show ((count : ℝ) + 1) ^ 2 / size =
        (count : ℝ) ^ 2 / size + (count : ℝ) / size + ((count : ℝ) + 1) / size by ring]
      linarith only [hcross, hstep, mul_sub (1 - (count : ℝ) / size) 1 ((count : ℝ) ^ 2 / size),
        sub_mul (1 : ℝ) ((count : ℝ) / size) ((count : ℝ) ^ 2 / size),
        one_mul ((count : ℝ) ^ 2 / size)]

/-- Inspecting at most `count` positions in a large enough coset
costs at most a factor of two relative to independent sampling. -/
theorem falling_factorial_loss_le_two {size count : ℕ} (hs : 0 < size)
    (hc : count ≤ size) (hsize : 2 * count ^ 2 ≤ size) :
    (size : ℝ) ^ count / (size.descFactorial count : ℝ) ≤ 2 := by
  have hsR : (0 : ℝ) < size := by exact_mod_cast hs
  have hden : (0 : ℝ) < size.descFactorial count := by
    exact_mod_cast Nat.descFactorial_pos.mpr hc
  have hsizeR : (2 : ℝ) * (count : ℝ) ^ 2 ≤ size := by exact_mod_cast hsize
  have hhalf : (count : ℝ) ^ 2 / size ≤ 1 / 2 := by
    apply (div_le_iff₀ hsR).mpr
    linarith
  have hbound := normalized_falling_factorial_lower hs count hc
  have hhalf' : (1 / 2 : ℝ) ≤ (size.descFactorial count : ℝ) / (size : ℝ) ^ count := by
    linarith only [hhalf, hbound]
  have := (le_div_iff₀ (pow_pos hsR count)).mp hhalf'
  exact (div_le_iff₀ hden).mpr (by linarith)

private theorem prod_lower_of_sum {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i)
    (hlo : ∀ i ∈ s, 1 - a i ≤ b i) (hs : (∑ i ∈ s, a i) ≤ 1) :
    1 - (∑ i ∈ s, a i) ≤ ∏ i ∈ s, b i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hit ih =>
      have hi := Finset.mem_insert_self i t
      have hd := Finset.subset_insert i t
      have hsum := Finset.sum_nonneg (fun j hj => ha j (hd hj))
      rw [Finset.sum_insert hit] at hs ⊢
      rw [Finset.prod_insert hit]
      have hsum' : (∑ j ∈ t, a j) ≤ 1 := by linarith only [hs, ha i hi]
      have ht := ih (fun j hj => ha j (hd hj)) (fun j hj => hb j (hd hj))
        (fun j hj => hlo j (hd hj)) hsum'
      calc
        _ ≤ (1 - a i) * (1 - ∑ j ∈ t, a j) := by
          nlinarith only [mul_nonneg (ha i hi) hsum]
        _ ≤ b i * (1 - ∑ j ∈ t, a j) :=
          mul_le_mul_of_nonneg_right (hlo i hi) (sub_nonneg.mpr hsum')
        _ ≤ b i * ∏ j ∈ t, b j := mul_le_mul_of_nonneg_left ht (hb i hi)

/-- The quadratic budget for a full pattern controls the product of the
sampling losses across all cosets by one factor of two. -/
theorem product_loss_le_two {ι : Type*} (s : Finset ι) (count : ι → ℕ)
    {size : ℕ} (hs : 0 < size) (hc : ∀ i ∈ s, count i ≤ size)
    (hsize : 2 * (∑ i ∈ s, (count i) ^ 2) ≤ size) :
    (∏ i ∈ s, (size : ℝ) ^ count i / (size.descFactorial (count i) : ℝ)) ≤ 2 := by
  have hsR : (0 : ℝ) < size := by exact_mod_cast hs
  let a := fun i => (count i : ℝ) ^ 2 / size
  let b := fun i => (size.descFactorial (count i) : ℝ) / (size : ℝ) ^ count i
  have hsum : (∑ i ∈ s, a i) ≤ 1 / 2 := by
    unfold a
    rw [← Finset.sum_div]
    have hR : (2 : ℝ) * (∑ i ∈ s, (count i : ℝ) ^ 2) ≤ size := by
      exact_mod_cast hsize
    exact (div_le_iff₀ hsR).mpr (by linarith)
  have hprod := prod_lower_of_sum s a b (fun i _ => by dsimp [a]; positivity)
    (fun i _ => by dsimp [b]; positivity)
    (fun i hi => normalized_falling_factorial_lower hs (count i) (hc i hi))
    (hsum.trans (by norm_num))
  have hb : (1 / 2 : ℝ) ≤ ∏ i ∈ s, b i := by linarith only [hsum, hprod]
  have hbpos : 0 < ∏ i ∈ s, b i := lt_of_lt_of_le (by norm_num) hb
  have hrecip : 1 / (∏ i ∈ s, b i) ≤ (2 : ℝ) :=
    (div_le_iff₀ hbpos).mpr (by linarith)
  have heq : (∏ i ∈ s, (size : ℝ) ^ count i / (size.descFactorial (count i) : ℝ)) =
      1 / ∏ i ∈ s, b i := by
    rw [one_div, ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl (fun i _ => (inv_div ..).symm)
  exact heq.trans_le hrecip

/-- A consistent pattern across all cosets costs at most a factor of two
in probability when its total squared inspection count fits the quota bound. -/
theorem product_pattern_probability_le_two {ι : Type*} (s : Finset ι)
    (quota included excluded : ι → ℕ) {size : ℕ} (hs : 0 < size)
    (hq : ∀ i ∈ s, quota i ≤ size)
    (hi : ∀ i ∈ s, included i ≤ quota i) (he : ∀ i ∈ s, excluded i ≤ size - quota i)
    (hsize : 2 * (∑ i ∈ s, (included i + excluded i) ^ 2) ≤ size) :
    (∏ i ∈ s, ((size - (included i + excluded i)).choose (quota i - included i) : ℝ) /
      (size.choose (quota i) : ℝ)) ≤ 2 * ∏ i ∈ s,
        ((quota i : ℝ) / size) ^ included i *
          (((size - quota i : ℕ) : ℝ) / size) ^ excluded i := by
  let count := fun i => included i + excluded i
  let loss := fun i => (size : ℝ) ^ count i / (size.descFactorial (count i) : ℝ)
  let prob := fun i => ((quota i : ℝ) / size) ^ included i *
    (((size - quota i : ℕ) : ℝ) / size) ^ excluded i
  have hloss := product_loss_le_two s count hs
    (fun i h => (Nat.add_le_add (hi i h) (he i h)).trans (Nat.add_sub_of_le (hq i h)).le) hsize
  calc
    _ ≤ ∏ i ∈ s, loss i * prob i := by
      apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
      intro i him
      simpa only [loss, prob, count, mul_assoc] using pattern_probability_le hs (hq i him)
        (hi i him) (he i him)
    _ = (∏ i ∈ s, loss i) * (∏ i ∈ s, prob i) := Finset.prod_mul_distrib
    _ ≤ _ := mul_le_mul_of_nonneg_right hloss
      (Finset.prod_nonneg fun i _ => by dsimp [prob]; positivity)

private theorem anchor_binomial_ratio {size quota : ℕ} (hqpos : 0 < quota) (hq : quota ≤ size) :
    ((size - 1).choose (quota - 1) : ℝ) / (size.choose quota : ℝ) = (quota : ℝ) / size := by
  have hs := hqpos.trans_le hq
  have hchoose := Nat.choose_mul (n := size) (s := 1) (Nat.succ_le_of_lt hqpos)
  rw [Nat.choose_one_right, Nat.choose_one_right] at hchoose
  have hcount :
      (size.choose quota : ℝ) * quota = size * ((size - 1).choose (quota - 1) : ℝ) := by
    exact_mod_cast hchoose
  have hden : (0 : ℝ) < size.choose quota := by exact_mod_cast Nat.choose_pos hq
  have hsR : (0 : ℝ) < size := by exact_mod_cast hs
  apply (div_eq_div_iff hden.ne' hsR.ne').mpr
  simpa only [mul_comm] using hcount.symm

/-- Conditioning on the inclusion of one specified position adds that position
to the inspection budget. Its Bernoulli inclusion factor cancels the exact
inclusion probability `quota j / size` of the fixed-quota sample. -/
theorem conditioned_pattern_probability_le_two {ι : Type*} [DecidableEq ι]
    (s : Finset ι) {j : ι} (hj : j ∈ s)
    (quota included excluded : ι → ℕ) {size : ℕ}
    (hqpos : 0 < quota j) (hq : ∀ i ∈ s, quota i ≤ size)
    (hi : ∀ i ∈ s, included i + (if i = j then 1 else 0) ≤ quota i)
    (he : ∀ i ∈ s, excluded i ≤ size - quota i)
    (hsize : 2 * (∑ i ∈ s, (included i + (if i = j then 1 else 0) + excluded i) ^ 2)
      ≤ size) :
    (∏ i ∈ s,
      ((size - (included i + (if i = j then 1 else 0) + excluded i)).choose
        (quota i - (included i + (if i = j then 1 else 0))) : ℝ) /
        (size.choose (quota i) : ℝ)) /
      (((size - 1).choose (quota j - 1) : ℝ) / (size.choose (quota j) : ℝ)) ≤
      2 * ∏ i ∈ s, ((quota i : ℝ) / size) ^ included i *
        (((size - quota i : ℕ) : ℝ) / size) ^ excluded i := by
  have hs := hqpos.trans_le (hq j hj)
  let p (i : ι) : ℝ := (quota i : ℝ) / size
  let q (i : ι) : ℝ := ((size - quota i : ℕ) : ℝ) / size
  have hp : 0 < p j := by dsimp [p]; positivity
  have hnormalizer := anchor_binomial_ratio hqpos (hq j hj)
  have h := product_pattern_probability_le_two s quota
    (fun i => included i + if i = j then 1 else 0) excluded hs hq hi he hsize
  have hpull :
      (∏ i ∈ s, p i ^ (included i + (if i = j then 1 else 0)) * q i ^ excluded i) =
        (∏ i ∈ s, p i ^ included i * q i ^ excluded i) * p j := by
    calc
      _ = ∏ i ∈ s, (p i ^ included i * q i ^ excluded i) * (if i = j then p j else 1) := by
        apply Finset.prod_congr rfl
        intro i _
        by_cases hij : i = j
        · simp [hij, pow_succ, mul_right_comm]
        · simp [hij]
      _ = _ := by rw [Finset.prod_mul_distrib]; simp [hj]
  rw [hnormalizer]
  apply (div_le_iff₀ hp).mpr
  rw [mul_assoc, ← hpull]
  exact h

/-- Rounding the sampling density down costs at most a factor of two in the
weight of a pattern when the number of exclusions times the rounding error
is at most half the original exclusion probability. -/
theorem rounded_density_pattern_weight_le_two {p δ : ℝ} (hp : 0 ≤ p) (hpd : p ≤ δ)
    (hδ : δ ≤ 1) (included excluded : ℕ)
    (hbudget : 2 * (excluded : ℝ) * (δ - p) ≤ 1 - δ) :
    p ^ included * (1 - p) ^ excluded ≤ 2 * (δ ^ included * (1 - δ) ^ excluded) := by
  have ha : 0 ≤ 1 - p := by linarith
  have hpow : (1 - p) ^ excluded ≤ 2 * (1 - δ) ^ excluded := by
    cases excluded with
    | zero => norm_num
    | succ n =>
        have hBernoulli := pow_add_mul_le_add_pow ha
          (show 0 ≤ 2 * (1 - p) + (p - δ) by linarith) (n + 1)
        have hbase : (1 - p) + (p - δ) = 1 - δ := by ring
        rw [hbase, Nat.add_sub_cancel] at hBernoulli
        have hpos : 0 ≤ (1 - p) + 2 * (↑(n + 1) : ℝ) * (p - δ) := by
          have h := sub_nonneg.mpr hpd
          linarith only [hbudget, h]
        have hmul := mul_nonneg (pow_nonneg ha n) hpos
        rw [pow_succ'] at hBernoulli ⊢
        nlinarith only [hBernoulli, hmul]
  calc
    _ ≤ δ ^ included * (2 * (1 - δ) ^ excluded) :=
      mul_le_mul (pow_le_pow_left₀ hp hpd _) hpow
        (pow_nonneg ha _) (pow_nonneg (hp.trans hpd) _)
    _ = _ := by ring

/-- A single rounding-loss factor applies to the whole pattern even when
the target sampling density varies among cosets. -/
theorem rounded_densities_product_weight_le_two {ι : Type*} (s : Finset ι)
    (p δ : ι → ℝ) (included excluded : ι → ℕ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hpd : ∀ i ∈ s, p i ≤ δ i) (hδ : ∀ i ∈ s, δ i < 1)
    (hbudget : (∑ i ∈ s, (excluded i : ℝ) * ((δ i - p i) / (1 - p i))) ≤ 1 / 2) :
    (∏ i ∈ s, p i ^ included i * (1 - p i) ^ excluded i) ≤
      2 * ∏ i ∈ s, δ i ^ included i * (1 - δ i) ^ excluded i := by
  let error := fun i => (excluded i : ℝ) * ((δ i - p i) / (1 - p i))
  let ratio := fun i => ((1 - δ i) / (1 - p i)) ^ excluded i
  have hden i (hi : i ∈ s) : 0 < 1 - p i := sub_pos.mpr ((hpd i hi).trans_lt (hδ i hi))
  have herr i (hi : i ∈ s) : 0 ≤ error i :=
    mul_nonneg (Nat.cast_nonneg _) (div_nonneg (sub_nonneg.mpr (hpd i hi)) (hden i hi).le)
  have hratio i (hi : i ∈ s) : 0 ≤ ratio i :=
    pow_nonneg (div_nonneg (sub_nonneg.mpr (hδ i hi).le) (hden i hi).le) _
  have hlo i (hi : i ∈ s) : 1 - error i ≤ ratio i := by
    have hb : (0 : ℝ) ≤ (1 - δ i) / (1 - p i) :=
      div_nonneg (sub_nonneg.mpr (hδ i hi).le) (hden i hi).le
    have h := one_add_mul_sub_le_pow ((show (-1 : ℝ) ≤ 0 by norm_num).trans hb) (excluded i)
    have hid : (1 - δ i) / (1 - p i) - 1 = -((δ i - p i) / (1 - p i)) := by
      field_simp [(hden i hi).ne']
      ring
    rw [hid, mul_neg, ← sub_eq_add_neg] at h
    exact h
  have hsum : (∑ i ∈ s, error i) ≤ 1 / 2 := hbudget
  have hprod := prod_lower_of_sum s error ratio herr hratio hlo
    (hsum.trans (by norm_num))
  have hhalf : (1 / 2 : ℝ) ≤ ∏ i ∈ s, ratio i := by linarith only [hprod, hsum]
  have hweight : 0 ≤ ∏ i ∈ s, (1 - p i) ^ excluded i :=
    Finset.prod_nonneg fun i hi => pow_nonneg (hden i hi).le _
  have heq :
      (∏ i ∈ s, ratio i) * (∏ i ∈ s, (1 - p i) ^ excluded i) =
        ∏ i ∈ s, (1 - δ i) ^ excluded i := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i hi => by
      dsimp [ratio]
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ (hden i hi).ne')])
  have hmiss : (∏ i ∈ s, (1 - p i) ^ excluded i) ≤ 2 * ∏ i ∈ s, (1 - δ i) ^ excluded i := by
    have := mul_le_mul_of_nonneg_right hhalf hweight
    rw [heq] at this
    linarith only [this]
  have hhit :
      (∏ i ∈ s, p i ^ included i) ≤ ∏ i ∈ s, δ i ^ included i :=
    Finset.prod_le_prod₀ (fun i hi => pow_nonneg (hp i hi) _)
      (fun i hi => pow_le_pow_left₀ (hp i hi) (hpd i hi) _)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, mul_left_comm]
  exact mul_le_mul hhit hmiss hweight
    (Finset.prod_nonneg fun i hi => pow_nonneg ((hp i hi).trans (hpd i hi)) _)

private theorem product_anchor_binomial_ratio
    {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (ambient : ι → Finset α) (quota : ι → ℕ) (size : ℕ) (j : ι) (anchor : α)
    (ha : anchor ∈ ambient j) (hs : ∀ i, (ambient i).card = size)
    (hq : ∀ i, quota i ≤ size) (hqj : 0 < quota j) :
    let samples := Fintype.piFinset (fun i => (ambient i).powersetCard (quota i))
    ((samples.filter (fun sample => anchor ∈ sample j)).card : ℝ) /
      (∏ i, (size.choose (quota i) : ℝ)) =
        ((size - 1).choose (quota j - 1) : ℝ) / (size.choose (quota j) : ℝ) := by
  classical
  let samples := Fintype.piFinset (fun i => (ambient i).powersetCard (quota i))
  let base (i : ι) : Finset α := if i = j then {anchor} else ∅
  have hbase (i : ι) : base i ⊆ ambient i := by
    by_cases hij : i = j
    · subst i
      simpa [base] using ha
    · simp [base, hij]
  have hfilter :
      samples.filter (fun sample => anchor ∈ sample j) =
        samples.filter (fun sample => ∀ i, sample i ∩ base i = base i) := by
    ext sample
    simp only [Finset.mem_filter]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · intro ha i
      by_cases hij : i = j
      · subst i
        simpa [base] using Finset.inter_singleton_of_mem ha
      · simp [base, hij]
    · intro h
      have hh := h j
      simp only [base, if_true] at hh
      exact Finset.inter_subset_left (hh.symm ▸ Finset.mem_singleton_self anchor)
  let total (i : ι) : ℝ := (size.choose (quota i) : ℝ)
  let b := ((size - 1).choose (quota j - 1) : ℝ)
  have hden :
      ((samples.filter (fun sample => anchor ∈ sample j)).card : ℝ) =
        b * ∏ i ∈ Finset.univ.erase j, total i := by
    rw [hfilter]
    have hh := card_product_restriction_fiber ambient base base quota hbase (fun _ => le_rfl)
    have hh' := congrArg (fun n : ℕ => (n : ℝ)) hh
    simp only [Nat.cast_prod, hs] at hh'
    rw [hh']
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    congr 1
    · simp [base, b, hqj.ne']
    · exact Finset.prod_congr rfl (fun i him => by
        simp [base, (Finset.mem_erase.mp him).1, total])
  have hnorm :
      b / total j =
        ((samples.filter (fun sample => anchor ∈ sample j)).card : ℝ) / (∏ i, total i) := by
    rw [hden]
    have hrest : (∏ i ∈ Finset.univ.erase j, total i) ≠ 0 := by
      exact (Finset.prod_pos fun i _ => Nat.cast_pos.mpr (Nat.choose_pos (hq i))).ne'
    rw [← Finset.mul_prod_erase Finset.univ total (Finset.mem_univ j)]
    rw [mul_div_mul_right _ _ hrest]
  exact hnorm.symm

/-- Under independent fixed-quota choices, the chance that a specified point
is selected is the quota divided by the size of its coset. -/
theorem anchor_probability_eq_density
    {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (ambient : ι → Finset α) (quota : ι → ℕ) (size : ℕ) (j : ι) (anchor : α)
    (ha : anchor ∈ ambient j) (hs : ∀ i, (ambient i).card = size)
    (hq : ∀ i, quota i ≤ size) (hqj : 0 < quota j) :
    let samples := Fintype.piFinset (fun i => (ambient i).powersetCard (quota i))
    ((samples.filter (fun sample => anchor ∈ sample j)).card : ℝ) /
      samples.card = (quota j : ℝ) / size := by
  change _ / ((Fintype.piFinset (fun i => (ambient i).powersetCard (quota i))).card : ℝ) = _
  rw [Fintype.card_piFinset, Nat.cast_prod]
  simp only [Finset.card_powersetCard, hs]
  exact (product_anchor_binomial_ratio ambient quota size j anchor ha hs hq hqj).trans
    (anchor_binomial_ratio hqj (hq j))

/-- Conditioned finite-sample probability of a prescribed feasible window
restriction, compared to the independent law with the actual quota densities. -/
theorem conditioned_restriction_probability_le_two
    {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (ambient window chosen : ι → Finset α) (quota : ι → ℕ) (size : ℕ)
    (j : ι) (anchor : α) (hanchor : anchor ∈ chosen j)
    (hs : ∀ i, (ambient i).card = size) (hw : ∀ i, window i ⊆ ambient i)
    (hc : ∀ i, chosen i ⊆ window i) (hq : ∀ i, quota i ≤ size)
    (hi : ∀ i, (chosen i).card ≤ quota i)
    (he : ∀ i, (window i).card - (chosen i).card ≤ size - quota i)
    (hbudget : 2 * (∑ i, (window i).card ^ 2) ≤ size) :
    let samples := Fintype.piFinset (fun i => (ambient i).powersetCard (quota i))
    (((samples.filter (fun sample => ∀ i, sample i ∩ window i = chosen i)).card : ℝ) /
      ((samples.filter (fun sample => anchor ∈ sample j)).card : ℝ)) ≤
        2 * ∏ i, ((quota i : ℝ) / size) ^ ((chosen i).card - (if i = j then 1 else 0)) *
          (((size - quota i : ℕ) : ℝ) / size) ^ ((window i).card - (chosen i).card) := by
  classical
  let samples := Fintype.piFinset (fun i => (ambient i).powersetCard (quota i))
  let K (i : ι) := (chosen i).card - (if i = j then 1 else 0)
  let L (i : ι) := (window i).card - (chosen i).card
  have hchosen : 0 < (chosen j).card := Finset.card_pos.mpr ⟨anchor, hanchor⟩
  have hqj : 0 < quota j := hchosen.trans_le (hi j)
  have hK (i : ι) : K i + (if i = j then 1 else 0) = (chosen i).card := by
    by_cases hij : i = j
    · subst i
      simp [K, Nat.sub_add_cancel (show 1 ≤ (chosen j).card from hchosen)]
    · simp [K, hij]
  have hKL (i : ι) : K i + (if i = j then 1 else 0) + L i = (window i).card := by
    rw [hK, Nat.add_comm]
    exact Nat.sub_add_cancel (Finset.card_le_card (hc i))
  have hbound := conditioned_pattern_probability_le_two Finset.univ (Finset.mem_univ j)
    quota K L hqj (fun i _ => hq i) (fun i _ => (hK i).trans_le (hi i))
    (fun i _ => he i) (by simpa only [hKL] using hbudget)
  have hwindow (i : ι) : (chosen i).card + L i = (window i).card := by
    simpa only [hK] using hKL i
  simp only [hK, hwindow] at hbound
  rw [Finset.prod_div_distrib] at hbound
  have hnum := card_product_restriction_fiber ambient window chosen quota hw hc
  simp only [hs, hi, if_true] at hnum
  let total (i : ι) : ℝ := (size.choose (quota i) : ℝ)
  let b := ((size - 1).choose (quota j - 1) : ℝ)
  have htotal : (∏ i, total i) ≠ 0 := by
    exact (Finset.prod_pos fun i _ => Nat.cast_pos.mpr (Nat.choose_pos (hq i))).ne'
  have hnorm := (product_anchor_binomial_ratio ambient quota size j anchor
    (hw j (hc j hanchor)) hs hq hqj).symm
  change _ / _ / (b / total j) ≤ _ at hbound
  rw [hnorm, div_div_div_cancel_right₀ htotal, ← Nat.cast_prod, ← hnum] at hbound
  exact hbound

/-- The conditioned comparison extends to an arbitrary collection of
feasible local restrictions, with one factor for sampling and one for rounding. -/
private theorem conditioned_feasible_window_event_probability_le_four
    {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (ambient window : ι → Finset α) (quota : ι → ℕ) (size : ℕ) (δ : ι → ℝ)
    (j : ι) (anchor : α) (profiles : Finset (ι → Finset α))
    (hs : ∀ i, (ambient i).card = size) (hw : ∀ i, window i ⊆ ambient i)
    (hq : ∀ i, quota i ≤ size) (hδlo : ∀ i, (quota i : ℝ) / size ≤ δ i)
    (hδhi : ∀ i, δ i < 1)
    (hbudget : 2 * (∑ i, (window i).card ^ 2) ≤ size)
    (hprofile : ∀ chosen ∈ profiles, anchor ∈ chosen j ∧
      (∀ i, chosen i ⊆ window i) ∧
      (∀ i, (chosen i).card ≤ quota i) ∧
      (∀ i, (window i).card - (chosen i).card ≤ size - quota i))
    (hround : (∑ i, ((window i).card : ℝ) *
      ((δ i - (quota i : ℝ) / size) / (1 - (quota i : ℝ) / size))) ≤ 1 / 2) :
    let samples := Fintype.piFinset (fun i => (ambient i).powersetCard (quota i))
    let anchored := samples.filter (fun sample => anchor ∈ sample j)
    let inspection := fun (sample : ι → Finset α) i => sample i ∩ window i
    ((anchored.filter (fun sample => inspection sample ∈ profiles)).card : ℝ) /
      (anchored.card : ℝ) ≤ 4 * ∑ chosen ∈ profiles,
        ∏ i, δ i ^ ((chosen i).card - (if i = j then 1 else 0)) *
          (1 - δ i) ^ ((window i).card - (chosen i).card) := by
  classical
  let samples := Fintype.piFinset (fun i => (ambient i).powersetCard (quota i))
  let anchored := samples.filter (fun sample => anchor ∈ sample j)
  let inspection := fun (sample : ι → Finset α) i => sample i ∩ window i
  let p (i : ι) : ℝ := (quota i : ℝ) / size
  change ((anchored.filter (fun sample => inspection sample ∈ profiles)).card : ℝ) /
    (anchored.card : ℝ) ≤ _
  rw [← Finset.sum_card_fiberwise_eq_card_filter anchored profiles inspection,
    Nat.cast_sum, Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro chosen hmem
  obtain ⟨hanchor, hc, hi, he⟩ := hprofile chosen hmem
  have hsize : 0 < size := (Finset.card_pos.mpr ⟨anchor, hanchor⟩).trans_le
    ((hi j).trans (hq j))
  have hsizeR : (0 : ℝ) < size := Nat.cast_pos.mpr hsize
  let K (i : ι) := (chosen i).card - (if i = j then 1 else 0)
  let L (i : ι) := (window i).card - (chosen i).card
  have hprob := conditioned_restriction_probability_le_two ambient window chosen quota size
    j anchor hanchor hs hw hc hq hi he hbudget
  have hcompl (i : ι) : (((size - quota i : ℕ) : ℝ) / size) = 1 - p i := by
    rw [Nat.cast_sub (hq i), sub_div, div_self hsizeR.ne']
  simp only [hcompl] at hprob
  have hbudget' : (∑ i, (L i : ℝ) * ((δ i - p i) / (1 - p i))) ≤ 1 / 2 := by
    refine le_trans ?_ hround
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.sub_le _ _))
      (div_nonneg (sub_nonneg.mpr (hδlo i))
        (sub_nonneg.mpr ((hδlo i).trans (hδhi i).le)))
  have hround' := rounded_densities_product_weight_le_two Finset.univ p δ K L
    (fun i _ => by dsimp [p]; positivity) (fun i _ => hδlo i) (fun i _ => hδhi i) hbudget'
  have hfiber : (anchored.filter (fun sample => inspection sample = chosen)).card ≤
      (samples.filter (fun sample => ∀ i, sample i ∩ window i = chosen i)).card := by
    apply Finset.card_le_card
    intro sample hsample
    obtain ⟨ha, heq⟩ := Finset.mem_filter.mp hsample
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1, fun i => congrFun heq i⟩
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr hfiber) (Nat.cast_nonneg _)).trans
    (hprob.trans ?_)
  calc
    _ ≤ 2 * (2 * ∏ i, δ i ^ K i * (1 - δ i) ^ L i) :=
      mul_le_mul_of_nonneg_left hround' (by norm_num)
    _ = _ := by ring

/-- A finite event involving only an inspection window has at most four
times its independent reference weight after conditioning on the anchor.
The event can include profiles that are impossible under the fixed quotas. -/
theorem conditioned_window_event_probability_le_four
    {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (ambient window : ι → Finset α) (quota : ι → ℕ) (size : ℕ) (δ : ι → ℝ)
    (j : ι) (anchor : α) (hanchor : anchor ∈ window j) (profiles : Finset (ι → Finset α))
    (hs : ∀ i, (ambient i).card = size) (hw : ∀ i, window i ⊆ ambient i)
    (hq : ∀ i, quota i ≤ size) (hδlo : ∀ i, (quota i : ℝ) / size ≤ δ i)
    (hδhi : ∀ i, δ i < 1)
    (hbudget : 2 * (∑ i, (window i).card ^ 2) ≤ size)
    (hround : (∑ i, ((window i).card : ℝ) *
      ((δ i - (quota i : ℝ) / size) / (1 - (quota i : ℝ) / size))) ≤ 1 / 2) :
    let samples := Fintype.piFinset (fun i => (ambient i).powersetCard (quota i))
    let anchored := samples.filter (fun sample => anchor ∈ sample j)
    let inspection := fun (sample : ι → Finset α) i => sample i ∩ window i
    ((anchored.filter (fun sample => inspection sample ∈ profiles)).card : ℝ) /
      (anchored.card : ℝ) ≤ 4 * ∑ chosen ∈ profiles,
        ∏ i, δ i ^ ((chosen i).card - (if i = j then 1 else 0)) *
          (1 - δ i) ^ ((window i).card - (chosen i).card) := by
  classical
  let samples := Fintype.piFinset (fun i => (ambient i).powersetCard (quota i))
  let anchored := samples.filter (fun sample => anchor ∈ sample j)
  let inspection := fun (sample : ι → Finset α) i => sample i ∩ window i
  let feasible (chosen : ι → Finset α) :=
    anchor ∈ chosen j ∧
      (∀ i, chosen i ⊆ window i) ∧
      (∀ i, (chosen i).card ≤ quota i) ∧
      (∀ i, (window i).card - (chosen i).card ≤ size - quota i)
  let supported := profiles.filter feasible
  have hrealized (sample : ι → Finset α) (h : sample ∈ anchored) :
      feasible (inspection sample) := by
    obtain ⟨hm, ha⟩ := Finset.mem_filter.mp h
    have hsample (i : ι) : sample i ⊆ ambient i ∧ (sample i).card = quota i :=
      Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hm i)
    refine ⟨Finset.mem_inter.mpr ⟨ha, hanchor⟩, fun i => Finset.inter_subset_right,
      fun i => (Finset.card_le_card Finset.inter_subset_left).trans_eq (hsample i).2, ?_⟩
    intro i
    have hc := Finset.card_sdiff_add_card_inter (window i) (sample i)
    rw [Finset.inter_comm] at hc
    change (window i).card - (sample i ∩ window i).card ≤ size - quota i
    rw [← hc, Nat.add_sub_cancel_right, ← (hs i), ← (hsample i).2,
      ← Finset.card_sdiff_of_subset (hsample i).1]
    exact Finset.card_le_card (Finset.sdiff_subset_sdiff (hw i) le_rfl)
  have hfilter :
      anchored.filter (fun sample => inspection sample ∈ profiles) =
        anchored.filter (fun sample => inspection sample ∈ supported) := by
    ext sample
    simp only [supported, Finset.mem_filter]
    exact and_congr_right fun ha => ⟨fun hp => ⟨hp, hrealized sample ha⟩, And.left⟩
  have h := conditioned_feasible_window_event_probability_le_four ambient window quota size δ
    j anchor supported hs hw hq hδlo hδhi hbudget
    (fun chosen hchosen => (Finset.mem_filter.mp hchosen).2) hround
  change ((anchored.filter (fun sample => inspection sample ∈ profiles)).card : ℝ) /
    (anchored.card : ℝ) ≤ _
  rw [hfilter]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
  intro chosen _ _
  apply Finset.prod_nonneg
  intro i _
  exact mul_nonneg (pow_nonneg ((div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans
    (hδlo i)) _) (pow_nonneg (sub_nonneg.mpr (hδhi i).le) _)

/-- Uniform sampling with prescribed quotas gives a deterministic sample whose
weighted number of bad incidences is bounded by their joint probability bounds. -/
theorem exists_sample_with_weighted_bad_count_le {σ κ τ : Type*}
    (samples : Finset σ) (hs : samples.Nonempty) (indices : Finset κ) (points : Finset τ)
    (eligible : κ → τ → σ → Prop) [∀ i t, DecidablePred (eligible i t)]
    (weight : κ → ℝ) (hw : ∀ i ∈ indices, 0 ≤ weight i) (bound : κ → τ → ℝ)
    (hb : ∀ i ∈ indices, ∀ t ∈ points,
      ((samples.filter (eligible i t)).card : ℝ) / samples.card ≤ bound i t) :
    ∃ sample ∈ samples,
      (∑ i ∈ indices, weight i * ((points.filter (fun t => eligible i t sample)).card : ℝ)) ≤
        ∑ i ∈ indices, weight i * ∑ t ∈ points, bound i t := by
  classical
  let score (sample : σ) :=
    ∑ i ∈ indices, weight i * ((points.filter (fun t => eligible i t sample)).card : ℝ)
  let target := ∑ i ∈ indices, weight i * ∑ t ∈ points, bound i t
  have hswap (i : κ) :
      (∑ sample ∈ samples, ((points.filter (fun t => eligible i t sample)).card : ℝ)) =
        ∑ t ∈ points, ((samples.filter (eligible i t)).card : ℝ) := by
    simp only [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
    exact Finset.sum_comm
  have hmean : (∑ sample ∈ samples, score sample) / samples.card ≤ target := by
    unfold score target
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [← Finset.mul_sum, mul_div_assoc, hswap, Finset.sum_div]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (hb i hi)) (hw i hi)
  have hcard : (0 : ℝ) < samples.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
  have hsum := (div_le_iff₀ hcard).mp hmean
  apply Finset.exists_le_of_sum_le hs
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_comm target] using hsum

private theorem joint_anchored_window_probability_le
    {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (ambient window : ι → Finset α) (quota : ι → ℕ) (size : ℕ) (δ : ι → ℝ)
    (j : ι) (t : α) (ha : t ∈ window j) (profiles : Finset (ι → Finset α))
    (hs : ∀ i, (ambient i).card = size) (hsub : ∀ i, window i ⊆ ambient i)
    (hq : ∀ i, 0 < quota i ∧ quota i ≤ size)
    (hδlo : ∀ i, (quota i : ℝ) / size ≤ δ i) (hδhi : ∀ i, δ i < 1)
    (hbudget : 2 * (∑ i, (window i).card ^ 2) ≤ size)
    (hround : (∑ i, ((window i).card : ℝ) *
      ((δ i - (quota i : ℝ) / size) / (1 - (quota i : ℝ) / size))) ≤ 1 / 2)
    (B : ℝ) (hB : 0 ≤ B)
    (href : (∑ chosen ∈ profiles,
        ∏ i, δ i ^ ((chosen i).card - (if i = j then 1 else 0)) *
          (1 - δ i) ^ ((window i).card - (chosen i).card)) ≤ B) :
    let samples := Fintype.piFinset (fun i => (ambient i).powersetCard (quota i))
    ((samples.filter (fun sample =>
      t ∈ sample j ∧ (fun i => sample i ∩ window i) ∈ profiles)).card : ℝ) /
      samples.card ≤ 4 * δ j * B := by
  classical
  let samples := Fintype.piFinset (fun i => (ambient i).powersetCard (quota i))
  let anchored := samples.filter (fun sample => t ∈ sample (j))
  let event := fun (sample : ι → Finset α) => (fun k => sample k ∩ window k) ∈ profiles
  let p : ℝ := (quota (j) : ℝ) / size
  have hsize : 0 < size := (hq (j)).1.trans_le (hq (j)).2
  have hp : 0 < p := div_pos (Nat.cast_pos.mpr (hq (j)).1) (Nat.cast_pos.mpr hsize)
  have hmarginal : (anchored.card : ℝ) / samples.card = p :=
    anchor_probability_eq_density ambient quota size (j) t
      (hsub (j) ha) hs (fun j => (hq j).2) (hq (j)).1
  have hanchored : (anchored.card : ℝ) ≠ 0 := by
    intro hz
    rw [hz, zero_div] at hmarginal
    exact hp.ne' hmarginal.symm
  have hcond : ((anchored.filter event).card : ℝ) / anchored.card ≤ 4 * B := by
    have h := conditioned_window_event_probability_le_four ambient (window) quota size
      δ (j) t ha (profiles) hs hsub (fun j => (hq j).2) hδlo hδhi hbudget hround
    exact h.trans (mul_le_mul_of_nonneg_left href (by norm_num))
  change ((samples.filter (fun sample =>
    t ∈ sample (j) ∧ event sample)).card : ℝ) / samples.card ≤ _
  rw [← Finset.filter_filter]
  change ((anchored.filter event).card : ℝ) / samples.card ≤ _
  calc
    _ = ((anchored.filter event).card : ℝ) / anchored.card * p := by
      rw [← hmarginal, div_mul_div_cancel₀ hanchored]
    _ ≤ (4 * B) * p := mul_le_mul_of_nonneg_right hcond hp.le
    _ ≤ (4 * B) * δ (j) :=
      mul_le_mul_of_nonneg_left (hδlo (j)) (mul_nonneg (by norm_num) hB)
    _ = _ := by ring

/-- Reference bounds for a union of anchored local events supply a single
fixed-quota choice with a bound on the total weighted number of bad incidences.
Each test pays only for the positions it inspects. -/
theorem exists_fixed_quota_sample_with_weighted_window_bound
    {ι α κ υ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (ambient : ι → Finset α) (quota : ι → ℕ) (size : ℕ) (δ : ι → ℝ)
    (indices : Finset κ) (points : Finset α) (coset : α → ι)
    (tests : κ → α → Finset υ)
    (window : κ → α → υ → ι → Finset α)
    (profiles : κ → α → υ → Finset (ι → Finset α))
    (hs : ∀ i, (ambient i).card = size) (hq : ∀ i, 0 < quota i ∧ quota i ≤ size)
    (hδlo : ∀ i, (quota i : ℝ) / size ≤ δ i) (hδhi : ∀ i, δ i < 1)
    (weight : κ → ℝ) (hw : ∀ i ∈ indices, 0 ≤ weight i)
    (bound : κ → α → υ → ℝ)
    (hbound : ∀ i ∈ indices, ∀ t ∈ points, ∀ d ∈ tests i t, 0 ≤ bound i t d)
    (hwindow : ∀ i ∈ indices, ∀ t ∈ points, ∀ d ∈ tests i t,
      t ∈ window i t d (coset t) ∧ (∀ j, window i t d j ⊆ ambient j) ∧
      2 * (∑ j, (window i t d j).card ^ 2) ≤ size ∧
      (∑ j, ((window i t d j).card : ℝ) *
        ((δ j - (quota j : ℝ) / size) / (1 - (quota j : ℝ) / size))) ≤ 1 / 2)
    (href : ∀ i ∈ indices, ∀ t ∈ points, ∀ d ∈ tests i t,
      (∑ chosen ∈ profiles i t d,
        ∏ j, δ j ^ ((chosen j).card - (if j = coset t then 1 else 0)) *
          (1 - δ j) ^ ((window i t d j).card - (chosen j).card)) ≤ bound i t d) :
    let samples := Fintype.piFinset (fun j => (ambient j).powersetCard (quota j))
    let fails := fun i t (sample : ι → Finset α) => t ∈ sample (coset t) ∧
      ∃ d ∈ tests i t, (fun j => sample j ∩ window i t d j) ∈ profiles i t d
    ∃ sample ∈ samples,
      (∑ i ∈ indices, weight i * ((points.filter (fun t => fails i t sample)).card : ℝ)) ≤
        ∑ i ∈ indices, weight i * ∑ t ∈ points, 4 * δ (coset t) * ∑ d ∈ tests i t, bound i t d := by
  classical
  let samples := Fintype.piFinset (fun j => (ambient j).powersetCard (quota j))
  let fails := fun i t (sample : ι → Finset α) => t ∈ sample (coset t) ∧
    ∃ d ∈ tests i t, (fun j => sample j ∩ window i t d j) ∈ profiles i t d
  have hnonempty : samples.Nonempty := by
    apply Fintype.piFinset_nonempty.mpr
    intro j
    apply Finset.card_pos.mp
    rw [Finset.card_powersetCard, hs j]
    exact Nat.choose_pos (hq j).2
  change ∃ sample ∈ samples, _ ≤ _
  apply exists_sample_with_weighted_bad_count_le samples hnonempty indices points fails weight hw
    (fun i t => 4 * δ (coset t) * ∑ d ∈ tests i t, bound i t d)
  intro i hi t ht
  let bad (d : υ) := samples.filter (fun sample => t ∈ sample (coset t) ∧
    (fun j => sample j ∩ window i t d j) ∈ profiles i t d)
  have heq : samples.filter (fails i t) = (tests i t).biUnion bad := by
    ext sample
    simp only [Finset.mem_filter, Finset.mem_biUnion, fails, bad]
    constructor
    · rintro ⟨hsample, ha, d, hd, hb⟩
      exact ⟨d, hd, hsample, ha, hb⟩
    · rintro ⟨d, hd, hsample, ha, hb⟩
      exact ⟨hsample, ha, d, hd, hb⟩
  rw [heq, Finset.mul_sum]
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr Finset.card_biUnion_le)
    (Nat.cast_nonneg _)).trans ?_
  rw [Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_le_sum
  intro d hd
  obtain ⟨ha, hsub, hbudget, hround⟩ := hwindow i hi t ht d hd
  exact joint_anchored_window_probability_le ambient (window i t d) quota size δ
    (coset t) t ha (profiles i t d) hs hsub hq hδlo hδhi hbudget hround
    (bound i t d) (hbound i hi t ht d hd) (href i hi t ht d hd)

/-- Splitting an anchored window into its cosets leaves its pointwise
independent-sampling weight unchanged. -/
theorem anchored_reference_weight_eq_pointwise {ι α : Type*}
    [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (coset : α → ι) (δ : ι → ℝ) (window chosen : Finset α) (anchor : α)
    (ha : anchor ∈ window) (hchosen : chosen ⊆ window.erase anchor) :
    (∏ i, δ i ^ (((insert anchor chosen).filter (fun t => coset t = i)).card -
        (if i = coset anchor then 1 else 0)) *
        (1 - δ i) ^ ((window.filter (fun t => coset t = i)).card -
          ((insert anchor chosen).filter (fun t => coset t = i)).card)) =
      (∏ t ∈ chosen, δ (coset t)) * ∏ t ∈ window.erase anchor \ chosen, (1 - δ (coset t)) := by
  have hnot : anchor ∉ chosen := fun h => (Finset.mem_erase.mp (hchosen h)).1 rfl
  have hsettle : insert anchor chosen ⊆ window := by
    exact Finset.insert_subset_iff.mpr ⟨ha, hchosen.trans (Finset.erase_subset _ _)⟩
  have hinc (i : ι) : ((insert anchor chosen).filter (fun t => coset t = i)).card -
      (if i = coset anchor then 1 else 0) = (chosen.filter (fun t => coset t = i)).card := by
    rw [Finset.filter_insert]
    by_cases hi : i = coset anchor
    · subst i
      simpa only [ite_true, Finset.card_insert_of_notMem (fun h => hnot (Finset.mem_filter.mp h).1),
        Nat.add_sub_cancel]
    · rw [if_neg hi, if_neg (Ne.symm hi), Nat.sub_zero]
  have hexc (i : ι) : (window.filter (fun t => coset t = i)).card -
      ((insert anchor chosen).filter (fun t => coset t = i)).card =
      ((window.erase anchor \ chosen).filter (fun t => coset t = i)).card := by
    rw [← Finset.card_sdiff_of_subset (Finset.filter_subset_filter _ hsettle)]
    congr 1
    ext t
    by_cases ht : t = anchor
    · subst t
      simp
    · simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase,
        ht, false_or, not_false_eq_true, true_and]
      tauto
  simp_rw [hinc, hexc]
  rw [Finset.prod_mul_distrib, ← Finset.prod_fiberwise' chosen coset δ,
    ← Finset.prod_fiberwise' (window.erase anchor \ chosen) coset (fun i => 1 - δ i)]
  simp only [Finset.prod_const]

/-- The same anchored event has the same Bernoulli weight when expressed on
the original finite window or as a collection of its coset profiles. -/
theorem anchored_reference_event_weight_eq_pointwise {ι α : Type*}
    [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (coset : α → ι) (δ : ι → ℝ) (window : Finset α) (anchor : α)
    (ha : anchor ∈ window) (event : Finset α → Prop) [DecidablePred event] :
    let source := (window.erase anchor).powerset.filter event
    let project := fun (chosen : Finset α) i => (insert anchor chosen).filter (fun t => coset t = i)
    (∑ chosen ∈ source.image project,
      ∏ i, δ i ^ ((chosen i).card - (if i = coset anchor then 1 else 0)) *
        (1 - δ i) ^ ((window.filter (fun t => coset t = i)).card - (chosen i).card)) =
    ∑ chosen ∈ source,
      (∏ t ∈ chosen, δ (coset t)) * ∏ t ∈ window.erase anchor \ chosen, (1 - δ (coset t)) := by
  classical
  let source := (window.erase anchor).powerset.filter event
  let project := fun (chosen : Finset α) i => (insert anchor chosen).filter (fun t => coset t = i)
  have hsub (chosen : Finset α) (h : chosen ∈ source) : chosen ⊆ window.erase anchor :=
    Finset.mem_powerset.mp (Finset.mem_filter.mp h).1
  have hinj : Set.InjOn project (source : Set (Finset α)) := by
    intro a ha' b hb' hab
    ext t
    by_cases ht : t = anchor
    · subst t
      have hna : anchor ∉ a := fun h => (Finset.mem_erase.mp (hsub a ha' h)).1 rfl
      have hnb : anchor ∉ b := fun h => (Finset.mem_erase.mp (hsub b hb' h)).1 rfl
      simp only [hna, hnb]
    · have hh := congrArg (fun set : Finset α => t ∈ set) (congrFun hab (coset t))
      simpa [project, ht] using hh
  change (∑ chosen ∈ source.image project,
    ∏ i, δ i ^ ((chosen i).card - (if i = coset anchor then 1 else 0)) *
      (1 - δ i) ^ ((window.filter (fun t => coset t = i)).card - (chosen i).card)) = _
  rw [Finset.sum_image hinj]
  exact Finset.sum_congr rfl fun chosen hc =>
    anchored_reference_weight_eq_pointwise coset δ window chosen anchor ha (hsub chosen hc)

private theorem anchored_inspection_mem_projected_event_iff {ι α : Type*}
    [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (coset : α → ι) (window : Finset α) (anchor : α) (sample : ι → Finset α)
    (ha : anchor ∈ window) (hsel : anchor ∈ sample (coset anchor))
    (event : Finset α → Prop) [DecidablePred event] :
    let source := (window.erase anchor).powerset.filter event
    let project := fun (chosen : Finset α) i => (insert anchor chosen).filter (fun t => coset t = i)
    (fun i => sample i ∩ window.filter (fun t => coset t = i)) ∈ source.image project ↔
      event ((window.erase anchor).filter (fun t => t ∈ sample (coset t))) := by
  classical
  let chosen := (window.erase anchor).filter (fun t => t ∈ sample (coset t))
  let source := (window.erase anchor).powerset.filter event
  let project := fun (chosen : Finset α) i => (insert anchor chosen).filter (fun t => coset t = i)
  have hproj : project chosen = fun i => sample i ∩ window.filter (fun t => coset t = i) := by
    funext i
    ext x
    by_cases hx : x = anchor
    · subst x
      by_cases hi : coset anchor = i
      · subst i
        simp [project, hsel, ha]
      · simp [project, hi]
    · simp only [project, chosen, Finset.mem_filter, Finset.mem_insert, Finset.mem_inter,
        Finset.mem_erase, hx, false_or]
      constructor
      · rintro ⟨⟨hw, hp⟩, hi⟩
        exact ⟨hi ▸ hp, hw.2, hi⟩
      · rintro ⟨hp, hw, hi⟩
        exact ⟨⟨⟨hx, hw⟩, hi.symm ▸ hp⟩, hi⟩
  change (fun i => sample i ∩ window.filter (fun t => coset t = i)) ∈ source.image project ↔
    event chosen
  rw [← hproj, Finset.mem_image]
  constructor
  · rintro ⟨other, hother, heq⟩
    have hs : other ⊆ window.erase anchor :=
      Finset.mem_powerset.mp (Finset.mem_filter.mp hother).1
    have hsame : other = chosen := by
      ext x
      by_cases hx : x = anchor
      · subst x
        have hn : anchor ∉ other := fun hm => (Finset.mem_erase.mp (hs hm)).1 rfl
        simp [chosen, hn]
      · have hh := congrArg (fun set : Finset α => x ∈ set) (congrFun heq (coset x))
        simpa [project, hx] using hh
    exact hsame ▸ (Finset.mem_filter.mp hother).2
  · intro hc
    exact ⟨chosen, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), hc⟩, rfl⟩

/-- A numerical bound on the total number of inspected positions suffices
for both conditional sampling and integer-quota rounding after partitioning
the window into cosets. -/
theorem coset_window_budgets_of_card {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (coset : α → ι) (window : Finset α) (p δ : ι → ℝ) (upper rounding : ℝ) (size : ℕ)
    (hs : 0 < size) (hpδ : ∀ i, p i ≤ δ i) (hδ : ∀ i, δ i ≤ upper)
    (hu : upper < 1) (hrounding : 0 ≤ rounding)
    (herr : ∀ i, δ i - p i ≤ rounding / (size : ℝ))
    (hcard : 2 * window.card ^ 2 ≤ size)
    (hround : 2 * (window.card : ℝ) * rounding ≤ (size : ℝ) * (1 - upper)) :
    (2 * (∑ i, (window.filter (fun t => coset t = i)).card ^ 2) ≤ size) ∧
      (∑ i, ((window.filter (fun t => coset t = i)).card : ℝ) *
        ((δ i - p i) / (1 - p i))) ≤ 1 / 2 := by
  let n (i : ι) := (window.filter (fun t => coset t = i)).card
  have htotal : (∑ i, n i) = window.card := by
    simpa only [n, Finset.mem_univ, Finset.filter_true] using
      Finset.sum_card_fiberwise_eq_card_filter window Finset.univ coset
  have hsq : (∑ i, n i ^ 2) ≤ window.card ^ 2 := by
    rw [← htotal]
    exact Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => Nat.zero_le _)
  refine ⟨(Nat.mul_le_mul_left 2 hsq).trans hcard, ?_⟩
  have hsR : (0 : ℝ) < size := Nat.cast_pos.mpr hs
  have hupper : 0 < 1 - upper := sub_pos.mpr hu
  have hrat (i : ι) :
      (δ i - p i) / (1 - p i) ≤ rounding / ((size : ℝ) * (1 - upper)) := by
    have hp : p i ≤ upper := (hpδ i).trans (hδ i)
    have hden : 0 < 1 - p i := sub_pos.mpr (hp.trans_lt hu)
    calc
      _ ≤ (rounding / (size : ℝ)) / (1 - p i) := div_le_div_of_nonneg_right (herr i) hden.le
      _ ≤ (rounding / (size : ℝ)) / (1 - upper) :=
        div_le_div_of_nonneg_left (by positivity) hupper (sub_le_sub_left hp 1)
      _ = _ := by rw [div_div]
  change (∑ i, (n i : ℝ) * ((δ i - p i) / (1 - p i))) ≤ 1 / 2
  calc
    _ ≤ ∑ i, (n i : ℝ) * (rounding / ((size : ℝ) * (1 - upper))) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrat i) (Nat.cast_nonneg _)
    _ = (window.card : ℝ) * rounding / ((size : ℝ) * (1 - upper)) := by
      rw [← Finset.sum_mul, mul_div_assoc, ← Nat.cast_sum, htotal]
    _ ≤ 1 / 2 := (div_le_iff₀ (mul_pos hsR hupper)).mpr (by linarith only [hround])

/-- A deterministic fixed-quota sample chosen from pointwise Bernoulli
bounds on local tests. Each test specifies its window and a predicate on
the selected points other than its anchor. -/
theorem exists_fixed_quota_sample_of_pointwise_window_bounds
    {ι α κ υ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (ambient : ι → Finset α) (quota : ι → ℕ) (size : ℕ) (δ : ι → ℝ) (upper rounding : ℝ)
    (indices : Finset κ) (points : Finset α) (coset : α → ι)
    (tests : κ → α → Finset υ) (window : κ → α → υ → Finset α)
    (event : κ → α → υ → Finset α → Prop) [∀ i t d, DecidablePred (event i t d)]
    (hs : 0 < size) (hsize : ∀ i, (ambient i).card = size)
    (hq : ∀ i, 0 < quota i ∧ quota i ≤ size)
    (hδlo : ∀ i, (quota i : ℝ) / size ≤ δ i)
    (hδhi : ∀ i, δ i ≤ upper) (hu : upper < 1) (hrounding : 0 ≤ rounding)
    (herr : ∀ i, δ i - (quota i : ℝ) / size ≤ rounding / (size : ℝ))
    (weight : κ → ℝ) (hw : ∀ i ∈ indices, 0 ≤ weight i)
    (bound : κ → α → υ → ℝ)
    (hb : ∀ i ∈ indices, ∀ t ∈ points, ∀ d ∈ tests i t, 0 ≤ bound i t d)
    (hwindow : ∀ i ∈ indices, ∀ t ∈ points, ∀ d ∈ tests i t,
      t ∈ window i t d ∧ (∀ x ∈ window i t d, x ∈ ambient (coset x)) ∧
      2 * (window i t d).card ^ 2 ≤ size ∧
      2 * ((window i t d).card : ℝ) * rounding ≤ (size : ℝ) * (1 - upper))
    (href : ∀ i ∈ indices, ∀ t ∈ points, ∀ d ∈ tests i t,
      let W := (window i t d).erase t
      (∑ chosen ∈ W.powerset.filter (event i t d),
        (∏ x ∈ chosen, δ (coset x)) * ∏ x ∈ W \ chosen, (1 - δ (coset x))) ≤ bound i t d) :
    let samples := Fintype.piFinset (fun j => (ambient j).powersetCard (quota j))
    let fails := fun i t (sample : ι → Finset α) => t ∈ sample (coset t) ∧
      ∃ d ∈ tests i t, event i t d (((window i t d).erase t).filter (fun x => x ∈ sample (coset x)))
    ∃ sample ∈ samples,
      (∑ i ∈ indices, weight i * ((points.filter (fun t => fails i t sample)).card : ℝ)) ≤
        ∑ i ∈ indices, weight i * ∑ t ∈ points, 4 * δ (coset t) * ∑ d ∈ tests i t, bound i t d := by
  classical
  let part (i : κ) (t : α) (d : υ) (j : ι) := (window i t d).filter (fun x => coset x = j)
  let profiles (i : κ) (t : α) (d : υ) :=
    (((window i t d).erase t).powerset.filter (event i t d)).image
      (fun chosen j => (insert t chosen).filter (fun x => coset x = j))
  have hpart (i : κ) (hi : i ∈ indices) (t : α) (ht : t ∈ points) (d : υ) (hd : d ∈ tests i t) :
      t ∈ part i t d (coset t) ∧ (∀ j, part i t d j ⊆ ambient j) ∧
      2 * (∑ j, (part i t d j).card ^ 2) ≤ size ∧
      (∑ j, ((part i t d j).card : ℝ) *
        ((δ j - (quota j : ℝ) / size) / (1 - (quota j : ℝ) / size))) ≤ 1 / 2 := by
    obtain ⟨ha, hambient, hc, hr⟩ := hwindow i hi t ht d hd
    have hbudget := coset_window_budgets_of_card coset (window i t d)
      (fun j => (quota j : ℝ) / size) δ upper rounding size hs hδlo hδhi hu hrounding herr hc hr
    refine ⟨Finset.mem_filter.mpr ⟨ha, rfl⟩, ?_, hbudget⟩
    intro j x hx
    obtain ⟨hx, hcolor⟩ := Finset.mem_filter.mp hx
    exact hcolor ▸ hambient x hx
  have hprofiles (i : κ) (hi : i ∈ indices) (t : α) (ht : t ∈ points)
      (d : υ) (hd : d ∈ tests i t) :
      (∑ chosen ∈ profiles i t d,
        ∏ j, δ j ^ ((chosen j).card - (if j = coset t then 1 else 0)) *
          (1 - δ j) ^ ((part i t d j).card - (chosen j).card)) ≤ bound i t d := by
    have heq := anchored_reference_event_weight_eq_pointwise coset δ (window i t d) t
      (hwindow i hi t ht d hd).1 (event i t d)
    exact heq.trans_le (href i hi t ht d hd)
  obtain ⟨sample, hsample, hresult⟩ := exists_fixed_quota_sample_with_weighted_window_bound
    ambient quota size δ indices points coset tests part profiles hsize hq hδlo
    (fun j => (hδhi j).trans_lt hu) weight hw bound hb hpart hprofiles
  refine ⟨sample, hsample, ?_⟩
  refine le_trans (le_of_eq ?_) hresult
  apply Finset.sum_congr rfl
  intro i hi
  congr 2
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro t ht
  apply and_congr_right
  intro ht'
  refine ⟨?_, ?_⟩
  · rintro ⟨d, hd, he⟩
    exact ⟨d, hd, (anchored_inspection_mem_projected_event_iff coset (window i t d) t
      sample (hwindow i hi t ht d hd).1 ht' (event i t d)).mpr he⟩
  · rintro ⟨d, hd, he⟩
    exact ⟨d, hd, (anchored_inspection_mem_projected_event_iff coset (window i t d) t
      sample (hwindow i hi t ht d hd).1 ht' (event i t d)).mp he⟩

/-- Rounding a common quarter of the top density preserves the exact
integer `4 : 3` ratio while losing at most four points per coset. -/
theorem exact_share_quota_controls (size : ℕ) (δ : ℝ) (r : ℕ)
    (hs : 0 < size) (hd : δ < 1) (hlarge : 4 ≤ (size : ℝ) * δ)
    (hr : r = 3 ∨ r = 4) :
    let quota := r * ⌊(size : ℝ) * δ / 4⌋₊
    0 < quota ∧ quota ≤ size ∧
      (quota : ℝ) / size ≤ r * δ / 4 ∧
      r * δ / 4 - (quota : ℝ) / size ≤ 4 / (size : ℝ) := by
  let v : ℝ := (size : ℝ) * δ / 4
  let q : ℕ := ⌊v⌋₊
  have hsR : (0 : ℝ) < size := Nat.cast_pos.mpr hs
  have hv : 1 ≤ v := by dsimp [v]; linarith
  have hq : 0 < q := Nat.floor_pos.mpr hv
  have hqhi : (q : ℝ) ≤ v := Nat.floor_le (zero_le_one.trans hv)
  have hqlo : v < (q : ℝ) + 1 := Nat.lt_floor_add_one v
  have hrpos : 0 < r := by rcases hr with rfl | rfl <;> decide
  have hrle : (r : ℝ) ≤ 4 := by rcases hr with rfl | rfl <;> norm_num
  have hv0 := zero_le_one.trans hv
  have hmul : (r : ℝ) * q ≤ (r : ℝ) * v :=
    mul_le_mul_of_nonneg_left hqhi (Nat.cast_nonneg r)
  have hsize : (r : ℝ) * q ≤ size := by
    calc
      _ ≤ 4 * v := hmul.trans (mul_le_mul_of_nonneg_right hrle hv0)
      _ ≤ size := by dsimp [v]; nlinarith only [mul_le_mul_of_nonneg_left hd.le hsR.le]
  change 0 < r * q ∧ r * q ≤ size ∧ _ ≤ _ ∧ _ ≤ _
  refine ⟨Nat.mul_pos hrpos hq, by exact_mod_cast hsize, ?_, ?_⟩
  · apply (div_le_iff₀ hsR).mpr
    change ((r * q : ℕ) : ℝ) ≤ (r : ℝ) * δ / 4 * size
    rw [Nat.cast_mul]
    exact hmul.trans_eq (by dsimp [v]; ring)
  · change (r : ℝ) * δ / 4 - ((r * q : ℕ) : ℝ) / size ≤ 4 / (size : ℝ)
    rw [Nat.cast_mul, sub_le_iff_le_add, ← add_div]
    apply (le_div_iff₀ hsR).mpr
    have h := mul_le_mul_of_nonneg_left hqlo.le (Nat.cast_nonneg r : (0 : ℝ) ≤ r)
    dsimp [v] at h
    linarith only [h, hrle, show (r : ℝ) * δ / 4 * size =
      r * ((size : ℝ) * δ / 4) by ring]

end BalancedCosetProbability

#print axioms BalancedCosetProbability.pattern_probability_le
#print axioms BalancedCosetProbability.card_product_restriction_fiber
#print axioms BalancedCosetProbability.falling_factorial_loss_le_two
#print axioms BalancedCosetProbability.product_loss_le_two
#print axioms BalancedCosetProbability.product_pattern_probability_le_two
#print axioms BalancedCosetProbability.conditioned_pattern_probability_le_two
#print axioms BalancedCosetProbability.rounded_density_pattern_weight_le_two
#print axioms BalancedCosetProbability.rounded_densities_product_weight_le_two
#print axioms BalancedCosetProbability.conditioned_restriction_probability_le_two
#print axioms BalancedCosetProbability.conditioned_window_event_probability_le_four
#print axioms BalancedCosetProbability.exists_sample_with_weighted_bad_count_le
#print axioms BalancedCosetProbability.anchor_probability_eq_density
#print axioms BalancedCosetProbability.exists_fixed_quota_sample_with_weighted_window_bound
#print axioms BalancedCosetProbability.anchored_reference_weight_eq_pointwise
#print axioms BalancedCosetProbability.anchored_reference_event_weight_eq_pointwise
#print axioms BalancedCosetProbability.coset_window_budgets_of_card
#print axioms BalancedCosetProbability.exists_fixed_quota_sample_of_pointwise_window_bounds
#print axioms BalancedCosetProbability.exact_share_quota_controls
