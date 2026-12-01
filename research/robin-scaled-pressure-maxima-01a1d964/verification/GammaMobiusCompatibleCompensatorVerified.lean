import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic

/-!
Exact cancellation of a Robin kernel on its first unit interval.
The caller supplies the formula for its restriction to that interval.
-/

open scoped BigOperators

noncomputable section

namespace GammaMobiusSixteenTerm

def leftFactors : Finset ℕ := {34, 42, 43, 51}
def rightFactors : Finset ℕ := {55, 59, 61, 65}

private def weight (n : ℕ) : ℝ := ArithmeticFunction.moebius n

private theorem weight_mul {m n : ℕ} (h : m.Coprime n) :
    weight (m * n) = weight m * weight n := by
  simp only [weight, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h,
    Int.cast_mul]

private theorem weight_prime {p : ℕ} (hp : p.Prime) : weight p = -1 := by
  simp [weight, ArithmeticFunction.moebius_apply_prime hp]

private theorem weight_two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h : p.Coprime q) : weight (p * q) = 1 := by
  rw [weight_mul h, weight_prime hp, weight_prime hq]
  norm_num

private theorem weight_34 : weight 34 = 1 :=
  weight_two_primes (p := 2) (q := 17) (by decide) (by decide) (by decide)

private theorem weight_42 : weight 42 = -1 := by
  change weight (6 * 7) = -1
  rw [weight_mul (by decide), weight_prime (show Nat.Prime 7 by decide)]
  change weight (2 * 3) * (-1) = -1
  rw [weight_two_primes (by decide) (by decide) (by decide), one_mul]

private theorem weight_43 : weight 43 = -1 := weight_prime (by decide)

private theorem weight_51 : weight 51 = 1 :=
  weight_two_primes (p := 3) (q := 17) (by decide) (by decide) (by decide)

private theorem weight_55 : weight 55 = 1 :=
  weight_two_primes (p := 5) (q := 11) (by decide) (by decide) (by decide)

private theorem weight_59 : weight 59 = -1 := weight_prime (by decide)

private theorem weight_61 : weight 61 = -1 := weight_prime (by decide)

private theorem weight_65 : weight 65 = 1 :=
  weight_two_primes (p := 5) (q := 13) (by decide) (by decide) (by decide)

private theorem left_mass : (∑ a ∈ leftFactors, weight a) = 0 := by
  norm_num [leftFactors, Finset.sum_insert, weight_34, weight_42, weight_43, weight_51]

private theorem left_linear : (∑ a ∈ leftFactors, weight a * (a : ℝ)) = 0 := by
  norm_num [leftFactors, Finset.sum_insert, weight_34, weight_42, weight_43, weight_51]

private theorem right_linear : (∑ b ∈ rightFactors, weight b * (b : ℝ)) = 0 := by
  norm_num [rightFactors, Finset.sum_insert, weight_55, weight_59, weight_61, weight_65]

private theorem left_bounds {a : ℕ} (ha : a ∈ leftFactors) : 34 ≤ a ∧ a ≤ 51 := by
  simp only [leftFactors, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl <;> decide

private theorem right_bounds {b : ℕ} (hb : b ∈ rightFactors) : 55 ≤ b ∧ b ≤ 65 := by
  simp only [rightFactors, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl | rfl | rfl <;> decide

private theorem factors_coprime {a b : ℕ}
    (ha : a ∈ leftFactors) (hb : b ∈ rightFactors) : a.Coprime b := by
  simp only [leftFactors, Finset.mem_insert, Finset.mem_singleton] at ha
  simp only [rightFactors, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases ha with rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl <;> decide

/-- The sixteen Möbius coefficients cancel at each shared scale where the
actual kernel has the indicated first-interval expression. -/
theorem sixteen_term_cancel (g : ℝ → ℝ) {C t : ℝ}
    (hfirst : ∀ y : ℝ, 1 < y → y < 2 → g y = C * (y - 1) - y * Real.log y)
    (ht₁ : 1 / 1870 < t) (ht₂ : t < 2 / 3315) :
    (∑ a ∈ leftFactors, ∑ b ∈ rightFactors,
      (ArithmeticFunction.moebius (a * b) : ℝ) * g ((a : ℝ) * b * t)) = 0 := by
  have ht : 0 < t := lt_trans (by norm_num) ht₁
  have h₁ : 1 < 1870 * t := by linarith
  have h₂ : 3315 * t < 2 := by linarith
  let l : ℕ → ℝ := fun a => weight a * a
  let r : ℕ → ℝ := fun b => weight b * b
  let expanded (a b : ℕ) :=
    weight a * (-C * weight b)
      + l a * (r b * (t * (C - Real.log t)))
      - (l a * Real.log a) * (r b * t)
      - l a * ((r b * Real.log b) * t)
  have expand {a b : ℕ} (ha : a ∈ leftFactors) (hb : b ∈ rightFactors) :
      weight (a * b) * g ((a : ℝ) * b * t) = expanded a b := by
    obtain ⟨ha₁, ha₂⟩ := left_bounds ha
    obtain ⟨hb₁, hb₂⟩ := right_bounds hb
    have ha₀ : 0 < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
    have hb₀ : 0 < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
    have hlow : (1870 : ℝ) ≤ (a : ℝ) * b := by
      exact_mod_cast (show 1870 ≤ a * b from Nat.mul_le_mul ha₁ hb₁)
    have hhigh : (a : ℝ) * b ≤ 3315 := by
      exact_mod_cast (show a * b ≤ 3315 from Nat.mul_le_mul ha₂ hb₂)
    have hy₁ : 1 < (a : ℝ) * b * t :=
      h₁.trans_le (mul_le_mul_of_nonneg_right hlow ht.le)
    have hy₂ : (a : ℝ) * b * t < 2 :=
      (mul_le_mul_of_nonneg_right hhigh ht.le).trans_lt h₂
    rw [weight_mul (factors_coprime ha hb), hfirst _ hy₁ hy₂,
      Real.log_mul (mul_ne_zero ha₀.ne' hb₀.ne') ht.ne',
      Real.log_mul ha₀.ne' hb₀.ne']
    dsimp [expanded, l, r]
    ring
  change (∑ a ∈ leftFactors, ∑ b ∈ rightFactors,
    weight (a * b) * g ((a : ℝ) * b * t)) = 0
  have expand_sum :
      (∑ a ∈ leftFactors, ∑ b ∈ rightFactors,
        weight (a * b) * g ((a : ℝ) * b * t)) =
      (∑ a ∈ leftFactors, ∑ b ∈ rightFactors, expanded a b) :=
    Finset.sum_congr rfl fun _ ha =>
      Finset.sum_congr rfl fun _ hb => expand ha hb
  rw [expand_sum]
  simp only [expanded, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [← Finset.sum_mul_sum, ← Finset.sum_mul_sum, ← Finset.sum_mul_sum,
    ← Finset.sum_mul_sum]
  have ll : (∑ a ∈ leftFactors, l a) = 0 := left_linear
  have rr : (∑ b ∈ rightFactors, r b * t) = 0 := by
    rw [← Finset.sum_mul]
    change (∑ b ∈ rightFactors, weight b * (b : ℝ)) * t = 0
    rw [right_linear, zero_mul]
  simp [left_mass, ll, rr]

def blockModulus : ℕ := 79004996070

def blockIndex (m a b : ℕ) : ℕ := blockModulus / (a * b) * m

private theorem complement_properties {a b : ℕ}
    (ha : a ∈ leftFactors) (hb : b ∈ rightFactors) :
    a * b ∣ blockModulus ∧ (blockModulus / (a * b)).Coprime (a * b) := by
  simp only [leftFactors, Finset.mem_insert, Finset.mem_singleton] at ha
  simp only [rightFactors, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases ha with rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl <;>
    decide

private theorem weight_left_sq {a : ℕ} (ha : a ∈ leftFactors) : weight a ^ 2 = 1 := by
  simp only [leftFactors, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl <;>
    norm_num [weight_34, weight_42, weight_43, weight_51]

private theorem weight_right_sq {b : ℕ} (hb : b ∈ rightFactors) : weight b ^ 2 = 1 := by
  simp only [rightFactors, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl | rfl | rfl <;>
    norm_num [weight_55, weight_59, weight_61, weight_65]

/-- Each actual integer block cancels before any averaging of the common scale. -/
theorem integer_block_cancel (g : ℝ → ℝ) {C x : ℝ} {m : ℕ}
    (hfirst : ∀ y : ℝ, 1 < y → y < 2 → g y = C * (y - 1) - y * Real.log y)
    (hm : 0 < m) (hmL : blockModulus.Coprime m)
    (hx₁ : 1 / 1870 < x / ((blockModulus : ℝ) * m))
    (hx₂ : x / ((blockModulus : ℝ) * m) < 2 / 3315) :
    (∑ a ∈ leftFactors, ∑ b ∈ rightFactors,
      (ArithmeticFunction.moebius (blockIndex m a b) : ℝ) *
        g (x / (blockIndex m a b : ℝ))) = 0 := by
  have hentry {a b : ℕ} (ha : a ∈ leftFactors) (hb : b ∈ rightFactors) :
      weight (blockIndex m a b) * g (x / (blockIndex m a b : ℝ)) =
        (weight blockModulus * weight m) *
          (weight (a * b) * g ((a : ℝ) * b * (x / ((blockModulus : ℝ) * m)))) := by
    obtain ⟨hdvd, hcop⟩ := complement_properties ha hb
    have hsplit : blockModulus / (a * b) * (a * b) = blockModulus :=
      Nat.div_mul_cancel hdvd
    have hsplitReal :
        (↑(blockModulus / (a * b)) : ℝ) * ((a : ℝ) * b) = blockModulus := by
      exact_mod_cast hsplit
    have hdm : (blockModulus / (a * b)).Coprime m :=
      hmL.of_dvd_left ⟨a * b, hsplit.symm⟩
    have hd : (↑(blockModulus / (a * b)) : ℝ) ≠ 0 := by
      intro h
      rw [h, zero_mul] at hsplitReal
      norm_num [blockModulus] at hsplitReal
    have hmReal : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    have haReal : (a : ℝ) ≠ 0 := by
      exact_mod_cast (show a ≠ 0 by have := (left_bounds ha).1; omega)
    have hbReal : (b : ℝ) ≠ 0 := by
      exact_mod_cast (show b ≠ 0 by have := (right_bounds hb).1; omega)
    have harg :
        x / (blockIndex m a b : ℝ) =
          (a : ℝ) * b * (x / ((blockModulus : ℝ) * m)) := by
      rw [blockIndex, Nat.cast_mul, ← hsplitReal]
      field_simp
    have hweight := weight_mul hcop
    rw [hsplit] at hweight
    have hk : weight (a * b) ^ 2 = 1 := by
      rw [weight_mul (factors_coprime ha hb), mul_pow, weight_left_sq ha, weight_right_sq hb,
        one_mul]
    rw [harg, blockIndex, weight_mul hdm, hweight]
    calc
      _ = (weight (blockModulus / (a * b)) * weight m) *
            g ((a : ℝ) * b * (x / ((blockModulus : ℝ) * m))) * weight (a * b) ^ 2 := by
        rw [hk, mul_one]
      _ = _ := by ring
  have hzero : (∑ a ∈ leftFactors, ∑ b ∈ rightFactors,
      weight (a * b) * g ((a : ℝ) * b * (x / ((blockModulus : ℝ) * m)))) = 0 :=
    sixteen_term_cancel g hfirst hx₁ hx₂
  change (∑ a ∈ leftFactors, ∑ b ∈ rightFactors,
    weight (blockIndex m a b) * g (x / (blockIndex m a b : ℝ))) = 0
  calc
    _ = ∑ a ∈ leftFactors, ∑ b ∈ rightFactors,
        (weight blockModulus * weight m) *
          (weight (a * b) * g ((a : ℝ) * b * (x / ((blockModulus : ℝ) * m)))) :=
      Finset.sum_congr rfl fun _ ha => Finset.sum_congr rfl fun _ hb => hentry ha hb
    _ = (weight blockModulus * weight m) *
          (∑ a ∈ leftFactors, ∑ b ∈ rightFactors,
            weight (a * b) * g ((a : ℝ) * b * (x / ((blockModulus : ℝ) * m)))) := by
      simp only [Finset.mul_sum]
    _ = 0 := by rw [hzero, mul_zero]

private theorem block_gcd {m a b : ℕ} (hm : blockModulus.Coprime m)
    (ha : a ∈ leftFactors) (hb : b ∈ rightFactors) :
    (blockIndex m a b).gcd blockModulus = blockModulus / (a * b) := by
  let d := blockModulus / (a * b)
  have hk := (complement_properties ha hb).1
  have hsplit : d * (a * b) = blockModulus := Nat.div_mul_cancel hk
  have hcop : m.Coprime (a * b) := (hm.of_dvd_left hk).symm
  change (d * m).gcd blockModulus = d
  calc
    _ = (d * m).gcd (d * (a * b)) := congrArg (Nat.gcd (d * m)) hsplit.symm
    _ = d := by rw [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]

private theorem pairProduct_injective :
    Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) ↑(leftFactors ×ˢ rightFactors) :=
  Finset.injOn_of_card_image_eq (by decide)

/-- Each retained integer determines its pair of factors and its coprime block index. -/
theorem block_coordinates_injective {m m' a a' b b' : ℕ}
    (hm : blockModulus.Coprime m) (hm' : blockModulus.Coprime m')
    (ha : a ∈ leftFactors) (ha' : a' ∈ leftFactors)
    (hb : b ∈ rightFactors) (hb' : b' ∈ rightFactors)
    (heq : blockIndex m a b = blockIndex m' a' b') :
    m = m' ∧ a = a' ∧ b = b' := by
  have hsplit : blockModulus / (a * b) * (a * b) = blockModulus :=
    Nat.div_mul_cancel (complement_properties ha hb).1
  have hsplit' : blockModulus / (a' * b') * (a' * b') = blockModulus :=
    Nat.div_mul_cancel (complement_properties ha' hb').1
  have hd : blockModulus / (a * b) = blockModulus / (a' * b') := by
    rw [← block_gcd hm ha hb, ← block_gcd hm' ha' hb', heq]
  have hdpos : 0 < blockModulus / (a * b) := by
    apply Nat.pos_of_ne_zero
    intro h
    rw [h, zero_mul] at hsplit
    norm_num [blockModulus] at hsplit
  have hp : a * b = a' * b' := Nat.eq_of_mul_eq_mul_left hdpos
    (hsplit.trans (by rw [hd]; exact hsplit'.symm))
  have pair_eq : (a, b) = (a', b') :=
    pairProduct_injective (Finset.mk_mem_product ha hb) (Finset.mk_mem_product ha' hb') hp
  have hm_eq : m = m' := Nat.eq_of_mul_eq_mul_left hdpos
    (by simpa only [blockIndex, hd] using heq)
  exact ⟨hm_eq, congrArg Prod.fst pair_eq, congrArg Prod.snd pair_eq⟩

private def positiveRamp (y : ℝ) : ℝ := max (y - 1) 0

private def harmonicRamp (y : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 (Nat.floor y), positiveRamp (y / k)

private def logarithmicRamp (y : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 (Nat.floor y),
    ((Real.log k + Real.eulerMascheroniConstant) * positiveRamp (y / k) -
      (y / k * Real.log (y / k) - y / k + 1))

/-- The centered Robin kernel with the two ramp compensations at scales 2 and 4. -/
def robinMobiusKernel (lam eta y : ℝ) : ℝ :=
  logarithmicRamp y - lam * (harmonicRamp y - 2 * harmonicRamp (y / 2)) -
    eta * (harmonicRamp y - 4 * harmonicRamp (y / 2) + 4 * harmonicRamp (y / 4))

private theorem robinMobiusKernel_first {lam eta y : ℝ} (hy₁ : 1 < y) (hy₂ : y < 2) :
    robinMobiusKernel lam eta y =
      (1 + Real.eulerMascheroniConstant - lam - eta) * (y - 1) - y * Real.log y := by
  have hy : 0 ≤ y := by linarith
  have hfloor : Nat.floor y = 1 := (Nat.floor_eq_iff hy).2 (by constructor <;> norm_num <;> linarith)
  have hfloor2 : Nat.floor (y / 2) = 0 := Nat.floor_eq_zero.mpr (by linarith)
  have hfloor4 : Nat.floor (y / 4) = 0 := Nat.floor_eq_zero.mpr (by linarith)
  have hempty : Finset.Icc (1 : ℕ) 0 = ∅ := Finset.Icc_eq_empty_of_lt (by decide)
  unfold robinMobiusKernel logarithmicRamp harmonicRamp
  rw [hfloor, hfloor2, hfloor4, Finset.Icc_self, hempty]
  simp [positiveRamp, max_eq_left (by linarith : 0 ≤ y - 1)]
  ring

/-- The exact cancellation for the original finite ramp kernel and its compensations. -/
theorem robin_kernel_block_cancel {lam eta x : ℝ} {m : ℕ}
    (hm : 0 < m) (hmL : blockModulus.Coprime m)
    (hx₁ : 1 / 1870 < x / ((blockModulus : ℝ) * m))
    (hx₂ : x / ((blockModulus : ℝ) * m) < 2 / 3315) :
    (∑ a ∈ leftFactors, ∑ b ∈ rightFactors,
      (ArithmeticFunction.moebius (blockIndex m a b) : ℝ) *
        robinMobiusKernel lam eta (x / (blockIndex m a b : ℝ))) = 0 :=
  integer_block_cancel _ (fun _ hy₁ hy₂ => robinMobiusKernel_first hy₁ hy₂) hm hmL hx₁ hx₂

def block (m : ℕ) : Finset ℕ :=
  (leftFactors ×ˢ rightFactors).image fun p => blockIndex m p.1 p.2

/-- Removing any finite collection of eligible blocks from an arithmetic sum preserves
its value. The same statement can be applied at each shared observation scale. -/
theorem remove_blocks_sum_cancel {lam eta x : ℝ} {blocks support : Finset ℕ}
    (hblocks : ∀ m ∈ blocks, 0 < m ∧ blockModulus.Coprime m ∧
        1 / 1870 < x / ((blockModulus : ℝ) * m) ∧
        x / ((blockModulus : ℝ) * m) < 2 / 3315)
    (hsub : blocks.biUnion block ⊆ support) :
    (∑ n ∈ support \ blocks.biUnion block,
      (ArithmeticFunction.moebius n : ℝ) * robinMobiusKernel lam eta (x / n)) =
    ∑ n ∈ support, (ArithmeticFunction.moebius n : ℝ) * robinMobiusKernel lam eta (x / n) := by
  let summand (n : ℕ) := (ArithmeticFunction.moebius n : ℝ) *
    robinMobiusKernel lam eta (x / n)
  have hinj (m : ℕ) (hm : m ∈ blocks) :
      Set.InjOn (fun p : ℕ × ℕ => blockIndex m p.1 p.2) ↑(leftFactors ×ˢ rightFactors) := by
    intro p hp q hq hpq
    obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hp
    obtain ⟨hq₁, hq₂⟩ := Finset.mem_product.mp hq
    have hcop := (hblocks m hm).2.1
    obtain ⟨_, hfirst, hsecond⟩ :=
      block_coordinates_injective hcop hcop hp₁ hq₁ hp₂ hq₂ hpq
    exact Prod.ext hfirst hsecond
  have hdisj : (↑blocks : Set ℕ).PairwiseDisjoint block := by
    intro m hm m' hm' hne
    refine Finset.disjoint_left.mpr ?_
    intro n hn hn'
    obtain ⟨a, ha, haeq⟩ := Finset.mem_image.mp hn
    obtain ⟨b, hb, hbeq⟩ := Finset.mem_image.mp hn'
    obtain ⟨ha₁, ha₂⟩ := Finset.mem_product.mp ha
    obtain ⟨hb₁, hb₂⟩ := Finset.mem_product.mp hb
    exact hne (block_coordinates_injective (hblocks m hm).2.1 (hblocks m' hm').2.1
      ha₁ hb₁ ha₂ hb₂ (haeq.trans hbeq.symm)).1
  have hsum : (∑ n ∈ blocks.biUnion block, summand n) = 0 := by
    rw [Finset.sum_biUnion hdisj]
    apply Finset.sum_eq_zero
    intro m hm
    obtain ⟨hm₀, hcop, h₁, h₂⟩ := hblocks m hm
    rw [block, Finset.sum_image (hinj m hm), Finset.sum_product]
    exact robin_kernel_block_cancel hm₀ hcop h₁ h₂
  change (∑ n ∈ support \ blocks.biUnion block, summand n) = ∑ n ∈ support, summand n
  simpa only [hsum, add_zero] using (Finset.sum_sdiff hsub (f := summand))


private theorem block_mem_upper_half {x : ℝ} {m a b : ℕ}
    (hm : 0 < m) (ha : a ∈ leftFactors) (hb : b ∈ rightFactors)
    (h₁ : 1 / 1870 < x / ((blockModulus : ℝ) * m))
    (h₂ : x / ((blockModulus : ℝ) * m) < 2 / 3315) :
    0 < blockIndex m a b ∧ x / 2 < (blockIndex m a b : ℝ) ∧ (blockIndex m a b : ℝ) < x := by
  let index := blockIndex m a b
  have hsplit : blockModulus / (a * b) * (a * b) = blockModulus :=
    Nat.div_mul_cancel (complement_properties ha hb).1
  have hdiv : 0 < blockModulus / (a * b) := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, zero_mul] at hsplit
    norm_num [blockModulus] at hsplit
  have hindex : 0 < index := Nat.mul_pos hdiv hm
  have hindexReal : 0 ≤ (index : ℝ) := by positivity
  have hscale : (index : ℝ) * ((a : ℝ) * b) = (blockModulus : ℝ) * m := by
    have h : (↑(blockModulus / (a * b)) : ℝ) * ((a : ℝ) * b) = blockModulus := by
      exact_mod_cast hsplit
    calc
      _ = ((↑(blockModulus / (a * b)) : ℝ) * ((a : ℝ) * b)) * (m : ℝ) := by
        simp only [index, blockIndex, Nat.cast_mul]
        ring
      _ = _ := by rw [h]
  have hlo : (1870 : ℝ) ≤ (a : ℝ) * b := by
    exact_mod_cast (show 1870 ≤ a * b from Nat.mul_le_mul (left_bounds ha).1 (right_bounds hb).1)
  have hhi : (a : ℝ) * b ≤ 3315 := by
    exact_mod_cast (show a * b ≤ 3315 from Nat.mul_le_mul (left_bounds ha).2 (right_bounds hb).2)
  have hL : (0 : ℝ) < blockModulus := by norm_num [blockModulus]
  have hmReal : (0 : ℝ) < m := by exact_mod_cast hm
  have xin : (1 / 1870 : ℝ) * ((blockModulus : ℝ) * m) < x :=
    (lt_div_iff₀ (mul_pos hL hmReal)).1 h₁
  have xout : x < (2 / 3315 : ℝ) * ((blockModulus : ℝ) * m) :=
    (div_lt_iff₀ (mul_pos hL hmReal)).1 h₂
  have hmin := mul_le_mul_of_nonneg_left hlo hindexReal
  have hmax := mul_le_mul_of_nonneg_left hhi hindexReal
  rw [hscale] at hmin hmax
  change 0 < index ∧ x / 2 < (index : ℝ) ∧ (index : ℝ) < x
  exact ⟨hindex, by linarith, by linarith⟩

/-- Every permissible block at a given shared scale, enumerated with a natural cutoff. -/
noncomputable def admissibleBlocks (x : ℝ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 (Nat.floor x)).filter fun m =>
    blockModulus.Coprime m ∧
      1 / 1870 < x / ((blockModulus : ℝ) * m) ∧
      x / ((blockModulus : ℝ) * m) < 2 / 3315

theorem mem_admissibleBlocks {x : ℝ} {m : ℕ} :
    m ∈ admissibleBlocks x ↔ 0 < m ∧ blockModulus.Coprime m ∧
      1 / 1870 < x / ((blockModulus : ℝ) * m) ∧
      x / ((blockModulus : ℝ) * m) < 2 / 3315 := by
  classical
  unfold admissibleBlocks
  rw [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · exact fun ⟨⟨hm, _⟩, hyp⟩ => ⟨hm, hyp⟩
  · rintro ⟨hm, hyp⟩
    have hmReal : (0 : ℝ) < m := by exact_mod_cast hm
    have hL : (0 : ℝ) < blockModulus := by norm_num [blockModulus]
    have h := (lt_div_iff₀ (mul_pos hL hmReal)).1 hyp.2.1
    norm_num [blockModulus] at h
    have hmx : (m : ℝ) ≤ x := by linarith
    exact ⟨⟨hm, (Nat.le_floor_iff' hm.ne').2 hmx⟩, hyp⟩

/-- Removing the union of all eligible blocks preserves the sum at its natural cutoff.
Every deleted integer lies strictly in the upper half of the observation range. -/
theorem actual_cutoff_remove_blocks (lam eta x : ℝ) :
    (∀ n ∈ (admissibleBlocks x).biUnion block, x / 2 < (n : ℝ) ∧ (n : ℝ) < x) ∧
    ((∑ n ∈ Finset.Icc 1 (Nat.floor x) \ (admissibleBlocks x).biUnion block,
      (ArithmeticFunction.moebius n : ℝ) * robinMobiusKernel lam eta (x / n)) =
      ∑ n ∈ Finset.Icc 1 (Nat.floor x),
        (ArithmeticFunction.moebius n : ℝ) * robinMobiusKernel lam eta (x / n)) := by
  have bounds {n : ℕ} (hn : n ∈ (admissibleBlocks x).biUnion block) :
      0 < n ∧ x / 2 < (n : ℝ) ∧ (n : ℝ) < x := by
    obtain ⟨m, hm, hn⟩ := Finset.mem_biUnion.mp hn
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
    obtain ⟨hm₀, _, h₁, h₂⟩ := mem_admissibleBlocks.mp hm
    exact block_mem_upper_half hm₀ ha hb h₁ h₂
  have hsub : (admissibleBlocks x).biUnion block ⊆ Finset.Icc 1 (Nat.floor x) := by
    intro n hn
    obtain ⟨hn₀, _, hnx⟩ := bounds hn
    exact Finset.mem_Icc.mpr ⟨hn₀, (Nat.le_floor_iff' hn₀.ne').2 hnx.le⟩
  exact ⟨fun _ hn => (bounds hn).2,
    remove_blocks_sum_cancel (fun _ hm => mem_admissibleBlocks.mp hm) hsub⟩


/-- The Dirichlet dilation of the compact Mellin compensator. -/
def compactDilation (H : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 (Nat.floor y), H (y / k)

private theorem compatible_argument {x : ℝ} {m a b : ℕ}
    (hm : 0 < m) (ha : a ∈ leftFactors) (hb : b ∈ rightFactors)
    (h₁ : 1 / 1760 < x / ((blockModulus : ℝ) * m))
    (h₂ : x / ((blockModulus : ℝ) * m) < 1 / 1740) :
    21 / 20 < x / (blockIndex m a b : ℝ) ∧
      x / (blockIndex m a b : ℝ) < 2 := by
  have hmReal : 0 < (m : ℝ) := by exact_mod_cast hm
  have hL : 0 < (blockModulus : ℝ) := by norm_num [blockModulus]
  have hsplit := Nat.div_mul_cancel (complement_properties ha hb).1
  have hcast :
      (↑(blockModulus / (a * b)) : ℝ) * ((a : ℝ) * b) = blockModulus := by
    exact_mod_cast hsplit
  have hdiv : 0 < (↑(blockModulus / (a * b)) : ℝ) := by
    have hn : 0 ≤ (↑(blockModulus / (a * b)) : ℝ) := by positivity
    refine lt_of_le_of_ne hn ?_
    intro he
    rw [← he, zero_mul] at hcast
    linarith
  have hscale : (blockIndex m a b : ℝ) * ((a : ℝ) * b) = (blockModulus : ℝ) * m := by
    rw [blockIndex, Nat.cast_mul]
    calc
      _ = ((↑(blockModulus / (a * b)) : ℝ) * ((a : ℝ) * b)) * (m : ℝ) := by ring
      _ = _ := by rw [hcast]
  have hi : 0 < (blockIndex m a b : ℝ) := by
    simpa only [blockIndex, Nat.cast_mul] using mul_pos hdiv hmReal
  have hlo : (1870 : ℝ) ≤ (a : ℝ) * b := by
    exact_mod_cast (show 1870 ≤ a * b from Nat.mul_le_mul (left_bounds ha).1 (right_bounds hb).1)
  have hhi : (a : ℝ) * b ≤ 3315 := by
    exact_mod_cast (show a * b ≤ 3315 from Nat.mul_le_mul (left_bounds ha).2 (right_bounds hb).2)
  have hmin := mul_le_mul_of_nonneg_left hlo hi.le
  have hmax := mul_le_mul_of_nonneg_left hhi hi.le
  rw [hscale] at hmin hmax
  have hx₁ := (lt_div_iff₀ (mul_pos hL hmReal)).1 h₁
  have hx₂ := (div_lt_iff₀ (mul_pos hL hmReal)).1 h₂
  constructor
  · apply (lt_div_iff₀ hi).2
    linarith
  · apply (div_lt_iff₀ hi).2
    linarith

/-- A compact compensator supported below \(21/20\) leaves the inner-window
blocks as exact cancellations, with the actual Möbius coefficients. -/
theorem compensated_robin_block_cancel (H : ℝ → ℝ)
    (hH : ∀ y : ℝ, 21 / 20 ≤ y → H y = 0)
    {lam eta x : ℝ} {m : ℕ} (hm : 0 < m) (hmL : blockModulus.Coprime m)
    (hx₁ : 1 / 1760 < x / ((blockModulus : ℝ) * m))
    (hx₂ : x / ((blockModulus : ℝ) * m) < 1 / 1740) :
    (∑ a ∈ leftFactors, ∑ b ∈ rightFactors,
      (ArithmeticFunction.moebius (blockIndex m a b) : ℝ) *
        (robinMobiusKernel lam eta (x / (blockIndex m a b : ℝ)) -
          compactDilation H (x / (blockIndex m a b : ℝ)))) = 0 := by
  have hterm (a : ℕ) (ha : a ∈ leftFactors) (b : ℕ) (hb : b ∈ rightFactors) :
      compactDilation H (x / (blockIndex m a b : ℝ)) = 0 := by
    let y := x / (blockIndex m a b : ℝ)
    have hy := compatible_argument hm ha hb hx₁ hx₂
    change 21 / 20 < y ∧ y < 2 at hy
    have hfloor : Nat.floor y = 1 := (Nat.floor_eq_iff (by linarith [hy.1])).2
      (by constructor <;> norm_num <;> linarith [hy.1, hy.2])
    change compactDilation H y = 0
    simp [compactDilation, hfloor, hH y hy.1.le]
  calc
    _ = ∑ a ∈ leftFactors, ∑ b ∈ rightFactors,
          (ArithmeticFunction.moebius (blockIndex m a b) : ℝ) *
            robinMobiusKernel lam eta (x / (blockIndex m a b : ℝ)) := by
      refine Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun b hb => ?_))
      rw [hterm a ha b hb, sub_zero]
    _ = 0 := robin_kernel_block_cancel hm hmL (by linarith) (by linarith)

run_cmd
  for theoremName in [``sixteen_term_cancel, ``integer_block_cancel,
      ``block_coordinates_injective, ``robin_kernel_block_cancel,
      ``remove_blocks_sum_cancel, ``actual_cutoff_remove_blocks, ``compensated_robin_block_cancel] do
    for axiomName in (← Lean.collectAxioms theoremName) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected axiom in {theoremName}: {axiomName}"

end GammaMobiusSixteenTerm
