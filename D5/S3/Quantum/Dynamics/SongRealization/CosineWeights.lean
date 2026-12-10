/- GID: D5/S3/Quantum/Dynamics/SongRealization/CosineWeights
   generality: I
   mirror-B: D5/B/S3/Quantum/Dynamics/SongRealization/CosineWeights
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Rational pairwise cosines yield a common sine scale and nonnegative cosine weights. -/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rational cosines and finitely supported cosine weights

The construction follows Song's Lemma 5.1 and the convolution in (5.4)–(5.6).
Frequencies zero and one have positive weight, so modulus one forces the
argument to be a multiple of 2π and the amplitude is then +1.
-/

namespace D5.S3.Quantum.Dynamics.SongRealization

open Real Polynomial.Chebyshev
open scoped BigOperators

theorem commonSinScale {ι : Type*} (θ : ι → ℝ) (zero : ι) (hzero : θ zero = 0)
    (hcos : ∀ i j, ∃ q : ℚ, (q : ℝ) = cos (θ i - θ j)) :
    ∃ d : ℚ, 0 < d ∧ ∀ i, ∃ c s : ℚ,
      (c : ℝ) = cos (θ i) ∧ (s : ℝ) = sin (θ i) / √(d : ℝ) := by
  classical
  have hc : ∀ i, ∃ q : ℚ, (q : ℝ) = cos (θ i) := by
    intro i
    simpa [hzero] using hcos i zero
  choose c hc using hc
  by_cases h : ∃ j, sin (θ j) ≠ 0
  · obtain ⟨j, hj⟩ := h
    let d : ℚ := 1 - c j ^ 2
    have hd : (d : ℝ) = sin (θ j) ^ 2 := by
      simp only [d, Rat.cast_sub, Rat.cast_one, Rat.cast_pow, hc]
      linarith [sin_sq_add_cos_sq (θ j)]
    have hdpos : (0 : ℝ) < d := hd ▸ sq_pos_of_ne_zero hj
    have hroot : √(d : ℝ) = |sin (θ j)| := by rw [hd, sqrt_sq_eq_abs]
    refine ⟨d, by exact_mod_cast hdpos, fun i => ?_⟩
    obtain ⟨q, hq⟩ := hcos i j
    have hp : ((q - c i * c j : ℚ) : ℝ) = sin (θ i) * sin (θ j) := by
      simp only [Rat.cast_sub, Rat.cast_mul, hc, hq, cos_sub]
      ring
    have hdiv : (((q - c i * c j) / d : ℚ) : ℝ) = sin (θ i) / sin (θ j) := by
      rw [Rat.cast_div, hp, hd]
      field_simp
    by_cases hs : 0 ≤ sin (θ j)
    · exact ⟨c i, (q - c i * c j) / d, hc i, by rw [hdiv, hroot, abs_of_nonneg hs]⟩
    · exact ⟨c i, -((q - c i * c j) / d), hc i, by
        rw [Rat.cast_neg, hdiv, hroot, abs_of_nonpos (le_of_not_ge hs), div_neg]⟩
  · refine ⟨1, by norm_num, fun i => ⟨c i, 0, hc i, ?_⟩⟩
    have hi : sin (θ i) = 0 := by
      by_contra hne
      exact h ⟨i, hne⟩
    simp [hi]

theorem harmonicCos {θ : ℝ} {c : ℚ} (hc : (c : ℝ) = cos θ) (n : ℕ) :
    (((T ℚ (n : ℤ)).eval c : ℚ) : ℝ) = cos ((n : ℝ) * θ) := by
  change algebraMap ℚ ℝ ((T ℚ (n : ℤ)).eval c) = _
  rw [algebraMap_eval_T, show algebraMap ℚ ℝ c = cos θ from hc, T_real_cos]
  norm_cast

theorem harmonicSinScale {θ : ℝ} {d c s : ℚ} (hc : (c : ℝ) = cos θ)
    (hs : (s : ℝ) = sin θ / √(d : ℝ)) (n : ℕ) :
    ∃ r : ℚ, (r : ℝ) = sin ((n : ℝ) * θ) / √(d : ℝ) := by
  cases n with
  | zero => exact ⟨0, by simp⟩
  | succ n =>
    refine ⟨(U ℚ (n : ℤ)).eval c * s, ?_⟩
    have hu : (((U ℚ (n : ℤ)).eval c : ℚ) : ℝ) = (U ℝ (n : ℤ)).eval (cos θ) := by
      change algebraMap ℚ ℝ ((U ℚ (n : ℤ)).eval c) = _
      rw [algebraMap_eval_U, show algebraMap ℚ ℝ c = cos θ from hc]
    rw [Rat.cast_mul, hu, hs, ← mul_div_assoc, U_real_cos]
    norm_cast

theorem negativeHarmonic {θ : ℝ} (hθ : cos θ ≠ 1) :
    ∃ n : ℕ, 0 < n ∧ cos ((n : ℝ) * θ) < 0 := by
  let β := arccos (cos θ)
  have hb : 0 < β := arccos_pos.2 (lt_of_le_of_ne (cos_le_one θ) hθ)
  have hbπ : β ≤ π := arccos_le_pi _
  have hcos : cos β = cos θ := cos_arccos (neg_one_le_cos θ) (cos_le_one θ)
  have hm (n : ℕ) : cos ((n : ℝ) * θ) = cos ((n : ℝ) * β) := by
    simpa only [Int.cast_natCast, T_real_cos] using
      congrArg ((T ℝ (n : ℤ)).eval) hcos.symm
  suffices ∃ n : ℕ, 0 < n ∧ π / 2 < (n : ℝ) * β ∧ (n : ℝ) * β ≤ π by
    obtain ⟨n, hn, hlo, hhi⟩ := this
    exact ⟨n, hn, hm n ▸ cos_neg_of_pi_div_two_lt_of_lt hlo (by linarith [pi_pos])⟩
  by_cases h : π / 2 < β
  · exact ⟨1, Nat.one_pos, by simpa using h, by simpa using hbπ⟩
  · let x := π / 2 / β
    refine ⟨⌊x⌋₊ + 1, Nat.succ_pos _, ?_, ?_⟩
    · have hx := (div_lt_iff₀ hb).1 (Nat.lt_floor_add_one x)
      simpa only [Nat.cast_add, Nat.cast_one] using hx
    · have hfloor : (⌊x⌋₊ : ℝ) ≤ π / 2 / β := Nat.floor_le (show 0 ≤ x by positivity)
      have hx := (le_div_iff₀ hb).1 hfloor
      push_cast
      linarith [not_lt.mp h]

theorem cos_two_pi_mul_eq_one_iff (x : ℝ) :
    cos (2 * π * x) = 1 ↔ (x : AddCircle (1 : ℝ)) = 0 := by
  rw [cos_eq_one_iff, AddCircle.coe_eq_zero_iff]
  simp only [zsmul_eq_mul, mul_one]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hp : 0 < 2 * π := by positivity
    exact (mul_left_inj' hp.ne').mp (by simpa only [mul_comm x] using hn)
  · rintro ⟨n, rfl⟩
    exact ⟨n, mul_comm _ _⟩

theorem negativeRationalHarmonic (x : ℝ) (hx : (x : AddCircle (1 : ℝ)) ≠ 0)
    (hcos : ∃ c : ℚ, (c : ℝ) = cos (2 * π * x)) :
    ∃ n : ℕ, 0 < n ∧ ∃ q : ℚ, q < 0 ∧ (q : ℝ) = cos ((n : ℝ) * (2 * π * x)) := by
  obtain ⟨c, hc⟩ := hcos
  obtain ⟨n, hn, hneg⟩ := negativeHarmonic (mt (cos_two_pi_mul_eq_one_iff x).1 hx)
  let q := (T ℚ (n : ℤ)).eval c
  have hq : (q : ℝ) = cos ((n : ℝ) * (2 * π * x)) := harmonicCos hc n
  have hqneg : (q : ℝ) < 0 := hq.symm ▸ hneg
  exact ⟨n, hn, q, by exact_mod_cast hqneg, hq⟩

noncomputable section

public abbrev CosWeights := ℕ →₀ ℚ

@[expose] public def cosEval (t : ℝ) : CosWeights →ₗ[ℚ] ℝ :=
  Finsupp.lsum ℚ fun n => (LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight (cos ((n : ℝ) * t))

public theorem cosEval_eq_sum (b : CosWeights) (t : ℝ) :
    cosEval t b = ∑ n ∈ b.support, (b n : ℝ) * cos ((n : ℝ) * t) := by
  simp [cosEval, Finsupp.lsum_apply, Finsupp.sum, Rat.smul_def]

@[simp] theorem cosEval_single (t : ℝ) (n : ℕ) (q : ℚ) :
    cosEval t (Finsupp.single n q) = (q : ℝ) * cos ((n : ℝ) * t) := by
  simp [cosEval, Finsupp.lsum_single, Rat.smul_def]

def spread (n : ℕ) (b : CosWeights) : CosWeights :=
  ∑ m ∈ b.support, (Finsupp.single (m + n) (b m / 2) +
    Finsupp.single ((m - n) + (n - m)) (b m / 2))

private theorem cos_nat_diff (m n : ℕ) (t : ℝ) :
    cos (((m - n + (n - m) : ℕ) : ℝ) * t) = cos (((m : ℝ) - n) * t) := by
  rcases le_total n m with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.add_zero, Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le h, Nat.zero_add, Nat.cast_sub h]
    rw [show ((n : ℝ) - m) * t = -(((m : ℝ) - n) * t) by ring, cos_neg]

theorem cosEval_spread (b : CosWeights) (n : ℕ) (t : ℝ) :
    cosEval t (spread n b) = cosEval t b * cos ((n : ℝ) * t) := by
  rw [spread, map_sum, cosEval_eq_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro m _
  rw [map_add, cosEval_single, cosEval_single, cos_nat_diff, Nat.cast_add]
  rw [add_mul, sub_mul, cos_add, cos_sub]
  push_cast
  ring

theorem spread_nonneg (b : CosWeights) (hb : ∀ m, 0 ≤ b m) (n k : ℕ) :
    0 ≤ spread n b k := by
  rw [spread, Finsupp.finsetSum_apply]
  apply Finset.sum_nonneg
  intro m _
  simp only [Finsupp.add_apply, Finsupp.single_apply]
  have hm : 0 ≤ b m / 2 := div_nonneg (hb m) (by decide)
  exact add_nonneg (ite_nonneg hm le_rfl)
    (ite_nonneg hm le_rfl)

def cosineFactor (n : ℕ) (a : ℚ) (b : CosWeights) : CosWeights :=
  (1 / (1 + a)) • (a • b + spread n b)

theorem cosEval_cosineFactor (n : ℕ) (a : ℚ) (b : CosWeights) (t : ℝ) :
    cosEval t (cosineFactor n a b) =
      cosEval t b * (((a : ℝ) + cos ((n : ℝ) * t)) / (1 + (a : ℝ))) := by
  rw [cosineFactor, map_smul, map_add, map_smul, cosEval_spread]
  simp only [Rat.smul_def, one_div, Rat.cast_inv, Rat.cast_add, Rat.cast_one]
  ring

theorem cosineFactor_nonneg (n : ℕ) {a : ℚ} (ha : 0 < a)
    (b : CosWeights) (hb : ∀ m, 0 ≤ b m) (k : ℕ) :
    0 ≤ cosineFactor n a b k := by
  simp only [cosineFactor, Finsupp.smul_apply, Finsupp.add_apply, smul_eq_mul]
  have := hb k
  have := spread_nonneg b hb n k
  positivity

theorem cosineFactor_pos (n : ℕ) {a : ℚ} (ha : 0 < a)
    (b : CosWeights) (hb : ∀ m, 0 ≤ b m) {k : ℕ} (hk : 0 < b k) :
    0 < cosineFactor n a b k := by
  simp only [cosineFactor, Finsupp.smul_apply, Finsupp.add_apply, smul_eq_mul]
  have := spread_nonneg b hb n k
  positivity

def initialWeights : CosWeights :=
  Finsupp.single 0 (2 / 3) + Finsupp.single 1 (1 / 3)

theorem weightsForZeros (S : Finset ℝ)
    (hS : ∀ x ∈ S, (x : AddCircle (1 : ℝ)) ≠ 0 ∧
      ∃ c : ℚ, (c : ℝ) = cos (2 * π * x)) :
    ∃ b : CosWeights, (∀ n, 0 ≤ b n) ∧ 0 < b 0 ∧ 0 < b 1 ∧
      (∑ n ∈ b.support, b n) = 1 ∧ ∀ x ∈ S, cosEval (2 * π * x) b = 0 := by
  classical
  suffices ∃ b : CosWeights, (∀ n, 0 ≤ b n) ∧ 0 < b 0 ∧ 0 < b 1 ∧
      cosEval 0 b = 1 ∧ ∀ x ∈ S, cosEval (2 * π * x) b = 0 by
    obtain ⟨b, hb, h0, h1, hn, hzero⟩ := this
    refine ⟨b, hb, h0, h1, ?_, hzero⟩
    rw [cosEval_eq_sum] at hn
    simp only [mul_zero, cos_zero, mul_one] at hn
    exact_mod_cast hn
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨initialWeights, fun k => ?_, ?_, ?_, ?_, by simp⟩
    · simp only [initialWeights, Finsupp.add_apply, Finsupp.single_apply]
      split_ifs <;> norm_num
    · norm_num [initialWeights, Finsupp.add_apply, Finsupp.single_apply]
    · norm_num [initialWeights, Finsupp.add_apply, Finsupp.single_apply]
    · norm_num [initialWeights, cos_zero]
  | @insert x S _ ih =>
    obtain ⟨b, hb, h0, h1, hn, hzero⟩ :=
      ih (fun y hy => hS y (Finset.mem_insert_of_mem hy))
    obtain ⟨n, _, q, hq, hcos⟩ :=
      negativeRationalHarmonic x (hS x (Finset.mem_insert_self _ _)).1
        (hS x (Finset.mem_insert_self _ _)).2
    let a := -q
    have ha : 0 < a := neg_pos.mpr hq
    refine ⟨cosineFactor n a b, cosineFactor_nonneg n ha b hb,
      cosineFactor_pos n ha b hb h0, cosineFactor_pos n ha b hb h1, ?_, ?_⟩
    · rw [cosEval_cosineFactor, hn, mul_zero, cos_zero, one_mul, add_comm (a : ℝ)]
      have haR : (0 : ℝ) < a := by exact_mod_cast ha
      exact div_self (by positivity)
    · intro y hy
      rw [cosEval_cosineFactor]
      rcases Finset.mem_insert.mp hy with rfl | hy
      · rw [← hcos, show (a : ℝ) = -(q : ℝ) by simp only [a, Rat.cast_neg]]
        simp
      · rw [hzero y hy, zero_mul]

public theorem cosEval_unit_iff (b : CosWeights) (hb : ∀ n, 0 ≤ b n)
    (h0 : 0 < b 0) (h1 : 0 < b 1) (hn : (∑ n ∈ b.support, b n) = 1) (t : ℝ) :
    (|cosEval t b| = 1 ↔ ∃ k : ℤ, (k : ℝ) * (2 * π) = t) ∧
      ((∃ k : ℤ, (k : ℝ) * (2 * π) = t) → cosEval t b = 1) := by
  have mass : ∑ n ∈ b.support, (b n : ℝ) = 1 := by exact_mod_cast hn
  have h0m : 0 ∈ b.support := Finsupp.mem_support_iff.mpr h0.ne'
  have h1m : 1 ∈ b.support := Finsupp.mem_support_iff.mpr h1.ne'
  have nonneg (n : ℕ) : (0 : ℝ) ≤ b n := by exact_mod_cast hb n
  have lower : -1 < cosEval t b := by
    have hpos : 0 < ∑ n ∈ b.support, (b n : ℝ) * (1 + cos ((n : ℝ) * t)) := by
      refine Finset.sum_pos' (fun n _ => mul_nonneg (nonneg n) ?_) ⟨0, h0m, ?_⟩
      · linarith [neg_one_le_cos ((n : ℝ) * t)]
      · have h0R : (0 : ℝ) < b 0 := by exact_mod_cast h0
        simp only [Nat.cast_zero, zero_mul, cos_zero]
        positivity
    simp_rw [mul_add, mul_one, Finset.sum_add_distrib, mass, ← cosEval_eq_sum] at hpos
    linarith only [hpos]
  have unit (hl : ∃ k : ℤ, (k : ℝ) * (2 * π) = t) : cosEval t b = 1 := by
    obtain ⟨k, rfl⟩ := hl
    rw [cosEval_eq_sum, ← mass]
    apply Finset.sum_congr rfl
    intro n _
    have harg : (n : ℝ) * ((k : ℝ) * (2 * π)) =
        (((n : ℤ) * k : ℤ) : ℝ) * (2 * π) := by push_cast; ring
    rw [harg, cos_int_mul_two_pi, mul_one]
  refine ⟨⟨fun ha => ?_, fun hl => by simp [unit hl]⟩, unit⟩
  have heq : cosEval t b = 1 := by
    rcases abs_choice (cosEval t b) with h | h
    · rwa [h] at ha
    · rw [h] at ha
      linarith only [lower, ha]
  have hgap : ∑ n ∈ b.support, (b n : ℝ) * (1 - cos ((n : ℝ) * t)) = 0 := by
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, mass, ← cosEval_eq_sum, heq, sub_self]
  have hterms := (Finset.sum_eq_zero_iff_of_nonneg
    (fun n _ => mul_nonneg (nonneg n) (sub_nonneg.mpr (cos_le_one _)))).mp hgap
  have hfirst : (b 1 : ℝ) * (1 - cos t) = 0 := by simpa using hterms 1 h1m
  have hb1 : (0 : ℝ) < b 1 := by exact_mod_cast h1
  exact (cos_eq_one_iff t).mp (sub_eq_zero.mp ((mul_eq_zero.mp hfirst).resolve_left hb1.ne')).symm

public theorem cosEval_normalized_shift (b : CosWeights) (hb : ∀ n, 0 ≤ b n)
    (h0 : 0 < b 0) (h1 : 0 < b 1) (hn : (∑ n ∈ b.support, b n) = 1) (t x : ℝ) :
    (|cosEval (2 * π * (t - x)) b| = 1 ↔
      (t : AddCircle (1 : ℝ)) = (x : AddCircle (1 : ℝ))) ∧
    ((t : AddCircle (1 : ℝ)) = (x : AddCircle (1 : ℝ)) → cosEval (2 * π * (t - x)) b = 1) := by
  have h := cosEval_unit_iff b hb h0 h1 hn (2 * π * (t - x))
  have bridge : (∃ k : ℤ, (k : ℝ) * (2 * π) = 2 * π * (t - x)) ↔
      (t : AddCircle (1 : ℝ)) = (x : AddCircle (1 : ℝ)) := by
    rw [← cos_eq_one_iff, cos_two_pi_mul_eq_one_iff, AddCircle.coe_sub, sub_eq_zero]
  exact ⟨h.1.trans bridge, h.2 ∘ bridge.mpr⟩

theorem weightsForDistinctAngles {ι : Type*} [Fintype ι] (x : ι → ℝ)
    (hinj : Function.Injective (fun i => (x i : AddCircle (1 : ℝ))))
    (hcos : ∀ i j, ∃ q : ℚ, (q : ℝ) = cos (2 * π * (x i - x j))) :
    ∃ b : CosWeights, (∀ n, 0 ≤ b n) ∧ 0 < b 0 ∧ 0 < b 1 ∧
      (∑ n ∈ b.support, b n) = 1 ∧
      (∀ i j, i ≠ j → cosEval (2 * π * (x i - x j)) b = 0) ∧
      ∀ t, (|cosEval t b| = 1 ↔ ∃ k : ℤ, (k : ℝ) * (2 * π) = t) ∧
        ((∃ k : ℤ, (k : ℝ) * (2 * π) = t) → cosEval t b = 1) := by
  classical
  let pairs : Finset (ι × ι) := Finset.univ.filter fun p => p.1 ≠ p.2
  let S := pairs.image fun p => x p.1 - x p.2
  have admissible : ∀ y ∈ S, (y : AddCircle (1 : ℝ)) ≠ 0 ∧
      ∃ c : ℚ, (c : ℝ) = cos (2 * π * y) := by
    intro y hy
    obtain ⟨⟨i, j⟩, hp, rfl⟩ := Finset.mem_image.mp hy
    have hi : i ≠ j := (Finset.mem_filter.mp hp).2
    refine ⟨?_, hcos i j⟩
    rw [AddCircle.coe_sub, sub_ne_zero]
    exact fun h => hi (hinj h)
  obtain ⟨b, hb, h0, h1, hn, hzero⟩ := weightsForZeros S admissible
  refine ⟨b, hb, h0, h1, hn, ?_, cosEval_unit_iff b hb h0 h1 hn⟩
  intro i j hij
  exact hzero _ (Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩)

public theorem songArithmeticAndWeights {Λ : Set (AddCircle (1 : ℝ))}
    (hfinite : Λ.Finite) (hzero : 0 ∈ Λ)
    (hcos : ∀ x y : ℝ, (x : AddCircle (1 : ℝ)) ∈ Λ → (y : AddCircle (1 : ℝ)) ∈ Λ →
      ∃ q : ℚ, cos (2 * π * (x - y)) = (q : ℝ)) :
    ∃ x : Λ → ℝ, (∀ i, (x i : AddCircle (1 : ℝ)) = i.val) ∧ x ⟨0, hzero⟩ = 0 ∧
      ∃ d : ℚ, 0 < d ∧
        (∀ (i : Λ) (n : ℕ), ∃ c s : ℚ,
          (c : ℝ) = cos ((n : ℝ) * (2 * π * x i)) ∧
          (s : ℝ) = sin ((n : ℝ) * (2 * π * x i)) / √(d : ℝ)) ∧
        ∃ b : CosWeights, (∀ n, 0 ≤ b n) ∧ 0 < b 0 ∧ 0 < b 1 ∧
          (∑ n ∈ b.support, b n) = 1 ∧
          (∀ i j, i ≠ j → cosEval (2 * π * (x i - x j)) b = 0) ∧
          ∀ t, (|cosEval t b| = 1 ↔ ∃ k : ℤ, (k : ℝ) * (2 * π) = t) ∧
            ((∃ k : ℤ, (k : ℝ) * (2 * π) = t) → cosEval t b = 1) := by
  classical
  let := hfinite.fintype
  have hrep (i : Λ) : ∃ y : ℝ, (y : AddCircle (1 : ℝ)) = i.val :=
    Quotient.exists_rep i.val
  choose y hy using hrep
  let x (i : Λ) := if i.val = 0 then 0 else y i
  have hx (i : Λ) : (x i : AddCircle (1 : ℝ)) = i.val := by
    by_cases hi : i.val = 0
    · simp [x, hi]
    · simpa [x, hi] using hy i
  have hx0 : x ⟨0, hzero⟩ = 0 := by simp [x]
  have hcos' (i j : Λ) : ∃ q : ℚ, (q : ℝ) = cos (2 * π * (x i - x j)) := by
    have hmem (k : Λ) : (x k : AddCircle (1 : ℝ)) ∈ Λ := hx k ▸ k.property
    obtain ⟨q, hq⟩ := hcos (x i) (x j) (hmem i) (hmem j)
    exact ⟨q, hq.symm⟩
  obtain ⟨d, hd, hs⟩ := commonSinScale (fun i => 2 * π * x i) ⟨0, hzero⟩
    (by simp [hx0]) (by simpa only [mul_sub] using hcos')
  refine ⟨x, hx, hx0, d, hd, ?_, weightsForDistinctAngles x ?_ hcos'⟩
  · intro i n
    obtain ⟨c, s, hc, hs⟩ := hs i
    obtain ⟨z, hz⟩ := harmonicSinScale hc hs n
    exact ⟨_, z, harmonicCos hc n, hz⟩
  · intro i j hij
    exact Subtype.ext ((hx i).symm.trans (hij.trans (hx j)))

end
end D5.S3.Quantum.Dynamics.SongRealization
