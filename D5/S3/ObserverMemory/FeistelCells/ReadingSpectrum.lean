/- GID: D5/S3/ObserverMemory/FeistelCells/ReadingSpectrum
   generality: G
   mirror-B: D5/B/S3/ObserverMemory/FeistelCells/ReadingSpectrum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Readings have multiplicities 2^(d-b) 3^(b-i) and entropy d - b(1 - H(1/4)) bits. -/

import D5.S3.Entropy.MaxEntropy
import D5.S3.ObserverMemory.FeistelCells.Indistinguishability
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Data.Set.Card

/-!
# One public step as a function of the private word or of the mask

A public step of the ring cell adds the reading `F (n, u)` of the private word to known data. Its
distribution is governed by the number `b` of cyclic blocks `10` of the public word `n`.

* `reading_spectrum`: over the `4 ^ d` private words the value `v` of `F (n, u)` is taken
  `2 ^ (d - b) * 3 ^ (b - i)` times, where `i` counts the biased axes with `v k = 0`; exactly
  `2 ^ (d - b) * C(b, i)` values have this multiplicity.
* `masked_reading_spectrum`: with the masked private update `u ↦ R (u ⊕ Δ)` the mask determines the
  next private word bijectively, and the next public step as a function of the mask has the same
  spectrum at the next public word.
* `entropy_reading`: for a uniform private word the reading has `d - b (1 - H(1/4))` bits, the mean
  logarithm of the multiplicity is the complement, and `H(1/4) = 2 - (3/4) log₂ 3`.
-/

set_option autoImplicit false

namespace D5.S3.ObserverMemory.FeistelCells.ReadingSpectrum

open D5.S3.Entropy.MaxEntropy
open D5.S3.ObserverMemory.FeistelCells.Indistinguishability

section Spectrum

variable {d : ℕ}

/-- The number of cyclic blocks `10` of a public word: indices `k` with `n k = 1`,
`n (k + 1) = 0`. -/
noncomputable def blocks (n : Bits d) : ℕ := {k | n k = 1 ∧ n (k + 1) = 0}.ncard

/-- The number of private words `u` with `F (n, u) = v`. -/
noncomputable def readingCount (n v : Bits d) : ℕ := {u : Word d | gates u n = v}.ncard

/-- The tick with the mask `Δ`: the private update is `u ↦ R (u + Δ)`, where `+` is the bitwise sum
of the two-bit codes. -/
def maskedTick (Δ : Word d) (E : Bits d) : State d → State d :=
  tick gates (fun u => turn fun k => u k ^^^ Δ k) E

variable [NeZero d]

private lemma readingCount_eq_card (n v : Bits d) :
    readingCount n v = (Finset.univ.filter fun u : Word d => gates u n = v).card := by
  rw [readingCount, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]

private def biased (n : Bits d) : Finset (ZMod d) :=
  Finset.univ.filter fun k => n (k + 1) = 1 ∧ n (k + 2) = 0

private lemma card_biased (n : Bits d) : (biased n).card = blocks n := by
  rw [blocks, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
  refine Finset.card_equiv (Equiv.addRight (1 : ZMod d)) fun k => ?_
  simp only [biased, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_addRight]
  rw [show k + 1 + 1 = k + 2 by ring]

private lemma blocks_le (n : Bits d) : blocks n ≤ d := by
  have h := Finset.card_le_univ (biased n)
  rwa [card_biased, ZMod.card] at h

private lemma card_not_biased (n : Bits d) :
    (Finset.univ.filter fun k => k ∉ biased n).card = d - blocks n := by
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) fun k => k ∈ biased n
  rw [Finset.filter_univ_mem, card_biased, Finset.card_univ, ZMod.card] at h
  omega

private def zeros (n v : Bits d) : ℕ := ((biased n).filter fun k => v k = 0).card

private lemma zeros_le (n v : Bits d) : zeros n v ≤ blocks n := by
  rw [← card_biased]
  exact Finset.card_filter_le _ _

private def fiber (y z v : ZMod 2) : ℕ := if y = 1 ∧ z = 0 then (if v = 0 then 1 else 3) else 2

private lemma card_axis : ∀ y z v : ZMod 2,
    (Finset.univ.filter fun m : Fin 4 => gate m y z = v).card = fiber y z v := by decide

private lemma readingCount_eq_prod (n v : Bits d) :
    readingCount n v = ∏ k, fiber (n (k + 1)) (n (k + 2)) (v k) := by
  have h : (Finset.univ.filter fun u : Word d => gates u n = v) =
      Fintype.piFinset fun k =>
        Finset.univ.filter fun m : Fin 4 => gate m (n (k + 1)) (n (k + 2)) = v k := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, funext_iff,
      gates]
  rw [readingCount_eq_card, h, Fintype.card_piFinset]
  exact Finset.prod_congr rfl fun k _ => card_axis _ _ _

private lemma readingCount_eq_zeros (n v : Bits d) :
    readingCount n v = 2 ^ (d - blocks n) * 3 ^ (blocks n - zeros n v) := by
  have h1 : ∀ k, fiber (n (k + 1)) (n (k + 2)) (v k) =
      if k ∈ biased n then (if v k = 0 then 1 else 3) else 2 := by
    intro k
    simp only [fiber, biased, Finset.mem_filter, Finset.mem_univ, true_and]
  have h2 := Finset.card_filter_add_card_filter_not (s := biased n) fun k => v k = 0
  rw [card_biased] at h2
  have h3 : ((biased n).filter fun k => ¬ v k = 0).card = blocks n - zeros n v := by
    rw [zeros]; omega
  rw [readingCount_eq_prod, Finset.prod_congr rfl fun k _ => h1 k, Finset.prod_ite,
    Finset.filter_univ_mem, Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const,
    Finset.prod_const, h3, card_not_biased, mul_comm]

/-- The multiplicity of a reading. If `n` has `b` cyclic blocks `10`, then `F (n, u) = v` for
exactly `2 ^ (d - b) * 3 ^ (b - i)` private words `u`, where `i` counts the axes `k` with
`n (k + 1) = 1`, `n (k + 2) = 0` and `v k = 0`. In particular every `v` is taken. -/
private theorem readingCount_eq (n v : Bits d) :
    readingCount n v = 2 ^ (d - blocks n) * 3 ^ (blocks n -
      (Finset.univ.filter fun k => (n (k + 1) = 1 ∧ n (k + 2) = 0) ∧ v k = 0).card) := by
  rw [readingCount_eq_zeros, zeros, biased, Finset.filter_filter]

private lemma readingCount_pos (n v : Bits d) : 0 < readingCount n v := by
  rw [readingCount_eq]
  positivity

private lemma sum_bit {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) : ∑ x, f x = f 0 + f 1 :=
  Fin.sum_univ_two f

open Polynomial in
private lemma card_zeros (n : Bits d) (i : ℕ) :
    (Finset.univ.filter fun v : Bits d => zeros n v = i).card =
      2 ^ (d - blocks n) * (blocks n).choose i := by
  have h1 : ∀ v : Bits d, (X : ℕ[X]) ^ zeros n v =
      ∏ k, if k ∈ biased n then (if v k = 0 then X else 1) else 1 := by
    intro v
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.filter_univ_mem, Finset.prod_ite,
      Finset.prod_const_one, mul_one, Finset.prod_const, zeros]
  have h2 : ∑ v : Bits d, (X : ℕ[X]) ^ zeros n v =
      (X + 1) ^ blocks n * C (2 ^ (d - blocks n)) := by
    rw [Finset.sum_congr rfl fun v _ => h1 v,
      ← Fintype.prod_sum fun k (x : ZMod 2) =>
        if k ∈ biased n then (if x = 0 then (X : ℕ[X]) else 1) else 1]
    have h3 : ∀ k, (∑ x : ZMod 2, if k ∈ biased n then (if x = 0 then (X : ℕ[X]) else 1) else 1) =
        if k ∈ biased n then X + 1 else 2 := by
      intro k
      rw [sum_bit]
      by_cases h4 : k ∈ biased n
      · simp [h4, (by decide : (1 : ZMod 2) ≠ 0)]
      · simp [h4, one_add_one_eq_two]
    rw [Finset.prod_congr rfl fun k _ => h3 k, Finset.prod_ite, Finset.filter_univ_mem,
      Finset.prod_const, Finset.prod_const, card_biased, card_not_biased, map_pow]
    rfl
  have h4 := congrArg (fun q : ℕ[X] => q.coeff i) h2
  simp only [finsetSum_coeff, coeff_X_pow, coeff_mul_C, coeff_X_add_one_pow, Nat.cast_id] at h4
  rw [mul_comm, ← h4, Finset.card_filter]
  exact Finset.sum_congr rfl fun v _ => by simp only [eq_comm]

/-- The spectrum of the round function. If `n` has `b` cyclic blocks `10`, then for
`0 ≤ i ≤ b` exactly `2 ^ (d - b) * C(b, i)` values of `F (n, u)` have multiplicity
`2 ^ (d - b) * 3 ^ (b - i)`. -/
private theorem card_readingCount (n : Bits d) {i : ℕ} (hi : i ≤ blocks n) :
    (Finset.univ.filter fun v : Bits d =>
      readingCount n v = 2 ^ (d - blocks n) * 3 ^ (blocks n - i)).card =
      2 ^ (d - blocks n) * (blocks n).choose i := by
  rw [← card_zeros]
  congr 1
  refine Finset.filter_congr fun v _ => ?_
  rw [readingCount_eq_zeros]
  have h1 := zeros_le n v
  constructor
  · intro h
    have h2 := Nat.pow_right_injective (le_refl 2 |>.trans (by norm_num : 2 ≤ 3))
      (Nat.eq_of_mul_eq_mul_left (by positivity) h)
    omega
  · rintro rfl
    rfl

private lemma mask_bijective (u : Word d) :
    Function.Bijective fun Δ : Word d => turn fun k => u k ^^^ Δ k := by
  refine Finite.injective_iff_bijective.1 fun Δ Δ' h => funext fun k => ?_
  have key : ∀ m a b : Fin 4, rot (m ^^^ a) = rot (m ^^^ b) → a = b := by decide
  exact key _ _ _ (congrFun h k)

/-- After a tick with mask `Δ` the next public step is `v` for as many masks as there are private
words with the corresponding reading at the new public word. -/
private theorem card_masks_eq_readingCount (s : State d) (E E' : Bits d) (Δ' : Word d)
    (v : Bits d) :
    (Finset.univ.filter fun Δ : Word d =>
      (maskedTick Δ' E' (maskedTick Δ E s)).2.1 = v).card =
      readingCount (s.1 + gates s.2.2 s.2.1 + E) (v - (s.2.1 + E')) := by
  rw [readingCount_eq_card]
  refine Finset.card_equiv (Equiv.ofBijective _ (mask_bijective s.2.2)) fun Δ => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.ofBijective_apply]
  change s.2.1 + gates (turn fun k => s.2.2 k ^^^ Δ k) (s.1 + gates s.2.2 s.2.1 + E) + E' = v ↔ _
  rw [eq_sub_iff_add_eq]
  constructor <;> rintro rfl <;> abel

/-- The next public step as a function of the mask has the same spectrum, at the next public
word `n' = p + F (n, u) + E`. The mask `Δ'` of the following tick plays no role. -/
private theorem card_readingCount_next (s : State d) (E E' : Bits d) (Δ' : Word d) {i : ℕ}
    (hi : i ≤ blocks (s.1 + gates s.2.2 s.2.1 + E)) :
    (Finset.univ.filter fun v : Bits d => (Finset.univ.filter fun Δ : Word d =>
      (maskedTick Δ' E' (maskedTick Δ E s)).2.1 = v).card =
        2 ^ (d - blocks (s.1 + gates s.2.2 s.2.1 + E)) *
          3 ^ (blocks (s.1 + gates s.2.2 s.2.1 + E) - i)).card =
      2 ^ (d - blocks (s.1 + gates s.2.2 s.2.1 + E)) *
        (blocks (s.1 + gates s.2.2 s.2.1 + E)).choose i := by
  rw [← card_readingCount _ hi]
  refine Finset.card_equiv (Equiv.subRight (s.2.1 + E')) fun v => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, card_masks_eq_readingCount,
    Equiv.subRight_apply]

/-! ### The entropy of a reading -/

/-- The binary entropy of `1/4` in bits. -/
noncomputable def quarterEntropy : ℝ := Real.binEntropy (1 / 4) / Real.log 2

/-- The number of bits of a public step made at `n`: `d - b (1 - H(1/4))`, with `b` the number of
cyclic blocks `10` of `n`. -/
noncomputable def stepBits (n : Bits d) : ℝ := d - blocks n * (1 - quarterEntropy)

private lemma binEntropy_quarter :
    Real.binEntropy (1 / 4) = 2 * Real.log 2 - 3 / 4 * Real.log 3 := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h1 : ((1 : ℝ) / 4)⁻¹ = 4 := by norm_num
  have h2 : (1 - (1 : ℝ) / 4)⁻¹ = 4 / 3 := by norm_num
  rw [Real.binEntropy, h1, h2, Real.log_div (by norm_num) (by norm_num), h4]
  ring

/-- `H(1/4) = 2 - (3/4) log₂ 3`. -/
private theorem quarterEntropy_eq : quarterEntropy = 2 - 3 / 4 * Real.logb 2 3 := by
  have h : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [quarterEntropy, binEntropy_quarter, Real.logb]
  field_simp

private lemma sum_log_readingCount (n : Bits d) :
    ∑ u : Word d, Real.log (readingCount n (gates u n)) =
      (4 : ℝ) ^ d * (2 * d * Real.log 2 - stepBits n * Real.log 2) := by
  have hpos : ∀ y z v : ZMod 2, 0 < fiber y z v := by decide
  have h1 : ∀ u : Word d, Real.log (readingCount n (gates u n)) =
      ∑ k, Real.log (fiber (n (k + 1)) (n (k + 2)) (gate (u k) (n (k + 1)) (n (k + 2)))) := by
    intro u
    rw [readingCount_eq_prod, Nat.cast_prod, Real.log_prod]
    · rfl
    · intro k _
      exact Nat.cast_ne_zero.2 (hpos _ _ _).ne'
  have h2 : ∀ k, ∑ u : Word d,
      Real.log (fiber (n (k + 1)) (n (k + 2)) (gate (u k) (n (k + 1)) (n (k + 2)))) =
      (4 : ℝ) ^ (d - 1) * if k ∈ biased n then 3 * Real.log 3 else 4 * Real.log 2 := by
    intro k
    have h3 := Fintype.sum_piFinset_apply (ι := ZMod d)
      (fun m : Fin 4 => Real.log (fiber (n (k + 1)) (n (k + 2)) (gate m (n (k + 1)) (n (k + 2)))))
      Finset.univ k
    rw [Fintype.piFinset_univ, ZMod.card, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat] at h3
    rw [h3, Fin.sum_univ_four]
    congr 1
    simp only [biased, Finset.mem_filter, Finset.mem_univ, true_and]
    generalize n (k + 1) = y
    generalize n (k + 2) = z
    have bit : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
    have e : ∀ y z : ZMod 2, fiber y z (gate 0 y z) = (if y = 1 ∧ z = 0 then 1 else 2) ∧
        fiber y z (gate 1 y z) = (if y = 1 ∧ z = 0 then 3 else 2) ∧
        fiber y z (gate 2 y z) = (if y = 1 ∧ z = 0 then 3 else 2) ∧
        fiber y z (gate 3 y z) = (if y = 1 ∧ z = 0 then 3 else 2) := by decide
    obtain ⟨e0, e1, e2, e3⟩ := e y z
    rw [e0, e1, e2, e3]
    split_ifs
    · simp only [Nat.cast_one, Real.log_one, Nat.cast_ofNat]; ring
    · simp only [Nat.cast_ofNat]; ring
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have h5 : stepBits n * Real.log 2 =
      d * Real.log 2 + blocks n * Real.log 2 - 3 / 4 * blocks n * Real.log 3 := by
    rw [stepBits, quarterEntropy, binEntropy_quarter]
    field_simp
    ring
  have h6 : ((d - blocks n : ℕ) : ℝ) = d - blocks n := Nat.cast_sub (blocks_le n)
  have h7 : (4 : ℝ) ^ d = 4 ^ (d - 1) * 4 := by
    rw [← pow_succ, Nat.sub_add_cancel (NeZero.one_le)]
  rw [Finset.sum_congr rfl fun u _ => h1 u, Finset.sum_comm, Finset.sum_congr rfl fun k _ => h2 k,
    ← Finset.mul_sum, Finset.sum_ite, Finset.filter_univ_mem, Finset.sum_const, Finset.sum_const,
    card_biased, card_not_biased, nsmul_eq_mul, nsmul_eq_mul, h5, h6, h7]
  ring

/-- The entropy of a reading. If the private word is uniform, then the reading `F (n, u)`,
translated by any known vector `c`, has `stepBits n = d - b (1 - H(1/4))` bits of entropy. -/
private theorem entropy_reading_aux (n c : Bits d) :
    shannonEntropy (fun v => (readingCount n (v - c) : ℝ) / 4 ^ d) = stepBits n * Real.log 2 := by
  have h4 : (0 : ℝ) < 4 ^ d := by positivity
  have hshift : shannonEntropy (fun v => (readingCount n (v - c) : ℝ) / 4 ^ d) =
      ∑ v, Real.negMulLog ((readingCount n v : ℝ) / 4 ^ d) :=
    Equiv.sum_comp (Equiv.subRight c) fun v => Real.negMulLog ((readingCount n v : ℝ) / 4 ^ d)
  have hterm : ∀ v, Real.negMulLog ((readingCount n v : ℝ) / 4 ^ d) =
      ((4 : ℝ) ^ d)⁻¹ * ∑ u : Word d with gates u n = v,
        (2 * d * Real.log 2 - Real.log (readingCount n v)) := by
    intro v
    have h0 : (readingCount n v : ℝ) ≠ 0 := by
      rw [readingCount_eq]
      positivity
    have h5 : Real.log ((4 : ℝ) ^ d) = 2 * d * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, Real.log_pow]
      push_cast
      ring
    rw [Finset.sum_const, nsmul_eq_mul, ← readingCount_eq_card, Real.negMulLog,
      Real.log_div h0 h4.ne', h5]
    field_simp
    ring
  rw [hshift, Finset.sum_congr rfl fun v _ => hterm v, ← Finset.mul_sum,
    Finset.sum_fiberwise' Finset.univ (fun u => gates u n)
      fun v => 2 * d * Real.log 2 - Real.log (readingCount n v),
    Finset.sum_sub_distrib, sum_log_readingCount, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  field_simp
  ring

/-- **The spectrum of the round function.** Let `n` have `b` cyclic blocks `10`. Then `F (n, u) = v`
for exactly `2 ^ (d - b) * 3 ^ (b - i)` private words `u`, where `i` counts the axes `k` with
`n (k + 1) = 1`, `n (k + 2) = 0` and `v k = 0`; and for `0 ≤ i ≤ b` exactly `2 ^ (d - b) * C(b, i)`
values `v` have the multiplicity `2 ^ (d - b) * 3 ^ (b - i)`. -/
theorem reading_spectrum (n : Bits d) :
    (∀ v : Bits d, readingCount n v = 2 ^ (d - blocks n) * 3 ^ (blocks n -
      (Finset.univ.filter fun k => (n (k + 1) = 1 ∧ n (k + 2) = 0) ∧ v k = 0).card)) ∧
    ∀ i ≤ blocks n, (Finset.univ.filter fun v : Bits d =>
      readingCount n v = 2 ^ (d - blocks n) * 3 ^ (blocks n - i)).card =
        2 ^ (d - blocks n) * (blocks n).choose i :=
  ⟨readingCount_eq n, fun _ hi => card_readingCount n hi⟩

/-- **The next public step under masks.** For every private word `u` the masked update
`Δ ↦ R (u ⊕ Δ)` is a bijection of masks. Consequently, after a tick with mask `Δ` from the state `s`
the next public step is `v` for as many masks as there are private words with reading
`v - (n + E')` at the next public word `n' = p + F (n, u) + E`, whatever the mask `Δ'` of the
following tick; and for `0 ≤ i ≤ b'`, `b'` the number of cyclic blocks `10` of `n'`, exactly
`2 ^ (d - b') * C(b', i)` values of the next public step have multiplicity
`2 ^ (d - b') * 3 ^ (b' - i)`. -/
theorem masked_reading_spectrum :
    (∀ u : Word d, Function.Bijective fun Δ : Word d => turn fun k => u k ^^^ Δ k) ∧
    ∀ (s : State d) (E E' : Bits d) (Δ' : Word d),
      (∀ v : Bits d, (Finset.univ.filter fun Δ : Word d =>
        (maskedTick Δ' E' (maskedTick Δ E s)).2.1 = v).card =
        readingCount (s.1 + gates s.2.2 s.2.1 + E) (v - (s.2.1 + E'))) ∧
      ∀ i ≤ blocks (s.1 + gates s.2.2 s.2.1 + E),
        (Finset.univ.filter fun v : Bits d => (Finset.univ.filter fun Δ : Word d =>
          (maskedTick Δ' E' (maskedTick Δ E s)).2.1 = v).card =
            2 ^ (d - blocks (s.1 + gates s.2.2 s.2.1 + E)) *
              3 ^ (blocks (s.1 + gates s.2.2 s.2.1 + E) - i)).card =
          2 ^ (d - blocks (s.1 + gates s.2.2 s.2.1 + E)) *
            (blocks (s.1 + gates s.2.2 s.2.1 + E)).choose i :=
  ⟨mask_bijective, fun s E E' Δ' => ⟨card_masks_eq_readingCount s E E' Δ',
    fun _ hi => card_readingCount_next s E E' Δ' hi⟩⟩

/-- **The entropy of a reading.** `H(1/4) = 2 - (3/4) log₂ 3`. If the private word is uniform, then
for every public word `n` the reading `F (n, u)`, translated by any known vector `c`, has
`stepBits n = d - b (1 - H(1/4))` bits of entropy, and the mean natural logarithm of the
multiplicity of the reading is `(2 d - stepBits n) log 2`. -/
theorem entropy_reading :
    quarterEntropy = 2 - 3 / 4 * Real.logb 2 3 ∧ ∀ n : Bits d,
      (∀ c : Bits d, shannonEntropy (fun v => (readingCount n (v - c) : ℝ) / 4 ^ d) =
        stepBits n * Real.log 2) ∧
      ∑ u : Word d, Real.log (readingCount n (gates u n)) =
        (4 : ℝ) ^ d * (2 * d * Real.log 2 - stepBits n * Real.log 2) :=
  ⟨quarterEntropy_eq, fun n => ⟨entropy_reading_aux n, sum_log_readingCount n⟩⟩

end Spectrum

end D5.S3.ObserverMemory.FeistelCells.ReadingSpectrum
