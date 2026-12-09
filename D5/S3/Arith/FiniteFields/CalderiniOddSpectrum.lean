/- GID: D5/S3/Arith/FiniteFields/CalderiniOddSpectrum
   generality: G
   mirror-B: D5/B/S3/Arith/FiniteFields/CalderiniOddSpectrum
   mirror-E: none(waiver:symbolic-finite-field-theorem)
   anchors: [mathlib/module/Mathlib.Algebra.CharP.CharAndCard, mathlib/module/Mathlib.FieldTheory.Finite.Basic, mathlib/module/Mathlib.Data.Finset.Powerset]
   utility: none
   digest: The exact differential spectrum of inverse plus fifth power over fields of odd binary degree. -/

import Mathlib.Algebra.CharP.CharAndCard
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Finset.Powerset
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset
open scoped BigOperators

namespace D5.S3.Arith.FiniteFields.CalderiniOddSpectrum

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The inverse in a field is extended by zero at zero. -/
def inversePlusFifth (x : F) : F := x⁻¹ + x ^ 5

/-- Number of inputs with the prescribed difference. -/
def fiberSize (a : Fˣ) (b : F) : ℕ :=
  (univ.filter fun x => inversePlusFifth (x + (a : F)) + inversePlusFifth x = b).card

/-- Multiplicity over ordered pairs of a nonzero input difference and any output difference. -/
def multiplicity (F : Type*) [Field F] [Fintype F] [DecidableEq F] (k : ℕ) : ℕ :=
  (univ.filter fun p : Fˣ × F => fiberSize p.1 p.2 = k).card

-- Field-valued absolute trace and the Artin–Schreier map.
private def tr (m : ℕ) (x : F) : F := ∑ i ∈ range m, x ^ (2 ^ i)

section CharTwo
variable [CharP F 2]

omit [Fintype F] [DecidableEq F] in
private theorem tr_add (m : ℕ) (x y : F) :
    tr m (x + y) = tr m x + tr m y := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simp only [tr, add_pow_char_pow _ _ 2, sum_add_distrib]

omit [Fintype F] [DecidableEq F] [CharP F 2] in
private theorem tr_zero (m : ℕ) : tr m (0 : F) = 0 := by
  simp [tr, zero_pow (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0))]

omit [Fintype F] [DecidableEq F] in
private theorem tr_one {m : ℕ} (hm : Odd m) : tr m (1 : F) = 1 := by
  obtain ⟨k, rfl⟩ := hm
  simp [tr, Nat.cast_add, Nat.cast_mul, CharTwo.two_eq_zero]

omit [DecidableEq F] [CharP F 2] in
private theorem tr_sq {m : ℕ} (hq : Fintype.card F = 2 ^ m) (x : F) :
    tr m (x ^ 2) = tr m x := by
  have hpow : x ^ (2 ^ m) = x := hq ▸ FiniteField.pow_card x
  have heq (i : ℕ) : (x ^ 2) ^ (2 ^ i) = x ^ (2 ^ (i + 1)) := by
    rw [← pow_mul, pow_succ']
  have hleft : tr m (x ^ 2) + x = tr (m + 1) x := by
    simp only [tr, heq, sum_range_succ', pow_zero, pow_one, add_comm]
  have hright : tr m x + x = tr (m + 1) x := by
    simp only [tr, sum_range_succ, hpow]
  exact add_right_cancel (hleft.trans hright.symm)

omit [DecidableEq F] in
private theorem tr_eq_zero_or_one {m : ℕ} (hq : Fintype.card F = 2 ^ m) (x : F) :
    tr m x = 0 ∨ tr m x = 1 := by
  have h : (tr m x) ^ 2 = tr m (x ^ 2) := by
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    change frobenius F 2 (∑ i ∈ range m, x ^ (2 ^ i)) = _
    rw [map_sum]
    simp only [tr, frobenius_def, ← pow_mul, Nat.mul_comm 2]
  rw [tr_sq hq] at h
  have hfac : tr m x * (tr m x - 1) = 0 := by linear_combination h
  simpa only [sub_eq_zero] using mul_eq_zero.mp hfac

private def AS (x : F) : F := x ^ 2 + x

omit [Fintype F] [DecidableEq F] in
private theorem AS_same (x y : F) : AS x = AS y ↔ x = y ∨ x = y + 1 := by
  have h : AS x - AS y = (x - y) * (x - (y + 1)) := by
    unfold AS
    linear_combination (x - y) * (y + 1) * (CharTwo.two_eq_zero (R := F))
  rw [← sub_eq_zero, h, mul_eq_zero, sub_eq_zero, sub_eq_zero]

omit [Fintype F] [DecidableEq F] in
private theorem AS_zero_iff (x : F) : AS x = 0 ↔ x = 0 ∨ x = 1 := by
  simpa [AS] using AS_same x 0

omit [DecidableEq F] in
private theorem tr_AS {m : ℕ} (hq : Fintype.card F = 2 ^ m) (x : F) : tr m (AS x) = 0 := by
  rw [AS, tr_add, tr_sq hq, CharTwo.add_self_eq_zero]

private def traceZero (m : ℕ) : Finset F := univ.filter (fun x => tr m x = 0)

private def traceZeroNonzero (m : ℕ) : Finset F := (traceZero (F := F) m).erase 0

omit [CharP F 2] in
private theorem mem_traceZeroNonzero {m : ℕ} {x : F} :
    x ∈ traceZeroNonzero m ↔ x ≠ 0 ∧ tr m x = 0 := by
  simp [traceZeroNonzero, traceZero]

private theorem card_traceZero {m : ℕ} (hm : Odd m) (hq : Fintype.card F = 2 ^ m) :
    2 * (traceZero (F := F) m).card = Fintype.card F := by
  have h : (traceZero (F := F) m).card =
      (univ.filter (fun x : F => tr m x ≠ 0)).card := by
    refine card_bij' (fun x _ => x + 1) (fun x _ => x + 1) ?_ ?_ ?_ ?_
    · intro x hx
      have hx' : tr m x = 0 := by simpa [traceZero] using hx
      simp [tr_add, tr_one hm, hx']
    · intro x hx
      have hx' : tr m x ≠ 0 := by simpa using hx
      have hx₁ := (tr_eq_zero_or_one hq x).resolve_left hx'
      simp [traceZero, tr_add, tr_one hm, hx₁, CharTwo.add_self_eq_zero]
    · intros
      rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
    · intros
      rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have hp := card_filter_add_card_filter_not (s := (univ : Finset F)) (fun x => tr m x = 0)
  change (traceZero (F := F) m).card + _ = _ at hp
  rw [← h, card_univ] at hp
  omega

private theorem AS_card_of_mem_image {s : F} (hs : ∃ y, AS y = s) :
    (univ.filter (fun y => AS y = s)).card = 2 := by
  obtain ⟨y, rfl⟩ := hs
  apply card_eq_two.mpr
  refine ⟨y, y + 1, ?_, ?_⟩
  · intro heq
    have := add_left_cancel (show y + 0 = y + 1 by simpa only [add_zero] using heq)
    exact zero_ne_one this
  · ext x
    simp [AS_same]

private theorem AS_card {m : ℕ} (hm : Odd m) (hq : Fintype.card F = 2 ^ m) {s : F}
    (hs : tr m s = 0) : (univ.filter (fun y => AS y = s)).card = 2 := by
  let imageAS := (univ : Finset F).image AS
  have hsub : imageAS ⊆ traceZero m := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := mem_image.mp hx
    simpa [traceZero] using tr_AS hq y
  have hsum : 2 * imageAS.card = Fintype.card F := by
    have h := sum_card_fiberwise_eq_card_filter (univ : Finset F) imageAS AS
    have hr : (univ.filter fun y : F => AS y ∈ imageAS) = univ := by
      ext y
      simp [imageAS]
    rw [hr, card_univ] at h
    rw [← h, mul_comm]
    exact (sum_const_nat fun x hx => AS_card_of_mem_image (by
      obtain ⟨y, _, hy⟩ := mem_image.mp hx
      exact ⟨y, hy⟩)).symm
  have heq : imageAS = traceZero m := by
    apply eq_of_subset_of_card_le hsub
    have := card_traceZero hm hq
    omega
  apply AS_card_of_mem_image
  have hmem : s ∈ imageAS := by rw [heq]; simp [traceZero, hs]
  obtain ⟨y, _, hy⟩ := mem_image.mp hmem
  exact ⟨y, hy⟩

-- Normalize the input x = ay and the output d = a⁻⁵b + 1.
private def normalOutput (c y : F) : F :=
  if AS y = 0 then c else (AS y) ^ 2 + AS y + c / AS y

omit [Fintype F] [DecidableEq F] in
private theorem fifth_identity (y : F) :
    (y + 1) ^ 5 + y ^ 5 = (AS y) ^ 2 + AS y + 1 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h₄ : (y + 1) ^ 4 = y ^ 4 + 1 := by
    simpa only [show (2:ℕ) ^ 2 = 4 by decide, one_pow] using add_pow_char_pow y 1 2 2
  rw [show (y + 1) ^ 5 = (y + 1) ^ 4 * (y + 1) by rw [pow_succ], h₄]
  unfold AS
  linear_combination (y ^ 5 - y ^ 3 - y ^ 2) * (CharTwo.two_eq_zero (R := F))

omit [Fintype F] in
private theorem normalOutput_eq (a : Fˣ) (y : F) :
    ((a : F) ^ 5)⁻¹ * (inversePlusFifth ((a : F) * y + a) +
      inversePlusFifth ((a : F) * y)) + 1 = normalOutput (((a : F) ^ 6)⁻¹) y := by
  have ha := Units.ne_zero a
  have h5 : (a : F) ^ 5 ≠ 0 := pow_ne_zero _ ha
  have hassoc : (a : F) * y + a = a * (y + 1) := by ring
  rw [hassoc]
  by_cases hs : AS y = 0
  · rw [normalOutput, ite_eq_left hs]
    obtain rfl | rfl := (AS_zero_iff y).mp hs
    · simp [inversePlusFifth]
      field_simp
      ring_nf
      linear_combination (a : F) ^ 6 * (CharTwo.two_eq_zero (R := F))
    · rw [CharTwo.add_self_eq_zero]
      simp [inversePlusFifth]
      field_simp
      ring_nf
      linear_combination (a : F) ^ 6 * (CharTwo.two_eq_zero (R := F))
  · have hy : y ≠ 0 := fun h => hs ((AS_zero_iff y).mpr (Or.inl h))
    have hy1 : y + 1 ≠ 0 := by
      intro h
      apply hs
      apply (AS_zero_iff y).mpr
      exact Or.inr ((eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _))
    have hinv : (y + 1)⁻¹ + y⁻¹ = (AS y)⁻¹ := by
      unfold AS at *
      field_simp
      linear_combination y * (CharTwo.two_eq_zero (R := F))
    have hpow : ((a : F) ^ 5)⁻¹ * (a : F)⁻¹ = ((a : F) ^ 6)⁻¹ := by
      rw [← mul_inv, ← pow_succ]
    rw [normalOutput, ite_eq_right hs]
    simp only [inversePlusFifth, mul_inv, mul_pow]
    have hgroup :
        (a : F) ^ 5 * (y + 1) ^ 5 + ((a : F) * y) ^ 5 =
          (a : F) ^ 5 * ((y + 1) ^ 5 + y ^ 5) := by ring
    calc
      _ = ((a : F) ^ 5)⁻¹ * ((a : F)⁻¹ * ((y + 1)⁻¹ + y⁻¹)) +
          (((a : F) ^ 5)⁻¹ * (a : F) ^ 5) * ((y + 1) ^ 5 + y ^ 5) + 1 := by ring
      _ = (AS y) ^ 2 + AS y + ((a : F) ^ 6)⁻¹ / AS y := by
        rw [← mul_assoc ((a : F) ^ 5)⁻¹, hinv, hpow, inv_mul_cancel₀ h5, one_mul,
          fifth_identity, div_eq_mul_inv]
        linear_combination CharTwo.two_eq_zero (R := F)

-- Each trace-zero root contributes two inputs, with a separate contribution at s = 0.
private def cubic (c d s : F) : F := s ^ 3 + s ^ 2 + d * s + c

omit [Fintype F] [DecidableEq F] in
private theorem cubic_iff {c d s : F} (hs : s ≠ 0) :
    s ^ 2 + s + c / s = d ↔ cubic c d s = 0 := by
  rw [← sub_eq_zero]
  have h : (s ^ 2 + s + c / s - d) * s = cubic c d s := by
    unfold cubic
    field_simp
    linear_combination -(d * s) * (CharTwo.two_eq_zero (R := F))
  rw [← h, mul_eq_zero, or_iff_left hs]

private def roots (m : ℕ) (c d : F) : Finset F :=
  (traceZeroNonzero m).filter (fun s => cubic c d s = 0)

omit [CharP F 2] in
private theorem mem_roots {m : ℕ} {c d s : F} :
    s ∈ roots m c d ↔ s ≠ 0 ∧ tr m s = 0 ∧ cubic c d s = 0 := by
  simp only [roots, mem_filter, mem_traceZeroNonzero, and_assoc]

private def normalFiberSize (m : ℕ) (c d : F) : ℕ :=
  2 * ((roots m c d).card + if d = c then 1 else 0)

private theorem normalFiberSize_eq {m : ℕ} (hm : Odd m)
    (hq : Fintype.card F = 2 ^ m) (c d : F) :
    (univ.filter fun y => normalOutput c y = d).card = normalFiberSize m c d := by
  let accepted := if d = c then insert (0 : F) (roots m c d) else roots m c d
  have hmem (y : F) : normalOutput c y = d ↔ AS y ∈ accepted := by
    have ht := tr_AS hq y
    by_cases hs : AS y = 0
    · by_cases hd : d = c <;> simp [normalOutput, hs, accepted, hd, mem_roots, eq_comm (a := c) (b := d)]
    · by_cases hd : d = c <;> simp [normalOutput, hs, accepted, hd, mem_roots, ht, cubic_iff hs]
  have hcard (s : F) (hs : s ∈ accepted) :
      (univ.filter fun y => AS y = s).card = 2 := by
    apply AS_card hm hq
    by_cases hd : d = c
    · rcases mem_insert.mp (by simpa [accepted, hd] using hs) with rfl | h
      · exact tr_zero _
      · exact (mem_roots.mp h).2.1
    · exact (mem_roots.mp (by simpa [accepted, hd] using hs)).2.1
  simp_rw [hmem]
  rw [← sum_card_fiberwise_eq_card_filter, sum_const_nat hcard, mul_comm, normalFiberSize]
  have hzero : (0 : F) ∉ roots m c d := fun h => (mem_roots.mp h).1 rfl
  by_cases hd : d = c
  · subst d
    simp only [accepted, ite_true, card_insert_of_notMem hzero]
  · simp [accepted, hd]

-- The diagonal factors through the trace-one root 1.
private theorem roots_diagonal {m : ℕ} (hm : Odd m) {c s : F} :
    s ∈ roots m c c ↔ s ∈ traceZeroNonzero m ∧ s ^ 2 = c := by
  have hfac : cubic c c s = (s + 1) * (s ^ 2 + c) := by unfold cubic; ring
  have hs1 (ht : tr m s = 0) : s + 1 ≠ 0 := by
    intro h
    have he : s = 1 := (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
    exact one_ne_zero ((tr_one hm).symm.trans (he ▸ ht))
  rw [mem_roots, mem_traceZeroNonzero, hfac, mul_eq_zero]
  constructor
  · rintro ⟨hs, ht, h⟩
    exact ⟨⟨hs, ht⟩, (eq_neg_of_add_eq_zero_left (h.resolve_left (hs1 ht))).trans
      (CharTwo.neg_eq _)⟩
  · rintro ⟨⟨hs, ht⟩, h⟩
    exact ⟨hs, ht, Or.inr (by rw [h, CharTwo.add_self_eq_zero])⟩

omit [Fintype F] [DecidableEq F] in
private theorem sq_inj : Function.Injective (fun x : F => x ^ 2) := by
  intro x y h
  have hs : (x - y) ^ 2 = 0 := by
    change x ^ 2 = y ^ 2 at h
    linear_combination h + (y ^ 2 - x * y) * (CharTwo.two_eq_zero (R := F))
  exact sub_eq_zero.mp (mul_self_eq_zero.mp (by simpa only [pow_two] using hs))

private theorem roots_diagonal_card_le {m : ℕ} (hm : Odd m) (c : F) :
    (roots m c c).card ≤ 1 := by
  apply card_le_one.mpr
  intro u hu v hv
  exact sq_inj (((roots_diagonal hm).mp hu).2.trans ((roots_diagonal hm).mp hv).2.symm)

-- Two distinct trace-zero roots force the third root and both coefficients.
private def thirdRoot (u v : F) := 1 + u + v

private def pairC (u v : F) := u * v * thirdRoot u v

private def pairD (u v : F) := u * v + u * thirdRoot u v + v * thirdRoot u v

omit [Fintype F] [DecidableEq F] in
private theorem tr_thirdRoot {m : ℕ} (hm : Odd m) {u v : F} (hu : tr m u = 0)
    (hv : tr m v = 0) : tr m (thirdRoot u v) = 1 := by
  simp [thirdRoot, tr_add, tr_one hm, hu, hv]

omit [Fintype F] [DecidableEq F] in
private theorem pair_factorization (u v s : F) :
    cubic (pairC u v) (pairD u v) s = (s + u) * (s + v) * (s + thirdRoot u v) := by
  unfold cubic pairC pairD thirdRoot
  linear_combination -(s ^ 2 * (u + v)) * (CharTwo.two_eq_zero (R := F))

private theorem roots_pair {m : ℕ} (hm : Odd m) {u v : F}
    (hu : u ∈ traceZeroNonzero m) (hv : v ∈ traceZeroNonzero m) :
    roots m (pairC u v) (pairD u v) = {u, v} := by
  obtain ⟨hu₀, huₜ⟩ := mem_traceZeroNonzero.mp hu
  obtain ⟨hv₀, hvₜ⟩ := mem_traceZeroNonzero.mp hv
  have hthird := tr_thirdRoot hm huₜ hvₜ
  ext s
  rw [mem_roots, pair_factorization, mul_eq_zero, mul_eq_zero, mem_insert, mem_singleton]
  have hadd (a : F) : s + a = 0 ↔ s = a := by
    rw [← CharTwo.sub_eq_add, sub_eq_zero]
  simp only [hadd]
  constructor
  · rintro ⟨_, ht, (h | h) | h⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact (one_ne_zero (hthird.symm.trans (h ▸ ht))).elim
  · rintro (rfl | rfl)
    · exact ⟨hu₀, huₜ, Or.inl (Or.inl rfl)⟩
    · exact ⟨hv₀, hvₜ, Or.inl (Or.inr rfl)⟩

private theorem pair_coefficients {m : ℕ} {c d u v : F}
    (hu : u ∈ roots m c d) (hv : v ∈ roots m c d) (hne : u ≠ v) :
    c = pairC u v ∧ d = pairD u v := by
  obtain ⟨hu₀, _, hcu⟩ := mem_roots.mp hu
  obtain ⟨_, _, hcv⟩ := mem_roots.mp hv
  have he : (u - v) * (pairC u v - c) = 0 := by
    unfold cubic at hcu hcv
    unfold pairC thirdRoot
    linear_combination v * hcu - u * hcv
  have hc : c = pairC u v := (sub_eq_zero.mp
    ((mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hne))).symm
  refine ⟨hc, ?_⟩
  have hp : cubic (pairC u v) (pairD u v) u = 0 := by
    rw [pair_factorization, CharTwo.add_self_eq_zero, zero_mul, zero_mul]
  rw [hc] at hcu
  have hd : (d - pairD u v) * u = 0 := by
    unfold cubic at hcu hp
    linear_combination hcu - hp
  exact sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_right hu₀)

private theorem roots_card_le {m : ℕ} (hm : Odd m) (c d : F) :
    (roots m c d).card ≤ 2 := by
  by_cases h : (roots m c d).card ≤ 1
  · omega
  · rw [card_le_one] at h
    push Not at h
    obtain ⟨u, hu, v, hv, huv⟩ := h
    obtain ⟨rfl, rfl⟩ := pair_coefficients hu hv huv
    rw [roots_pair hm (mem_filter.mp hu).1 (mem_filter.mp hv).1, card_pair huv]

private theorem normalFiberSize_cases {m : ℕ} (hm : Odd m) (c d : F) :
    normalFiberSize m c d = 0 ∨ normalFiberSize m c d = 2 ∨
      normalFiberSize m c d = 4 := by
  by_cases hd : d = c
  · subst d
    have h := roots_diagonal_card_le hm c
    simp only [normalFiberSize, ite_true]
    omega
  · have h := roots_card_le hm c d
    simp only [normalFiberSize, ite_eq_right hd]
    omega

private abbrev FourFiber (m : ℕ) (F : Type*) [Field F] [Fintype F] [DecidableEq F] :=
  {p : Fˣ × F // normalFiberSize m (p.1 : F) p.2 = 4}

omit [CharP F 2] in
private theorem four_roots_card {m : ℕ} (p : FourFiber m F) :
    (roots m (p.1.1 : F) p.1.2).card = if p.1.2 = (p.1.1 : F) then 1 else 2 := by
  have hp := p.2
  unfold normalFiberSize at hp
  by_cases h : p.1.2 = (p.1.1 : F) <;> simp [h] at hp ⊢ <;> omega

omit [CharP F 2] in
private theorem diagonal_root_exists {m : ℕ} (p : FourFiber m F)
    (h : p.1.2 = (p.1.1 : F)) : ∃ s, s ∈ roots m (p.1.1 : F) (p.1.1 : F) := by
  have hc := four_roots_card p
  rw [ite_eq_left h, h] at hc
  exact card_pos.mp (by omega)

private noncomputable def fourFiberWitness {m : ℕ} (p : FourFiber m F) :
    (↥(traceZeroNonzero (F := F) m)) ⊕
      (↥((traceZeroNonzero (F := F) m).powersetCard 2)) :=
  if h : p.1.2 = (p.1.1 : F) then
    Sum.inl ⟨(diagonal_root_exists p h).choose,
      (mem_filter.mp (diagonal_root_exists p h).choose_spec).1⟩
  else
    Sum.inr ⟨roots m (p.1.1 : F) p.1.2,
      mem_powersetCard.mpr ⟨filter_subset _ _, by
        rw [four_roots_card p, ite_eq_right h]⟩⟩

-- The diagonal gives one nonzero trace-zero element, and the off-diagonal gives a pair.
private noncomputable def fourFiberEquiv {m : ℕ} (hm : Odd m) :
    FourFiber m F ≃ ((↥(traceZeroNonzero (F := F) m)) ⊕
      (↥((traceZeroNonzero (F := F) m).powersetCard 2))) := by
  classical
  refine Equiv.ofBijective fourFiberWitness ⟨?_, ?_⟩
  · intro p p' he
    unfold fourFiberWitness at he
    by_cases h : p.1.2 = (p.1.1 : F)
    · by_cases h' : p'.1.2 = (p'.1.1 : F)
      · rw [dite_eq_left h, dite_eq_left h', Sum.inl.injEq, Subtype.mk.injEq] at he
        have hs := (diagonal_root_exists p h).choose_spec
        have hs' := (diagonal_root_exists p' h').choose_spec
        rw [← he] at hs'
        have hc := ((roots_diagonal hm).mp hs).2.symm.trans ((roots_diagonal hm).mp hs').2
        exact Subtype.ext (Prod.ext (Units.ext hc) (h.trans (hc.trans h'.symm)))
      · rw [dite_eq_left h, dite_eq_right h'] at he
        exact (Sum.inl_ne_inr he).elim
    · by_cases h' : p'.1.2 = (p'.1.1 : F)
      · rw [dite_eq_right h, dite_eq_left h'] at he
        exact (Sum.inr_ne_inl he).elim
      rw [dite_eq_right h, dite_eq_right h', Sum.inr.injEq, Subtype.mk.injEq] at he
      have hcard := four_roots_card p
      rw [ite_eq_right h] at hcard
      obtain ⟨u, v, huv, hpair⟩ := card_eq_two.mp hcard
      have hu : u ∈ roots m (p.1.1 : F) p.1.2 := by simp [hpair]
      have hv : v ∈ roots m (p.1.1 : F) p.1.2 := by simp [hpair]
      have hcp := pair_coefficients hu hv huv
      have hcp' := pair_coefficients (he ▸ hu) (he ▸ hv) huv
      exact Subtype.ext (Prod.ext (Units.ext (hcp.1.trans hcp'.1.symm))
        (hcp.2.trans hcp'.2.symm))
  · intro w
    cases w with
    | inl s =>
      have hs := mem_traceZeroNonzero.mp s.2
      let c := Units.mk0 (s.1 ^ 2) (pow_ne_zero _ hs.1)
      have hroot : s.1 ∈ roots m (c : F) (c : F) := (roots_diagonal hm).mpr ⟨s.2, rfl⟩
      have hcard : (roots m (c : F) (c : F)).card = 1 := by
        have hpos := card_pos.mpr ⟨_, hroot⟩
        have hle := roots_diagonal_card_le hm (c : F)
        omega
      let p : FourFiber m F := ⟨(c, (c : F)), by simp [normalFiberSize, hcard]⟩
      refine ⟨p, ?_⟩
      have hdiag : p.1.2 = (p.1.1 : F) := rfl
      simp only [fourFiberWitness, dite_eq_left hdiag, Sum.inl.injEq, Subtype.ext_iff]
      exact card_le_one.mp (roots_diagonal_card_le hm (c : F)) _
        (diagonal_root_exists p hdiag).choose_spec _ hroot
    | inr pair =>
      obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp pair.2
      obtain ⟨u, v, huv, hpair⟩ := card_eq_two.mp hcard
      have hu := hsub (show u ∈ pair.1 by simp [hpair])
      have hv := hsub (show v ∈ pair.1 by simp [hpair])
      have hthird : thirdRoot u v ≠ 0 := by
        intro hz
        have ht := tr_thirdRoot hm (mem_traceZeroNonzero.mp hu).2 (mem_traceZeroNonzero.mp hv).2
        rw [hz, tr_zero] at ht
        exact zero_ne_one ht
      let c := Units.mk0 (pairC u v)
        (mul_ne_zero (mul_ne_zero (mem_traceZeroNonzero.mp hu).1
          (mem_traceZeroNonzero.mp hv).1) hthird)
      let d := pairD u v
      have hr : roots m (c : F) d = pair.1 := (roots_pair hm hu hv).trans hpair.symm
      have hn : d ≠ (c : F) := by
        intro he
        have hle' : (roots m (c : F) d).card ≤ 1 := by
          rw [he]
          exact roots_diagonal_card_le hm (c : F)
        rw [hr, hcard] at hle'
        omega
      let p : FourFiber m F := ⟨(c, d), by simp [normalFiberSize, hn, hr, hcard]⟩
      refine ⟨p, ?_⟩
      have hnd : p.1.2 ≠ (p.1.1 : F) := hn
      simpa only [fourFiberWitness, dite_eq_right hnd, Sum.inr.injEq, Subtype.ext_iff] using hr

private theorem coprime_six {m : ℕ} (hm : Odd m) : (2 ^ m - 1).Coprime 6 := by
  have hmod₂ : 2 ^ m % 2 = 0 := by
    obtain ⟨k, hk⟩ := hm
    rw [hk, pow_succ]
    omega
  have hmod₃ : 2 ^ m % 3 = 2 := by
    obtain ⟨k, hk⟩ := hm
    rw [hk, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
    simp
  have hp : 0 < 2 ^ m := by positivity
  rw [show 6 = 2 * 3 by decide, Nat.coprime_mul_iff_right]
  constructor
  · apply Nat.Coprime.symm
    rw [Nat.prime_two.coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero]
    omega
  · apply Nat.Coprime.symm
    rw [Nat.prime_three.coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero]
    omega

private noncomputable def normalizePair {m : ℕ} (hm : Odd m)
    (hq : Fintype.card F = 2 ^ m) : Fˣ × F ≃ Fˣ × F :=
  let hcop : (Nat.card Fˣ).Coprime 6 := by
    rw [Nat.card_units, Nat.card_eq_fintype_card, hq]
    exact coprime_six hm
  let power := Equiv.ofBijective _ (hcop.pow_left_bijective (G := Fˣ))
  (Equiv.prodCongrRight fun a : Fˣ =>
    (Equiv.mulLeft₀ (((a : F) ^ 5)⁻¹) (inv_ne_zero (pow_ne_zero _ (Units.ne_zero a)))).trans
      (Equiv.addRight (1 : F))).trans
    (Equiv.prodCongr (power.trans (Equiv.inv Fˣ)) (Equiv.refl F))

omit [DecidableEq F] [CharP F 2] in
private theorem normalizePair_apply {m : ℕ} (hm : Odd m)
    (hq : Fintype.card F = 2 ^ m) (a : Fˣ) (b : F) :
    normalizePair hm hq (a, b) = ((a ^ 6)⁻¹, ((a : F) ^ 5)⁻¹ * b + 1) := rfl

private theorem fiberSize_normalize {m : ℕ} (hm : Odd m)
    (hq : Fintype.card F = 2 ^ m) (a : Fˣ) (b : F) :
    fiberSize a b =
      normalFiberSize m ((normalizePair hm hq (a, b)).1 : F) (normalizePair hm hq (a, b)).2 := by
  rw [normalizePair_apply, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, ← normalFiberSize_eq hm hq]
  let scale := Equiv.mulLeft₀ (a : F) (Units.ne_zero a)
  let label := (Equiv.mulLeft₀ (((a : F) ^ 5)⁻¹)
    (inv_ne_zero (pow_ne_zero _ (Units.ne_zero a)))).trans (Equiv.addRight (1 : F))
  have hpred (y : F) :
      inversePlusFifth (scale y + a) + inversePlusFifth (scale y) = b ↔
        normalOutput (((a : F) ^ 6)⁻¹) y = label b := by
    rw [← normalOutput_eq a y]
    exact label.injective.eq_iff.symm
  unfold fiberSize
  apply card_bij' (fun x _ => scale.symm x) (fun y _ => scale y)
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    apply (hpred (scale.symm x)).mp
    simpa only [Equiv.apply_symm_apply] using hx
  · intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy ⊢
    exact (hpred y).mpr hy
  · intros
    exact scale.apply_symm_apply _
  · intros
    exact scale.symm_apply_apply _

private theorem four_count {m : ℕ} (hm : Odd m) (hq : Fintype.card F = 2 ^ m) :
    multiplicity F 4 = (traceZeroNonzero (F := F) m).card +
      (traceZeroNonzero (F := F) m).card.choose 2 := by
  classical
  let normFour : {p : Fˣ × F // fiberSize p.1 p.2 = 4} ≃ FourFiber m F :=
    Equiv.subtypeEquiv (normalizePair hm hq) fun p => by
      rcases p with ⟨a, b⟩
      rw [fiberSize_normalize hm hq a b]
  have h := Fintype.card_congr (normFour.trans (fourFiberEquiv hm))
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, card_powersetCard] at h
  simpa only [Fintype.card_subtype, multiplicity] using h

end CharTwo

private theorem total_inputs (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    ∑ p : Fˣ × F, fiberSize p.1 p.2 = (Fintype.card F - 1) * Fintype.card F := by
  rw [Fintype.sum_prod_type]
  have hb (a : Fˣ) : ∑ b : F, fiberSize a b = Fintype.card F := by
    simpa [fiberSize] using sum_card_fiberwise_eq_card_filter (univ : Finset F)
      (univ : Finset F) (fun x => inversePlusFifth (x + (a : F)) + inversePlusFifth x)
  simp [hb, Fintype.card_units]

private theorem spectrum_totals
    (hc : ∀ a : Fˣ, ∀ b : F, fiberSize a b = 0 ∨ fiberSize a b = 2 ∨ fiberSize a b = 4) :
    2 * multiplicity F 2 + 4 * multiplicity F 4 = (Fintype.card F - 1) * Fintype.card F ∧
    multiplicity F 0 + multiplicity F 2 + multiplicity F 4 =
      (Fintype.card F - 1) * Fintype.card F := by
  let sizes : Finset ℕ := {0, 2, 4}
  let fiber (p : Fˣ × F) := fiberSize p.1 p.2
  have hmem (p : Fˣ × F) : fiber p ∈ sizes := by
    simpa [sizes, fiber] using hc p.1 p.2
  have hw (k : ℕ) : ∑ p ∈ univ.filter (fun p => fiber p = k), fiber p =
      k * multiplicity F k := by
    rw [mul_comm, multiplicity]
    exact sum_const_nat fun p hp => (mem_filter.mp hp).2
  have hcount := sum_card_fiberwise_eq_card_filter (univ : Finset (Fˣ × F)) sizes fiber
  have hmoment := sum_fiberwise_of_maps_to
    (s := (univ : Finset (Fˣ × F))) (t := sizes) (g := fiber) (fun p _ => hmem p) fiber
  rw [total_inputs F] at hmoment
  simp only [hw] at hmoment
  simp [hmem, Fintype.card_units] at hcount
  change ∑ k ∈ sizes, multiplicity F k = _ at hcount
  constructor
  · simpa [sizes, sum_insert] using hmoment
  · simpa [sizes, sum_insert, add_assoc] using hcount

/-- The exact spectrum conjectured in Calderini, arXiv:2612.04615v1,
Remark 8.10 and question (5) of §10.1. -/
theorem result (m : ℕ) (hm : Odd m) (hm₃ : 3 ≤ m)
    (hq : Fintype.card F = 2 ^ m) :
    multiplicity F 2 = 2 ^ (2 * m - 2) ∧
    multiplicity F 4 = 2 ^ (m - 2) * (2 ^ (m - 1) - 1) ∧
    multiplicity F 0 = (2 ^ m - 1) * 2 ^ m - multiplicity F 2 - multiplicity F 4 ∧
    ∀ k : ℕ, k ≠ 0 → k ≠ 2 → k ≠ 4 → multiplicity F k = 0 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : CharP F 2 := charP_of_card_eq_prime_pow hq
  have hcases (a : Fˣ) (b : F) :
      fiberSize a b = 0 ∨ fiberSize a b = 2 ∨ fiberSize a b = 4 := by
    rw [fiberSize_normalize hm hq a b]
    exact normalFiberSize_cases hm _ _
  obtain ⟨hmoment, htotal⟩ := spectrum_totals hcases
  rw [hq] at hmoment htotal
  let r := (2 : ℕ) ^ (m - 2)
  have hr : 0 < r := by dsimp [r]; positivity
  have hq₄ : (2 : ℕ) ^ m = 4 * r := by
    rw [show m = 2 + (m - 2) by omega, pow_add]
    rfl
  have hq₂ : (2 : ℕ) ^ (m - 1) = 2 * r := by
    rw [show m - 1 = 1 + (m - 2) by omega, pow_add]
    rfl
  have hq_sq : (2 : ℕ) ^ (2 * m - 2) = 4 * r * r := by
    rw [show 2 * m - 2 = 2 + ((m - 2) + (m - 2)) by omega, pow_add, pow_add]
    unfold r
    ring
  have hh := card_traceZero hm hq
  rw [hq, hq₄] at hh
  have hz : (0 : F) ∈ traceZero m := by simp [traceZero, tr_zero]
  have hh' : (traceZeroNonzero (F := F) m).card = 2 * r - 1 := by
    rw [traceZeroNonzero, card_erase_of_mem hz]
    omega
  have hfour : multiplicity F 4 = r * (2 * r - 1) := by
    rw [four_count hm hq, hh', Nat.choose_two_right]
    let h := 2 * r - 1
    change h + h * (h - 1) / 2 = r * h
    have he : h + 1 = 2 * r := by dsimp [h]; omega
    have hpos : 1 ≤ h := by dsimp [h]; omega
    calc
      h + h * (h - 1) / 2 = (2 * h + h * (h - 1)) / 2 := by rw [Nat.mul_add_div (by decide)]
      _ = (h * (h + 1)) / 2 := by
        rw [show 2 * h + h * (h - 1) = h * (2 + (h - 1)) by ring,
          show 2 + (h - 1) = h + 1 by omega]
      _ = r * h := by
        rw [he, show h * (2 * r) = (r * h) * 2 by ring, Nat.mul_div_cancel _ (by decide)]
  have htwo : multiplicity F 2 = 4 * r * r := by
    rw [hq₄, hfour] at hmoment
    have he : (4 * r - 1) * (4 * r) = 2 * (4 * r * r) + 4 * (r * (2 * r - 1)) := by
      rw [Nat.mul_sub_right_distrib, Nat.mul_sub_left_distrib, mul_one, one_mul,
        Nat.mul_sub_left_distrib]
      have hle : 4 * r ≤ 4 * (r * (2 * r)) := by
        exact Nat.mul_le_mul_left 4 (by simpa using (Nat.mul_le_mul_left r (show 1 ≤ 2 * r by omega)))
      rw [← Nat.add_sub_assoc hle]
      congr 1
      ring
    rw [he] at hmoment
    omega
  refine ⟨hq_sq ▸ htwo, hq₂ ▸ hfour, by omega, ?_⟩
  intro k hk₀ hk₂ hk₄
  unfold multiplicity
  apply card_eq_zero.mpr
  ext p
  simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
  intro h
  rcases hcases p.1 p.2 with hz | ht | hf
  · exact hk₀ (h.symm.trans hz)
  · exact hk₂ (h.symm.trans ht)
  · exact hk₄ (h.symm.trans hf)

end D5.S3.Arith.FiniteFields.CalderiniOddSpectrum
