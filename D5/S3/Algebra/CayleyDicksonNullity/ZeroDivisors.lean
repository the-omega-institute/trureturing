/- GID: D5/S3/Algebra/CayleyDicksonNullity/ZeroDivisors
   generality: G
   mirror-B: D5/B/S3/Algebra/CayleyDicksonNullity/ZeroDivisors
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two-term zero divisors of the standard algebras: criterion, distribution and count. -/

/-
admission_basis: escape-witness
zero_divisor_iff: content.  escape_witness: positivity of the nullity integer is decided at the
  highest binary digit in which the two indices differ.
opposite_half_distribution: content.  escape_witness: the map `4z ↦ 2^m - 4 - 8z` carries the values
  of the nullity integer on independent pairs onto the nonzero nullities of opposite halves.
two_mul_ncard_zero_divisor_pairs: content.  escape_witness: the annihilation relation between
  two-element index sets is symmetric and irreflexive, and its vertex degrees are the nullities.
Frozen neighbour: `D5.S3.Algebra.CayleyDicksonLeftRank.sedenion_statistics` counts the pairs of
  opposite halves at the level four.
-/

import D5.S3.Algebra.CayleyDicksonNullity.TwoTermRank
import Mathlib.Algebra.BigOperators.Sym
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Two-term zero divisors in the standard algebras

The standard algebra with `2^n` basis vectors has all doubling parameters equal to `-1`.  The module
decides which elements `e a ± e b` are zero divisors, counts them for indices in opposite halves,
determines all their nullities, and counts the pairs of two-term elements with product zero.
-/

set_option autoImplicit false

namespace D5.S3.Algebra.CayleyDicksonNullity.ZeroDivisors

open CayleyDicksonRank (sign)
open PairNullity DoublingAlgebra PlaneSigns TwoTermRank

variable {F : Type*} [Field F]

/-! ### The criterion -/

/-- Let `a, b < 2^n` differ and let `t` be the highest position in which their binary digits differ.
 In the standard algebra with `2^n` basis vectors, `e a + e b` is a left zero divisor exactly when
`t ≥ 3` and the residues of `a, b` modulo `2^t` are distinct and nonzero.  The same holds for `e a -
e b` and for right zero divisors. -/
theorem zero_divisor_iff {n a b t : ℕ} (h2 : (2 : F) ≠ 0) (ha : a < 2 ^ n) (hb : b < 2 ^ n)
    (ht : a.testBit t ≠ b.testBit t) (hmax : ∀ u, t < u → a.testBit u = b.testBit u)
    {s : F} (hs : s = 1 ∨ s = -1) :
    ((∃ y, y ≠ 0 ∧ (e (std F) n a + s • e (std F) n b) * y = 0) ↔
      3 ≤ t ∧ Indep (a % 2 ^ t) (b % 2 ^ t)) ∧
    ((∃ y, y ≠ 0 ∧ y * (e (std F) n a + s • e (std F) n b) = 0) ↔
      3 ≤ t ∧ Indep (a % 2 ^ t) (b % 2 ^ t)) := by
  have hab : a ≠ b := fun h => ht (by rw [h])
  have hk := finrank_ker_standard h2 ha hb hab hs
  rw [← nu_ne_zero_iff ha hb ht hmax]
  constructor
  · rw [← hk.1, Ne, Submodule.finrank_eq_zero, LinearMap.ker_eq_bot']
    push Not
    simp only [LinearMap.mulLeft_apply]
    exact ⟨fun ⟨y, h, h'⟩ => ⟨y, h', h⟩, fun ⟨y, h, h'⟩ => ⟨y, h', h⟩⟩
  · rw [← hk.2, Ne, Submodule.finrank_eq_zero, LinearMap.ker_eq_bot']
    push Not
    simp only [LinearMap.mulRight_apply]
    exact ⟨fun ⟨y, h, h'⟩ => ⟨y, h', h⟩, fun ⟨y, h, h'⟩ => ⟨y, h', h⟩⟩

/-! ### Opposite halves -/

private theorem opposite_iff {m i j : ℕ} (h2 : (2 : F) ≠ 0) (hm : 3 ≤ m) (hi : i < 2 ^ m)
    (hj : j < 2 ^ m)
    {s : F} (hs : s = 1 ∨ s = -1) :
    (∃ y, y ≠ 0 ∧ (e (std F) (m + 1) i + s • e (std F) (m + 1) (2 ^ m + j)) * y = 0) ↔
        Indep i j := by
  have hp : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
  rw [(zero_divisor_iff (t := m) h2 (by omega) (by omega) ?_ ?_ hs).1, Nat.mod_eq_of_lt hi,
    Nat.add_mod_left, Nat.mod_eq_of_lt hj]
  · exact and_iff_right hm
  · rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hi, Nat.testBit_lt_two_pow hj]
    decide
  · intro u hu
    have hle : 2 ^ (m + 1) ≤ 2 ^ u := Nat.pow_le_pow_right (by norm_num) hu
    rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]

/-- Let `m ≥ 3`, and pair an index `i` of the lower half of the standard algebra with `2^(m+1)`
basis vectors with an index `2^m + j` of the upper half, `i, j < 2^m`.  For either sign, exactly
`(2^m - 1)(2^m - 2)` of the elements `e i ± e (2^m + j)` are left zero divisors and `3 * 2^m - 2`
are not.  The nonzero nullities of these elements are exactly the numbers `8x + 4` with
`x < 2^(m-3)`. -/
theorem opposite_half_distribution {m : ℕ} (h2 : (2 : F) ≠ 0) (hm : 3 ≤ m) {s : F}
    (hs : s = 1 ∨ s = -1) :
    {p : ℕ × ℕ | p.1 < 2 ^ m ∧ p.2 < 2 ^ m ∧
      ∃ y, y ≠ 0 ∧ (e (std F) (m + 1) p.1 + s • e (std F) (m + 1) (2 ^ m + p.2)) * y = 0}.ncard =
        (2 ^ m - 1) * (2 ^ m - 2) ∧
    {p : ℕ × ℕ | p.1 < 2 ^ m ∧ p.2 < 2 ^ m ∧
      ¬ ∃ y, y ≠ 0 ∧ (e (std F) (m + 1) p.1 + s • e (std F) (m + 1) (2 ^ m + p.2)) * y = 0}.ncard =
        3 * 2 ^ m - 2 ∧
    {d | d ≠ 0 ∧ ∃ i < 2 ^ m, ∃ j < 2 ^ m, Module.finrank F (LinearMap.ker (LinearMap.mulLeft F
      (e (std F) (m + 1) i + s • e (std F) (m + 1) (2 ^ m + j)))) = d} =
      {d | ∃ x < 2 ^ (m - 3), d = 8 * x + 4} := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← (card_indep m).1, ← Set.ncard_coe_finset]
    congr 1
    ext ⟨i, j⟩
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range,
        Set.mem_ofPred_eq, and_assoc]
    exact and_congr_right fun hi => and_congr_right fun hj => opposite_iff h2 hm hi hj hs
  · rw [← (card_indep m).2, ← Set.ncard_coe_finset]
    congr 1
    ext ⟨i, j⟩
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range,
        Set.mem_ofPred_eq, and_assoc]
    exact and_congr_right fun hi => and_congr_right fun hj =>
      not_congr (opposite_iff h2 hm hi hj hs)
  · have hp : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    have hfr : ∀ i j, i < 2 ^ m → j < 2 ^ m → Module.finrank F (LinearMap.ker (LinearMap.mulLeft F
        (e (std F) (m + 1) i + s • e (std F) (m + 1) (2 ^ m + j)))) = nu (m + 1) i (2 ^ m + j) :=
      fun i j hi hj => (finrank_ker_standard h2 (by omega) (by omega) (by omega) hs).1
    have h8 : 2 ^ m = 8 * 2 ^ (m - 3) := by
      obtain ⟨w, rfl⟩ : ∃ w, m = w + 3 := ⟨m - 3, by omega⟩
      rw [Nat.add_sub_cancel]; ring
    have hval := (nu_distribution hm).1
    ext d
    constructor
    · rintro ⟨hd, i, hi, j, hj, rfl⟩
      rw [hfr i j hi hj] at hd ⊢
      have h : Indep i j := by
        by_contra h
        exact hd ((nu_opposite hi hj).2 h)
      have h1 := (nu_opposite hi hj).1 h
      obtain ⟨z, hz, hz'⟩ : nu m i j ∈ {v | ∃ x < 2 ^ (m - 3), v = 4 * x} :=
        hval ▸ ⟨i, hi, j, hj, h.2.2, rfl⟩
      exact ⟨2 ^ (m - 3) - 1 - z, by omega, by omega⟩
    · rintro ⟨x, hx, rfl⟩
      have hpair : ∃ i < 2 ^ m, ∃ j < 2 ^ m, Indep i j ∧ nu m i j = 4 * (2 ^ (m - 3) - 1 - x) := by
        by_cases h0 : 2 ^ (m - 3) - 1 - x = 0
        · refine ⟨1, by omega, 2, by omega, by decide, ?_⟩
          rw [h0]
          by_contra h
          have h3 := (nu_ne_zero_iff (t := 1) (n := m) (a := 1) (b := 2) (by omega) (by omega)
            (by decide) fun u hu => ?_).1 h
          · omega
          · have h4 : 2 ^ 2 ≤ 2 ^ u := Nat.pow_le_pow_right (by norm_num) hu
            rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]
        · obtain ⟨i, hi, j, hj, hij, hv⟩ :
            4 * (2 ^ (m - 3) - 1 - x) ∈ {v | ∃ a < 2 ^ m, ∃ b < 2 ^ m, a ≠ b ∧ nu m a b = v} :=
            hval ▸ ⟨_, by omega, rfl⟩
          exact ⟨i, hi, j, hj, by_contra fun h => h0 (by
            have := (nu_closed_form (n := m)).1 h; omega), hv⟩
      obtain ⟨i, hi, j, hj, hij, hv⟩ := hpair
      refine ⟨by omega, i, hi, j, hj, ?_⟩
      rw [hfr i j hi hj]
      have := (nu_opposite hi hj).1 hij
      omega

/-! ### Pairs with product zero -/

private theorem coeff_std (n a b : ℕ) : coeff (std F) n a b = sign n a b := by
  simp [coeff, std]

private theorem sign_sq (n a b : ℕ) : (sign n a b : F) * sign n a b = 1 := by
  rcases sign_cases n a b with h | h <;> simp [h]

private theorem agree_iff {n a b k : ℕ} (h2 : (2 : F) ≠ 0) : Agree n a b k ↔
    (sign n a k : F) * sign n a (k ^^^ (a ^^^ b)) = sign n b k * sign n b (k ^^^ (a ^^^ b)) := by
  have h3 : ¬ (1 : F) = -1 := fun h => h2 (by linear_combination h)
  have h4 : ¬ (-1 : F) = 1 := fun h => h2 (by linear_combination -h)
  unfold Agree
  rcases sign_cases n a k with h1 | h1 <;> rcases sign_cases n a (k ^^^ (a ^^^ b)) with h2 | h2 <;>
    rcases sign_cases n b k with h5 | h5 <;> rcases sign_cases n b (k ^^^ (a ^^^ b)) with
        h6 | h6 <;>
    simp [h1, h2, h5, h6, h3, h4]

private theorem repr_e {n k : ℕ} (hk : k < 2 ^ n) (r : Fin (2 ^ n)) :
    (basis (std F) n).repr (e (std F) n k) r = if k = r then 1 else 0 := by
  rw [← (basis_products n).1 ⟨k, hk⟩, Module.Basis.repr_self, Finsupp.single_apply]
  simp only [Fin.ext_iff]

private theorem product_eq {n a b c d : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) (hc : c < 2 ^ n)
    (hd : d < 2 ^ n) (s t : F) :
    (e (std F) n a + s • e (std F) n b) * (e (std F) n c + t • e (std F) n d) =
      (sign n a c : F) • e (std F) n (a ^^^ c) + (t * sign n a d) • e (std F) n (a ^^^ d) +
        ((s * sign n b c) • e (std F) n (b ^^^ c) +
          (s * t * sign n b d) • e (std F) n (b ^^^ d)) := by
  have hm := (basis_products (g := std F) n).2.1
  rw [add_mul, mul_add, mul_add, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
    hm a ha c hc, hm a ha d hd, hm b hb c hc, hm b hb d hd]
  simp only [coeff_std, smul_smul]
  congr 3
  ring

private theorem annihilate_iff {n a b c d : ℕ} (h2 : (2 : F) ≠ 0) (ha : a < 2 ^ n) (hb : b < 2 ^ n)
    (hc : c < 2 ^ n) (hd : d < 2 ^ n) (hab : a ≠ b) (hcd : c ≠ d) :
    (∃ s t : F, (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧
      (e (std F) n a + s • e (std F) n b) * (e (std F) n c + t • e (std F) n d) = 0) ↔
    d = c ^^^ (a ^^^ b) ∧ Agree n a b c := by
  have hac := Nat.xor_lt_two_pow ha hc
  have had := Nat.xor_lt_two_pow ha hd
  have hbc := Nat.xor_lt_two_pow hb hc
  have hbd := Nat.xor_lt_two_pow hb hd
  have x1 : a ^^^ d ≠ a ^^^ c := fun h => hcd (Nat.xor_right_injective h).symm
  have x2 : b ^^^ c ≠ a ^^^ c := fun h => hab (Nat.xor_left_injective h).symm
  have x3 : b ^^^ d ≠ a ^^^ d := fun h => hab (Nat.xor_left_injective h).symm
  have x4 : b ^^^ d = a ^^^ c ↔ d = c ^^^ (a ^^^ b) := by
    constructor
    · intro h
      have := congrArg (b ^^^ ·) h
      simp only [Nat.xor_xor_cancel_left] at this
      rw [this, Nat.xor_comm b, Nat.xor_comm a, Nat.xor_assoc]
    · rintro rfl
      rw [Nat.xor_comm c, ← Nat.xor_assoc, Nat.xor_comm a, Nat.xor_xor_cancel_left]
  have x5 : d = c ^^^ (a ^^^ b) → b ^^^ c = a ^^^ d := by
    rintro rfl
    rw [Nat.xor_comm c, ← Nat.xor_assoc, Nat.xor_xor_cancel_left]
  constructor
  · rintro ⟨s, t, hs, ht, h⟩
    rw [product_eq ha hb hc hd] at h
    have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    have ht0 : t ≠ 0 := by rcases ht with rfl | rfl <;> norm_num
    have e1 := congrArg (fun z => (basis (std F) n).repr z ⟨a ^^^ c, hac⟩) h
    have e2 := congrArg (fun z => (basis (std F) n).repr z ⟨a ^^^ d, had⟩) h
    simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, repr_e hac, repr_e had,
      repr_e hbc, repr_e hbd, map_zero, Finsupp.zero_apply, smul_eq_mul, x1, x2, x3, x1.symm,
      ↓reduceIte, mul_one, mul_zero, add_zero, zero_add] at e1 e2
    have hdc : d = c ^^^ (a ^^^ b) := by
      by_contra hne
      rw [ite_eq_right (mt x4.1 hne), mul_zero, add_zero] at e1
      rcases sign_cases n a c with h1 | h1 <;> simp [h1] at e1
    refine ⟨hdc, (agree_iff h2).2 ?_⟩
    rw [ite_eq_left (x4.2 hdc)] at e1
    rw [ite_eq_left (x5 hdc)] at e2
    rw [← hdc]
    apply mul_left_cancel₀ ht0
    linear_combination (t * sign n a d) * e1 - (s * t * sign n b d) * e2 +
      (t * sign n b c * sign n b d) * hs2
  · rintro ⟨hdc, h⟩
    rw [agree_iff h2, ← hdc] at h
    have s1 := sign_sq (F := F) n b d
    refine ⟨1, -(sign n a c * sign n b d), .inl rfl, ?_, ?_⟩
    · rcases sign_cases n a c with h1 | h1 <;> rcases sign_cases n b d with h3 | h3 <;>
          simp [h1, h3]
    · rw [product_eq ha hb hc hd, x4.2 hdc, x5 hdc]
      have e1 : (sign n a c : F) + 1 * -(sign n a c * sign n b d) * sign n b d = 0 := by
        linear_combination (-(sign n a c : F)) * s1
      have e2 : -(sign n a c * sign n b d) * (sign n a d : F) + 1 * sign n b c = 0 := by
        linear_combination (-(sign n b d : F)) * h - (sign n b c : F) * s1
      calc _ = ((sign n a c : F) + 1 * -(sign n a c * sign n b d) * sign n b d) •
              e (std F) n (a ^^^ c) +
            (-(sign n a c * sign n b d) * (sign n a d : F) + 1 * sign n b c) •
              e (std F) n (a ^^^ d) := by module
        _ = 0 := by rw [e1, e2, zero_smul, zero_smul, add_zero]

/-- Conjugation exchanges the two factors. -/
private theorem agree_dual {n a b c d : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) (hc : c < 2 ^ n)
    (hd : d < 2 ^ n) (hab : a ≠ b) (hcd : c ≠ d) (h : d = c ^^^ (a ^^^ b) ∧ Agree n a b c) :
    b = a ^^^ (c ^^^ d) ∧ Agree n c d a := by
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  rw [← annihilate_iff h2 ha hb hc hd hab hcd] at h
  rw [← annihilate_iff h2 hc hd ha hb hcd hab]
  obtain ⟨s, t, hs, ht, h⟩ := h
  have key : ∀ x y : ℕ, x < 2 ^ n → y < 2 ^ n → ∀ u : ℚ, (u = 1 ∨ u = -1) → ∃ v w : ℚ, v ≠ 0 ∧
      (w = 1 ∨ w = -1) ∧
      star (e (std ℚ) n x + u • e (std ℚ) n y) = v • (e (std ℚ) n x + w • e (std ℚ) n y) := by
    intro x y hx hy u hu
    have hstar : star (e (std ℚ) n x + u • e (std ℚ) n y) =
        star (e (std ℚ) n x) + u • star (e (std ℚ) n y) := by
      rw [star_add]; exact congrArg _ (map_smul (conj (std ℚ) n) u _)
    rw [hstar, (star_basis hx).1, (star_basis hy).1]
    by_cases h1 : x = 0 <;> by_cases h2 : y = 0
    · exact ⟨1, u, one_ne_zero, hu, by simp only [h1, h2, ↓reduceIte]; module⟩
    · exact ⟨1, -u, one_ne_zero, by rcases hu with rfl | rfl <;> norm_num, by
        simp only [h1, h2, ↓reduceIte]; module⟩
    · exact ⟨-1, -u, by norm_num, by rcases hu with rfl | rfl <;> norm_num, by
        simp only [h1, h2, ↓reduceIte]; module⟩
    · exact ⟨-1, u, by norm_num, hu, by simp only [h1, h2, ↓reduceIte]; module⟩
  obtain ⟨v, w, hv, hw, h3⟩ := key a b ha hb s hs
  obtain ⟨v', w', hv', hw', h4⟩ := key c d hc hd t ht
  refine ⟨w', w, hw', hw, ?_⟩
  have h5 := congrArg star h
  rw [star_mul, h3, h4, star_zero, smul_mul_assoc, mul_smul_comm, smul_smul] at h5
  exact (smul_eq_zero.1 h5).resolve_left (mul_ne_zero hv' hv)

private theorem not_agree_self {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) (hab : a ≠ b) :
    ¬ Agree n a b a := by
  let c : ℕ → ℚ := fun a => if a = 0 then 1 else -1
  have hstar : ∀ x < 2 ^ n, star (e (std ℚ) n x) = c x • e (std ℚ) n x := fun x hx =>
    (star_basis hx).1
  have hc : ∀ x, c x * c x = 1 := fun x => by simp only [c]; split_ifs <;> norm_num
  have hm := (basis_products (g := std ℚ) n).2.1
  have hne : ∀ x < 2 ^ n, e (std ℚ) n x ≠ 0 := fun x hx => by
    rw [← (basis_products (g := std ℚ) n).1 ⟨x, hx⟩]; exact (basis (std ℚ) n).ne_zero _
  have hself : ∀ x < 2 ^ n, (sign n x x : ℚ) = c x := fun x hx => by
    have h1 := (star_basis (g := std ℚ) hx).2
    rw [hstar x hx, mul_smul_comm, hm x hx x hx, Nat.xor_self, coeff_std, smul_smul,
      show nrm (std ℚ) n x = 1 by simp [nrm, std]] at h1
    have h3 := smul_left_injective ℚ (hne 0 (by positivity)) h1
    linear_combination (c x) * h3 - (sign n x x : ℚ) * hc x
  have hxab : a ^^^ b ≠ 0 := by rwa [Ne, Nat.xor_eq_zero_iff]
  have hanti : (sign n b a : ℚ) = - (c a * c b * sign n a b) := by
    have h1 := congrArg star (hm a ha b hb)
    have h3 : star (coeff (std ℚ) n a b • e (std ℚ) n (a ^^^ b)) =
        coeff (std ℚ) n a b • star (e (std ℚ) n (a ^^^ b)) := map_smul (conj (std ℚ) n) _ _
    rw [star_mul, h3, hstar a ha, hstar b hb, hstar _ (Nat.xor_lt_two_pow ha hb), smul_mul_assoc,
      mul_smul_comm, hm b hb a ha, Nat.xor_comm b a, coeff_std, coeff_std, smul_smul, smul_smul,
      smul_smul] at h1
    have h4 := smul_left_injective ℚ (hne _ (Nat.xor_lt_two_pow ha hb)) h1
    have h5 : c (a ^^^ b) = -1 := by simp only [c, hxab, ↓reduceIte]
    simp only [h5] at h4
    linear_combination (c a * c b) * h4 - (sign n b a : ℚ) * (c a * c a) * hc b -
      (sign n b a : ℚ) * hc a
  rw [agree_iff (F := ℚ) two_ne_zero, Nat.xor_xor_cancel_left, hself a ha, hself b hb, hanti]
  intro h
  have h1 : c a * sign n a b = 0 := by
    linear_combination h / 2 - (c a * sign n a b : ℚ) / 2 * hc b
  have h3 := sign_sq (F := ℚ) n a b
  have h4 := hc a
  rcases mul_eq_zero.1 h1 with h | h
  · rw [h] at h4; norm_num at h4
  · rw [h] at h3; norm_num at h3

private theorem agree_swap {n a b k : ℕ} : Agree n b a k ↔ Agree n a b k := by
  unfold Agree; rw [Nat.xor_comm b a]; exact eq_comm

private theorem agree_shift {n a b k : ℕ} : Agree n a b (k ^^^ (a ^^^ b)) ↔ Agree n a b k := by
  unfold Agree
  rw [Nat.xor_xor_cancel_right, mul_comm (sign n a _), mul_comm (sign n b _)]

/-- The annihilation relation between two-element index sets. -/
private def Rel (n : ℕ) (x y : Sym2 (Fin (2 ^ n))) : Prop :=
  ∃ a b c d : Fin (2 ^ n), a ≠ b ∧ x = s(a, b) ∧ y = s(c, d) ∧
    d.1 = c.1 ^^^ (a.1 ^^^ b.1) ∧ Agree n a b c

private theorem rel_mk {n : ℕ} (a b c d : Fin (2 ^ n)) :
    Rel n s(a, b) s(c, d) ↔ a ≠ b ∧ d.1 = c.1 ^^^ (a.1 ^^^ b.1) ∧ Agree n a b c := by
  constructor
  · rintro ⟨a', b', c', d', hab, h1, h2, h3, h4⟩
    rw [Sym2.eq_iff] at h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hab, h3, h4⟩
    · exact ⟨hab, by rw [h3, Nat.xor_xor_cancel_right], by rw [h3, agree_shift]; exact h4⟩
    · exact ⟨hab.symm, by rw [h3, Nat.xor_comm a.1], agree_swap.2 h4⟩
    · exact ⟨hab.symm, by rw [h3, Nat.xor_comm a.1, Nat.xor_xor_cancel_right], by
        rw [agree_swap, h3, agree_shift]; exact h4⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨a, b, c, d, h1, rfl, rfl, h2, h3⟩

private theorem ne_of_partner {n : ℕ} {a b c d : Fin (2 ^ n)} (hab : a ≠ b)
    (hd : d.1 = c.1 ^^^ (a.1 ^^^ b.1)) : c ≠ d := fun h =>
  (partner_involution hab).2 c (Fin.ext (hd.symm.trans (congrArg Fin.val h.symm)))

private def relGraph (n : ℕ) : SimpleGraph (Sym2 (Fin (2 ^ n))) where
  Adj := Rel n
  symm := ⟨fun x y => by
    rintro ⟨a, b, c, d, hab, rfl, rfl, hd, hp⟩
    have hcd := ne_of_partner hab hd
    have h := agree_dual a.2 b.2 c.2 d.2 (fun h => hab (Fin.ext h)) (fun h => hcd (Fin.ext h))
      ⟨hd, hp⟩
    exact ⟨c, d, a, b, hcd, rfl, rfl, h.1, h.2⟩⟩
  loopless := ⟨fun x => by
    induction x with
    | h a b =>
      rw [rel_mk]
      rintro ⟨hab, _, hp⟩
      exact not_agree_self a.2 b.2 (fun h => hab (Fin.ext h)) hp⟩

private theorem card_rel {n : ℕ} (a b : Fin (2 ^ n)) (hab : a ≠ b) [DecidablePred (Rel n s(a, b))] :
    (Finset.univ.filter (Rel n s(a, b))).card = nu n a b := by
  classical
  have hab' : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
  let T : Fin (2 ^ n) → Fin (2 ^ n) := partner a b
  obtain ⟨hTT, hTne⟩ : (∀ k, T (T k) = k) ∧ ∀ k, T k ≠ k := partner_involution hab
  let S : Finset (Fin (2 ^ n)) := Finset.univ.filter fun k => Agree n a b k
  have hS : ∀ k, k ∈ S ↔ Agree n a b k := fun k => by simp [S]
  have hST : ∀ k, T k ∈ S ↔ k ∈ S := fun k => by rw [hS, hS]; exact agree_shift
  have hSc : S.card = 2 * nu n a b := by
    rw [← card_sign_agreement a.2 b.2 hab', Finset.card_filter, Finset.card_filter,
      Finset.sum_range]
  have himg : Finset.univ.filter (Rel n s(a, b)) = S.image fun k => s(k, T k) := by
    ext y
    induction y with
    | h c d =>
      rw [Finset.mem_filter, rel_mk, Finset.mem_image]
      constructor
      · rintro ⟨-, -, hd, hp⟩
        exact ⟨c, (hS c).2 hp, by rw [show T c = d from Fin.ext hd.symm]⟩
      · rintro ⟨k, hk, h⟩
        refine ⟨Finset.mem_univ _, hab, ?_⟩
        rw [Sym2.eq_iff] at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨rfl, (hS k).1 hk⟩
        · exact ⟨(Nat.xor_xor_cancel_right ..).symm, (hS _).1 ((hST k).2 hk)⟩
  have hfib : ∀ y ∈ S.image (fun k => s(k, T k)), (S.filter fun k => s(k, T k) = y).card = 2 := by
    intro y hy
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hy
    have : (S.filter fun l => s(l, T l) = s(k, T k)) = {k, T k} := by
      ext l
      rw [Finset.mem_filter, Sym2.eq_iff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩
        · exact .inl h
        · exact .inr h
      · rintro (rfl | rfl)
        · exact ⟨hk, .inl ⟨rfl, rfl⟩⟩
        · exact ⟨(hST k).2 hk, .inr ⟨rfl, hTT k⟩⟩
    rw [this, Finset.card_pair (hTne k).symm]
  have h := Finset.card_eq_sum_card_image (fun k => s(k, T k)) S
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, hSc] at h
  rw [himg]; omega

/-- In the standard algebra with `2h` basis vectors, `h = 2^n`, consider the unordered pairs
`{{a, b}, {c, d}}` of two-element index sets with `(e a ± e b) * (e c ± e d) = 0` for a suitable
choice of the two signs.  Twice their number is `(h - 1)(h - 2)(h - 4)`. -/
theorem two_mul_ncard_zero_divisor_pairs (n : ℕ) (h2 : (2 : F) ≠ 0) :
    2 * {z : Sym2 (Sym2 (Fin (2 ^ (n + 1)))) | ∃ a b c d : Fin (2 ^ (n + 1)), a ≠ b ∧ c ≠ d ∧
      z = s(s(a, b), s(c, d)) ∧ ∃ s t : F, (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧
        (e (std F) (n + 1) a + s • e (std F) (n + 1) b) *
          (e (std F) (n + 1) c + t • e (std F) (n + 1) d) = 0}.ncard =
      (2 ^ n - 1) * (2 ^ n - 2) * (2 ^ n - 4) := by
  classical
  have hset : {z : Sym2 (Sym2 (Fin (2 ^ (n + 1)))) | ∃ a b c d : Fin (2 ^ (n + 1)), a ≠ b ∧ c ≠ d ∧
      z = s(s(a, b), s(c, d)) ∧ ∃ s t : F, (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧
        (e (std F) (n + 1) a + s • e (std F) (n + 1) b) *
          (e (std F) (n + 1) c + t • e (std F) (n + 1) d) = 0} =
      ((relGraph (n + 1)).edgeFinset : Set _) := by
    ext z
    rw [SimpleGraph.coe_edgeFinset]
    constructor
    · rintro ⟨a, b, c, d, hab, hcd, rfl, h⟩
      rw [annihilate_iff h2 a.2 b.2 c.2 d.2 (fun h => hab (Fin.ext h))
          (fun h => hcd (Fin.ext h))] at h
      rw [SimpleGraph.mem_edgeSet]
      exact ⟨a, b, c, d, hab, rfl, rfl, h.1, h.2⟩
    · induction z with
      | h x y =>
        rw [SimpleGraph.mem_edgeSet]
        rintro ⟨a, b, c, d, hab, rfl, rfl, hd, hp⟩
        have hab' : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
        have hcd := ne_of_partner hab hd
        exact ⟨a, b, c, d, hab, hcd, rfl,
            (annihilate_iff h2 a.2 b.2 c.2 d.2 hab' (fun h => hcd (Fin.ext h))).2
          ⟨hd, hp⟩⟩
  rw [hset, Set.ncard_coe_finset, ← SimpleGraph.sum_degrees_eq_twice_card_edges, ← sum_nu]
  have hdeg : ∀ x : Sym2 (Fin (2 ^ (n + 1))), (relGraph (n + 1)).degree x =
      (Finset.univ.filter (Rel (n + 1) x)).card := by
    intro x
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext y
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
    exact ⟨fun h => ⟨Finset.mem_univ _, h⟩, fun h => h.2⟩
  have hdiag : ∀ x : Sym2 (Fin (2 ^ (n + 1))), x.IsDiag → (relGraph (n + 1)).degree x = 0 := by
    intro x hx
    rw [hdeg, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro y - ⟨a, b, c, d, hab, rfl, -, -, -⟩
    exact hab (Sym2.mk_isDiag_iff.1 hx)
  have h1 : ∑ x : Sym2 (Fin (2 ^ (n + 1))), (relGraph (n + 1)).degree x =
      ∑ x ∈ (Finset.univ : Finset (Fin (2 ^ (n + 1)))).sym2 with ¬ x.IsDiag,
          (relGraph (n + 1)).degree x := by
    rw [Finset.sum_filter, Finset.sym2_univ]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : x.IsDiag
    · simp [h, hdiag x h]
    · simp [h]
  rw [h1, Finset.sum_sym2_filter_not_isDiag, Finset.sum_sigma']
  refine Finset.sum_bij' (fun p _ => ⟨p.2.1, p.1.1⟩) (fun p hp =>
    have h := Finset.mem_sigma.mp hp
    have hb := Finset.mem_range.mp h.1
    (⟨p.2, (Finset.mem_range.mp h.2).trans hb⟩, ⟨p.1, hb⟩)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    exact Finset.mem_sigma.2 ⟨Finset.mem_range.2 b.2, Finset.mem_range.2 (Finset.mem_filter.1 hp).2⟩
  · rintro ⟨b, a⟩ hp
    have hab : a < b := Finset.mem_range.1 (Finset.mem_sigma.1 hp).2
    exact Finset.mem_filter.2
      ⟨Finset.mem_offDiag.2 ⟨Finset.mem_univ _, Finset.mem_univ _,
        fun h => hab.ne (congrArg Fin.val h)⟩, hab⟩
  · rintro ⟨a, b⟩ _; rfl
  · rintro ⟨a, b⟩ _; rfl
  · rintro ⟨a, b⟩ hp
    rw [hdeg]
    exact card_rel a b (Finset.mem_filter.1 hp).2.ne

end D5.S3.Algebra.CayleyDicksonNullity.ZeroDivisors
