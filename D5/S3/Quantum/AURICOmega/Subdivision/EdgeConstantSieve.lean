/- GID: D5/S3/Quantum/AURICOmega/Subdivision/EdgeConstantSieve
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Subdivision/EdgeConstantSieve
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: In a field of characteristic zero, if 2 is a vertex of the edge subdivision with constant lam, then lam is a nonzero algebraic integer whose minimal polynomial M over the integers has M(-1) dividing 2 and whose reverse at 2 is coprime to num + den of every rational vertex; if moreover lam is a root of a nonzero integer polynomial of degree at most 2 and every positive integer is a vertex, then lam = 1, lam^2 + lam = 1 or lam^2 + 2 lam = 1. -/

import D5.S3.Quantum.AURICOmega.Subdivision.EdgeWordPair
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
The vertices `EdgeVertex lam` of the edge subdivision are generated from the slope `1` by the
left map `t ↦ lam * t / (1 + lam * t)` and the right map `t ↦ 1 + t / lam`. This module reads the
divisibility facts of `EdgeWordPair.dvd_of_dvd_edgePair` at the minimal polynomial
`M = minpoly ℤ lam` of a constant in a field of characteristic zero.

**Sieve.** `isIntegral_of_edgeVertex_two`: if `2` is a vertex, then `lam` is integral over `ℤ`,
`lam ≠ 0`, `M(-1)` divides `2`, and for every rational vertex `q` the value of the reverse of `M`
at `2` is coprime to `q.num + q.den`.

**Classification in degree at most two.** `eq_of_forall_natCast_edgeVertex`: if `lam` is a root of
a nonzero integer polynomial of degree at most `2` and every positive integer is a vertex, then
`lam = 1`, `lam ^ 2 + lam = 1` or `lam ^ 2 + 2 * lam = 1`.

**Proof.** At the constant `0` the only vertices are `0` and `1`, so `lam ≠ 0`. A rational vertex
`q` has a word `l` with `q * Q_l(lam) = P_l(lam)` (`edgeVertex_iff_exists_edgePair`), so the
integer polynomial `C q.num * Q_l - C q.den * P_l` vanishes at `lam`. For `q = 2` this polynomial
has degree at most the length `n` of `l` and coefficient `2 - 1 = 1` at `X ^ n`
(`edgePair_natDegree_le_and_coeff`), hence is monic, and `lam` is integral. Since `ℤ` is
integrally closed, `M` divides each such polynomial (`minpoly.isIntegrallyClosed_dvd`), and
`dvd_of_dvd_edgePair` applies with the monic `M`. At `q = 2` the three cases give `M(-1)`
dividing `1`, `1` or `2`. The reverse of `M` has constant coefficient `1`, so its value `r` at `2`
is odd; `r` divides `2 ^ (n + 1) * a - (a + b) * R` for `a = q.num`, `b = q.den` and an integer
`R`, so a common divisor of `r` and `a + b` divides `a`, then `b`, and is a unit.

For the classification, `M` divides the given polynomial, so it has degree `1` or `2`. Every
positive integer `k` is a vertex, so `r` is coprime to `k + 1`; taking `k + 1 = |r|` when
`|r| ≥ 2` shows `r = 1` or `r = -1`. In degree one `M = X + c` and `r = 1 + 2 * c`, so `c = -1`
(`c = 0` would give `lam = 0`). In degree two `M = X ^ 2 + b * X + c` with `c ≠ 0` (otherwise
`lam = -b` and `M` would divide `X + C b`), `r = 1 + 2 * b + 4 * c` and
`M(-1) = 1 - b + c ∈ {±1, ±2}`, which leaves `(b, c) = (2, -1)` and `(b, c) = (1, -1)`.
-/

namespace D5.S3.Quantum.AURICOmega.Subdivision.EdgeConstantSieve

open Polynomial
open D5.S3.Quantum.AURICOmega.Subdivision.EdgeSubdivision
open D5.S3.Quantum.AURICOmega.Subdivision.EdgeWordPair

/-- In every field, the vertices at the constant `0` are only `0` and `1`: the left map is
constantly `0` and the right map constantly `1`. -/
private theorem eq_zero_or_one_of_edgeVertex_zero {F : Type*} [Field F] {t : F}
    (h : EdgeVertex (0 : F) t) : t = 0 ∨ t = 1 := by
  induction h with
  | root => exact Or.inr rfl
  | left _ _ => left; rw [zero_mul, zero_div]
  | right _ _ => right; rw [div_zero, add_zero]

/-- In a field of characteristic zero, a rational vertex `q` has a word `l` for which the integer
polynomial `C q.num * Q_l - C q.den * P_l` vanishes at `lam`. -/
private theorem exists_word {F : Type*} [Field F] [CharZero F] {lam : F} {q : ℚ}
    (h : EdgeVertex lam (q : F)) : ∃ l : List Bool,
      aeval lam (C q.num * (edgePair l).2 - C (q.den : ℤ) * (edgePair l).1) = 0 := by
  obtain ⟨l, -, hl⟩ := (edgeVertex_iff_exists_edgePair ℤ).mp h
  refine ⟨l, ?_⟩
  have hd : (q.den : F) ≠ 0 := by exact_mod_cast q.den_nz
  have hq : (q : F) * q.den = q.num := by
    rw [Rat.cast_def]; field_simp
  rw [map_sub, map_mul, map_mul, aeval_C, aeval_C, algebraMap_int_eq, eq_intCast, eq_intCast,
    Int.cast_natCast]
  rw [← hq, mul_assoc, mul_comm (q.den : F), ← mul_assoc, hl]; ring

/-- An integer polynomial with odd constant coefficient has an odd value at `2`. -/
private theorem odd_eval_two {p : ℤ[X]} (hp : Odd (p.coeff 0)) : Odd (p.eval 2) := by
  have h := sub_dvd_eval_sub 2 0 p
  rw [← coeff_zero_eq_eval_zero, sub_zero] at h
  obtain ⟨k, hk⟩ := h
  have : p.eval 2 = p.coeff 0 + 2 * k := by linarith
  rw [this]; exact hp.add_even (even_two_mul k)

/-- If an odd integer `r` divides `2 ^ k * a - (a + b) * R` and `a`, `b` are coprime, then `r`
is coprime to `a + b`. -/
private theorem isCoprime_of_dvd_sub {r a b R : ℤ} {k : ℕ} (hr : Odd r) (hab : IsCoprime a b)
    (h : r ∣ 2 ^ k * a - (a + b) * R) : IsCoprime r (a + b) := by
  have hrk : IsCoprime r (2 ^ k) := hr.isCoprime_two.pow_right
  rw [Int.isCoprime_iff_gcd_eq_one]
  set g : ℤ := (Int.gcd r (a + b) : ℤ) with hg
  have hgr : g ∣ r := Int.gcd_dvd_left _ _
  have hgs : g ∣ a + b := Int.gcd_dvd_right _ _
  have hga : g ∣ a := by
    have h1 : g ∣ 2 ^ k * a := by
      have := dvd_add (hgr.trans h) (dvd_mul_of_dvd_left hgs R)
      simpa using this
    exact (IsCoprime.of_isCoprime_of_dvd_left hrk hgr).dvd_of_dvd_mul_left h1
  have hgb : g ∣ b := by simpa using dvd_sub hgs hga
  have hu := hab.isUnit_of_dvd' hga hgb
  rw [Int.isUnit_iff] at hu
  omega

/-- In a field of characteristic zero, if `2` is a vertex, then `lam` is a nonzero algebraic
integer, its minimal polynomial `M` over `ℤ` has `M(-1)` dividing `2`, and for every rational
vertex `q` the reverse of `M` at `2` is coprime to `q.num + q.den`. -/
theorem isIntegral_of_edgeVertex_two {F : Type*} [Field F] [CharZero F] {lam : F}
    (h2 : EdgeVertex lam 2) :
    IsIntegral ℤ lam ∧ lam ≠ 0 ∧ (minpoly ℤ lam).eval (-1) ∣ 2 ∧
      ∀ q : ℚ, EdgeVertex lam (q : F) →
        IsCoprime ((minpoly ℤ lam).reverse.eval 2) (q.num + q.den) := by
  have hne : lam ≠ 0 := by
    rintro rfl
    rcases eq_zero_or_one_of_edgeVertex_zero h2 with h | h <;> norm_num at h
  have h2' : EdgeVertex lam ((2 : ℚ) : F) := by rwa [Rat.cast_ofNat]
  have hnum : (2 : ℚ).num = 2 := rfl
  have hden : (2 : ℚ).den = 1 := rfl
  obtain ⟨l, hl⟩ := exists_word h2'
  rw [hnum, hden] at hl
  obtain ⟨⟨hP, hP1⟩, hQ, hQ1⟩ := edgePair_natDegree_le_and_coeff (R := ℤ) l
  have hint : IsIntegral ℤ lam := by
    refine ⟨C 2 * (edgePair l).2 - C ((1 : ℕ) : ℤ) * (edgePair l).1, ?_, ?_⟩
    · apply monic_of_natDegree_le_of_coeff_eq_one l.length
      · exact (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans hQ)
          ((natDegree_C_mul_le _ _).trans hP))
      · simp [hP1, hQ1]
    · rwa [← aeval_def]
  have hmon : (minpoly ℤ lam).Monic := minpoly.monic hint
  have hlc : (minpoly ℤ lam).leadingCoeff ∈ nonZeroDivisors ℤ := by
    rw [hmon.leadingCoeff]; exact one_mem _
  have key : ∀ q : ℚ, EdgeVertex lam (q : F) → ∃ l : List Bool,
      minpoly ℤ lam ∣ C q.num * (edgePair l).2 - C (q.den : ℤ) * (edgePair l).1 :=
    fun q hq => (exists_word hq).imp fun l hl => minpoly.isIntegrallyClosed_dvd hint hl
  refine ⟨hint, hne, ?_, ?_⟩
  · obtain ⟨l, hl⟩ := key 2 h2'
    rw [hnum, hden] at hl
    rcases (dvd_of_dvd_edgePair hl).1 with ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩
    · exact h.trans (by norm_num)
    · exact h.trans (by norm_num)
    · exact h
  · intro q hq
    obtain ⟨l, hl⟩ := key q hq
    have hodd : Odd ((minpoly ℤ lam).reverse.eval 2) :=
      odd_eval_two (by rw [coeff_zero_reverse, hmon.leadingCoeff]; exact odd_one)
    have hab : IsCoprime q.num (q.den : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]; exact_mod_cast q.reduced
    exact isCoprime_of_dvd_sub hodd hab ((dvd_of_dvd_edgePair hl).2 hlc).2.2

/-- In a field of characteristic zero, if `lam` is a root of a nonzero integer polynomial of
degree at most `2` and every positive integer is a vertex, then `lam = 1`, `lam ^ 2 + lam = 1`
or `lam ^ 2 + 2 * lam = 1`. -/
theorem eq_of_forall_natCast_edgeVertex {F : Type*} [Field F] [CharZero F] {lam : F} {M : ℤ[X]}
    (hM : M ≠ 0) (hdeg : M.natDegree ≤ 2) (hroot : aeval lam M = 0)
    (hall : ∀ n : ℕ, 0 < n → EdgeVertex lam (n : F)) :
    lam = 1 ∨ lam ^ 2 + lam = 1 ∨ lam ^ 2 + 2 * lam = 1 := by
  have h2 : EdgeVertex lam 2 := by exact_mod_cast hall 2 two_pos
  obtain ⟨hint, hne, he, hcop⟩ := isIntegral_of_edgeVertex_two h2
  set m := minpoly ℤ lam with hm
  have hmon : m.Monic := minpoly.monic hint
  have hd2 : m.natDegree ≤ 2 :=
    (natDegree_le_of_dvd (minpoly.isIntegrallyClosed_dvd hint hroot) hM).trans hdeg
  have hd1 : 0 < m.natDegree := minpoly.natDegree_pos hint
  have hlc : m.coeff m.natDegree = 1 := hmon.coeff_natDegree
  have hodd : Odd (m.reverse.eval 2) :=
    odd_eval_two (by rw [coeff_zero_reverse, hmon.leadingCoeff]; exact odd_one)
  have hr1 : m.reverse.eval 2 = 1 ∨ m.reverse.eval 2 = -1 := by
    set r := m.reverse.eval 2
    have h0 : r ≠ 0 := by rintro h; rw [h] at hodd; exact Int.not_odd_zero hodd
    rcases (show 0 < r.natAbs - 1 ∨ r.natAbs = 1 by omega) with hn | hn
    · have hc := hcop _ (by rw [Rat.cast_natCast]; exact hall _ hn)
      have e : ((r.natAbs - 1 : ℕ) : ℚ).num + ((r.natAbs - 1 : ℕ) : ℚ).den =
          (r.natAbs : ℤ) := by
        simp only [Rat.num_natCast, Rat.den_natCast, Nat.cast_one]; omega
      rw [e, Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast,
        Nat.gcd_self] at hc
      omega
    · omega
  have hrev : m.reverse.eval 2 = m.coeff (revAt m.natDegree 0) +
      m.coeff (revAt m.natDegree 1) * 2 + m.coeff (revAt m.natDegree 2) * 4 := by
    rw [eval_eq_sum_range' (n := 3) (lt_of_le_of_lt (reverse_natDegree_le m) (by omega))]
    simp [Finset.sum_range_succ, coeff_reverse]
  have hev : m.eval (-1) = m.coeff 0 - m.coeff 1 + m.coeff 2 := by
    rw [eval_eq_sum_range' (n := 3) (by omega)]; simp [Finset.sum_range_succ]; ring
  have hae : (m.coeff 0 : F) + m.coeff 1 * lam + m.coeff 2 * lam ^ 2 = 0 := by
    rw [← minpoly.aeval ℤ lam, ← hm, aeval_eq_sum_range' (n := 3) (by omega)]
    simp [Finset.sum_range_succ, zsmul_eq_mul]
  have heu : m.eval (-1) ≤ 2 := Int.le_of_dvd two_pos he
  have hel : -m.eval (-1) ≤ 2 := Int.le_of_dvd two_pos (neg_dvd.mpr he)
  have he0 : m.eval (-1) ≠ 0 := by rintro h; rw [h, zero_dvd_iff] at he; norm_num at he
  rcases (show m.natDegree = 1 ∨ m.natDegree = 2 by omega) with hd | hd
  · have hc2 : m.coeff 2 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hd] at hrev hlc
    have h10 : revAt 1 0 = 1 := rfl
    have h11 : revAt 1 1 = 0 := rfl
    have h12 : revAt 1 2 = 2 := rfl
    rw [h10, h11, h12] at hrev
    have hc0 : m.coeff 0 = 0 ∨ m.coeff 0 = -1 := by omega
    rw [hc2, hlc] at hae
    rcases hc0 with hc0 | hc0 <;> rw [hc0] at hae <;> push_cast at hae
    · exact absurd (by linear_combination hae) hne
    · left; linear_combination hae
  · rw [hd] at hrev hlc
    have h20 : revAt 2 0 = 2 := rfl
    have h21 : revAt 2 1 = 1 := rfl
    have h22 : revAt 2 2 = 0 := rfl
    rw [h20, h21, h22] at hrev
    have hc0 : m.coeff 0 ≠ 0 := by
      intro hc0
      have hlin : lam + m.coeff 1 = 0 := by
        rw [hc0, hlc] at hae; push_cast at hae
        have : lam * (lam + m.coeff 1) = 0 := by linear_combination hae
        exact (mul_eq_zero.mp this).resolve_left hne
      have hdvd : m ∣ X + C (m.coeff 1) :=
        minpoly.isIntegrallyClosed_dvd hint (by simpa using hlin)
      have := natDegree_le_of_dvd hdvd (X_add_C_ne_zero _)
      rw [natDegree_X_add_C] at this
      omega
    have hcs : (m.coeff 0 = -1 ∧ m.coeff 1 = 2) ∨ (m.coeff 0 = -1 ∧ m.coeff 1 = 1) := by omega
    rw [hlc] at hae
    rcases hcs with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1] at hae <;> push_cast at hae
    · right; right; linear_combination hae
    · right; left; linear_combination hae

end D5.S3.Quantum.AURICOmega.Subdivision.EdgeConstantSieve
