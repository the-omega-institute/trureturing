/- GID: D5/S3/Quantum/AURICOmega/Subdivision/EdgeConstantSieve
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Subdivision/EdgeConstantSieve
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: In every field the vertices of the edge subdivision at the constant 0 are exactly 0 and 1; over a commutative ring R, a vertex t with b t = a makes (a - b) lam integral over R; over an integrally closed domain R with lam integral and minimal polynomial M, a vertex t with b t = a for coprime a, b has M(-1) dividing a - b, b or a and M.reverse(2) coprime to a + b; in characteristic zero, if 2 is a vertex and every odd prime divides num + den of some rational vertex, then lam is nonzero, M(-1) divides 2 and M.reverse(2) is 1 or -1 for M over the integers, and if moreover lam is a root of a nonzero integer polynomial of degree at most 2, then lam = 1, lam^2 + lam = 1 or lam^2 + 2 lam = 1. -/

import D5.S3.Quantum.AURICOmega.Subdivision.EdgeWordPair
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Polynomial.IntegralNormalization
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
The vertices `EdgeVertex lam` of the edge subdivision are generated from the slope `1` by the
left map `t ↦ lam * t / (1 + lam * t)` and the right map `t ↦ 1 + t / lam`. This module reads the
divisibility facts of `EdgeWordPair.dvd_of_dvd_edgePair` at the minimal polynomial `M` of the
constant `lam`.

**The constant `0`.** `edgeVertex_zero_iff`: in every field, the vertices at the constant `0` are
exactly `0` and `1`.

**Integrality.** `isIntegral_sub_smul_of_edgeVertex`: over a commutative ring `R` with an algebra
map to the field, if `t` is a vertex and `b * t = a` for `a b : R`, then `(a - b) • lam` is
integral over `R`.

**Sieve.** `sieve_of_isIntegral`: over an integrally closed domain `R`, with the field a
torsion-free `R`-algebra and `lam` integral over `R` with minimal polynomial `M`, a vertex `t`
with `b * t = a` for coprime `a b : R` has `M(-1)` dividing `a - b`, `b` or `a`, and the value of
the reverse of `M` at `2` coprime to `a + b`.

**Two and the odd primes.** `minpoly_of_edgeVertex_two_of_residues`: in characteristic zero, if
`2` is a vertex and every odd prime `p` divides `q.num + q.den` for some rational vertex `q`, then
`lam ≠ 0`, `M = minpoly ℤ lam` has `M(-1) ∣ 2`, and the reverse of `M` at `2` is `1` or `-1`.

**Classification in degree at most two.** `eq_of_edgeVertex_two_of_residues`: under the same
hypotheses, if `lam` is a root of a nonzero integer polynomial of degree at most `2`, then
`lam = 1`, `lam ^ 2 + lam = 1` or `lam ^ 2 + 2 * lam = 1`.

**Proof.** At the constant `0` the left map is constantly `0` and the right map constantly `1`,
and `0` is the left step of the root. A vertex `t` has a word `l` with
`t * Q_l(lam) = P_l(lam)` (`edgeVertex_iff_exists_edgePair`), so `b * t = a` makes
`N = C a * Q_l - C b * P_l` vanish at `lam`. `N` has degree at most the length `n` of `l` and
coefficient `a - b` at `X ^ n` (`edgePair_natDegree_le_and_coeff`); when `a ≠ b` this is its
leading coefficient, and Mathlib's `isIntegral_leadingCoeff_smul` gives the integrality. When
`R` is integrally closed, `M` divides `N` (`minpoly.isIntegrallyClosed_dvd`) and
`dvd_of_dvd_edgePair` applies with the monic `M`: `M(-1)` divides `a - b`, `b` or `a`, and the
value `r` of the reverse of `M` at `2` divides `2 ^ (n + 1) * a - (a + b) * X₂` for an element
`X₂` of `R`. The reverse of `M` has constant coefficient `1`, so `r - 1` is divisible by `2`, `r`
is coprime to `2 ^ (n + 1)`, and an explicit linear combination with the coprimality of `a` and
`b` shows that `r` is coprime to `a + b`.

For the fourth theorem, the vertex `2` with `(a, b) = (2, 1)` gives the integrality of `lam`, the
constant `0` gives `lam ≠ 0`, and the sieve at `2` gives `M(-1) ∣ 2`; the sieve at the root `1`
with `(a, b) = (1, 1)` makes `r` coprime to `2`. If `r` were not `1` or `-1`, a prime `p` dividing
`r` would be odd, and the rational vertex `q` with `p ∣ q.num + q.den` contradicts the sieve at
`(a, b) = (q.num, q.den)`. For the classification, `M(-1) ∣ 2` excludes `M = 0`, so `lam` is
integral and `M` divides the given polynomial and has degree `1` or `2`. In degree one
`M = X + c` and `r = 1 + 2 * c`, so `c = -1` (`c = 0` would give `lam = 0`). In degree two
`M = X ^ 2 + b * X + c` with `c ≠ 0` (otherwise `lam = -b` and `M` would divide `X + C b`),
`r = 1 + 2 * b + 4 * c` and `M(-1) = 1 - b + c ∈ {±1, ±2}`, which leaves `(b, c) = (2, -1)` and
`(b, c) = (1, -1)`.
-/

namespace D5.S3.Quantum.AURICOmega.Subdivision.EdgeConstantSieve

open Polynomial
open D5.S3.Quantum.AURICOmega.Subdivision.EdgeSubdivision
open D5.S3.Quantum.AURICOmega.Subdivision.EdgeWordPair

/-- In every field, the vertices at the constant `0` are exactly `0` and `1`: the left map is
constantly `0` and the right map constantly `1`, and `0` is the left step of the root `1`. -/
theorem edgeVertex_zero_iff {F : Type*} [Field F] {t : F} :
    EdgeVertex (0 : F) t ↔ t = 0 ∨ t = 1 := by
  constructor
  · intro h
    induction h with
    | root => exact Or.inr rfl
    | left _ _ => left; rw [zero_mul, zero_div]
    | right _ _ => right; rw [div_zero, add_zero]
  · rintro (rfl | rfl)
    · have h := EdgeVertex.left (EdgeVertex.root (lam := (0 : F)))
      rwa [zero_mul, zero_div] at h
    · exact EdgeVertex.root

/-- Over a commutative ring `R` with an algebra map to a field, if `t` is a vertex for the
constant `lam` and `b * t = a` for `a b : R`, then `(a - b) • lam` is integral over `R`. -/
theorem isIntegral_sub_smul_of_edgeVertex {R F : Type*} [CommRing R] [Field F] [Algebra R F]
    {lam t : F} (ht : EdgeVertex lam t) {a b : R}
    (hab : algebraMap R F b * t = algebraMap R F a) :
    IsIntegral R ((a - b) • lam) := by
  obtain ⟨l, -, hl⟩ := (edgeVertex_iff_exists_edgePair R).mp ht
  obtain ⟨⟨hPd, hPc⟩, hQd, hQc⟩ := edgePair_natDegree_le_and_coeff (R := R) l
  set N : R[X] := C a * (edgePair (R := R) l).2 - C b * (edgePair (R := R) l).1
  have hN : aeval lam N = 0 := by
    simp only [N, map_sub, map_mul, aeval_C]
    rw [← hl, ← hab]; ring
  have hNd : N.natDegree ≤ l.length :=
    (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans hQd)
      ((natDegree_C_mul_le _ _).trans hPd))
  have hNc : N.coeff l.length = a - b := by simp [N, hPc, hQc]
  by_cases hc : a - b = 0
  · rw [hc, zero_smul]; exact isIntegral_zero
  · have hdeg : N.natDegree = l.length :=
      le_antisymm hNd (le_natDegree_of_ne_zero (by rw [hNc]; exact hc))
    have h := isIntegral_leadingCoeff_smul N lam hN
    rwa [leadingCoeff, hdeg, hNc] at h

/-- Let `R` be an integrally closed domain, the field a torsion-free `R`-algebra, and `lam`
integral over `R` with minimal polynomial `M`. If `t` is a vertex and `b * t = a` for coprime
`a b : R`, then `M(-1)` divides `a - b`, `b` or `a`, and the reverse of `M` at `2` is coprime to
`a + b`. -/
theorem sieve_of_isIntegral {R F : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Field F] [Algebra R F] [Module.IsTorsionFree R F] {lam t : F} (hint : IsIntegral R lam)
    (ht : EdgeVertex lam t) {a b : R} (hab : algebraMap R F b * t = algebraMap R F a)
    (hcop : IsCoprime a b) :
    ((minpoly R lam).eval (-1) ∣ a - b ∨ (minpoly R lam).eval (-1) ∣ b ∨
        (minpoly R lam).eval (-1) ∣ a) ∧
      IsCoprime ((minpoly R lam).reverse.eval 2) (a + b) := by
  obtain ⟨l, -, hl⟩ := (edgeVertex_iff_exists_edgePair R).mp ht
  set N : R[X] := C a * (edgePair (R := R) l).2 - C b * (edgePair (R := R) l).1
  have hN : aeval lam N = 0 := by
    simp only [N, map_sub, map_mul, aeval_C]
    rw [← hl, ← hab]; ring
  obtain ⟨h1, h2⟩ := dvd_of_dvd_edgePair (minpoly.isIntegrallyClosed_dvd hint hN)
  have hmon := minpoly.monic hint
  refine ⟨h1.imp (fun h => h.2.2) (Or.imp (fun h => h.2.2) (fun h => h.2.2)), ?_⟩
  obtain ⟨-, -, k, hk⟩ := h2 (by rw [hmon.leadingCoeff]; exact one_mem _)
  set r := (minpoly R lam).reverse.eval 2
  set X2 := ((edgePair (R := R) l).1.reflect l.length).eval 2
  -- the reverse of `M` has constant coefficient `1`, so `r - 1` is divisible by `2`
  obtain ⟨s, hs⟩ : (2 : R) ∣ r - 1 := by
    have h := eval_dvd (x := (2 : R)) (X_dvd_sub_C (p := (minpoly R lam).reverse))
    rw [coeff_zero_reverse, hmon.leadingCoeff] at h
    simpa [r] using h
  obtain ⟨u, v, huv⟩ := (show IsCoprime r 2 from ⟨1, -s, by linear_combination hs⟩).pow_right
    (n := l.length + 1)
  obtain ⟨x, y, hxy⟩ := hcop
  refine ⟨(x - y) * (a * u + v * k), x * v * X2 + y * (1 - v * X2), ?_⟩
  linear_combination (x - y) * a * huv - (x - y) * v * hk + hxy

/-- In a field of characteristic zero, if `2` is a vertex and every odd prime `p` divides
`q.num + q.den` for some rational vertex `q`, then `lam ≠ 0`, the minimal polynomial `M` of
`lam` over `ℤ` has `M(-1)` dividing `2`, and the reverse of `M` at `2` is `1` or `-1`. -/
theorem minpoly_of_edgeVertex_two_of_residues {F : Type*} [Field F] [CharZero F] {lam : F}
    (h2 : EdgeVertex lam 2)
    (hres : ∀ p : ℕ, p.Prime → p ≠ 2 →
      ∃ q : ℚ, EdgeVertex lam (q : F) ∧ (p : ℤ) ∣ q.num + q.den) :
    lam ≠ 0 ∧ (minpoly ℤ lam).eval (-1) ∣ 2 ∧
      ((minpoly ℤ lam).reverse.eval 2 = 1 ∨ (minpoly ℤ lam).reverse.eval 2 = -1) := by
  have hne : lam ≠ 0 := by
    rintro rfl
    rcases edgeVertex_zero_iff.mp h2 with h | h <;> norm_num at h
  have hab2 : algebraMap ℤ F 1 * 2 = algebraMap ℤ F 2 := by simp
  have hint : IsIntegral ℤ lam := by
    simpa using isIntegral_sub_smul_of_edgeVertex h2 hab2
  obtain ⟨he, -⟩ := sieve_of_isIntegral hint h2 hab2 isCoprime_one_right
  have hr2 : IsCoprime ((minpoly ℤ lam).reverse.eval 2) 2 := by
    simpa using (sieve_of_isIntegral hint EdgeVertex.root (a := (1 : ℤ)) (b := 1) (by simp)
      isCoprime_one_left).2
  refine ⟨hne, ?_, ?_⟩
  · rcases he with h | h | h
    · exact h.trans (by norm_num)
    · exact h.trans (by norm_num)
    · exact h
  · set r := (minpoly ℤ lam).reverse.eval 2
    by_contra hr
    obtain ⟨p, hpp, hpd⟩ := Nat.exists_prime_and_dvd (n := r.natAbs) (by omega)
    have hpr : (p : ℤ) ∣ r := Int.ofNat_dvd_left.mpr hpd
    have hp1 := hpp.one_lt
    have hp2 : p ≠ 2 := by
      rintro rfl
      have hu := Int.isUnit_iff.mp (hr2.isUnit_of_dvd' hpr dvd_rfl)
      omega
    obtain ⟨q, hq, hpq⟩ := hres p hpp hp2
    have hden : (q.den : F) ≠ 0 := by exact_mod_cast q.den_nz
    have hcop := (sieve_of_isIntegral hint hq (a := q.num) (b := (q.den : ℤ))
      (by simp only [algebraMap_int_eq, eq_intCast, Int.cast_natCast]
          rw [Rat.cast_def]; exact mul_div_cancel₀ _ hden)
      (Int.isCoprime_iff_gcd_eq_one.mpr q.reduced)).2
    have hu := Int.isUnit_iff.mp (hcop.isUnit_of_dvd' hpr hpq)
    omega

/-- In a field of characteristic zero, let `lam` be a root of a nonzero integer polynomial of
degree at most `2`. If `2` is a vertex and every odd prime `p` divides `q.num + q.den` for some
rational vertex `q`, then `lam = 1`, `lam ^ 2 + lam = 1` or `lam ^ 2 + 2 * lam = 1`. -/
theorem eq_of_edgeVertex_two_of_residues {F : Type*} [Field F] [CharZero F] {lam : F}
    {M : ℤ[X]} (hM : M ≠ 0) (hdeg : M.natDegree ≤ 2) (hroot : aeval lam M = 0)
    (h2 : EdgeVertex lam 2)
    (hres : ∀ p : ℕ, p.Prime → p ≠ 2 →
      ∃ q : ℚ, EdgeVertex lam (q : F) ∧ (p : ℤ) ∣ q.num + q.den) :
    lam = 1 ∨ lam ^ 2 + lam = 1 ∨ lam ^ 2 + 2 * lam = 1 := by
  obtain ⟨hne, he, hr1⟩ := minpoly_of_edgeVertex_two_of_residues h2 hres
  set m := minpoly ℤ lam with hm
  -- `M(-1) ∣ 2` excludes the minimal polynomial `0` of an element that is not integral
  have hint : IsIntegral ℤ lam := by
    by_contra h
    rw [hm, minpoly.eq_zero h, eval_zero, zero_dvd_iff] at he
    norm_num at he
  have hmon : m.Monic := minpoly.monic hint
  have hd2 : m.natDegree ≤ 2 :=
    (natDegree_le_of_dvd (minpoly.isIntegrallyClosed_dvd hint hroot) hM).trans hdeg
  have hd1 : 0 < m.natDegree := minpoly.natDegree_pos hint
  have hlc : m.coeff m.natDegree = 1 := hmon.coeff_natDegree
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
