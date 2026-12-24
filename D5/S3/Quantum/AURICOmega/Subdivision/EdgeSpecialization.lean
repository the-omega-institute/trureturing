/- GID: D5/S3/Quantum/AURICOmega/Subdivision/EdgeSpecialization
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Subdivision/EdgeSpecialization
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: For constants lam0 and lam in two fields with algebra maps from a commutative semiring A, lam = 0 only if lam0 = 0, and any two polynomials over A with equal values at lam0 having equal values at lam, a vertex G(lam0) / H(lam0) of the edge subdivision with constant lam0 gives the vertex G(lam) / H(lam) with constant lam whenever G(lam) != 0 or H(lam) != 0; in a field of characteristic p > 0, at a root lam of X^2 + X - 1, the vertices are exactly the elements a + b lam with integers a and b. -/

import D5.S3.Quantum.AURICOmega.Subdivision.EdgeGolden
import D5.S3.Quantum.AURICOmega.Subdivision.EdgeWordPair
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.Nat.Prime.Int
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.ComputeDegree

/-!
The vertices `EdgeVertex lam` of the edge subdivision are generated from the slope `1` by the
left map `t ↦ lam * t / (1 + lam * t)` and the right map `t ↦ 1 + t / lam`.

**Specialization.** `edgeVertex_of_specialization`: let `A` be a commutative semiring with
algebra maps to two fields, `lam₀` and `lam` elements of these fields with `lam = 0` only if
`lam₀ = 0`, and suppose any two polynomials over `A` with equal values at `lam₀` have equal values
at `lam`. Then for polynomials `G`, `H` over `A` with `G(lam) ≠ 0` or `H(lam) ≠ 0`, if
`G(lam₀) / H(lam₀)` is a vertex with constant `lam₀`, then `G(lam) / H(lam)` is a vertex with
constant `lam`. At `lam = 0` both constants are `0`, the vertices are `0` and `1` on both sides,
and the hypothesis carries the value across. Otherwise the frozen
`EdgeWordPair.edgeVertex_iff_exists_edgePair` writes the vertex at `lam₀` as
`t * Q_l(lam₀) = P_l(lam₀)` with `Q_l(lam₀) ≠ 0` for a word `l`, and at a nonzero constant `P_l`
and `Q_l` never vanish together (induction on the word). If `H(lam₀) = 0`, then `P_l(lam₀) = 0`,
so `P_l(lam) = 0`, `Q_l(lam) ≠ 0`, and the slope `0` is a vertex at `lam`. If `H(lam₀) ≠ 0`, the
polynomials `G * Q_l` and `H * P_l` have equal values at `lam₀`, hence at `lam`; for
`H(lam) ≠ 0` this forces `Q_l(lam) ≠ 0` and the same frozen theorem applies at `lam`, and for
`H(lam) = 0` it forces `Q_l(lam) = 0`, so the word `true :: l.map not`, with values
`(0, P_l(lam))`, makes the slope `0` a vertex. No subtraction is used.

**The golden constant in positive characteristic.** `edgeVertex_golden_iff_of_charP`: in a field
of characteristic `p ≠ 0`, at a root `lam` of `X ^ 2 + X - 1`, a slope is a vertex exactly when it
is `a + b * lam` with integers `a` and `b`. Every vertex has this form by induction: the set of
such elements contains `1`, is closed under products, and contains the inverse of each of its
elements. For `D = u + v * lam` the product `D * (u - v - v * lam)` is the integer
`n = u ^ 2 - u * v - v ^ 2`; the inverse of a nonzero integer is an integer, by a Bezout relation
with the prime `p`; if `n = 0` in the field then `D = 0` or `D = 2 * u - v`. Conversely, `a` is
lifted to `m = a + p * (|a| + |b| + 1)`, which equals `a` in the field and makes
`m + b * lam₀` positive at the real root `lam₀ = -goldenConj = (sqrt 5 - 1) / 2`. The frozen
`EdgeGolden.edgeVertex_golden` makes `m + b * lam₀` a vertex with constant `lam₀`, and the
specialization theorem with `A = ℤ`, `G = m + b * X`, `H = 1` carries it to `lam`: two integer
polynomials with equal values at `lam₀` have a difference whose remainder modulo `X ^ 2 + X - 1`
is `c + d * X` with `c + d * lam₀ = 0`, so `c = d = 0` because `lam₀` is irrational, and their
values at `lam` are equal.
-/

namespace D5.S3.Quantum.AURICOmega.Subdivision.EdgeSpecialization

open Polynomial
open D5.S3.Quantum.AURICOmega.Subdivision.EdgeSubdivision
open D5.S3.Quantum.AURICOmega.Subdivision.EdgeWordPair
open D5.S3.Quantum.AURICOmega.Subdivision.EdgeGolden

/-- At a nonzero constant the two polynomials of a word do not vanish together. -/
private theorem edgePair_aeval_ne {A F : Type*} [CommSemiring A] [Field F] [Algebra A F]
    {lam : F} (hlam : lam ≠ 0) (l : List Bool) :
    ¬ (aeval lam (edgePair (R := A) l).1 = 0 ∧ aeval lam (edgePair (R := A) l).2 = 0) := by
  induction l with
  | nil => simp [edgePair]
  | cons c l ih =>
    rintro ⟨h1, h2⟩
    cases c with
    | true =>
      simp only [edgePair, map_mul, aeval_X, map_add] at h1 h2
      have hP : aeval lam (edgePair (R := A) l).1 = 0 := by
        rcases mul_eq_zero.mp h1 with h | h
        · exact absurd h hlam
        · exact h
      exact ih ⟨hP, by simpa [hP] using h2⟩
    | false =>
      simp only [edgePair, map_mul, aeval_X, map_add] at h1 h2
      have hQ : aeval lam (edgePair (R := A) l).2 = 0 := by
        rcases mul_eq_zero.mp h2 with h | h
        · exact absurd h hlam
        · exact h
      exact ih ⟨by simpa [hQ] using h1, hQ⟩

/-- At a nonzero constant, if `Q_l(lam) = 0` for a word `l`, then `0` is a vertex: the word
`true :: l.map not` has the pair `(X * Q_l, P_l + X * Q_l)`, whose values are `0` and
`P_l(lam) ≠ 0`. -/
private theorem edgeVertex_zero_of_aeval_snd {A F : Type*} [CommSemiring A] [Field F]
    [Algebra A F] {lam : F} (hlam : lam ≠ 0) (l : List Bool)
    (hQ : aeval lam (edgePair (R := A) l).2 = 0) : EdgeVertex lam 0 := by
  have hP : aeval lam (edgePair (R := A) l).1 ≠ 0 := fun hP => edgePair_aeval_ne hlam l ⟨hP, hQ⟩
  refine (edgeVertex_iff_exists_edgePair A).mpr ⟨true :: l.map not, ?_, ?_⟩
  · simp only [edgePair, edgePair_map_not, Prod.fst_swap, Prod.snd_swap, map_add, map_mul,
      aeval_X, hQ, mul_zero, add_zero]
    exact hP
  · simp only [edgePair, edgePair_map_not, Prod.fst_swap, Prod.snd_swap, map_add, map_mul,
      aeval_X, hQ, mul_zero, zero_mul]

/-- At the constant `0` every vertex is `0` or `1`: the left map gives `0` and the right map
gives `1`. -/
private theorem eq_zero_or_one_of_edgeVertex_zero {F : Type*} [Field F] {t : F}
    (ht : EdgeVertex (0 : F) t) : t = 0 ∨ t = 1 := by
  induction ht with
  | root => exact Or.inr rfl
  | left _ _ => left; simp
  | right _ _ => right; simp

/-- Specialization: let `lam = 0` only if `lam₀ = 0`, and let any two polynomials over `A` with
equal values at `lam₀` have equal values at `lam`. If `G(lam₀) / H(lam₀)` is a vertex with
constant `lam₀` and `G(lam) ≠ 0` or `H(lam) ≠ 0`, then `G(lam) / H(lam)` is a vertex with
constant `lam`. -/
theorem edgeVertex_of_specialization {A F₀ F : Type*} [CommSemiring A] [Field F₀] [Field F]
    [Algebra A F₀] [Algebra A F] {lam₀ : F₀} {lam : F} (hlam : lam = 0 → lam₀ = 0)
    (hker : ∀ N₁ N₂ : A[X], aeval lam₀ N₁ = aeval lam₀ N₂ → aeval lam N₁ = aeval lam N₂)
    {G H : A[X]} (hGH : aeval lam G ≠ 0 ∨ aeval lam H ≠ 0)
    (hv : EdgeVertex lam₀ (aeval lam₀ G / aeval lam₀ H)) :
    EdgeVertex lam (aeval lam G / aeval lam H) := by
  have hk0 : ∀ N : A[X], aeval lam₀ N = 0 → aeval lam N = 0 := fun N h => by
    simpa using hker N 0 (by simpa using h)
  by_cases hl0 : lam = 0
  · -- both constants are `0`, where the vertices are `0` and `1`
    subst hl0
    obtain rfl := hlam rfl
    have h0 : EdgeVertex (0 : F) 0 := by
      simpa using EdgeVertex.left (EdgeVertex.root (lam := (0 : F)))
    rcases eq_zero_or_one_of_edgeVertex_zero hv with h | h
    · rcases div_eq_zero_iff.mp h with h | h
      · rw [hk0 G h, zero_div]
        exact h0
      · rw [hk0 H h, div_zero]
        exact h0
    · have hH₀ : aeval (0 : F₀) H ≠ 0 := by
        intro h'
        rw [h', div_zero] at h
        exact zero_ne_one h
      rw [hker G H ((div_eq_one_iff_eq hH₀).mp h)]
      by_cases hH : aeval (0 : F) H = 0
      · rw [hH, div_zero]
        exact h0
      · rw [div_self hH]
        exact EdgeVertex.root
  obtain ⟨l, -, hl⟩ := (edgeVertex_iff_exists_edgePair A).mp hv
  by_cases hH₀ : aeval lam₀ H = 0
  · -- `H` vanishes at both constants, the slope is `0` at both, and `P_l(lam₀) = 0`
    rw [hH₀, div_zero, zero_mul] at hl
    have hP := hk0 _ hl.symm
    have hQ : aeval lam (edgePair (R := A) l).2 ≠ 0 := fun hQ => edgePair_aeval_ne hl0 l ⟨hP, hQ⟩
    rw [hk0 H hH₀, div_zero]
    exact (edgeVertex_iff_exists_edgePair A).mpr ⟨l, hQ, by rw [hP, zero_mul]⟩
  -- `G * Q_l` and `H * P_l` agree at `lam₀`, hence at `lam`
  have hE := hker (G * (edgePair (R := A) l).2) (H * (edgePair (R := A) l).1) (by
    simp only [map_mul]
    rw [← hl]
    field_simp)
  simp only [map_mul] at hE
  by_cases hH : aeval lam H = 0
  · -- the slope at `lam` is `0`, and `G(lam) ≠ 0` forces `Q_l(lam) = 0`
    have hG : aeval lam G ≠ 0 := hGH.resolve_right (not_not.mpr hH)
    rw [hH, zero_mul] at hE
    rw [hH, div_zero]
    exact edgeVertex_zero_of_aeval_snd (A := A) hl0 l ((mul_eq_zero.mp hE).resolve_left hG)
  · have hQ : aeval lam (edgePair (R := A) l).2 ≠ 0 := by
      intro hQ
      rw [hQ, mul_zero] at hE
      rcases mul_eq_zero.mp hE.symm with h | h
      · exact hH h
      · exact edgePair_aeval_ne hl0 l ⟨h, hQ⟩
    refine (edgeVertex_iff_exists_edgePair A).mpr ⟨l, hQ, ?_⟩
    field_simp
    exact hE

/-- The real number `-goldenConj = (sqrt 5 - 1) / 2` is a root of `X ^ 2 + X - 1`. -/
private theorem real_root : (-Real.goldenConj) ^ 2 + -Real.goldenConj = 1 := by
  linear_combination Real.goldenConj_sq

/-- Two integer polynomials with equal values at `-goldenConj` have equal values at every root
`lam` of `X ^ 2 + X - 1` in every field: the remainder of their difference modulo
`X ^ 2 + X - 1` is `c + d * X` with `c + d * (-goldenConj) = 0`, so `d = 0` by irrationality and
then `c = 0`. -/
private theorem golden_ker {F : Type*} [Field F] {lam : F} (h : lam ^ 2 + lam = 1) (N₁ N₂ : ℤ[X])
    (hN : aeval (-Real.goldenConj) N₁ = aeval (-Real.goldenConj) N₂) :
    aeval lam N₁ = aeval lam N₂ := by
  rw [← sub_eq_zero, ← map_sub] at hN ⊢
  generalize N₁ - N₂ = N at hN ⊢
  set M : ℤ[X] := X ^ 2 + X - 1 with hMdef
  have hMm : M.Monic := by rw [hMdef]; monicity!
  have hM2 : M.natDegree = 2 := by rw [hMdef]; compute_degree!
  have hM1 : M ≠ 1 := fun h1 => by rw [h1, natDegree_one] at hM2; exact absurd hM2 (by norm_num)
  have hdeg : (N %ₘ M).natDegree ≤ 1 := by
    have := natDegree_modByMonic_lt N hMm hM1
    omega
  have hr := eq_X_add_C_of_natDegree_le_one hdeg
  have hM₀ : aeval (-Real.goldenConj) M = 0 := by
    simp only [hMdef, map_sub, map_add, map_pow, aeval_X, map_one]
    linear_combination real_root
  have hMl : aeval lam M = 0 := by
    simp only [hMdef, map_sub, map_add, map_pow, aeval_X, map_one]
    linear_combination h
  have h0 : aeval (-Real.goldenConj) (N %ₘ M) = 0 := by
    rw [aeval_modByMonic_eq_self_of_root hM₀, hN]
  rw [hr] at h0
  simp only [map_add, map_mul, aeval_X, map_intCast, eq_intCast] at h0
  have hd : (N %ₘ M).coeff 1 = 0 := by
    by_contra hd
    exact ((Real.goldenConj_irrational.neg.intCast_mul hd).add_intCast _).ne_zero h0
  rw [hd, Int.cast_zero, zero_mul, zero_add, Int.cast_eq_zero] at h0
  rw [← aeval_modByMonic_eq_self_of_root hMl, hr, hd, h0]
  simp

section CharP

variable {F : Type*} [Field F] {p : ℕ} [CharP F p] {lam : F}

/-- In characteristic `p ≠ 0` the inverse of an integer is an integer: `p` is prime, and an
integer not divisible by `p` has an inverse modulo `p` by a Bezout relation. -/
private theorem exists_intCast_inv (hp : p ≠ 0) (z : ℤ) : ∃ m : ℤ, (z : F)⁻¹ = m := by
  by_cases hz : (z : F) = 0
  · exact ⟨0, by rw [hz, inv_zero, Int.cast_zero]⟩
  have hpp : Prime (p : ℤ) :=
    Nat.prime_iff_prime_int.mp ((CharP.char_is_prime_or_zero F p).resolve_right hp)
  have hnd : ¬ (p : ℤ) ∣ z := fun hd => hz ((CharP.intCast_eq_zero_iff F p z).mpr hd)
  obtain ⟨x, y, hxy⟩ := hpp.irreducible.coprime_iff_not_dvd.mpr hnd
  refine ⟨y, inv_eq_of_mul_eq_one_left ?_⟩
  have e := congrArg (Int.cast : ℤ → F) hxy
  push_cast at e
  rwa [CharP.cast_eq_zero F p, mul_zero, zero_add] at e

/-- At a root of `X ^ 2 + X - 1`, a product of two elements `a + b * lam` with integer
coordinates has integer coordinates. -/
private theorem mul_mem (h : lam ^ 2 + lam = 1) {x y : F} (hx : ∃ a b : ℤ, x = a + b * lam)
    (hy : ∃ a b : ℤ, y = a + b * lam) : ∃ a b : ℤ, x * y = a + b * lam := by
  obtain ⟨a, b, rfl⟩ := hx
  obtain ⟨c, d, rfl⟩ := hy
  exact ⟨a * c + b * d, a * d + b * c - b * d, by push_cast; linear_combination (b : F) * d * h⟩

/-- In characteristic `p ≠ 0`, at a root of `X ^ 2 + X - 1`, the inverse of an element
`u + v * lam` with integer coordinates has integer coordinates. Its product with
`u - v - v * lam` is the integer `u ^ 2 - u * v - v ^ 2`; when that integer vanishes in the field,
the element is `0` or the integer `2 * u - v`. -/
private theorem inv_mem (hp : p ≠ 0) (h : lam ^ 2 + lam = 1) {x : F}
    (hx : ∃ a b : ℤ, x = a + b * lam) : ∃ a b : ℤ, x⁻¹ = a + b * lam := by
  obtain ⟨u, v, rfl⟩ := hx
  have key : ((u : F) + v * lam) * (((u - v : ℤ) : F) + ((-v : ℤ) : F) * lam) =
      ((u ^ 2 - u * v - v ^ 2 : ℤ) : F) := by
    push_cast
    linear_combination (-(v : F) ^ 2) * h
  by_cases hn : ((u ^ 2 - u * v - v ^ 2 : ℤ) : F) = 0
  · rw [hn] at key
    rcases mul_eq_zero.mp key with h0 | h0
    · exact ⟨0, 0, by rw [h0, inv_zero]; simp⟩
    · obtain ⟨m, hm⟩ := exists_intCast_inv (F := F) hp (2 * u - v)
      have e : (u : F) + v * lam = ((2 * u - v : ℤ) : F) := by
        push_cast at h0 ⊢
        linear_combination -h0
      exact ⟨m, 0, by rw [e, hm]; simp⟩
  · obtain ⟨m, hm⟩ := exists_intCast_inv (F := F) hp (u ^ 2 - u * v - v ^ 2)
    refine ⟨(u - v) * m, -v * m, inv_eq_of_mul_eq_one_right ?_⟩
    calc ((u : F) + v * lam) * ((((u - v) * m : ℤ) : F) + ((-v * m : ℤ) : F) * lam)
        = ((u : F) + v * lam) * (((u - v : ℤ) : F) + ((-v : ℤ) : F) * lam) * m := by
          push_cast; ring
      _ = 1 := by rw [key, ← hm, mul_inv_cancel₀ hn]

/-- In characteristic `p ≠ 0`, every vertex at a root of `X ^ 2 + X - 1` is `a + b * lam` with
integers `a` and `b`, by induction on vertices. -/
private theorem exists_int_of_edgeVertex (hp : p ≠ 0) (h : lam ^ 2 + lam = 1) {t : F}
    (ht : EdgeVertex lam t) : ∃ a b : ℤ, t = a + b * lam := by
  induction ht with
  | root => exact ⟨1, 0, by simp⟩
  | @left s _ ih =>
    obtain ⟨a, b, rfl⟩ := ih
    have e1 : lam * ((a : F) + b * lam) = ((b : ℤ) : F) + ((a - b : ℤ) : F) * lam := by
      push_cast
      linear_combination (b : F) * h
    have e2 : 1 + lam * ((a : F) + b * lam) = ((1 + b : ℤ) : F) + ((a - b : ℤ) : F) * lam := by
      rw [e1]
      push_cast
      ring
    rw [div_eq_mul_inv, e2, e1]
    exact mul_mem h ⟨_, _, rfl⟩ (inv_mem hp h ⟨_, _, rfl⟩)
  | @right s _ ih =>
    obtain ⟨a, b, rfl⟩ := ih
    have hl : lam⁻¹ = 1 + lam := inv_eq_of_mul_eq_one_right (by linear_combination h)
    refine ⟨1 + a + b, a, ?_⟩
    rw [div_eq_mul_inv, hl]
    push_cast
    linear_combination (b : F) * h

/-- In characteristic `p ≠ 0`, every `a + b * lam` with integers `a`, `b` is a vertex at a root
of `X ^ 2 + X - 1`: the integer `m = a + p * (|a| + |b| + 1)` equals `a` in the field and makes
`m + b * (-goldenConj)` positive, the frozen classification `edgeVertex_golden` over the reals
makes it a vertex with constant `-goldenConj`, and the specialization theorem carries it to
`lam`. -/
private theorem edgeVertex_int (hp : p ≠ 0) (h : lam ^ 2 + lam = 1) (a b : ℤ) :
    EdgeVertex lam ((a : F) + b * lam) := by
  have hlam : lam ≠ 0 := by
    rintro rfl
    norm_num at h
  have hpos : (0 : ℝ) < -Real.goldenConj := neg_pos.mpr Real.goldenConj_neg
  have hlt : -Real.goldenConj < 1 := by linarith [Real.neg_one_lt_goldenConj]
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp
  set m : ℤ := a + p * (|a| + |b| + 1) with hm
  have hmpos : (0 : ℝ) < (m : ℝ) + b * -Real.goldenConj := by
    have ha := neg_abs_le (a : ℝ)
    have hb1 := neg_abs_le (b : ℝ)
    have hb0 := abs_nonneg (b : ℝ)
    have hk : (0 : ℝ) ≤ |(a : ℝ)| + |(b : ℝ)| + 1 := by positivity
    have e1 := mul_nonneg (sub_nonneg.mpr hp1) hk
    have e2 := mul_nonneg hpos.le (by linarith : (0 : ℝ) ≤ b + |(b : ℝ)|)
    have e3 := mul_nonneg (sub_nonneg.mpr hlt.le) hb0
    rw [hm]
    push_cast
    nlinarith
  have hv := ((edgeVertex_golden (F := ℝ) (R := ℝ) real_root real_root hpos).2
    (m : ℚ) (b : ℚ)).2 (by push_cast; exact hmpos)
  have hv' : EdgeVertex (-Real.goldenConj)
      (aeval (-Real.goldenConj) (C m + C b * X) / aeval (-Real.goldenConj) (1 : ℤ[X])) := by
    convert hv using 1
    simp
  have key := edgeVertex_of_specialization (fun h0 => absurd h0 hlam) (golden_ker h)
    (Or.inr (by simp)) hv'
  convert key using 1
  simp [hm]

end CharP

/-- In a field of characteristic `p ≠ 0`, at a root `lam` of `X ^ 2 + X - 1`, a slope is a vertex
of the edge subdivision exactly when it is `a + b * lam` with integers `a` and `b`. -/
theorem edgeVertex_golden_iff_of_charP {F : Type*} [Field F] {p : ℕ} [CharP F p] (hp : p ≠ 0)
    {lam : F} (h : lam ^ 2 + lam = 1) (t : F) :
    EdgeVertex lam t ↔ ∃ a b : ℤ, t = a + b * lam := by
  refine ⟨exists_int_of_edgeVertex hp h, ?_⟩
  rintro ⟨a, b, rfl⟩
  exact edgeVertex_int hp h a b

end D5.S3.Quantum.AURICOmega.Subdivision.EdgeSpecialization
