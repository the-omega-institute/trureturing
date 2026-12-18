/- GID: D5/S3/Quantum/AURICOmega/Subdivision/MirrorRealPlaces
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/Subdivision/MirrorRealPlaces
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: If lam is an algebraic integer of degree n whose real conjugates, lam included, are all less than 1 and whose numbers r1 of real embeddings and r2 = (n - r1)/2 of pairs of non-real conjugates satisfy c^r2 <= 4^r1 with c = 3011/96 + 581 sqrt(249)/288, about 63.198, in particular whenever r1 >= 3 r2, the rational starts reaching 1 or 2 on the mirror line are exactly those of the trivial list; the proof bounds the norm of the algebraic integer x = g^2 (1 - g^2), g the generator of Q(lam): each real place contributes at most 1/4, so some complex place contributes N^2 W >= c with N = |y|^2 and W = (N + 1)^2 - 4 (Re y)^2, and then y lies in the region of the right half-plane criterion or of the left half-plane criterion in radius form; c is the maximum of N^2 (4 - N)(3N - 2) and the supremum of N^2 W over the non-real y covered by neither criterion. -/

import D5.S3.Quantum.AURICOmega.Subdivision.MirrorConeCriterion
import D5.S3.Quantum.AURICOmega.Subdivision.MirrorCubicIntegers
import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
The mirror-line reading `mirrorStep lam` of `MirrorLineAddress` has the trivial list: the rational
starts reaching `1` or `2` are `q = 1` and the solutions of `4 * (-2) ^ k * (q - 1) = q + 2`. The
frozen criteria give the trivial list for one conjugate `y = σ lam` in a region: `lam ≤ 0` or a
real `y < -1` (`mirrorStep_hits_iff`), a non-real `y` with `Re y > 0` and `3/2 ≤ |y|² - Re y`
(`mirrorStep_hits_iff_of_right` of `MirrorConeCriterion`), and `Re y ≤ 0` with
`1 + 2 |y| < 2 |y|³` (`mirrorStep_hits_iff_of_left` of `MirrorCubicIntegers`).

`mirrorStep_hits_iff_of_real_count` states the trivial list for algebraic integers `lam` of
degree `n` whose real conjugates are all below `1` and whose number `r₁` of real embeddings
satisfies `c ^ (n - r₁) ≤ 16 ^ r₁` with `c = 3011/96 + 581 √249 / 288`. With `r₂` the number of
pairs of non-real conjugates, `n - r₁ = 2 r₂`, so the condition reads `c ^ r₂ ≤ 4 ^ r₁`; it holds
when `3 r₂ ≤ r₁` because `1 ≤ c < 64`. With `g` the generator of `ℚ⟮lam⟯` and `0 < lam`, either a
real conjugate lies below `-1` or every real conjugate lies in `(-1, 1)`. In the second case
`x = g² (1 - g²)` is a non-zero algebraic integer, so the product of its absolute values over the
archimedean places is at least `1`. A real place contributes at most `1/4`, a complex place with
`y = σ g` contributes `N² W` with `N = |y|²` and `W = (N + 1)² - 4 (Re y)²`. Counting gives a
complex place with `N² W ≥ c`, where `c` is the maximum of `N² (4 - N) (3 N - 2)`, and the core
inequality puts such a `y` in the region of the right or of the left half-plane criterion.
-/

namespace D5.S3.Quantum.AURICOmega.Subdivision.MirrorRealPlaces

open IntermediateField NumberField NumberField.InfinitePlace
open D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
open D5.S3.Quantum.AURICOmega.Subdivision.MirrorConeCriterion

/-- `N ^ 2 (4 - N) (3 N - 2) ≤ 3011/96 + 581 √249 / 288` for every real `N`: with `s = √249`,
`N* = (21 + s) / 12` and `N' = (7 - s) / 12`, the difference is
`(N - N*) ^ 2 (3 (N - N') ^ 2 + 17/8 + 7 s / 24 - 3 N' ^ 2)`. -/
private theorem poly_le_const (N : ℝ) :
    N ^ 2 * ((4 - N) * (3 * N - 2)) ≤ 3011 / 96 + 581 * √249 / 288 := by
  have hs : √249 ^ 2 = 249 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ √249 := Real.sqrt_nonneg _
  have hlo : (15.77 : ℝ) ≤ √249 := by
    rw [show (15.77 : ℝ) = √(15.77 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hhi : √249 ≤ 15.78 := by
    rw [show (15.78 : ℝ) = √(15.78 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  set s := √249
  set M := (21 + s) / 12
  have key : 3011 / 96 + 581 * s / 288 - N ^ 2 * ((4 - N) * (3 * N - 2))
      = (N - M) ^ 2 * (3 * (N - (7 - s) / 12) ^ 2
          + (17 / 8 + 7 * s / 24 - 3 * ((7 - s) / 12) ^ 2)) := by
    simp only [M]
    linear_combination (-(115 : ℝ) / 1152 - 7 * N / 96 + N ^ 2 / 16 - 7 * s / 3456
      - s * N / 288) * hs
  have hq : 0 ≤ 17 / 8 + 7 * s / 24 - 3 * ((7 - s) / 12) ^ 2 := by nlinarith
  nlinarith [sq_nonneg (N - M), sq_nonneg (N - (7 - s) / 12),
    mul_nonneg (sq_nonneg (N - M)) (sq_nonneg (N - (7 - s) / 12)),
    mul_nonneg (sq_nonneg (N - M)) hq]

/-- Core inequality: with `N = n ^ 2` and `W = (N + 1) ^ 2 - 4 a ^ 2`,
`N ^ 2 W ≥ 3011/96 + 581 √249 / 288` puts `a + b i` (`n = ‖a + b i‖`) in the right region or in
the left region. -/
private theorem core_ineq (a n : ℝ) (hn0 : 0 ≤ n)
    (h : 3011 / 96 + 581 * √249 / 288 ≤ (n ^ 2) ^ 2 * ((n ^ 2 + 1) ^ 2 - 4 * a ^ 2)) :
    (0 < a ∧ 3 / 2 ≤ n ^ 2 - a) ∨ (a ≤ 0 ∧ 1 + 2 * n < 2 * n ^ 3) := by
  obtain ⟨N, hN⟩ : ∃ N, N = n ^ 2 := ⟨_, rfl⟩
  rw [← hN] at h
  have hN0 : 0 ≤ N := by rw [hN]; positivity
  have hc31 : (31 : ℝ) < 3011 / 96 + 581 * √249 / 288 := by
    have := Real.sqrt_nonneg 249; linarith
  rcases le_or_gt a 0 with ha | ha
  · right
    refine ⟨ha, ?_⟩
    have h1 : 31 < (N * (N + 1)) ^ 2 := by nlinarith [sq_nonneg a, sq_nonneg N]
    have h0 : 0 ≤ N * (N + 1) := by positivity
    have h2 : 11 / 2 < N * (N + 1) := by nlinarith
    have h3 : 189 / 100 < N := by nlinarith
    have h4 : 137 / 100 < n := by nlinarith
    have e : n ^ 3 = n * N := by rw [hN]; ring
    nlinarith
  · left
    refine ⟨ha, ?_⟩
    rw [← hN]
    by_contra hc
    push Not at hc
    rcases le_or_gt N (3 / 2) with hN32 | hN32
    · have hW : (N + 1) ^ 2 - 4 * a ^ 2 ≤ (N + 1) ^ 2 := by nlinarith [sq_nonneg a]
      have h1 : N ^ 2 * ((N + 1) ^ 2 - 4 * a ^ 2) ≤ N ^ 2 * (N + 1) ^ 2 :=
        mul_le_mul_of_nonneg_left hW (sq_nonneg N)
      have h2 : N ^ 2 ≤ (3 / 2) ^ 2 := pow_le_pow_left₀ hN0 hN32 2
      have h3 : (N + 1) ^ 2 ≤ (5 / 2) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      have h4 : N ^ 2 * (N + 1) ^ 2 ≤ (3 / 2) ^ 2 * (5 / 2) ^ 2 :=
        mul_le_mul h2 h3 (sq_nonneg _) (by positivity)
      norm_num at h4
      linarith
    · have hA : 2 * N - 3 < 2 * a := by linarith
      have hA0 : 0 < 2 * N - 3 := by linarith
      have hsq : (2 * N - 3) ^ 2 < (2 * a) ^ 2 := by
        exact pow_lt_pow_left₀ hA hA0.le (by norm_num)
      have hW : (N + 1) ^ 2 - 4 * a ^ 2 < (4 - N) * (3 * N - 2) := by nlinarith
      have hN2 : 0 < N ^ 2 := by positivity
      have h1 := mul_lt_mul_of_pos_left hW hN2
      have hq := poly_le_const N
      linarith

/-- `‖y ^ 2 * (1 - y ^ 2)‖ ^ 2 = N ^ 2 * ((N + 1) ^ 2 - 4 (Re y) ^ 2)` with `N = ‖y‖ ^ 2`. -/
private theorem norm_sq_formula (y : ℂ) :
    ‖y ^ 2 * (1 - y ^ 2)‖ ^ 2 = (‖y‖ ^ 2) ^ 2 * ((‖y‖ ^ 2 + 1) ^ 2 - 4 * y.re ^ 2) := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_mul, map_pow, Complex.normSq_apply,
    Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sq,
    Complex.mul_re, Complex.mul_im]
  ring

/-- A ring hom out of `ℚ⟮lam⟯` into `ℂ` that is real on the generator is real. -/
private theorem isReal_of_im_gen {lam : ℝ} (φ : ℚ⟮lam⟯ →+* ℂ)
    (h : (φ (AdjoinSimple.gen ℚ lam)).im = 0) : ComplexEmbedding.IsReal φ := by
  rw [ComplexEmbedding.isReal_iff]
  have hA : (ComplexEmbedding.conjugate φ).toRatAlgHom = φ.toRatAlgHom := by
    apply IntermediateField.adjoin_algHom_ext
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    show (ComplexEmbedding.conjugate φ) (AdjoinSimple.gen ℚ z) = φ (AdjoinSimple.gen ℚ z)
    rw [ComplexEmbedding.conjugate_coe_eq, Complex.conj_eq_iff_im.mpr h]
  ext z
  exact congrArg (fun F => F z) hA

/-- **Real-count theorem.** If `lam` is an algebraic integer, every real conjugate of `lam`
(every image under an embedding `ℚ⟮lam⟯ →+* ℝ`, `lam` itself included) is less than `1`, and the
number `r₁` of these embeddings satisfies `c ^ (n - r₁) ≤ 16 ^ r₁` with
`c = 3011/96 + 581 √249 / 288` for the degree `n` of `lam`, the rational starts reaching `1` or `2`
under `mirrorStep lam` are exactly `q = 1` and the solutions of
`4 * (-2) ^ k * (q - 1) = q + 2`. -/
theorem mirrorStep_hits_iff_of_real_count {lam : ℝ} (hint : IsIntegral ℤ lam)
    (hcount : (3011 / 96 + 581 * √249 / 288 : ℝ) ^
        ((minpoly ℚ lam).natDegree - Nat.card (ℚ⟮lam⟯ →+* ℝ)) ≤ 16 ^ Nat.card (ℚ⟮lam⟯ →+* ℝ))
    (hreal : ∀ σ : ℚ⟮lam⟯ →+* ℝ, σ (AdjoinSimple.gen ℚ lam) < 1) (q : ℚ) :
    (∃ n : ℕ, (mirrorStep lam)^[n] (q : ℝ) = 1 ∨ (mirrorStep lam)^[n] (q : ℝ) = 2) ↔
      q = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (q - 1) = q + 2 := by
  rcases le_or_gt lam 0 with hl | hl
  · exact mirrorStep_hits_iff (Or.inl hl) q
  by_cases hneg : ∃ σ : ℚ⟮lam⟯ →+* ℝ, σ (AdjoinSimple.gen ℚ lam) < -1
  · exact mirrorStep_hits_iff (Or.inr hneg) q
  push Not at hneg
  -- the number field
  have hQ : IsIntegral ℚ lam := hint.tower_top
  have : FiniteDimensional ℚ ℚ⟮lam⟯ := IntermediateField.adjoin.finiteDimensional hQ
  have : NumberField ℚ⟮lam⟯ := ⟨⟩
  have hgen : ((AdjoinSimple.gen ℚ lam : ℚ⟮lam⟯) : ℝ) = lam := AdjoinSimple.coe_gen ℚ lam
  -- real embeddings take values in `(-1, 1)`
  have hval : ∀ σ : ℚ⟮lam⟯ →+* ℝ, -1 < σ (AdjoinSimple.gen ℚ lam) ∧
      σ (AdjoinSimple.gen ℚ lam) < 1 := by
    intro σ
    refine ⟨?_, hreal σ⟩
    rcases (hneg σ).lt_or_eq with h | h
    · exact h
    · exfalso
      have h0 : σ (AdjoinSimple.gen ℚ lam + 1) = σ 0 := by
        rw [map_add, map_one, map_zero, ← h]; ring
      have h1 := congrArg (fun z : ℚ⟮lam⟯ => (z : ℝ)) (σ.injective h0)
      simp only [IntermediateField.coe_add, IntermediateField.coe_one,
        IntermediateField.coe_zero, hgen] at h1
      linarith
  have hlam1 : lam < 1 := by
    have := hreal (IntermediateField.val ℚ⟮lam⟯).toRingHom
    simpa using this
  -- counting: `c ^ r₂ ≤ 4 ^ r₁`
  set c : ℝ := 3011 / 96 + 581 * √249 / 288 with hcdef
  have hc1 : 1 ≤ c := by have := Real.sqrt_nonneg 249; rw [hcdef]; linarith
  have hrank := card_add_two_mul_card_eq_rank ℚ⟮lam⟯
  rw [IntermediateField.adjoin.finrank hQ] at hrank
  have hc : Nat.card (ℚ⟮lam⟯ →+* ℝ) ≤ nrRealPlaces ℚ⟮lam⟯ := by
    classical
    rw [← card_real_embeddings, ← Nat.card_eq_fintype_card]
    refine Nat.card_le_card_of_injective
      (fun f => (⟨Complex.ofRealHom.comp f, by
        rw [ComplexEmbedding.isReal_iff]; ext z; simp [ComplexEmbedding.conjugate_coe_eq]⟩ :
          {φ : ℚ⟮lam⟯ →+* ℂ // ComplexEmbedding.IsReal φ})) ?_
    intro f f' h
    ext z
    have := congrArg (fun φ : {φ : ℚ⟮lam⟯ →+* ℂ // ComplexEmbedding.IsReal φ} => φ.1 z) h
    simpa using this
  have hdeg : 0 < (minpoly ℚ lam).natDegree := minpoly.natDegree_pos hQ
  have h3 : c ^ nrComplexPlaces ℚ⟮lam⟯ ≤ 4 ^ nrRealPlaces ℚ⟮lam⟯ := by
    have hsub : 2 * nrComplexPlaces ℚ⟮lam⟯ ≤
        (minpoly ℚ lam).natDegree - Nat.card (ℚ⟮lam⟯ →+* ℝ) := by omega
    have h2 : (c ^ nrComplexPlaces ℚ⟮lam⟯) ^ 2 ≤ (4 ^ nrRealPlaces ℚ⟮lam⟯ : ℝ) ^ 2 :=
      calc (c ^ nrComplexPlaces ℚ⟮lam⟯) ^ 2 = c ^ (2 * nrComplexPlaces ℚ⟮lam⟯) := by
            rw [← pow_mul, mul_comm]
        _ ≤ c ^ ((minpoly ℚ lam).natDegree - Nat.card (ℚ⟮lam⟯ →+* ℝ)) :=
            pow_le_pow_right₀ hc1 hsub
        _ ≤ 16 ^ Nat.card (ℚ⟮lam⟯ →+* ℝ) := hcount
        _ ≤ 16 ^ nrRealPlaces ℚ⟮lam⟯ := pow_le_pow_right₀ (by norm_num) hc
        _ = (4 ^ nrRealPlaces ℚ⟮lam⟯ : ℝ) ^ 2 := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h2
  -- the element `x` and its norm
  have hg : IsIntegral ℤ (AdjoinSimple.gen ℚ lam) := by
    exact (isIntegral_algHom_iff ((IntermediateField.val ℚ⟮lam⟯).restrictScalars ℤ)
      (IntermediateField.val ℚ⟮lam⟯).injective).mp (by simpa using hint)
  obtain ⟨x, hxdef⟩ : ∃ x : ℚ⟮lam⟯, x = AdjoinSimple.gen ℚ lam ^ 2 *
      (1 - AdjoinSimple.gen ℚ lam ^ 2) := ⟨_, rfl⟩
  have hxint : IsIntegral ℤ x := by
    rw [hxdef]; exact (hg.pow 2).mul (isIntegral_one.sub (hg.pow 2))
  have hx0 : x ≠ 0 := by
    intro h
    have h1 := congrArg (IntermediateField.val ℚ⟮lam⟯) h
    have hv : (IntermediateField.val ℚ⟮lam⟯) (AdjoinSimple.gen ℚ lam) = lam := hgen
    rw [hxdef, map_mul, map_pow, map_sub, map_one, map_pow, map_zero, hv] at h1
    have : 0 < lam ^ 2 * (1 - lam ^ 2) := mul_pos (by positivity) (by nlinarith)
    linarith
  have hnorm : (1 : ℝ) ≤ ((|Algebra.norm ℚ x| : ℚ) : ℝ) := by
    let a : 𝓞 ℚ⟮lam⟯ := ⟨x, hxint⟩
    have ha : a ≠ 0 := by
      intro h
      apply hx0
      have h' : ((a : 𝓞 ℚ⟮lam⟯) : ℚ⟮lam⟯) = 0 := by rw [h]; simp
      exact h'
    have h1 : (1 : ℚ) ≤ |Algebra.norm ℚ (a : ℚ⟮lam⟯)| := by
      rw [← Algebra.coe_norm_int, ← Int.cast_one, ← Int.cast_abs, Int.cast_le]
      exact Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr ha)
    have h2 : (a : ℚ⟮lam⟯) = x := rfl
    rw [h2] at h1
    exact_mod_cast h1
  rw [← prod_eq_abs_norm, prod_eq_prod_mul_prod] at hnorm
  -- real places
  have hrealw : ∀ w : {w : InfinitePlace ℚ⟮lam⟯ // IsReal w},
      0 < w.1 x ^ mult w.1 ∧ w.1 x ^ mult w.1 ≤ 1 / 4 := by
    intro w
    rw [mult_isReal, pow_one, ← norm_embedding_of_isReal w.2]
    obtain ⟨hlo, hhi⟩ := hval (embedding_of_isReal w.2)
    have e : embedding_of_isReal w.2 x =
        (embedding_of_isReal w.2 (AdjoinSimple.gen ℚ lam)) ^ 2 *
          (1 - (embedding_of_isReal w.2 (AdjoinSimple.gen ℚ lam)) ^ 2) := by
      rw [hxdef]; simp
    rw [e]
    obtain ⟨r, hr⟩ : ∃ r, r = embedding_of_isReal w.2 (AdjoinSimple.gen ℚ lam) := ⟨_, rfl⟩
    rw [← hr] at hlo hhi ⊢
    have hr2 : r ^ 2 < 1 := by nlinarith
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg r) (by linarith))]
    constructor
    · rcases eq_or_ne r 0 with h0 | h0
      · exfalso
        apply hx0
        apply (embedding_of_isReal w.2).injective
        rw [e, ← hr, h0]; simp
      · exact mul_pos (by positivity) (by linarith)
    · nlinarith [sq_nonneg (r ^ 2 - 1 / 2)]
  -- some complex place is large
  have hbig : ∃ w : {w : InfinitePlace ℚ⟮lam⟯ // IsComplex w}, c ≤ w.1 x ^ 2 := by
    classical
    by_contra hall
    push Not at hall
    have hA : ∏ w : {w : InfinitePlace ℚ⟮lam⟯ // IsReal w}, w.1 x ^ mult w.1
        ≤ (1 / 4 : ℝ) ^ nrRealPlaces ℚ⟮lam⟯ := by
      calc ∏ w : {w : InfinitePlace ℚ⟮lam⟯ // IsReal w}, w.1 x ^ mult w.1
          ≤ ∏ _w : {w : InfinitePlace ℚ⟮lam⟯ // IsReal w}, (1 / 4 : ℝ) :=
            Finset.prod_le_prod₀ (fun w _ => (hrealw w).1.le) (fun w _ => (hrealw w).2)
        _ = (1 / 4 : ℝ) ^ nrRealPlaces ℚ⟮lam⟯ := by
            rw [Finset.prod_const, Finset.card_univ]
    have hcx : ∀ w : {w : InfinitePlace ℚ⟮lam⟯ // IsComplex w},
        w.1 x ^ mult w.1 = w.1 x ^ 2 :=
      fun w => by rw [mult_isComplex]
    simp only [hcx] at hnorm
    rcases Nat.eq_zero_or_pos (nrComplexPlaces ℚ⟮lam⟯) with h0 | h0
    · have hempty : IsEmpty {w : InfinitePlace ℚ⟮lam⟯ // IsComplex w} := by
        rw [← Fintype.card_eq_zero_iff]; exact h0
      have hB1 : ∏ w : {w : InfinitePlace ℚ⟮lam⟯ // IsComplex w}, w.1 x ^ 2 = 1 :=
        Finset.prod_of_isEmpty _
      rw [hB1, mul_one] at hnorm
      have hr : 0 < nrRealPlaces ℚ⟮lam⟯ := by omega
      have : (1 / 4 : ℝ) ^ nrRealPlaces ℚ⟮lam⟯ < 1 :=
        pow_lt_one₀ (by norm_num) (by norm_num) hr.ne'
      linarith
    · have hne : (Finset.univ : Finset {w : InfinitePlace ℚ⟮lam⟯ // IsComplex w}).Nonempty := by
        rw [Finset.univ_nonempty_iff, ← Fintype.card_pos_iff]; exact h0
      have hB : ∏ w : {w : InfinitePlace ℚ⟮lam⟯ // IsComplex w}, w.1 x ^ 2
          < ∏ _w : {w : InfinitePlace ℚ⟮lam⟯ // IsComplex w}, c := by
        refine Finset.prod_lt_prod_of_nonempty₀ ?_ (fun w _ => hall w) hne
        intro w _
        exact pow_pos (pos_iff.mpr hx0) 2
      rw [Finset.prod_const, Finset.card_univ] at hB
      have hP : (1 / 4 : ℝ) ^ nrRealPlaces ℚ⟮lam⟯ * c ^ nrComplexPlaces ℚ⟮lam⟯ ≤ 1 := by
        calc (1 / 4 : ℝ) ^ nrRealPlaces ℚ⟮lam⟯ * c ^ nrComplexPlaces ℚ⟮lam⟯
            ≤ (1 / 4 : ℝ) ^ nrRealPlaces ℚ⟮lam⟯ * 4 ^ nrRealPlaces ℚ⟮lam⟯ :=
              mul_le_mul_of_nonneg_left h3 (by positivity)
          _ = 1 := by rw [← mul_pow]; norm_num
      have hB0 : 0 ≤ ∏ w : {w : InfinitePlace ℚ⟮lam⟯ // IsComplex w}, w.1 x ^ 2 :=
        Finset.prod_nonneg (fun w _ => sq_nonneg _)
      have h14 : (0 : ℝ) < (1 / 4) ^ nrRealPlaces ℚ⟮lam⟯ := by positivity
      have := mul_le_mul_of_nonneg_right hA hB0
      have := mul_lt_mul_of_pos_left hB h14
      linarith
  -- the large complex place
  obtain ⟨w, hw⟩ := hbig
  obtain ⟨y, hy⟩ : ∃ y, y = embedding w.1 (AdjoinSimple.gen ℚ lam) := ⟨_, rfl⟩
  have hwx : w.1 x = ‖y ^ 2 * (1 - y ^ 2)‖ := by
    rw [← norm_embedding_eq, hxdef, hy]; simp
  rw [hwx, norm_sq_formula] at hw
  have him : y.im ≠ 0 := by
    intro h0
    rw [hy] at h0
    exact (isComplex_iff.mp w.2) (isReal_of_im_gen _ h0)
  rcases core_ineq y.re ‖y‖ (norm_nonneg _) hw with ⟨hre, hm⟩ | ⟨hre, hm⟩
  · rw [hy] at hre him hm
    exact mirrorStep_hits_iff_of_right (embedding w.1) hre him hm q
  · rw [hy] at hre hm
    exact MirrorCubicIntegers.mirrorStep_hits_iff_of_left (embedding w.1) hre hm q

end D5.S3.Quantum.AURICOmega.Subdivision.MirrorRealPlaces
