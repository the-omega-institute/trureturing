/- GID: D5/S3/Quantum/AURICOmega/Subdivision/MirrorRealPlaces
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/Subdivision/MirrorRealPlaces
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Let lam be a real number of degree n over Q, R the number of ring homs Q(lam) -> R, g the generator of Q(lam), x = g^2 (1 - g^2) and c = 3011/96 + 581 sqrt(249)/288, about 63.198. If R < n and c^(n - R) P^2 <= N(x)^2, with P the product of the values of x under the ring homs to R and N the norm to Q, the rational starts reaching 1 or 2 on the mirror line are exactly those of the trivial list; R < n makes lam algebraic with R = r1 real places and n - R = 2 r2, r2 >= 1, and forces x != 0, the product formula |N(x)| = |P| Q with Q the product of w(x)^2 over the complex places turns the second hypothesis into c^r2 <= Q, so some complex place has w(x)^2 = N^2 W >= c with N = |y|^2, W = (N + 1)^2 - 4 (Re y)^2 and y = sigma g, and then y lies in the region of the right half-plane criterion or of the left half-plane criterion in radius form; c is the maximum of N^2 (4 - N)(3N - 2) and the supremum of N^2 W over the non-real y covered by neither criterion. -/

import D5.S3.Quantum.AURICOmega.Subdivision.MirrorConeCriterion
import D5.S3.Quantum.AURICOmega.Subdivision.MirrorCubicIntegers
import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
The mirror-line reading `mirrorStep lam` of `MirrorLineAddress` has the trivial list: the rational
starts reaching `1` or `2` are `q = 1` and the solutions of `4 * (-2) ^ k * (q - 1) = q + 2`. The
frozen half-plane criteria give the trivial list for one non-real conjugate `y = σ lam` in a
region: `Re y > 0` and `3/2 ≤ |y|² - Re y` (`mirrorStep_hits_iff_of_right` of
`MirrorConeCriterion`), and `Re y ≤ 0` with `1 + 2 |y| < 2 |y|³` (`mirrorStep_hits_iff_of_left` of
`MirrorCubicIntegers`).

`mirrorStep_hits_iff_of_real_places` states the trivial list through the norm and the real
embeddings. Let `n` be the degree of `lam` over `ℚ`, `R` the number of ring homs `ℚ⟮lam⟯ →+* ℝ`,
`g` the generator of `ℚ⟮lam⟯`, `x = g² (1 - g²)` and `c = 3011/96 + 581 √249 / 288`. The
hypotheses are `R < n` and `c ^ (n - R) P² ≤ N(x)²`, where `P` is the product of the values of `x`
under the ring homs to `ℝ` and `N` is the norm to `ℚ`. The first makes `lam` algebraic, so `R` is
the number `r₁` of real places and `n - R = 2 r₂` with `r₂ ≥ 1` complex places; it also forces
`x ≠ 0`. The product formula gives `|N(x)| = |P| Q` with `Q` the product of `w(x)²` over the
complex places `w`, so the second hypothesis reads `c ^ r₂ ≤ Q`, and some complex place has
`w(x)² ≥ c`. With `y = σ g` at that place, `w(x)² = |y|⁴ W` with `W = (|y|² + 1)² - 4 (Re y)²`.
The constant `c` is the maximum over real `t` of `t² (4 - t) (3 t - 2)`, and the core inequality
puts `y` in the region of the right or of the left half-plane criterion.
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

/-- The ring homs `K →+* ℝ` are the real embeddings `K →+* ℂ`: compose with `ℂ`, and back through
the real part. -/
private def realEmbeddingsEquiv (K : Type*) [Field K] :
    (K →+* ℝ) ≃ {φ : K →+* ℂ // ComplexEmbedding.IsReal φ} where
  toFun f := ⟨Complex.ofRealHom.comp f, by
    rw [ComplexEmbedding.isReal_iff]; ext z; simp [ComplexEmbedding.conjugate_coe_eq]⟩
  invFun φ := φ.2.embedding
  left_inv f := by ext z; rfl
  right_inv φ := Subtype.ext (by ext z; exact ComplexEmbedding.IsReal.coe_embedding_apply φ.2 z)

/-- **Real-places theorem.** Let `n` be the degree of `lam` over `ℚ`, `R` the number of ring homs
`ℚ⟮lam⟯ →+* ℝ`, `g` the generator of `ℚ⟮lam⟯` and `x = g ^ 2 (1 - g ^ 2)`. If `R < n` and
`c ^ (n - R) (∏ σ, σ x) ^ 2 ≤ N(x) ^ 2` with `c = 3011/96 + 581 √249 / 288` and `N` the norm from
`ℚ⟮lam⟯` to `ℚ`, the rational starts reaching `1` or `2` under `mirrorStep lam` are exactly
`q = 1` and the solutions of `4 * (-2) ^ k * (q - 1) = q + 2`. -/
theorem mirrorStep_hits_iff_of_real_places {lam : ℝ}
    (hcx : Nat.card (ℚ⟮lam⟯ →+* ℝ) < (minpoly ℚ lam).natDegree)
    (hprod : (3011 / 96 + 581 * √249 / 288 : ℝ) ^
          ((minpoly ℚ lam).natDegree - Nat.card (ℚ⟮lam⟯ →+* ℝ)) *
        (∏ᶠ σ : ℚ⟮lam⟯ →+* ℝ,
          σ (AdjoinSimple.gen ℚ lam ^ 2 * (1 - AdjoinSimple.gen ℚ lam ^ 2))) ^ 2 ≤
        ((Algebra.norm ℚ
          (AdjoinSimple.gen ℚ lam ^ 2 * (1 - AdjoinSimple.gen ℚ lam ^ 2)) : ℚ) : ℝ) ^ 2)
    (q : ℚ) :
    (∃ n : ℕ, (mirrorStep lam)^[n] (q : ℝ) = 1 ∨ (mirrorStep lam)^[n] (q : ℝ) = 2) ↔
      q = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (q - 1) = q + 2 := by
  classical
  -- the number field
  have hQ : IsIntegral ℚ lam := by
    by_contra h; rw [minpoly.eq_zero h] at hcx; simp at hcx
  have : FiniteDimensional ℚ ℚ⟮lam⟯ := IntermediateField.adjoin.finiteDimensional hQ
  have : NumberField ℚ⟮lam⟯ := ⟨⟩
  have hgen : ((AdjoinSimple.gen ℚ lam : ℚ⟮lam⟯) : ℝ) = lam := AdjoinSimple.coe_gen ℚ lam
  -- counting: `n - R = 2 r₂` and `1 ≤ r₂`
  have hR : Nat.card (ℚ⟮lam⟯ →+* ℝ) = nrRealPlaces ℚ⟮lam⟯ := by
    rw [Nat.card_congr (realEmbeddingsEquiv _), Nat.card_eq_fintype_card, card_real_embeddings]
  have hrank := card_add_two_mul_card_eq_rank ℚ⟮lam⟯
  rw [IntermediateField.adjoin.finrank hQ] at hrank
  have hexp : (minpoly ℚ lam).natDegree - Nat.card (ℚ⟮lam⟯ →+* ℝ) =
      2 * nrComplexPlaces ℚ⟮lam⟯ := by omega
  have hr2 : 0 < nrComplexPlaces ℚ⟮lam⟯ := by omega
  -- the element `x`
  obtain ⟨x, hxdef⟩ : ∃ x : ℚ⟮lam⟯, x = AdjoinSimple.gen ℚ lam ^ 2 *
      (1 - AdjoinSimple.gen ℚ lam ^ 2) := ⟨_, rfl⟩
  have hx0 : x ≠ 0 := by
    intro h
    have h1 := congrArg (IntermediateField.val ℚ⟮lam⟯) h
    have hv : (IntermediateField.val ℚ⟮lam⟯) (AdjoinSimple.gen ℚ lam) = lam := hgen
    rw [hxdef, map_mul, map_pow, map_sub, map_one, map_pow, map_zero, hv] at h1
    obtain ⟨r, hr⟩ : ∃ r : ℚ, (r : ℝ) = lam := by
      rcases mul_eq_zero.mp h1 with h2 | h2
      · exact ⟨0, by rw [pow_eq_zero_iff two_ne_zero] at h2; rw [h2]; simp⟩
      · have h3 : (lam - 1) * (lam + 1) = 0 := by linear_combination -h2
        rcases mul_eq_zero.mp h3 with h4 | h4
        · exact ⟨1, by push_cast; linarith⟩
        · exact ⟨-1, by push_cast; linarith⟩
    have hn1 : (minpoly ℚ lam).natDegree = 1 := by
      rw [← hr, ← eq_ratCast (algebraMap ℚ ℝ) r, minpoly.eq_X_sub_C, Polynomial.natDegree_X_sub_C]
    have : Nonempty (ℚ⟮lam⟯ →+* ℝ) := ⟨(IntermediateField.val ℚ⟮lam⟯).toRingHom⟩
    have hpos : 0 < Nat.card (ℚ⟮lam⟯ →+* ℝ) := Nat.card_pos
    omega
  -- the product formula: `|N x| = |P| Q`
  set P : ℝ := ∏ σ : ℚ⟮lam⟯ →+* ℝ, σ x with hPdef
  set Q : ℝ := ∏ w : {w : InfinitePlace ℚ⟮lam⟯ // IsComplex w}, w.1 x ^ 2 with hQdef
  have hreal : ∏ w : {w : InfinitePlace ℚ⟮lam⟯ // IsReal w}, w.1 x = |P| := by
    rw [hPdef, Finset.abs_prod]
    symm
    refine Fintype.prod_equiv ((realEmbeddingsEquiv ℚ⟮lam⟯).trans mkReal) _ _ (fun σ => ?_)
    simp [realEmbeddingsEquiv, mkReal_coe, InfinitePlace.apply]
  have hnorm := prod_eq_abs_norm x
  rw [prod_eq_prod_mul_prod] at hnorm
  have hre : ∀ w : {w : InfinitePlace ℚ⟮lam⟯ // IsReal w}, w.1 x ^ mult w.1 = w.1 x :=
    fun w => by rw [mult_isReal, pow_one]
  have hcw : ∀ w : {w : InfinitePlace ℚ⟮lam⟯ // IsComplex w}, w.1 x ^ mult w.1 = w.1 x ^ 2 :=
    fun w => by rw [mult_isComplex]
  simp only [hre, hcw] at hnorm
  rw [hreal] at hnorm
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun σ _ => (map_ne_zero σ).mpr hx0)
  have hPpos : 0 < P ^ 2 := lt_of_le_of_ne (sq_nonneg P) (pow_ne_zero 2 hP0).symm
  have hQ0 : 0 ≤ Q := Finset.prod_nonneg (fun w _ => sq_nonneg _)
  -- `hprod` cancels the real places: `c ^ r₂ ≤ Q`
  set c : ℝ := 3011 / 96 + 581 * √249 / 288 with hcdef
  rw [finprod_eq_prod_of_fintype, ← hxdef, hexp] at hprod
  have hN : ((Algebra.norm ℚ x : ℚ) : ℝ) ^ 2 = Q ^ 2 * P ^ 2 := by
    rw [← sq_abs, ← Rat.cast_abs, ← hnorm, mul_pow, sq_abs, mul_comm]
  rw [hN] at hprod
  have hcQ : c ^ nrComplexPlaces ℚ⟮lam⟯ ≤ Q := by
    have h1 : (c ^ nrComplexPlaces ℚ⟮lam⟯) ^ 2 ≤ Q ^ 2 := by
      rw [← pow_mul, mul_comm]
      exact le_of_mul_le_mul_right hprod hPpos
    exact le_of_pow_le_pow_left₀ two_ne_zero hQ0 h1
  -- some complex place is large
  have hbig : ∃ w : {w : InfinitePlace ℚ⟮lam⟯ // IsComplex w}, c ≤ w.1 x ^ 2 := by
    by_contra hall
    push Not at hall
    have hne : (Finset.univ : Finset {w : InfinitePlace ℚ⟮lam⟯ // IsComplex w}).Nonempty := by
      rw [Finset.univ_nonempty_iff, ← Fintype.card_pos_iff]; exact hr2
    have hB : Q < ∏ _w : {w : InfinitePlace ℚ⟮lam⟯ // IsComplex w}, c := by
      refine Finset.prod_lt_prod_of_nonempty₀ ?_ (fun w _ => hall w) hne
      intro w _
      exact pow_pos (pos_iff.mpr hx0) 2
    rw [Finset.prod_const, Finset.card_univ] at hB
    exact absurd hcQ (not_le.mpr hB)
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
