/- GID: D5/S3/LinearAlgebra/OrderFreeInnovations/FourSquareClocks
   generality: I
   mirror-B: D5/B/S3/LinearAlgebra/OrderFreeInnovations/FourSquareClocks
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Order-free innovation sums for four and eight squares, with their unique characters. -/

/-
admission_basis: escape-witness
attained_dotProduct_four: content.  escape_witness: the four-square identity for a residual and its
  projection writes `1 / t - 1` as a sum of three squares.
dotProduct_orderFree_tfae: bind-only, composition_orderFree_tfae at the bilinear products behind the
  four-square and eight-square identities.  Consumers: dyadicClock_four; rational_orderFree_iff in
  RationalClocks.
dyadicClock_four: content.  escape_witness: `1 + a² + b² + c²` is never divisible by `8` at the
  prime two, by a descent modulo eight.
Direct frozen dependencies: none.
-/

import D5.S3.LinearAlgebra.OrderFreeInnovations.CompositionClocks
import Mathlib.Algebra.Ring.Identities
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Order-free sums for the dot product in dimensions four and eight

Let `K` be an ordered field and let `o ≠ 0` be any seed in `K⁴` or `K⁸`, with the dot product.  The
four-square and eight-square identities say that the dot product permits composition.  Hence a clock
`T_f` is invariant under permutations of independent lists exactly if `f = f 1 + χ` on the attained
innovations, where `χ` turns products of nonzero sums of `n` squares into sums.  The function `χ` is
unique on these sums of squares, and it may be chosen freely.

In `K⁴` the attained innovations are the numbers `1 / (1 + a² + b² + c²)`, for every seed.  Over the
rational numbers this gives a clock with values in the nonnegative integers that is not constant:
`f(t) = 2 + v₂(t)`, with `T_f(L) = 2 n + v₂(D(L))` for a list of length `n`.
-/

set_option autoImplicit false

namespace D5.S3.LinearAlgebra.OrderFreeInnovations.FourSquareClocks

open Submodule Module
open D5.S3.LinearAlgebra.OrderFreeInnovations.InnovationProduct
open D5.S3.LinearAlgebra.OrderFreeInnovations.OrderFreeClocks
open D5.S3.LinearAlgebra.OrderFreeInnovations.CompositionClocks

variable {K A : Type*} [Field K]

/-- The bilinear product behind the four-square identity. -/
private def euler (K : Type*) [Field K] :
    (Fin 4 → K) →ₗ[K] (Fin 4 → K) →ₗ[K] (Fin 4 → K) :=
  LinearMap.mk₂ K (fun x y => ![x 0 * y 0 - x 1 * y 1 - x 2 * y 2 - x 3 * y 3,
      x 0 * y 1 + x 1 * y 0 + x 2 * y 3 - x 3 * y 2,
      x 0 * y 2 - x 1 * y 3 + x 2 * y 0 + x 3 * y 1,
      x 0 * y 3 + x 1 * y 2 - x 2 * y 1 + x 3 * y 0])
    (fun x x' y => by ext i; fin_cases i <;> simp <;> ring)
    (fun c x y => by ext i; fin_cases i <;> simp <;> ring)
    (fun x y y' => by ext i; fin_cases i <;> simp <;> ring)
    (fun c x y => by ext i; fin_cases i <;> simp <;> ring)

/-- The bilinear product behind the eight-square identity. -/
private def degen (K : Type*) [Field K] :
    (Fin 8 → K) →ₗ[K] (Fin 8 → K) →ₗ[K] (Fin 8 → K) :=
  LinearMap.mk₂ K (fun x y => ![
      x 0 * y 0 - x 1 * y 1 - x 2 * y 2 - x 3 * y 3 - x 4 * y 4 - x 5 * y 5 - x 6 * y 6 - x 7 * y 7,
      x 0 * y 1 + x 1 * y 0 + x 2 * y 3 - x 3 * y 2 + x 4 * y 5 - x 5 * y 4 - x 6 * y 7 + x 7 * y 6,
      x 0 * y 2 - x 1 * y 3 + x 2 * y 0 + x 3 * y 1 + x 4 * y 6 + x 5 * y 7 - x 6 * y 4 - x 7 * y 5,
      x 0 * y 3 + x 1 * y 2 - x 2 * y 1 + x 3 * y 0 + x 4 * y 7 - x 5 * y 6 + x 6 * y 5 - x 7 * y 4,
      x 0 * y 4 - x 1 * y 5 - x 2 * y 6 - x 3 * y 7 + x 4 * y 0 + x 5 * y 1 + x 6 * y 2 + x 7 * y 3,
      x 0 * y 5 + x 1 * y 4 - x 2 * y 7 + x 3 * y 6 - x 4 * y 1 + x 5 * y 0 - x 6 * y 3 + x 7 * y 2,
      x 0 * y 6 + x 1 * y 7 + x 2 * y 4 - x 3 * y 5 - x 4 * y 2 + x 5 * y 3 + x 6 * y 0 - x 7 * y 1,
      x 0 * y 7 - x 1 * y 6 + x 2 * y 5 + x 3 * y 4 - x 4 * y 3 - x 5 * y 2 + x 6 * y 1 +
        x 7 * y 0])
    (fun x x' y => by ext i; fin_cases i <;> simp <;> ring)
    (fun c x y => by ext i; fin_cases i <;> simp <;> ring)
    (fun x y y' => by ext i; fin_cases i <;> simp <;> ring)
    (fun c x y => by ext i; fin_cases i <;> simp <;> ring)

private lemma exists_composition {n : ℕ} (hn : n = 4 ∨ n = 8) (K : Type*) [Field K] :
    ∃ (μ : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K)) (z : Fin n),
      (∀ x y, μ x y ⬝ᵥ μ x y = (x ⬝ᵥ x) * (y ⬝ᵥ y)) ∧ ∀ x, μ x (Pi.single z 1) = x := by
  rcases hn with rfl | rfl
  · refine ⟨euler K, 0, fun x y => ?_, fun x => ?_⟩
    · have h := sum_four_sq_mul_sum_four_sq (x₁ := x 0) (x₂ := x 1) (x₃ := x 2) (x₄ := x 3)
        (y₁ := y 0) (y₂ := y 1) (y₃ := y 2) (y₄ := y 3)
      simp only [dotProduct, Fin.sum_univ_four, ← sq, euler, LinearMap.mk₂_apply]
      exact h.symm
    · ext i
      fin_cases i <;> simp [euler]
  · refine ⟨degen K, 0, fun x y => ?_, fun x => ?_⟩
    · have h := sum_eight_sq_mul_sum_eight_sq (x₁ := x 0) (x₂ := x 1) (x₃ := x 2) (x₄ := x 3)
        (x₅ := x 4) (x₆ := x 5) (x₇ := x 6) (x₈ := x 7) (y₁ := y 0) (y₂ := y 1) (y₃ := y 2)
        (y₄ := y 3) (y₅ := y 4) (y₆ := y 5) (y₇ := y 6) (y₈ := y 7)
      simp only [dotProduct, Fin.sum_univ_eight, ← sq, degen, LinearMap.mk₂_apply]
      exact h.symm
    · ext i
      fin_cases i <;> simp [degen]

section ordered
variable [LinearOrder K] [IsStrictOrderedRing K]

private def dot (K : Type*) [Field K] (n : ℕ) : LinearMap.BilinForm K (Fin n → K) :=
  dotProductBilin K K

omit [LinearOrder K] [IsStrictOrderedRing K] in
private lemma dot_apply {n : ℕ} (x y : Fin n → K) : dot K n x y = x ⬝ᵥ y := rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
private lemma bilin_symm (n : ℕ) : (dot K n).IsSymm := ⟨fun x y => dotProduct_comm x y⟩

private lemma bilin_ne {n : ℕ} (x : Fin n → K) (hx : x ≠ 0) : dot K n x x ≠ 0 :=
  dotProduct_self_eq_zero.not.2 hx

private lemma dot_self_nonneg {n : ℕ} (x : Fin n → K) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

/-- The innovation of `u + r` against the line of `o`, for `u` on the line and `r ≠ 0` orthogonal to
it, is attained. -/
private lemma quotient_mem_attained {n : ℕ} {o r : Fin n → K} (ho : o ≠ 0) (hr : r ≠ 0)
    (h : o ⬝ᵥ r = 0) (c : K) :
    (r ⬝ᵥ r) / (c ^ 2 * (o ⬝ᵥ o) + r ⬝ᵥ r) ∈ attained (dot K n) o := by
  have hs := bilin_symm (K := K) n
  have hr0 : 0 < r ⬝ᵥ r := (dot_self_nonneg r).lt_of_ne' (bilin_ne r hr)
  have hd : 0 < c ^ 2 * (o ⬝ᵥ o) + r ⬝ᵥ r :=
    add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg c) (dot_self_nonneg o)) hr0
  have h1 := (innovation_values hs bilin_ne (span K {o})).2.2 (c • o)
    (smul_mem _ c (mem_span_singleton_self o)) r fun v hv => by
      obtain ⟨a, rfl⟩ := mem_span_singleton.1 hv
      rw [map_smul, LinearMap.smul_apply]
      exact (congrArg (a • ·) h).trans (smul_zero a)
  have h2 : innovation (dot K n) (span K {o}) (c • o + r) =
      (r ⬝ᵥ r) / (c ^ 2 * (o ⬝ᵥ o) + r ⬝ᵥ r) := by
    rw [h1]
    simp only [map_smul, LinearMap.smul_apply, dot_apply, smul_eq_mul]
    ring_nf
  rw [(attained_eq hs bilin_ne ho).2.1]
  refine ⟨span K {o}, c • o + r, inferInstance, mem_span_singleton_self o, fun hx => ?_, h2.symm⟩
  rw [((innovation_values hs bilin_ne (span K {o})).1 _).2 hx] at h2
  exact (div_pos hr0 hd).ne h2

/-- For every seed there is a coordinate `z` such that `1 / (1 + m ⬝ m)` is attained whenever
`m z = 0`. -/
private lemma one_div_mem_attained {o : Fin 4 → K} (ho : o ≠ 0) :
    ∃ z : Fin 4, ∀ m : Fin 4 → K, m z = 0 → 1 / (1 + m ⬝ᵥ m) ∈ attained (dot K 4) o := by
  obtain ⟨μ, z, hμ, hz⟩ := exists_composition (Or.inl rfl) K
  have hoo := bilin_ne o ho
  rw [dot_apply] at hoo
  have horth : ∀ m : Fin 4 → K, m z = 0 → o ⬝ᵥ μ o m = 0 := by
    intro m hm
    have h1 := hμ o (Pi.single z 1 + m)
    rw [map_add, hz] at h1
    simp only [dotProduct_add, add_dotProduct, hμ, dotProduct_single, single_dotProduct, hm,
      Pi.add_apply, Pi.single_eq_same, dotProduct_comm (μ o m) o] at h1
    linarith
  have hne : ∀ m : Fin 4 → K, m ≠ 0 → μ o m ≠ 0 := by
    intro m hm h0
    have h1 := hμ o m
    rw [h0, dotProduct_zero, eq_comm] at h1
    exact mul_ne_zero hoo (bilin_ne m hm) h1
  refine ⟨z, fun m hm => ?_⟩
  by_cases hm0 : m = 0
  · obtain ⟨i, hi⟩ := exists_ne z
    have h1 := hne (Pi.single i 1) (Pi.single_ne_zero_iff.2 one_ne_zero)
    have h2 := quotient_mem_attained ho h1 (horth _ (Pi.single_eq_of_ne hi.symm 1)) 0
    rw [hm0, dotProduct_zero, add_zero, div_one]
    have h3 : μ o (Pi.single i 1) ⬝ᵥ μ o (Pi.single i 1) ≠ 0 := bilin_ne _ h1
    simpa [h3] using h2
  · have h2 := quotient_mem_attained ho (hne m hm0) (horth m hm) (m ⬝ᵥ m)
    have h3 : m ⬝ᵥ m ≠ 0 := bilin_ne m hm0
    have h4 : 1 + m ⬝ᵥ m ≠ 0 := by linarith [dot_self_nonneg m, (dot_self_nonneg m).lt_of_ne' h3]
    rw [hμ] at h2
    convert h2 using 1
    rw [show (m ⬝ᵥ m) ^ 2 * (o ⬝ᵥ o) + (o ⬝ᵥ o) * (m ⬝ᵥ m) =
      (o ⬝ᵥ o) * (m ⬝ᵥ m) * (1 + m ⬝ᵥ m) by ring, one_div,
      div_mul_cancel_left₀ (mul_ne_zero hoo h3)]

/-- **Attained innovations in dimension four.** For the dot product on `K⁴` and every seed, the
attained innovations are the numbers `1 / (1 + a² + b² + c²)`. -/
theorem attained_dotProduct_four {o : Fin 4 → K} (ho : o ≠ 0) :
    attained (dotProductBilin K K) o = {t | ∃ a b c : K, t = 1 / (1 + a ^ 2 + b ^ 2 + c ^ 2)} := by
  change attained (dot K 4) o = _
  have hs := bilin_symm (K := K) 4
  ext t
  constructor
  · intro ht
    rw [(attained_eq hs bilin_ne ho).2.1] at ht
    obtain ⟨U, x, _, -, hx, rfl⟩ := ht
    have hx0 : x ≠ 0 := by rintro rfl; exact hx (zero_mem _)
    obtain ⟨h1, h2⟩ := (isResidual_iff_eq_residual hs bilin_ne U x _).2 rfl
    have hr0 : residual (dot K 4) U x ≠ 0 := fun h0 => hx (by simpa [h0] using h1)
    rw [innovation]
    generalize residual (dot K 4) U x = r at h1 h2 hr0
    obtain ⟨w, hw⟩ : ∃ w, w = x - r := ⟨_, rfl⟩
    have hwr : w ⬝ᵥ r = 0 := h2 w (hw ▸ h1)
    obtain rfl : x = w + r := by rw [hw]; abel
    have hr : r ⬝ᵥ r ≠ 0 := bilin_ne r hr0
    refine ⟨(r 0 * w 1 - r 1 * w 0 + r 2 * w 3 - r 3 * w 2) / (r ⬝ᵥ r),
      (r 0 * w 2 - r 2 * w 0 + r 3 * w 1 - r 1 * w 3) / (r ⬝ᵥ r),
      (r 0 * w 3 - r 3 * w 0 + r 1 * w 2 - r 2 * w 1) / (r ⬝ᵥ r), ?_⟩
    simp only [dot_apply]
    rw [eq_div_iff (by positivity)]
    have hx1 : (w + r) ⬝ᵥ (w + r) ≠ 0 := bilin_ne _ hx0
    field_simp
    simp only [dotProduct, Fin.sum_univ_four, Pi.add_apply] at hwr ⊢
    linear_combination (-(2 * (r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2 + r 3 ^ 2) +
      (w 0 * r 0 + w 1 * r 1 + w 2 * r 2 + w 3 * r 3))) * hwr
  · rintro ⟨a, b, c, rfl⟩
    obtain ⟨z, hz⟩ := one_div_mem_attained ho
    have h : ∃ m : Fin 4 → K, m z = 0 ∧ m ⬝ᵥ m = a ^ 2 + b ^ 2 + c ^ 2 := by
      fin_cases z
      · exact ⟨![0, a, b, c], rfl, by simp [dotProduct, Fin.sum_univ_four, sq]⟩
      · exact ⟨![a, 0, b, c], rfl, by simp [dotProduct, Fin.sum_univ_four, sq]⟩
      · exact ⟨![a, b, 0, c], rfl, by simp [dotProduct, Fin.sum_univ_four, sq]⟩
      · exact ⟨![a, b, c, 0], rfl, by simp [dotProduct, Fin.sum_univ_four, sq]⟩
    obtain ⟨m, hm, h1⟩ := h
    have h2 := hz m hm
    rwa [h1, ← add_assoc, ← add_assoc] at h2

variable [AddCommGroup A]

/-- **The dot product in dimensions four and eight.** Let `K` be an ordered field, `n = 4` or
`n = 8`, and let `o ≠ 0` be any seed in `Kⁿ`. For the dot product, the clock `T_f` is invariant
under permutations of admissible lists iff it is invariant under swapping the entries of admissible
lists of length two, iff `f = f 1 + χ` on the attained innovations for a function `χ` that is
additive on products of nonzero sums of `n` squares. Such a `χ` is unique on the nonzero sums of `n`
squares, and `T_f(L) = m f(1) + χ(D(L))` for every admissible list of length `m`. -/
theorem dotProduct_orderFree_tfae {n : ℕ} (hn : n = 4 ∨ n = 8) {o : Fin n → K} (ho : o ≠ 0)
    (f : K → A) :
    [∀ L L' : List (Fin n → K), Admissible K o L → L.Perm L' →
        clock (dotProductBilin K K) o f L = clock (dotProductBilin K K) o f L',
      ∀ x z : Fin n → K, Admissible K o [x, z] →
        clock (dotProductBilin K K) o f [x, z] = clock (dotProductBilin K K) o f [z, x],
      ∃ χ : K → A, (∀ x y : Fin n → K, x ≠ 0 → y ≠ 0 →
          χ ((x ⬝ᵥ x) * (y ⬝ᵥ y)) = χ (x ⬝ᵥ x) + χ (y ⬝ᵥ y)) ∧
        ∀ a ∈ attained (dotProductBilin K K) o, f a = f 1 + χ a].TFAE ∧
    ∀ χ : K → A, (∀ x y : Fin n → K, x ≠ 0 → y ≠ 0 →
        χ ((x ⬝ᵥ x) * (y ⬝ᵥ y)) = χ (x ⬝ᵥ x) + χ (y ⬝ᵥ y)) →
      (∀ a ∈ attained (dotProductBilin K K) o, f a = f 1 + χ a) →
      (∀ L : List (Fin n → K), Admissible K o L →
        clock (dotProductBilin K K) o f L =
          L.length • f 1 + χ (gramRatio (dotProductBilin K K) o L)) ∧
      ∀ χ' : K → A, (∀ x y : Fin n → K, x ≠ 0 → y ≠ 0 →
          χ' ((x ⬝ᵥ x) * (y ⬝ᵥ y)) = χ' (x ⬝ᵥ x) + χ' (y ⬝ᵥ y)) →
        (∀ a ∈ attained (dotProductBilin K K) o, f a = f 1 + χ' a) →
        ∀ x : Fin n → K, x ≠ 0 → χ' (x ⬝ᵥ x) = χ (x ⬝ᵥ x) := by
  obtain ⟨μ, z, hμ, -⟩ := exists_composition hn K
  have hV : 3 ≤ finrank K (Fin n → K) := by
    rw [finrank_fin_fun]
    omega
  exact composition_orderFree_tfae (B := dot K n) two_ne_zero (bilin_symm n) bilin_ne hV μ hμ ho f

end ordered

section rational

private lemma sq_mod (a : ℤ) : (∃ b, a = 2 * b) ∨ ∃ k, a ^ 2 = 8 * k + 1 := by
  rcases Int.even_or_odd' a with ⟨b, rfl | rfl⟩
  · exact Or.inl ⟨b, rfl⟩
  · right
    obtain ⟨k, hk⟩ := Int.even_mul_succ_self b
    exact ⟨k, by linear_combination 4 * hk⟩

private lemma not_dvd_sum_four_sq (k : ℕ) : ∀ d a b c : ℤ, Odd d →
    ¬ (2 : ℤ) ^ (3 + 2 * k) ∣ (2 ^ k * d) ^ 2 + a ^ 2 + b ^ 2 + c ^ 2 := by
  induction k with
  | zero =>
    rintro d a b c hd ⟨m, hm⟩
    rcases sq_mod d with ⟨d', rfl⟩ | ⟨d', hd'⟩
    · exact absurd hd (by simp)
    norm_num at hm
    rcases sq_mod a with ⟨a', rfl⟩ | ⟨a', ha'⟩ <;> rcases sq_mod b with ⟨b', rfl⟩ | ⟨b', hb'⟩ <;>
      rcases sq_mod c with ⟨c', rfl⟩ | ⟨c', hc'⟩ <;> ring_nf at * <;> omega
  | succ k ih =>
    rintro d a b c hd ⟨m, hm⟩
    have e : (2 : ℤ) ^ (3 + 2 * (k + 1)) = 4 * 2 ^ (3 + 2 * k) := by ring
    have e' : (2 : ℤ) ^ (3 + 2 * k) = 8 * 2 ^ (2 * k) := by ring
    have e2 : (2 ^ (k + 1) * d) ^ 2 = 4 * (2 ^ k * d) ^ 2 := by ring
    rw [e, e2] at hm
    have key : (∃ b, a = 2 * b) ∧ (∃ d, b = 2 * d) ∧ ∃ d, c = 2 * d := by
      rw [e'] at hm
      generalize (2 ^ k * d) ^ 2 = X at hm
      have hm' : 4 * X + a ^ 2 + b ^ 2 + c ^ 2 = 8 * (4 * (2 ^ (2 * k) * m)) := by
        rw [hm]; ring
      generalize 2 ^ (2 * k) * m = Y at hm'
      rcases sq_mod a with ha | ⟨a', ha'⟩ <;> rcases sq_mod b with hb | ⟨b', hb'⟩ <;>
        rcases sq_mod c with hc | ⟨c', hc'⟩
      · exact ⟨ha, hb, hc⟩
      all_goals
        exfalso
        try obtain ⟨a1, rfl⟩ := ha
        try obtain ⟨b1, rfl⟩ := hb
        try obtain ⟨c1, rfl⟩ := hc
        ring_nf at *
        omega
    obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩, ⟨c', rfl⟩⟩ := key
    refine ih d a' b' c' hd ⟨m, ?_⟩
    have : 4 * ((2 ^ k * d) ^ 2 + a' ^ 2 + b' ^ 2 + c' ^ 2) = 4 * (2 ^ (3 + 2 * k) * m) := by
      rw [← mul_assoc, ← hm]; ring
    exact mul_left_cancel₀ (by norm_num) this

private lemma padicValRat_one_add_le (a b c : ℚ) :
    padicValRat 2 (1 + a ^ 2 + b ^ 2 + c ^ 2) ≤ 2 := by
  set d : ℕ := a.den * b.den * c.den with hd
  have hd0 : d ≠ 0 := mul_ne_zero (mul_ne_zero a.den_ne_zero b.den_ne_zero) c.den_ne_zero
  have hdq : ((d : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hd0
  obtain ⟨k, m, hm, hkm⟩ := Nat.exists_eq_two_pow_mul_odd hd0
  set A : ℤ := a.num * b.den * c.den
  set B' : ℤ := b.num * a.den * c.den
  set C : ℤ := c.num * a.den * b.den
  set M : ℤ := (d : ℤ) ^ 2 + A ^ 2 + B' ^ 2 + C ^ 2 with hM
  have hM0 : M ≠ 0 := by positivity
  have hx : 1 + a ^ 2 + b ^ 2 + c ^ 2 ≠ 0 := by positivity
  have e : (M : ℚ) = (1 + a ^ 2 + b ^ 2 + c ^ 2) * (d : ℚ) ^ 2 := by
    have ha : (a.num : ℚ) = a * a.den := (Rat.mul_den_eq_num a).symm
    have hb : (b.num : ℚ) = b * b.den := (Rat.mul_den_eq_num b).symm
    have hc : (c.num : ℚ) = c * c.den := (Rat.mul_den_eq_num c).symm
    simp only [hM, A, B', C, hd]
    push_cast
    rw [ha, hb, hc]
    ring
  have h1 := congrArg (padicValRat 2) e
  rw [padicValRat.mul hx (pow_ne_zero 2 hdq), padicValRat.pow, padicValRat.of_int,
    padicValRat.of_nat] at h1
  have h2 : padicValNat 2 d = k := by
    rw [hkm, padicValNat.mul (by positivity) hm.pos.ne', padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd hm.not_two_dvd_nat, add_zero]
  have h3 : ¬ 3 + 2 * k ≤ padicValInt 2 M := by
    intro h
    have h4 := (padicValInt_dvd_iff (p := 2) (3 + 2 * k) M).2 (Or.inr h)
    refine not_dvd_sum_four_sq k m A B' C (by exact_mod_cast hm) ?_
    have h5 : ((d : ℕ) : ℤ) = 2 ^ k * m := by rw [hkm]; push_cast; rfl
    rw [hM, h5] at h4
    exact_mod_cast h4
  rw [h2] at h1
  push_cast at h1
  omega

/-- **The `2`-adic clock on `ℚ⁴`.** For the dot product on `ℚ⁴` and any seed `o ≠ 0`, the function
`f(t) = 2 + v₂(t)` for `t ≠ 0`, `f(0) = 0`, takes only nonnegative integer values on the attained
innovations. It is not constant there, since `f(1) = 2` and `f(3/4) = 0`. For every admissible list
of length `m`, `T_f(L) = 2 m + v₂(D(L))`. -/
theorem dyadicClock_four {o : Fin 4 → ℚ} (ho : o ≠ 0) :
    let f : ℚ → ℤ := fun t => if t = 0 then 0 else 2 + padicValRat 2 t
    (∀ t ∈ attained (dotProductBilin ℚ ℚ) o, 0 ≤ f t) ∧
    (1 ∈ attained (dotProductBilin ℚ ℚ) o ∧ f 1 = 2) ∧
    (3 / 4 ∈ attained (dotProductBilin ℚ ℚ) o ∧ f (3 / 4) = 0) ∧
    ∀ L : List (Fin 4 → ℚ), Admissible ℚ o L →
      clock (dotProductBilin ℚ ℚ) o f L =
        2 * L.length + padicValRat 2 (gramRatio (dotProductBilin ℚ ℚ) o L) := by
  intro f
  have hS := attained_dotProduct_four ho
  have hf : ∀ t : ℚ, t ≠ 0 → f t = 2 + padicValRat 2 t := fun t ht => ite_eq_right ht
  have hf1 : f 1 = 2 := by rw [hf 1 one_ne_zero, padicValRat.one, add_zero]
  refine ⟨fun t ht => ?_, ⟨?_, hf1⟩, ⟨?_, ?_⟩, fun L hL => ?_⟩
  · have ht0 := ht.1
    rw [hS] at ht
    obtain ⟨a, b, c, rfl⟩ := ht
    rw [hf _ ht0, one_div, padicValRat.inv]
    linarith [padicValRat_one_add_le a b c]
  · rw [hS]
    exact ⟨0, 0, 0, by norm_num⟩
  · rw [hS]
    exact ⟨1 / 3, 1 / 3, 1 / 3, by norm_num⟩
  · rw [hf _ (by norm_num)]
    have e2 : padicValRat 2 (2 : ℚ) = 1 := by
      simpa using padicValRat.self (p := 2) (by norm_num)
    have e3 : padicValRat 2 (3 : ℚ) = 0 := by
      have : padicValRat 2 ((3 : ℕ) : ℚ) = 0 := by
        rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd (by norm_num)]
        rfl
      simpa using this
    rw [padicValRat.div (by norm_num) (by norm_num), show (4 : ℚ) = 2 ^ 2 by norm_num,
      padicValRat.pow, e2, e3]
    norm_num
  · have h := ((dotProduct_orderFree_tfae (Or.inl rfl) ho f).2 (fun t => padicValRat 2 t)
      (fun x y hx hy => padicValRat.mul (bilin_ne x hx) (bilin_ne y hy))
      (fun a ha => by rw [hf a ha.1, hf1])).1 L hL
    rw [h, hf1, nsmul_eq_mul, mul_comm]

end rational

end D5.S3.LinearAlgebra.OrderFreeInnovations.FourSquareClocks
