/- GID: D5/S3/Combinatorics/SpectralGraph/Blattner/BlattnerSchurReduction
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/Blattner/BlattnerSchurReduction
   mirror-E: none(waiver:consumed-proof)
   anchors: []
   utility: none
   digest: Schur Reduction for dyadic signed-path continuants. -/

import D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerSchurExpansion
import D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerContinuants
import D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerQuadraticFold
import Mathlib.Algebra.Polynomial.Expand

section

/-! Polynomial continuant expansion for the anti-fold Schur blocks. Edge
weights in `interval` are the negatives of adjacent matrix products. -/

namespace BlattnerSchurMod16

noncomputable section

open Polynomial BlattnerContinuants
open scoped BigOperators

section PairedSigns

open BlattnerMod16

/-- For the left Schur block, site (j) is zero-based. The two reduced edge
products incident to it are `s j` and `-s j`. -/
def pairedEdge (s : ℕ → ℤ) (j : ℕ) : ℤ := -(s j * s (j + 1))

/-- The cubic diagonal coefficient from the paired edge products. -/
def xi (s eps : ℕ → ℤ) (j : ℕ) : ℤ := s j * (eps j - eps (j + 1))

theorem pairedEdge_eq_centered (s : ℕ → ℤ) (n i : ℕ) (hi : i < 2 * n)
    (hs : ∀ j < n, s (2 * n - j) = -s j) :
    pairedEdge s i = centered (pairedEdge s) (pairedEdge s (n - 1)) n i := by
  unfold centered
  split_ifs with hl hc hr
  · rfl
  · congr 1
    omega
  · subst i
    have hn : 0 < n := by omega
    unfold pairedEdge
    have hr := hs (n - 1) (by omega)
    rw [show 2 * n - (n - 1) = n + 1 by omega] at hr
    rw [hr, show n - 1 + 1 = n by omega]
    ring
  · let j := 2 * n - 1 - i
    have h1 := hs j (by dsimp [j]; omega)
    have h2 := hs (j + 1) (by dsimp [j]; omega)
    rw [show 2 * n - j = i + 1 by dsimp [j]; omega] at h1
    rw [show 2 * n - (j + 1) = i by dsimp [j]; omega] at h2
    change pairedEdge s i = pairedEdge s j
    unfold pairedEdge
    rw [h1, h2]
    ring

theorem xi_reflect (s eps : ℕ → ℤ) (n : ℕ)
    (hs : ∀ j < n, s (2 * n - j) = -s j)
    (hε : ∀ j < n + 1, eps (2 * n + 1 - j) = -eps j) :
    ∀ j < n, xi s eps (2 * n - j) = -xi s eps j := by
  intro j hj
  rw [xi, hs j hj, show 2 * n - j = 2 * n + 1 - (j + 1) by omega,
    hε (j + 1) (by omega), show 2 * n + 1 - (j + 1) + 1 = 2 * n + 1 - j by omega,
    hε j (by omega), xi]
  ring

theorem xi_center_even (s eps : ℕ → ℤ) (n : ℕ)
    (hε : ∀ j < n + 1, eps (2 * n + 1 - j) = -eps j) : (xi s eps n : ZMod 2) = 0 := by
  have h := hε n (by omega)
  rw [show 2 * n + 1 - n = n + 1 by omega] at h
  simp [xi, h, sub_eq_add_neg, ← two_mul, Int.cast_mul, show (2 : ZMod 2) = 0 by decide]

private theorem pairedEdge_sign (s : ℕ → ℤ) (j : ℕ)
    (h₁ : s j = 1 ∨ s j = -1) (h₂ : s (j + 1) = 1 ∨ s (j + 1) = -1) :
    pairedEdge s j = 1 ∨ pairedEdge s j = -1 := by
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> norm_num [pairedEdge, h₁, h₂]

theorem xi_parity (s eps : ℕ → ℤ) (j : ℕ) (hs : s j = 1 ∨ s j = -1) :
    (xi s eps j : ZMod 2) = (eps j : ZMod 2) + (eps (j + 1) : ZMod 2) := by
  have hneg : -(s j) = 1 ∨ -(s j) = -1 := by rcases hs with h | h <;> simp [h]
  unfold xi
  rw [mul_sub, sub_eq_add_neg, ← neg_mul]
  exact xi_mod2 (s j) (-(s j)) (eps j) (eps (j + 1)) hs hneg

end PairedSigns

section ConcreteSchur

open BlattnerMod16

local notation "A" => Polynomial (ZMod 16)
local notation "K₀₁" => fun j : ℕ => j % 4 ≤ 1

/-- In `(ZMod 16)[X]` the inverse of `1 - 2 eps X` is a polynomial. -/
def inverseOdd (eps : ℤ) : A :=
  1 + 2 * (C (eps : ZMod 16) * X) + 4 * (C (eps : ZMod 16) * X) ^ 2 +
    8 * (C (eps : ZMod 16) * X) ^ 3

theorem inverseOdd_mul (eps : ℤ) : (1 - 2 * C (eps : ZMod 16) * X) * inverseOdd eps = 1 := by
  unfold inverseOdd
  linear_combination -(C (eps : ZMod 16) * X) ^ 4 * sixteen_zero

private theorem inverseOdd_sq (eps : ℤ) :
    inverseOdd eps ^ 2 = 1 + 4 * C (eps : ZMod 16) * X + 12 * C (eps : ZMod 16) ^ 2 * X ^ 2 := by
  unfold inverseOdd
  let z : A := C (eps : ZMod 16) * X
  linear_combination
    (2 * z ^ 3 + 3 * z ^ 4 + 4 * z ^ 5 + 4 * z ^ 6) * sixteen_zero

/-- Equation (6) for paired products, evaluated in characteristic 16. -/
def leftDiagonal (s eps a : ℕ → ℤ) (j : ℕ) : A :=
  1 - 2 * C (a j : ZMod 16) * X -
    X ^ 2 * C (s j : ZMod 16) * (inverseOdd (eps j) - inverseOdd (eps (j + 1)))

/-- Right Schur diagonal in reversed order. Global reflection negates the
ordinary incident products and the odd diagonals, and preserves the even one. -/
def rightDiagonal (s eps a : ℕ → ℤ) (j : ℕ) : A :=
  1 - 2 * C (a j : ZMod 16) * X +
    X ^ 2 * C (s j : ZMod 16) * (inverseOdd (-eps j) - inverseOdd (-eps (j + 1)))

/-- The signed edge in the continuant is minus the Schur adjacent product. -/
def blockEdge (p eps : ℕ → ℤ) (j : ℕ) : A :=
  baseEdge p j * inverseOdd (eps (j + 1)) ^ 2

private def diagonalRemainder (s eps : ℕ → ℤ) (j : ℕ) : A :=
  -C (s j : ZMod 16) *
    ((C (eps j : ZMod 16) ^ 2 - C (eps (j + 1) : ZMod 16) ^ 2) * X ^ 4 +
     2 * (C (eps j : ZMod 16) ^ 3 - C (eps (j + 1) : ZMod 16) ^ 3) * X ^ 5)

private def edgeRemainder (p eps : ℕ → ℤ) (j : ℕ) : A :=
  -(C (p j : ZMod 16)) * (C (eps (j + 1) : ZMod 16) * X ^ 5 +
      3 * C (eps (j + 1) : ZMod 16) ^ 2 * X ^ 6)

private def diagonalDifference (s eps : ℕ → ℤ) (j : ℕ) : A :=
  C (s j : ZMod 16) * (C (eps j : ZMod 16) ^ 2 - C (eps (j + 1) : ZMod 16) ^ 2) * X ^ 4

private def edgeDifference (p eps : ℕ → ℤ) (j : ℕ) : A :=
  C (p j : ZMod 16) * C (eps (j + 1) : ZMod 16) * X ^ 5

private theorem leftDiagonal_eq (s eps a : ℕ → ℤ) (j : ℕ) :
    leftDiagonal s eps a j =
      1 + C 2 * diagonalTerm a (xi s eps) j + C 2 ^ 2 * diagonalRemainder s eps j := by
  simp only [leftDiagonal, diagonalTerm, diagonalRemainder, inverseOdd, xi, Int.cast_mul,
    Int.cast_sub, map_mul, map_sub, map_ofNat]
  ring

private theorem rightDiagonal_eq (s eps a : ℕ → ℤ) (j : ℕ) :
    rightDiagonal s eps a j = leftDiagonal s eps a j + C 8 * diagonalDifference s eps j := by
  simp only [rightDiagonal, leftDiagonal, inverseOdd, diagonalDifference, Int.cast_neg, map_neg, map_ofNat]
  ring

private theorem blockEdge_eq (p eps : ℕ → ℤ) (j : ℕ) :
    blockEdge p eps j = baseEdge p j + C 2 ^ 2 * edgeRemainder p eps j := by
  simp only [blockEdge, inverseOdd_sq, baseEdge, edgeRemainder, map_ofNat]
  ring

private theorem blockEdge_reflect (p eps : ℕ → ℤ) (j : ℕ) :
    blockEdge p (fun i => -eps i) j = blockEdge p eps j + C 8 * edgeDifference p eps j := by
  simp only [blockEdge, inverseOdd_sq, baseEdge, edgeDifference, Int.cast_neg, map_neg, map_ofNat]
  ring

private theorem supported_pow_term {s : ℕ → Prop} {j : ℕ} (hj : s j) (c : ZMod 16) :
    Supported s (C c * X ^ j : A) := (supported_X_pow hj).C_mul c

private theorem diagonalRemainder_supported (s eps : ℕ → ℤ) (j : ℕ) :
    Supported (fun k => k % 4 ≠ 3) (diagonalRemainder s eps j) := by
  let a : ZMod 16 := -(s j : ZMod 16) * ((eps j : ZMod 16) ^ 2 - (eps (j + 1) : ZMod 16) ^ 2)
  let b : ZMod 16 := -2 * (s j : ZMod 16) * ((eps j : ZMod 16) ^ 3 - (eps (j + 1) : ZMod 16) ^ 3)
  have h : diagonalRemainder s eps j = C a * X ^ 4 + C b * X ^ 5 := by
    simp only [a, b, diagonalRemainder, map_ofNat, map_neg, map_mul, map_sub, map_pow]
    ring
  rw [h]
  exact (supported_pow_term (by decide) _).add (supported_pow_term (by decide) _)

private theorem edgeRemainder_supported (p eps : ℕ → ℤ) (j : ℕ) :
    Supported (fun k => k % 4 ≠ 3) (edgeRemainder p eps j) := by
  have h : edgeRemainder p eps j =
      C (-(p j : ZMod 16) * (eps (j + 1) : ZMod 16)) * X ^ 5 +
      C (-3 * (p j : ZMod 16) * (eps (j + 1) : ZMod 16) ^ 2) * X ^ 6 := by
    simp only [edgeRemainder, map_ofNat, map_neg, map_mul, map_pow]
    ring
  rw [h]
  exact (supported_pow_term (by decide) _).add (supported_pow_term (by decide) _)

private theorem diagonalDifference_supported (s eps : ℕ → ℤ) (j : ℕ) :
    Supported K₀₁ (diagonalDifference s eps j) := by
  rw [diagonalDifference, ← map_pow, ← map_pow, ← map_sub, ← map_mul]
  exact supported_pow_term (by decide) _

private theorem edgeDifference_supported (p eps : ℕ → ℤ) (j : ℕ) :
    Supported K₀₁ (edgeDifference p eps j) := by
  rw [edgeDifference, ← map_mul]
  exact supported_pow_term (by decide) _

/-- Odd-pivot determinant after pairing the reflected odd sites. -/
def oddFactor (O : ℕ) : A := (1 - 4 * X ^ 2) ^ O

/-- Diagonal at the even site between the two Schur blocks. -/
def centralDiagonal (b er : ℤ) : A :=
  1 - 2 * C (b : ZMod 16) * X ^ 2 - 8 * C (b : ZMod 16) * C (er : ZMod 16) ^ 2 * X ^ 4

private theorem oddFactor_eq (O : ℕ) :
    oddFactor O = 1 - 4 * (O : A) * X ^ 2 := by
  induction O with
  | zero => simp [oddFactor]
  | succ O ih =>
      rw [oddFactor, pow_succ, ← oddFactor, ih, Nat.cast_succ]
      linear_combination (O : A) * X ^ 4 * sixteen_zero

private theorem oddFactor_mul_center (O : ℕ) (b er : ℤ) :
    ∃ tail : A, Supported (fun k => k % 2 = 0) tail ∧
      oddFactor O * centralDiagonal b er = 1 + C (2 * -(b : ZMod 16)) * X ^ 2 + C 4 * tail := by
  let t : ZMod 16 := (O : ZMod 16)
  let β : ZMod 16 := b
  let z : ZMod 16 := er
  refine ⟨C (-t) * X ^ 2 + C (2 * t * β - 2 * β * z ^ 2) * X ^ 4,
    (supported_pow_term (by decide) _).add (supported_pow_term (by decide) _), ?_⟩
  rw [oddFactor_eq]
  simp only [centralDiagonal, t, β, z, map_sub, map_pow, map_mul, map_neg, map_ofNat, map_natCast]
  linear_combination 2 * (O : A) * C (b : ZMod 16) * C (er : ZMod 16) ^ 2 * X ^ 6 * sixteen_zero

private theorem inverseSquares_difference (er : ℤ) :
    ∃ E : A, Supported K₀₁ E ∧ inverseOdd er ^ 2 = inverseOdd (-er) ^ 2 + C 8 * E := by
  refine ⟨C (er : ZMod 16) * X, ?_, ?_⟩
  · simpa using supported_pow_term (s := K₀₁) (j := 1) (by decide) (er : ZMod 16)
  · simp only [inverseOdd_sq, Int.cast_neg, map_neg, map_ofNat]
    ring

/-- Glue two blocks of length `m+1` around the center. The right block data
are supplied in reversed order, and the two incident edges are separate. -/
def joinedSchur (m : ℕ) (dl wl dr wr : ℕ → A) (cen bl br : A) : A :=
  let d := fun j => if j ≤ m then dl j else if j = m + 1 then cen else dr (2 * m + 2 - j)
  let w := fun j => if j < m then wl j else if j = m then bl
    else if j = m + 1 then br else wr (2 * m + 1 - j)
  interval d w 0 (m + 2 + (m + 1))

theorem joinedSchur_expand (m : ℕ) (dl wl dr wr : ℕ → A) (cen bl br : A) :
    joinedSchur m dl wl dr wr cen bl br =
      cen * interval dl wl 0 (m + 1) * interval dr wr 0 (m + 1) +
      bl * interval dl wl 0 m * interval dr wr 0 (m + 1) +
      br * interval dl wl 0 (m + 1) * interval dr wr 0 m := by
  unfold joinedSchur
  let d := fun j => if j ≤ m then dl j else if j = m + 1 then cen else dr (2 * m + 2 - j)
  let w := fun j => if j < m then wl j else if j = m then bl
    else if j = m + 1 then br else wr (2 * m + 1 - j)
  change interval d w 0 _ = _
  have hd (i : ℕ) (hi : i ≤ m) : d (m + 2 + i) = dr (m - i) := by
    simp [d, show ¬ m + 2 + i ≤ m by omega, show m + 2 + i ≠ m + 1 by omega,
      show 2 * m + 2 - (m + 2 + i) = m - i by omega]
  have hw (i : ℕ) (hi : i < m) : w (m + 2 + i) = wr (m - 1 - i) := by
    simp [w, show ¬ m + 2 + i < m by omega, show m + 2 + i ≠ m by omega,
      show m + 2 + i ≠ m + 1 by omega, show 2 * m + 1 - (m + 2 + i) = m - 1 - i by omega]
  rw [reflected_center_expansion d w dr wr m hd hw]
  have eqLeft (k : ℕ) (hk : k ≤ m + 1) : interval d w 0 k = interval dl wl 0 k := by
    apply interval_congr_local
    · intro j hj
      simp [d, show j ≤ m by omega]
    · intro j hj
      simp [w, show j < m by omega]
  rw [eqLeft (m + 1) (by omega), eqLeft m (by omega)]
  simp [d, w, show ¬ m + 1 ≤ m by omega, show ¬ m + 1 < m by omega]

/-- The post-elimination continuant in (7) with the explicit paired data
of (6). `s` is the first incident product at each left even site.
`eps` is the odd diagonal divided by two, and `a` is the corresponding
even diagonal divided by two. `b` is the common central reduced edge product. -/
def schurPolynomial (n O : ℕ) (s eps a : ℕ → ℤ) (b : ℤ) : A :=
  let p := pairedEdge s
  let g := -(s (2 * n)) * b
  let er := eps (2 * n + 1)
  oddFactor O * joinedSchur (2 * n) (leftDiagonal s eps a) (blockEdge p eps)
    (rightDiagonal s eps a) (blockEdge p (fun i => -eps i)) (centralDiagonal b er)
    (-C (g : ZMod 16) * X ^ 4 * inverseOdd er ^ 2)
    (C (g : ZMod 16) * X ^ 4 * inverseOdd (-er) ^ 2)

/-- Equations (7)–(10) for the explicit post-elimination Schur data.
The reflection condition on `s` is for the left half's paired products.
Odd diagonals are anti-reflected across the left half's midpoint, and
even diagonals are anti-reflected except at that midpoint. -/
theorem schurPolynomial_coefficient (D : ℤ[X]) (n e O : ℕ) (s eps a : ℕ → ℤ) (b : ℤ)
    (hn : n + 1 = 2 ^ e) (hnpos : 0 < n)
    (hsign : ∀ j ≤ 2 * n, s j = 1 ∨ s j = -1)
    (hs : ∀ j < n, s (2 * n - j) = -s j)
    (hε : ∀ j < n + 1, eps (2 * n + 1 - j) = -eps j)
    (ha : ∀ j < n, a (2 * n - j) = -a j)
    (hD : D.map (Int.castRingHom (ZMod 16)) = schurPolynomial n O s eps a b) :
    ∀ d, 0 < d → (D.coeff (4 * d + 3) : ZMod 16) =
      -4 * ((schurDeletionSum (pairedEdge s) (pairedEdge s (n - 1)) n (xi s eps)).coeff d : ZMod 16) := by
  let p := pairedEdge s
  let b₀ := p (n - 1)
  let p' := centered p b₀ n
  let er := eps (2 * n + 1)
  have hp (i : ℕ) (hi : i + 1 < n) : p i = 1 ∨ p i = -1 :=
    pairedEdge_sign s i (hsign _ (by omega)) (hsign _ (by omega))
  have hb₀ : b₀ = 1 ∨ b₀ = -1 :=
    pairedEdge_sign s _ (hsign _ (by omega)) (hsign _ (by omega))
  obtain ⟨tail, ht, hfc⟩ := oddFactor_mul_center O b er
  apply coefficient_expansion D p a (xi s eps) b₀ n e (diagonalRemainder s eps)
    (edgeRemainder p' eps) (diagonalDifference s eps) (edgeDifference p' eps)
    (oddFactor O) (centralDiagonal b er) (inverseOdd er ^ 2) (inverseOdd (-er) ^ 2)
    tail ((-(s (2 * n)) * b : ℤ) : ZMod 16) (-(b : ZMod 16)) hn hp hb₀ ha
    (xi_reflect s eps n hs hε) (xi_center_even s eps n hε)
    (diagonalRemainder_supported s eps) (edgeRemainder_supported p' eps)
    (diagonalDifference_supported s eps) (edgeDifference_supported p' eps)
    ?_ ?_ ?_ (inverseSquares_difference er) hfc ht ?_
  · rw [oddFactor_eq]
    simp only [map_ofNat]
    linear_combination (-2 * (O : A) * X ^ 2) * sixteen_zero
  · simp only [centralDiagonal, map_ofNat]
    linear_combination (-C (b : ZMod 16) * X ^ 2 -
      4 * C (b : ZMod 16) * C (er : ZMod 16) ^ 2 * X ^ 4) * sixteen_zero
  · simp only [inverseOdd_sq, map_ofNat]
    linear_combination (2 * C (er : ZMod 16) * X + 6 * C (er : ZMod 16) ^ 2 * X ^ 2) * sixteen_zero
  · have hL (l : ℕ) (hl : l ≤ 2 * n + 1) :
        interval (leftDiagonal s eps a) (blockEdge p eps) 0 l =
        interval (leftDiagonal s eps a) (blockEdge p' eps) 0 l := by
      apply interval_congr_local _ _ _ _ _ _ (by simp)
      intro j hj
      simp only [zero_add, blockEdge, baseEdge]
      have he : p j = p' j := pairedEdge_eq_centered s n j (by omega) hs
      rw [he]
    have hR (l : ℕ) (hl : l ≤ 2 * n + 1) :
        interval (rightDiagonal s eps a) (blockEdge p (fun i => -eps i)) 0 l =
        interval (rightDiagonal s eps a) (blockEdge p' (fun i => -eps i)) 0 l := by
      apply interval_congr_local _ _ _ _ _ _ (by simp)
      intro j hj
      simp only [zero_add, blockEdge, baseEdge]
      have he : p j = p' j := pairedEdge_eq_centered s n j (by omega) hs
      rw [he]
    rw [hD, schurPolynomial, joinedSchur_expand, hL _ (by omega), hL _ (by omega),
      hR _ (by omega), hR _ (by omega)]
    let d (i : ℕ) := (1 : A) + C 2 * diagonalTerm a (xi s eps) i + C 2 ^ 2 * diagonalRemainder s eps i
    let w (i : ℕ) := baseEdge p' i + C 2 ^ 2 * edgeRemainder p' eps i
    have hdL : leftDiagonal s eps a = d := funext (leftDiagonal_eq s eps a)
    have hwL : blockEdge p' eps = w := funext (blockEdge_eq p' eps)
    have hdR : rightDiagonal s eps a = fun i => d i + C 8 * diagonalDifference s eps i := by
      funext i
      rw [rightDiagonal_eq, hdL]
    have hwR : blockEdge p' (fun i => -eps i) = fun i => w i + C 8 * edgeDifference p' eps i := by
      funext i
      rw [blockEdge_reflect, hwL]
    rw [hdR, hwR, hdL, hwL]
    dsimp only [d, w, er, p']
    ring

/-- Equation (5) via the arithmetic continuation, applied to the explicit
reflected Schur polynomial from equations (7)–(10). -/
theorem mod16Identity_of_schurPolynomial (D : ℤ[X]) (n e O : ℕ) (s eps a : ℕ → ℤ) (b : ℤ)
    (hn : n + 1 = 2 ^ e) (hnpos : 0 < n)
    (hsign : ∀ j ≤ 2 * n, s j = 1 ∨ s j = -1)
    (hs : ∀ j < n, s (2 * n - j) = -s j)
    (hε : ∀ j < n + 1, eps (2 * n + 1 - j) = -eps j)
    (ha : ∀ j < n, a (2 * n - j) = -a j)
    (hD : D.map (Int.castRingHom (ZMod 16)) = schurPolynomial n O s eps a b) :
    Mod16Identity D (n + 1) eps := by
  apply mod16Identity_of_schur_expansion (pairedEdge s) (pairedEdge s (n - 1)) (xi s eps) eps hn
  · intro i hi
    exact pairedEdge_sign s i (hsign _ (by omega)) (hsign _ (by omega))
  · exact pairedEdge_sign s _ (hsign _ (by omega)) (hsign _ (by omega))
  · intro j hj
    exact xi_parity s eps j (hsign _ (by omega))
  · exact xi_reflect s eps n hs hε
  · exact xi_center_even s eps n hε
  · exact schurPolynomial_coefficient D n e O s eps a b hn hnpos hsign hs hε ha hD

end ConcreteSchur


section OddElimination

variable {R : Type*} [CommRing R]

/-- Alternating odd pivots and even sites, indexed from zero. `a k` joins
pivot `k` to site `k`, and `b k` joins site `k` to pivot `k+1`.
The edge data include the determinant sign. -/
def alternating (u v a b : ℕ → R) (m : ℕ) : R :=
  interval (fun i => if i % 2 = 0 then u (i / 2) else v (i / 2))
    (fun i => if i % 2 = 0 then a (i / 2) else b (i / 2)) 0 (2 * m + 1)

/-- Simultaneous odd-site elimination for a continuant with unit pivots.
In characteristic 16 the pivots `1-2 eps X` use `inverseOdd`. -/
theorem alternating_eq_schur (u v a b inv : ℕ → R) (m : ℕ)
    (hi : ∀ i, u i * inv i = 1) :
    alternating u v a b m =
      (∏ k ∈ Finset.range (m + 1), u k) *
      interval (fun k => v k + a k * inv k + b k * inv (k + 1))
        (fun k => -(b k * a (k + 1)) * inv (k + 1) ^ 2) 0 m := by
  let d (i : ℕ) := if i % 2 = 0 then u (i / 2) else v (i / 2)
  let z (i : ℕ) := if i % 2 = 0 then a (i / 2) else b (i / 2)
  let K := interval d z 0
  let E (k : ℕ) := v k + a k * inv k + b k * inv (k + 1)
  let W (k : ℕ) := -(b k * a (k + 1)) * inv (k + 1) ^ 2
  let J := interval E W 0
  let P (m : ℕ) := ∏ k ∈ Finset.range (m + 1), u k
  have hd0 (k : ℕ) : d (2 * k) = u k := by
    simp [d, show (2 * k) % 2 = 0 by omega, show (2 * k) / 2 = k by omega]
  have hd1 (k : ℕ) : d (2 * k + 1) = v k := by
    simp [d, show (2 * k + 1) / 2 = k by omega]
  have hz0 (k : ℕ) : z (2 * k) = a k := by
    simp [z, show (2 * k) % 2 = 0 by omega, show (2 * k) / 2 = k by omega]
  have hz1 (k : ℕ) : z (2 * k + 1) = b k := by
    simp [z, show (2 * k + 1) / 2 = k by omega]
  have hodd (k : ℕ) : K (2 * (k + 1) + 1) =
      u (k + 1) * K (2 * k + 2) + b k * K (2 * k + 1) := by
    unfold K
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, interval_right]
    simp only [zero_add, show (2 * k + 1) + 1 = 2 * (k + 1) by omega, hd0, hz1]
  have heven (k : ℕ) : K (2 * k + 2) =
      v k * K (2 * k + 1) + a k * K (2 * k) := by
    unfold K
    rw [interval_right]
    simp only [zero_add, hd1, hz0]
  have hprod (k : ℕ) : P (k + 1) = P k * u (k + 1) := Finset.prod_range_succ _ _
  change K (2 * m + 1) = P m * J m
  induction m using Nat.twoStepInduction with
  | zero =>
      change d 0 = _
      rw [show d 0 = u 0 from hd0 0]
      simp [P, J]
  | one =>
      have hK₀ : K 1 = u 0 := hd0 0
      have hK₁ : K 0 = 1 := rfl
      rw [hodd 0, heven 0, hK₀, hK₁, hprod 0]
      simp only [P, Finset.prod_range_one, J, interval_one, E, zero_add, mul_one]
      linear_combination (-u 1 * a 0) * hi 0 + (-u 0 * b 0) * hi 1
  | more k hk hk₁ =>
      have ht : K (2 * (k + 1)) =
          inv (k + 1) * (K (2 * (k + 1) + 1) - b k * K (2 * k + 1)) := by
        rw [hodd k, add_sub_cancel_right, ← mul_assoc, mul_comm (inv (k + 1)), hi, one_mul]
        congr 1
      rw [hodd (k + 1), heven (k + 1), ht, hk, hk₁, hprod (k + 1), hprod k]
      have hJ : J (k + 2) = E (k + 1) * J (k + 1) + W k * J k := by
        simpa only [zero_add] using interval_right E W 0 k
      rw [hJ]
      simp only [E, W]
      linear_combination
        (-b (k + 1) * (P k * u (k + 1) * J (k + 1))) * hi (k + 2) +
        (u (k + 2) * b k * a (k + 1) * inv (k + 1) * P k * J k) * hi (k + 1)

end OddElimination

section ReducedPath

open BlattnerMod16
local notation "A" => Polynomial (ZMod 16)

/-- Reflection of the reduced odd diagonals across the even central site. -/
def reflectedOdd (m : ℕ) (eps : ℕ → ℤ) (j : ℕ) : ℤ :=
  if j ≤ m then eps j else -eps (2 * m + 1 - j)

private def reflectedEven (m : ℕ) (a : ℕ → ℤ) (j : ℕ) : ℤ :=
  if j < m then a j else if j = m then 0 else a (2 * m - j)

private def firstProduct (m : ℕ) (s : ℕ → ℤ) (b : ℤ) (j : ℕ) : ℤ :=
  if j < m then s j else if j = m then b else s (2 * m - j)

private def secondProduct (m : ℕ) (s : ℕ → ℤ) (b : ℤ) (j : ℕ) : ℤ :=
  if j < m then -s j else if j = m then b else -s (2 * m - j)

private def pivot (e : ℤ) : A := 1 - 2 * C (e : ZMod 16) * X
private def signedProduct (b : ℤ) : A := -C (b : ZMod 16) * X ^ 2

/-- The reduced path continuant (det(I-xE)) with the globally reflected
diagonals and paired edge products, before odd-site elimination. In the
paper (m=G-1=2n+1) is the size of either outside even Schur block. -/
def reducedPolynomial (n : ℕ) (s eps a : ℕ → ℤ) (b : ℤ) : A :=
  let m := 2 * n + 1
  alternating (fun j => pivot (reflectedOdd m eps j)) (fun j => pivot (reflectedEven m a j))
    (fun j => signedProduct (firstProduct m s b j)) (fun j => signedProduct (secondProduct m s b j))
    (2 * m + 1)

private theorem paired_pivot_product (m : ℕ) (eps : ℕ → ℤ)
    (hε : ∀ j < m + 1, eps j = 0 ∨ eps j = 1 ∨ eps j = -1) :
    (∏ j ∈ Finset.range (2 * m + 1 + 1), pivot (reflectedOdd m eps j)) =
      oddFactor ((Finset.range (m + 1)).filter (fun j => eps j ≠ 0)).card := by
  let f (j : ℕ) := pivot (eps j)
  let g (j : ℕ) := pivot (-eps j)
  rw [show 2 * m + 1 + 1 = m + 1 + (m + 1) by omega, Finset.prod_range_add]
  have h₁ : ∏ j ∈ Finset.range (m + 1), pivot (reflectedOdd m eps j) =
      ∏ j ∈ Finset.range (m + 1), f j := by
    apply Finset.prod_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    simp [reflectedOdd, f, show j ≤ m by omega]
  have h₂ : ∏ j ∈ Finset.range (m + 1), pivot (reflectedOdd m eps (m + 1 + j)) =
      ∏ j ∈ Finset.range (m + 1), g j := by
    rw [← Finset.prod_range_reflect g (m + 1)]
    apply Finset.prod_congr rfl
    intro j hj
    simp [reflectedOdd, g, show ¬ m + 1 + j ≤ m by omega,
      show 2 * m + 1 - (m + 1 + j) = m + 1 - 1 - j by omega]
  rw [h₁, h₂, ← Finset.prod_mul_distrib, oddFactor, ← Finset.prod_const, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro j hj
  have pair (e : ℤ) : pivot e * pivot (-e) = 1 - 4 * C (e : ZMod 16) ^ 2 * X ^ 2 := by
    simp only [pivot, Int.cast_neg, map_neg]
    ring
  change pivot (eps j) * pivot (-eps j) = _
  rw [pair]
  rcases hε j (Finset.mem_range.mp hj) with h | h | h <;> simp [h]

private theorem centralPivot_eq (b er : ℤ) :
    1 + signedProduct b * inverseOdd er + signedProduct b * inverseOdd (-er) =
      centralDiagonal b er := by
  simp only [signedProduct, inverseOdd, centralDiagonal, Int.cast_neg, map_neg]
  ring

/-- Equations (6) and (7) for the reduced reflected path. The eliminated
pivot product is the odd-defect factor with its actual count. -/
theorem reducedPolynomial_eq_schurPolynomial (n : ℕ) (s eps a : ℕ → ℤ) (b : ℤ)
    (hε : ∀ j < 2 * (n + 1), eps j = 0 ∨ eps j = 1 ∨ eps j = -1) :
    reducedPolynomial n s eps a b = schurPolynomial n (oddDefectCount (n + 1) eps) s eps a b := by
  let m := 2 * n + 1
  let u := fun j => pivot (reflectedOdd m eps j)
  let v := fun j => pivot (reflectedEven m a j)
  let l := fun j => signedProduct (firstProduct m s b j)
  let r := fun j => signedProduct (secondProduct m s b j)
  let inv := fun j => inverseOdd (reflectedOdd m eps j)
  let ds := fun j => v j + l j * inv j + r j * inv (j + 1)
  let ws := fun j => -(r j * l (j + 1)) * inv (j + 1) ^ 2
  have hInv (j : ℕ) : u j * inv j = 1 := inverseOdd_mul (reflectedOdd m eps j)
  unfold reducedPolynomial schurPolynomial
  change alternating u v l r (2 * m + 1) = oddFactor _ * joinedSchur _ _ _ _ _ _ _ _
  rw [alternating_eq_schur u v l r inv _ hInv]
  have hFactor : ∏ j ∈ Finset.range (2 * m + 1 + 1), u j = oddFactor (oddDefectCount (n + 1) eps) := by
    have hdim : m + 1 = 2 * (n + 1) := by dsimp [m]; omega
    simpa only [u, hdim, oddDefectCount] using
      paired_pivot_product m eps (fun j hj => hε j (by rwa [hdim] at hj))
  rw [hFactor]
  congr 1
  unfold joinedSchur
  change interval ds ws 0 _ = _
  have hm : m = 2 * n + 1 := rfl
  rw [show 2 * m + 1 = 2 * n + 2 + (2 * n + 1) by omega]
  apply interval_congr_local
  · intro j hj
    simp only [zero_add] at *
    by_cases hl : j < m
    · simp [ds, v, l, r, inv, reflectedOdd, reflectedEven, firstProduct, secondProduct,
        hl, show j ≤ m by omega, show j ≤ 2 * n by omega,
        leftDiagonal, pivot, signedProduct, Int.cast_neg, map_neg]
      ring
    · by_cases hc : j = m
      · subst j
        simp [ds, v, l, r, inv, reflectedOdd, reflectedEven, firstProduct, secondProduct,
          show ¬ m ≤ 2 * n by omega, ← hm, pivot, show 2 * m - m = m by omega,
          centralPivot_eq]
      · simp [ds, v, l, r, inv, reflectedOdd, reflectedEven, firstProduct, secondProduct, hl, hc,
          show ¬ j ≤ m by omega,
          show ¬ j ≤ 2 * n by omega, show j ≠ 2 * n + 1 by omega,
          show 2 * m - j = 2 * (2 * n) + 2 - j by omega,
          show 2 * m + 1 - j = (2 * (2 * n) + 2 - j) + 1 by omega,
          rightDiagonal, pivot, signedProduct, Int.cast_neg, map_neg]
        ring
  · intro j hj
    simp only [zero_add] at *
    by_cases hl : j < 2 * n
    · simp [ws, l, r, inv, reflectedOdd, firstProduct, secondProduct,
        hl, show j < m by omega, show j + 1 < m by omega,
        blockEdge, baseEdge, pairedEdge, signedProduct, Int.cast_neg, Int.cast_mul, map_neg, map_mul]
      ring
    · by_cases hc : j = 2 * n
      · subst j
        simp [ws, l, r, inv, reflectedOdd, firstProduct, secondProduct, hm,
          signedProduct, Int.cast_neg, Int.cast_mul, map_neg, map_mul]
        ring
      · by_cases hc' : j = m
        · subst j
          simp [ws, l, r, inv, reflectedOdd, firstProduct, secondProduct,
            hm, signedProduct,
            Int.cast_neg, Int.cast_mul, map_neg, map_mul]
          simp only [show 2 * (2 * n + 1) - (2 * n + 1 + 1) = 2 * n by omega,
            show 2 * (2 * n + 1) - (2 * n + 1) = 2 * n + 1 by omega]
          ring
        · simp [ws, l, r, inv, reflectedOdd, firstProduct, secondProduct, hl, hc,
            show ¬ j < m by omega, hc', show ¬ j + 1 < m by omega, show j + 1 ≠ m by omega,
            show j ≠ 2 * n + 1 by omega,
            show 2 * m - (j + 1) = 2 * (2 * n) + 1 - j by omega,
            show 2 * m - j = (2 * (2 * n) + 1 - j) + 1 by omega,
            blockEdge, baseEdge, pairedEdge, signedProduct, Int.cast_neg, Int.cast_mul, map_neg, map_mul]
          ring

/-- Equation (5) for the reduced reflected path, by feeding (10) into the
arithmetic continuation. -/
theorem mod16Identity_of_reducedPolynomial (D : ℤ[X]) (n e : ℕ) (s eps a : ℕ → ℤ) (b : ℤ)
    (hn : n + 1 = 2 ^ e) (hnpos : 0 < n)
    (hsign : ∀ j ≤ 2 * n, s j = 1 ∨ s j = -1)
    (hs : ∀ j < n, s (2 * n - j) = -s j)
    (hε : ∀ j < n + 1, eps (2 * n + 1 - j) = -eps j)
    (ha : ∀ j < n, a (2 * n - j) = -a j)
    (hεsign : ∀ j < 2 * (n + 1), eps j = 0 ∨ eps j = 1 ∨ eps j = -1)
    (hD : D.map (Int.castRingHom (ZMod 16)) = reducedPolynomial n s eps a b) :
    Mod16Identity D (n + 1) eps := by
  exact mod16Identity_of_schurPolynomial D n e (oddDefectCount (n + 1) eps) s eps a b
    hn hnpos hsign hs hε ha (hD.trans (reducedPolynomial_eq_schurPolynomial n s eps a b hεsign))

/-- The sparse degree-three conclusion on reduced reflected data. -/
theorem oddDefectCount_eq_zero_of_reducedPolynomial (D : ℤ[X]) (n e N : ℕ)
    (s eps a : ℕ → ℤ) (b : ℤ)
    (hn : n + 1 = 2 ^ e) (hnpos : 0 < n)
    (hsign : ∀ j ≤ 2 * n, s j = 1 ∨ s j = -1)
    (hs : ∀ j < n, s (2 * n - j) = -s j)
    (hε : ∀ j < n + 1, eps (2 * n + 1 - j) = -eps j)
    (ha : ∀ j < n, a (2 * n - j) = -a j)
    (hεsign : ∀ j < 2 * (n + 1), eps j = 0 ∨ eps j = 1 ∨ eps j = -1)
    (hD : D.map (Int.castRingHom (ZMod 16)) = reducedPolynomial n s eps a b)
    (hdeg : D.natDegree ≤ 3) (hcount : oddDefectCount (n + 1) eps ≤ N)
    (hsparse : N ≤ 6) (hsize : 6 < 2 * (n + 1)) :
    oddDefectCount (n + 1) eps = 0 := by
  have href (k : ℕ) (hk : k < n + 1) :
      eps (2 * (n + 1) - 1 - k) = -eps k := by
    rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega]
    exact hε k hk
  exact oddDefectCount_eq_zero_of_mod16 hdeg
    (mod16Identity_of_reducedPolynomial D n e s eps a b hn hnpos hsign hs hε ha hεsign hD)
    href hεsign hcount hsparse hsize

end ReducedPath


end
end BlattnerSchurMod16

end
