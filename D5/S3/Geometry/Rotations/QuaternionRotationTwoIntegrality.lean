/- GID: D5/S3/Geometry/Rotations/QuaternionRotationTwoIntegrality
   generality: G
   mirror-B: D5/B/S3/Geometry/Rotations/QuaternionRotationTwoIntegrality
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Integer quaternion rotation numerators share the power of two of the norm. -/

module

public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The rotation of an integer quaternion is integral at 2

Source: https://github.com/the-omega-institute/trureturing-books/issues/10592 .

For integers `a, b, c, d` let `N = a² + b² + c² + d²`. The rotation `v ↦ q v q⁻¹` of
`q = a + b i + c j + d k`, multiplied by `N`, has the integer matrix `rotNum a b c d`. If
`8 ∣ N`, then all four components are even, so a quaternion whose components are not all even
has `N` divisible by at most `4`. For every `k` and every row, and likewise every column,
`2 ^ k` divides `N` exactly when it divides the three numerators in that row or column. So the
power of two in `N` is the least power of two among the numerators of any single row or column,
and every entry of the rotation matrix `rotNum a b c d / N` has odd denominator in lowest terms.

The forward direction is a descent. Squares are `0`, `1` or `4` modulo `8`, and odd squares are
`1`. Hence `4 ∣ N` forces all four components to have one parity, which gives the cases `2 ∣ N`
and `4 ∣ N`, and `8 ∣ N` forces them all to be even. Halving the components then divides `N` and
every numerator by `4`. The converse holds because the squares in each row and in each column sum
to `N²`. A diagonal version is false: `a = b = c = d = 1` gives `N = 4` and a zero diagonal. -/

public section

set_option autoImplicit false

namespace D5.S3.Geometry.Rotations.QuaternionRotationTwoIntegrality

/-- The squared norm `a² + b² + c² + d²` of the integer quaternion `a + b i + c j + d k`. -/
def normSq (a b c d : ℤ) : ℤ := a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2

/-- The rotation matrix of `a + b i + c j + d k` multiplied by its squared norm. -/
def rotNum (a b c d : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2, 2 * (b * c - a * d), 2 * (b * d + a * c);
     2 * (b * c + a * d), a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2, 2 * (c * d - a * b);
     2 * (b * d - a * c), 2 * (c * d + a * b), a ^ 2 - b ^ 2 - c ^ 2 + d ^ 2]

private theorem sq_emod_four (x : ℤ) : x ^ 2 % 4 = x % 2 := by
  have h : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  have e : x ^ 2 % 4 = (x % 4) ^ 2 % 4 := by rw [pow_two, pow_two, Int.mul_emod]
  rcases h with h | h | h | h <;> rw [e, h] <;> omega

private theorem sq_emod_eight_of_odd (x : ℤ) (hx : x % 2 = 1) : x ^ 2 % 8 = 1 := by
  have h : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
  have e : x ^ 2 % 8 = (x % 8) ^ 2 % 8 := by rw [pow_two, pow_two, Int.mul_emod]
  rcases h with h | h | h | h <;> rw [e, h] <;> norm_num

private theorem mul_emod_two (x y : ℤ) (hx : x % 2 = y % 2) : (x * y) % 2 = x % 2 := by
  have h : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rw [Int.mul_emod, ← hx]
  rcases h with h | h <;> rw [h] <;> norm_num

/-- If `4 ∣ N`, the four components have one parity. -/
private theorem parity_of_four_dvd {a b c d : ℤ} (h : 4 ∣ normSq a b c d) :
    b % 2 = a % 2 ∧ c % 2 = a % 2 ∧ d % 2 = a % 2 := by
  unfold normSq at h
  have := sq_emod_four a
  have := sq_emod_four b
  have := sq_emod_four c
  have := sq_emod_four d
  omega

/-- **Eight forces even components.** If `8` divides `a² + b² + c² + d²`, then `a`, `b`, `c`
and `d` are all even. -/
theorem two_dvd_of_eight_dvd_normSq {a b c d : ℤ} (h : 8 ∣ normSq a b c d) :
    2 ∣ a ∧ 2 ∣ b ∧ 2 ∣ c ∧ 2 ∣ d := by
  obtain ⟨hb, hc, hd⟩ := parity_of_four_dvd (dvd_trans (by norm_num) h)
  by_cases ha : a % 2 = 1
  · exfalso
    unfold normSq at h
    have := sq_emod_eight_of_odd a ha
    have := sq_emod_eight_of_odd b (hb.trans ha)
    have := sq_emod_eight_of_odd c (hc.trans ha)
    have := sq_emod_eight_of_odd d (hd.trans ha)
    omega
  · omega

private theorem diag_zero (a b c d : ℤ) :
    a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2 = normSq a b c d - 2 * (c ^ 2 + d ^ 2) := by
  unfold normSq; ring

private theorem diag_one (a b c d : ℤ) :
    a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2 = normSq a b c d - 2 * (b ^ 2 + d ^ 2) := by
  unfold normSq; ring

private theorem diag_two (a b c d : ℤ) :
    a ^ 2 - b ^ 2 - c ^ 2 + d ^ 2 = normSq a b c d - 2 * (b ^ 2 + c ^ 2) := by
  unfold normSq; ring

/-- A property of all nine entries, given entry by entry. -/
private theorem rotNum_cases (a b c d : ℤ) (P : ℤ → Prop)
    (h0 : P (a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2)) (h1 : P (a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2))
    (h2 : P (a ^ 2 - b ^ 2 - c ^ 2 + d ^ 2))
    (hbc : P (2 * (b * c - a * d))) (hbd : P (2 * (b * d + a * c)))
    (hbc' : P (2 * (b * c + a * d))) (hcd : P (2 * (c * d - a * b)))
    (hbd' : P (2 * (b * d - a * c))) (hcd' : P (2 * (c * d + a * b))) :
    ∀ i j, P (rotNum a b c d i j) := by
  intro i j
  fin_cases i <;> fin_cases j
  exacts [h0, hbc, hbd, hbc', h1, hcd, hbd', hcd', h2]

/-- `2 ∣ N` gives `2` dividing every numerator. -/
private theorem two_dvd_rotNum {a b c d : ℤ} (h : 2 ∣ normSq a b c d) :
    ∀ i j, 2 ∣ rotNum a b c d i j := by
  apply rotNum_cases a b c d (2 ∣ ·)
  · rw [diag_zero]; exact dvd_sub h (dvd_mul_right _ _)
  · rw [diag_one]; exact dvd_sub h (dvd_mul_right _ _)
  · rw [diag_two]; exact dvd_sub h (dvd_mul_right _ _)
  all_goals exact dvd_mul_right _ _

private theorem four_dvd_two_mul {x : ℤ} (hx : x % 2 = 0) : 4 ∣ 2 * x := by
  obtain ⟨y, rfl⟩ := Int.dvd_of_emod_eq_zero hx
  exact ⟨y, by ring⟩

private theorem sub_even {x y : ℤ} (h : x % 2 = y % 2) : (x - y) % 2 = 0 := by omega

private theorem add_even {x y : ℤ} (h : x % 2 = y % 2) : (x + y) % 2 = 0 := by omega

private theorem sq_add_sq_even {x y : ℤ} (h : x % 2 = y % 2) : (x ^ 2 + y ^ 2) % 2 = 0 := by
  have hx := sq_emod_four x
  have hy := sq_emod_four y
  omega

/-- Two products of components with one common parity have the same parity. -/
private theorem mul_parity {w x y z : ℤ} (hw : w % 2 = y % 2) (hx : x % 2 = y % 2)
    (hz : z % 2 = y % 2) : (w * x) % 2 = (y * z) % 2 := by
  rw [mul_emod_two w x (hw.trans hx.symm), mul_emod_two y z hz.symm, hw]

/-- `4 ∣ N` gives `4` dividing every numerator. -/
private theorem four_dvd_rotNum {a b c d : ℤ} (h : 4 ∣ normSq a b c d) :
    ∀ i j, 4 ∣ rotNum a b c d i j := by
  obtain ⟨hb, hc, hd⟩ := parity_of_four_dvd h
  apply rotNum_cases a b c d (4 ∣ ·)
  · rw [diag_zero]; exact dvd_sub h (four_dvd_two_mul (sq_add_sq_even (hc.trans hd.symm)))
  · rw [diag_one]; exact dvd_sub h (four_dvd_two_mul (sq_add_sq_even (hb.trans hd.symm)))
  · rw [diag_two]; exact dvd_sub h (four_dvd_two_mul (sq_add_sq_even (hb.trans hc.symm)))
  · exact four_dvd_two_mul (sub_even (mul_parity hb hc hd))
  · exact four_dvd_two_mul (add_even (mul_parity hb hd hc))
  · exact four_dvd_two_mul (add_even (mul_parity hb hc hd))
  · exact four_dvd_two_mul (sub_even (mul_parity hc hd hb))
  · exact four_dvd_two_mul (sub_even (mul_parity hb hd hc))
  · exact four_dvd_two_mul (add_even (mul_parity hc hd hb))

/-- Doubling the four components multiplies the norm by `4`. -/
private theorem halve_normSq (a b c d : ℤ) :
    normSq (2 * a) (2 * b) (2 * c) (2 * d) = 4 * normSq a b c d := by
  unfold normSq; ring

/-- Doubling the four components multiplies every numerator by `4`. -/
private theorem halve_rotNum (a b c d : ℤ) (k : ℕ) (h : ∀ i j, 2 ^ k ∣ rotNum a b c d i j) :
    ∀ i j, 2 ^ (k + 2) ∣ rotNum (2 * a) (2 * b) (2 * c) (2 * d) i j := by
  have e : (2 : ℤ) ^ (k + 2) = 2 ^ k * 4 := by rw [pow_add]; norm_num
  have m : ∀ x y : ℤ, 2 ^ k ∣ x → y = x * 4 → 2 ^ (k + 2) ∣ y := by
    rintro x y hx rfl; rw [e]; exact mul_dvd_mul_right hx 4
  apply rotNum_cases (2 * a) (2 * b) (2 * c) (2 * d) (2 ^ (k + 2) ∣ ·)
  · exact m (a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2) _ (h 0 0) (by ring)
  · exact m (a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2) _ (h 1 1) (by ring)
  · exact m (a ^ 2 - b ^ 2 - c ^ 2 + d ^ 2) _ (h 2 2) (by ring)
  · exact m (2 * (b * c - a * d)) _ (h 0 1) (by ring)
  · exact m (2 * (b * d + a * c)) _ (h 0 2) (by ring)
  · exact m (2 * (b * c + a * d)) _ (h 1 0) (by ring)
  · exact m (2 * (c * d - a * b)) _ (h 1 2) (by ring)
  · exact m (2 * (b * d - a * c)) _ (h 2 0) (by ring)
  · exact m (2 * (c * d + a * b)) _ (h 2 1) (by ring)

private theorem forward (k : ℕ) :
    ∀ a b c d : ℤ, 2 ^ k ∣ normSq a b c d → ∀ i j, 2 ^ k ∣ rotNum a b c d i j := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro a b c d h
    match k, ih, h with
    | 0, _, _ => intro i j; exact one_dvd _
    | 1, _, h => exact two_dvd_rotNum (by simpa using h)
    | 2, _, h => exact four_dvd_rotNum (by simpa using h)
    | m + 3, ih, h =>
      have e : (2 : ℤ) ^ (m + 3) = 4 * 2 ^ (m + 1) := by rw [pow_add, pow_add]; ring
      have h8 : 8 ∣ normSq a b c d :=
        dvd_trans ⟨2 ^ m, by rw [pow_add]; norm_num; ring⟩ h
      obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩, ⟨c', rfl⟩, ⟨d', rfl⟩⟩ := two_dvd_of_eight_dvd_normSq h8
      rw [halve_normSq, e] at h
      have h' := Int.dvd_of_mul_dvd_mul_left (by norm_num) h
      exact halve_rotNum a' b' c' d' (m + 1) (ih (m + 1) (by omega) a' b' c' d' h')

private theorem row_sq_sum (a b c d : ℤ) (i : Fin 3) :
    normSq a b c d ^ 2 =
      rotNum a b c d i 0 ^ 2 + rotNum a b c d i 1 ^ 2 + rotNum a b c d i 2 ^ 2 := by
  fin_cases i <;> simp [rotNum, normSq] <;> ring

private theorem col_sq_sum (a b c d : ℤ) (j : Fin 3) :
    normSq a b c d ^ 2 =
      rotNum a b c d 0 j ^ 2 + rotNum a b c d 1 j ^ 2 + rotNum a b c d 2 j ^ 2 := by
  fin_cases j <;> simp [rotNum, normSq] <;> ring

private theorem dvd_of_sq_sum {n x y z : ℤ} (k : ℕ) (hn : n ^ 2 = x ^ 2 + y ^ 2 + z ^ 2)
    (hx : 2 ^ k ∣ x) (hy : 2 ^ k ∣ y) (hz : 2 ^ k ∣ z) : 2 ^ k ∣ n := by
  have hsq : ((2 : ℤ) ^ k) ^ 2 ∣ n ^ 2 := by
    rw [hn]
    exact dvd_add (dvd_add (pow_dvd_pow_of_dvd hx 2) (pow_dvd_pow_of_dvd hy 2))
      (pow_dvd_pow_of_dvd hz 2)
  exact (Int.pow_dvd_pow_iff two_ne_zero).mp hsq

/-- **Each row of the rotation numerators is integral at 2.** For every `k` and every row
`i`, `2 ^ k` divides `a² + b² + c² + d²` exactly when it divides the three entries of row `i`
of `rotNum a b c d`. -/
theorem two_pow_dvd_normSq_iff_row (a b c d : ℤ) (k : ℕ) (i : Fin 3) :
    2 ^ k ∣ normSq a b c d ↔ ∀ j, 2 ^ k ∣ rotNum a b c d i j :=
  ⟨fun h j => forward k a b c d h i j,
    fun h => dvd_of_sq_sum k (row_sq_sum a b c d i) (h 0) (h 1) (h 2)⟩

/-- **Each column of the rotation numerators is integral at 2.** For every `k` and every
column `j`, `2 ^ k` divides `a² + b² + c² + d²` exactly when it divides the three entries of
column `j` of `rotNum a b c d`. -/
theorem two_pow_dvd_normSq_iff_col (a b c d : ℤ) (k : ℕ) (j : Fin 3) :
    2 ^ k ∣ normSq a b c d ↔ ∀ i, 2 ^ k ∣ rotNum a b c d i j :=
  ⟨fun h i => forward k a b c d h i j,
    fun h => dvd_of_sq_sum k (col_sq_sum a b c d j) (h 0) (h 1) (h 2)⟩

end D5.S3.Geometry.Rotations.QuaternionRotationTwoIntegrality
