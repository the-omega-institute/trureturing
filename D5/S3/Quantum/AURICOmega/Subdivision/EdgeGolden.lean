/- GID: D5/S3/Quantum/AURICOmega/Subdivision/EdgeGolden
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Subdivision/EdgeGolden
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: For a root lam of X^2 + X - 1 in a field of characteristic zero and the positive root lam0 of the same polynomial in a linearly ordered field, every vertex of the edge subdivision with constant lam is a + b lam with rational a and b, and a + b lam is a vertex exactly when a + b lam0 is positive. -/

import D5.S3.Quantum.AURICOmega.Subdivision.EdgeSubdivision
import Mathlib.Tactic.LinearCombination

/-!
Fix a root `lam` of `X ^ 2 + X - 1` in a field of characteristic zero and the positive root `lam₀`
of the same polynomial in a linearly ordered field. The vertices of the edge subdivision with
constant `lam` all have the form `a + b * lam` with rational `a` and `b`, and such an element is a
vertex exactly when the matching element `a + b * lam₀` of the ordered field is positive.

The proof works in the coordinates `(a, b)` of `a + b * lam`. The norm form `u ^ 2 - u * v - v ^ 2`
is the product of `u + v * lam` and its conjugate `u - v - v * lam`; over the integers it vanishes
only at `(0, 0)` (a zero forces both entries to be even), so over the rationals the coordinates of
an element are unique and an element with nonzero coordinates is invertible. Products and inverses
are computed in coordinates, and an induction on vertices carries a pair of coordinates whose
model value `a + b * lam₀` is positive. Conversely a quotient of two elements with integer
coordinates and positive model values is read back one step at a time: the larger model value is
reduced by the smaller one, which is a right step or a left step of the subdivision, until the two
values agree and the quotient is `1`. The sum of the model values drops by `lam₀ ^ 2` times the
smaller value, a common bound `H` on the conjugates and their difference is preserved, and the
smaller value times its conjugate is a nonzero integer, so the sum drops by at least
`lam₀ ^ 2 / H`; an explicit natural number bound taken from the coordinates ends the descent
without any Archimedean hypothesis on the ordered field.
-/

namespace D5.S3.Quantum.AURICOmega.Subdivision.EdgeGolden

open D5.S3.Quantum.AURICOmega.Subdivision.EdgeSubdivision

/-- The integer form `u ^ 2 - u * v - v ^ 2` vanishes only at `(0, 0)`, by descent on
`|u| + |v|`: a zero forces both entries to be even. -/
private theorem int_norm_aux : ∀ (k : ℕ) (u v : ℤ), |u| + |v| ≤ k →
    u ^ 2 - u * v - v ^ 2 = 0 → u = 0 ∧ v = 0
  | 0, u, v, hk, _ => by
    have hu := abs_nonneg u
    have hv := abs_nonneg v
    push_cast at hk
    exact ⟨abs_eq_zero.mp (le_antisymm (by linarith) hu),
      abs_eq_zero.mp (le_antisymm (by linarith) hv)⟩
  | k + 1, u, v, hk, hN => by
    obtain ⟨a, rfl | rfl⟩ := u.even_or_odd'
    · obtain ⟨b, rfl | rfl⟩ := v.even_or_odd'
      · have h4 : 4 * (a ^ 2 - a * b - b ^ 2) = 0 := by linear_combination hN
        have h' : a ^ 2 - a * b - b ^ 2 = 0 := (mul_eq_zero.mp h4).resolve_left (by norm_num)
        rw [abs_mul, abs_mul, abs_two] at hk
        push_cast at hk
        have ha := abs_nonneg a
        have hb := abs_nonneg b
        have hk' : |a| + |b| ≤ (k : ℤ) := by omega
        obtain ⟨rfl, rfl⟩ := int_norm_aux k a b hk' h'
        simp
      · have : (2 : ℤ) ∣ 1 :=
          ⟨2 * a ^ 2 - 2 * a * b - a - 2 * b ^ 2 - 2 * b, by linear_combination -hN⟩
        omega
    · obtain ⟨b, rfl | rfl⟩ := v.even_or_odd'
      · have : (2 : ℤ) ∣ 1 :=
          ⟨-(2 * a ^ 2 + 2 * a - 2 * a * b - b - 2 * b ^ 2), by linear_combination hN⟩
        omega
      · have : (2 : ℤ) ∣ 1 :=
          ⟨2 * a ^ 2 + a - 2 * a * b - 3 * b - 2 * b ^ 2, by linear_combination -hN⟩
        omega

/-- The integer form `u ^ 2 - u * v - v ^ 2` vanishes only at `(0, 0)`. -/
private theorem int_norm {u v : ℤ} (hN : u ^ 2 - u * v - v ^ 2 = 0) : u = 0 ∧ v = 0 :=
  int_norm_aux (|u| + |v|).toNat u v (Int.self_le_toNat _) hN

/-- The rational form `u ^ 2 - u * v - v ^ 2` vanishes only at `(0, 0)`. -/
private theorem rat_norm {u v : ℚ} (hN : u ^ 2 - u * v - v ^ 2 = 0) : u = 0 ∧ v = 0 := by
  have hD : ((u.den : ℚ) * v.den) ≠ 0 := by positivity
  obtain ⟨U, hU⟩ : ∃ U : ℤ, (U : ℚ) = u * (u.den * v.den) :=
    ⟨u.num * v.den, by push_cast; rw [← Rat.mul_den_eq_num u]; ring⟩
  obtain ⟨V, hV⟩ : ∃ V : ℤ, (V : ℚ) = v * (u.den * v.den) :=
    ⟨v.num * u.den, by push_cast; rw [← Rat.mul_den_eq_num v]; ring⟩
  have hZ : ((U ^ 2 - U * V - V ^ 2 : ℤ) : ℚ) = 0 := by
    push_cast
    rw [hU, hV]
    linear_combination ((u.den : ℚ) * v.den) ^ 2 * hN
  obtain ⟨h1, h2⟩ := int_norm (by exact_mod_cast hZ)
  rw [h1, Int.cast_zero, eq_comm, mul_eq_zero] at hU
  rw [h2, Int.cast_zero, eq_comm, mul_eq_zero] at hV
  exact ⟨hU.resolve_right hD, hV.resolve_right hD⟩

section Field

variable {K : Type*} [Field K] [CharZero K] {l : K}

/-- An element `u + v * l` with rational coordinates vanishes only when both coordinates do. -/
private theorem zero_of_eval (h : l ^ 2 + l = 1) {u v : ℚ} (h0 : (u : K) + v * l = 0) :
    u = 0 ∧ v = 0 := by
  have e : ((u ^ 2 - u * v - v ^ 2 : ℚ) : K) = ((u : K) + v * l) * ((u : K) - v - v * l) := by
    push_cast
    linear_combination (v : K) ^ 2 * h
  rw [h0, zero_mul] at e
  exact rat_norm (by exact_mod_cast e)

/-- An element `u + v * l` with integer coordinates vanishes only when both coordinates do. -/
private theorem zero_of_eval_int (h : l ^ 2 + l = 1) {u v : ℤ} (h0 : (u : K) + v * l = 0) :
    u = 0 ∧ v = 0 := by
  have := zero_of_eval h (u := u) (v := v) (by push_cast; exact h0)
  exact_mod_cast this

/-- Product rule for coordinates in the basis `1, l`. -/
private theorem ev_mul (h : l ^ 2 + l = 1) (a b a' b' : ℚ) :
    ((a : K) + b * l) * ((a' : K) + b' * l) =
      ((a * a' + b * b' : ℚ) : K) + ((a * b' + b * a' - b * b' : ℚ) : K) * l := by
  push_cast
  linear_combination (b : K) * b' * h

/-- First coordinate of the inverse of `c + d * l`. -/
private def invA (c d : ℚ) : ℚ := (c - d) / (c ^ 2 - c * d - d ^ 2)

/-- Second coordinate of the inverse of `c + d * l`. -/
private def invB (c d : ℚ) : ℚ := -d / (c ^ 2 - c * d - d ^ 2)

/-- Inverse rule for coordinates in the basis `1, l` (both sides are `0` at `(0, 0)`). -/
private theorem ev_inv (h : l ^ 2 + l = 1) (c d : ℚ) :
    ((c : K) + d * l)⁻¹ = ((invA c d : ℚ) : K) + ((invB c d : ℚ) : K) * l := by
  by_cases hN : c ^ 2 - c * d - d ^ 2 = 0
  · obtain ⟨rfl, rfl⟩ := rat_norm hN
    simp [invA, invB]
  · have hNK : ((c : K) ^ 2 - c * d - d ^ 2) ≠ 0 := by exact_mod_cast hN
    have key : ((c : K) + d * l) * (((c : K) - d) + (-d) * l) = c ^ 2 - c * d - d ^ 2 := by
      linear_combination (-(d : K) ^ 2) * h
    refine inv_eq_of_mul_eq_one_right ?_
    simp only [invA, invB]
    push_cast
    trans ((c : K) + d * l) * (((c : K) - d) + (-d) * l) / (c ^ 2 - c * d - d ^ 2)
    · ring
    · rw [key, div_self hNK]

/-- First coordinate of the left child of `a + b * l`. -/
private def leftA (a b : ℚ) : ℚ := b * invA (1 + b) (a - b) + (a - b) * invB (1 + b) (a - b)

/-- Second coordinate of the left child of `a + b * l`. -/
private def leftB (a b : ℚ) : ℚ :=
  b * invB (1 + b) (a - b) + (a - b) * invA (1 + b) (a - b) - (a - b) * invB (1 + b) (a - b)

/-- The left map in coordinates. -/
private theorem left_coord (h : l ^ 2 + l = 1) (a b : ℚ) :
    l * ((a : K) + b * l) / (1 + l * ((a : K) + b * l)) =
      ((leftA a b : ℚ) : K) + ((leftB a b : ℚ) : K) * l := by
  have e1 : l * ((a : K) + b * l) = ((b : ℚ) : K) + ((a - b : ℚ) : K) * l := by
    push_cast
    linear_combination (b : K) * h
  have e2 : 1 + l * ((a : K) + b * l) = ((1 + b : ℚ) : K) + ((a - b : ℚ) : K) * l := by
    rw [e1]
    push_cast
    ring
  rw [div_eq_mul_inv, e2, e1, ev_inv h, ev_mul h]
  rfl

/-- The right map in coordinates. -/
private theorem right_coord (h : l ^ 2 + l = 1) (a b : ℚ) :
    1 + ((a : K) + b * l) / l = ((1 + a + b : ℚ) : K) + ((a : ℚ) : K) * l := by
  have hl : l⁻¹ = 1 + l := inv_eq_of_mul_eq_one_right (by linear_combination h)
  rw [div_eq_mul_inv, hl]
  push_cast
  linear_combination (b : K) * h

omit [CharZero K] in
/-- The left map sends `(1 + l) * α / (β - α)` to `α / β`. -/
private theorem left_step (h : l ^ 2 + l = 1) {α β : K} (hγ : β - α ≠ 0) :
    l * ((1 + l) * α / (β - α)) / (1 + l * ((1 + l) * α / (β - α))) = α / β := by
  have hl : l * (1 + l) = 1 := by linear_combination h
  rw [← mul_div_assoc, ← mul_assoc, hl, one_mul]
  have e : 1 + α / (β - α) = β / (β - α) := by
    rw [eq_div_iff hγ, add_mul, div_mul_cancel₀ _ hγ]
    ring
  rw [e, div_div_div_cancel_right₀ hγ]

omit [CharZero K] in
/-- The right map sends `(α - β) / ((1 + l) * β)` to `α / β`. -/
private theorem right_step (h : l ^ 2 + l = 1) {α β : K} (hβ : β ≠ 0) :
    1 + (α - β) / ((1 + l) * β) / l = α / β := by
  have hl : l * (1 + l) = 1 := by linear_combination h
  rw [div_div, mul_comm ((1 + l) * β) l, ← mul_assoc, hl, one_mul, eq_div_iff hβ, add_mul,
    div_mul_cancel₀ _ hβ]
  ring

end Field

section Ordered

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {lam₀ : R}

/-- For a nonzero integer pair with positive value `m + n * lam₀`, the value times the absolute
value of its conjugate is at least `1` (it is the absolute value of a nonzero integer). -/
private theorem one_le_norm (h₀ : lam₀ ^ 2 + lam₀ = 1) {m n : ℤ}
    (hx : 0 < (m : R) + n * lam₀) :
    1 ≤ ((m : R) + n * lam₀) * |(m : R) - n - n * lam₀| := by
  have hN : m ^ 2 - m * n - n ^ 2 ≠ 0 := by
    intro h0
    obtain ⟨rfl, rfl⟩ := int_norm h0
    simp at hx
  have e : ((m : R) + n * lam₀) * ((m : R) - n - n * lam₀) =
      ((m ^ 2 - m * n - n ^ 2 : ℤ) : R) := by
    push_cast
    linear_combination (-(n : R) ^ 2) * h₀
  rw [← abs_of_pos hx, ← abs_mul, e, ← Int.cast_abs]
  exact_mod_cast Int.one_le_abs hN

/-- Multiplication by `lam₀` keeps an absolute value bound. -/
private theorem abs_scale_le (h₀ : lam₀ ^ 2 + lam₀ = 1) (hpos : 0 < lam₀) {u H : R}
    (hu : |u| ≤ H) : |lam₀ * u| ≤ H := by
  have hlt : lam₀ < 1 := by nlinarith
  rw [abs_mul, abs_of_pos hpos]
  nlinarith [abs_nonneg u]

/-- The combination `lam₀ * u + lam₀ ^ 2 * w` keeps a common absolute value bound. -/
private theorem abs_comb_le (h₀ : lam₀ ^ 2 + lam₀ = 1) (hpos : 0 < lam₀) {u w H : R}
    (hu : |u| ≤ H) (hw : |w| ≤ H) : |lam₀ * u + lam₀ ^ 2 * w| ≤ H := by
  calc |lam₀ * u + lam₀ ^ 2 * w| ≤ |lam₀ * u| + |lam₀ ^ 2 * w| := abs_add_le _ _
    _ = lam₀ * |u| + lam₀ ^ 2 * |w| := by
        rw [abs_mul lam₀ u, abs_mul (lam₀ ^ 2) w, abs_of_pos hpos, abs_of_pos (pow_pos hpos 2)]
    _ ≤ lam₀ * H + lam₀ ^ 2 * H := by gcongr
    _ = H := by linear_combination H * h₀

end Ordered

section Main

variable {F R : Type*} [Field F] [CharZero F] [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {lam : F} {lam₀ : R}

/-- Every vertex has rational coordinates `(a, b)` whose model value `a + b * lam₀` is
positive. -/
private theorem forward (h : lam ^ 2 + lam = 1) (h₀ : lam₀ ^ 2 + lam₀ = 1) (hpos : 0 < lam₀)
    {t : F} (ht : EdgeVertex lam t) :
    ∃ a b : ℚ, t = a + b * lam ∧ 0 < (a : R) + b * lam₀ := by
  induction ht with
  | root => exact ⟨1, 0, by simp, by simp⟩
  | left _ ih =>
    obtain ⟨a, b, rfl, hab⟩ := ih
    refine ⟨leftA a b, leftB a b, left_coord h a b, ?_⟩
    rw [← left_coord h₀ a b]
    have := mul_pos hpos hab
    exact div_pos this (by linarith)
  | right _ ih =>
    obtain ⟨a, b, rfl, hab⟩ := ih
    refine ⟨1 + a + b, a, right_coord h a b, ?_⟩
    rw [← right_coord h₀ a b]
    exact add_pos one_pos (div_pos hab hpos)

/-- Descent: a quotient `(m + n * lam) / (p + q * lam)` of integer pairs whose model values are
positive is a vertex, by induction on a bound `k` for `(x + y) * H / lam₀ ^ 2`, where `H` bounds
the conjugates `a`, `b` and their difference. -/
private theorem descent (h : lam ^ 2 + lam = 1) (h₀ : lam₀ ^ 2 + lam₀ = 1) (hpos : 0 < lam₀)
    (H : R) (k : ℕ) :
    ∀ m n p q : ℤ, 0 < (m : R) + n * lam₀ → 0 < (p : R) + q * lam₀ →
      |(m : R) - n - n * lam₀| ≤ H → |(p : R) - q - q * lam₀| ≤ H →
      |((m : R) - n - n * lam₀) - ((p : R) - q - q * lam₀)| ≤ H →
      ((m : R) + n * lam₀ + ((p : R) + q * lam₀)) * H ≤ k * lam₀ ^ 2 →
      EdgeVertex lam (((m : F) + n * lam) / ((p : F) + q * lam)) := by
  induction k with
  | zero =>
    intro m n p q hx hy ha hb _ hk
    have hH : 0 ≤ H := (abs_nonneg _).trans hb
    have hyH := (one_le_norm h₀ hy).trans (mul_le_mul_of_nonneg_left hb hy.le)
    have hxH := mul_nonneg hx.le hH
    simp only [Nat.cast_zero, zero_mul] at hk
    rw [add_mul] at hk
    linarith
  | succ k ih =>
    intro m n p q hx hy ha hb hab hk
    have hH : 0 ≤ H := (abs_nonneg _).trans hb
    have hxH := (one_le_norm h₀ hx).trans (mul_le_mul_of_nonneg_left ha hx.le)
    have hyH := (one_le_norm h₀ hy).trans (mul_le_mul_of_nonneg_left hb hy.le)
    have hl2 := mul_le_mul_of_nonneg_left hxH (sq_nonneg lam₀)
    have hl2' := mul_le_mul_of_nonneg_left hyH (sq_nonneg lam₀)
    have hβ : (p : F) + q * lam ≠ 0 := by
      intro h0
      obtain ⟨rfl, rfl⟩ := zero_of_eval_int h h0
      simp at hy
    push_cast at hk
    rcases lt_trichotomy ((m : R) + n * lam₀) ((p : R) + q * lam₀) with hxy | hxy | hxy
    · have hγ : ((p : F) + q * lam) - ((m : F) + n * lam) ≠ 0 := by
        intro h0
        obtain ⟨h1, h2⟩ := zero_of_eval_int h (u := p - m) (v := q - n)
          (by push_cast; linear_combination h0)
        have e1 : p = m := by omega
        have e2 : q = n := by omega
        subst e1 e2
        exact lt_irrefl _ hxy
      have key := ih (m + n) m (p - m) (q - n) ?_ ?_ ?_ ?_ ?_ ?_
      · have e1 : ((m + n : ℤ) : F) + ((m : ℤ) : F) * lam =
            (1 + lam) * ((m : F) + n * lam) := by
          push_cast
          linear_combination (-(n : F)) * h
        have e2 : ((p - m : ℤ) : F) + ((q - n : ℤ) : F) * lam =
            ((p : F) + q * lam) - ((m : F) + n * lam) := by
          push_cast
          ring
        rw [e1, e2] at key
        have := EdgeVertex.left key
        rwa [left_step h hγ] at this
      · rw [show ((m + n : ℤ) : R) + ((m : ℤ) : R) * lam₀ =
            (1 + lam₀) * ((m : R) + n * lam₀) by
          push_cast
          linear_combination (-(n : R)) * h₀]
        exact mul_pos (by linarith) hx
      · push_cast
        linarith
      · rw [show ((m + n : ℤ) : R) - ((m : ℤ) : R) - ((m : ℤ) : R) * lam₀ =
            -(lam₀ * ((m : R) - n - n * lam₀)) by
          push_cast
          linear_combination (-(n : R)) * h₀, abs_neg]
        exact abs_scale_le h₀ hpos ha
      · rw [show ((p - m : ℤ) : R) - ((q - n : ℤ) : R) - ((q - n : ℤ) : R) * lam₀ =
            ((p : R) - q - q * lam₀) - ((m : R) - n - n * lam₀) by push_cast; ring,
          abs_sub_comm]
        exact hab
      · rw [show ((m + n : ℤ) : R) - ((m : ℤ) : R) - ((m : ℤ) : R) * lam₀ -
            (((p - m : ℤ) : R) - ((q - n : ℤ) : R) - ((q - n : ℤ) : R) * lam₀) =
            -(lam₀ * ((p : R) - q - q * lam₀) +
              lam₀ ^ 2 * (((p : R) - q - q * lam₀) - ((m : R) - n - n * lam₀))) by
          push_cast
          linear_combination
            (-(n : R) - (((m : R) - n - n * lam₀) - ((p : R) - q - q * lam₀))) * h₀,
          abs_neg]
        exact abs_comb_le h₀ hpos hb (by rwa [abs_sub_comm])
      · rw [show ((m + n : ℤ) : R) + ((m : ℤ) : R) * lam₀ +
            (((p - m : ℤ) : R) + ((q - n : ℤ) : R) * lam₀) =
            ((m : R) + n * lam₀ + ((p : R) + q * lam₀)) - lam₀ ^ 2 * ((m : R) + n * lam₀) by
          push_cast
          linear_combination ((m : R) + n * (lam₀ - 1)) * h₀]
        nlinarith
    · have h0 : ((m - p : ℤ) : R) + ((n - q : ℤ) : R) * lam₀ = 0 := by
        push_cast
        linear_combination hxy
      obtain ⟨h1, h2⟩ := zero_of_eval_int h₀ h0
      have e1 : m = p := by omega
      have e2 : n = q := by omega
      subst e1 e2
      rw [div_self hβ]
      exact EdgeVertex.root
    · have key := ih (m - p) (n - q) (p + q) p ?_ ?_ ?_ ?_ ?_ ?_
      · have e1 : ((m - p : ℤ) : F) + ((n - q : ℤ) : F) * lam =
            ((m : F) + n * lam) - ((p : F) + q * lam) := by
          push_cast
          ring
        have e2 : ((p + q : ℤ) : F) + ((p : ℤ) : F) * lam =
            (1 + lam) * ((p : F) + q * lam) := by
          push_cast
          linear_combination (-(q : F)) * h
        rw [e1, e2] at key
        have := EdgeVertex.right key
        rwa [right_step h hβ] at this
      · push_cast
        linarith
      · rw [show ((p + q : ℤ) : R) + ((p : ℤ) : R) * lam₀ =
            (1 + lam₀) * ((p : R) + q * lam₀) by
          push_cast
          linear_combination (-(q : R)) * h₀]
        exact mul_pos (by linarith) hy
      · rw [show ((m - p : ℤ) : R) - ((n - q : ℤ) : R) - ((n - q : ℤ) : R) * lam₀ =
            ((m : R) - n - n * lam₀) - ((p : R) - q - q * lam₀) by push_cast; ring]
        exact hab
      · rw [show ((p + q : ℤ) : R) - ((p : ℤ) : R) - ((p : ℤ) : R) * lam₀ =
            -(lam₀ * ((p : R) - q - q * lam₀)) by
          push_cast
          linear_combination (-(q : R)) * h₀, abs_neg]
        exact abs_scale_le h₀ hpos hb
      · rw [show ((m - p : ℤ) : R) - ((n - q : ℤ) : R) - ((n - q : ℤ) : R) * lam₀ -
            (((p + q : ℤ) : R) - ((p : ℤ) : R) - ((p : ℤ) : R) * lam₀) =
            lam₀ * ((m : R) - n - n * lam₀) +
              lam₀ ^ 2 * (((m : R) - n - n * lam₀) - ((p : R) - q - q * lam₀)) by
          push_cast
          linear_combination
            ((q : R) - (((m : R) - n - n * lam₀) - ((p : R) - q - q * lam₀))) * h₀]
        exact abs_comb_le h₀ hpos ha hab
      · rw [show ((m - p : ℤ) : R) + ((n - q : ℤ) : R) * lam₀ +
            (((p + q : ℤ) : R) + ((p : ℤ) : R) * lam₀) =
            ((m : R) + n * lam₀ + ((p : R) + q * lam₀)) - lam₀ ^ 2 * ((p : R) + q * lam₀) by
          push_cast
          linear_combination ((p : R) + q * (lam₀ - 1)) * h₀]
        nlinarith

/-- Positivity of the model value implies the vertex property, through the descent lemma applied
to a common denominator. -/
private theorem backward (h : lam ^ 2 + lam = 1) (h₀ : lam₀ ^ 2 + lam₀ = 1)
    (hpos : 0 < lam₀) {a b : ℚ} (hab : 0 < (a : R) + b * lam₀) :
    EdgeVertex lam ((a : F) + b * lam) := by
  obtain ⟨d, hd, m, n, hm, hn⟩ : ∃ d : ℕ, 0 < d ∧ ∃ m n : ℤ,
      (m : ℚ) = a * d ∧ (n : ℚ) = b * d :=
    ⟨a.den * b.den, by positivity, a.num * b.den, b.num * a.den,
      by push_cast; rw [← Rat.mul_den_eq_num a]; ring,
      by push_cast; rw [← Rat.mul_den_eq_num b]; ring⟩
  have hmF : (m : F) = (a : F) * d := by exact_mod_cast congrArg (Rat.cast : ℚ → F) hm
  have hnF : (n : F) = (b : F) * d := by exact_mod_cast congrArg (Rat.cast : ℚ → F) hn
  have hmR : (m : R) = (a : R) * d := by exact_mod_cast congrArg (Rat.cast : ℚ → R) hm
  have hnR : (n : R) = (b : R) * d := by exact_mod_cast congrArg (Rat.cast : ℚ → R) hn
  have hdF : (d : F) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hdR : (0 : R) < d := Nat.cast_pos.mpr hd
  have hlt : lam₀ < 1 := by nlinarith
  have h4 : 1 ≤ 4 * lam₀ ^ 2 := by nlinarith
  have hx : 0 < (m : R) + n * lam₀ := by
    rw [show (m : R) + n * lam₀ = d * ((a : R) + b * lam₀) by rw [hmR, hnR]; ring]
    exact mul_pos hdR hab
  set A := |(m : R)| with hA
  set B := |(n : R)| with hB
  set H := |(m : R) - n - n * lam₀| + d with hH
  have hnl : |(n : R) * lam₀| ≤ B := by
    rw [abs_mul, abs_of_pos hpos]
    exact mul_le_of_le_one_right (abs_nonneg _) hlt.le
  have hm1 := le_abs_self (m : R)
  have hm2 := neg_abs_le (m : R)
  have hn1 := le_abs_self (n : R)
  have hn2 := neg_abs_le (n : R)
  have hl1 := le_abs_self ((n : R) * lam₀)
  have hl2 := neg_abs_le ((n : R) * lam₀)
  have ha0 := abs_nonneg ((m : R) - n - n * lam₀)
  have hHT : H ≤ A + 2 * B + d := by
    have : |(m : R) - n - n * lam₀| ≤ A + 2 * B := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  have hxS : (m : R) + n * lam₀ + d ≤ A + B + d := by linarith
  have key := descent h h₀ hpos H
    (4 * (m.natAbs + n.natAbs + d) * (m.natAbs + 2 * n.natAbs + d)) m n d 0 hx
    (by push_cast; linarith) (by linarith) (by
      rw [show ((d : ℤ) : R) - ((0 : ℤ) : R) - ((0 : ℤ) : R) * lam₀ = d by push_cast; ring,
        abs_of_pos hdR]
      linarith)
    (by
      push_cast
      refine abs_le.mpr ⟨?_, ?_⟩
      · linarith [neg_abs_le ((m : R) - n - n * lam₀)]
      · linarith [le_abs_self ((m : R) - n - n * lam₀)])
    (by
      push_cast
      calc ((m : R) + n * lam₀ + (d + 0 * lam₀)) * H ≤ (A + B + d) * (A + 2 * B + d) :=
            mul_le_mul (by linarith) hHT (by linarith) (by positivity)
        _ = (A + B + d) * (A + 2 * B + d) * 1 := (mul_one _).symm
        _ ≤ (A + B + d) * (A + 2 * B + d) * (4 * lam₀ ^ 2) :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = 4 * (A + B + d) * (A + 2 * B + d) * lam₀ ^ 2 := by ring
        _ = _ := by simp only [Nat.cast_natAbs, Int.cast_abs, ← hA, ← hB])
  convert key using 1
  push_cast
  rw [hmF, hnF, zero_mul, add_zero, eq_div_iff hdF]
  ring

end Main

/-- For a root `lam` of `X ^ 2 + X - 1` in a field of characteristic zero and the positive root
`lam₀` in a linearly ordered field, every vertex of the edge subdivision with constant `lam` has
the form `a + b * lam` with rational `a` and `b`, and such an element is a vertex exactly when
`a + b * lam₀` is positive. -/
theorem edgeVertex_golden {F R : Type*} [Field F] [CharZero F] [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {lam : F} {lam₀ : R} (h : lam ^ 2 + lam = 1)
    (h₀ : lam₀ ^ 2 + lam₀ = 1) (hpos : 0 < lam₀) :
    (∀ t : F, EdgeVertex lam t → ∃ a b : ℚ, t = a + b * lam) ∧
      ∀ a b : ℚ, EdgeVertex lam ((a : F) + b * lam) ↔ 0 < (a : R) + b * lam₀ := by
  refine ⟨fun t ht => ?_, fun a b => ⟨fun ht => ?_, backward h h₀ hpos⟩⟩
  · obtain ⟨a, b, rfl, -⟩ := forward h h₀ hpos ht
    exact ⟨a, b, rfl⟩
  · obtain ⟨a', b', he, hp⟩ := forward h h₀ hpos ht
    obtain ⟨h1, h2⟩ := zero_of_eval h (u := a - a') (v := b - b')
      (by push_cast; linear_combination he)
    rw [sub_eq_zero] at h1 h2
    subst h1 h2
    exact hp

end D5.S3.Quantum.AURICOmega.Subdivision.EdgeGolden
