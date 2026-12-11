/- GID: D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Scalar
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/GuptaSharpTwoPower/Scalar
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Fourier coefficients for the parity step sets at powers of two. -/

module

public import D5.S3.Combinatorics.Graph.GuptaSharpTwoPower.Parity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The original Fourier basis pairs the two full frequencies over a half-frequency. -/

@[expose] public section

open Finset
open scoped ComplexConjugate

namespace D5.S3.Combinatorics.Graph.GuptaSharpTwoPower

variable {r : ℕ}

local notation "M" => (2 ^ (r + 1) : ℕ)
local notation "N" => (2 ^ (r + 2) : ℕ)
local notation "ρ" => halfReduction (r + 1)
local notation "E" => evenVertex (r + 1)
local notation "χ" => (ZMod.stdAddChar : AddChar (ZMod N) ℂ)
local notation "ω" => (ZMod.stdAddChar : AddChar (ZMod M) ℂ)
local notation "m" => ((M : ℕ) : ZMod N)

private theorem evenVertex_natCast {k : ℕ} (a : ℕ) :
    evenVertex k (a : ZMod (2 ^ k)) = 2 * (a : ZMod (2 ^ (k + 1))) := by
  simpa only [Int.cast_natCast] using evenVertex_intCast k (a : ℤ)

private theorem val_vertex (u : ZMod M) (e : Fin 2) :
    (E u + (e.val : ZMod N)).val = 2 * u.val + e.val := by
  have hN : N = M * 2 := by simp only [show r + 2 = (r + 1) + 1 by omega, pow_succ]
  have hlt : 2 * u.val + e.val < N := by
    have hu := u.val_lt
    have he := e.isLt
    omega
  conv_lhs => rw [← u.natCast_zmod_val, evenVertex_natCast]
  have hcast : (2 : ZMod N) = ((2 : ℕ) : ZMod N) := (Nat.cast_two (R := ZMod N)).symm
  rw [hcast, ← Nat.cast_mul, ← Nat.cast_add, ZMod.val_cast_of_lt hlt]

/-- The even and odd coordinates enumerate the cyclic labels. -/
private noncomputable def parityVertices (s : ℕ) :
    ZMod (2 ^ (s + 1)) × Fin 2 ≃ ZMod (2 ^ (s + 2)) :=
  Equiv.ofBijective (fun p ↦ evenVertex (s + 1) p.1 + (p.2.val : ZMod (2 ^ (s + 2)))) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    constructor
    · intro ⟨a, e⟩ ⟨b, f⟩ h
      have hv := congrArg ZMod.val h
      change (evenVertex (s + 1) a + ↑e.val).val =
        (evenVertex (s + 1) b + ↑f.val).val at hv
      rw [val_vertex, val_vertex] at hv
      have hab : a = b := ZMod.val_injective _ (by omega)
      have hef : e = f := Fin.ext (by omega)
      exact Prod.ext hab hef
    · simp [Fintype.card_prod, ZMod.card, pow_succ])

private theorem parityVertices_zero (u : ZMod M) : parityVertices r (u, 0) = E u := by
  change E u + (↑(0 : ℕ) : ZMod N) = E u
  rw [Nat.cast_zero, add_zero]

private theorem parityVertices_one (u : ZMod M) : parityVertices r (u, 1) = E u + 1 := by
  change E u + (↑(1 : ℕ) : ZMod N) = E u + 1
  rw [Nat.cast_one]

private theorem stdAddChar_evenVertex (u : ZMod M) : χ (E u) = ω u := by
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective u
  rw [evenVertex_intCast, ← Int.cast_ofNat, ← Int.cast_mul,
    ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  have hn : (2 : ℂ) ^ (r + 2) = 2 ^ (r + 1) * 2 := pow_succ _ _
  rw [hn]
  have hm : (2 : ℂ) ^ (r + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp

private theorem char_mul_evenVertex (p : ZMod N) (u : ZMod M) :
    χ (p * E u) = ω (ρ p * u) := by
  rw [frequency_mul_evenVertex, stdAddChar_evenVertex]

private theorem halfPeriod_char : χ m = -1 := by
  rw [← Int.cast_natCast, ZMod.stdAddChar_coe]
  have hn : (N : ℂ) = (M : ℂ) * 2 := by
    rw [pow_succ (2 : ℕ) (r + 1), Nat.cast_mul, Nat.cast_two]
  rw [Int.cast_natCast, hn]
  have hm : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (M : ℂ) / ((M : ℂ) * 2) =
    (Real.pi : ℂ) * Complex.I by field_simp, Complex.exp_pi_mul_I]

private theorem full_char_neg (p : ZMod N) : χ (-p) = conj (χ p) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv]
  exact Circle.coe_inv_eq_conj _

private theorem chi_ne_zero (p : ZMod N) : χ p ≠ 0 := Circle.coe_ne_zero _

private theorem chi_mul_conj (p : ZMod N) : χ p * conj (χ p) = 1 := by
  rw [← full_char_neg, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]

private theorem shift_doubles : m + m = (0 : ZMod N) := by
  have hN : N = M + M := by rw [pow_succ (2 : ℕ) (r + 1)]; omega
  rw [← Nat.cast_add, ← hN, ZMod.natCast_self]

private theorem halfPeriod_ne_zero : (m : ZMod N) ≠ 0 := by
  intro h
  have hv : χ m = (1 : ℂ) := by rw [h, AddChar.map_zero_eq_one]
  rw [halfPeriod_char] at hv
  exact (by norm_num : (-1 : ℂ) ≠ 1) hv

/-- Unnormalized negative-exponent Fourier coefficient of a step set. -/
noncomputable def stepTransform (S : Finset (ZMod M)) (k : ZMod M) : ℂ :=
  ∑ t : ZMod M, (stepIndicator S t : ℂ) * ω (-(k * t))

private theorem stepTransform_conj (S : Finset (ZMod M)) (k : ZMod M) :
    conj (stepTransform S k) = stepTransform S (-k) := by
  have h (t : ZMod M) : conj (ω t) = ω (-t) := by
    rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv]
    exact (Circle.coe_inv_eq_conj _).symm
  simp only [stepTransform, map_sum, map_mul, map_ratCast, h, neg_neg, neg_mul]

private theorem stepTransform_neg_of_symmetric (S : Finset (ZMod M))
    (hS : ∀ t, -t ∈ S ↔ t ∈ S) (k : ZMod M) :
    stepTransform S (-k) = stepTransform S k := by
  unfold stepTransform
  apply Fintype.sum_equiv (Equiv.neg _) _ _
  intro t
  simp [Equiv.neg_apply, stepIndicator, hS, neg_mul, mul_neg]

private theorem difference_action (S : Finset (ZMod M)) (k u : ZMod M) :
    (∑ v : ZMod M, (stepIndicator S (u - v) : ℂ) * ω (k * v)) =
      stepTransform S k * ω (k * u) := by
  rw [stepTransform, sum_mul]
  apply Fintype.sum_equiv (Equiv.subLeft u) _ _
  intro v
  change _ = (stepIndicator S (u - v) : ℂ) * ω (-(k * (u - v))) * ω (k * u)
  rw [mul_assoc, ← AddChar.map_add_eq_mul, show -(k * (u - v)) + k * u = k * v by ring]

private theorem sum_action (S : Finset (ZMod M)) (k u : ZMod M) :
    (∑ v : ZMod M, (stepIndicator S (u + v) : ℂ) * ω (k * v)) =
      stepTransform S (-k) * ω ((-k) * u) := by
  rw [stepTransform, sum_mul]
  apply Fintype.sum_equiv (Equiv.addLeft u) _ _
  intro v
  change _ = (stepIndicator S (u + v) : ℂ) * ω (-((-k) * (u + v))) * ω ((-k) * u)
  rw [mul_assoc, ← AddChar.map_add_eq_mul, show -((-k) * (u + v)) + (-k) * u = k * v by ring]

private theorem reversed_difference_action (S : Finset (ZMod M)) (k u : ZMod M) :
    (∑ v : ZMod M, (stepIndicator S (v - u) : ℂ) * ω (k * v)) =
      stepTransform S (-k) * ω (k * u) := by
  rw [stepTransform, sum_mul]
  apply Fintype.sum_equiv (Equiv.subRight u) _ _
  intro v
  change _ = (stepIndicator S (v - u) : ℂ) * ω (-((-k) * (v - u))) * ω (k * u)
  rw [mul_assoc, ← AddChar.map_add_eq_mul, show -((-k) * (v - u)) + k * u = k * v by ring]

private theorem sum_over_parities (f : ZMod N → ℂ) :
    ∑ x, f x = (∑ u : ZMod M, f (E u)) + ∑ u : ZMod M, f (E u + 1) := by
  rw [← (parityVertices r).sum_comp f, Fintype.sum_prod_type, ← sum_add_distrib]
  apply sum_congr rfl
  intro u _
  rw [Fin.sum_univ_two, parityVertices_zero, parityVertices_one]

private theorem char_action_even {A : Matrix (ZMod N) (ZMod N) ℚ}
    (P : ParityStepSets r A) (p : ZMod N) (u : ZMod M) :
    (∑ v : ZMod N, (A (E u) v : ℂ) * χ (p * v)) =
      (stepTransform P.U (ρ p) + χ p * stepTransform P.X (ρ p)) * ω (ρ p * u) +
        χ p * stepTransform P.Y (-ρ p) * ω ((-ρ p) * u) := by
  rw [sum_over_parities]
  simp only [P.even_even, P.even_odd, Rat.cast_add, char_mul_evenVertex, mul_add, mul_one,
    AddChar.map_add_eq_mul, add_mul, sum_add_distrib]
  rw [difference_action]
  have h (a b : ℂ) : a * (b * χ p) = χ p * (a * b) := by ring
  simp only [h, ← mul_sum, difference_action, sum_action]
  ring

private theorem char_action_odd {A : Matrix (ZMod N) (ZMod N) ℚ}
    (P : ParityStepSets r A) (p : ZMod N) (u : ZMod M) :
    (∑ v : ZMod N, (A (E u + 1) v : ℂ) * χ (p * v)) =
      (stepTransform P.X (-ρ p) + χ p * stepTransform P.V (ρ p)) * ω (ρ p * u) +
        stepTransform P.Y (-ρ p) * ω ((-ρ p) * u) := by
  rw [sum_over_parities]
  simp only [P.odd_even, P.odd_odd, Rat.cast_add, char_mul_evenVertex, mul_add, mul_one,
    AddChar.map_add_eq_mul, add_mul, sum_add_distrib]
  rw [reversed_difference_action, show (∑ v : ZMod M,
      (stepIndicator P.Y (v + u) : ℂ) * ω (ρ p * v)) =
      ∑ v : ZMod M, (stepIndicator P.Y (u + v) : ℂ) * ω (ρ p * v) by
        apply sum_congr rfl; intro v _; rw [add_comm v u], sum_action]
  have h (a b : ℂ) : a * (b * χ p) = χ p * (a * b) := by ring
  simp only [h, ← mul_sum, difference_action]
  ring

/-- The within-frequency cross coefficient, including the sum kernel at self-inverse frequencies. -/
noncomputable def withinStep {A : Matrix (ZMod N) (ZMod N) ℚ}
    (P : ParityStepSets r A) (k : ZMod M) :=
  stepTransform P.X k + if k = -k then stepTransform P.Y k else 0

private noncomputable def diagonalCoeff {A : Matrix (ZMod N) (ZMod N) ℚ}
    (P : ParityStepSets r A) (p : ZMod N) : ℂ :=
  (stepTransform P.U (ρ p) + stepTransform P.V (ρ p)) / 2 +
    ((χ p * withinStep P (ρ p)).re : ℂ)

private noncomputable def antidiagonalCoeff {A : Matrix (ZMod N) (ZMod N) ℚ}
    (P : ParityStepSets r A) (p : ZMod N) : ℂ :=
  (stepTransform P.U (ρ p) - stepTransform P.V (ρ p)) / 2 +
    Complex.I * ((χ p * withinStep P (ρ p)).im : ℂ)

private noncomputable def transferCoeff {A : Matrix (ZMod N) (ZMod N) ℚ}
    (P : ParityStepSets r A) (p : ZMod N) : ℂ :=
  if ρ p = -ρ p then 0 else χ p * stepTransform P.Y (-ρ p)

private theorem diagonal_add_antidiagonal {A : Matrix (ZMod N) (ZMod N) ℚ}
    (P : ParityStepSets r A) (p : ZMod N) :
    diagonalCoeff P p + antidiagonalCoeff P p =
      stepTransform P.U (ρ p) + χ p * withinStep P (ρ p) := by
  unfold diagonalCoeff antidiagonalCoeff
  calc
    _ = stepTransform P.U (ρ p) + ((χ p * withinStep P (ρ p)).re : ℂ) +
        ((χ p * withinStep P (ρ p)).im : ℂ) * Complex.I := by ring
    _ = _ := by rw [add_assoc, Complex.re_add_im]

private theorem diagonal_sub_antidiagonal {A : Matrix (ZMod N) (ZMod N) ℚ}
    (P : ParityStepSets r A) (p : ZMod N) :
    (diagonalCoeff P p - antidiagonalCoeff P p) * χ p =
      conj (withinStep P (ρ p)) + χ p * stepTransform P.V (ρ p) := by
  let z := χ p * withinStep P (ρ p)
  have hz : (z.re : ℂ) - Complex.I * (z.im : ℂ) = conj z := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  have h := chi_mul_conj p
  unfold diagonalCoeff antidiagonalCoeff
  change ((_ + (z.re : ℂ)) - (_ + Complex.I * (z.im : ℂ))) * χ p = _
  calc
    _ = (stepTransform P.V (ρ p) + ((z.re : ℂ) - Complex.I * (z.im : ℂ))) * χ p := by ring
    _ = _ := by
      rw [hz, show conj z = conj (χ p) * conj (withinStep P (ρ p)) from map_mul _ _ _]
      calc
        _ = conj (withinStep P (ρ p)) * (χ p * conj (χ p)) +
            χ p * stepTransform P.V (ρ p) := by ring
        _ = _ := by rw [h, mul_one]

private theorem char_action {A : Matrix (ZMod N) (ZMod N) ℚ}
    (P : ParityStepSets r A) (p x : ZMod N) :
    (∑ v : ZMod N, (A x v : ℂ) * χ (p * v)) =
      diagonalCoeff P p * χ (p * x) + antidiagonalCoeff P p * χ ((p + m) * x) +
        transferCoeff P p * χ ((-p) * x) := by
  obtain ⟨⟨u, e⟩, rfl⟩ := (parityVertices r).surjective x
  have he : e = 0 ∨ e = 1 := by
    have he' := e.isLt
    have he'' : e.val = 0 ∨ e.val = 1 := by omega
    rcases he'' with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  have hshift : ρ (p + m) = ρ p := by rw [map_add, halfReduction_halfCast, add_zero]
  have hphase : χ (p + m) = -χ p := by
    rw [AddChar.map_add_eq_mul, halfPeriod_char, mul_neg, mul_one]
  rcases he with rfl | rfl
  · rw [parityVertices_zero]
    rw [char_action_even P p u]
    simp only [char_mul_evenVertex, hshift, map_neg, ← add_mul, diagonal_add_antidiagonal]
    by_cases hk : ρ p = -ρ p
    · simp only [withinStep, transferCoeff, ← hk, ite_true, zero_mul, add_zero]
      ring
    · simp only [withinStep, transferCoeff, ite_eq_right hk, add_zero]
  · rw [parityVertices_one]
    have hchar (t : ZMod N) : χ (t * (E u + 1)) = ω (ρ t * u) * χ t := by
      rw [mul_add, mul_one, AddChar.map_add_eq_mul, char_mul_evenVertex]
    rw [char_action_odd P p u]
    simp only [hchar, hshift, map_neg, hphase, full_char_neg]
    have hstay : diagonalCoeff P p * (ω (ρ p * u) * χ p) +
        antidiagonalCoeff P p * (ω (ρ p * u) * -χ p) =
        (conj (withinStep P (ρ p)) + χ p * stepTransform P.V (ρ p)) * ω (ρ p * u) := by
      calc
        _ = ((diagonalCoeff P p - antidiagonalCoeff P p) * χ p) * ω (ρ p * u) := by ring
        _ = _ := by rw [diagonal_sub_antidiagonal]
    rw [hstay]
    by_cases hk : ρ p = -ρ p
    · simp only [withinStep, transferCoeff, ← hk, ite_true, zero_mul, add_zero,
        map_add, stepTransform_conj]
      ring
    · simp only [withinStep, transferCoeff, ite_eq_right hk, add_zero, stepTransform_conj]
      have h := chi_mul_conj p
      congr 1
      calc
        _ = (χ p * conj (χ p)) * stepTransform P.Y (-ρ p) * ω ((-ρ p) * u) := by
          rw [h, one_mul]
        _ = _ := by ring

private theorem char_orthogonality (i p : ZMod N) :
    ∑ x : ZMod N, χ ((p - i) * x) = if i = p then (N : ℂ) else 0 := by
  split_ifs with h
  · simp [h, AddChar.map_zero_eq_one, ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one
      (ZMod.isPrimitive_stdAddChar N (sub_ne_zero.mpr (Ne.symm h)))

/-- The column at `p` has at most the two rows above its half-frequency and
the row at `-p`. The transfer term vanishes at a self-inverse half-frequency. -/
private theorem fourierMatrix_step_column {A : Matrix (ZMod N) (ZMod N) ℚ}
    (P : ParityStepSets r A) (i p : ZMod N) :
    fourierMatrix A i p =
      (if i = p then diagonalCoeff P p else 0) +
      (if i = p + m then antidiagonalCoeff P p else 0) +
      (if i = -p then transferCoeff P p else 0) := by
  classical
  have hchar (x : ZMod N) : (∑ v : ZMod N, (A x v : ℂ) * χ (p * v - i * x)) =
      (∑ v : ZMod N, (A x v : ℂ) * χ (p * v)) * χ (-(i * x)) := by
    simp only [sum_mul, sub_eq_add_neg, AddChar.map_add_eq_mul, mul_assoc]
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  have split (a b c z : ℂ) : (a + b + c) * z = a * z + b * z + c * z := by ring
  have extract (c : ℂ) (q : ZMod N) :
      (N : ℂ)⁻¹ * (∑ x : ZMod N, (c * χ (q * x)) * χ (-(i * x))) =
        if i = q then c else 0 := by
    simp only [mul_assoc, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg, ← sub_mul,
      ← mul_sum, char_orthogonality]
    split_ifs
    · rw [mul_comm c (N : ℂ), ← mul_assoc, inv_mul_cancel₀ hN, one_mul]
    · rw [mul_zero, mul_zero]
  simp only [fourierMatrix, hchar, char_action P p, split, sum_add_distrib]
  rw [mul_add, mul_add, extract, extract, extract]


private theorem reduce_shift (p : ZMod N) : ρ (p + m) = ρ p := by
  rw [map_add, halfReduction_halfCast, add_zero]

private theorem phase_shift (p : ZMod N) : χ (p + m) = -χ p := by
  rw [AddChar.map_add_eq_mul, halfPeriod_char, mul_neg, mul_one]

/-- The scalar conditions on the unnormalized transforms of the four step sets. -/
def PassesScalarTests {A : Matrix (ZMod N) (ZMod N) ℚ} (P : ParityStepSets r A) : Prop :=
  ∀ k : ZMod M,
    let a := stepTransform P.U k
    let b := stepTransform P.V k
    let x := stepTransform P.X k
    let y := stepTransform P.Y k
    if k ≠ -k ∧ y ≠ 0 then a = 0 ∧ b = 0 ∧ x = 0
    else
      let z := χ (k.val : ZMod N) * withinStep P k
      (a = b ∧ z.im = 0) ∨ (a + b = 0 ∧ z.re = 0)

private theorem antidiagonal_zero_iff {A : Matrix (ZMod N) (ZMod N) ℚ}
    (P : ParityStepSets r A) (p : ZMod N) :
    antidiagonalCoeff P p = 0 ↔
      stepTransform P.U (ρ p) = stepTransform P.V (ρ p) ∧
        (χ p * withinStep P (ρ p)).im = 0 := by
  have hU : (stepTransform P.U (ρ p)).im = 0 := Complex.conj_eq_iff_im.1
    ((stepTransform_conj _ _).trans (stepTransform_neg_of_symmetric _ P.neg_mem_U _))
  have hV : (stepTransform P.V (ρ p)).im = 0 := Complex.conj_eq_iff_im.1
    ((stepTransform_conj _ _).trans (stepTransform_neg_of_symmetric _ P.neg_mem_V _))
  constructor
  · intro h
    have hr := congrArg Complex.re h
    have hi := congrArg Complex.im h
    simp only [antidiagonalCoeff, Complex.add_re, Complex.add_im, Complex.div_ofNat_re,
      Complex.div_ofNat_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re,
      Complex.zero_im, hU, hV, zero_mul, mul_zero, one_mul, sub_zero, zero_add, zero_div] at hr hi
    exact ⟨Complex.ext (by linarith) (hU.trans hV.symm), by simpa only [Complex.mul_im] using hi⟩
  · rintro ⟨hab, hz⟩
    simp [antidiagonalCoeff, hab, hz]

private theorem diagonal_pair_zero_iff {A : Matrix (ZMod N) (ZMod N) ℚ}
    (P : ParityStepSets r A) (p : ZMod N) :
    (diagonalCoeff P p = 0 ∧ diagonalCoeff P (p + m) = 0) ↔
      (stepTransform P.U (ρ p) + stepTransform P.V (ρ p) = 0 ∧
        (χ p * withinStep P (ρ p)).re = 0) := by
  simp only [diagonalCoeff, reduce_shift, phase_shift, neg_mul, Complex.neg_re,
    Complex.ofReal_neg]
  constructor
  · rintro ⟨h₁, h₂⟩
    constructor
    · linear_combination h₁ + h₂
    · have h : ((χ p * withinStep P (ρ p)).re : ℂ) = 0 := by
        linear_combination (h₁ - h₂) / 2
      exact_mod_cast h
  · rintro ⟨hz, hre⟩
    simp [hz, hre]

private theorem transfer_ne_zero_iff {A : Matrix (ZMod N) (ZMod N) ℚ}
    (P : ParityStepSets r A) (p : ZMod N) :
    transferCoeff P p ≠ 0 ↔ ρ p ≠ -ρ p ∧ stepTransform P.Y (ρ p) ≠ 0 := by
  rw [transferCoeff, ← stepTransform_conj]
  by_cases h : ρ p = -ρ p
  · rw [ite_eq_left h]
    exact ⟨fun hn ↦ (hn rfl).elim, fun hn ↦ (hn.1 h).elim⟩
  · rw [ite_eq_right h]
    have hconj (z : ℂ) : conj z ≠ 0 ↔ z ≠ 0 := by
      constructor
      · intro hn hz
        exact hn (by rw [hz, map_zero])
      · intro hn hz
        apply hn
        exact (starRingEnd ℂ).injective (by simpa only [map_zero] using hz)
    rw [mul_ne_zero_iff, hconj]
    exact and_congr (iff_of_true (chi_ne_zero p) h) Iff.rfl

private theorem distinct_rows (p : ZMod N) :
    p + m ≠ p ∧ (ρ p ≠ -ρ p → -p ≠ p ∧ -p ≠ p + m) := by
  constructor
  · intro h
    apply halfPeriod_ne_zero (r := r)
    exact add_eq_left.mp h
  · intro h
    constructor
    · intro he
      exact h ((congrArg ρ he).symm.trans (map_neg ρ p))
    · intro he
      exact h ((reduce_shift p).symm.trans ((congrArg ρ he).symm.trans (map_neg ρ p)))

private theorem sparse_iff_coefficient_cases {A : Matrix (ZMod N) (ZMod N) ℚ}
    (P : ParityStepSets r A) :
    SparseColumns (fourierMatrix A) ↔ ∀ p : ZMod N,
      if transferCoeff P p ≠ 0 then diagonalCoeff P p = 0 ∧ antidiagonalCoeff P p = 0
      else diagonalCoeff P p = 0 ∨ antidiagonalCoeff P p = 0 := by
  have hentry₁ (p : ZMod N) : fourierMatrix A p p = diagonalCoeff P p := by
    have hshift := (distinct_rows p).1
    rw [fourierMatrix_step_column P]
    by_cases h : transferCoeff P p = 0
    · simp only [h, Ne.symm hshift, ite_true, ite_false, ite_self, add_zero]
    · have hdist := (distinct_rows p).2 ((transfer_ne_zero_iff P p).1 h).1
      simp only [Ne.symm hdist.1, Ne.symm hshift, ite_true, ite_false, add_zero]
  have hentry₂ (p : ZMod N) : fourierMatrix A (p + m) p = antidiagonalCoeff P p := by
    have hshift := (distinct_rows p).1
    rw [fourierMatrix_step_column P]
    by_cases h : transferCoeff P p = 0
    · simp only [h, hshift, ite_true, ite_false, ite_self, add_zero, zero_add]
    · have hdist := (distinct_rows p).2 ((transfer_ne_zero_iff P p).1 h).1
      simp only [Ne.symm hdist.2, hshift, ite_true, ite_false, add_zero, zero_add]
  constructor
  · intro hs p
    by_cases h : transferCoeff P p ≠ 0
    · have hdist := (distinct_rows p).2 ((transfer_ne_zero_iff P p).1 h).1
      have hentry₃ : fourierMatrix A (-p) p ≠ 0 := by
        simpa only [fourierMatrix_step_column P, hdist.1, hdist.2, ite_true, ite_false,
          zero_add] using h
      rw [ite_eq_left h, ← hentry₁ p, ← hentry₂ p]
      exact ⟨by by_contra! h₁; exact hdist.1 (hs _ _ p hentry₃ h₁),
        by by_contra! h₂; exact hdist.2 (hs _ _ p hentry₃ h₂)⟩
    · rw [ite_eq_right h, ← hentry₁ p, ← hentry₂ p]
      by_contra! hh
      exact (distinct_rows p).1 (hs _ _ p hh.2 hh.1)
  · intro h i j p hi hj
    specialize h p
    by_cases ht : transferCoeff P p ≠ 0
    · rw [ite_eq_left ht] at h
      have he (q : ZMod N) (hq : fourierMatrix A q p ≠ 0) : q = -p := by
        by_contra! hne
        simp [fourierMatrix_step_column P, h.1, h.2, hne] at hq
      exact (he i hi).trans (he j hj).symm
    · have ht' : transferCoeff P p = 0 := by simpa using ht
      rw [ite_eq_right ht] at h
      rcases h with hd | ha
      · have he (q : ZMod N) (hq : fourierMatrix A q p ≠ 0) : q = p + m := by
          by_contra! hne
          simp only [fourierMatrix_step_column P, ht', hd, hne, ite_false, ite_self,
            add_zero, ne_eq, not_true_eq_false] at hq
        exact (he i hi).trans (he j hj).symm
      · have he (q : ZMod N) (hq : fourierMatrix A q p ≠ 0) : q = p := by
          by_contra! hne
          simp [fourierMatrix_step_column P, ht', ha, hne] at hq
        exact (he i hi).trans (he j hj).symm

private theorem frequency_lifts (p : ZMod N) :
    p = ((ρ p).val : ZMod N) ∨ p = ((ρ p).val : ZMod N) + m := by
  have h : ρ (p - ((ρ p).val : ZMod N)) = 0 := by
    rw [map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  rcases (halfReduction_eq_zero_iff _).1 h with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (eq_add_of_sub_eq' h)

/-- The two scalar tests are exactly column sparsity in the original Fourier basis. -/
theorem sparseColumns_iff_scalarTests {A : Matrix (ZMod N) (ZMod N) ℚ}
    (P : ParityStepSets r A) : SparseColumns (fourierMatrix A) ↔ PassesScalarTests P := by
  rw [sparse_iff_coefficient_cases P]
  constructor
  · intro h k
    let p : ZMod N := k.val
    have hp : ρ p = k := by rw [show p = (k.val : ZMod N) from rfl, map_natCast,
      ZMod.natCast_zmod_val]
    have ht (q : ZMod N) (hq : ρ q = k) :
        transferCoeff P q ≠ 0 ↔ k ≠ -k ∧ stepTransform P.Y k ≠ 0 := by
      rw [transfer_ne_zero_iff, hq]
    have hshift : ρ (p + m) = k := (reduce_shift p).trans hp
    have h₁ := h p
    have h₂ := h (p + m)
    change if k ≠ -k ∧ stepTransform P.Y k ≠ 0 then
      stepTransform P.U k = 0 ∧ stepTransform P.V k = 0 ∧ stepTransform P.X k = 0
      else (stepTransform P.U k = stepTransform P.V k ∧ (χ p * withinStep P k).im = 0) ∨
        (stepTransform P.U k + stepTransform P.V k = 0 ∧ (χ p * withinStep P k).re = 0)
    by_cases hy : k ≠ -k ∧ stepTransform P.Y k ≠ 0
    · rw [ite_eq_left hy]
      rw [ite_eq_left ((ht p hp).2 hy)] at h₁
      rw [ite_eq_left ((ht (p + m) hshift).2 hy)] at h₂
      obtain ⟨hab, him⟩ := (antidiagonal_zero_iff P p).1 h₁.2
      obtain ⟨hs, hre⟩ := (diagonal_pair_zero_iff P p).1 ⟨h₁.1, h₂.1⟩
      simp only [hp, withinStep, ite_eq_right hy.1, add_zero] at hab him hs hre
      have hz : χ p * stepTransform P.X k = 0 := Complex.ext
        (hre.trans Complex.zero_re.symm) (him.trans Complex.zero_im.symm)
      exact ⟨by linear_combination (hs + hab) / 2, by linear_combination (hs - hab) / 2,
        (mul_eq_zero.mp hz).resolve_left (chi_ne_zero p)⟩
    · rw [ite_eq_right hy]
      rw [ite_eq_right ((ht p hp).not.2 hy)] at h₁
      rw [ite_eq_right ((ht (p + m) hshift).not.2 hy)] at h₂
      by_cases ha : antidiagonalCoeff P p = 0
      · exact Or.inl (by simpa only [hp] using (antidiagonal_zero_iff P p).1 ha)
      · have hb : antidiagonalCoeff P (p + m) ≠ 0 := by
          intro hb
          apply ha
          rw [antidiagonal_zero_iff] at hb ⊢
          simpa only [reduce_shift, phase_shift, neg_mul, Complex.neg_im, neg_eq_zero] using hb
        exact Or.inr (by simpa only [hp] using
          (diagonal_pair_zero_iff P p).1 ⟨h₁.resolve_right ha, h₂.resolve_right hb⟩)
  · intro h q
    let k := ρ q
    let p : ZMod N := k.val
    have hp : ρ p = k := by rw [show p = (k.val : ZMod N) from rfl, map_natCast,
      ZMod.natCast_zmod_val]
    specialize h k
    change (if k ≠ -k ∧ stepTransform P.Y k ≠ 0 then
      stepTransform P.U k = 0 ∧ stepTransform P.V k = 0 ∧ stepTransform P.X k = 0
      else (stepTransform P.U k = stepTransform P.V k ∧ (χ p * withinStep P k).im = 0) ∨
        (stepTransform P.U k + stepTransform P.V k = 0 ∧ (χ p * withinStep P k).re = 0)) at h
    by_cases hy : k ≠ -k ∧ stepTransform P.Y k ≠ 0
    · rw [ite_eq_left hy] at h
      rw [ite_eq_left ((transfer_ne_zero_iff P q).2 hy)]
      obtain ⟨ha, hb, hx⟩ := h
      change stepTransform P.U (ρ q) = 0 at ha
      change stepTransform P.V (ρ q) = 0 at hb
      change stepTransform P.X (ρ q) = 0 at hx
      have hk : ρ q ≠ -ρ q := hy.1
      exact ⟨by simp [diagonalCoeff, withinStep, hk, ha, hb, hx],
        by simp [antidiagonalCoeff, withinStep, hk, ha, hb, hx]⟩
    · rw [ite_eq_right hy] at h
      rw [ite_eq_right ((transfer_ne_zero_iff P q).not.2 hy)]
      rcases h with h | h
      · refine Or.inr ((antidiagonal_zero_iff P q).2 ⟨h.1, ?_⟩)
        change (χ q * withinStep P k).im = 0
        obtain he | he := frequency_lifts q
        · rw [show q = p from he]
          exact h.2
        · rw [show q = p + m from he, phase_shift, neg_mul, Complex.neg_im, h.2, neg_zero]
      · have h₀ := (diagonal_pair_zero_iff P p).2 (by simpa only [hp] using h)
        obtain he | he := frequency_lifts q
        · exact Or.inl (he.symm ▸ h₀.1)
        · exact Or.inl (he.symm ▸ h₀.2)

end D5.S3.Combinatorics.Graph.GuptaSharpTwoPower
