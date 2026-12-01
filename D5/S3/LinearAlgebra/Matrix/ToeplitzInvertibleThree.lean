/- GID: D5/S3/LinearAlgebra/Matrix/ToeplitzInvertibleThree
   generality: I
   mirror-B: none(waiver:d5-only-integration-scope)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Every invertible complex three-by-three matrix is an ordered product of three invertible ordinary Toeplitz matrices. -/

import D5.S3.Quantum.Matrix.Toeplitz.FactorizationRefutation
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Fin.Rev
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Three ordinary Toeplitz factors for every invertible complex matrix of size three

Section 5 of the proof of issue #36972 uses the displacement by two weighted
cyclic shifts. Its determinant is bilinear in the shifts. A constant nonzero
determinant is handled by simultaneous reversal, while an equation supported on
the diagonal of the shift parameters is handled by excluding finitely many cube
roots. The middle factor is recovered from the displacement's four interior
entries. The factor selection uses the image of the displacement and the
proportionality of the two bottom rows after normalization.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Matrix Polynomial
open D5.S3.Quantum.Matrix.Toeplitz.FactorizationRefutation (IsOrdinaryToeplitz)

namespace ToeplitzInvertibleThree

private abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℂ
private abbrev Vec3 := Fin 3 → ℂ

private lemma toeplitz_iff (M : Mat3) :
    IsOrdinaryToeplitz M ↔
      M 0 0 = M 1 1 ∧ M 0 1 = M 1 2 ∧ M 1 0 = M 2 1 ∧ M 1 1 = M 2 2 := by
  constructor
  · intro h
    exact ⟨h 0 0 (by decide) (by decide), h 0 1 (by decide) (by decide),
      h 1 0 (by decide) (by decide), h 1 1 (by decide) (by decide)⟩
  · rintro ⟨h00, h01, h10, h11⟩ i j hi hj
    fin_cases i <;> fin_cases j
    all_goals first | exact h00 | exact h01 | exact h10 | exact h11 | simp at hi hj

private def rev (A : Mat3) : Mat3 := A.submatrix Fin.rev Fin.rev

private lemma rev_rev (A : Mat3) : rev (rev A) = A := by
  ext i j
  simp [rev]

private lemma rev_mul (A B : Mat3) : rev (A * B) = rev A * rev B := by
  exact (Matrix.submatrix_mul_equiv A B Fin.rev Fin.revPerm Fin.rev).symm

private lemma rev_unit {A : Mat3} (h : IsUnit A) : IsUnit (rev A) := by
  rwa [Matrix.isUnit_iff_isUnit_det, show (rev A).det = A.det from
    Matrix.det_submatrix_equiv_self Fin.revPerm A, ← Matrix.isUnit_iff_isUnit_det]

private lemma rev_toeplitz {A : Mat3} (h : IsOrdinaryToeplitz A) :
    IsOrdinaryToeplitz (rev A) := by
  obtain ⟨h0, h1, h2, h3⟩ := (toeplitz_iff A).mp h
  exact (toeplitz_iff _).mpr ⟨h3.symm, h2.symm, h1.symm, h0.symm⟩

private def flip (A : Mat3) : Mat3 := (rev A)ᵀ
private def reverseVec (x : Vec3) : Vec3 := x ∘ Fin.rev

private lemma flip_mul (A B : Mat3) : flip (A * B) = flip B * flip A := by
  rw [flip, rev_mul, transpose_mul]
  rfl

private lemma flip_sub (A B : Mat3) : flip (A - B) = flip A - flip B := rfl

private lemma flip_toeplitz {A : Mat3} (h : IsOrdinaryToeplitz A) :
    IsOrdinaryToeplitz (flip A) := by
  obtain ⟨h0, h1, h2, h3⟩ := (toeplitz_iff _).mp (rev_toeplitz h)
  exact (toeplitz_iff _).mpr ⟨h0, h2, h1, h3⟩

private lemma flip_unit {A : Mat3} (h : IsUnit A) : IsUnit (flip A) :=
  (Matrix.isUnit_transpose (A := rev A)).mpr (rev_unit h)

private lemma flip_vecMul (A : Mat3) (w : Vec3) :
    w ᵥ* flip A = reverseVec (A *ᵥ reverseVec w) := by
  funext i
  fin_cases i <;>
    simp [flip, rev, reverseVec, Matrix.vecMul, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    ring

private def shift (u : ℂ) : Mat3 := !![0, 0, u; 1, 0, 0; 0, 1, 0]
private def displacement (A : Mat3) (u v : ℂ) : Mat3 := shift u * A - A * shift v

private lemma flip_shift (u : ℂ) : flip (shift u) = shift u := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma flip_displacement (A : Mat3) (u v : ℂ) :
    flip (displacement A u v) = -displacement (flip A) v u := by
  simp [displacement, flip_sub, flip_mul, flip_shift, neg_sub]

private lemma toeplitz_displacement (A : Mat3) (u v : ℂ) :
    IsOrdinaryToeplitz A ↔
      ∀ (i j : Fin 3), i ≠ 0 → j ≠ 2 → displacement A u v i j = 0 := by
  rw [toeplitz_iff]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩ i j hi hj
    fin_cases i <;> fin_cases j <;>
      simp_all [displacement, shift, Matrix.mul_apply, Fin.sum_univ_three, Matrix.sub_apply, Matrix.vecMul, dotProduct]
  · intro h
    have h0 := h 1 0 (by decide) (by decide)
    have h1 := h 1 1 (by decide) (by decide)
    have h2 := h 2 0 (by decide) (by decide)
    have h3 := h 2 1 (by decide) (by decide)
    simp [displacement, shift, Matrix.mul_apply, Fin.sum_univ_three, Matrix.sub_apply, Matrix.vecMul, dotProduct, sub_eq_zero] at h0 h1 h2 h3
    exact ⟨h0, h1, h2, h3⟩

private def leftFactor (u : ℂ) (x : Vec3) : Mat3 :=
  !![x 0, u * x 2, u * x 1; x 1, x 0, u * x 2; x 2, x 1, x 0]

private def rightFactor (v : ℂ) (y : Vec3) : Mat3 := flip (leftFactor v (reverseVec y))

private lemma left_toeplitz (u : ℂ) (x : Vec3) : IsOrdinaryToeplitz (leftFactor u x) :=
  (toeplitz_iff _).mpr ⟨rfl, rfl, rfl, rfl⟩

private lemma left_col (u : ℂ) (x : Vec3) : (leftFactor u x).col 0 = x := by
  funext i
  fin_cases i <;> rfl

private lemma right_row (v : ℂ) (y : Vec3) : (rightFactor v y).row 2 = y := by
  funext i
  fin_cases i <;> rfl

private lemma left_commutes (u : ℂ) (x : Vec3) :
    shift u * leftFactor u x = leftFactor u x * shift u := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [shift, leftFactor, Matrix.mul_apply, Fin.sum_univ_three, mul_comm]

private lemma right_commutes (v : ℂ) (y : Vec3) :
    shift v * rightFactor v y = rightFactor v y * shift v := by
  simpa [flip_mul, flip_shift, rightFactor] using
    (congrArg flip (left_commutes v (reverseVec y))).symm

private abbrev tests (u : ℂ) : Type := {z : ℂ // z ^ 3 = u}
private def testRow (z : ℂ) : Vec3 := ![1, z, z ^ 2]
private def testCol (z : ℂ) : Vec3 := reverseVec (testRow z)

private lemma tests_finite (u : ℂ) : Finite (tests u) := by
  have hp : (X ^ 3 - C u : ℂ[X]) ≠ 0 := by
    intro h
    have := congrArg (fun p : ℂ[X] => p.coeff 3) h
    norm_num [coeff_sub, coeff_X_pow, coeff_C] at this
  have hroot : ∀ z : tests u, (z : ℂ) ∈ (X ^ 3 - C u : ℂ[X]).roots := by
    intro z
    rw [mem_roots hp]
    simpa [IsRoot, sub_eq_zero] using z.property
  exact Finite.of_injective
    (fun z : tests u => (⟨z, hroot z⟩ : {w // w ∈ (X ^ 3 - C u : ℂ[X]).roots})) (by
      intro x y h
      exact Subtype.ext (congrArg (fun w : {w // w ∈ (X ^ 3 - C u : ℂ[X]).roots} => w.val) h))

private lemma testRow_shift (u z : ℂ) (hz : z ^ 3 = u) :
    testRow z ᵥ* shift u = z • testRow z := by
  subst u
  funext i
  fin_cases i <;>
    simp [shift, testRow, Matrix.vecMul, dotProduct, Fin.sum_univ_three, pow_succ']

private lemma testRow_ne_zero (z : ℂ) : testRow z ≠ 0 := by
  intro h
  have := congrFun h 0
  norm_num [testRow] at this

private lemma eval_left_factor (u : ℂ) (x : Vec3)
    (h : ∀ z : tests u, testRow z ⬝ᵥ x ≠ 0) : IsUnit (leftFactor u x) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq u (n := 3) (by decide)
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (-3 : ℂ) (n := 2) (by decide)
  let ω := (s - 1) / 2
  have hω' : ω ^ 2 + ω + 1 = 0 := by
    dsimp [ω]
    linear_combination hs / 4
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω'
  let z₀ : tests u := ⟨r, hr⟩
  let z₁ : tests u := ⟨r * ω, by rw [mul_pow, hω3, mul_one, hr]⟩
  let z₂ : tests u := ⟨r * ω ^ 2, by rw [mul_pow, pow_right_comm, hω3, one_pow, mul_one, hr]⟩
  have hω4 : ω ^ 4 = ω := by rw [show (4 : ℕ) = 3 + 1 by decide, pow_add, hω3, one_mul, pow_one]
  have pair (a b c : ℂ) :
      (a + ω * b + ω ^ 2 * c) * (a + ω ^ 2 * b + ω * c) =
        a ^ 2 + b ^ 2 + c ^ 2 - a * b - a * c - b * c := by
    calc
      _ = a ^ 2 + (ω + ω ^ 2) * (a * b + a * c) +
          ω ^ 3 * (b ^ 2 + c ^ 2) + (ω ^ 2 + ω ^ 4) * b * c := by ring
      _ = _ := by
        rw [hω3, hω4, add_comm ω (ω ^ 2), show ω ^ 2 + ω = -1 by linear_combination hω']
        ring
  have fact : (leftFactor u x).det =
      (testRow z₀ ⬝ᵥ x) * ((testRow z₁ ⬝ᵥ x) * (testRow z₂ ⬝ᵥ x)) := by
    have eq₀ : testRow z₀ ⬝ᵥ x = x 0 + (r * x 1) + (r ^ 2 * x 2) := by
      simp [testRow, dotProduct, Fin.sum_univ_three, z₀]
    have eq₁ : testRow z₁ ⬝ᵥ x = x 0 + ω * (r * x 1) + ω ^ 2 * (r ^ 2 * x 2) := by
      simp [testRow, dotProduct, Fin.sum_univ_three, z₁]
      ring
    have eq₂ : testRow z₂ ⬝ᵥ x = x 0 + ω ^ 2 * (r * x 1) + ω * (r ^ 2 * x 2) := by
      simp [testRow, dotProduct, Fin.sum_univ_three, z₂, mul_pow, ← pow_mul, hω4]
      ring
    rw [eq₀, eq₁, eq₂, pair, ← hr]
    simp [Matrix.det_fin_three, leftFactor]
    ring
  rw [fact]
  exact mul_ne_zero (h z₀) (mul_ne_zero (h z₁) (h z₂))


private lemma left_test_ne_of_ne {A : Mat3} (hA : IsUnit A) {u v : ℂ} (huv : u ≠ v)
    (z : tests u) : testRow z ᵥ* displacement A u v ≠ 0 := by
  intro he
  let w := testRow z ᵥ* A
  have hw : w ≠ 0 := by
    intro hz
    apply testRow_ne_zero z
    exact (Matrix.vecMul_injective_iff_isUnit.mpr hA) (by simpa [w] using hz)
  have htest := testRow_shift u z z.property
  rw [displacement, Matrix.vecMul_sub, ← Matrix.vecMul_vecMul, htest, Matrix.smul_vecMul,
    ← Matrix.vecMul_vecMul, sub_eq_zero] at he
  change (z : ℂ) • w = w ᵥ* shift v at he
  have h0 := congrFun he 0
  have h1 := congrFun he 1
  have h2 := congrFun he 2
  simp [shift, Matrix.vecMul, dotProduct, Fin.sum_univ_three] at h0 h1 h2
  have h3 : ((z : ℂ) ^ 3 - v) * w 0 = 0 := by
    linear_combination (z : ℂ) ^ 2 * h0 + (z : ℂ) * h1 + h2
  have hw0 : w 0 = 0 := (mul_eq_zero.mp h3).resolve_left (by
    rw [z.property]
    exact sub_ne_zero.mpr huv)
  simp [hw0] at h0
  simp [← h0] at h1
  exact hw (by funext i; fin_cases i <;> simp [hw0, ← h0, ← h1])

private lemma flip_flip (A : Mat3) : flip (flip A) = A := by
  ext i j
  simp [flip, rev]

private lemma flip_scalar (a : ℂ) : flip (a • (1 : Mat3)) = a • 1 := by
  ext i j
  simp [flip, rev, Matrix.one_apply, Fin.rev_inj, eq_comm]

private lemma right_tests_of_flip (A : Mat3) (u v : ℂ)
    (h : ∀ z : tests v, testRow z ᵥ* displacement (flip A) v u ≠ 0) :
    ∀ z : tests v, displacement A u v *ᵥ testCol z ≠ 0 := by
  intro z hz
  have he : testRow z ᵥ* flip (displacement A u v) = 0 := by
    rw [flip_vecMul]
    change reverseVec (displacement A u v *ᵥ testCol z) = 0
    rw [hz]
    rfl
  rw [flip_displacement, Matrix.vecMul_neg, neg_eq_zero] at he
  exact h z he

/-- For a nonscalar input, vanishing of a left test at a common shift imposes
a nonzero polynomial equation on the cube root of the shift. -/
private lemma left_exception (A : Mat3) (hn : ∀ a : ℂ, A ≠ a • 1) :
    ∃ p : ℂ[X], p ≠ 0 ∧
      ∀ z : ℂ, testRow z ᵥ* displacement A (z ^ 3) (z ^ 3) = 0 → p.eval z = 0 := by
  let p : ℂ[X] := C (A 2 0) * X ^ 3 + C (A 1 0 - A 2 1) * X ^ 2 +
    C (A 0 0 - A 1 1) * X - C (A 0 1)
  let q : ℂ[X] := C (A 2 1) * X ^ 3 + C (A 1 1 - A 2 2) * X ^ 2 +
    C (A 0 1 - A 1 2) * X - C (A 0 2)
  have ep (z : ℂ) : p.eval z = (testRow z ᵥ* displacement A (z ^ 3) (z ^ 3)) 0 := by
    simp [p, displacement, shift, testRow, Matrix.vecMul, Matrix.mul_apply,
      Matrix.sub_apply, dotProduct, Fin.sum_univ_three]
    ring
  have eq (z : ℂ) : q.eval z = (testRow z ᵥ* displacement A (z ^ 3) (z ^ 3)) 1 := by
    simp [q, displacement, shift, testRow, Matrix.vecMul, Matrix.mul_apply,
      Matrix.sub_apply, dotProduct, Fin.sum_univ_three]
    ring
  by_cases hp : p = 0
  · have hq : q ≠ 0 := by
      intro hq
      have p0 := congrArg (fun f : ℂ[X] => f.coeff 0) hp
      have p1 := congrArg (fun f : ℂ[X] => f.coeff 1) hp
      have p2 := congrArg (fun f : ℂ[X] => f.coeff 2) hp
      have p3 := congrArg (fun f : ℂ[X] => f.coeff 3) hp
      have q0 := congrArg (fun f : ℂ[X] => f.coeff 0) hq
      have q1 := congrArg (fun f : ℂ[X] => f.coeff 1) hq
      have q2 := congrArg (fun f : ℂ[X] => f.coeff 2) hq
      have q3 := congrArg (fun f : ℂ[X] => f.coeff 3) hq
      simp only [p, q, coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X,
        coeff_C, coeff_zero] at p0 p1 p2 p3 q0 q1 q2 q3
      norm_num [sub_eq_zero] at p0 p1 p2 p3 q0 q1 q2 q3
      apply hn (A 2 2)
      ext i j
      fin_cases i <;> fin_cases j <;> simp_all
    exact ⟨q, hq, fun z hz => by rw [eq, hz]; rfl⟩
  · exact ⟨p, hp, fun z hz => by rw [ep, hz]; rfl⟩

private lemma common_shift (A : Mat3) (hn : ∀ a : ℂ, A ≠ a • 1) :
    ∃ t : ℂ, (∀ z : tests t, testRow z ᵥ* displacement A t t ≠ 0) ∧
      (∀ z : tests t, displacement A t t *ᵥ testCol z ≠ 0) := by
  obtain ⟨p, hp, hleft⟩ := left_exception A hn
  obtain ⟨q, hq, hright⟩ := left_exception (flip A) (by
    intro a he
    exact hn a (by simpa [flip_flip, flip_scalar] using congrArg flip he))
  have hfinite : Set.Finite ((fun z : ℂ => z ^ 3) ''
      ({z | z ∈ p.roots} ∪ {z | z ∈ q.roots})) :=
    (p.roots.finite_toSet.union q.roots.finite_toSet).image _
  obtain ⟨t, ht⟩ := hfinite.exists_notMem
  refine ⟨t, ?_, right_tests_of_flip A t t ?_⟩
  · intro z hz
    apply ht
    refine ⟨z, Or.inl ((mem_roots hp).mpr ?_), z.property⟩
    apply hleft z
    rwa [z.property]
  · intro z hz
    apply ht
    refine ⟨z, Or.inr ((mem_roots hq).mpr ?_), z.property⟩
    apply hright z
    rwa [z.property]

private def dispDet (A : Mat3) (u v : ℂ) : ℂ := (displacement A u v).det

private lemma displacement_entries (A : Mat3) (u v : ℂ) :
    displacement A u v =
      !![u * A 2 0 - A 0 1, u * A 2 1 - A 0 2, u * A 2 2 - v * A 0 0;
         A 0 0 - A 1 1, A 0 1 - A 1 2, A 0 2 - v * A 1 0;
         A 1 0 - A 2 1, A 1 1 - A 2 2, A 1 2 - v * A 2 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [displacement, shift, Matrix.mul_apply, Matrix.sub_apply, Matrix.vecMul,
      dotProduct, Fin.sum_univ_three, mul_comm]

private def coeffA (A : Mat3) : ℂ := dispDet A 0 0
private def coeffB (A : Mat3) : ℂ := dispDet A 1 0 - coeffA A
private def coeffC (A : Mat3) : ℂ := dispDet A 0 1 - coeffA A
private def coeffD (A : Mat3) : ℂ := dispDet A 1 1 - coeffA A - coeffB A - coeffC A

private lemma dispDet_formula (A : Mat3) (u v : ℂ) :
    dispDet A u v = coeffA A + coeffB A * u + coeffC A * v + coeffD A * u * v := by
  simp [coeffD, coeffC, coeffB, coeffA, dispDet, displacement_entries, Matrix.det_fin_three]
  ring

private lemma dispDet_rev_axes (A : Mat3) :
    dispDet (rev A) 0 1 = -coeffD A - coeffB A := by
  simp [coeffD, coeffC, coeffB, coeffA, dispDet, displacement_entries,
    Matrix.det_fin_three, rev]
  ring

/-- A bilinear equation has a zero away from the diagonal, except for a nonzero
constant or a nonzero multiple of the difference of its two variables. -/
private lemma bilinear_zero (a b c d : ℂ) :
    (∃ u v : ℂ, u ≠ v ∧ a + b * u + c * v + d * u * v = 0) ∨
      (b = 0 ∧ c = 0 ∧ d = 0) ∨ (a = 0 ∧ b + c = 0 ∧ d = 0) := by
  let den : ℂ[X] := C d * X + C c
  let diag : ℂ[X] := C d * X ^ 2 + C (b + c) * X + C a
  by_cases hden : den = 0
  · have hc := congrArg (fun p : ℂ[X] => p.coeff 0) hden
    have hd := congrArg (fun p : ℂ[X] => p.coeff 1) hden
    norm_num [den, coeff_add, coeff_C_mul, coeff_C, coeff_X] at hc hd
    by_cases hb : b = 0
    · exact Or.inr (Or.inl ⟨hb, hc, hd⟩)
    · refine Or.inl ⟨-a / b, -a / b + 1, by simp, ?_⟩
      rw [hc, hd]
      field_simp
      ring
  by_cases hdiag : diag = 0
  · have ha := congrArg (fun p : ℂ[X] => p.coeff 0) hdiag
    have hbc := congrArg (fun p : ℂ[X] => p.coeff 1) hdiag
    have hd := congrArg (fun p : ℂ[X] => p.coeff 2) hdiag
    norm_num [diag, coeff_add, coeff_C_mul, coeff_C, coeff_X_pow, coeff_X] at ha hbc hd
    exact Or.inr (Or.inr ⟨ha, hbc, hd⟩)
  have hp := mul_ne_zero hden hdiag
  obtain ⟨u, hu⟩ := (den * diag).roots.finite_toSet.exists_notMem
  have hnon : (den * diag).eval u ≠ 0 := fun he => hu ((mem_roots hp).mpr he)
  have hdenu : d * u + c ≠ 0 := by
    intro he
    apply hnon
    simp [den, he]
  have hdiagu : d * u ^ 2 + (b + c) * u + a ≠ 0 := by
    intro he
    apply hnon
    simp [diag, he]
  let v := -(a + b * u) / (d * u + c)
  have hprod : (d * u + c) * v = -(a + b * u) := by
    dsimp [v]
    field_simp
  refine Or.inl ⟨u, v, ?_, ?_⟩
  · intro he
    rw [← he] at hprod
    apply hdiagu
    linear_combination hprod
  · linear_combination hprod

private def Suitable (A : Mat3) (u v : ℂ) : Prop :=
  dispDet A u v = 0 ∧
    (∀ z : tests u, testRow z ᵥ* displacement A u v ≠ 0) ∧
    (∀ z : tests v, displacement A u v *ᵥ testCol z ≠ 0)

private lemma suitable_of_ne {A : Mat3} (hA : IsUnit A) {u v : ℂ}
    (huv : u ≠ v) (hdet : dispDet A u v = 0) : Suitable A u v :=
  ⟨hdet, left_test_ne_of_ne hA huv,
    right_tests_of_flip A u v (left_test_ne_of_ne (flip_unit hA) huv.symm)⟩

private lemma exists_suitable (A : Mat3) (hA : IsUnit A) (hn : ∀ a : ℂ, A ≠ a • 1) :
    (∃ u v : ℂ, Suitable A u v) ∨ (∃ u v : ℂ, Suitable (rev A) u v) := by
  rcases bilinear_zero (coeffA A) (coeffB A) (coeffC A) (coeffD A) with
    ⟨u, v, huv, he⟩ | ⟨hb, hc, hd⟩ | ⟨ha, hbc, hd⟩
  · exact Or.inl ⟨u, v, suitable_of_ne hA huv ((dispDet_formula A u v).trans he)⟩
  · by_cases ha : coeffA A = 0
    · exact Or.inl ⟨0, 1, suitable_of_ne hA zero_ne_one (by
        rw [dispDet_formula, ha, hb, hc, hd]
        simp)⟩
    · exact Or.inr ⟨0, 1, suitable_of_ne (rev_unit hA) zero_ne_one (by
        rw [dispDet_rev_axes, hb, hd]
        simp)⟩
  · obtain ⟨t, hl, hr⟩ := common_shift A hn
    refine Or.inl ⟨t, t, ?_, hl, hr⟩
    rw [dispDet_formula, ha, hd]
    linear_combination t * hbc


private lemma test_dot_nonzero {D : Mat3} {u : ℂ}
    (h : ∀ z : tests u, testRow z ᵥ* D ≠ 0) (z : tests u) :
    ∃ c : Vec3, testRow z ⬝ᵥ (D *ᵥ c) ≠ 0 := by
  by_contra! hz
  apply h z
  funext j
  have hj := hz (Pi.single j 1)
  rw [dotProduct_mulVec, dotProduct_single, mul_one] at hj
  exact hj

/-- Choose the first-column vector in the displacement image. If that image
is not a line, avoid all lines generated by the images of the right tests. -/
private lemma select_left (D : Mat3) (u v : ℂ)
    (hl : ∀ z : tests u, testRow z ᵥ* D ≠ 0) :
    ∃ c : Vec3, IsUnit (leftFactor u (D *ᵥ c)) ∧
      ((∀ d : Vec3, D *ᵥ d ∈ ℂ ∙ (D *ᵥ c)) ∨
       (∀ z : tests v, D *ᵥ c ∉ ℂ ∙ (D *ᵥ testCol z))) := by
  classical
  by_cases hline : ∃ z : tests v, ∀ d : Vec3, D *ᵥ d ∈ ℂ ∙ (D *ᵥ testCol z)
  · obtain ⟨z, hz⟩ := hline
    refine ⟨testCol z, eval_left_factor u _ ?_, Or.inl hz⟩
    intro y hy
    obtain ⟨d, hd⟩ := test_dot_nonzero hl y
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hz d)
    apply hd
    rw [← ha, dotProduct_smul, hy, smul_zero]
  push Not at hline
  let : Finite (tests u) := tests_finite u
  let : Finite (tests v) := tests_finite v
  let F : tests u ⊕ tests v → Submodule ℂ Vec3 := Sum.elim
    (fun z => LinearMap.ker ((dotProductBilin ℂ ℂ (testRow z)).comp D.mulVecLin))
    (fun z => (ℂ ∙ (D *ᵥ testCol z)).comap D.mulVecLin)
  obtain ⟨c, hc⟩ := Submodule.exists_forall_notMem_of_forall_ne_top F (by
    intro i hi
    cases i with
    | inl z =>
      obtain ⟨d, hd⟩ := test_dot_nonzero hl z
      apply hd
      have hm : d ∈ F (Sum.inl z) := by rw [hi]; trivial
      exact LinearMap.mem_ker.mp hm
    | inr z =>
      obtain ⟨d, hd⟩ := hline z
      apply hd
      show d ∈ F (Sum.inr z)
      rw [hi]
      trivial)
  exact ⟨c, eval_left_factor u _ (fun z he => hc (Sum.inl z) (LinearMap.mem_ker.mpr he)),
    Or.inr (fun z => hc (Sum.inr z))⟩

private lemma eval_right_factor (v : ℂ) (y : Vec3)
    (h : ∀ z : tests v, y ⬝ᵥ testCol z ≠ 0) : IsUnit (rightFactor v y) := by
  apply flip_unit
  apply eval_left_factor
  intro z
  convert h z using 1
  simp [testCol, testRow, reverseVec, dotProduct, Fin.sum_univ_three]
  ring

private abbrev e0 : Vec3 := Pi.single 0 1

/-- A singular displacement whose image contains the first coordinate vector
has proportional bottom rows. This determinant test uses only column operations. -/
private lemma bottom_minors_zero (Y : Mat3) (c : Vec3) (hc : Y *ᵥ c = e0)
    (hdet : Y.det = 0) (j k : Fin 3) : Y 1 j * Y 2 k = Y 1 k * Y 2 j := by
  let Z : Mat3 := of (fun i j' => ![c i, (Pi.single j 1 : Vec3) i,
    (Pi.single k 1 : Vec3) i] j')
  have hZ : Y * Z = !![1, Y 0 j, Y 0 k; 0, Y 1 j, Y 1 k; 0, Y 2 j, Y 2 k] := by
    have hcol (l : Fin 3) : (Y * Z).col l = Y *ᵥ Z.col l := rfl
    have hz0 : Z.col 0 = c := rfl
    have hz1 : Z.col 1 = Pi.single j 1 := rfl
    have hz2 : Z.col 2 = Pi.single k 1 := rfl
    have h0 := (hcol 0).trans (congrArg (Y *ᵥ ·) hz0) |>.trans hc
    have h1 := (hcol 1).trans (congrArg (Y *ᵥ ·) hz1) |>.trans (mulVec_single_one Y j)
    have h2 := (hcol 2).trans (congrArg (Y *ᵥ ·) hz2) |>.trans (mulVec_single_one Y k)
    ext i l
    fin_cases l
    · fin_cases i
      · simpa using congrFun h0 (0 : Fin 3)
      · simpa [Pi.single_eq_of_ne (show (1 : Fin 3) ≠ 0 by decide)] using congrFun h0 (1 : Fin 3)
      · simpa [Pi.single_eq_of_ne (show (2 : Fin 3) ≠ 0 by decide)] using congrFun h0 (2 : Fin 3)
    · fin_cases i <;> exact congrFun h1 _
    · fin_cases i <;> exact congrFun h2 _
  have hd : (Y * Z).det = 0 := by rw [det_mul, hdet, zero_mul]
  simpa [hZ, det_fin_three, sub_eq_zero] using hd

private lemma bottom_rows (Y : Mat3)
    (hm : ∀ j k : Fin 3, Y 1 j * Y 2 k = Y 1 k * Y 2 j) :
    ∃ y : Vec3, ∃ a b : ℂ, Y.row 1 = a • y ∧ Y.row 2 = b • y := by
  classical
  by_cases h : Y.row 1 = 0
  · exact ⟨Y.row 2, 0, 1, by simpa using h, by simp⟩
  · obtain ⟨j, hj⟩ : ∃ j : Fin 3, Y 1 j ≠ 0 := by
      by_contra! he
      exact h (funext he)
    refine ⟨Y.row 1, 1, Y 2 j / Y 1 j, by simp, ?_⟩
    funext k
    change Y 2 k = (Y 2 j / Y 1 j) * Y 1 k
    field_simp
    linear_combination hm j k

private lemma recover_displacement (A L H : Mat3) (u v : ℂ)
    (hA : IsUnit A) (hL : IsUnit L) (hH : IsUnit H)
    (hLP : shift u * L = L * shift u) (hHP : shift v * H = H * shift v)
    (hboundary : ∀ i j : Fin 3, i ≠ 0 → j ≠ 2 →
      (L⁻¹ * displacement A u v * H⁻¹) i j = 0) :
    ∃ T : Mat3, IsUnit T ∧ IsOrdinaryToeplitz T ∧ A = L * T * H := by
  let T := L⁻¹ * A * H⁻¹
  have hLd := (isUnit_iff_isUnit_det L).mp hL
  have hHd := (isUnit_iff_isUnit_det H).mp hH
  have hLinv : shift u * L⁻¹ = L⁻¹ * shift u := by
    apply hL.mul_left_cancel
    rw [← mul_assoc, ← hLP, mul_assoc, mul_nonsing_inv L hLd, mul_one,
      mul_nonsing_inv_cancel_left L (shift u) hLd]
  have hHinv : H⁻¹ * shift v = shift v * H⁻¹ := by
    apply hH.mul_right_cancel
    rw [mul_assoc, hHP, ← mul_assoc, nonsing_inv_mul H hHd, one_mul,
      mul_assoc, nonsing_inv_mul H hHd, mul_one]
  refine ⟨T, ((isUnit_nonsing_inv_iff.mpr hL).mul hA).mul (isUnit_nonsing_inv_iff.mpr hH),
    (toeplitz_displacement T u v).mpr ?_, ?_⟩
  · have he : displacement T u v = L⁻¹ * displacement A u v * H⁻¹ := by
      simp only [displacement, T, Matrix.mul_sub, Matrix.sub_mul]
      congr 1
      · rw [← Matrix.mul_assoc (shift u) (L⁻¹ * A), ← Matrix.mul_assoc (shift u) L⁻¹,
          hLinv, Matrix.mul_assoc L⁻¹ (shift u)]
      · simp only [Matrix.mul_assoc, hHinv]
    simpa only [he] using hboundary
  · dsimp [T]
    rw [Matrix.mul_assoc L, nonsing_inv_mul_cancel_right H (L⁻¹ * A) hHd,
      mul_nonsing_inv_cancel_left L A hLd]

private def HasFactorization (A : Mat3) : Prop :=
  ∃ L T H : Mat3, IsOrdinaryToeplitz L ∧ IsOrdinaryToeplitz T ∧ IsOrdinaryToeplitz H ∧
    IsUnit L ∧ IsUnit T ∧ IsUnit H ∧ A = L * T * H

private lemma factors_of_suitable (A : Mat3) (hA : IsUnit A) (u v : ℂ)
    (hs : Suitable A u v) : HasFactorization A := by
  let D := displacement A u v
  obtain ⟨hd, hl, hr⟩ := hs
  obtain ⟨c, hc, hcases⟩ := select_left D u v hl
  let L := leftFactor u (D *ᵥ c)
  let Y := L⁻¹ * D
  have hL := (isUnit_iff_isUnit_det L).mp hc
  have hcol : L *ᵥ e0 = D *ᵥ c := by rw [e0, mulVec_single_one, left_col]
  have hY (d : Vec3) : L *ᵥ (Y *ᵥ d) = D *ᵥ d := by
    change L *ᵥ ((L⁻¹ * D) *ᵥ d) = D *ᵥ d
    rw [mulVec_mulVec d L (L⁻¹ * D), ← Matrix.mul_assoc,
      mul_nonsing_inv _ hL, Matrix.one_mul]
  have hpre : Y *ᵥ c = e0 :=
    (Matrix.mulVec_injective_iff_isUnit.mpr hc) ((hY c).trans hcol.symm)
  have hlT : IsOrdinaryToeplitz L := left_toeplitz _ _
  have hlP : shift u * L = L * shift u := left_commutes _ _
  rcases hcases with hline | havoid
  · have hz (j : Fin 3) : ∃ a : ℂ, Y.col j = a • e0 := by
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hline (Pi.single j 1))
      refine ⟨a, (Matrix.mulVec_injective_iff_isUnit.mpr hc) ?_⟩
      rw [Matrix.mulVec_smul, hcol, ← mulVec_single_one Y, hY, ha]
    have hone : IsOrdinaryToeplitz (1 : Mat3) := (toeplitz_iff _).mpr (by simp)
    obtain ⟨T, hT, htT, he⟩ := recover_displacement A L 1 u v hA hc isUnit_one
      hlP (by simp) (by
        intro i j hi _
        obtain ⟨a, ha⟩ := hz j
        have he : Y i j = (a • e0) i := congrFun ha i
        simpa [Y, e0, hi, Pi.single_apply, inv_one] using he)
    exact ⟨L, T, 1, hlT, htT, hone, hc, hT, isUnit_one, he⟩
  · have hdet : Y.det = 0 := by
      change (L⁻¹ * D).det = 0
      rw [Matrix.det_mul, show D.det = 0 from hd, mul_zero]
    obtain ⟨y, a, b, ha, hb⟩ := bottom_rows Y (bottom_minors_zero Y c hpre hdet)
    have hy (z : tests v) : y ⬝ᵥ testCol z ≠ 0 := by
      intro hz
      have hz1 : (Y *ᵥ testCol z) 1 = 0 := by
        change Y.row 1 ⬝ᵥ testCol z = 0
        rw [ha, smul_dotProduct, hz, smul_zero]
      have hz2 : (Y *ᵥ testCol z) 2 = 0 := by
        change Y.row 2 ⬝ᵥ testCol z = 0
        rw [hb, smul_dotProduct, hz, smul_zero]
      let s := (Y *ᵥ testCol z) 0
      have hspan : Y *ᵥ testCol z = s • e0 := by
        funext i
        fin_cases i <;> simp [e0, s, hz1, hz2]
      have hscale : D *ᵥ testCol z = s • (D *ᵥ c) := by
        rw [← hY (testCol z), hspan, Matrix.mulVec_smul, hcol]
      have hs0 : s ≠ 0 := by
        intro he
        apply hr z
        change D *ᵥ testCol z = 0
        rw [hscale, he, zero_smul]
      apply havoid z
      exact Submodule.mem_span_singleton.mpr ⟨s⁻¹, by rw [hscale, smul_smul, inv_mul_cancel₀ hs0,
        one_smul]⟩
    let H := rightFactor v y
    have hH : IsUnit H := eval_right_factor _ _ hy
    have hHd := (isUnit_iff_isUnit_det H).mp hH
    have hrT : IsOrdinaryToeplitz H := flip_toeplitz (left_toeplitz _ _)
    have hrP : shift v * H = H * shift v := right_commutes _ _
    have hyH : y ᵥ* H⁻¹ = Pi.single 2 1 := by
      have hrow : y = (Pi.single 2 1 : Vec3) ᵥ* H := (single_vecMul H 2 1).trans
        (by simp only [one_smul]; exact right_row v y) |>.symm
      rw [hrow, vecMul_vecMul, mul_nonsing_inv _ hHd, vecMul_one]
    obtain ⟨T, hT, htT, he⟩ := recover_displacement A L H u v hA hc hH hlP hrP (by
      intro i j hi hj
      change (Y * H⁻¹).row i j = 0
      rw [row_mul_eq_vecMul_row]
      fin_cases i
      · exact (hi rfl).elim
      · change (Y.row 1 ᵥ* H⁻¹) j = 0
        rw [ha, Matrix.smul_vecMul, hyH]
        simp [hj]
      · change (Y.row 2 ᵥ* H⁻¹) j = 0
        rw [hb, Matrix.smul_vecMul, hyH]
        simp [hj])
    exact ⟨L, T, H, hlT, htT, hrT, hc, hT, hH, he⟩

/-- The full-rank branch of the dimension-three upper bound. Each factor is
an invertible ordinary Toeplitz matrix and the product is in the given order. -/
theorem exists_invertible_toeplitz_factorization
    (A : Matrix (Fin 3) (Fin 3) ℂ) (hA : IsUnit A) :
    ∃ L T H : Matrix (Fin 3) (Fin 3) ℂ,
      IsOrdinaryToeplitz L ∧ IsOrdinaryToeplitz T ∧ IsOrdinaryToeplitz H ∧
      IsUnit L ∧ IsUnit T ∧ IsUnit H ∧ A = L * T * H := by
  classical
  change HasFactorization A
  have hone : IsOrdinaryToeplitz (1 : Mat3) := (toeplitz_iff _).mpr (by simp)
  by_cases hscalar : ∃ a : ℂ, A = a • 1
  · obtain ⟨a, ha⟩ := hscalar
    have ht : IsOrdinaryToeplitz A := by
      rw [ha, toeplitz_iff]
      simp
    exact ⟨1, A, 1, hone, ht, hone, isUnit_one, hA, isUnit_one, by simp⟩
  push Not at hscalar
  rcases exists_suitable A hA hscalar with ⟨u, v, hs⟩ | ⟨u, v, hs⟩
  · exact factors_of_suitable A hA u v hs
  · obtain ⟨L, T, H, hl, ht, hh, hlu, htu, hhu, he⟩ :=
      factors_of_suitable (rev A) (rev_unit hA) u v hs
    refine ⟨rev L, rev T, rev H, rev_toeplitz hl, rev_toeplitz ht, rev_toeplitz hh,
      rev_unit hlu, rev_unit htu, rev_unit hhu, ?_⟩
    simpa [rev_rev, rev_mul] using congrArg rev he


/-- The rank-three input of the dimension-three claim in ordered list-product form. -/
theorem exists_ordered_toeplitz_product
    (A : Matrix (Fin 3) (Fin 3) ℂ) (hA : A.rank = 3) :
    ∃ F : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ,
      (∀ k, IsOrdinaryToeplitz (F k)) ∧ (∀ k, IsUnit (F k)) ∧ A = (List.ofFn F).prod := by
  have hunit : IsUnit A := Matrix.mulVec_surjective_iff_isUnit.mp
    (Matrix.mulVec_surjective_iff_rank_eq_card.mpr (by simpa using hA))
  obtain ⟨L, T, H, hL, hT, hH, huL, huT, huH, he⟩ :=
    exists_invertible_toeplitz_factorization A hunit
  let F : Fin 3 → Mat3 := ![L, T, H]
  refine ⟨F, ?_, ?_, ?_⟩
  · intro k
    fin_cases k
    · exact hL
    · exact hT
    · exact hH
  · intro k
    fin_cases k
    · exact huL
    · exact huT
    · exact huH
  · simpa [F, List.ofFn_succ, Matrix.mul_assoc] using he

end ToeplitzInvertibleThree
