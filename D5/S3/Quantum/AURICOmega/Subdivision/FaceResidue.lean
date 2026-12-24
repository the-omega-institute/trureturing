/- GID: D5/S3/Quantum/AURICOmega/Subdivision/FaceResidue
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/Subdivision/FaceResidue
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: For a real face multiplier theta and coordinates in Z[theta] written as integer polynomials, if m is odd or zero and m divides g(2) for every integer polynomial g vanishing at theta, a direction whose values at 2 sum to a multiple of m and are not all congruent modulo m never reaches a vertex or the centre under the backward face reading; if instead m divides g(-1) for every such g, a direction whose values at -1 are pairwise incongruent modulo m never reaches a point with two equal coordinates, and one whose values at -1 are not all congruent never reaches the centre. -/

import D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
The backward face reading `faceStep θ` of `MirrorLineAddress` is followed through residues. Let
`A` be a subring of `ℝ` containing `θ` and the coordinates, and let `φ : A →+* k` be a ring
homomorphism into a commutative ring. Two residues of `θ` give an invariant.

Residue `2`. If the residues of the coordinates sum to zero, the corner step multiplies all three
residues by `2`, since `x - y - z` has residue `2 x` when the sum vanishes, and the central step
multiplies them by `-2` and rotates them cyclically. So after `n` steps the residues are the
initial ones rotated `j` times and multiplied by `(-1) ^ j * 2 ^ n`, and their sum stays zero.
When `2` is not a zero divisor in `k`, the factor can be cancelled. A vertex has two vanishing
coordinates, so all three residues vanish there; the centre has three equal coordinates, so the
residues are equal there. Hence a direction whose residues sum to zero and are not all zero never
reaches a vertex, and one whose residues are not all equal never reaches the centre.

Residue `-1`. Then `(1, 1, 1)` is a common eigen-direction of the corner steps and the central
step, and the cyclic differences `(φ y - φ z, φ z - φ x, φ x - φ y)` evolve on their own: a
corner step exchanges two of them and multiplies all three by `-1`, the central step rotates
them and multiplies them by `-2`. No condition on the coordinate sum is needed. When `2` is not
a zero divisor, a direction whose residues are pairwise distinct never reaches a point with two
equal coordinates, which excludes every mirror line and in particular the vertices and the
centre, and a direction whose residues are not all equal never reaches the centre.

For a real multiplier `θ` and coordinates in `ℤ[θ]`, given as values `aeval θ p` of integer
polynomials `p`, the residue map is obtained by descending `p ↦ p(c) mod m` along evaluation at
`θ`, for `c = 2` or `c = -1`; this needs that `m` divides `g(c)` for every integer polynomial `g`
vanishing at `θ`, and then the class of `p(c)` modulo `m` depends only on `aeval θ p`. The number
`2` is not a zero divisor modulo `m` exactly when `m` is odd or `m = 0`, where `ZMod 0 = ℤ`.
Integer coordinates are the case of constant polynomials.
-/

namespace D5.S3.Quantum.AURICOmega.Subdivision.FaceResidue

open D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress Polynomial

section Residue

variable {k : Type*}

/-- Cyclic rotation of a triple: `(a, b, c) ↦ (c, a, b)`. -/
def rot (r : k × k × k) : k × k × k := (r.2.2, r.1, r.2.1)

/-- Cyclic differences of a triple: `(a, b, c) ↦ (b - c, c - a, a - b)`. -/
def cyclicDiff [Sub k] (r : k × k × k) : Fin 3 → k :=
  ![r.2.1 - r.2.2, r.2.2 - r.1, r.1 - r.2.1]

variable [CommRing k]

variable {A : Subring ℝ}

/-- When the multiplier has residue `2` and the residues of the coordinates sum to zero, after
`n` steps of the face reading the coordinates stay in `A`, their residues still sum to zero, and
the residues are the initial ones rotated `j` times and multiplied by `(-1) ^ j * 2 ^ n`, where
`j` counts the central steps. -/
theorem exists_residue_eq (φ : A →+* k) {θ : A} (hθ : φ θ = 2) {x y z : A}
    (hsum : φ x + φ y + φ z = 0) (n : ℕ) :
    ∃ (x' y' z' : A) (j : ℕ),
      (faceStep θ)^[n] ((x : ℝ), (y : ℝ), (z : ℝ)) = ((x' : ℝ), (y' : ℝ), (z' : ℝ)) ∧
      φ x' + φ y' + φ z' = 0 ∧
      (φ x', φ y', φ z') = ((-1) ^ j * 2 ^ n : k) • rot^[j] (φ x, φ y, φ z) := by
  induction n with
  | zero => exact ⟨x, y, z, 0, rfl, hsum, by simp⟩
  | succ n ih =>
    obtain ⟨a, b, c, j, he, hs, hR⟩ := ih
    rcases hv : rot^[j] (φ x, φ y, φ z) with ⟨v1, v2, v3⟩
    rw [hv] at hR
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at hR
    obtain ⟨ha, hb, hc⟩ := hR
    rw [Function.iterate_succ_apply', he]
    unfold faceStep
    dsimp only
    split_ifs
    · refine ⟨a - b - c, θ * b, θ * c, j, by push_cast; rfl, ?_, ?_⟩
      · simp only [map_sub, map_mul, hθ]; linear_combination hs
      · rw [hv]
        simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq, map_sub, map_mul, hθ]
        refine ⟨?_, ?_, ?_⟩
        · linear_combination (2 : k) * ha - hs
        · linear_combination (2 : k) * hb
        · linear_combination (2 : k) * hc
    · refine ⟨θ * a, b - a - c, θ * c, j, by push_cast; rfl, ?_, ?_⟩
      · simp only [map_sub, map_mul, hθ]; linear_combination hs
      · rw [hv]
        simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq, map_sub, map_mul, hθ]
        refine ⟨?_, ?_, ?_⟩
        · linear_combination (2 : k) * ha
        · linear_combination (2 : k) * hb - hs
        · linear_combination (2 : k) * hc
    · refine ⟨θ * a, θ * b, c - a - b, j, by push_cast; rfl, ?_, ?_⟩
      · simp only [map_sub, map_mul, hθ]; linear_combination hs
      · rw [hv]
        simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq, map_sub, map_mul, hθ]
        refine ⟨?_, ?_, ?_⟩
        · linear_combination (2 : k) * ha
        · linear_combination (2 : k) * hb
        · linear_combination (2 : k) * hc - hs
    · refine ⟨a + b - c, b + c - a, c + a - b, j + 1, by push_cast; rfl, ?_, ?_⟩
      · simp only [map_sub, map_add]; linear_combination hs
      · rw [Function.iterate_succ_apply', hv]
        simp only [rot, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq, map_sub, map_add]
        refine ⟨?_, ?_, ?_⟩
        · linear_combination hs - (2 : k) * hc
        · linear_combination hs - (2 : k) * ha
        · linear_combination hs - (2 : k) * hb

omit [CommRing k] in
/-- A triple whose rotation `rot^[j]` vanishes vanishes. -/
private theorem rot_iterate_eq_zero [Zero k] {r : k × k × k} (j : ℕ) (h : rot^[j] r = 0) :
    r = 0 := by
  induction j generalizing r with
  | zero => exact h
  | succ j ih =>
    have := ih (r := rot r) (by rwa [Function.iterate_succ_apply] at h)
    obtain ⟨r1, r2, r3⟩ := r
    simp only [rot, Prod.mk_eq_zero] at this ⊢
    exact ⟨this.2.1, this.2.2, this.1⟩

omit [CommRing k] in
/-- A triple whose rotation `rot^[j]` has three equal entries has three equal entries. -/
private theorem rot_iterate_all_eq {r : k × k × k} (j : ℕ)
    (h : (rot^[j] r).1 = (rot^[j] r).2.1 ∧ (rot^[j] r).2.1 = (rot^[j] r).2.2) :
    r.1 = r.2.1 ∧ r.2.1 = r.2.2 := by
  induction j generalizing r with
  | zero => exact h
  | succ j ih =>
    have := ih (r := rot r) (by rwa [Function.iterate_succ_apply] at h)
    obtain ⟨r1, r2, r3⟩ := r
    simp only [rot] at this ⊢
    exact ⟨this.2, by rw [← this.2, ← this.1]⟩

/-- When `2` is not a zero divisor, the factor `(-1) ^ j * 2 ^ n` cancels: it is not a zero
divisor either. -/
private theorem eq_zero_of_sign_two_pow_mul (h2 : ∀ a : k, 2 * a = 0 → a = 0) (j n : ℕ)
    {a : k} (h : ((-1) ^ j * 2 ^ n : k) * a = 0) : a = 0 := by
  induction n with
  | zero =>
    have : ((-1) ^ j : k) * (((-1) ^ j * 2 ^ 0 : k) * a) = a := by
      rw [pow_zero, mul_one, ← mul_assoc, ← pow_two, ← pow_mul, mul_comm j 2, pow_mul]; simp
    rw [← this, h, mul_zero]
  | succ n ih =>
    apply ih
    apply h2
    rw [← h]; ring

/-- If the multiplier has residue `2`, `2` is not a zero divisor in `k`, and the residues of the
coordinates sum to zero and are not all zero, then the face reading never reaches a vertex. -/
theorem faceStep_not_isVertex_of_residue (φ : A →+* k) (h2 : ∀ a : k, 2 * a = 0 → a = 0)
    {θ : A} (hθ : φ θ = 2) {x y z : A} (hsum : φ x + φ y + φ z = 0)
    (hne : ¬ (φ x = 0 ∧ φ y = 0 ∧ φ z = 0)) (n : ℕ) :
    ¬ IsVertex ((faceStep θ)^[n] ((x : ℝ), (y : ℝ), (z : ℝ))) := by
  obtain ⟨a, b, c, j, he, hs, hR⟩ := exists_residue_eq φ hθ hsum n
  rw [he]
  intro hv
  have e0 : ∀ u : A, (u : ℝ) = 0 → φ u = 0 := fun u hu => by
    have : u = 0 := Subtype.ext hu
    rw [this, map_zero]
  have hall : φ a = 0 ∧ φ b = 0 ∧ φ c = 0 := by
    rcases hv with ⟨h1, h2'⟩ | ⟨h1, h2'⟩ | ⟨h1, h2'⟩
    · have ha := e0 a h1; have hb := e0 b h2'
      exact ⟨ha, hb, by linear_combination hs - ha - hb⟩
    · have ha := e0 a h1; have hc := e0 c h2'
      exact ⟨ha, by linear_combination hs - ha - hc, hc⟩
    · have hb := e0 b h1; have hc := e0 c h2'
      exact ⟨by linear_combination hs - hb - hc, hb, hc⟩
  rcases hv' : rot^[j] (φ x, φ y, φ z) with ⟨v1, v2, v3⟩
  rw [hv', hall.1, hall.2.1, hall.2.2] at hR
  simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at hR
  have h0 : rot^[j] (φ x, φ y, φ z) = 0 := by
    rw [hv']
    simp only [Prod.mk_eq_zero]
    exact ⟨eq_zero_of_sign_two_pow_mul h2 j n hR.1.symm,
      eq_zero_of_sign_two_pow_mul h2 j n hR.2.1.symm,
      eq_zero_of_sign_two_pow_mul h2 j n hR.2.2.symm⟩
  have := rot_iterate_eq_zero j h0
  simp only [Prod.mk_eq_zero] at this
  exact hne this

/-- If the multiplier has residue `2`, `2` is not a zero divisor in `k`, and the residues of the
coordinates sum to zero and are not all equal, then the face reading never reaches the centre. -/
theorem faceStep_not_isCentre_of_residue (φ : A →+* k) (h2 : ∀ a : k, 2 * a = 0 → a = 0)
    {θ : A} (hθ : φ θ = 2) {x y z : A} (hsum : φ x + φ y + φ z = 0)
    (hne : ¬ (φ x = φ y ∧ φ y = φ z)) (n : ℕ) :
    ¬ IsCentre ((faceStep θ)^[n] ((x : ℝ), (y : ℝ), (z : ℝ))) := by
  obtain ⟨a, b, c, j, he, -, hR⟩ := exists_residue_eq φ hθ hsum n
  rw [he]
  intro hc
  obtain ⟨h1, h2'⟩ := hc
  have hab : a = b := Subtype.ext h1
  have hbc : b = c := Subtype.ext h2'
  rcases hv' : rot^[j] (φ x, φ y, φ z) with ⟨v1, v2, v3⟩
  rw [hv', hab, hbc] at hR
  simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at hR
  obtain ⟨e1, e2, e3⟩ := hR
  have h12 : v1 = v2 :=
    sub_eq_zero.1
      (eq_zero_of_sign_two_pow_mul h2 j n (by rw [mul_sub, ← e1, ← e2, sub_self]))
  have h23 : v2 = v3 :=
    sub_eq_zero.1
      (eq_zero_of_sign_two_pow_mul h2 j n (by rw [mul_sub, ← e2, ← e3, sub_self]))
  exact hne (rot_iterate_all_eq j (by rw [hv']; exact ⟨h12, h23⟩))

/-- The transposition of the last two positions of `Fin 3`, pointwise. -/
private theorem swap12 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 ∧ (Equiv.swap (1 : Fin 3) 2) 1 = 2 ∧
    (Equiv.swap (1 : Fin 3) 2) 2 = 1 := by decide
/-- The transposition of the outer positions of `Fin 3`, pointwise. -/
private theorem swap02 : (Equiv.swap (0 : Fin 3) 2) 0 = 2 ∧ (Equiv.swap (0 : Fin 3) 2) 1 = 1 ∧
    (Equiv.swap (0 : Fin 3) 2) 2 = 0 := by decide
/-- The transposition of the first two positions of `Fin 3`, pointwise. -/
private theorem swap01 : (Equiv.swap (0 : Fin 3) 1) 0 = 1 ∧ (Equiv.swap (0 : Fin 3) 1) 1 = 0 ∧
    (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
/-- The inverse cyclic rotation of `Fin 3`, pointwise. -/
private theorem rot3 : (finRotate 3).symm 0 = 2 ∧ (finRotate 3).symm 1 = 0 ∧
    (finRotate 3).symm 2 = 1 := by decide

/-- When the multiplier has residue `-1`, after `n` steps of the face reading the coordinates stay
in `A`, and the cyclic differences of their residues are the initial ones permuted by `σ` and
multiplied by `(-1) ^ n * 2 ^ j`, where `j` counts the central steps. -/
theorem exists_cyclicDiff_eq (φ : A →+* k) {θ : A} (hθ : φ θ = -1) (x y z : A) (n : ℕ) :
    ∃ (x' y' z' : A) (j : ℕ) (σ : Equiv.Perm (Fin 3)),
      (faceStep θ)^[n] ((x : ℝ), (y : ℝ), (z : ℝ)) = ((x' : ℝ), (y' : ℝ), (z' : ℝ)) ∧
      ∀ i, cyclicDiff (φ x', φ y', φ z') i =
        ((-1) ^ n * 2 ^ j : k) * cyclicDiff (φ x, φ y, φ z) (σ i) := by
  induction n with
  | zero => exact ⟨x, y, z, 0, 1, rfl, fun i => by simp⟩
  | succ n ih =>
    obtain ⟨a, b, c, j, σ, he, hd⟩ := ih
    have h0 := hd 0
    have h1 := hd 1
    have h2 := hd 2
    simp only [cyclicDiff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
    rw [Function.iterate_succ_apply', he]
    unfold faceStep
    dsimp only
    split_ifs
    · refine ⟨a - b - c, θ * b, θ * c, j, (Equiv.swap 1 2).trans σ, by push_cast; rfl, ?_⟩
      intro i
      fin_cases i
      · simp only [cyclicDiff, Fin.zero_eta, Matrix.cons_val_zero, Equiv.trans_apply, swap12.1,
          map_sub, map_mul, hθ]
        linear_combination (-1 : k) * h0
      · simp only [cyclicDiff, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
          Equiv.trans_apply, swap12.2.1, map_sub, map_mul, hθ]
        linear_combination (-1 : k) * h2
      · simp only [cyclicDiff, Fin.reduceFinMk, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, Equiv.trans_apply, swap12.2.2, map_sub, map_mul, hθ]
        linear_combination (-1 : k) * h1
    · refine ⟨θ * a, b - a - c, θ * c, j, (Equiv.swap 0 2).trans σ, by push_cast; rfl, ?_⟩
      intro i
      fin_cases i
      · simp only [cyclicDiff, Fin.zero_eta, Matrix.cons_val_zero, Equiv.trans_apply, swap02.1,
          map_sub, map_mul, hθ]
        linear_combination (-1 : k) * h2
      · simp only [cyclicDiff, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
          Equiv.trans_apply, swap02.2.1, map_sub, map_mul, hθ]
        linear_combination (-1 : k) * h1
      · simp only [cyclicDiff, Fin.reduceFinMk, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, Equiv.trans_apply, swap02.2.2, map_sub, map_mul, hθ]
        linear_combination (-1 : k) * h0
    · refine ⟨θ * a, θ * b, c - a - b, j, (Equiv.swap 0 1).trans σ, by push_cast; rfl, ?_⟩
      intro i
      fin_cases i
      · simp only [cyclicDiff, Fin.zero_eta, Matrix.cons_val_zero, Equiv.trans_apply, swap01.1,
          map_sub, map_mul, hθ]
        linear_combination (-1 : k) * h1
      · simp only [cyclicDiff, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
          Equiv.trans_apply, swap01.2.1, map_sub, map_mul, hθ]
        linear_combination (-1 : k) * h0
      · simp only [cyclicDiff, Fin.reduceFinMk, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, Equiv.trans_apply, swap01.2.2, map_sub, map_mul, hθ]
        linear_combination (-1 : k) * h2
    · refine ⟨a + b - c, b + c - a, c + a - b, j + 1, (finRotate 3).symm.trans σ,
        by push_cast; rfl, ?_⟩
      intro i
      fin_cases i
      · simp only [cyclicDiff, Fin.zero_eta, Matrix.cons_val_zero, Equiv.trans_apply, rot3.1,
          map_sub, map_add]
        linear_combination (-2 : k) * h2
      · simp only [cyclicDiff, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
          Equiv.trans_apply, rot3.2.1, map_sub, map_add]
        linear_combination (-2 : k) * h0
      · simp only [cyclicDiff, Fin.reduceFinMk, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, Equiv.trans_apply, rot3.2.2, map_sub, map_add]
        linear_combination (-2 : k) * h1

/-- If the multiplier has residue `-1`, `2` is not a zero divisor in `k`, and the residues of the
coordinates are pairwise distinct, then no iterate of the face reading has two equal coordinates;
in particular it never reaches a vertex or the centre. -/
theorem faceStep_coord_ne_of_residue_neg_one (φ : A →+* k) (h2 : ∀ a : k, 2 * a = 0 → a = 0)
    {θ : A} (hθ : φ θ = -1) {x y z : A}
    (hne : φ x ≠ φ y ∧ φ y ≠ φ z ∧ φ z ≠ φ x) (n : ℕ) :
    ((faceStep θ)^[n] ((x : ℝ), (y : ℝ), (z : ℝ))).1 ≠
        ((faceStep θ)^[n] ((x : ℝ), (y : ℝ), (z : ℝ))).2.1 ∧
      ((faceStep θ)^[n] ((x : ℝ), (y : ℝ), (z : ℝ))).2.1 ≠
        ((faceStep θ)^[n] ((x : ℝ), (y : ℝ), (z : ℝ))).2.2 ∧
      ((faceStep θ)^[n] ((x : ℝ), (y : ℝ), (z : ℝ))).2.2 ≠
        ((faceStep θ)^[n] ((x : ℝ), (y : ℝ), (z : ℝ))).1 := by
  obtain ⟨a, b, c, j, σ, he, hd⟩ := exists_cyclicDiff_eq φ hθ x y z n
  rw [he]
  have hD : ∀ i, cyclicDiff (φ x, φ y, φ z) i ≠ 0 := by
    intro i
    fin_cases i
    · simpa [cyclicDiff, sub_eq_zero] using hne.2.1
    · simpa [cyclicDiff, sub_eq_zero] using hne.2.2
    · simpa [cyclicDiff, sub_eq_zero] using hne.1
  have key : ∀ i, cyclicDiff (φ a, φ b, φ c) i ≠ 0 := fun i h =>
    hD (σ i) (eq_zero_of_sign_two_pow_mul h2 n j (by rw [← hd i, h]))
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have hab : a = b := Subtype.ext h
    exact key 2 (by simp [cyclicDiff, hab])
  · have hbc : b = c := Subtype.ext h
    exact key 0 (by simp [cyclicDiff, hbc])
  · have hca : c = a := Subtype.ext h
    exact key 1 (by simp [cyclicDiff, hca])

/-- If the multiplier has residue `-1`, `2` is not a zero divisor in `k`, and the residues of the
coordinates are not all equal, then the face reading never reaches the centre. -/
theorem faceStep_not_isCentre_of_residue_neg_one (φ : A →+* k)
    (h2 : ∀ a : k, 2 * a = 0 → a = 0) {θ : A} (hθ : φ θ = -1) {x y z : A}
    (hne : ¬ (φ x = φ y ∧ φ y = φ z)) (n : ℕ) :
    ¬ IsCentre ((faceStep θ)^[n] ((x : ℝ), (y : ℝ), (z : ℝ))) := by
  obtain ⟨a, b, c, j, σ, he, hd⟩ := exists_cyclicDiff_eq φ hθ x y z n
  rw [he]
  rintro ⟨h1, h2'⟩
  have hab : a = b := Subtype.ext h1
  have hbc : b = c := Subtype.ext h2'
  have hz : ∀ i, cyclicDiff (φ x, φ y, φ z) i = 0 := by
    intro i
    have := hd (σ.symm i)
    rw [Equiv.apply_symm_apply] at this
    refine eq_zero_of_sign_two_pow_mul h2 n j ?_
    rw [← this, hab, hbc]
    generalize σ.symm i = l
    fin_cases l <;> simp [cyclicDiff]
  have e0 := hz 0
  have e2 := hz 2
  simp only [cyclicDiff, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, sub_eq_zero] at e0 e2
  exact hne ⟨e2, e0⟩

end Residue

/-- If every integer polynomial vanishing at `θ` takes a value divisible by `m` at the integer `c`,
then evaluation at `θ` maps `ℤ[X]` onto a subring `A` of `ℝ`, and `p ↦ p(c) mod m` descends to a
ring homomorphism `A →+* ZMod m`. -/
private theorem exists_ringHom_zmod_of_dvd_eval {θ : ℝ} {m : ℕ} {c : ℤ}
    (hθ : ∀ g : ℤ[X], aeval θ g = 0 → (m : ℤ) ∣ g.eval c) :
    ∃ (A : Subring ℝ) (φ : A →+* ZMod m) (f : ℤ[X] → A),
      (∀ p, ((f p : A) : ℝ) = aeval θ p) ∧ (∀ p, φ (f p) = ((p.eval c : ℤ) : ZMod m)) := by
  let e : ℤ[X] →+* ℝ := (aeval θ : ℤ[X] →ₐ[ℤ] ℝ).toRingHom
  let f : ℤ[X] →+* e.range := e.rangeRestrict
  have hf : Function.Surjective f := e.rangeRestrict_surjective
  let g : ℤ[X] →+* ZMod m := eval₂RingHom (Int.castRingHom (ZMod m)) (c : ZMod m)
  have hg : ∀ p : ℤ[X], g p = ((p.eval c : ℤ) : ZMod m) := by
    intro p
    simp [g]
  have hker : RingHom.ker f ≤ RingHom.ker g := by
    intro p hp
    rw [RingHom.mem_ker] at hp ⊢
    have h0 : aeval θ p = 0 := congrArg Subtype.val hp
    rw [hg]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (hθ p h0)
  refine ⟨e.range, RingHom.liftOfSurjective f hf ⟨g, hker⟩, f, fun p => rfl, fun p => ?_⟩
  rw [RingHom.liftOfSurjective_comp_apply f hf ⟨g, hker⟩ p, hg]

/-- Polynomials whose values at `c` are not congruent modulo `m` have distinct images. -/
private theorem image_ne_of_not_dvd {A : Subring ℝ} {m : ℕ} {c : ℤ} (φ : A →+* ZMod m)
    (f : ℤ[X] → A) (hφ : ∀ p, φ (f p) = ((p.eval c : ℤ) : ZMod m)) {p q : ℤ[X]}
    (h : ¬ (m : ℤ) ∣ (p - q).eval c) : φ (f p) ≠ φ (f q) := by
  rw [hφ, hφ]
  intro e
  exact h (by rw [eval_sub]; exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ m).1 e.symm)

/-- For `m` odd or zero, `2` is not a zero divisor in `ZMod m`. -/
private theorem zmod_two_mul_eq_zero {m : ℕ} (hm : Odd m ∨ m = 0) (a : ZMod m) (ha : 2 * a = 0) :
    a = 0 := by
  rcases hm with hm | rfl
  · have hu : IsUnit ((2 : ℕ) : ZMod m) :=
      (ZMod.isUnit_iff_coprime 2 m).2 (Nat.coprime_two_left.2 hm)
    exact (hu.mul_right_eq_zero).1 (by simpa using ha)
  · have ha' : (2 : ℤ) * (show ℤ from a) = 0 := ha
    have : (show ℤ from a) = 0 := by omega
    exact this

/-- Let `m` be odd or zero and let `θ` be real such that `m` divides `g(2)` for every integer
polynomial `g` with `g(θ) = 0`. A direction `(x(θ), y(θ), z(θ))` with integer polynomials
`x, y, z` such that `x(2) + y(2) + z(2)` is divisible by `m` and `x(2), y(2), z(2)` are not all
congruent modulo `m` never reaches a vertex or the centre under the face reading with
multiplier `θ`. -/
theorem faceStep_not_terminal_of_dvd_eval_two {θ : ℝ} {m : ℕ} (hm : Odd m ∨ m = 0)
    (hθ : ∀ g : ℤ[X], aeval θ g = 0 → (m : ℤ) ∣ g.eval 2)
    {x y z : ℤ[X]} (hsum : (m : ℤ) ∣ (x + y + z).eval 2)
    (hne : ¬ ((m : ℤ) ∣ (x - y).eval 2 ∧ (m : ℤ) ∣ (y - z).eval 2)) (n : ℕ) :
    ¬ IsVertex ((faceStep θ)^[n] (aeval θ x, aeval θ y, aeval θ z)) ∧
      ¬ IsCentre ((faceStep θ)^[n] (aeval θ x, aeval θ y, aeval θ z)) := by
  obtain ⟨A, φ, f, hfv, hφ⟩ := exists_ringHom_zmod_of_dvd_eval hθ
  have hφt : φ (f X) = 2 := by rw [hφ]; simp
  have hs : φ (f x) + φ (f y) + φ (f z) = 0 := by
    rw [hφ, hφ, hφ]
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).2 hsum
    simpa [eval_add] using this
  have hq : ¬ (φ (f x) = φ (f y) ∧ φ (f y) = φ (f z)) := fun h => hne
    ⟨by_contra fun hd => image_ne_of_not_dvd φ f hφ hd h.1,
      by_contra fun hd => image_ne_of_not_dvd φ f hφ hd h.2⟩
  have hz : ¬ (φ (f x) = 0 ∧ φ (f y) = 0 ∧ φ (f z) = 0) := by
    rintro ⟨h1, h2, h3⟩
    exact hq ⟨by rw [h1, h2], by rw [h2, h3]⟩
  have hv := faceStep_not_isVertex_of_residue φ (zmod_two_mul_eq_zero hm) hφt hs hz n
  have hc := faceStep_not_isCentre_of_residue φ (zmod_two_mul_eq_zero hm) hφt hs hq n
  have hX : ((f X : A) : ℝ) = θ := by rw [hfv]; simp
  rw [hX, hfv, hfv, hfv] at hv hc
  exact ⟨hv, hc⟩

/-- Let `m` be odd or zero and let `θ` be real such that `m` divides `g(-1)` for every integer
polynomial `g` with `g(θ) = 0`. A direction `(x(θ), y(θ), z(θ))` with integer polynomials
`x, y, z` whose values at `-1` are pairwise incongruent modulo `m` never reaches a point with two
equal coordinates under the face reading with multiplier `θ`. -/
theorem faceStep_coord_ne_of_dvd_eval_neg_one {θ : ℝ} {m : ℕ} (hm : Odd m ∨ m = 0)
    (hθ : ∀ g : ℤ[X], aeval θ g = 0 → (m : ℤ) ∣ g.eval (-1))
    {x y z : ℤ[X]} (hne : ¬ (m : ℤ) ∣ (x - y).eval (-1) ∧ ¬ (m : ℤ) ∣ (y - z).eval (-1) ∧
      ¬ (m : ℤ) ∣ (z - x).eval (-1)) (n : ℕ) :
    ((faceStep θ)^[n] (aeval θ x, aeval θ y, aeval θ z)).1 ≠
        ((faceStep θ)^[n] (aeval θ x, aeval θ y, aeval θ z)).2.1 ∧
      ((faceStep θ)^[n] (aeval θ x, aeval θ y, aeval θ z)).2.1 ≠
        ((faceStep θ)^[n] (aeval θ x, aeval θ y, aeval θ z)).2.2 ∧
      ((faceStep θ)^[n] (aeval θ x, aeval θ y, aeval θ z)).2.2 ≠
        ((faceStep θ)^[n] (aeval θ x, aeval θ y, aeval θ z)).1 := by
  obtain ⟨A, φ, f, hfv, hφ⟩ := exists_ringHom_zmod_of_dvd_eval hθ
  have hφt : φ (f X) = -1 := by rw [hφ]; simp
  have h := faceStep_coord_ne_of_residue_neg_one φ (zmod_two_mul_eq_zero hm) hφt
    ⟨image_ne_of_not_dvd φ f hφ hne.1, image_ne_of_not_dvd φ f hφ hne.2.1,
      image_ne_of_not_dvd φ f hφ hne.2.2⟩ n
  have hX : ((f X : A) : ℝ) = θ := by rw [hfv]; simp
  rw [hX, hfv, hfv, hfv] at h
  exact h

/-- Let `m` be odd or zero and let `θ` be real such that `m` divides `g(-1)` for every integer
polynomial `g` with `g(θ) = 0`. A direction `(x(θ), y(θ), z(θ))` with integer polynomials
`x, y, z` whose values at `-1` are not all congruent modulo `m` never reaches the centre under
the face reading with multiplier `θ`. -/
theorem faceStep_not_isCentre_of_dvd_eval_neg_one {θ : ℝ} {m : ℕ} (hm : Odd m ∨ m = 0)
    (hθ : ∀ g : ℤ[X], aeval θ g = 0 → (m : ℤ) ∣ g.eval (-1))
    {x y z : ℤ[X]} (hne : ¬ ((m : ℤ) ∣ (x - y).eval (-1) ∧ (m : ℤ) ∣ (y - z).eval (-1)))
    (n : ℕ) :
    ¬ IsCentre ((faceStep θ)^[n] (aeval θ x, aeval θ y, aeval θ z)) := by
  obtain ⟨A, φ, f, hfv, hφ⟩ := exists_ringHom_zmod_of_dvd_eval hθ
  have hφt : φ (f X) = -1 := by rw [hφ]; simp
  have hq : ¬ (φ (f x) = φ (f y) ∧ φ (f y) = φ (f z)) := fun h => hne
    ⟨by_contra fun hd => image_ne_of_not_dvd φ f hφ hd h.1,
      by_contra fun hd => image_ne_of_not_dvd φ f hφ hd h.2⟩
  have hc := faceStep_not_isCentre_of_residue_neg_one φ (zmod_two_mul_eq_zero hm) hφt hq n
  have hX : ((f X : A) : ℝ) = θ := by rw [hfv]; simp
  rw [hX, hfv, hfv, hfv] at hc
  exact hc

end D5.S3.Quantum.AURICOmega.Subdivision.FaceResidue
