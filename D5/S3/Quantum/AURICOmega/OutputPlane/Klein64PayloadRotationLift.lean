/- GID: D5/S3/Quantum/AURICOmega/OutputPlane/Klein64PayloadRotationLift
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/OutputPlane/Klein64PayloadRotationLift
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Rational orthogonal lifts of output-plane rotations and conjugacy of two outputs are classified by payload parity and rational square classes. -/

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Matrix.Composition
import Mathlib.Data.Rat.Lemmas
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace D5.S3.Quantum.AURICOmega.OutputPlane.Klein64PayloadRotationLift

open Matrix
open scoped Matrix Kronecker

set_option autoImplicit false

/-! ### The normalized two-sheet output with `ι` payload coordinates per sheet

Sheet coordinates are ordered `false, true` and the coordinate column is `(z, x)`.
For `ι = Fin 4` the family is the registered Klein64 output `output x z`. -/

/-- The centered sheet block with diagonal `(z, -z)` and off-diagonal entry `x`. -/
def sheetBlock (z x : ℚ) : Matrix Bool Bool ℚ := fun s t =>
  if s = t then (if s then -z else z) else x

/-- Matrices on the two sheets with `ι` payload coordinates per sheet. -/
abbrev SheetState (ι : Type*) := Matrix (Bool × ι) (Bool × ι) ℚ

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The trace-normalized output `(I + B(z,x) ⊗ I) / (2 |ι|)`. -/
def sheetOutput (z x : ℚ) : SheetState ι :=
  (2 * (Fintype.card ι : ℚ))⁻¹ • ((1 + sheetBlock z x) ⊗ₖ (1 : Matrix ι ι ℚ))

variable (ι) in
/-- One rational orthogonal matrix realizes the rotation with first column `(c, s)` on the
coordinates of every point of the output plane. -/
def LiftsRotation (c s : ℚ) : Prop :=
  ∃ Q : SheetState ι, Qᵀ * Q = 1 ∧
    ∀ z x : ℚ, Q * sheetOutput z x * Qᵀ = sheetOutput (c*z - s*x) (s*z + c*x)

private abbrev SheetMatrix := Matrix Bool Bool ℚ

private theorem sheetBlock_transpose (z x : ℚ) : (sheetBlock z x)ᵀ = sheetBlock z x := by
  ext s t
  cases s <;> cases t <;> rfl

private theorem sheetBlock_sq (z x : ℚ) :
    sheetBlock z x * sheetBlock z x = (z ^ 2 + x ^ 2) • (1 : SheetMatrix) := by
  ext s t
  cases s <;> cases t <;>
    simp [Matrix.mul_apply, sheetBlock] <;> ring

/-- The rational quarter turn on one sheet. -/
private def J : SheetMatrix := fun s t =>
  if s = t then 0 else if s then 1 else -1

private theorem J_orthogonal : Jᵀ * J = 1 := by
  ext s t
  cases s <;> cases t <;>
    norm_num [Matrix.mul_apply, J]

private theorem J_intertwines (z x : ℚ) :
    J * sheetBlock z x = sheetBlock (-z) (-x) * J := by
  ext s t
  cases s <;> cases t <;>
    simp [Matrix.mul_apply, J, sheetBlock]

/-- The half-angle numerator `(1 + c) I + s J` of the rotation `(c, s)`. -/
private def S (c s : ℚ) : SheetMatrix := (1 + c) • 1 + s • J

/-- An isometry of one sheet taking the block at `(z, x)` to the block at `(u, y)`. -/
private def IsOrthogonalIntertwiner (Q : SheetMatrix) (z x u y : ℚ) : Prop :=
  Qᵀ * Q = 1 ∧ Q * sheetBlock z x = sheetBlock u y * Q

/-- The centralizer of a nonzero block is spanned by the identity and the block. -/
private theorem commutes_block_iff {z x : ℚ} (ht : 0 < z ^ 2 + x ^ 2) (C : SheetMatrix) :
    C * sheetBlock z x = sheetBlock z x * C ↔ ∃ a b : ℚ, C = a • 1 + b • sheetBlock z x := by
  constructor
  · intro h
    have h₀ := congrArg (fun M : SheetMatrix => M false false) h
    have h₁ := congrArg (fun M : SheetMatrix => M false true) h
    have h₂ := congrArg (fun M : SheetMatrix => M true false) h
    simp [Matrix.mul_apply, sheetBlock] at h₀ h₁ h₂
    let a := (C false false + C true true) / 2
    by_cases hx : x = 0
    · have hz : z ≠ 0 := by
        intro hz
        simp [hz, hx] at ht
      have h01 : C false true = 0 := by
        rw [hx] at h₁
        have hprod : z * C false true = 0 := by linear_combination -h₁ / 2
        exact (mul_eq_zero.mp hprod).resolve_left hz
      have h10 : C true false = 0 := by
        rw [hx] at h₂
        have hprod : z * C true false = 0 := by linear_combination h₂ / 2
        exact (mul_eq_zero.mp hprod).resolve_left hz
      refine ⟨a, (C false false - C true true) / (2 * z), ?_⟩
      ext i j
      cases i <;> cases j <;>
        simp [a, sheetBlock, hx, h01, h10] <;> field_simp [hz] <;> ring
    · have h10 : C true false = C false true := by
        apply (mul_left_cancel₀ hx)
        linear_combination -h₀
      refine ⟨a, C false true / x, ?_⟩
      ext i j
      cases i <;> cases j <;> simp [a, sheetBlock, h10, hx]
      · field_simp [hx]
        linear_combination h₁
      · field_simp [hx]
        linear_combination -h₁
  · rintro ⟨a, b, rfl⟩
    simp [add_mul, mul_add]

private theorem centralizer_gram (z x a b : ℚ) :
    (a • 1 + b • sheetBlock z x)ᵀ * (a • 1 + b • sheetBlock z x) =
      (a ^ 2 + b ^ 2 * (z ^ 2 + x ^ 2)) • 1 + (2 * a * b) • sheetBlock z x := by
  ext i j
  cases i <;> cases j <;> simp [Matrix.mul_apply, sheetBlock] <;> ring

private theorem scaled_centralizer_iff {z x : ℚ} {d : ℚ} (ht : 0 < z ^ 2 + x ^ 2)
    (C : SheetMatrix) :
    (C * sheetBlock z x = sheetBlock z x * C ∧ Cᵀ * C = d • 1) ↔
      (∃ r : ℚ, r ^ 2 = d ∧ C = r • 1) ∨
        (∃ r : ℚ, r ^ 2 = d / (z ^ 2 + x ^ 2) ∧ C = r • sheetBlock z x) := by
  constructor
  · rintro ⟨hcomm, hnorm⟩
    obtain ⟨a, b, rfl⟩ := (commutes_block_iff ht C).mp hcomm
    rw [centralizer_gram] at hnorm
    have h₀ := congrArg (fun M : SheetMatrix => M false false) hnorm
    have h₁ := congrArg (fun M : SheetMatrix => M false true) hnorm
    have h₂ := congrArg (fun M : SheetMatrix => M true true) hnorm
    simp [sheetBlock, -mul_eq_zero] at h₀ h₁ h₂
    have hscalar : a ^ 2 + b ^ 2 * (z ^ 2 + x ^ 2) = d := by
      linear_combination (h₀ + h₂) / 2
    have habz : (a * b) * z = 0 := by linear_combination (h₀ - h₂) / 4
    have habx : (a * b) * x = 0 := by linear_combination h₁ / 2
    have hab : a * b = 0 := by
      by_contra hab
      have hz := (mul_eq_zero.mp habz).resolve_left hab
      have hx := (mul_eq_zero.mp habx).resolve_left hab
      simp [hz, hx] at ht
    rcases mul_eq_zero.mp hab with ha | hb
    · right
      refine ⟨b, (eq_div_iff ht.ne').2 ?_, by simp [ha]⟩
      simpa [ha] using hscalar
    · left
      exact ⟨a, by simpa [hb] using hscalar, by simp [hb]⟩
  · rintro (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
    · refine ⟨by simp, ?_⟩
      simpa [hr] using centralizer_gram z x r 0
    · refine ⟨by simp, ?_⟩
      simpa [(eq_div_iff ht.ne').1 hr] using centralizer_gram z x 0 r

private theorem S_gram {c s : ℚ} (hR : c ^ 2 + s ^ 2 = 1) :
    (S c s)ᵀ * S c s = (2 * (1 + c)) • 1 ∧
      S c s * (S c s)ᵀ = (2 * (1 + c)) • 1 := by
  constructor <;> ext i j <;> cases i <;> cases j <;>
    simp [Matrix.mul_apply, S, J] <;> (first | linear_combination hR | ring)

private theorem S_intertwines {c s : ℚ} (hR : c ^ 2 + s ^ 2 = 1) (z x : ℚ) :
    S c s * sheetBlock z x = sheetBlock (c * z - s * x) (s * z + c * x) * S c s := by
  ext i j
  cases i <;> cases j <;>
    simp [Matrix.mul_apply, S, J, sheetBlock]
  · linear_combination -z * hR
  · linear_combination -x * hR
  · linear_combination -x * hR
  · linear_combination z * hR

private theorem normalized_intertwiner {z x u y d : ℚ} {A C : SheetMatrix}
    (hd : d ≠ 0) (hA : Aᵀ * A = d • 1)
    (hAB : A * sheetBlock z x = sheetBlock u y * A)
    (hC : Cᵀ * C = d • 1) (hCB : C * sheetBlock z x = sheetBlock z x * C) :
    IsOrthogonalIntertwiner (d⁻¹ • (A * C)) z x u y := by
  constructor
  · calc
      _ = d⁻¹ • (d⁻¹ • (Cᵀ * (Aᵀ * A) * C)) := by
        simp only [Matrix.transpose_smul, Matrix.transpose_mul, smul_mul_assoc, mul_smul_comm,
          mul_assoc]
      _ = 1 := by
        rw [hA, mul_smul_comm, smul_mul_assoc, mul_one, hC]
        simp only [inv_smul_smul₀ hd]
  · rw [smul_mul_assoc, mul_smul_comm, mul_assoc, hCB, ← mul_assoc, hAB, mul_assoc]

/-- Every intertwiner of one sheet belongs to one of two normalized families. -/
private theorem orthogonalIntertwiner_iff {z x u y c s : ℚ} (ht : 0 < z ^ 2 + x ^ 2)
    (hR : c ^ 2 + s ^ 2 = 1) (hu : u = c * z - s * x) (hy : y = s * z + c * x)
    (hc : c ≠ -1) (Q : SheetMatrix) :
    let d := 2 * (1 + c)
    IsOrthogonalIntertwiner Q z x u y ↔
      (∃ r : ℚ, r ^ 2 = d ∧ Q = (r / d) • S c s) ∨
        (∃ r : ℚ, r ^ 2 = d / (z ^ 2 + x ^ 2) ∧ Q = (r / d) • (S c s * sheetBlock z x)) := by
  let d := 2 * (1 + c)
  have hd : d ≠ 0 := by
    dsimp [d]
    intro h
    exact hc (by linarith only [h])
  have ⟨hS, hSt⟩ := S_gram hR
  have hSB : S c s * sheetBlock z x = sheetBlock u y * S c s :=
    hu ▸ hy ▸ S_intertwines hR z x
  have hStB : (S c s)ᵀ * sheetBlock u y = sheetBlock z x * (S c s)ᵀ := by
    simpa only [Matrix.transpose_mul, sheetBlock_transpose] using
      (congrArg Matrix.transpose hSB).symm
  have hrecover : d⁻¹ • (S c s * ((S c s)ᵀ * Q)) = Q := by
    rw [← mul_assoc, hSt, smul_mul_assoc, one_mul, inv_smul_smul₀ hd]
  constructor
  · rintro ⟨hQ, hQB⟩
    have hcomm : ((S c s)ᵀ * Q) * sheetBlock z x = sheetBlock z x * ((S c s)ᵀ * Q) := by
      rw [mul_assoc, hQB, ← mul_assoc, hStB, mul_assoc]
    have hgram : ((S c s)ᵀ * Q)ᵀ * ((S c s)ᵀ * Q) = d • 1 := by
      calc
        _ = Qᵀ * (S c s * (S c s)ᵀ) * Q := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, mul_assoc]
        _ = _ := by rw [hSt, mul_smul_comm, mul_one, smul_mul_assoc, hQ]
    rcases (scaled_centralizer_iff ht ((S c s)ᵀ * Q)).1 ⟨hcomm, hgram⟩ with
      ⟨r, hr, heq⟩ | ⟨r, hr, heq⟩
    · left
      refine ⟨r, hr, ?_⟩
      simpa only [heq, mul_smul_comm, mul_one, smul_smul, div_eq_mul_inv, mul_comm d⁻¹ r]
        using hrecover.symm
    · right
      refine ⟨r, hr, ?_⟩
      simpa only [heq, mul_smul_comm, smul_smul, div_eq_mul_inv, mul_comm d⁻¹ r]
        using hrecover.symm
  · intro h
    have hC : ∃ C : SheetMatrix,
        (C * sheetBlock z x = sheetBlock z x * C ∧ Cᵀ * C = d • 1) ∧
          Q = d⁻¹ • (S c s * C) := by
      rcases h with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
      · refine ⟨r • 1, (scaled_centralizer_iff ht _).2 (Or.inl ⟨r, hr, rfl⟩), ?_⟩
        simp only [mul_smul_comm, mul_one, smul_smul, div_eq_mul_inv, mul_comm d⁻¹ r]
        rfl
      · refine ⟨r • sheetBlock z x, (scaled_centralizer_iff ht _).2 (Or.inr ⟨r, hr, rfl⟩), ?_⟩
        simp only [mul_smul_comm, smul_smul, div_eq_mul_inv, mul_comm d⁻¹ r]
        rfl
    obtain ⟨C, ⟨hCB, hC⟩, rfl⟩ := hC
    exact normalized_intertwiner hd hS hSB hC hCB

private theorem exists_orthogonalIntertwiner_iff {z x u y c s : ℚ} (ht : 0 < z ^ 2 + x ^ 2)
    (hR : c ^ 2 + s ^ 2 = 1) (hu : u = c * z - s * x) (hy : y = s * z + c * x)
    (hc : c ≠ -1) :
    (∃ Q, IsOrthogonalIntertwiner Q z x u y) ↔
      IsSquare (2 * (1 + c)) ∨ IsSquare (2 * (1 + c) / (z ^ 2 + x ^ 2)) := by
  constructor
  · rintro ⟨Q, hQ⟩
    rcases (orthogonalIntertwiner_iff ht hR hu hy hc Q).1 hQ with ⟨r, hr, _⟩ | ⟨r, hr, _⟩
    · exact Or.inl ⟨r, by simpa [pow_two] using hr.symm⟩
    · exact Or.inr ⟨r, by simpa [pow_two] using hr.symm⟩
  · rintro (⟨r, hr⟩ | ⟨r, hr⟩)
    · refine ⟨_, (orthogonalIntertwiner_iff ht hR hu hy hc _).2 (Or.inl ⟨r, ?_, rfl⟩)⟩
      simpa [pow_two] using hr.symm
    · refine ⟨_, (orthogonalIntertwiner_iff ht hR hu hy hc _).2 (Or.inr ⟨r, ?_, rfl⟩)⟩
      simpa [pow_two] using hr.symm

/-- The sheet quarter turn implements the antipodal isometry. -/
private theorem antipodes (z x : ℚ) : IsOrthogonalIntertwiner J z x (-z) (-x) :=
  ⟨J_orthogonal, J_intertwines z x⟩

/-- The rotation carrying `(z, x)` to `(u, y)` at equal positive squared radius. -/
private theorem rotation_of_radius_eq {z x u y : ℚ} (ht : 0 < z ^ 2 + x ^ 2)
    (hr : u ^ 2 + y ^ 2 = z ^ 2 + x ^ 2) :
    let c := (z * u + x * y) / (z ^ 2 + x ^ 2)
    let s := (z * y - x * u) / (z ^ 2 + x ^ 2)
    c ^ 2 + s ^ 2 = 1 ∧ u = c * z - s * x ∧ y = s * z + c * x := by
  intro c s
  let t := z ^ 2 + x ^ 2
  have ht₀ : t ≠ 0 := ht.ne'
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [c, s]
    rw [div_pow, div_pow, ← add_div, div_eq_iff (pow_ne_zero 2 ht₀)]
    linear_combination (z ^ 2 + x ^ 2) * hr
  · dsimp only [c, s]
    field_simp [ht₀]
    ring
  · dsimp only [c, s]
    field_simp [ht₀]
    ring

/-- The single-sheet criterion from the two points alone. At antipodes `d = 0`. -/
private theorem exists_orthogonalIntertwiner_iff_of_radius_eq {z x u y : ℚ}
    (ht : 0 < z ^ 2 + x ^ 2) (hr : u ^ 2 + y ^ 2 = z ^ 2 + x ^ 2) :
    (∃ Q, IsOrthogonalIntertwiner Q z x u y) ↔
      IsSquare (2 * (1 + (z * u + x * y) / (z ^ 2 + x ^ 2))) ∨
        IsSquare (2 * (1 + (z * u + x * y) / (z ^ 2 + x ^ 2)) / (z ^ 2 + x ^ 2)) := by
  obtain ⟨hR, hu, hy⟩ := rotation_of_radius_eq ht hr
  set c := (z * u + x * y) / (z ^ 2 + x ^ 2)
  set s := (z * y - x * u) / (z ^ 2 + x ^ 2)
  by_cases hc : c = -1
  · have hs : s = 0 := sq_eq_zero_iff.mp (by rw [hc] at hR; linarith only [hR])
    have hJ : IsOrthogonalIntertwiner J z x u y := by
      rw [hu, hy, hc, hs]
      simpa using antipodes z x
    exact iff_of_true ⟨J, hJ⟩ (Or.inl ⟨0, by rw [hc]; norm_num⟩)
  · exact exists_orthogonalIntertwiner_iff ht hR hu hy hc

/-! ### Repeated sheet blocks -/

private abbrev copies (A : SheetMatrix) : SheetState ι := A ⊗ₖ (1 : Matrix ι ι ℚ)

private theorem copies_mul (A D : SheetMatrix) :
    (copies (ι := ι) A) * copies D = copies (A * D) := by
  simp only [copies, ← mul_kronecker_mul, mul_one]

omit [Fintype ι] in
private theorem copies_transpose (A : SheetMatrix) :
    (copies (ι := ι) A)ᵀ = copies Aᵀ := by
  rw [copies, ← kroneckerMap_transpose, transpose_one]

omit [Fintype ι] in
private theorem copies_one : copies (ι := ι) (1 : SheetMatrix) = 1 :=
  one_kronecker_one

omit [Fintype ι] in
private theorem copies_scalar (d : ℚ) :
    copies (ι := ι) (d • (1 : SheetMatrix)) = d • 1 := by
  rw [copies, smul_kronecker, one_kronecker_one]

private theorem sheetOutput_expand (z x : ℚ) :
    sheetOutput (ι := ι) z x =
      (2 * (Fintype.card ι : ℚ))⁻¹ • (1 + copies (ι := ι) (sheetBlock z x)) := by
  rw [sheetOutput, add_kronecker, one_kronecker_one]

/-- Intertwining the centered blocks gives conjugation of the normalized outputs. -/
private theorem conj_of_intertwine {Q : SheetState ι} (hQ : Qᵀ * Q = 1) {z x u y : ℚ}
    (h : Q * copies (sheetBlock z x) = copies (sheetBlock u y) * Q) :
    Q * sheetOutput z x * Qᵀ = sheetOutput u y := by
  have hI : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  have hX : Q * copies (ι := ι) (sheetBlock z x) * Qᵀ = copies (sheetBlock u y) := by
    rw [h, mul_assoc, hI, mul_one]
  rw [sheetOutput_expand, sheetOutput_expand, mul_smul_comm, smul_mul_assoc, mul_add,
    add_mul, mul_one, hI, hX]

/-- With a positive payload multiplicity, conjugation of two normalized outputs is
intertwining of their centered blocks. -/
private theorem intertwine_of_conj (hpos : 0 < Fintype.card ι) {Q : SheetState ι}
    (hQ : Qᵀ * Q = 1) {z x u y : ℚ} (h : Q * sheetOutput z x * Qᵀ = sheetOutput u y) :
    Q * copies (sheetBlock z x) = copies (sheetBlock u y) * Q := by
  have hscalar : (2 * (Fintype.card ι : ℚ))⁻¹ ≠ 0 := by positivity
  have hcomm : Q * sheetOutput z x = sheetOutput u y * Q := by
    rw [← h, mul_assoc, hQ, mul_one]
  rw [sheetOutput_expand, sheetOutput_expand, mul_smul_comm, smul_mul_assoc, mul_add,
    add_mul, mul_one, one_mul] at hcomm
  exact add_left_cancel (smul_right_injective (SheetState ι) hscalar hcomm)

/-- Conjugation of the centered blocks preserves the squared radius. -/
private theorem radius_eq_of_intertwine (hpos : 0 < Fintype.card ι) {Q : SheetState ι}
    (hQ : Qᵀ * Q = 1) {z x u y : ℚ}
    (h : Q * copies (sheetBlock z x) = copies (sheetBlock u y) * Q) :
    u ^ 2 + y ^ 2 = z ^ 2 + x ^ 2 := by
  have hsq : Q * copies (ι := ι) (sheetBlock z x * sheetBlock z x) =
      copies (sheetBlock u y * sheetBlock u y) * Q := by
    rw [← copies_mul, ← copies_mul, ← mul_assoc, h, mul_assoc, h, ← mul_assoc]
  rw [sheetBlock_sq, sheetBlock_sq, copies_scalar, copies_scalar, mul_smul_comm,
    smul_mul_assoc, mul_one, one_mul] at hsq
  obtain ⟨i⟩ : Nonempty ι := Fintype.card_pos_iff.mp hpos
  have hentry := congrArg (fun M : SheetState ι => (Qᵀ * M) (false, i) (false, i)) hsq
  simp only [Matrix.mul_smul, hQ, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
    mul_one] at hentry
  linarith only [hentry]

/-- In even dimension some rational matrix has Gram matrix `d⁻¹ I` once a sheet matrix
has Gram matrix `d I`. -/
private theorem even_scaled_gram (heven : Even (Fintype.card ι)) {d : ℚ} (hd : d ≠ 0)
    {A : SheetMatrix} (hA : Aᵀ * A = d • 1) :
    ∃ C : Matrix ι ι ℚ, Cᵀ * C = d⁻¹ • 1 := by
  obtain ⟨m, hm⟩ := heven
  let e : Fin m × Bool ≃ ι := Fintype.equivOfCardEq (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, hm]
    ring)
  let f := reindexAlgEquiv ℚ ℚ e
  let C₀ : Matrix (Fin m × Bool) (Fin m × Bool) ℚ :=
    (1 : Matrix (Fin m) (Fin m) ℚ) ⊗ₖ (d⁻¹ • A)
  have hinner : (d⁻¹ • A)ᵀ * (d⁻¹ • A) = d⁻¹ • (1 : SheetMatrix) := by
    rw [transpose_smul, smul_mul_smul_comm, hA, smul_smul, mul_assoc, inv_mul_cancel₀ hd,
      mul_one]
  have h₀ : C₀ᵀ * C₀ = d⁻¹ • 1 := by
    dsimp only [C₀]
    rw [← kroneckerMap_transpose, transpose_one, ← mul_kronecker_mul, one_mul, hinner,
      kronecker_smul, one_kronecker_one]
  have htranspose : f C₀ᵀ = (f C₀)ᵀ := rfl
  refine ⟨f C₀, ?_⟩
  simpa only [map_mul, htranspose, map_smul, map_one] using congrArg f h₀

/-- A rational orthogonal lift of a rotation from a payload matrix with Gram `d⁻¹ I`. -/
private theorem lift_of_scaled {c s : ℚ} (hR : c ^ 2 + s ^ 2 = 1) (hd : 2 * (1 + c) ≠ 0)
    {C : Matrix ι ι ℚ} (hC : Cᵀ * C = (2 * (1 + c))⁻¹ • 1) :
    LiftsRotation ι c s := by
  refine ⟨S c s ⊗ₖ C, ?_, fun z x => conj_of_intertwine ?_ ?_⟩
  · rw [← kroneckerMap_transpose, ← mul_kronecker_mul, (S_gram hR).1, hC, smul_kronecker,
      kronecker_smul, one_kronecker_one, smul_smul, mul_inv_cancel₀ hd, one_smul]
  · rw [← kroneckerMap_transpose, ← mul_kronecker_mul, (S_gram hR).1, hC, smul_kronecker,
      kronecker_smul, one_kronecker_one, smul_smul, mul_inv_cancel₀ hd, one_smul]
  · simp only [copies, ← mul_kronecker_mul, mul_one, one_mul, S_intertwines hR z x]

/-! ### Odd payload multiplicity cancels to one sheet

Blocks commuting with the repeated sheet block are values of the quadratic algebra
`ℚ[B] ≅ ℚ[X]/(X² - t)`; a determinant over that algebra gives the square class. -/

/-- View the sheet-first product coordinates as a matrix indexed by payload coordinates,
with one sheet matrix per entry. -/
private def sheetBlocks (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix ι ι SheetMatrix ≃ₐ[ℚ] SheetState ι :=
  (Matrix.compAlgEquiv ι Bool ℚ ℚ).trans (reindexAlgEquiv ℚ ℚ (Equiv.prodComm ι Bool))

private theorem sheetBlocks_diagonal (A : SheetMatrix) :
    sheetBlocks ι (diagonal fun _ => A) = copies A := by
  ext ⟨s, i⟩ ⟨t, j⟩
  change (diagonal (fun _ : ι => A)) i j s t = (A ⊗ₖ (1 : Matrix ι ι ℚ)) (s, i) (t, j)
  by_cases h : i = j <;> simp [one_apply, h]

private theorem sheetBlocks_transpose (M : Matrix ι ι SheetMatrix) :
    sheetBlocks ι (Mᵀ.map (·ᵀ)) = (sheetBlocks ι M)ᵀ := rfl

private abbrev SheetAlgebra (z x : ℚ) := QuadraticAlgebra ℚ (z ^ 2 + x ^ 2) 0

/-- Evaluate the generator of the quadratic algebra at the sheet block. -/
private def evalBlock (z x : ℚ) : SheetAlgebra z x →ₐ[ℚ] SheetMatrix :=
  QuadraticAlgebra.lift ⟨sheetBlock z x, by simpa using sheetBlock_sq z x⟩

private theorem evalBlock_injective {z x : ℚ} (ht : 0 < z ^ 2 + x ^ 2) :
    Function.Injective (evalBlock z x) := by
  intro a b hab
  have h₀ := congrArg (fun M : SheetMatrix => M false false) hab
  have h₁ := congrArg (fun M : SheetMatrix => M false true) hab
  have h₂ := congrArg (fun M : SheetMatrix => M true true) hab
  simp [evalBlock, sheetBlock] at h₀ h₁ h₂
  apply QuadraticAlgebra.ext
  · linear_combination (h₀ + h₂) / 2
  · have hz : (a.im - b.im) * z = 0 := by linear_combination (h₀ - h₂) / 2
    have hx : (a.im - b.im) * x = 0 := by
      rcases h₁ with h | h <;> simp [h]
    by_contra h
    rw [(mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr h),
      (mul_eq_zero.mp hx).resolve_left (sub_ne_zero.mpr h)] at ht
    norm_num at ht

private theorem evalBlock_transpose {z x : ℚ} (a : SheetAlgebra z x) :
    (evalBlock z x a)ᵀ = evalBlock z x a := by
  change (a.re • 1 + a.im • sheetBlock z x)ᵀ = _
  rw [transpose_add, transpose_smul, transpose_smul, transpose_one, sheetBlock_transpose]
  rfl

/-- A rational scalar Gram matrix on the repeated sheet gives the same Gram identity
over the quadratic algebra whenever the blocks commute with the sheet generator. -/
private theorem quadratic_gram {z x d : ℚ} (ht : 0 < z ^ 2 + x ^ 2) {D : SheetState ι}
    (hcomm : D * copies (sheetBlock z x) = copies (sheetBlock z x) * D)
    (hgram : Dᵀ * D = d • 1) :
    ∃ C : Matrix ι ι (SheetAlgebra z x),
      Cᵀ * C = diagonal (fun _ => algebraMap ℚ (SheetAlgebra z x) d) := by
  let M := (sheetBlocks ι).symm D
  have hM : sheetBlocks ι M = D := (sheetBlocks ι).apply_symm_apply D
  have hdiag : M * diagonal (fun _ => sheetBlock z x) =
      diagonal (fun _ => sheetBlock z x) * M := by
    apply (sheetBlocks ι).injective
    rw [map_mul, map_mul, sheetBlocks_diagonal, hM, hcomm]
  have hcoeff (i j : ι) : ∃ a : SheetAlgebra z x, evalBlock z x a = M i j := by
    have hblock : M i j * sheetBlock z x = sheetBlock z x * M i j := by
      simpa only [mul_diagonal, diagonal_mul] using
        congrArg (fun N : Matrix ι ι SheetMatrix => N i j) hdiag
    obtain ⟨a, b, hab⟩ := (commutes_block_iff ht _).mp hblock
    exact ⟨⟨a, b⟩, hab.symm⟩
  let C : Matrix ι ι (SheetAlgebra z x) := Matrix.of fun i j => Classical.choose (hcoeff i j)
  have hC (i j : ι) : evalBlock z x (C i j) = M i j := Classical.choose_spec (hcoeff i j)
  let f : Matrix ι ι (SheetAlgebra z x) →ₐ[ℚ] Matrix ι ι SheetMatrix :=
    (evalBlock z x).mapMatrix
  have hf : Function.Injective f := by
    intro A B h
    apply Matrix.ext
    intro i j
    exact evalBlock_injective ht (congrArg (fun N : Matrix ι ι SheetMatrix => N i j) h)
  have hfC : f C = M := Matrix.ext hC
  have hfCt : f Cᵀ = Mᵀ.map (·ᵀ) := by
    apply Matrix.ext
    intro i j
    change evalBlock z x (C j i) = (M j i)ᵀ
    rw [← hC j i, evalBlock_transpose]
  have hfd : f (diagonal fun _ => algebraMap ℚ (SheetAlgebra z x) d) =
      diagonal fun _ => d • (1 : SheetMatrix) := by
    ext i j s t
    by_cases h : i = j <;>
      simp [f, AlgHom.mapMatrix_apply, h, Algebra.algebraMap_eq_smul_one]
  refine ⟨C, hf ((sheetBlocks ι).injective ?_)⟩
  rw [map_mul, hfCt, hfC, hfd, map_mul, sheetBlocks_diagonal, sheetBlocks_transpose,
    hM, hgram, copies_scalar]

/-- The determinant over the quadratic algebra gives a square root of the Gram scalar
in odd dimension. Reading its two rational coefficients works also in the split algebra. -/
private theorem square_or_square_div_of_quadratic_gram {z x d : ℚ}
    (ht : 0 < z ^ 2 + x ^ 2) (hd : d ≠ 0) (hodd : Odd (Fintype.card ι))
    {C : Matrix ι ι (SheetAlgebra z x)}
    (hC : Cᵀ * C = diagonal (fun _ => algebraMap ℚ (SheetAlgebra z x) d)) :
    IsSquare d ∨ IsSquare (d / (z ^ 2 + x ^ 2)) := by
  let φ := algebraMap ℚ (SheetAlgebra z x)
  obtain ⟨m, hm⟩ := hodd
  have hm' : Fintype.card ι = m + m + 1 := by omega
  have hdet : C.det * C.det = φ (d ^ (m + m + 1)) := by
    simpa only [det_mul, det_transpose, det_diagonal, Finset.prod_const, Finset.card_univ,
      hm', map_pow] using congrArg Matrix.det hC
  let root := C.det * φ ((d ^ m)⁻¹)
  have hsquare : root * root = φ d := by
    dsimp only [root]
    rw [mul_mul_mul_comm, hdet, ← map_mul, ← map_mul]
    congr 1
    rw [pow_succ, pow_add]
    field_simp
  have hre := congrArg QuadraticAlgebra.re hsquare
  have him := congrArg QuadraticAlgebra.im hsquare
  simp [φ] at hre him
  have hab : root.re * root.im = 0 := by
    linear_combination him / 2
  rcases mul_eq_zero.mp hab with ha | hb
  · right
    refine ⟨root.im, (div_eq_iff ht.ne').mpr ?_⟩
    rw [ha, zero_mul, zero_add] at hre
    linear_combination -hre
  · left
    exact ⟨root.re, by simpa [hb] using hre.symm⟩

/-- At odd payload multiplicity an orthogonal intertwiner of the repeated blocks yields
one of a single sheet. -/
private theorem exists_singleSheet_of_copies {z x u y : ℚ}
    (ht : 0 < z ^ 2 + x ^ 2) (hr : u ^ 2 + y ^ 2 = z ^ 2 + x ^ 2) (hodd : Odd (Fintype.card ι))
    {Q : SheetState ι} (hQ : Qᵀ * Q = 1)
    (hQB : Q * copies (sheetBlock z x) = copies (sheetBlock u y) * Q) :
    ∃ P, IsOrthogonalIntertwiner P z x u y := by
  obtain ⟨hR, hu, hy⟩ := rotation_of_radius_eq ht hr
  set c := (z * u + x * y) / (z ^ 2 + x ^ 2)
  set s := (z * y - x * u) / (z ^ 2 + x ^ 2)
  by_cases hc : c = -1
  · have hs : s = 0 := sq_eq_zero_iff.mp (by rw [hc] at hR; linarith only [hR])
    refine ⟨J, ?_⟩
    rw [hu, hy, hc, hs]
    simpa using antipodes z x
  let d := 2 * (1 + c)
  have hd : d ≠ 0 := by
    dsimp [d]
    intro h
    exact hc (by linarith only [h])
  have hSB : S c s * sheetBlock z x = sheetBlock u y * S c s :=
    hu ▸ hy ▸ S_intertwines hR z x
  have hStB : (S c s)ᵀ * sheetBlock u y = sheetBlock z x * (S c s)ᵀ := by
    simpa only [transpose_mul, sheetBlock_transpose] using (congrArg Matrix.transpose hSB).symm
  let A : SheetState ι := copies (S c s)
  have hA : A * Aᵀ = d • 1 := by
    dsimp only [A]
    rw [copies_transpose, copies_mul, (S_gram hR).2, copies_scalar]
  have hAB : Aᵀ * copies (sheetBlock u y) = copies (sheetBlock z x) * Aᵀ := by
    dsimp only [A]
    rw [copies_transpose, copies_mul, copies_mul, hStB]
  have hcomm : (Aᵀ * Q) * copies (sheetBlock z x) = copies (sheetBlock z x) * (Aᵀ * Q) := by
    rw [mul_assoc, hQB, ← mul_assoc, hAB, mul_assoc]
  have hgram : (Aᵀ * Q)ᵀ * (Aᵀ * Q) = d • 1 := by
    calc
      _ = Qᵀ * (A * Aᵀ) * Q := by simp only [transpose_mul, transpose_transpose, mul_assoc]
      _ = _ := by rw [hA, mul_smul_comm, mul_one, smul_mul_assoc, hQ]
  obtain ⟨C, hC⟩ := quadratic_gram ht hcomm hgram
  exact (exists_orthogonalIntertwiner_iff ht hR hu hy hc).mpr
    (square_or_square_div_of_quadratic_gram ht hd hodd hC)

/-- On the unit circle, a rational orthogonal matrix realizes the output-plane rotation
`(c, s)` on all points exactly when the payload dimension is even or `2(1 + c)` is a rational
square. -/
private theorem liftsRotation_iff_of_circle (c s : ℚ) (hR : c ^ 2 + s ^ 2 = 1) :
    LiftsRotation ι c s ↔ Even (Fintype.card ι) ∨ IsSquare (2 * (1 + c)) := by
  constructor
  · rintro ⟨Q, hQ, h⟩
    rcases Nat.even_or_odd (Fintype.card ι) with he | ho
    · exact Or.inl he
    · right
      have hpos : 0 < Fintype.card ι := ho.pos
      have hint : Q * copies (sheetBlock 1 0) = copies (sheetBlock c s) * Q :=
        intertwine_of_conj hpos hQ (by simpa using h 1 0)
      have hr : c ^ 2 + s ^ 2 = (1 : ℚ) ^ 2 + 0 ^ 2 := by rw [hR]; norm_num
      have hsq := (exists_orthogonalIntertwiner_iff_of_radius_eq (by norm_num) hr).mp
        (exists_singleSheet_of_copies (by norm_num) hr ho hQ hint)
      simpa using hsq
  · intro hcase
    by_cases hc : c = -1
    · subst hc
      have hs : s = 0 := sq_eq_zero_iff.mp (by linarith only [hR])
      subst hs
      refine ⟨copies J, by rw [copies_transpose, copies_mul, J_orthogonal, copies_one],
        fun z x => conj_of_intertwine
          (by rw [copies_transpose, copies_mul, J_orthogonal, copies_one]) ?_⟩
      rw [show (-1 : ℚ) * z - 0 * x = -z by ring, show (0 : ℚ) * z + -1 * x = -x by ring,
        copies_mul, copies_mul, J_intertwines]
    · have hd : 2 * (1 + c) ≠ 0 := by
        intro h
        exact hc (by linarith only [h])
      rcases hcase with he | ⟨r, hr⟩
      · obtain ⟨C, hC⟩ := even_scaled_gram he hd (S_gram hR).1
        exact lift_of_scaled hR hd hC
      · refine lift_of_scaled (C := (r / (2 * (1 + c))) • (1 : Matrix ι ι ℚ)) hR hd ?_
        rw [transpose_smul, transpose_one, smul_mul_smul_comm, one_mul]
        congr 1
        rw [div_mul_div_comm, ← hr]
        field_simp

/-- Two normalized outputs with a positive payload multiplicity are rationally orthogonally
similar exactly when they have the same squared radius `t = z² + x²` and the payload
dimension is even, or `d = 2(1 + (z u + x y)/t)` or `d / t` is a rational square.
At odd multiplicity a single pair can be similar although its rotation does not lift. -/
private theorem sheetOutput_similar_iff_of_pos (hpos : 0 < Fintype.card ι) (z x u y : ℚ) :
    (∃ Q : SheetState ι, Qᵀ * Q = 1 ∧ Q * sheetOutput z x * Qᵀ = sheetOutput u y) ↔
      u ^ 2 + y ^ 2 = z ^ 2 + x ^ 2 ∧
        (Even (Fintype.card ι) ∨ IsSquare (2 * (1 + (z * u + x * y) / (z ^ 2 + x ^ 2))) ∨
          IsSquare (2 * (1 + (z * u + x * y) / (z ^ 2 + x ^ 2)) / (z ^ 2 + x ^ 2))) := by
  constructor
  · rintro ⟨Q, hQ, hconj⟩
    have hint := intertwine_of_conj hpos hQ hconj
    have hr := radius_eq_of_intertwine hpos hQ hint
    refine ⟨hr, ?_⟩
    rcases Nat.even_or_odd (Fintype.card ι) with he | ho
    · exact Or.inl he
    · right
      by_cases ht : 0 < z ^ 2 + x ^ 2
      · exact (exists_orthogonalIntertwiner_iff_of_radius_eq ht hr).mp
          (exists_singleSheet_of_copies ht hr ho hQ hint)
      · have h0 : z ^ 2 + x ^ 2 = 0 := le_antisymm (not_lt.mp ht) (by positivity)
        exact Or.inr ⟨0, by rw [h0, div_zero, mul_zero]⟩
  · rintro ⟨hr, hcase⟩
    by_cases ht : 0 < z ^ 2 + x ^ 2
    · obtain ⟨hR, hu, hy⟩ := rotation_of_radius_eq ht hr
      rcases hcase with he | hsq
      · obtain ⟨Q, hQ, hall⟩ := (liftsRotation_iff_of_circle _ _ hR).mpr (Or.inl he)
        exact ⟨Q, hQ, by rw [hall z x, ← hu, ← hy]⟩
      · obtain ⟨P, hP, hcomm⟩ := (exists_orthogonalIntertwiner_iff_of_radius_eq ht hr).mpr hsq
        have hQ : (copies (ι := ι) P)ᵀ * copies P = 1 := by
          rw [copies_transpose, copies_mul, hP, copies_one]
        refine ⟨copies P, hQ, conj_of_intertwine hQ ?_⟩
        rw [copies_mul, copies_mul, hcomm]
    · have h0 : z ^ 2 + x ^ 2 = 0 := le_antisymm (not_lt.mp ht) (by positivity)
      have hz : z = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
        (by nlinarith only [h0, sq_nonneg z, sq_nonneg x])
      have hx : x = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
        (by nlinarith only [h0, sq_nonneg z, sq_nonneg x])
      have hu : u = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
        (by nlinarith only [hr, h0, sq_nonneg u, sq_nonneg y])
      have hy : y = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
        (by nlinarith only [hr, h0, sq_nonneg u, sq_nonneg y])
      subst hz hx hu hy
      exact ⟨1, by simp, by simp⟩

omit [DecidableEq ι] in
/-- Every matrix on two sheets with an empty payload is the empty matrix. -/
private theorem sheetState_subsingleton (h : Fintype.card ι = 0) (M N : SheetState ι) :
    M = N := by
  have := Fintype.card_eq_zero_iff.mp h
  ext ⟨_, i⟩
  exact isEmptyElim i

/-- The rotation of the output plane with first column `(c, s)` lifts to one rational
orthogonal matrix exactly when the payload is empty, or `c² + s² = 1` and in addition at
least one of the following holds: the payload dimension is even; `2(1 + c)` is a rational
square. -/
theorem liftsRotation_iff (c s : ℚ) :
    LiftsRotation ι c s ↔
      Fintype.card ι = 0 ∨
        (c ^ 2 + s ^ 2 = 1 ∧ (Even (Fintype.card ι) ∨ IsSquare (2 * (1 + c)))) := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
  · exact iff_of_true ⟨1, sheetState_subsingleton h0 _ _,
      fun _ _ => sheetState_subsingleton h0 _ _⟩ (Or.inl h0)
  · rw [or_iff_right hpos.ne']
    constructor
    · intro h
      obtain ⟨Q, hQ, hall⟩ := h
      have hR : c ^ 2 + s ^ 2 = 1 := by
        have hr := radius_eq_of_intertwine hpos hQ (intertwine_of_conj hpos hQ (hall 1 0))
        nlinarith only [hr]
      exact ⟨hR, (liftsRotation_iff_of_circle c s hR).mp ⟨Q, hQ, hall⟩⟩
    · rintro ⟨hR, h⟩
      exact (liftsRotation_iff_of_circle c s hR).mpr h

/-- The outputs at `(z, x)` and `(u, y)` are rationally orthogonally similar exactly when the
payload is empty, or the squared radii agree, `u² + y² = z² + x² = t`, and in addition at
least one of the following holds: the payload dimension is even; `d = 2(1 + (z u + x y)/t)` is
a rational square; `d / t` is a rational square. At `t = 0` the last alternative holds because
`d / 0 = 0`. -/
theorem sheetOutput_similar_iff (z x u y : ℚ) :
    (∃ Q : SheetState ι, Qᵀ * Q = 1 ∧ Q * sheetOutput z x * Qᵀ = sheetOutput u y) ↔
      Fintype.card ι = 0 ∨
        (u ^ 2 + y ^ 2 = z ^ 2 + x ^ 2 ∧
          (Even (Fintype.card ι) ∨ IsSquare (2 * (1 + (z * u + x * y) / (z ^ 2 + x ^ 2))) ∨
            IsSquare (2 * (1 + (z * u + x * y) / (z ^ 2 + x ^ 2)) / (z ^ 2 + x ^ 2)))) := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
  · exact iff_of_true ⟨1, sheetState_subsingleton h0 _ _, sheetState_subsingleton h0 _ _⟩
      (Or.inl h0)
  · rw [or_iff_right hpos.ne']
    exact sheetOutput_similar_iff_of_pos hpos z x u y

end D5.S3.Quantum.AURICOmega.OutputPlane.Klein64PayloadRotationLift
