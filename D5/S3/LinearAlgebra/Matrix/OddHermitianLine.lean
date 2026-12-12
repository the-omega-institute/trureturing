/- GID: D5/S3/LinearAlgebra/Matrix/OddHermitianLine
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/Matrix/OddHermitianLine
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Scalar difference Gram matrices constrain an odd-size normalized family. -/

import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-! Hermitian collinearity from scalar squares and scalar anticommutators in odd size. -/

open Matrix
open scoped ComplexOrder MatrixOrder

namespace SkewPlaneProjections

variable {d : Type*} [Fintype d] [DecidableEq d]
local notation "Mat" => Matrix d d ℂ

private theorem det_eq_zero_of_odd_anticommute (hodd : Odd (Fintype.card d))
    {X Z : Mat} (hX : X.det ≠ 0) (h : X * Z = -(Z * X)) : Z.det = 0 := by
  have hdet := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_neg, hodd.neg_one_pow, Matrix.det_mul] at hdet
  have hz : X.det * Z.det = 0 := by
    rw [mul_comm Z.det X.det] at hdet
    linear_combination hdet / 2
  exact (mul_eq_zero.mp hz).resolve_left hX

private theorem hermitian_eq_zero_of_scalar_sq_of_det_eq_zero
    [Nonempty d] {Z : Mat} (hZ : Z.IsHermitian)
    {t : ℂ} (hsq : Z * Z = t • (1 : Mat)) (hdet : Z.det = 0) : Z = 0 := by
  have ht := congrArg Matrix.det hsq
  rw [Matrix.det_mul, hdet, zero_mul, Matrix.det_smul, Matrix.det_one, mul_one] at ht
  have ht0 : t = 0 := eq_zero_of_pow_eq_zero ht.symm
  apply Matrix.conjTranspose_mul_self_eq_zero.mp
  rw [hZ.eq, hsq, ht0, zero_smul]

private theorem hermitian_eq_zero_of_odd_anticommute (hodd : Odd (Fintype.card d))
    {X Z : Mat} (hX : X.det ≠ 0) (hZ : Z.IsHermitian)
    (hsq : ∃ t : ℂ, Z * Z = t • (1 : Mat)) (h : X * Z = -(Z * X)) : Z = 0 := by
  have : Nonempty d := Fintype.card_pos_iff.mp hodd.pos
  obtain ⟨t, ht⟩ := hsq
  exact hermitian_eq_zero_of_scalar_sq_of_det_eq_zero hZ ht
    (det_eq_zero_of_odd_anticommute hodd hX h)

theorem hermitian_collinear_of_odd_scalar_sq (hodd : Odd (Fintype.card d))
    {X Y : Mat} (hX : X.IsHermitian) (hY : Y.IsHermitian)
    {s t b : ℝ} (hs0 : s ≠ 0)
    (hs : X * X = (s : ℂ) • (1 : Mat))
    (ht : Y * Y = (t : ℂ) • (1 : Mat))
    (hb : X * Y + Y * X = (b : ℂ) • (1 : Mat)) :
    Y = ((b / (2 * s) : ℝ) : ℂ) • X := by
  let c : ℝ := b / (2 * s)
  let Z : Mat := Y - (c : ℂ) • X
  have hc : (b : ℂ) = (c : ℂ) * (s : ℂ) + (c : ℂ) * (s : ℂ) := by
    exact_mod_cast (show b = c * s + c * s by dsimp [c]; field_simp; ring)
  have hdetX : X.det ≠ 0 := by
    intro h
    have hh := congrArg Matrix.det hs
    rw [Matrix.det_mul, h, mul_zero, Matrix.det_smul, Matrix.det_one, mul_one] at hh
    exact (Complex.ofReal_ne_zero.mpr hs0) (eq_zero_of_pow_eq_zero hh.symm)
  have hZ : Z.IsHermitian := by
    rw [Matrix.IsHermitian, show Z = Y - (c : ℂ) • X from rfl,
      Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hY.eq, hX.eq]
    simp
  have hanticomm : X * Z = -(Z * X) := by
    apply eq_neg_of_add_eq_zero_left
    simp only [Z, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, hs]
    rw [sub_add_sub_comm, hb, smul_smul, ← add_smul, hc, sub_self]
  have hZsq : ∃ u : ℂ, Z * Z = u • (1 : Mat) := by
    refine ⟨(t : ℂ) - (c : ℂ) * (b : ℂ) + (c : ℂ) * ((c : ℂ) * (s : ℂ)), ?_⟩
    calc
      Z * Z = Y * Y - (c : ℂ) • (X * Y + Y * X) + (c : ℂ) • ((c : ℂ) • (X * X)) := by
        simp only [Z, sub_mul, mul_sub, Matrix.mul_smul, Matrix.smul_mul, smul_add]
        abel
      _ = _ := by
        rw [hs, ht, hb, smul_smul, smul_smul, smul_smul, ← sub_smul, ← add_smul, mul_assoc]
  exact sub_eq_zero.mp (hermitian_eq_zero_of_odd_anticommute hodd hdetX hZ hZsq hanticomm)

private noncomputable def skewHermitianPart (A : Mat) (a : ℝ) : Mat :=
  Complex.I • (A - (a : ℂ) • (1 : Mat))

private theorem scalar_real_part {A : Mat} {u v : ℝ}
    (hu : Aᴴ * A = (u : ℂ) • (1 : Mat))
    (hv : (A - 1)ᴴ * (A - 1) = (v : ℂ) • (1 : Mat)) :
    A + Aᴴ = (((u + 1 - v : ℝ) : ℂ)) • (1 : Mat) := by
  have he : Aᴴ * A - (A + Aᴴ) + 1 = (v : ℂ) • (1 : Mat) := by
    calc
      _ = (A - 1)ᴴ * (A - 1) := by
        simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, sub_mul, mul_sub,
          one_mul, mul_one]
        abel
      _ = _ := hv
  calc
    A + Aᴴ = Aᴴ * A + 1 - (v : ℂ) • (1 : Mat) := by
      rw [← he]
      abel
    _ = _ := by simp only [hu, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_one,
      add_smul, sub_smul, one_smul]

private theorem skewHermitianPart_spec {A : Mat} {a u : ℝ}
    (ha : A + Aᴴ = ((2 * a : ℝ) : ℂ) • (1 : Mat))
    (hu : Aᴴ * A = (u : ℂ) • (1 : Mat)) :
    (skewHermitianPart A a).IsHermitian ∧
      skewHermitianPart A a * skewHermitianPart A a = ((u - a * a : ℝ) : ℂ) • (1 : Mat) := by
  let K := A - (a : ℂ) • (1 : Mat)
  have hK : Kᴴ = -K := by
    apply eq_neg_of_add_eq_zero_left
    simp only [K, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Complex.star_def, Complex.conj_ofReal]
    rw [sub_add_sub_comm, add_comm Aᴴ A, ha, Complex.ofReal_mul, Complex.ofReal_ofNat,
      ← add_smul, two_mul, sub_self]
  have hksq : K * K = ((a * a - u : ℝ) : ℂ) • (1 : Mat) := by
    have hnorm : Kᴴ * K = ((u - a * a : ℝ) : ℂ) • (1 : Mat) := by
      simp only [K, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        Complex.star_def, Complex.conj_ofReal, sub_mul, mul_sub, Matrix.mul_smul, Matrix.smul_mul,
        mul_one, one_mul, smul_smul]
      calc
        _ = Aᴴ * A - (a : ℂ) • (A + Aᴴ) + ((a : ℂ) * (a : ℂ)) • (1 : Mat) := by
          rw [smul_add]
          abel
        _ = _ := by
          rw [hu, ha, smul_smul, ← sub_smul, ← add_smul]
          congr 1
          push_cast
          ring
    rw [hK, neg_mul] at hnorm
    rw [← neg_inj, hnorm, ← neg_smul, ← Complex.ofReal_neg, neg_sub]
  change (Complex.I • K).IsHermitian ∧ _
  refine ⟨?_, ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I,
      hK, neg_smul, smul_neg, neg_neg]
  · change (Complex.I • K) * (Complex.I • K) = _
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_one_smul,
      hksq, ← neg_smul, ← Complex.ofReal_neg, neg_sub]

theorem normalized_differences_lie_in_hermitian_span {ι : Type*} (M : ι → Mat)
    (zeroIdx oneIdx : ι) (h0 : M zeroIdx = 0) (h1 : M oneIdx = 1)
    (hn : ∀ i j, ∃ t : ℝ, (M i - M j)ᴴ * (M i - M j) = (t : ℂ) • (1 : Mat))
    (hodd : Odd (Fintype.card d)) :
    ∃ X : Mat, X.IsHermitian ∧ (∃ s : ℝ, X * X = (s : ℂ) • (1 : Mat)) ∧
      ∀ i, ∃ a c : ℂ, M i = a • (1 : Mat) + c • X := by
  have hn0 i : ∃ t : ℝ, (M i)ᴴ * M i = (t : ℂ) • (1 : Mat) := by
    simpa [h0] using hn i zeroIdx
  have hn1 i : ∃ t : ℝ, (M i - 1)ᴴ * (M i - 1) = (t : ℂ) • (1 : Mat) := by
    simpa [h1] using hn i oneIdx
  choose u hu using hn0
  choose v hv using hn1
  let a : ι → ℝ := fun i => (u i + 1 - v i) / 2
  let X : ι → Mat := fun i => skewHermitianPart (M i) (a i)
  let t : ι → ℝ := fun i => u i - a i * a i
  have ha i : M i + (M i)ᴴ = ((2 * a i : ℝ) : ℂ) • (1 : Mat) := by
    rw [show 2 * a i = u i + 1 - v i by dsimp [a]; ring]
    exact scalar_real_part (hu i) (hv i)
  have hx i : (X i).IsHermitian ∧ X i * X i = (t i : ℂ) • (1 : Mat) :=
    skewHermitianPart_spec (ha i) (hu i)
  have hanti i j : ∃ b : ℝ, X i * X j + X j * X i = (b : ℂ) • (1 : Mat) := by
    obtain ⟨w, hw⟩ := hn i j
    have had : (M i - M j) + (M i - M j)ᴴ =
        ((2 * (a i - a j) : ℝ) : ℂ) • (1 : Mat) := by
      rw [Matrix.conjTranspose_sub, sub_add_sub_comm, ha i, ha j, ← sub_smul,
        ← Complex.ofReal_sub]
      congr 2
      ring
    have hxd : skewHermitianPart (M i - M j) (a i - a j) = X i - X j := by
      simp only [X, skewHermitianPart, smul_sub, Complex.ofReal_sub, sub_smul]
      abel
    have hsq := (skewHermitianPart_spec had hw).2
    rw [hxd, sub_mul, mul_sub, mul_sub, (hx i).2, (hx j).2] at hsq
    refine ⟨t i + t j - (w - (a i - a j) * (a i - a j)), ?_⟩
    rw [Complex.ofReal_sub, Complex.ofReal_add, sub_smul, add_smul, ← hsq]
    abel
  have hdecomp i : M i = (a i : ℂ) • (1 : Mat) + (-Complex.I) • X i := by
    dsimp [X, skewHermitianPart]
    rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
    abel
  by_cases hz : ∃ i, X i ≠ 0
  · obtain ⟨j, hj⟩ := hz
    refine ⟨X j, (hx j).1, ⟨t j, (hx j).2⟩, fun i => ?_⟩
    have htj : t j ≠ 0 := by
      intro h
      apply hj
      apply Matrix.conjTranspose_mul_self_eq_zero.mp
      rw [(hx j).1.eq, (hx j).2, h, Complex.ofReal_zero, zero_smul]
    obtain ⟨b, hb⟩ := hanti j i
    have hcol := hermitian_collinear_of_odd_scalar_sq hodd (hx j).1 (hx i).1 htj
      (hx j).2 (hx i).2 hb
    refine ⟨a i, (-Complex.I) * ((b / (2 * t j) : ℝ) : ℂ), ?_⟩
    rw [hdecomp, hcol, smul_smul]
  · have hzero : ∀ i, X i = 0 := fun i => not_not.mp (fun h => hz ⟨i, h⟩)
    refine ⟨0, Matrix.isHermitian_zero, ⟨0, by simp⟩, fun i => ⟨a i, 0, ?_⟩⟩
    rw [hdecomp, hzero]
    simp

end SkewPlaneProjections
