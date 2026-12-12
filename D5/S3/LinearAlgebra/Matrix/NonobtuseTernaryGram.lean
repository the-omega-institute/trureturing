/- GID: D5/S3/LinearAlgebra/Matrix/NonobtuseTernaryGram
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/Matrix/NonobtuseTernaryGram
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Sharp real nonobtuse ternary Gram determinant comparison. -/

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Sharp determinant bounds for nonobtuse real Gram triangles. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix
open scoped BigOperators

namespace D5.S3.LinearAlgebra.Matrix.NonobtuseTernaryGram

private theorem scalar_compare {a b s E : ℝ}
    (hs : 0 ≤ s) (hse : s ≤ E) (hE : E ≤ 1)
    (htrace : a + b + s = 3)
    (hshift : (1 - a) * (1 - b) * (1 - s) ≤ 0) :
    a * b * s ≤ E * (2 - E) ∧
      (0 < s → (1 - a) * (1 - b) * (1 - s) < 0 →
        a * b * s < E * (2 - E)) := by
  have hs1 : s ≤ 1 := hse.trans hE
  have hab : a * b ≤ 2 - s := by
    by_cases heq : s = 1
    · nlinarith [sq_nonneg (a - b)]
    · have hpos : 0 < 1 - s := sub_pos.mpr (lt_of_le_of_ne hs1 heq)
      have hpair : (1 - a) * (1 - b) ≤ 0 := by
        by_contra! h
        exact (not_lt_of_ge hshift) (mul_pos h hpos)
      nlinarith only [hpair, htrace]
  have hmono : (2 - s) * s ≤ E * (2 - E) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hse)
      (show 0 ≤ 2 - E - s by linarith)]
  refine ⟨(mul_le_mul_of_nonneg_right hab hs).trans hmono, ?_⟩
  intro hpositive hstrict
  have hpair : (1 - a) * (1 - b) < 0 := by
    by_contra! h
    exact (not_le_of_gt hstrict) (mul_nonneg h (sub_nonneg.mpr hs1))
  have hlt : a * b < 2 - s := by nlinarith only [hpair, htrace]
  exact (mul_lt_mul_of_pos_right hlt hpositive).trans_le hmono

private theorem exists_eigenvalue_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Matrix ι ι ℝ} (hG : G.IsHermitian) {E : ℝ} {v : ι → ℝ}
    (hv : v ≠ 0) (hcap : v ⬝ᵥ (G *ᵥ v) ≤ E * (v ⬝ᵥ v)) :
    ∃ i, hG.eigenvalues i ≤ E := by
  by_contra! h
  let U := hG.eigenvectorUnitary
  let e := Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) U
  have hGdiag : G = e (diagonal hG.eigenvalues) := by
    simpa [e, U] using hG.spectral_theorem
  have hshift : G - E • (1 : Matrix ι ι ℝ) =
      e (diagonal (fun i => hG.eigenvalues i - E)) := by
    calc
      _ = e (diagonal hG.eigenvalues) - e (E • (1 : Matrix ι ι ℝ)) := by
        simp only [map_smul, map_one]
        exact congrArg (fun M : Matrix ι ι ℝ => M - E • 1) hGdiag
      _ = e (diagonal (fun i => hG.eigenvalues i - E)) := by
        rw [← map_sub]
        congr 1
        ext i j
        by_cases hij : i = j
        · subst j; simp
        · simp [hij]
  have hpd : (G - E • (1 : Matrix ι ι ℝ)).PosDef := by
    rw [hshift]
    change (Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) U
      (diagonal (fun i => hG.eigenvalues i - E))).PosDef
    rw [Unitary.conjStarAlgAut_apply]
    exact (Unitary.isUnit_coe.posDef_star_right_conjugate_iff).2
      (Matrix.posDef_diagonal_iff.mpr fun i => sub_pos.mpr (h i))
  have hpos := hpd.dotProduct_mulVec_pos hv
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul] at hpos
  linarith

private theorem spectral_data {G : Matrix (Fin 3) (Fin 3) ℝ}
    (hG : G.IsHermitian) (hdiag : ∀ i, G i i = 1) :
    let f := hG.eigenvalues
    f 0 + f 1 + f 2 = 3 ∧ G.det = f 0 * f 1 * f 2 ∧
      (1 - f 0) * (1 - f 1) * (1 - f 2) = -2 * G 0 1 * G 1 2 * G 0 2 := by
  dsimp only
  have h10 : G 1 0 = G 0 1 := by simpa using hG.apply 0 1
  have h20 : G 2 0 = G 0 2 := by simpa using hG.apply 0 2
  have h21 : G 2 1 = G 1 2 := by simpa using hG.apply 1 2
  have htrace := hG.trace_eq_sum_eigenvalues
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, hdiag,
    RCLike.ofReal_real_eq_id, id_eq] at htrace
  have hdet := hG.det_eq_prod_eigenvalues
  simp only [Fin.prod_univ_three, RCLike.ofReal_real_eq_id, id_eq] at hdet
  have hpoly := congrArg (fun p : Polynomial ℝ => p.eval 1) hG.charpoly_eq
  simp only [Matrix.eval_charpoly, Fin.prod_univ_three, Polynomial.eval_mul,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    RCLike.ofReal_real_eq_id, id_eq] at hpoly
  have hshift : (Matrix.scalar (Fin 3) (1 : ℝ) - G).det =
      -2 * G 0 1 * G 1 2 * G 0 2 := by
    rw [Matrix.det_fin_three]
    simp [Matrix.scalar_apply, Matrix.sub_apply, hdiag, h10, h20, h21]
    ring
  refine ⟨by linarith, by simpa using hdet, ?_⟩
  rw [← hpoly, hshift]

/-- A unit-diagonal, nonobtuse real three-column Gram matrix obeys the sharp
quadratic determinant bound whenever a nonzero Rayleigh test supplies the cap. -/
theorem det_le_of_rayleigh {G : Matrix (Fin 3) (Fin 3) ℝ}
    (hG : G.PosSemidef) (hdiag : ∀ i, G i i = 1)
    (hnonneg : ∀ i j, i ≠ j → 0 ≤ G i j)
    {E : ℝ} (hE : E ≤ 1) {v : Fin 3 → ℝ} (hv : v ≠ 0)
    (hcap : v ⬝ᵥ (G *ᵥ v) ≤ E * (v ⬝ᵥ v)) :
    G.det ≤ E * (2 - E) := by
  obtain ⟨htrace, hdet, hshift⟩ := spectral_data hG.isHermitian hdiag
  obtain ⟨i, hi⟩ := exists_eigenvalue_le hG.isHermitian hv hcap
  have hshift' : (1 - hG.isHermitian.eigenvalues 0) *
      (1 - hG.isHermitian.eigenvalues 1) * (1 - hG.isHermitian.eigenvalues 2) ≤ 0 := by
    rw [hshift]
    have h01 := hnonneg 0 1 (by decide)
    have h12 := hnonneg 1 2 (by decide)
    have h02 := hnonneg 0 2 (by decide)
    have hp : 0 ≤ 2 * G 0 1 * G 1 2 * G 0 2 := by positivity
    nlinarith only [hp]
  rw [hdet]
  fin_cases i
  · have h := scalar_compare (hG.eigenvalues_nonneg 0) hi hE
          (show hG.isHermitian.eigenvalues 1 + hG.isHermitian.eigenvalues 2 +
            hG.isHermitian.eigenvalues 0 = 3 by linarith)
          (show (1 - hG.isHermitian.eigenvalues 1) * (1 - hG.isHermitian.eigenvalues 2) *
            (1 - hG.isHermitian.eigenvalues 0) ≤ 0 by
            simpa [mul_assoc, mul_comm, mul_left_comm] using hshift')
      |>.1
    convert h using 1 <;> ring
  · have h := scalar_compare (hG.eigenvalues_nonneg 1) hi hE
          (show hG.isHermitian.eigenvalues 0 + hG.isHermitian.eigenvalues 2 +
            hG.isHermitian.eigenvalues 1 = 3 by linarith)
          (show (1 - hG.isHermitian.eigenvalues 0) * (1 - hG.isHermitian.eigenvalues 2) *
            (1 - hG.isHermitian.eigenvalues 1) ≤ 0 by
            simpa [mul_assoc, mul_comm, mul_left_comm] using hshift')
      |>.1
    convert h using 1 <;> ring
  · exact (scalar_compare (hG.eigenvalues_nonneg 2) hi hE htrace hshift').1

/-- Strict positivity of the pairings and positive definiteness make the bound strict. -/
theorem det_lt_of_rayleigh {G : Matrix (Fin 3) (Fin 3) ℝ}
    (hG : G.PosDef) (hdiag : ∀ i, G i i = 1)
    (hpositive : ∀ i j, i ≠ j → 0 < G i j)
    {E : ℝ} (hE : E ≤ 1) {v : Fin 3 → ℝ} (hv : v ≠ 0)
    (hcap : v ⬝ᵥ (G *ᵥ v) ≤ E * (v ⬝ᵥ v)) :
    G.det < E * (2 - E) := by
  obtain ⟨htrace, hdet, hshift⟩ := spectral_data hG.isHermitian hdiag
  obtain ⟨i, hi⟩ := exists_eigenvalue_le hG.isHermitian hv hcap
  have hshift' : (1 - hG.isHermitian.eigenvalues 0) *
      (1 - hG.isHermitian.eigenvalues 1) * (1 - hG.isHermitian.eigenvalues 2) < 0 := by
    rw [hshift]
    have h01 := hpositive 0 1 (by decide)
    have h12 := hpositive 1 2 (by decide)
    have h02 := hpositive 0 2 (by decide)
    have hp : 0 < 2 * G 0 1 * G 1 2 * G 0 2 := by positivity
    nlinarith only [hp]
  rw [hdet]
  fin_cases i
  · have hs : (1 - hG.isHermitian.eigenvalues 1) * (1 - hG.isHermitian.eigenvalues 2) *
        (1 - hG.isHermitian.eigenvalues 0) < 0 := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using hshift'
    have h := (scalar_compare (hG.eigenvalues_pos 0).le hi hE
        (show hG.isHermitian.eigenvalues 1 + hG.isHermitian.eigenvalues 2 +
          hG.isHermitian.eigenvalues 0 = 3 by linarith) hs.le).2
        (hG.eigenvalues_pos 0) hs
    convert h using 1 <;> ring
  · have hs : (1 - hG.isHermitian.eigenvalues 0) * (1 - hG.isHermitian.eigenvalues 2) *
        (1 - hG.isHermitian.eigenvalues 1) < 0 := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using hshift'
    have h := (scalar_compare (hG.eigenvalues_pos 1).le hi hE
        (show hG.isHermitian.eigenvalues 0 + hG.isHermitian.eigenvalues 2 +
          hG.isHermitian.eigenvalues 1 = 3 by linarith) hs.le).2
        (hG.eigenvalues_pos 1) hs
    convert h using 1 <;> ring
  · exact (scalar_compare (hG.eigenvalues_pos 2).le hi hE htrace hshift'.le).2
      (hG.eigenvalues_pos 2) hshift'

end D5.S3.LinearAlgebra.Matrix.NonobtuseTernaryGram
