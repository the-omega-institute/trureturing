/- GID: D5/S3/Geometry/Lorentz/EqualRadiusTensorShell
   generality: G
   mirror-B: D5/B/S3/Geometry/Lorentz/EqualRadiusTensorShell
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A nonzero transverse tensor emission shell for a noncommuting two-species pencil. -/

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! The equal-radius on-shell geometry of a positive two-species kinetic pencil. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Lorentz.EqualRadiusTensorShell

open Matrix Unitary

private abbrev Species := Matrix (Fin 2) (Fin 2) ℝ

/-- The gradient matrix expressed in the orthonormal matter eigenbasis. -/
def mixedGradient (C : Matrix (Fin 2) (Fin 2) ℝ)
    (U : unitary (Matrix (Fin 2) (Fin 2) ℝ)) : Matrix (Fin 2) (Fin 2) ℝ :=
  (U : Matrix (Fin 2) (Fin 2) ℝ)ᴴ * C * (U : Matrix (Fin 2) (Fin 2) ℝ)

private theorem diagonal_noncommute {d : Fin 2 → ℝ} {B : Species} (hB : B.IsHermitian)
    (h : ¬ Commute (diagonal d) B) :
    d 0 ≠ d 1 ∧ ∀ i j, i ≠ j → B i j ≠ 0 := by
  have symmetric : B 1 0 = B 0 1 := by simpa using hB.apply 0 1
  have offDiagonal : B 0 1 ≠ 0 := by
    intro zero
    apply h
    change diagonal d * B = B * diagonal d
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diagonal_mul, mul_diagonal, symmetric, zero, mul_comm]
  refine ⟨?_, ?_⟩
  · intro equal
    apply h
    change diagonal d * B = B * diagonal d
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagonal_mul, mul_diagonal, equal, mul_comm]
  · intro i j ne
    fin_cases i <;> fin_cases j
    · exact (ne rfl).elim
    · exact offDiagonal
    · change B 1 0 ≠ 0
      rwa [symmetric]
    · exact (ne rfl).elim

/-- The noncommuting positive two-species pencil has an equal-radius tensor shell
with nonzero transverse mixed gradient contraction. -/
theorem equal_radius_tensor_shell (M C : Matrix (Fin 2) (Fin 2) ℝ) (r : ℝ) (hr : 0 < r)
    (hM : M.PosDef) (hC : C.PosDef) (hC_upper : (1 - C).PosSemidef)
    (hM_upper : ((r ^ 2) • 1 - M).PosSemidef)
    (hMC : ¬ Commute M C) :
    let A := M + (r ^ 2) • C
    ∃ (U : unitary (Matrix (Fin 2) (Fin 2) ℝ)) (heavy light : Fin 2) (eH eL x z : ℝ),
      heavy ≠ light ∧
      A *ᵥ Matrix.col U.val heavy = eH ^ 2 • Matrix.col U.val heavy ∧
      A *ᵥ Matrix.col U.val light = eL ^ 2 • Matrix.col U.val light ∧
      0 < eL ∧ eL < eH ∧ 0 < x ∧ 0 < z ∧ x ^ 2 + z ^ 2 = r ^ 2 ∧
      2 * z = eH - eL ∧
      (![x, 0, z] : Fin 3 → ℝ) - ![x, 0, -z] = ![0, 0, eH - eL] ∧
      x ^ 2 * (U.valᴴ * C * U.val) heavy light ≠ 0 := by
  classical
  let A : Species := M + (r ^ 2) • C
  change ∃ (U : unitary Species) (heavy light : Fin 2) (eH eL x z : ℝ), _
  have hA : A.PosDef := hM.add_posSemidef (hC.posSemidef.smul (sq_nonneg r))
  let U := hA.isHermitian.eigenvectorUnitary
  let d := hA.isHermitian.eigenvalues
  let T := conjStarAlgAut ℝ Species (star U)
  have hdiag : T A = diagonal d :=
    hA.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have hT (B : Species) : T B = (U : Species)ᴴ * B * (U : Species) :=
    conjStarAlgAut_star_apply U B
  have noncommute : ¬ Commute A C := by
    intro heq
    apply hMC
    change A * C = C * A at heq
    change M * C = C * M
    simpa only [A, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, add_left_inj] using heq
  have noncommute_basis : ¬ Commute (diagonal d) (T C) := by
    intro heq
    apply noncommute
    change A * C = C * A
    change diagonal d * T C = T C * diagonal d at heq
    apply T.injective
    change T (A * C) = T (C * A)
    rwa [map_mul, map_mul, hdiag]
  have hHermitian : (T C).IsHermitian := by
    rw [hT]
    exact isHermitian_conjTranspose_mul_mul (U : Species) hC.isHermitian
  obtain ⟨hne, hOff⟩ := diagonal_noncommute hHermitian noncommute_basis
  obtain ⟨heavy, light, hOrder⟩ : ∃ heavy light, d light < d heavy := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨1, 0, h⟩
    · exact ⟨0, 1, h⟩
  have hhl : heavy ≠ light := fun same => (ne_of_gt hOrder) (congrArg d same)
  have hpos (i : Fin 2) : 0 < d i := hA.eigenvalues_pos i
  have hUpper : ((2 * r ^ 2) • (1 : Species) - A).PosSemidef := by
    have hs := hM_upper.add (hC_upper.smul (sq_nonneg r))
    rwa [smul_sub, ← add_sub_add_comm, ← add_smul, ← two_mul] at hs
  have hUpperBasis : (T ((2 * r ^ 2) • (1 : Species) - A)).PosSemidef := by
    rw [hT]
    exact hUpper.conjTranspose_mul_mul_same (U : Species)
  rw [map_sub, map_smul, map_one, hdiag] at hUpperBasis
  have hbound (i : Fin 2) : d i ≤ 2 * r ^ 2 := by
    have hi := hUpperBasis.diag_nonneg (i := i)
    simpa using hi
  let e (i : Fin 2) := Real.sqrt (d i)
  have henergy (i : Fin 2) : 0 < e i := Real.sqrt_pos.2 (hpos i)
  have henergy_sq (i : Fin 2) : e i ^ 2 = d i := Real.sq_sqrt (hpos i).le
  have hGap : e light < e heavy := Real.sqrt_lt_sqrt (hpos light).le hOrder
  have hMax : e heavy < 2 * r := by
    apply (sq_lt_sq₀ (henergy heavy).le (by positivity)).mp
    rw [henergy_sq]
    nlinarith only [hbound heavy, sq_pos_of_pos hr]
  let z := (e heavy - e light) / 2
  have hz : 0 < z := by dsimp [z]; linarith only [hGap]
  have hzBound : z < r := by dsimp [z]; linarith only [hMax, henergy light]
  have hrad : 0 < r ^ 2 - z ^ 2 := sub_pos.mpr ((sq_lt_sq₀ hz.le hr.le).mpr hzBound)
  let x := Real.sqrt (r ^ 2 - z ^ 2)
  have hx : 0 < x := Real.sqrt_pos.2 hrad
  have hRadius : x ^ 2 + z ^ 2 = r ^ 2 := by
    have hxSq : x ^ 2 = r ^ 2 - z ^ 2 := Real.sq_sqrt hrad.le
    linarith
  have hSeparation : 2 * z = e heavy - e light := by dsimp [z]; linarith
  have hEigen (i : Fin 2) :
      A *ᵥ Matrix.col (U : Species) i = e i ^ 2 • Matrix.col (U : Species) i := by
    rw [henergy_sq, Matrix.IsHermitian.eigenvectorUnitary_col_eq]
    exact hA.isHermitian.mulVec_eigenvectorBasis i
  refine ⟨U, heavy, light, e heavy, e light, x, z, hhl, hEigen heavy, hEigen light,
    henergy light, hGap, hx, hz, hRadius, hSeparation, ?_, ?_⟩
  · ext i
    fin_cases i <;> simp
    linarith only [hSeparation]
  · change x ^ 2 * ((U : Species)ᴴ * C * (U : Species)) heavy light ≠ 0
    rw [← hT]
    exact mul_ne_zero (pow_ne_zero 2 hx.ne') (hOff heavy light hhl)

end D5.S3.Geometry.Lorentz.EqualRadiusTensorShell
