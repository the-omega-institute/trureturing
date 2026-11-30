/- GID: D5/S3/Quantum/Measurement/ProjectiveSimulation/EvenSign
   generality: G
   mirror-B: D5/B/S3/Quantum/Measurement/ProjectiveSimulation/EvenSign
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact four-label singlet law, branch data, and both visibility closed forms. -/

import D5.S3.Quantum.Measurement.ProjectiveSimulation.Qubit

/-! The four even-sign outcomes and the exact threshold arithmetic. -/

set_option autoImplicit false
noncomputable section

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder Kronecker
open D5.S3.Quantum.Measurement.FourQubitParentConstruction (B_formula_core scalarB)
open D5.S3.Quantum.Foundation.FiniteStateChannel (DensityState)

namespace D5.S3.Quantum.Measurement.ProjectiveSimulation.EvenSign

/-- The four labels in the row order of Appendix A.3, equation (A30). -/
def signs : Fin 4 → Fin 3 → ℝ :=
  ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]

/-- The effects in (A30), with an optional visibility on the local Bloch vector. -/
def effects (a : Fin 3 → ℝ) (t : ℝ) (s : Fin 4) : Qubit :=
  (1 / 4 : ℂ) • scalarB 1 (WithLp.toLp 2 fun i => t * a i * signs s i)

/-- The joint target distribution when the source has visibility v. -/
def target (a : Fin 3 → ℝ) (v : ℝ) (s t : Fin 4) : ℝ :=
  (1 - v * ∑ i, a i ^ 2 * signs s i * signs t i) / 16

private def singletKet (i : QubitPair) : ℂ :=
  if i = (0, 1) then 1 else if i = (1, 0) then -1 else 0

private def pureSinglet : Matrix QubitPair QubitPair ℂ :=
  (1 / 2 : ℝ) • vecMulVec singletKet (star singletKet)

/-- The density matrix of the noisy singlet in the source. -/
def noisySinglet (v : ℝ) (hv : 0 ≤ v) (hv' : v ≤ 1) : DensityState QubitPair := by
  let M : Matrix QubitPair QubitPair ℂ :=
    v • pureSinglet + ((1-v)/4 : ℝ) • (1 : Matrix QubitPair QubitPair ℂ)
  have h : M.PosSemidef :=
    (((Matrix.posSemidef_vecMulVec_self_star singletKet).smul
      (by norm_num : (0 : ℝ) ≤ 1/2)).smul hv).add
      (Matrix.PosSemidef.one.smul (by linarith : 0 ≤ (1-v)/4))
  refine ⟨CStarMatrix.ofMatrix M, map_nonneg CStarMatrix.ofMatrixStarAlgEquiv h.nonneg, ?_⟩
  change M.trace = 1
  simp [M, pureSinglet, singletKet, Matrix.trace, Matrix.vecMulVec_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply, Complex.real_smul]
  ring

/-- The exact Born law for the even-sign effects and the noisy singlet. -/
theorem born_eq_target (a : Fin 3 → ℝ) (v x y : ℝ) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (s t : Fin 4) :
    joint (noisySinglet v hv hv') (effects a x s) (effects a y t) =
      target a (v*x*y) s t := by
  simp [joint, noisySinglet, effects, scalarB, pureSinglet, singletKet, target,
    Matrix.trace, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, B_formula_core,
    Matrix.vecMulVec_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three,
    Complex.real_smul, Complex.mul_re, Complex.mul_im]
  ring

/-- Triangle-branch edge weights from the source construction. -/
def triangleWeight (a : Fin 3 → ℝ) (j : Fin 3) : ℝ :=
  1 - 2 * a j / ∑ i, a i

/-- Dominant-branch weights after putting the dominant coordinate at index k. -/
def dominantWeight (a : Fin 3 → ℝ) (k j : Fin 3) : ℝ :=
  if j = k then 0 else ((∑ i, a i) - a k - a j) /
    (∑ i, a i - a k)

/-- The triangle visibility. -/
def triangleVisibility (a : Fin 3 → ℝ) : ℝ :=
  2 / (∑ i, a i) ^ 2

/-- The dominant visibility. -/
def dominantVisibility (a : Fin 3 → ℝ) (k : Fin 3) : ℝ :=
  1 / (a k ^ 2 + (∑ i, a i - a k) ^ 2)

/-- The two threshold expressions agree exactly at the branch boundary. -/
theorem branch_boundary (a : Fin 3 → ℝ) (k : Fin 3)
    (hk : 2 * a k = ∑ i, a i) :
    triangleVisibility a = dominantVisibility a k := by
  unfold triangleVisibility dominantVisibility
  rw [← hk]
  field_simp
  ring

/-- The triangle weights are normalized. -/
theorem triangleWeight_sum (a : Fin 3 → ℝ) (hS : ∑ i, a i ≠ 0) :
    ∑ j, triangleWeight a j = 1 := by
  unfold triangleWeight
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum]
  simp [hS]
  ring

/-- The dominant branch has zero dominant weight. -/
theorem dominantWeight_zero (a : Fin 3 → ℝ) (k : Fin 3) :
    dominantWeight a k k = 0 := by
  simp [dominantWeight]

example :
    triangleVisibility (fun i : Fin 3 => ![2/3, 2/3, 1/3] i) = 18/25 := by
  norm_num [triangleVisibility, Fin.sum_univ_three]

example :
    (fun s t : Fin 4 =>
      400 * target (fun i : Fin 3 => ![2/3, 2/3, 1/3] i)
        (triangleVisibility (fun i : Fin 3 => ![2/3, 2/3, 1/3] i)) s t) =
      ![![7, 27, 27, 39], ![27, 7, 39, 27],
        ![27, 39, 7, 27], ![39, 27, 27, 7]] := by
  funext s t
  fin_cases s <;> fin_cases t <;>
    norm_num [target, triangleVisibility, signs, Fin.sum_univ_three]

/-- The two visibility endpoints are represented by the exact target law. -/
theorem endpoint_zero (a : Fin 3 → ℝ) (s t : Fin 4) :
    target a 0 s t = 1/16 := by
  simp [target]

theorem endpoint_one (a : Fin 3 → ℝ) (s t : Fin 4) :
    target a 1 s t = (1 - ∑ i, a i ^ 2 * signs s i * signs t i) / 16 := by
  simp [target]

example :
    let a : Fin 3 → ℝ := ![719/849, 224/849, 392/849]
    dominantVisibility a 0 = 720801/896417 ∧
      dominantWeight a 0 = ![0, 7/11, 4/11] := by
  dsimp
  constructor
  · norm_num [dominantVisibility, Fin.sum_univ_three]
  · funext j
    fin_cases j <;> norm_num [dominantWeight, Fin.sum_univ_three]

end D5.S3.Quantum.Measurement.ProjectiveSimulation.EvenSign
