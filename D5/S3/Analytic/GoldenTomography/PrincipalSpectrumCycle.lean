/- GID: D5/S3/Analytic/GoldenTomography/PrincipalSpectrumCycle
   generality: I
   mirror-B: D5/B/S3/Analytic/GoldenTomography/PrincipalSpectrumCycle
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Analytic/GoldenTomography/PrincipalSpectrumCycle.claim; result=D5.S3.Analytic.GoldenTomography.PrincipalSpectrumCycle.proper_port_spectra_obstruction; claim=D5.S3.Analytic.GoldenTomography.PrincipalSpectrumCycle.claim
   digest: The four labeled three-port spectra can agree for singular and invertible cycle residues. -/

import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace D5.S3.Analytic.GoldenTomography.PrincipalSpectrumCycle

open Matrix

noncomputable section

/-- A four-cycle matrix with constant diagonal and a variable sign on the closing edge. -/
def cycleMatrix (diagonal edge closingSign : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![diagonal, edge, 0, closingSign * edge;
     edge, diagonal, edge, 0;
     0, edge, diagonal, edge;
     closingSign * edge, 0, edge, diagonal]

/-- The signed cycle residue at the common hidden pole zero. -/
def residue (closingSign : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  cycleMatrix (1 / 8) (1 / 16) closingSign

/-- The value at `shift` of the characteristic polynomial of the response
at `frequency` on the three ports other than `omitted`. -/
def principalReading (closingSign frequency shift : ℝ) (omitted : Fin 4) : ℝ :=
  (Matrix.submatrix
    (cycleMatrix (shift - 1 / (8 * frequency)) (-(1 / (16 * frequency))) closingSign)
    omitted.succAbove omitted.succAbove).det

private theorem sameDeletedPortDet (diagonal edge : ℝ) (omitted : Fin 4) :
    ((cycleMatrix diagonal edge 1).submatrix omitted.succAbove omitted.succAbove).det =
      ((cycleMatrix diagonal edge (-1)).submatrix omitted.succAbove omitted.succAbove).det := by
  fin_cases omitted <;>
    norm_num [Matrix.det_fin_three, Matrix.submatrix_apply, cycleMatrix,
      Fin.succAbove, Fin.castSucc, Fin.succ, Fin.lt_def] <;> ring

private theorem residueDeterminants :
    (residue 1).det = 0 ∧ (residue (-1)).det = 1 / 16384 := by
  constructor <;> rw [Matrix.det_succ_row_zero] <;>
    norm_num [Matrix.det_fin_three, Fin.sum_univ_succ, Matrix.submatrix_apply,
      Fin.succAbove, Fin.castSucc, Fin.succ, Fin.lt_def, residue, cycleMatrix]

/-- The proposed identification of residue singularity from all three-port spectra
of the signed four-cycle at nonzero real frequencies. -/
def claim : Prop :=
  ∀ s t : ℝ, s ^ 2 = 1 → t ^ 2 = 1 →
    (∀ (frequency : ℝ), frequency ≠ 0 → ∀ (shift : ℝ) (omitted : Fin 4),
      principalReading s frequency shift omitted = principalReading t frequency shift omitted) →
    ((residue s).det = 0 ↔ (residue t).det = 0)

/-- Flipping the closing edge preserves each three-port spectrum while changing
the full residue from singular to invertible. -/
theorem proper_port_spectra_obstruction : ¬ claim := by
  intro identify
  have matchReadings : ∀ (frequency : ℝ), frequency ≠ 0 → ∀ (shift : ℝ) (omitted : Fin 4),
      principalReading 1 frequency shift omitted = principalReading (-1) frequency shift omitted :=
    fun frequency _ shift omitted => sameDeletedPortDet
      (shift - 1 / (8 * frequency)) (-(1 / (16 * frequency))) omitted
  have h := (identify 1 (-1) (by norm_num) (by norm_num) matchReadings).mp residueDeterminants.1
  rw [residueDeterminants.2] at h
  norm_num at h

end

end D5.S3.Analytic.GoldenTomography.PrincipalSpectrumCycle
