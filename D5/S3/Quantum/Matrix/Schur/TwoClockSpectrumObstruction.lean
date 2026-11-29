/- GID: D5/S3/Quantum/Matrix/Schur/TwoClockSpectrumObstruction
   generality: I
   mirror-B: D5/B/S3/Quantum/Matrix/Schur/TwoClockSpectrumObstruction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.Matrix.Rank]
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Quantum/Matrix/Schur/TwoClockSpectrumObstruction.claim; result=D5/S3/Quantum/Matrix/Schur/TwoClockSpectrumObstruction.result; claim=D5/S3/Quantum/Matrix/Schur/TwoClockSpectrumObstruction.claim
   digest: Two unordered two-port clock spectra can conceal the sum of the residue ranks. -/

module

public import Mathlib.Data.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import OmegaBuild.Commands

compile_only_with_mathlib

/-! Unordered eigenvalue observations for diagonal Schur responses at two known poles. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace D5.S3.Quantum.Matrix.Schur.TwoClockSpectrumObstruction

/-- The two vectors give the diagonal residues at poles `-1/2` and `1/2`. -/
abbrev Residues := (Fin 2 → ℝ) × (Fin 2 → ℝ)

/-- Diagonal entries of the resolvent response. -/
def response (R : Residues) (x : ℝ) (i : Fin 2) : ℝ :=
  R.1 i / (x + 1 / 2) + R.2 i / (x - 1 / 2)

/-- Nonnegative diagonal residues and a trace bound ensuring a strict contraction at zero
visible block. -/
def admissible (R : Residues) : Prop :=
  (∀ i, 0 ≤ R.1 i ∧ 0 ≤ R.2 i) ∧
    R.1 0 + R.1 1 + R.2 0 + R.2 1 < 1 / 4

/-- The sum of the ranks of the two diagonal residues. -/
def rankSum (R : Residues) : ℕ :=
  (Matrix.diagonal R.1).rank + (Matrix.diagonal R.2).rank

/-- The characteristic polynomial evaluated at `λ`, retaining the unordered spectrum. -/
def characteristic (R : Residues) (x λ : ℝ) : ℝ :=
  (λ - response R x 0) * (λ - response R x 1)

/-- Proposed recovery of the residue rank sum from two unordered spectra and the trace. -/
def claim : Prop :=
  ∀ R T : Residues, admissible R → admissible T →
    (∀ λ, characteristic R 1 λ = characteristic T 1 λ) →
    (∀ λ, characteristic R 2 λ = characteristic T 2 λ) →
    (∀ x, response R x 0 + response R x 1 = response T x 0 + response T x 1) →
    rankSum R = rankSum T

private def separated : Residues :=
  (fun i => if i = 0 then 3 / 32 else 0, fun i => if i = 0 then 0 else 1 / 24)

private def mixed : Residues :=
  (fun i => if i = 0 then 5 / 128 else 7 / 128,
   fun i => if i = 0 then 7 / 384 else 3 / 128)

/-- Two strict-contraction data sets with equal observed spectra and full trace have
residue rank sums two and four. -/
theorem result : ¬ claim := by
  intro recover
  have separatedOk : admissible separated := by
    refine ⟨fun i => ?_, ?_⟩
    · by_cases hi : i = 0 <;> norm_num [separated, hi]
    · norm_num [separated]
  have mixedOk : admissible mixed := by
    refine ⟨fun i => ?_, ?_⟩
    · by_cases hi : i = 0 <;> norm_num [mixed, hi]
    · norm_num [mixed]
  have one : ∀ λ, characteristic separated 1 λ = characteristic mixed 1 λ := by
    intro λ
    norm_num [characteristic, response, separated, mixed]
  have two : ∀ λ, characteristic separated 2 λ = characteristic mixed 2 λ := by
    intro λ
    norm_num [characteristic, response, separated, mixed, mul_comm]
  have traceEq : ∀ x, response separated x 0 + response separated x 1 =
      response mixed x 0 + response mixed x 1 := by
    intro x
    norm_num [response, separated, mixed, div_eq_mul_inv] <;> ring
  have ranks := recover separated mixed separatedOk mixedOk one two traceEq
  classical
  norm_num [rankSum, Matrix.rank_diagonal, Fintype.card_subtype, Fin.card_filter_univ_succ,
    separated, mixed] at ranks

end D5.S3.Quantum.Matrix.Schur.TwoClockSpectrumObstruction
