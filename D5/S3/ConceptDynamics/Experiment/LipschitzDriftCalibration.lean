/- GID: D5/S3/ConceptDynamics/Experiment/LipschitzDriftCalibration
   generality: G
   mirror-B: D5/B/S3/ConceptDynamics/Experiment/LipschitzDriftCalibration
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Pairwise reduced measurements determine the exact gain set under Lipschitz drift and individual error bounds. -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace D5.S3.ConceptDynamics.Experiment.LipschitzDriftCalibration

def difference {I : Type*} (reading : I → ℝ) (i j : I) : ℝ :=
  reading i - reading j

private theorem distance_chain (a b c : ℝ) : |a - c| ≤ |a - b| + |b - c| := by
  rw [show a - c = (a - b) + (b - c) by ring]
  exact abs_add_le _ _

/-- A gain is feasible exactly when all pairwise differences fit the drift and error budgets.
The witness defines a single drift on the entire real time axis, including coincident sample times. -/
theorem feasible_iff {I : Type*} [Fintype I] [Nonempty I]
    (time reading template bound : I → ℝ) (gain rate : ℝ) (rate_nonnegative : 0 ≤ rate) :
    (∃ (drift : ℝ → ℝ) (err : I → ℝ),
      (∀ a b, |drift a - drift b| ≤ rate * |a - b|) ∧
      (∀ i, reading i = gain * template i + drift (time i) + err i) ∧
      (∀ i, |err i| ≤ bound i)) ↔
    ∀ i j, |difference reading i j - gain * difference template i j| ≤
      bound i + bound j + rate * |time i - time j| := by
  classical
  constructor
  · rintro ⟨drift, err, hrate, hfit, herr⟩ i j
    rw [abs_le]
    have hd := abs_le.mp (hrate (time i) (time j))
    have hi := abs_le.mp (herr i)
    have hj := abs_le.mp (herr j)
    unfold difference
    rw [hfit i, hfit j]
    exact ⟨by linarith [hd.1, hi.1, hj.2], by linarith [hd.2, hi.2, hj.1]⟩
  · intro h
    let residual := fun i => reading i - gain * template i
    let lower := fun i => residual i - bound i
    let upper := fun i => residual i + bound i
    let cone := fun a i => lower i - rate * |a - time i|
    let drift := fun a => (Finset.univ : Finset I).sup' Finset.univ_nonempty (cone a)
    have le_drift (a : ℝ) (i : I) : cone a i ≤ drift a :=
      Finset.le_sup' (cone a) (Finset.mem_univ i)
    have drift_le (a b : ℝ) : drift a ≤ drift b + rate * |a - b| := by
      apply Finset.sup'_le
      intro i _
      have ht := mul_le_mul_of_nonneg_left (distance_chain b a (time i)) rate_nonnegative
      rw [abs_sub_comm b a, mul_add] at ht
      dsimp only [cone] at *
      linarith [le_drift b i]
    have hrate (a b : ℝ) : |drift a - drift b| ≤ rate * |a - b| := by
      rw [abs_le]
      have hrev := drift_le b a
      rw [abs_sub_comm b a] at hrev
      exact ⟨by linarith, by linarith [drift_le a b]⟩
    have hlo (i : I) : lower i ≤ drift (time i) := by
      simpa [cone] using le_drift (time i) i
    have hup (i : I) : drift (time i) ≤ upper i := by
      apply Finset.sup'_le
      intro j _
      have hj := (abs_le.mp (h j i)).2
      rw [abs_sub_comm (time j) (time i)] at hj
      dsimp [difference] at hj
      dsimp [cone, lower, upper, residual]
      linarith
    refine ⟨drift, fun i => residual i - drift (time i), hrate, ?_, ?_⟩
    · intro i
      dsimp only [residual]
      ring
    · intro i
      rw [abs_le]
      have a := hlo i
      have b := hup i
      dsimp only [lower, upper] at a b
      exact ⟨by linarith, by linarith⟩

end D5.S3.ConceptDynamics.Experiment.LipschitzDriftCalibration
