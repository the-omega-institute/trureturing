/- GID: D5/S3/Quantum/Divergence/TraceEntropy/PurityModularResponseRefutation
   generality: I
   mirror-B: D5/B/S3/Quantum/Divergence/TraceEntropy/PurityModularResponseRefutation
   mirror-E: none(waiver:normalized-ray-counterexample)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Quantum/Divergence/TraceEntropy/PurityModularResponseRefutation.claim; result=D5/S3/Quantum/Divergence/TraceEntropy/PurityModularResponseRefutation.result; claim=D5/S3/Quantum/Divergence/TraceEntropy/PurityModularResponseRefutation.claim
   digest: At a faithful fully pinched eight-level reference, normalized amplitude perturbations separate the linear entropy and fixed modular expectation derivatives. -/

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section
namespace D5.S3.Quantum.Divergence.TraceEntropy.PurityModularResponseRefutation

/-- Eight integer reference amplitudes in computational-basis order. -/
def reference (i : Fin 8) : ℝ := if i = 1 then 2 else if i = 2 then 4 else 1

private def direction (i : Fin 8) : ℝ :=
  if i = 0 then 2 else if i = 1 then -(5/4) else if i = 2 then 1/8 else 0

/-- The diagonal density of a fully pinched normalized amplitude vector. -/
def population (a : Fin 8 → ℝ) (i : Fin 8) : ℝ := a i ^ 2 / ∑ j, a j ^ 2

/-- One minus the trace of the squared diagonal density. -/
def deficit (a : Fin 8 → ℝ) : ℝ := 1 - ∑ i, (population a i)^2

/-- The trace against the fixed negative logarithm of the reference density. -/
def modularMean (a : Fin 8 → ℝ) : ℝ :=
  ∑ i, population a i * (-Real.log (population reference i))

/-- A common conversion of the two derivatives for all straight amplitude perturbations. -/
def claim : Prop := ∃ c : ℝ, ∀ v : Fin 8 → ℝ,
  deriv (fun t => modularMean (fun i => reference i + t * v i)) 0 =
    c * deriv (fun t => deficit (fun i => reference i + t * v i)) 0

private def ray (t : ℝ) (i : Fin 8) := reference i + t * direction i

private theorem ray_zero : ray 0 = reference := by funext i; simp [ray]

private theorem sum_sq : ∑ i, reference i ^ 2 = 26 := by
  norm_num [Fin.sum_univ_succ, reference]

private theorem square_deriv (i : Fin 8) :
    HasDerivAt (fun t => ray t i ^ 2) (2 * reference i * direction i) 0 := by
  have h := (((hasDerivAt_const (0 : ℝ) (reference i)).fun_add
    ((hasDerivAt_id (0 : ℝ)).mul_const (direction i))).fun_pow 2)
  simpa [ray, mul_assoc] using! h

private theorem population_deriv (i : Fin 8) :
    HasDerivAt (fun t => population (ray t) i) (2 * reference i * direction i / 26) 0 := by
  have hz : ∑ j, 2 * reference j * direction j = 0 := by
    norm_num [Fin.sum_univ_succ, reference, direction]
  have hn := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => square_deriv j)
  rw [hz] at hn
  have h0 : ∑ j, ray 0 j ^ 2 = 26 := by rw [ray_zero, sum_sq]
  have h := (square_deriv i).div hn (by simpa only [h0] using (show (26 : ℝ) ≠ 0 by norm_num))
  apply h.congr_deriv
  simp only [h0, mul_zero, sub_zero]
  ring

private theorem deficit_deriv : HasDerivAt (fun t => deficit (ray t)) 0 0 := by
  have h := (HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (population_deriv i).fun_pow 2)).const_sub 1
  apply h.congr_deriv
  norm_num [ray_zero, population, sum_sq, Fin.sum_univ_succ, reference, direction]

private theorem modular_deriv :
    HasDerivAt (fun t => modularMean (ray t)) (3 * Real.log 4 / 26) 0 := by
  have h := HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (population_deriv i).mul_const (-Real.log (population reference i)))
  apply h.congr_deriv
  have hlog (i : Fin 8) : Real.log (population reference i) =
      Real.log (reference i ^ 2) - Real.log 26 := by
    have hn : reference i ≠ 0 := by
      by_cases h1 : i = 1 <;> by_cases h2 : i = 2 <;> norm_num [reference, h1, h2]
    rw [population, sum_sq, Real.log_div (pow_ne_zero 2 hn) (by norm_num)]
  simp only [hlog]
  have h16 : Real.log 16 = 2 * Real.log 4 := by
    convert Real.log_pow (4 : ℝ) 2 using 1
    norm_num
  norm_num [Fin.sum_univ_succ, reference, direction, h16]
  ring

/-- No conversion reproduces the fixed modular response from the purity response. -/
theorem result : ¬ claim := by
  rintro ⟨c, hc⟩
  have h := hc direction
  change deriv (fun t => modularMean (ray t)) 0 = c * deriv (fun t => deficit (ray t)) 0 at h
  rw [modular_deriv.deriv, deficit_deriv.deriv, mul_zero] at h
  have hp : 0 < Real.log 4 := Real.log_pos (by norm_num)
  linarith

end D5.S3.Quantum.Divergence.TraceEntropy.PurityModularResponseRefutation
