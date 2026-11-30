/- GID: D5/S3/Estimation/SequentialDecisionRisk/PoissonPhysicalResidualTail
   generality: G
   mirror-B: D5/B/S3/Estimation/SequentialDecisionRisk/PoissonPhysicalResidualTail
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Probability.Distributions.Poisson.Basic]
   utility: none
   digest: Exact strict tail and paired tie identity for the physical unmarked Poisson discrepancy. -/

import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic

/-!
The strict tail of the physical unmarked signed field for the Q6.1 one-loop
Poisson experiment. The field `residualMass` is the discrepancy before
the separate correction by the upward count generator.
-/

open scoped NNReal
open MeasureTheory ProbabilityTheory

noncomputable section

namespace D5.S3.Estimation.SequentialDecisionRisk.PoissonPhysicalResidualTail

/-- The real Poisson singleton mass `p_t(k)`. -/
def poissonMass (t : ℝ≥0) (k : ℕ) : ℝ := (poissonMeasure t).real {k}

/-- The physical signed mass on the unmarked count `k`, in falling-factorial form. -/
def residualMass (L : ℕ) (t : ℝ≥0) (k : ℕ) : ℝ :=
  poissonMass t k *
    (((L : ℝ) - 1 / 2) * (t : ℝ) ^ 2 + ((L : ℝ) - 1) * (t : ℝ) -
      ((L : ℝ) - 1 / 2) * (k : ℝ) * ((k : ℝ) - 1) - ((L : ℝ) - 1) * (k : ℝ))

/-- The signed mass strictly above `j`, indexed by the counts `j + 1 + n`. -/
def residualTail (L : ℕ) (t : ℝ≥0) (j : ℕ) : ℝ :=
  ∑' n : ℕ, residualMass L t (n + (j + 1))

private theorem poissonMass_succ (t : ℝ≥0) (k : ℕ) :
    poissonMass t (k + 1) * ((k + 1 : ℕ) : ℝ) = poissonMass t k * (t : ℝ) := by
  unfold poissonMass
  rw [poissonMeasure_real_singleton, poissonMeasure_real_singleton,
    Nat.factorial_succ, Nat.cast_mul, pow_succ]
  have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hf : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp [hk, hf] <;> ring

private theorem poissonMass_succ_succ (t : ℝ≥0) (k : ℕ) :
    poissonMass t (k + 2) * ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) =
      poissonMass t k * (t : ℝ) ^ 2 := by
  have hcast : ((k + 2 : ℕ) : ℝ) - 1 = ((k + 1 : ℕ) : ℝ) := by
    push_cast <;> ring
  rw [hcast, poissonMass_succ t (k + 1)]
  calc
    _ = (poissonMass t (k + 1) * ((k + 1 : ℕ) : ℝ)) * (t : ℝ) := by ring
    _ = _ := by rw [poissonMass_succ t k]; ring

/-- The actual signed tail at every positive cutoff, including intensity zero. -/
theorem residualTail_eq (L : ℕ) (t : ℝ≥0) (j : ℕ) (hj : 1 ≤ j) :
    residualTail L t j =
      -poissonMass t j *
        (((L : ℝ) - 1 / 2) * ((t : ℝ) * (j : ℝ) + (t : ℝ) ^ 2) +
          ((L : ℝ) - 1) * (t : ℝ)) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, j = m + 1 := ⟨j - 1, by omega⟩
  let a := ((L : ℝ) - 1 / 2) * (t : ℝ) ^ 2
  let b := ((L : ℝ) - 1) * (t : ℝ)
  -- The shifted factorial terms give a difference of successive values of `g`.
  let g (n : ℕ) : ℝ :=
    a * (poissonMass t (n + m) + poissonMass t (n + m + 1)) +
      b * poissonMass t (n + m + 1)
  have hp : HasSum (fun k : ℕ => poissonMass t k) 1 := by
    simpa only [poissonMass, poissonMeasure_real_singleton] using hasSum_one_poissonMeasure t
  have hShift (k : ℕ) : Summable (fun n : ℕ => poissonMass t (n + k)) :=
    (summable_nat_add_iff (f := poissonMass t) k).2 hp.summable
  have hg : Summable g :=
    (((hShift m).add (hShift (m + 1))).mul_left a).add ((hShift (m + 1)).mul_left b)
  have hgShift : Summable (fun n : ℕ => g (n + 1)) :=
    (summable_nat_add_iff (f := g) 1).2 hg
  have hpoint (n : ℕ) : residualMass L t (n + (m + 2)) = g (n + 1) - g n := by
    let k := n + m
    have hindex : n + 1 + m = k + 1 := by dsimp only [k]; omega
    change residualMass L t (k + 2) = _
    dsimp only [g, a, b]
    rw [hindex]
    change residualMass L t (k + 2) =
      ((L : ℝ) - 1 / 2) * (t : ℝ) ^ 2 * (poissonMass t (k + 1) + poissonMass t (k + 2)) +
        ((L : ℝ) - 1) * (t : ℝ) * poissonMass t (k + 2) -
      (((L : ℝ) - 1 / 2) * (t : ℝ) ^ 2 * (poissonMass t k + poissonMass t (k + 1)) +
        ((L : ℝ) - 1) * (t : ℝ) * poissonMass t (k + 1))
    unfold residualMass
    linear_combination -((L : ℝ) - 1 / 2) * poissonMass_succ_succ t k -
      ((L : ℝ) - 1) * poissonMass_succ t (k + 1)
  calc
    residualTail L t (m + 1) = ∑' n : ℕ, (g (n + 1) - g n) := tsum_congr hpoint
    _ = -g 0 := by
      rw [hgShift.tsum_sub hg, hg.tsum_eq_zero_add]
      ring
    _ = _ := by
      dsimp only [g, a, b]
      rw [zero_add]
      linear_combination (((L : ℝ) - 1 / 2) * (t : ℝ)) * poissonMass_succ t m

/-- The difference of the physical signed tails at `j + h` and `j - h`, weighted by the tie. -/
theorem paired_residualTail_eq (L : ℕ) (j : ℕ) (hj : 1 ≤ j) (h α : ℝ)
    (tPlus tMinus : ℝ≥0) (hPlus : (tPlus : ℝ) = (j : ℝ) + h)
    (hMinus : (tMinus : ℝ) = (j : ℝ) - h)
    (hTie : α * poissonMass tPlus j = poissonMass tMinus j) :
    α * residualTail L tPlus j - residualTail L tMinus j =
      -2 * h * poissonMass tMinus j * (3 * ((L : ℝ) - 1 / 2) * (j : ℝ) + ((L : ℝ) - 1)) := by
  rw [residualTail_eq L tPlus j hj, residualTail_eq L tMinus j hj]
  calc
    _ = -(α * poissonMass tPlus j) *
          (((L : ℝ) - 1 / 2) * ((tPlus : ℝ) * (j : ℝ) + (tPlus : ℝ) ^ 2) +
            ((L : ℝ) - 1) * (tPlus : ℝ)) +
        poissonMass tMinus j *
          (((L : ℝ) - 1 / 2) * ((tMinus : ℝ) * (j : ℝ) + (tMinus : ℝ) ^ 2) +
            ((L : ℝ) - 1) * (tMinus : ℝ)) := by ring
    _ = _ := by rw [hTie, hPlus, hMinus]; ring

end D5.S3.Estimation.SequentialDecisionRisk.PoissonPhysicalResidualTail
