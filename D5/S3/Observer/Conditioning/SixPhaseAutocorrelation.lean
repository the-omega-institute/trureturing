/- GID: D5/S3/Observer/Conditioning/SixPhaseAutocorrelation
   generality: G
   mirror-B: D5/B/S3/Observer/Conditioning/SixPhaseAutocorrelation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The half-turn variation of six-phase autocorrelation is the maximum of two quadratic readouts. -/
import Mathlib.Tactic

noncomputable section
open scoped BigOperators

namespace D5.S3.Observer.Conditioning.SixPhaseAutocorrelation

/-- The ordered difference mass on the cyclic group of six phases. -/
def correlation (a : Fin 6 → ℝ) (j : Fin 6) : ℝ := ∑ k, a k * a (k + j)

/-- Half the L1 discrepancy between a cyclic difference law and its translate by three. -/
def variation (a : Fin 6 → ℝ) : ℝ :=
  (∑ j, |correlation a j - correlation a (j + 3)|) / 2

/-- The even-minus-odd mass of the inputs. -/
def bias (a : Fin 6 → ℝ) : ℝ := (a 0 - a 3) + (a 4 - a 1) + (a 2 - a 5)

/-- The squared differences of opposite input masses. -/
def energy (a : Fin 6 → ℝ) : ℝ :=
  (a 0 - a 3)^2 + (a 4 - a 1)^2 + (a 2 - a 5)^2

private def crossTerm (a : Fin 6 → ℝ) : ℝ :=
  (a 0 - a 3) * (a 4 - a 1) +
  (a 4 - a 1) * (a 2 - a 5) +
  (a 2 - a 5) * (a 0 - a 3)

private theorem row_gap (a : Fin 6 → ℝ) (j : Fin 6) :
    correlation a j - correlation a (j + 3) =
      ![energy a, -crossTerm a, crossTerm a, -energy a, crossTerm a, -crossTerm a] j := by
  fin_cases j <;> norm_num [correlation, Fin.sum_univ_succ, energy, crossTerm, Fin.reduceFinMk] <;> ring

/-- For normalized masses this is the total variation of the ordered relative phase
against its half turn. For unnormalized masses both sides scale quadratically. -/
theorem half_turn_variation (a : Fin 6 → ℝ) :
    variation a = max (bias a ^ 2) (2 * energy a - bias a ^ 2) := by
  have nonneg : 0 ≤ energy a := by unfold energy; positivity
  have parity : bias a ^ 2 = energy a + 2 * crossTerm a := by
    unfold bias energy crossTerm
    ring
  unfold variation
  simp_rw [row_gap]
  simp [Fin.sum_univ_succ, abs_neg, abs_of_nonneg nonneg]
  rw [parity]
  rcases le_total 0 (crossTerm a) with h | h
  · rw [abs_of_nonneg h, max_eq_left (by linarith)]
    ring
  · rw [abs_of_nonpos h, max_eq_right (by linarith)]
    ring

end D5.S3.Observer.Conditioning.SixPhaseAutocorrelation
