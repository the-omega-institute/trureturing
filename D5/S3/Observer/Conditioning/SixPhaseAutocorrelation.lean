/- GID: D5/S3/Observer/Conditioning/SixPhaseAutocorrelation
   generality: G
   mirror-B: D5/B/S3/Observer/Conditioning/SixPhaseAutocorrelation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: At fixed six-phase parity bias p the attainable half-turn variations fill the entire interval from p squared to one. -/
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
private theorem half_turn_variation (a : Fin 6 → ℝ) :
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

/-- A normalized, nonnegative mass law on the six residues. -/
def Probability (a : Fin 6 → ℝ) : Prop := (∀ i, 0 ≤ a i) ∧ (∑ i, a i) = 1

/-- The smallest possible half-turn variation at a specified parity bias. -/
def parityFloor (p : ℝ) : ℝ := p^2

private theorem upper (a : Fin 6 → ℝ) (ha : Probability a) : variation a ≤ 1 := by
  have nonneg (j : Fin 6) : 0 ≤ correlation a j :=
    Finset.sum_nonneg (fun k _ => mul_nonneg (ha.1 _) (ha.1 _))
  have total : (∑ j, correlation a j) = 1 := by
    have hs := ha.2
    rw [show (∑ j, correlation a j) = (∑ j, a j)^2 by
      norm_num [correlation, Fin.sum_univ_succ, Fin.reduceFinMk]
      ring, hs]
    norm_num
  have shift : (∑ j : Fin 6, correlation a (j+3)) = ∑ j, correlation a j := by
    norm_num [Fin.sum_univ_succ, Fin.reduceFinMk]
    ring
  have bound : (∑ j, |correlation a j-correlation a (j+3)|) ≤
      ∑ j, (correlation a j+correlation a (j+3)) := by
    apply Finset.sum_le_sum
    intro j _
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg (nonneg _),abs_of_nonneg (nonneg _)])
  rw [Finset.sum_add_distrib,shift,total] at bound
  unfold variation
  linarith

/-- A four-cell witness with an antipodally balanced reserve at residues 2 and 5. -/
private def family (p r : ℝ) : Fin 6 → ℝ :=
  ![(r+p)/2, (r-p)/2, (1-r)/2, 0, 0, (1-r)/2]

private theorem family_probability (p r : ℝ) (hl : |p| ≤ r) (hu : r ≤ 1) :
    Probability (family p r) := by
  obtain ⟨hpl,hpu⟩ := abs_le.mp hl
  constructor
  · intro i
    fin_cases i <;> norm_num [family] <;> linarith
  · norm_num [family, Fin.sum_univ_succ]
    ring

private theorem family_bias (p r : ℝ) : bias (family p r) = p := by
  norm_num [family,bias]
  ring

private theorem family_variation (p r : ℝ) (hle : p^2 ≤ r^2) : variation (family p r) = r^2 := by
  rw [half_turn_variation, family_bias]
  convert max_eq_right hle using 1
  congr 1
  norm_num [energy,family]
  ring

/-- Exactly the full fixed-parity interval of normalized autocorrelation distances
is realizable, including both endpoints and all intermediate values. -/
theorem fixed_parity_range (p v : ℝ) :
    (∃ a, Probability a ∧ bias a=p ∧ variation a=v) ↔
    |p| ≤ 1 ∧ parityFloor p ≤ v ∧ v ≤ 1 := by
  constructor
  · rintro ⟨a,ha,rfl,rfl⟩
    refine ⟨?_,?_,upper a ha⟩
    · have hs := ha.2
      simp only [Fin.sum_univ_succ] at hs
      norm_num [Fin.reduceFinMk] at hs
      unfold bias
      exact abs_le.mpr ⟨by linarith [ha.1 0,ha.1 2,ha.1 4],by linarith [ha.1 1,ha.1 3,ha.1 5]⟩
    · rw [half_turn_variation]
      exact le_max_left _ _
  · rintro ⟨hp,hl,hu⟩
    have hv : 0 ≤ v := (sq_nonneg p).trans hl
    have hs := Real.sq_sqrt hv
    have hr := Real.sqrt_nonneg v
    have lower : |p| ≤ Real.sqrt v := by
      by_contra! fail
      have bad := mul_pos (sub_pos.mpr fail) (show 0 < |p|+Real.sqrt v by linarith)
      rw [parityFloor] at hl
      nlinarith [sq_abs p]
    have up : Real.sqrt v ≤ 1 := by nlinarith
    refine ⟨family p (Real.sqrt v),family_probability _ _ lower up,family_bias _ _,?_⟩
    rw [family_variation p (Real.sqrt v) (by simpa [hs, parityFloor] using hl),hs]

end D5.S3.Observer.Conditioning.SixPhaseAutocorrelation
