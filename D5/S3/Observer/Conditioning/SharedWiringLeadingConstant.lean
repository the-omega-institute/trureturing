/- GID: D5/S3/Observer/Conditioning/SharedWiringLeadingConstant
   generality: G
   mirror-B: D5/B/S3/Observer/Conditioning/SharedWiringLeadingConstant
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The small joint-error inverse constant on finite shared-wiring designs is exactly one, with four-label realizers of every error through one quarter. -/
import D5.S3.Observer.Conditioning.SharedWiringStability
import Mathlib.Tactic

noncomputable section
open scoped BigOperators
namespace D5.S3.Observer.Conditioning.SharedWiringLeadingConstant
open D5.S3.Observer.Conditioning.SharedWiringStability

def swapPair (i : Fin 4) : Fin 4 := ![1,0,3,2] i
private theorem twice : Function.Involutive swapPair := by
  intro i
  fin_cases i <;> rfl

def four : Design := ⟨4,⟨swapPair,swapPair,twice,twice⟩,twice⟩

def first (t : ℝ) : Fin 4 → ℝ := ![1/4+t,1/4-t,1/4,1/4]
def second (t : ℝ) : Fin 4 → ℝ := ![1/4,1/4,1/4+t,1/4-t]

def orbitError (W : Design) (μ ν : State W) : ℝ :=
  min (dTV μ ν) (dTV μ (ν ∘ W.flip))
def pairError (W : Design) (μ ν : State W) : ℝ :=
  jointFull (fun i j => read W μ i j - read W ν i j) / 2

private theorem probabilities (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1/4) :
    IsProbabilityVector (first t) ∧ IsProbabilityVector (second t) := by
  constructor <;> constructor
  · intro i
    fin_cases i <;> simp [first] <;> linarith
  · simp [first,Fin.sum_univ_four]
    ring
  · intro i
    fin_cases i <;> simp [second] <;> linarith
  · simp [second,Fin.sum_univ_four]
    ring

private def coeff (i j : Fin 4) : ℝ :=
  ![![1,-1,0,0],![-1,1,0,0],![0,0,-1,1],![0,0,1,-1]] i j

private theorem diff (t : ℝ) (i j : Fin 4) :
    read four (first t) i j - read four (second t) i j = coeff i j * t^2 := by
  change (first t i * first t j + first t (swapPair i) * first t (swapPair j))/2 -
    (second t i * second t j + second t (swapPair i) * second t (swapPair j))/2 = _
  fin_cases i <;> fin_cases j <;> norm_num [swapPair,first,second,coeff] <;> ring

private theorem errors (t : ℝ) (lo : 0 ≤ t) :
    orbitError four (first t) (second t) = 2*t ∧ pairError four (first t) (second t) = 4*t^2 := by
  constructor
  · change min (dTV (first t) (second t)) (dTV (first t) (second t ∘ swapPair)) = _
    simp [dTV,fullVariation,Fin.sum_univ_four,first,second,swapPair,abs_of_nonneg lo]
    ring
  · change (∑ i : Fin 4, ∑ j : Fin 4, |read four (first t) i j - read four (second t) i j|)/2 = _
    simp_rw [diff,abs_mul,abs_of_nonneg (sq_nonneg t)]
    norm_num [coeff,Fin.sum_univ_four]
    ring

/-- Two candidate input laws compared on a common calibrated design. -/
abbrev Inputs (W : Design) := State W × State W

/-- The joint total variation measured between the shared-wiring pair reports. -/
def observed (W : Design) (p : Inputs W) := pairError W p.1 p.2

/-- A uniform small-noise bound on this design, and an exact realizer on four
labels for every joint total variation between zero and one quarter. -/
def sharpLaw (W : Design) (measure : Inputs W → ℝ) : Prop :=
  (∀ (p : Inputs W), IsProbabilityVector p.1 → IsProbabilityVector p.2 →
    ∀ ε : ℝ, 0 < ε → 0 ≤ measure p → measure p ≤ ε^2 →
      orbitError W p.1 p.2 ≤ (1+ε)*Real.sqrt (measure p)) ∧
  ∀ η : ℝ, 0 ≤ η → η ≤ 1/4 →
    ∃ μ ν : State four, IsProbabilityVector μ ∧ IsProbabilityVector ν ∧
      pairError four μ ν = η ∧ orbitError four μ ν = Real.sqrt η

/-- The leading coefficient of the inverse square-root modulus is one. -/
theorem shared_wiring_leading_constant (W : Design) : sharpLaw W (observed W) := by
  constructor
  · intro p hμ hν ε hε low small
    let δ := observed W p
    have bound : orbitError W p.1 p.2 ≤ δ + Real.sqrt δ :=
      (shared_wiring_stability W).1 p.1 p.2 hμ hν
    have hs : Real.sqrt δ ≤ ε := (Real.sqrt_le_iff).2 ⟨hε.le,small⟩
    have hsquare := Real.sq_sqrt (show 0 ≤ δ from low)
    have prod := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg δ)
    change _ ≤ (1+ε)*Real.sqrt δ
    nlinarith
  · intro η low high
    let t := Real.sqrt η / 2
    have hs := Real.sq_sqrt low
    have non : 0 ≤ t := by dsimp [t]; positivity
    have cap : t ≤ 1/4 := by
      dsimp [t]
      have s : Real.sqrt η ≤ 1/2 := (Real.sqrt_le_iff).2 ⟨by norm_num,by nlinarith⟩
      linarith
    obtain ⟨P,Q⟩ := probabilities t non cap
    obtain ⟨d,j⟩ := errors t non
    refine ⟨first t,second t,P,Q,?_,?_⟩
    · rw [j]
      dsimp [t]
      nlinarith
    · rw [d]
      dsimp [t]
      ring

end D5.S3.Observer.Conditioning.SharedWiringLeadingConstant
