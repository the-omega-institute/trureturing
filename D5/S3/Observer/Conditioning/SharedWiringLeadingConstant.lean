/- GID: D5/S3/Observer/Conditioning/SharedWiringLeadingConstant
   generality: G
   mirror-B: D5/B/S3/Observer/Conditioning/SharedWiringLeadingConstant
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The small joint-error inverse constant on finite shared-wiring designs is exactly one, with four-label realizers of every joint total variation in the unit interval. -/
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

private def leftLaw (a b c : ℝ) : Fin 4 → ℝ := ![a,b,c,c]
private def rightLaw (a b c : ℝ) : Fin 4 → ℝ := ![c,c,a,b]

private theorem laws (a b c : ℝ) (hb : 0 ≤ b) (hbc : b ≤ c) (hca : c ≤ a)
    (mass : a+b+2*c = 1) :
    IsProbabilityVector (leftLaw a b c) ∧ IsProbabilityVector (rightLaw a b c) := by
  constructor <;> constructor
  · intro i
    fin_cases i <;> simp [leftLaw] <;> linarith
  · simp [leftLaw,Fin.sum_univ_four]
    linarith
  · intro i
    fin_cases i <;> simp [rightLaw] <;> linarith
  · simp [rightLaw,Fin.sum_univ_four]
    linarith

private theorem orbitDistance (a b c : ℝ) (hbc : b ≤ c) (hca : c ≤ a) :
    orbitError four (leftLaw a b c) (rightLaw a b c) = a-b := by
  change min (dTV (leftLaw a b c) (rightLaw a b c))
    (dTV (leftLaw a b c) (rightLaw a b c ∘ swapPair)) = _
  simp [dTV, fullVariation, Fin.sum_univ_four, leftLaw, rightLaw, swapPair,
    abs_of_nonneg (sub_nonneg.mpr hca), abs_of_nonneg (sub_nonneg.mpr hbc),
    abs_of_nonpos (sub_nonpos.mpr hca), abs_of_nonpos (sub_nonpos.mpr hbc),
    add_comm, add_left_comm, add_assoc]

private def diagonalSign (i j : Fin 4) : ℝ :=
  ![![1,0,0,0],![0,1,0,0],![0,0,-1,0],![0,0,0,-1]] i j

private theorem jointDifference (a b c : ℝ) (hab : a*b = c^2) (i j : Fin 4) :
    read four (leftLaw a b c) i j - read four (rightLaw a b c) i j =
      diagonalSign i j * ((a-b)^2/2) := by
  change (leftLaw a b c i * leftLaw a b c j +
    leftLaw a b c (swapPair i) * leftLaw a b c (swapPair j))/2 -
    (rightLaw a b c i * rightLaw a b c j +
    rightLaw a b c (swapPair i) * rightLaw a b c (swapPair j))/2 = _
  fin_cases i <;> fin_cases j <;> norm_num [swapPair, leftLaw, rightLaw, diagonalSign] <;> nlinarith

private theorem jointDistance (a b c : ℝ) (hab : a*b = c^2) :
    pairError four (leftLaw a b c) (rightLaw a b c) = (a-b)^2 := by
  change (∑ i : Fin 4, ∑ j : Fin 4,
    |read four (leftLaw a b c) i j - read four (rightLaw a b c) i j|)/2 = _
  simp_rw [jointDifference a b c hab, abs_mul,
    abs_of_nonneg (show 0 ≤ (a-b)^2/2 by positivity)]
  norm_num [diagonalSign,Fin.sum_univ_four]
  ring

/-- Two candidate input laws compared on a common calibrated design. -/
abbrev Inputs (W : Design) := State W × State W

/-- The joint total variation measured between the shared-wiring pair reports. -/
def observed (W : Design) (p : Inputs W) := pairError W p.1 p.2

/-- A uniform small-noise bound on this design, and an exact realizer on four
labels for every joint total variation in the unit interval. -/
def sharpLaw (W : Design) (measure : Inputs W → ℝ) : Prop :=
  (∀ (p : Inputs W), IsProbabilityVector p.1 → IsProbabilityVector p.2 →
    ∀ ε : ℝ, 0 < ε → 0 ≤ measure p → measure p ≤ ε^2 →
      orbitError W p.1 p.2 ≤ (1+ε)*Real.sqrt (measure p)) ∧
  ∀ η : ℝ, 0 ≤ η → η ≤ 1 →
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
    let s := Real.sqrt η
    let a := (1+s)^2/4
    let b := (1-s)^2/4
    let c := (1-s^2)/4
    have hs : 0 ≤ s := Real.sqrt_nonneg η
    have hs1 : s ≤ 1 := (Real.sqrt_le_iff).2 ⟨by norm_num, by simpa using high⟩
    have hsquare : s^2 = η := Real.sq_sqrt low
    have hb : 0 ≤ b := by dsimp [b]; positivity
    have hbc : b ≤ c := by
      dsimp [b,c]
      nlinarith [mul_nonneg hs (sub_nonneg.mpr hs1)]
    have hca : c ≤ a := by
      dsimp [c,a]
      nlinarith [sq_nonneg s]
    have product : a*b = c^2 := by dsimp [a,b,c]; ring
    have mass : a+b+2*c = 1 := by dsimp [a,b,c]; ring
    have span : a-b = s := by dsimp [a,b]; ring
    obtain ⟨P,Q⟩ := laws a b c hb hbc hca mass
    refine ⟨leftLaw a b c,rightLaw a b c,P,Q,?_,?_⟩
    · rw [jointDistance a b c product, span, hsquare]
    · rw [orbitDistance a b c hbc hca, span]


end D5.S3.Observer.Conditioning.SharedWiringLeadingConstant
