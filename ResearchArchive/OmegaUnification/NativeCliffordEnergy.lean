import NativePrimeEnergy

namespace NativeWords
open NativeFive Filter
noncomputable section

def axisI : Quaternion ℝ := ⟨0,1,0,0⟩
def plusMass (q : Quaternion ℝ) := q.re^2+q.imI^2
def minusMass (q : Quaternion ℝ) := q.imJ^2+q.imK^2
def signedDiff (q : Quaternion ℝ) (g : NativeFive.Gate) :=
  NativeFive.hopfT (NativeFive.act g q) -
    NativeFive.hopfT (NativeFive.act g (NativeFive.act g q))

def cliffEnergy (q : Quaternion ℝ) :=
  fourEnergy q + fourEnergy (q*axisI) - 2*(signedDiff q 7 + signedDiff q 28)^2

theorem pair_correction (q : Quaternion ℝ) :
    signedDiff q 7 + signedDiff q 28 = 8*q.re*q.imI := by
  unfold signedDiff
  rw [NativeFive.trace_identity,NativeFive.trace_identity]
  unfold NativeFive.reading
  rw [show coeff 7 0 = 4 by decide +kernel,
      show coeff 7 1 = 4 by decide +kernel,
      show coeff 7 2 = 4 by decide +kernel,
      show coeff 7 3 = 0 by decide +kernel,
      show coeff 7 4 = 0 by decide +kernel,
      show coeff 7 5 = 0 by decide +kernel,
      show coeff 7 6 = 0 by decide +kernel,
      show coeff 7 7 = 0 by decide +kernel,
      show coeff 7 8 = 0 by decide +kernel,
      show coeff 28 0 = 4 by decide +kernel,
      show coeff 28 1 = -4 by decide +kernel,
      show coeff 28 2 = -4 by decide +kernel,
      show coeff 28 3 = 0 by decide +kernel,
      show coeff 28 4 = 0 by decide +kernel,
      show coeff 28 5 = 0 by decide +kernel,
      show coeff 28 6 = 0 by decide +kernel,
      show coeff 28 7 = 0 by decide +kernel,
      show coeff 28 8 = 0 by decide +kernel]
  push_cast
  ring

theorem cliff_product (q : Quaternion ℝ) :
    cliffEnergy q = 64 * plusMass q * minusMass q := by
  rw [cliffEnergy, pair_correction, energy_identity, energy_identity, map_mul]
  simp [plusMass,minusMass,axisI,Quaternion.normSq_def']
  ring

theorem cliff_hopf (q : Quaternion ℝ) :
    cliffEnergy q = 16*((q*axisI*star q).imJ^2+(q*axisI*star q).imK^2) := by
  rw [cliff_product]
  simp [plusMass,minusMass,axisI]
  ring

theorem cliff_peak (q : Quaternion ℝ) (hu : Quaternion.normSq q = 1) :
    cliffEnergy q = 16 ↔ plusMass q = 1/2 := by
  have h : plusMass q + minusMass q = 1 := by
    rw [Quaternion.normSq_def'] at hu
    unfold plusMass minusMass
    linarith
  rw [cliff_product,show minusMass q = 1-plusMass q by linarith]
  constructor
  · intro e
    nlinarith
  · intro e
    rw [e]
    norm_num

theorem trigram_peak (n : Fin 8) : cliffEnergy (rotor n.val) = 16 := by
  apply (cliff_peak _ (rot_unit _)).mpr
  simp only [plusMass,rotor,div_pow,bit_sq]
  norm_num

def across (r : ℝ) : Quaternion ℝ :=
  ⟨(primeArc r).re,0,(primeArc r).imI,0⟩

theorem across_unit (r : ℝ) : Quaternion.normSq (across r) = 1 := by
  simpa [across,Quaternion.normSq_def',primeArc] using primeArc_unit r

theorem across_energy (r : ℝ) : cliffEnergy (across r) = fourEnergy (primeArc r) := by
  rw [cliff_product,energy_identity]
  simp [plusMass,minusMass,across,Quaternion.normSq_def',primeArc]

theorem cliff_iff_rh (S : Finset ℕ) (k : ℕ → ℤ) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      cliffEnergy (across (residual S k n)) ≤ C * windowRate n ^ 2) ↔
      RiemannHypothesis := by
  simp only [across_energy]
  exact energy_iff_rh S k (fun n => primeArc (residual S k n))
    (Eventually.of_forall fun _ => ⟨primeArc_unit _,rfl⟩)

#print axioms trigram_peak
#print axioms across_unit
#print axioms cliff_iff_rh
#print axioms cliff_product
#print axioms cliff_hopf
#print axioms cliff_peak
end
end NativeWords
