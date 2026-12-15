import NativePrimeLimit

namespace NativeHopfResidue
open NativeWords Finset Filter
noncomputable section

def bit (S : Finset ℕ) (i : ℕ) : ℤ :=
  if 0 ≤ drive (primeInput S) (bitState (primeInput S)) (i+1) then 1 else -1

def tally (S : Finset ℕ) (n h : ℕ) : ℤ :=
  ∑ i ∈ range h, ∑ j ∈ range h, ∑ a ∈ range (n+i-j), bit S a

def width (n : ℕ) := Nat.sqrt (blockBase n)
def modulus (n : ℕ) : ℤ := 2*(width n : ℤ)^2
def residue (S : Finset ℕ) (n : ℕ) := tally S n (width n) % modulus n
def phase (S : Finset ℕ) (n : ℕ) : ℝ := 128*(residue S n : ℝ)/(width n : ℝ)^2

theorem full (S : Finset ℕ) (n : ℕ) :
    observed S blockBase n = 128*(tally S n (width n) : ℝ)/(width n : ℝ)^2 := by
  unfold observed symmetricMean primeReading tally width
  push_cast
  simp only [Finset.mul_sum]
  simp [bitSign,bit]

theorem positive (n : ℕ) : 0 < width n := by
  unfold width blockBase
  exact Nat.sqrt_pos.mpr (by positivity)

theorem range_bound (S : Finset ℕ) (n : ℕ) :
    0 ≤ residue S n ∧ residue S n < modulus n := by
  have h := positive n
  have hm : 0 < modulus n := by unfold modulus; positivity
  exact ⟨Int.emod_nonneg _ hm.ne', Int.emod_lt_of_pos _ hm⟩

def liftIndex (S : Finset ℕ) (n : ℕ) := -(tally S n (width n) / modulus n)

theorem reduce (S : Finset ℕ) (n : ℕ) :
    phase S n = observed S blockBase n + 256*(liftIndex S n : ℝ) := by
  have e : residue S n = tally S n (width n) + modulus n * liftIndex S n := by
    unfold residue liftIndex
    rw [Int.emod_def,mul_neg,sub_eq_add_neg]
  have h := positive n
  rw [phase,e,full]
  unfold modulus
  push_cast
  field_simp
  ring

theorem exact_arc (S : Finset ℕ) (n : ℕ) :
    circular (threeScale (phase S) n) = circular (threeScale (observed S blockBase) n) := by
  rw [show phase S = _ from funext (reduce S)]
  exact three_shift _ _ _

theorem residue_iff_rh (S : Finset ℕ) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      circular (threeScale (phase S) n) ≤ C*windowRate n) ↔ RiemannHypothesis := by
  simpa only [← reduce] using readout_iff_rh S (liftIndex S)

#print axioms range_bound
#print axioms exact_arc
#print axioms residue_iff_rh
end
end NativeHopfResidue
