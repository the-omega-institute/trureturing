/- GID: D5/S3/Quantum/FourierCircuit/WalshCoherentAncilla
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/WalshCoherentAncilla
   mirror-E: none(waiver:literal-coherent-binary-Walsh-witness)
   anchors: []
   utility: none
   digest: A common pure-state qubit ancilla preserves strict Walsh prior reversal with explicit noncommuting states and an exact signed-gap bound. -/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace D5.S3.Quantum.FourierCircuit.WalshCoherentAncilla
open scoped BigOperators
noncomputable section

def rad (a b h : ℝ) : ℝ := Real.sqrt ((a-b)^2+4*a*b*h^2)

theorem actual_block_trace_det (a b r h : ℝ) (hu : r^2+h^2=1) :
    (a-b*r^2)+(-b*h^2)=a-b ∧
    (a-b*r^2)*(-b*h^2)-(-b*r*h)^2= -a*b*h^2 := by
  constructor
  · linear_combination -b*hu
  · ring

theorem coherent_eigenvalues (a b r h : ℝ) (ha : 0≤a) (hb : 0≤b) (hu : r^2+h^2=1) :
    let l := (a-b+rad a b h)/2
    let m := (a-b-rad a b h)/2
    l+m=(a-b*r^2)+(-b*h^2) ∧
    l*m=(a-b*r^2)*(-b*h^2)-(-b*r*h)^2 ∧
    0≤l ∧ m≤0 ∧ |l|+|m|=rad a b h := by
  dsimp
  obtain ⟨ht,hd⟩ := actual_block_trace_det a b r h hu
  have hp : 0≤4*a*b*h^2 := by positivity
  have hs : (rad a b h)^2=(a-b)^2+4*a*b*h^2 :=
    Real.sq_sqrt (by positivity)
  have hr : 0≤rad a b h := Real.sqrt_nonneg _
  have hab : |a-b|≤rad a b h := by
    by_contra! hn
    have hh := mul_pos (show 0 < |a-b|-rad a b h by linarith)
      (show 0 < |a-b|+rad a b h by linarith)
    nlinarith only [hh,hs,hp,sq_abs (a-b)]
  obtain ⟨hlo,hhi⟩ := abs_le.mp hab
  have p : 0≤(a-b+rad a b h)/2 := by linarith
  have q : (a-b-rad a b h)/2≤0 := by linarith
  refine ⟨by rw [ht]; ring, ?_,p,q,?_⟩
  · rw [hd]
    nlinarith only [hs]
  · rw [abs_of_nonneg p,abs_of_nonpos q]
    ring

/-- One-sided rather than twice the usual two-sided perturbation estimate. -/
theorem coherent_advantage_block (a b h : ℝ) (ha : 0≤a) (hb : 0≤b) (hh : 0≤h) :
    |a-b|≤rad a b h ∧ rad a b h≤|a-b|+h*(a+b) := by
  have prod : 0≤4*a*b*h^2 := by positivity
  have sq : (rad a b h)^2=(a-b)^2+4*a*b*h^2 := Real.sq_sqrt (by positivity)
  have hnon : 0≤rad a b h := Real.sqrt_nonneg _
  have L : |a-b|≤rad a b h := by
    by_contra! hn
    have hlt := mul_pos (show 0 < |a-b|-rad a b h by linarith)
      (show 0 < |a-b|+rad a b h by linarith)
    nlinarith only [hlt,sq,prod,sq_abs (a-b)]
  refine ⟨L,?_⟩
  by_contra! hn
  have hz : 0≤h*(a+b) := by positivity
  have has : 0≤|a-b| := abs_nonneg _
  have ht := mul_pos (show 0<rad a b h-(|a-b|+h*(a+b)) by linarith)
    (show 0<rad a b h+(|a-b|+h*(a+b)) by linarith)
  have hp := mul_nonneg (sq_nonneg h) (sq_nonneg (a-b))
  have hx := mul_nonneg has hz
  nlinarith only [sq,sq_abs (a-b),ht,hp,hx]

def classicalScore {I : Type*} (s : Finset I) (a b : I → ℝ) : ℝ :=
  (1+∑ i ∈ s, |a i-b i|)/2
def coherentScore {I : Type*} (s : Finset I) (a b : I → ℝ) (h : ℝ) : ℝ :=
  (1+∑ i ∈ s, rad (a i) (b i) h)/2

theorem coherent_gain {I : Type*} (s : Finset I) (a b : I → ℝ) (h : ℝ)
    (ha : ∀ i∈s, 0≤a i) (hb : ∀ i∈s, 0≤b i) (hh : 0≤h)
    (hs : ∑ i∈s, (a i+b i)=1) :
    classicalScore s a b ≤ coherentScore s a b h ∧
      coherentScore s a b h ≤ classicalScore s a b+h/2 := by
  have lo := Finset.sum_le_sum (fun i hi => (coherent_advantage_block (a i) (b i) h (ha i hi) (hb i hi) hh).1)
  have hi := Finset.sum_le_sum (fun i hi => (coherent_advantage_block (a i) (b i) h (ha i hi) (hb i hi) hh).2)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,hs,mul_one] at hi
  unfold classicalScore coherentScore
  constructor <;> linarith

theorem coherent_crossing (s0 i0 s1 i1 S0 I0 S1 I1 h : ℝ)
    (gap0 : h / 2 < s0 - i0) (gap1 : h / 2 < i1 - s1)
    (hs0 : s0 ≤ S0) (hi0 : I0 ≤ i0 + h / 2)
    (hs1 : S1 ≤ s1 + h / 2) (hi1 : i1 ≤ I1) :
    I0 < S0 ∧ S1 < I1 := by constructor <;> linarith

theorem rational_ancilla :
    ((16383:ℝ)/16385)^2+((256:ℝ)/16385)^2=1 ∧
    (256:ℝ)/16385/2 < 1/88 ∧ (256:ℝ)/16385/2 < 3/176 := by norm_num

/-- The (0,1) entry of the literal weighted rank-one commutator. -/
theorem flag_commutator_nonzero (a b r h : ℝ)
    (ha : 0<a) (hb : 0<b) (hr : 0<r) (hh : 0<h) :
    a*(b*r*h) + (0:ℝ)*(b*h^2) - ((b*r^2)*0+(b*r*h)*0) ≠ 0 := by
  have hp : 0<a*(b*r*h) := by positivity
  simpa using ne_of_gt hp

end
end D5.S3.Quantum.FourierCircuit.WalshCoherentAncilla

#print axioms D5.S3.Quantum.FourierCircuit.WalshCoherentAncilla.coherent_eigenvalues
#print axioms D5.S3.Quantum.FourierCircuit.WalshCoherentAncilla.coherent_advantage_block
#print axioms D5.S3.Quantum.FourierCircuit.WalshCoherentAncilla.coherent_gain
#print axioms D5.S3.Quantum.FourierCircuit.WalshCoherentAncilla.coherent_crossing
#print axioms D5.S3.Quantum.FourierCircuit.WalshCoherentAncilla.rational_ancilla
#print axioms D5.S3.Quantum.FourierCircuit.WalshCoherentAncilla.flag_commutator_nonzero
