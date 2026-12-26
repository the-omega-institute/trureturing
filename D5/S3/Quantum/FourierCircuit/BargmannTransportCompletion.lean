/- GID: D5/S3/Quantum/FourierCircuit/BargmannTransportCompletion
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/BargmannTransportCompletion
   mirror-E: none(waiver:conditional-physical-cyclic-transport)
   anchors: []
   utility: none
   digest: Exact characteristic-zero three-character inversion retained from the historical general-field scope. -/
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace D5.S3.Quantum.FourierCircuit.BargmannTransportCompletion
section Character
variable {K : Type*} [Field K] [CharZero K]
theorem fourierFlatClosure (w A C D T : K)
    (hw : w^2+w+1=0) (hn : w ≠ 0) (ho : w ≠ 1)
    (e₀ : A+C+D=T) (e₁ : A+w*C+w^2*D=T) (e₂ : A+w^2*C+w*D=T) :
    C=0 ∧ D=0 ∧ A=T := by
  have z : (3 : K)*(C+D)=0 := by
    linear_combination 2*e₀-e₁-e₂+(C+D)*hw
  have zd := (mul_eq_zero.mp z).resolve_left (by norm_num)
  have t : (w*(1-w))*(C-D)=0 := by linear_combination e₁-e₂
  have nz : w * (1-w) ≠ 0 := mul_ne_zero hn (sub_ne_zero.mpr (Ne.symm ho))
  have td := (mul_eq_zero.mp t).resolve_left nz
  have c : C=0 := by linear_combination (1/2:K)*zd+(1/2:K)*td
  have d : D=0 := by linear_combination zd-c
  have a : A=T := by linear_combination e₀-c-d
  exact ⟨c,d,a⟩


end Character
#print axioms fourierFlatClosure
end D5.S3.Quantum.FourierCircuit.BargmannTransportCompletion
