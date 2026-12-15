import NativeSlotMask
namespace NativeSlotAllocation
open NativeSlotMask NativeSlotSpectralGate NativeSlotPairs
noncomputable section

def Q (p : ℝ) := prob (fun _ => p)
def J (p : ℝ) (M : Mask) := avg fun _ j => prob (fair p j) M
def allocation (p g m u : ℝ) (M : Mask) :=
  u*Q p M - m*J p M + g*∑ i : Slot, (Q p (flip M i)-Q p M)

def bitMass (p : Slot → ℝ) (M : Mask) (i : Slot) := if i ∈ M then p i else 1-p i

theorem splitProb (p : Slot → ℝ) (M : Mask) (j : Slot) :
    prob p M = bitMass p M j * ∏ i ∈ Finset.univ.erase j, bitMass p M i := by
  rw [Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  unfold prob bitMass
  rw [Finset.prod_ite]
  simp [Finset.filter_notMem_eq_sdiff]

theorem fairBound (p : ℝ) (hp : 0 < p) (hu : p ≤ 1/2) (M : Mask) (j : Slot) :
    prob (fair p j) M ≤ Q p M/(2*p) := by
  unfold Q
  rw [le_div_iff₀ (by positivity),splitProb _ M j, splitProb (fun _ => p) M j]
  have e : (∏ i ∈ Finset.univ.erase j, bitMass (fair p j) M i) =
      ∏ i ∈ Finset.univ.erase j, bitMass (fun _ => p) M i := by
    apply Finset.prod_congr rfl
    intro i hi
    simp [bitMass,fair,(Finset.mem_erase.mp hi).1]
  rw [e,mul_right_comm]
  apply mul_le_mul_of_nonneg_right
  · simp only [bitMass,fair,ite_true]
    split <;> linarith
  · apply Finset.prod_nonneg
    intro i _
    unfold bitMass
    split <;> linarith

theorem averageBound (p : ℝ) (hp : 0 < p) (hu : p ≤ 1/2) (M : Mask) :
    J p M ≤ Q p M/(2*p) := by
  have e (c : ℝ) : avg (fun _ _ => c) = c := by
    norm_num [avg,Fin.sum_univ_succ]
    ring
  conv_rhs => rw [← e (Q p M/(2*p))]
  unfold J avg
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  split
  · exact fairBound p hp hu M j
  · exact le_rfl

theorem positive (p g m u : ℝ) (hp : 0 < p) (hu : p ≤ 1/2)
    (hg : 0 ≤ g) (hm : 0 ≤ m) (h : 6*g + m/(2*p) ≤ u) (M : Mask) :
    0 ≤ allocation p g m u M := by
  have q (N : Mask) : 0 ≤ Q p N :=
    nonneg _ (fun _ => ⟨hp.le,by linarith⟩) N
  have a := mul_le_mul_of_nonneg_left (averageBound p hp hu M) hm
  have b := mul_le_mul_of_nonneg_right h (q M)
  have c := mul_nonneg hg (Finset.sum_nonneg (s := Finset.univ)
    (fun i _ => q (flip M i)))
  unfold allocation
  rw [Finset.sum_sub_distrib,Finset.sum_const]
  simp only [Finset.card_univ,Slot,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  rw [show m * (Q p M / (2*p)) = m/(2*p)*Q p M by ring] at a
  linarith only [a,b,c]

theorem book (p g v u : ℝ) (hp : 0 < p) (hu : p ≤ 1/2) (hg : 0 ≤ g)
    (h : 6*g + 15*g*v^2/(p*Real.sqrt p*Real.sqrt (1-p)) ≤ u) :
    ∀ M : Mask, 0 ≤ allocation p g (30*g*v^2/Real.sqrt (p*(1-p))) u M := by
  have t : 0 < 1-p := by linarith
  apply positive p g _ u hp hu hg (by positivity)
  rw [Real.sqrt_mul hp.le]
  convert h using 1
  field_simp
  ring

#print axioms book
#print axioms splitProb
#print axioms positive
#print axioms averageBound
#print axioms fairBound
end
end NativeSlotAllocation
