import NativeSlotComplement
namespace NativeSlotSwap
open Real NativeSlotComplement NativeSlotReserve
noncomputable section
abbrev Mask := Finset (Fin 6)

def sign (M H : Mask) := (-1:ℝ)^(M ∩ H).card

theorem parity (M H : Mask) :
    (-1:ℝ)^H.card * sign Mᶜ H = sign M H := by
  have e : M ∩ H ∪ Mᶜ ∩ H = H := by ext; simp; tauto
  have d : Disjoint (M ∩ H) (Mᶜ ∩ H) := by
    apply Finset.disjoint_left.mpr
    simp; tauto
  have c := Finset.card_union_of_disjoint d
  rw [e] at c
  unfold sign
  rw [c,pow_add,mul_assoc,← pow_add,← two_mul,pow_mul]
  norm_num

theorem sixth : factor 6 true = 1 ∧ factor 6 false = 1/5 := by
  norm_num [factor,show (6:ℝ)*π/6 = π by ring]

theorem repair (p r : ℝ) (M : Mask) :
    r * mass p M.card + deficit p M.card r * factor 6 true =
      max 0 (r * mass p M.card) := by
  rw [sixth.1,mul_one]
  unfold deficit
  rcases le_total 0 (r*mass p M.card) with h|h
  · rw [max_eq_left (neg_nonpos.mpr h),max_eq_right h,add_zero]
  · rw [max_eq_right (neg_nonneg.mpr h),max_eq_left h,add_neg_cancel]

def diff (A B : Mask) := (A \ B) ∪ (B \ A)

theorem history (A B M : Mask) :
    cos (((A.card:ℝ)-B.card)*π) * sign Mᶜ (diff A B) = sign M (diff A B) := by
  have h : (diff A B).card = (A \ B).card + (B \ A).card := by
    apply Finset.card_union_of_disjoint
    apply Finset.disjoint_left.mpr
    simp; tauto
  have e : ((A.card:ℝ)-B.card)*π =
      ((diff A B).card:ℝ)*π - ((B \ A).card:ℝ)*(2*π) := by
    have u := Finset.card_sdiff_add_card_inter A B
    have v := Finset.card_sdiff_add_card_inter B A
    rw [Finset.inter_comm B A] at v
    have r : A.card + 2*(B \ A).card = (diff A B).card + B.card := by omega
    have t : (A.card:ℝ)+2*(B \ A).card = (diff A B).card + (B.card:ℝ) := by exact_mod_cast r
    linear_combination π*t
  rw [e,Real.cos_sub_nat_mul_two_pi,Real.cos_nat_mul_pi,parity]

def large : Finset Mask := Finset.univ.filter fun M => 4 ≤ M.card

theorem count : large.card = 22 := by decide

theorem simultaneous (A B : Mask) (p : ℝ) (r : Mask → ℝ) :
    (∑ M ∈ large, (r M * mass p M.card * sign M (diff A B) +
      deficit p M.card (r M) * factor 6 true *
      (cos (((A.card:ℝ)-B.card)*π) * sign Mᶜ (diff A B)))) =
    ∑ M ∈ large, max 0 (r M * mass p M.card) * sign M (diff A B) := by
  apply Finset.sum_congr rfl
  intro M _
  rw [history,← add_mul,repair]

#print axioms simultaneous
#print axioms count
#print axioms history
#print axioms parity
#print axioms sixth
#print axioms repair
end
end NativeSlotSwap
