/- GID: D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingSingleXorMass
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingSingleXorMass
   mirror-E: none(waiver:kernel-checked-four-label-coupling)
   anchors: []
   utility: none
   digest: The attained maximum mass of one XOR label under two prescribed Pauli marginals. -/

import D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUnequal

set_option autoImplicit false
noncomputable section

namespace D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingSingleXorMass

open Finset
open scoped BigOperators
open D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUnequal

private def xorEquiv (k : Fin 4) : Fin 4 ≃ Fin 4 :=
  Function.Involutive.toPerm (fun i => i ^^^ k) (by
    intro i
    fin_cases i <;> fin_cases k <;> decide)

private theorem shift_columns {p r : Fin 4 → ℝ} {m : JointTable}
    (h : HasMarginals p r m) (k : Fin 4) :
    HasMarginals p (fun j => r (j ^^^ k)) (fun i j => m i (j ^^^ k)) := by
  refine ⟨fun i j => h.1 i (j ^^^ k), ?_, fun j => h.2.2 (j ^^^ k)⟩
  intro i
  calc
    (∑ j, m i (j ^^^ k)) = ∑ j, m i j := (xorEquiv k).sum_comp (m i)
    _ = p i := h.2.1 i

private theorem diagonal_upper (p r : Fin 4 → ℝ) (m : JointTable) (hm : HasMarginals p r m) :
    (∑ i, m i i) ≤ ∑ i, min (p i) (r i) := by
  apply Finset.sum_le_sum
  intro i _
  apply le_min
  · rw [← hm.2.1 i]
    exact Finset.single_le_sum (fun j _ => hm.1 i j) (Finset.mem_univ i)
  · rw [← hm.2.2 i]
    exact Finset.single_le_sum (fun j _ => hm.1 j i) (Finset.mem_univ i)

private theorem diagonal_attains (p r : Fin 4 → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hr : ∀ i, 0 ≤ r i) (hmass : (∑ i, p i) = ∑ i, r i) :
    ∃ m, HasMarginals p r m ∧ ∑ i, m i i = ∑ i, min (p i) (r i) := by
  let matched : Fin 4 → ℝ := fun i => min (p i) (r i)
  let left : Fin 4 → ℝ := fun i => p i - matched i
  let right : Fin 4 → ℝ := fun i => r i - matched i
  let rem := ∑ i, left i
  have hmatched (i : Fin 4) : 0 ≤ matched i := le_min (hp i) (hr i)
  have hleft (i : Fin 4) : 0 ≤ left i := sub_nonneg.mpr (min_le_left _ _)
  have hright (i : Fin 4) : 0 ≤ right i := sub_nonneg.mpr (min_le_right _ _)
  have hrem : 0 ≤ rem := Finset.sum_nonneg fun i _ => hleft i
  have hrSum : (∑ i, right i) = rem := by
    simp only [right, left, rem, Finset.sum_sub_distrib, hmass]
  have hdisjoint (i : Fin 4) : left i * right i = 0 := by
    rcases le_total (p i) (r i) with h | h
    · simp [left, matched, min_eq_left h]
    · simp [right, matched, min_eq_right h]
  let m : JointTable := fun i j =>
    (if j = i then matched i else 0) + left i * right j / rem
  refine ⟨m, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i j
    exact add_nonneg (by split_ifs <;> simp [hmatched]) (div_nonneg
      (mul_nonneg (hleft i) (hright j)) hrem)
  · intro i
    change (∑ j, ((if j = i then matched i else 0) + left i * right j / rem)) = p i
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, hrSum]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    by_cases h : rem = 0
    · have hi : left i ≤ rem := Finset.single_le_sum (fun j _ => hleft j) (Finset.mem_univ i)
      have hz : left i = 0 := le_antisymm (hi.trans_eq h) (hleft i)
      dsimp [left] at hz
      simp only [h, div_zero, add_zero]
      linarith
    · rw [mul_div_cancel_right₀ _ h]
      dsimp [left]
      ring
  · intro j
    change (∑ i, ((if j = i then matched i else 0) + left i * right j / rem)) = r j
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul]
    change (∑ i, if j = i then matched i else 0) + rem * right j / rem = r j
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    by_cases h : rem = 0
    · have hj : right j ≤ ∑ i, right i :=
        Finset.single_le_sum (fun i _ => hright i) (Finset.mem_univ j)
      rw [hrSum, h] at hj
      have hz : right j = 0 := le_antisymm hj (hright j)
      dsimp [right] at hz
      simp only [h, div_zero, add_zero]
      linarith
    · rw [mul_comm rem, mul_div_cancel_right₀ _ h]
      dsimp [right]
      ring
  · apply Finset.sum_congr rfl
    intro i _
    simp [m, hdisjoint, matched]

/-- For two nonnegative marginals of equal total mass, the maximum mass of
one XOR label is the sum of the matched row and column minima. -/
theorem sharp_single_xor_mass (t : Fin 4) (laws : (Fin 4 → ℝ) × (Fin 4 → ℝ))
    (hp : ∀ i, 0 ≤ laws.1 i) (hr : ∀ i, 0 ≤ laws.2 i)
    (hmass : (∑ i, laws.1 i) = ∑ i, laws.2 i) :
    let cap := ∑ i, min (laws.1 i) (laws.2 (i ^^^ t))
    IsGreatest {z | ∃ m, HasMarginals laws.1 laws.2 m ∧ xorWeight m t = z} cap := by
  rcases laws with ⟨p, r⟩
  dsimp only at hp hr hmass ⊢
  let shifted := fun i => r (i ^^^ t)
  have hshiftTotal : (∑ i, shifted i) = ∑ i, r i := (xorEquiv t).sum_comp r
  obtain ⟨m, hm, htrace⟩ := diagonal_attains p shifted hp (fun i => hr (i ^^^ t))
    (hmass.trans hshiftTotal.symm)
  have hcancel (i : Fin 4) : (i ^^^ t) ^^^ t = i := (xorEquiv t).symm_apply_apply i
  refine ⟨⟨fun i j => m i (j ^^^ t), ?_, ?_⟩, ?_⟩
  · simpa only [shifted, hcancel] using shift_columns hm t
  · simpa only [xorWeight, hcancel, shifted] using htrace
  · rintro z ⟨table, htable, rfl⟩
    exact diagonal_upper p shifted _ (shift_columns htable t)

end D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingSingleXorMass
