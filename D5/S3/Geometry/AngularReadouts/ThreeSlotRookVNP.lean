/- GID: D5/S3/Geometry/AngularReadouts/ThreeSlotRookVNP
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ThreeSlotRookVNP
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The same three-slot rook polynomials admitting the ordinary permanent projection have a polynomial-size division-free Boolean-sum witness over the rationals. -/
import D5.S3.Geometry.AngularReadouts.ThreeSlotRookPermanent
import D5.S3.Geometry.AngularReadouts.FreeSlotBooleanWitness
import D5.S3.Geometry.AngularReadouts.SlotCircuitVNP

namespace D5.S3.Geometry.AngularReadouts.ThreeSlotRookVNP
open ThreeSlotRookPermanent FreeSlotBooleanWitness FreeSlotPolynomial MvPolynomial
set_option autoImplicit false

noncomputable def family : Statement.Family ℚ where
  vars k := Fin (frames k) × Fin 3
  poly := ThreeSlotRookPermanent.polynomial

private abbrev Vars (n : ℕ) := (Fin n × Fin 3) ⊕ Fin (Fintype.card (Bits n))
private noncomputable def leaf (n : ℕ) : (Fin n × Name) ⊕ Bits n → MvPolynomial (Vars n) ℚ :=
  Sum.elim (fun p => if ThreeSlotColoring.keep p.2 then X (.inl (p.1,ThreeSlotWeights.slotIndex p.2)) else 0)
    (fun j => X (.inr (Fintype.equivFin (Bits n) j)))

private noncomputable def witness (k : ℕ) := (verifier (frames k) (windows k)).eval C (leaf (frames k))

private theorem sum_fin (k : ℕ) :
    (family.poly k) = ∑ e : Fin (Fintype.card (Bits (frames k))) → Bool,
      aeval (Sum.elim X (fun i => if e i then 1 else 0)) (witness k) := by
  change aeval restrictSlots (unrestricted (frames k) (windows k))=_
  have words : unrestricted (frames k) (windows k)=
      ∑ b : Bits (frames k) → Bool, (verifier _ _).eval C (inputs b) := boolean_sum _ _
  rw [words,map_sum]
  let q := Fintype.equivFin (Bits (frames k))
  apply Fintype.sum_equiv (q.arrowCongr (Equiv.refl Bool))
  intro b
  rw [witness,SlotCircuitVNP.formula_map,SlotCircuitVNP.formula_map]
  apply congrArg ((verifier _ _).eval C)
  funext u
  rcases u with p|j
  · by_cases h : ThreeSlotColoring.keep p.2=true <;> simp [inputs,restrictSlots,leaf,h]
  · simp only [Function.comp_apply,inputs,leaf,Sum.elim_inr,aeval_X]
    change aeval (R:=ℚ) (restrictSlots (m:=frames k)) (if b j then 1 else 0)=(if b (q.symm (q j)) then 1 else 0)
    rw [q.symm_apply_apply]; split <;> simp

theorem witness_size (k : ℕ) :
    Nc.CSize (witness k) (4*(17466*frames k+1021*(windows k).length+63)+1)
      (13*frames k+8*(windows k).length+4) := by
  have leaves (u) : Nc.CSize (leaf (frames k) u) 1 1 := by
    rcases u with p|j
    · unfold leaf; simp only [Sum.elim_inl]; split
      · exact Nc.CSize.var _
      · simpa only [map_zero] using (Nc.CSize.const (X:=Vars (frames k)) (0:ℚ)).mono le_rfl (by decide : 0≤1)
    · exact Nc.CSize.var _
  have sz := SlotCircuitVNP.formula_leaf_size (verifier (frames k) (windows k)) _ leaves
  have cost := FreeSlotBooleanWitness.cost (frames k) (windows k)
  exact sz.mono (by omega) cost.2

private theorem poly_bound (k : ℕ) : 80000*(frames k+1) ≤ k^(10^10)+10^10 := by
  have f := (resources k).1
  have small : 80000*(frames k+1) ≤ 10^9*(k+1)^3 := by
    calc
      _ ≤ 80000*(288*(4+8*(k*k)+7*k+2*k^3)+1) := by omega
      _ ≤ _ := by ring_nf; omega
  apply small.trans
  by_cases h : k≤1
  · have hh := Nat.pow_le_pow_left (show k+1≤2 by omega) 3
    omega
  · have cube := Nat.pow_le_pow_left (show k+1≤2*k by omega) 3
    have extra := Nat.pow_le_pow_left (show 2≤k by omega) 34
    have num : 10^9*2^3≤k^34 := by omega
    calc
      _ ≤ 10^9*(2*k)^3 := Nat.mul_le_mul_left _ cube
      _ = (10^9*2^3)*k^3 := by ring
      _ ≤ k^34*k^3 := Nat.mul_le_mul_right _ num
      _ ≤ _ := by
        rw [← pow_add]
        exact (Nat.pow_le_pow_right (show 0<k by omega) (by decide : 34+3≤10^10)).trans (Nat.le_add_right ..)

theorem member : family ∈ Statement.VNP ℚ := by
  refine ⟨fun k => Fintype.card (Bits (frames k)),witness,⟨10^10,?_⟩,sum_fin⟩
  intro k
  have h := witness_size k
  rw [(resources k).2] at h
  have lim := poly_bound k
  have bounds (n K : ℕ) (le : 80000*(n+1) ≤ K) :
      13*n+8*(n+1)+4 ≤ K ∧ 4*(17466*n+1021*(n+1)+63)+1 ≤ K ∧ n*3+(n+1)*4 ≤ K := by omega
  obtain ⟨deg,size,varBound⟩ := bounds _ _ lim
  refine ⟨?_,h.2.trans deg,h.1.mono size⟩
  change Fintype.card (Vars (frames k)) ≤ _
  simp only [Vars,Bits,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  exact varBound

end D5.S3.Geometry.AngularReadouts.ThreeSlotRookVNP
