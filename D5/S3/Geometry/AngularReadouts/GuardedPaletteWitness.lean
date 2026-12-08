/- GID: D5/S3/Geometry/AngularReadouts/GuardedPaletteWitness
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/GuardedPaletteWitness
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A partial relabeling of the visible slots preserves the Boolean-sum witness and its size and degree bounds for every guarded window list. -/
import D5.S3.Geometry.AngularReadouts.FreeSlotBooleanWitness
import D5.S3.Geometry.AngularReadouts.SlotCircuitVNP

namespace D5.S3.Geometry.AngularReadouts.GuardedPaletteWitness
open FreeSlotBooleanWitness FreeSlotPolynomial MvPolynomial IntervalTape
set_option autoImplicit false
variable {S : Type} {n : ℕ}

noncomputable def select (slots : Name → Option S) (p : Fin n × Name) : MvPolynomial (Fin n × S) ℚ :=
  (slots p.2).elim 0 (fun s => X (p.1,s))

abbrev Vars (n : ℕ) (S : Type) := (Fin n × S) ⊕ Fin (Fintype.card (Bits n))

private noncomputable def leaf (slots : Name → Option S) : (Fin n × Name) ⊕ Bits n → MvPolynomial (Vars n S) ℚ :=
  Sum.elim (fun p => (slots p.2).elim 0 (fun s => X (.inl (p.1,s))))
    (fun j => X (.inr (Fintype.equivFin (Bits n) j)))

noncomputable def witness (slots : Name → Option S) (n : ℕ) (ws : List Window) :=
  (verifier n ws).eval C (leaf slots)

theorem sum_fin (slots : Name → Option S) (m : ℕ) (ws : List Window) :
    aeval (select slots) (unrestricted (3*m) (SlotVisibleFrame.compile m ws)) =
      ∑ e : Fin (Fintype.card (Bits (3*m))) → Bool,
        aeval (Sum.elim X (fun i => if e i then 1 else 0)) (witness slots (3*m) (SlotVisibleFrame.compile m ws)) := by
  rw [boolean_sum,map_sum]
  let q := Fintype.equivFin (Bits (3*m))
  apply Fintype.sum_equiv (q.arrowCongr (Equiv.refl Bool))
  intro b
  rw [witness,SlotCircuitVNP.formula_map,SlotCircuitVNP.formula_map]
  apply congrArg ((verifier _ _).eval C)
  funext u
  rcases u with p|j
  · cases h : slots p.2 <;> simp [inputs,select,leaf,h]
  · simp only [Function.comp_apply,inputs,leaf,Sum.elim_inr,aeval_X]
    change aeval (R:=ℚ) (select slots (n:=3*m)) (if b j then 1 else 0)=(if b (q.symm (q j)) then 1 else 0)
    rw [q.symm_apply_apply]; split <;> simp

theorem size (slots : Name → Option S) (n : ℕ) (ws : List Window) :
    Nc.CSize (witness slots n ws) (4*(17466*n+1021*ws.length+63)+1) (13*n+8*ws.length+4) := by
  have leaves (u) : Nc.CSize (leaf (n:=n) slots u) 1 1 := by
    rcases u with p|j
    · cases h : slots p.2 with
      | none =>
        simp only [leaf,Sum.elim_inl,h,Option.elim_none]
        simpa only [map_zero] using (Nc.CSize.const (X:=Vars n S) (0:ℚ)).mono le_rfl (by decide : 0≤1)
      | some s =>
        simp only [leaf,Sum.elim_inl,h,Option.elim_some]
        exact Nc.CSize.var _
    · exact Nc.CSize.var _
  have sz := SlotCircuitVNP.formula_leaf_size (verifier n ws) _ leaves
  have cost := FreeSlotBooleanWitness.cost n ws
  exact sz.mono (by omega) cost.2

/-- A common power bound for the explicit cubic resource estimates of the rook families. -/
theorem cubic_bound (k : ℕ) : 10^9*(k+1)^3 ≤ k^(10^10)+10^10 := by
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

end D5.S3.Geometry.AngularReadouts.GuardedPaletteWitness
