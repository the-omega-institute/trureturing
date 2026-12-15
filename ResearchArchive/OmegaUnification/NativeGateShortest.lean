import NativeGateFull
namespace NativeGateShortest
open NativeGateWord NativeGateFull NativeHopfFour NativeHopfRigidity NativeHopfCycle Quaternion
open NativeHopfHex (spin sgn unit)
local notation "Q" => Quaternion ℝ
noncomputable section

theorem witness (x : Q) : run [0,3,5] x = -x := by
  have a : spin 0 * (spin 0 * spin 0) = -1 := by ext <;> norm_num [spin,sgn]
  have b : spin 5 * (spin 3 * spin 0) = 1 := by ext <;> norm_num [spin,sgn]
  have f (g : Fin 64) (y : Q) : step g y = gate (spin (g.val/8)) (spin (g.val%8)) y := rfl
  simp only [run,f,Fin.val_zero,show (3 : Fin 64).val = 3 by decide,
    show (5 : Fin 64).val = 5 by decide,Nat.reduceDiv,Nat.reduceMod]
  rw [NativeHopfFour.compose (spin 0) (spin 0),NativeHopfFour.compose,a,b]
  simp [gate]

theorem need (a b : Q) (ha : normSq a = 1) (hb : normSq b = 1)
    (h : ∀ x, gate a b x = -x) : a = -1 ∨ b = -1 := by
  have t (x : Q) : H 1 x = H a x := by
    rw [← extract a b x hb,h,h]
    simp [H]
  have ai : star I = -I := by ext <;> norm_num [I]
  have ne : I*J ≠ J*I := by
    intro k
    have z := congrArg (fun x : Q => x.imK) k
    norm_num [I,J] at z
  rcases (pair (map_one _) ha ai ne).mp ⟨t I,t J⟩ with u|u
  · right
    have e := congrArg star (h 1)
    simpa [gate,u] using e
  · exact Or.inl u

theorem noTwo (i j : ℕ) : spin i * spin j ≠ -1 := by
  intro h
  have e := congrArg (fun z : Q => z * star (spin j)) h
  rw [mul_assoc,self_mul_star,unit,coe_one,mul_one,neg_one_mul] at e
  have t := congrArg (fun z : Q => z.re) e
  norm_num [spin] at t

theorem shortest (w : Word) (h : ∀ x, run w x = -x) : 3 ≤ w.length := by
  match w with
  | [] =>
    have e := congrArg (fun z : Q => z.re) (h 1)
    norm_num [run] at e
  | [g] =>
    have u := need (spin (g.val/8)) (spin (g.val%8)) (unit _) (unit _) h
    rcases u with k|k <;> have t := congrArg (fun z : Q => z.re) k <;> norm_num [spin] at t
  | [g,d] =>
    have u := need (spin (d.val/8)*spin (g.val/8)) (spin (d.val%8)*spin (g.val%8))
      (by rw [map_mul,unit,unit,mul_one]) (by rw [map_mul,unit,unit,mul_one])
      (fun x => by rw [← NativeHopfFour.compose]; exact h x)
    exact False.elim (u.elim (noTwo _ _) (noTwo _ _))
  | _::_::_::_ => simp

#print axioms witness
#print axioms shortest
end
end NativeGateShortest
