import NativeSlotDecoder
namespace NativeSlotDirect
open NativeSlotDecoder NativeSlotEighteen NativeSlotScalarCode
open NativeSlotRobustHit NativeSlotIsolatedHit
noncomputable section

def extend (x : Vec) (t : ℝ) :=
  if t = -1 then x 0 + (x 0+x 17)/17
  else if t = 18 then x 17 + (x 0+x 17)/17
  else x ⟨⌊t⌋₊ % 18, Nat.mod_lt _ (by decide)⟩

theorem sample (x : Vec) (i : Fin 18) : extend x i.val = x i := by
  have a : (i.val:ℝ) ≠ -1 := by linarith [Nat.cast_nonneg (α := ℝ) i.val]
  have b : (i.val:ℝ) < 18 := by exact_mod_cast i.isLt
  simp [extend,a,b.ne,Nat.mod_eq_of_lt i.isLt]

theorem pad (x : Vec) : padded (extend x) := by
  norm_num [padded,extend]

def decode (B : ℝ) (x : Vec) (k : Fin 18) :=
  floorSignal B / 18 < |delta (extend x) k|

theorem correct (B e : ℝ) (p : 72*e < floorSignal B)
    (y h : ℝ) (v : Valid B y h) (x : Vec) (b : ‖x-readings y h‖ ≤ e)
    (k : Fin 18) : decode B x k ↔ Hit y h k := by
  apply (robust (extend x) y h B e (pad x) _ v.2.1.le v.2.2 p k).symm
  intro i
  rw [sample]
  simpa only [Pi.sub_apply,Real.norm_eq_abs,readings] using
    (norm_le_pi_norm (x-readings y h) i).trans b

theorem possible (B e : ℝ) (p : 72*e < floorSignal B) : Reliable B e :=
  ⟨decode B,correct B e p⟩

theorem separated (B y h z g : ℝ) (a : Valid B y h) (b : Valid B z g)
    (k : Fin 18) (ne : ¬(Hit y h k ↔ Hit z g k)) :
    floorSignal B / 36 ≤ ‖readings y h-readings z g‖ := by
  by_contra! lt
  let e := ‖readings y h-readings z g‖ / 2
  have p : 72*e < floorSignal B := by unfold e; linarith
  have l := (criterion B e).mp (possible B e p) y h z g a b k ne
  unfold e at l
  linarith

#print axioms correct
#print axioms separated
end
end NativeSlotDirect
