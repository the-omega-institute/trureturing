import NativeHopfBilateral
namespace NativeHopfTrigram
open Quaternion NativeHopfRigidity NativeHopfStability NativeHopfGlobal NativeHopfSign
open NativeHopfBilateral
local notation "Q" => Quaternion ℝ
abbrev Tri := Bool × Bool × Bool
noncomputable section

def sign (b : Bool) : ℝ := if b then 1 else -1
def u (a : Tri) : Q := ⟨1/2,sign a.1/2,sign a.2.1/2,sign a.2.2/2⟩
def read (d : Data) : Tri :=
  let x := d.2.1 + d.2.2.2.1
  let y := d.2.2.1 + d.2.2.2.2
  (decide (0 < x),decide (0 < y),decide (0 < x*y - 2*d.1))

theorem exactTri (a : Tri) : normSq (u a) = 1 ∧ read (five (u a)) = a := by
  rcases a with ⟨i,j,k⟩
  cases i <;> cases j <;> cases k <;>
    norm_num [u,sign,read,five,NativeHopfCofactor.cross,H,axis,normSq_def']

def gate (g : Tri × Tri) := act (u g.1) (u g.2)

theorem distinct : Function.Injective gate := by
  rintro ⟨a,b⟩ ⟨c,d⟩ e
  change act (u a) (u b) = act (u c) (u d) at e
  have g (x : Q) : H (u b) x = H (u d) x := by
    rw [← right _ _ (exactTri a).1,e,right _ _ (exactTri c).1]
  have h : five (u b) = five (u d) := by
    unfold five NativeHopfCofactor.cross
    simp only [g]
  have bd : b = d := by
    simpa only [(exactTri b).2,(exactTri d).2] using congrArg read h
  subst d
  have cancel (m : Tri) : act (u m) (u b) 1 * u b = u m := by
    rw [act,mul_one,mul_assoc,star_mul_self,(exactTri b).1,coe_one,mul_one]
  have t : u a = u c := by rw [← cancel a,e,cancel c]
  exact Prod.ext (by simpa only [(exactTri a).2,(exactTri c).2] using congrArg read (congrArg five t)) rfl

#print axioms exactTri
#print axioms distinct
end
end NativeHopfTrigram
