import NativeGateDelay
namespace NativeGateFinite
open NativeGateWord NativeGateFull NativeGateLevels NativeGateDelay NativeHopfCycle
open NativeHopfFour NativeHopfRigidity Quaternion
open NativeHopfHex (unit spin)
local notation "Q" => Quaternion ℝ
noncomputable section

def reverseRun : Word → Q → Q
  | [], x => x
  | g::w, x => gate (star (spin (g.val/8))) (star (spin (g.val%8))) (reverseRun w x)

theorem rightInverse (v : Word) (x : Q) : run v (reverseRun v x) = x := by
  induction v with
  | nil => rfl
  | cons g w ih =>
    rw [reverseRun,run]
    change run w (gate (spin (g.val/8)) (spin (g.val%8)) _) = _
    rw [undo (unit _) (unit _),ih]

def test (v w : Word) (x : Q) :=
  H (run w (reverseRun v x)) first = H x first

theorem fourTests (v w : Word) :
    (test v w 1 ∧ test v w I ∧ test v w T ∧ test v w (T*T)) ↔ projected v w := by
  obtain ⟨a,b,ha,hb,f⟩ := normal v
  obtain ⟨c,d,hc,hd,j⟩ := normal w
  have inv (x : Q) : reverseRun v x = gate (star a) (star b) x := by
    have e := rightInverse v x
    rw [f] at e
    conv => rhs; rw [← e]
    rw [NativeHopfFour.compose,star_mul_self,star_mul_self,ha,hb,coe_one]
    simp [gate]
  have t (x : Q) : test v w x ↔ same a b c d (gate (star a) (star b) x) := by
    rw [test,inv,j,same,undo ha hb]
    rfl
  rw [t,t,t,t]
  refine Iff.trans (calibrated ha hb hc hd) ?_
  unfold projected
  simp only [f,j,same,first,NativeHopfStability.axis,I]
  exact forall_congr' fun _ => eq_comm

theorem five (v w : Word) (g : Fin 64) :
    ((test v w 1 ∧ test v w I ∧ test v w T ∧ test v w (T*T)) ∧
      H (step g (run v 1)) first = H (step g (run w 1)) first) ↔
      (full v w ∨ ∀ x, run w x = -run v x) := by
  rw [fourTests,delayed]

#print axioms fourTests
#print axioms five
end
end NativeGateFinite
