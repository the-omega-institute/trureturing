import NativeGateFull
namespace NativeGateLevels
open NativeGateWord NativeGateClasses NativeGateFull NativeHopfCycle NativeHopfRigidity
open NativeHopfStability NativeHopfFour Quaternion
open NativeHopfHex (spin sgn)
local notation "Q" => Quaternion ℝ
noncomputable section

def full (v w : Word) := ∀ x : Q, run v x = run w x
def projected (v w : Word) := ∀ x : Q, H (run v x) first = H (run w x) first

theorem forget (v w : Word) : (full v w → projected v w) ∧
    (projected v w → count v % 3 = count w % 3) := by
  constructor
  · intro h x
    rw [h x]
  · intro h
    apply (classify v w).mp
    intro p q _ _
    unfold readout loss
    rw [h p,h q]

theorem phaseLost : projected [0] [5] ∧ ¬ full [0] [5] := by
  have t : H (right 0) first = H (right 5) first := by
    ext <;> norm_num [right,H,spin,sgn,first,axis]
  constructor
  · intro x
    simp only [run,step]
    rw [comp,comp (spin _ * x) (right 5),t]
    rfl
  · intro h
    have e := congrArg (fun x : Q => x.re) (h 1)
    norm_num [run,step,right,spin,sgn] at e

theorem directionLost : count [0] % 3 = count [8] % 3 ∧ ¬ projected [0] [8] := by
  constructor
  · exact (classify _ _).mp NativeGateFull.strict.1
  · intro h
    have e := congrArg (fun x : Q => x.imI) (h 1)
    norm_num [run,step,right,spin,sgn,H,first,axis] at e

#print axioms forget
#print axioms phaseLost
#print axioms directionLost
end
end NativeGateLevels
