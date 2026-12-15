import NativeGateFinite
namespace NativeGateSign
open NativeGateWord NativeGateLevels NativeGateDelay NativeHopfCycle NativeHopfRigidity
open NativeHopfHex (spin sgn)
local notation "Q" => Quaternion ℝ
noncomputable section

theorem flip (x : Q) : run [0,15,0,15] x = -x := by
  let a := spin 1 * spin 0
  have aa : a*a = -1 := by ext <;> norm_num [a,spin,sgn]
  have r : right 0 * right 15 = 1 := by ext <;> norm_num [right,spin,sgn]
  have f (y : Q) : step 15 (step 0 y) = a*y := by
    change spin 1 * (spin 0*y*right 0) * right 15 = spin 1 * spin 0 * y
    simp only [mul_assoc,r,mul_one]
  simp only [run,f,← mul_assoc,aa,neg_mul,one_mul]

theorem negRun (u : Word) (x : Q) : run u (-x) = -run u x := by
  induction u generalizing x with
  | nil => rfl
  | cons g w ih => simp only [run,step,mul_neg,neg_mul,ih]

def future (v w : Word) := ∀ u : Word, ∀ x : Q,
  H (run u (run v x)) first = H (run u (run w x)) first

theorem invisible (v w : Word) :
    future v w ↔ (full v w ∨ ∀ x, run w x = -run v x) := by
  constructor
  · intro h
    exact (delayed v w 0).mp ⟨h [],h [0] 1⟩
  · rintro (h|h) u x
    · rw [h x]
    · rw [h x,negRun]
      simp [H]

theorem strict : future [] [0,15,0,15] ∧ ¬ full [] [0,15,0,15] := by
  refine ⟨(invisible _ _).mpr (.inr flip),?_⟩
  intro h
  have e := h 1
  rw [flip,run] at e
  have t := congrArg (fun x : Q => x.re) e
  norm_num at t

#print axioms flip
#print axioms invisible
#print axioms strict
end
end NativeGateSign
