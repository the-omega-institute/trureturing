import NativeCertifiedRotor

namespace NativeRotorInverse
open NativeWords NativeWords.PlaneFiber NativeDrive Real
noncomputable section

def undoAdapt (r : ℝ) := r + √(1+r^2) - 1

def decode (e : ℝ) :=
  let a := √(16-e)/4
  undoAdapt (√(a/(1-a)))

theorem undo_adapted (x : ℚ) (hx : 0 ≤ x) :
    undoAdapt (adapted x) = (x : ℝ) := by
  have h : (0:ℝ) ≤ x := by exact_mod_cast hx
  have he : (adapted x : ℝ) = (x:ℝ)*(2+x)/(2+2*x) := by
    unfold adapted
    push_cast
    rfl
  have hu : (adapted x : ℝ) ≤ x := by exact_mod_cast (adapted_bounds x hx).2
  have hp : 0 ≤ 1+(x:ℝ)-adapted x := by linarith
  have hs : 1+(adapted x : ℝ)^2 = (1+(x:ℝ)-adapted x)^2 := by
    rw [he]
    field_simp
    ring
  unfold undoAdapt
  rw [hs,Real.sqrt_sq hp]
  ring

theorem decode_deficit (r e : ℝ) (hr : 0 ≤ r)
    (h : 16-e = 16*r^4/(1+r^2)^2) : decode e = undoAdapt r := by
  have he : √(16-e)/4 = r^2/(1+r^2) := by
    rw [h,show 16*r^4/(1+r^2)^2 = (4*r^2/(1+r^2))^2 by rw [div_pow]; ring,
      Real.sqrt_sq (by positivity)]
    ring
  unfold decode
  rw [he]
  dsimp only
  rw [show r^2/(1+r^2)/(1-r^2/(1+r^2)) = r^2 by
    rw [show 1-r^2/(1+r^2) = 1/(1+r^2) by field_simp; ring]
    field_simp,Real.sqrt_sq hr]

theorem recover {S : Finset ℕ} {n p : ℕ} {b : Bool} {q : Quaternion ℚ}
    (h : rotorAt S n p b q) (k : ℕ → ℤ) :
    decode (cliffEnergy (embedQ q)) = residual S k n := by
  have hx : 0 ≤ residueQ S n := abs_nonneg _
  have hr : 0 ≤ adapted (residueQ S n) :=
    (div_nonneg hx (by norm_num : (0:ℚ) ≤ 2)).trans (adapted_bounds _ hx).1
  rw [decode_deficit _ _ (by exact_mod_cast hr : (0:ℝ) ≤ adapted (residueQ S n))
    (rotor_deficit h),undo_adapted _ hx,residue_exact S k n]

#print axioms undo_adapted
#print axioms decode_deficit
#print axioms recover
end
end NativeRotorInverse
