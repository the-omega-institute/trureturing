import NativeFrameNoise

namespace NativeWords.Hex
open Filter Real
open scoped Matrix

def step (g : Fin 64) (q : Quaternion ℚ) :=
  spin (g.val / 8) * q * star (spin (g.val % 8))

def reverseGate (g : Fin 64) : Fin 64 := ⟨63-g.val, by omega⟩

local instance : DecidableEq (Quaternion ℚ) := fun a b =>
  decidable_of_iff (a.re = b.re ∧ a.imI = b.imI ∧ a.imJ = b.imJ ∧ a.imK = b.imK)
    (Quaternion.ext_iff.symm)

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem factors : ∀ g : Fin 64,
    spin (g.val / 8) * spin (g.val / 8) = -spin ((reverseGate g).val / 8) ∧
    star (spin (g.val % 8)) * star (spin (g.val % 8)) =
      -star (spin ((reverseGate g).val % 8)) ∧
    spin (g.val / 8) * spin ((reverseGate g).val / 8) = 1 ∧
    star (spin ((reverseGate g).val % 8)) * star (spin (g.val % 8)) = 1 := by
  decide +kernel

theorem twice (g : Fin 64) (q : Quaternion ℚ) :
    step g (step g q) = step (reverseGate g) q := by
  obtain ⟨ha,hb,_,_⟩ := factors g
  unfold step
  conv_lhs =>
    rw [← mul_assoc, ← mul_assoc, mul_assoc _ (star _) _,ha,hb]
  simp

theorem thrice (g : Fin 64) (q : Quaternion ℚ) :
    step g (step g (step g q)) = q := by
  rw [twice g q]
  obtain ⟨_,_,ha,hb⟩ := factors g
  unfold step
  rw [← mul_assoc, ← mul_assoc, mul_assoc _ (star _) _,ha,hb,one_mul,mul_one]

theorem at_one (g : Fin 64) : step g 1 = atPole g := by
  simp only [step,mul_one,pole_identity]

def sumRay (q : Quaternion ℚ) :=
  response q (basis 0) + response q (basis 1) + response q (basis 2)

theorem same_trace : ∀ g : Fin 64,
    sumRay (atPole (reverseGate g)) = sumRay (atPole g) := by decide +kernel

theorem state_diff : step 1 (step 1 1) ≠ step 1 1 := by decide +kernel

noncomputable section

def matrixOf (q : Quaternion ℚ) : Frame := fun i j =>
  (dotV (hopfQ q (basis j)) (basis i) : ℝ)

theorem trace_eq (q : Quaternion ℚ) :
    (matrixOf q).trace = (sumRay q : ℝ) := by
  simp [Matrix.trace, Fin.sum_univ_three, matrixOf, sumRay, response]

def sample (g : Fin 64) (b : Bool) :=
  if b then step g (step g 1) else step g 1

theorem observation (g : Fin 64) (b : Bool) (U : Frame) (hu : U * Uᵀ = 1) :
    (Uᵀ * matrixOf (sample g b) * U).trace = (rayMatrix g).trace := by
  rw [frame_trace _ _ hu]
  change _ = (matrixOf (atPole g)).trace
  cases b
  · change (matrixOf (step g 1)).trace = _
    rw [at_one]
  · change (matrixOf (step g (step g 1))).trace = _
    rw [twice, at_one, trace_eq, trace_eq, same_trace]

theorem iterated_iff_rh (S : Finset ℕ) (b : ℕ → Fin 64 → Bool)
    (U : ℕ → Fin 64 → Frame) (hu : ∀ n g, U n g * (U n g)ᵀ = 1)
    (y : ℕ → Fin 64 → ℝ)
    (hy : ∀ n g, |y n g - ((U n g)ᵀ * matrixOf (sample g (b n g)) * U n g).trace| < 1/2) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∃ x : ℝ, ∀ g : Fin 64,
      |phaseBudget (1/(n:ℝ)) |transverse S 0 n| (measured (y n g)) - x| ≤
        C * windowRate n ^ 3) ↔ RiemannHypothesis := by
  have h (n : ℕ) (g : Fin 64) : measured (y n g) = angle g := by
    apply stable g (U n g) (hu n g)
    rw [frame_trace _ _ (hu n g), ← observation g (b n g) _ (hu n g)]
    exact hy n g
  simp only [h]
  exact gates_iff_rh S

theorem shifted_pole :
    sumRay (step 1 (atPole 1)) = 0 ∧ sumRay (step 1 (step 1 (atPole 1))) = 3 := by
  rw [← at_one 1, thrice, twice, at_one, same_trace]
  decide +kernel

#print axioms shifted_pole
#print axioms iterated_iff_rh
#print axioms thrice
#print axioms observation
#print axioms state_diff
end
end NativeWords.Hex
