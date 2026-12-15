import NativeHopfNoise

namespace NativeWords.Hex
open Filter Real
open scoped Matrix
noncomputable section

abbrev Frame := Matrix (Fin 3) (Fin 3) ℝ

def rayMatrix (g : Fin 64) : Frame := fun i j =>
  (dotV (hopfQ (atPole g) (basis j)) (basis i) : ℝ)

def frameAngle (g : Fin 64) (U : Frame) : ℝ :=
  if (Uᵀ * rayMatrix g * U).trace = 0 then π/4 else 0

theorem frame_trace (M U : Frame) (hu : U * Uᵀ = 1) :
    (Uᵀ * M * U).trace = M.trace := by
  rw [Matrix.trace_mul_cycle, hu, one_mul]

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem zero_class : ∀ g : Fin 64,
    (response (atPole g) (basis 0) + response (atPole g) (basis 1) +
      response (atPole g) (basis 2) = 0 ↔ folded g = (2,2)) := by
  decide +kernel

theorem frame_angle (g : Fin 64) (U : Frame) (hu : U * Uᵀ = 1) :
    frameAngle g U = angle g := by
  have he : (rayMatrix g).trace =
      ((response (atPole g) (basis 0) + response (atPole g) (basis 1) +
      response (atPole g) (basis 2) : ℚ) : ℝ) := by
    simp [Matrix.trace, Fin.sum_univ_three, rayMatrix, response]
  unfold frameAngle angle
  simp only [frame_trace _ _ hu, he, Rat.cast_eq_zero, zero_class]
  rcases directions g with h|h
  · simp [h]
  · rw [h]
    norm_num [Real.arctan_one]

theorem frame_iff_rh (S : Finset ℕ) (U : ℕ → Fin 64 → Frame)
    (hu : ∀ n g, U n g * (U n g)ᵀ = 1) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∃ x : ℝ, ∀ g : Fin 64,
      |phaseBudget (1/(n:ℝ)) |transverse S 0 n|
        (frameAngle g (U n g)) - x| ≤ C * windowRate n ^ 3)
      ↔ RiemannHypothesis := by
  simp only [frame_angle _ _ (hu _ _)]
  exact gates_iff_rh S

theorem trace_values : ∀ g : Fin 64,
    let v := response (atPole g) (basis 0) + response (atPole g) (basis 1) +
      response (atPole g) (basis 2)
    v = -1 ∨ v = 0 ∨ v = 3 := by decide +kernel

def measured (y : ℝ) := if |y| < 1/2 then π/4 else 0

theorem stable (g : Fin 64) (U : Frame) (hu : U * Uᵀ = 1) (y : ℝ)
    (hy : |y - (Uᵀ * rayMatrix g * U).trace| < 1/2) :
    measured y = angle g := by
  rw [← frame_angle g U hu]
  unfold frameAngle measured
  rw [frame_trace _ _ hu] at hy ⊢
  have h : (rayMatrix g).trace = -1 ∨ (rayMatrix g).trace = 0 ∨ (rayMatrix g).trace = 3 := by
    have he : (rayMatrix g).trace =
        ((response (atPole g) (basis 0) + response (atPole g) (basis 1) +
        response (atPole g) (basis 2) : ℚ) : ℝ) := by
      simp [Matrix.trace, Fin.sum_univ_three, rayMatrix, response]
    rw [he]
    rcases trace_values g with e|e|e <;> rw [e] <;> norm_num
  rcases h with e|e|e
  · have hn : ¬ |y| < 1/2 := fun h => by linarith [(abs_lt.mp hy).2,(abs_lt.mp h).1]
    norm_num [e,hn]
  · rw [e,sub_zero] at hy
    rw [ite_eq_left hy, ite_eq_left e]
  · have hn : ¬ |y| < 1/2 := fun h => by linarith [(abs_lt.mp hy).1,(abs_lt.mp h).2]
    norm_num [e,hn]

theorem sharp_boundary :
    ¬ ∃ f : ℝ → ℝ, ∀ (g : Fin 64) (y : ℝ),
      |y - (rayMatrix g).trace| ≤ 1/2 → f y = angle g := by
  rintro ⟨f,h⟩
  have tr (g : Fin 64) : (rayMatrix g).trace =
      ((response (atPole g) (basis 0) + response (atPole g) (basis 1) +
      response (atPole g) (basis 2) : ℚ) : ℝ) := by
    simp [Matrix.trace, Fin.sum_univ_three, rayMatrix, response]
  have a := h 1 (-1/2) (by
    rw [tr, show response (atPole 1) (basis 0) + response (atPole 1) (basis 1) +
      response (atPole 1) (basis 2) = 0 by decide +kernel]
    norm_num)
  have b := h 3 (-1/2) (by
    rw [tr, show response (atPole 3) (basis 0) + response (atPole 3) (basis 1) +
      response (atPole 3) (basis 2) = -1 by decide +kernel]
    norm_num)
  have he := a.symm.trans b
  unfold angle at he
  rw [show folded 1 = (2,2) by decide +kernel, show folded 3 = (4,0) by decide +kernel] at he
  norm_num [Real.arctan_one] at he

#print axioms sharp_boundary
#print axioms stable
#print axioms frame_trace
#print axioms frame_angle
#print axioms frame_iff_rh
end
end NativeWords.Hex
