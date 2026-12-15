import NativeGateNoise

namespace NativeWords.Hex
open Filter Real

def basis (d : Fin 3) : Quaternion ℚ :=
  if d = 0 then ⟨0,1,0,0⟩ else if d = 1 then ⟨0,0,1,0⟩ else ⟨0,0,0,1⟩

def hopfQ (q v : Quaternion ℚ) := q * v * star q

def dotV (x y : Quaternion ℚ) := x.imI*y.imI + x.imJ*y.imJ + x.imK*y.imK

def response (q v : Quaternion ℚ) := dotV (hopfQ q v) v

theorem fiber (q v z : Quaternion ℚ) (hz : z * star z = 1) (hc : z*v = v*z) :
    hopfQ (q*z) v = hopfQ q v := by
  unfold hopfQ
  rw [star_mul, mul_assoc q z v, hc, ← mul_assoc q v z, mul_assoc, ← mul_assoc z, hz, one_mul]

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem ht : ∀ g : Fin 64, ∀ d : Fin 3,
    (response (atPole g) (basis d))^2 = if folded g = (4,0) then 1 else 0 := by
  decide +kernel

-- Both rotations fix the line through (1,1,1), even though their folded angles differ.
def diagonal : Quaternion ℚ := ⟨0,1,1,1⟩

theorem oblique_collision :
    hopfQ (atPole 0) diagonal = diagonal ∧ hopfQ (atPole 7) diagonal = diagonal ∧
      folded 0 ≠ folded 7 := by
  constructor
  · ext <;> decide +kernel
  constructor
  · ext <;> decide +kernel
  · decide +kernel

noncomputable section

def hopfAngle (q v : Quaternion ℚ) : ℝ := (1 - (response q v : ℝ)^2) * (π/4)

theorem angle_eq (g : Fin 64) (d : Fin 3) :
    hopfAngle (atPole g) (basis d) = angle g := by
  unfold hopfAngle angle
  rw [← Rat.cast_pow, ht g d]
  rcases directions g with hg|hg
  · simp [hg]
  · rw [hg]
    norm_num [Real.arctan_one]

theorem hopf_noise_iff_rh (S : Finset ℕ) (D : ℕ → Fin 64 → Fin 3) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∃ x : ℝ, ∀ g : Fin 64,
      |phaseBudget (1/(n:ℝ)) |transverse S 0 n|
        (hopfAngle (atPole g) (basis (D n g))) - x| ≤ C * windowRate n ^ 3)
      ↔ RiemannHypothesis := by
  simp only [angle_eq]
  exact gates_iff_rh S

theorem axis_class (x y z : ℚ) (hu : x^2+y^2+z^2 = 1) :
    (∀ g : Fin 64, (response (atPole g) ⟨0,x,y,z⟩)^2 =
      if folded g = (4,0) then 1 else 0) ↔
    ∃ d : Fin 3, (⟨0,x,y,z⟩ : Quaternion ℚ) = basis d ∨
      (⟨0,x,y,z⟩ : Quaternion ℚ) = -basis d := by
  constructor
  · intro h
    have hx := h 5
    have hy := h 6
    rw [show atPole 5 = basis 0 by ext <;> decide +kernel,
      ite_eq_left (by decide +kernel)] at hx
    rw [show atPole 6 = basis 1 by ext <;> decide +kernel,
      ite_eq_left (by decide +kernel)] at hy
    simp [response,hopfQ,dotV,basis] at hx hy
    have split (u : ℚ) (h : u^2 = 1) : u = 1 ∨ u = -1 := by
      exact sq_eq_one_iff.mp h
    rcases hx with h₁|h₁
    · have ey : y = 0 := by nlinarith
      have ez : z = 0 := by nlinarith
      subst y z
      refine ⟨0,?_⟩
      rcases split x (by nlinarith) with e|e <;> simp [basis,e]
    have ex : x = 0 := by nlinarith
    subst x
    rcases hy with h₂|h₂
    · have ez : z = 0 := by nlinarith
      subst z
      refine ⟨1,?_⟩
      rcases split y (by nlinarith) with e|e <;> simp [basis,e]
    have ey : y = 0 := by nlinarith
    subst y
    refine ⟨2,?_⟩
    rcases split z (by nlinarith) with e|e <;> simp [basis,e]
  · rintro ⟨d,h|h⟩ g
    · rw [h,ht]
    · rw [h,← ht g d]
      unfold response hopfQ
      rw [mul_neg, neg_mul]
      generalize atPole g * basis d * star (atPole g) = p
      simp [dotV]

#print axioms axis_class

#print axioms fiber
#print axioms oblique_collision
#print axioms hopf_noise_iff_rh
end
end NativeWords.Hex
