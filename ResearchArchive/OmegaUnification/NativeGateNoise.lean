import NativeNoiseRH

namespace NativeWords.Hex
open Filter Real

-- Four times the coordinates of u_a * conjugate(u_b) at the unit pole.
def sign (a d : ℕ) : ℤ := if a / d % 2 = 0 then 1 else -1

def pole (g : Fin 64) : ℤ × ℤ × ℤ × ℤ :=
  let a := g.val / 8
  let b := g.val % 8
  let x := sign a 4
  let y := sign a 2
  let z := sign a 1
  let u := sign b 4
  let v := sign b 2
  let w := sign b 1
  (1+x*u+y*v+z*w, x-u-y*w+z*v, y-v-z*u+x*w, z-w-x*v+y*u)

def spin (a : ℕ) : Quaternion ℚ :=
  ⟨1/2, (sign a 4 : ℚ)/2, (sign a 2 : ℚ)/2, (sign a 1 : ℚ)/2⟩

def atPole (g : Fin 64) : Quaternion ℚ :=
  let (a,b,c,d) := pole g
  ⟨(a : ℚ)/4, (b : ℚ)/4, (c : ℚ)/4, (d : ℚ)/4⟩

theorem pole_identity (g : Fin 64) :
    atPole g = spin (g.val / 8) * star (spin (g.val % 8)) := by
  ext <;> simp [atPole,pole,spin] <;> ring

#print axioms pole_identity

def blind (g : Fin 64) : Bool :=
  let (a,b,_,_) := pole g
  a == 0 && b == 0

def folded (g : Fin 64) : ℕ × ℕ :=
  let (a,b,c,d) := pole g
  let (p,q) := if blind g then (c.natAbs,d.natAbs) else (a.natAbs,b.natAbs)
  (max p q,min p q)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem directions : ∀ g, folded g = (4,0) ∨ folded g = (2,2) := by decide +kernel

theorem counts :
    ((List.finRange 64).filter blind).length = 16 ∧
    ((List.finRange 64).filter fun g => folded g == (4,0)).length = 32 ∧
    ((List.finRange 64).filter fun g => folded g == (2,2)).length = 32 := by
  decide +kernel

noncomputable section

def angle (g : Fin 64) : ℝ := arctan ((folded g).2 / ((folded g).1 : ℝ))

theorem gate_pair (t r ε x : ℝ) :
    (∀ g : Fin 64, |phaseBudget t r (angle g) - x| ≤ ε) ↔
    |phaseBudget t r 0 - x| ≤ ε ∧ |phaseBudget t r (π/4) - x| ≤ ε := by
  have axis (g : Fin 64) (h : folded g = (4,0)) : angle g = 0 := by simp [angle,h]
  have diag (g : Fin 64) (h : folded g = (2,2)) : angle g = π/4 := by
    unfold angle
    rw [h]
    norm_num [Real.arctan_one]
  constructor
  · intro h
    exact ⟨by simpa only [axis 0 (by decide +kernel)] using h 0,
      by simpa only [diag 1 (by decide +kernel)] using h 1⟩
  · intro h g
    rcases directions g with hg|hg
    · rw [axis g hg]
      exact h.1
    · rw [diag g hg]
      exact h.2

theorem gates_iff_rh (S : Finset ℕ) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∃ x : ℝ, ∀ g : Fin 64,
      |phaseBudget (1/(n:ℝ)) |transverse S 0 n| (angle g) - x| ≤ C * windowRate n ^ 3)
      ↔ RiemannHypothesis := by
  rw [← two_angle_iff_rh S]
  exact exists_congr fun C => and_congr_right fun _ =>
    eventually_congr (Eventually.of_forall fun n => exists_congr fun x => gate_pair _ _ _ x)

#print axioms counts
#print axioms directions
#print axioms gates_iff_rh
end
end NativeWords.Hex
