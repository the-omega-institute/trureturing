import NativeSlotClock
namespace NativeSlotVertical
open Real NativeSlotClock
noncomputable section

def hopf (a b c d : ℝ) :=
  (a^2+b^2-c^2-d^2,2*(b*c+a*d),2*(b*d-a*c))

def vertical (a b c d u v w z : ℝ) := -b*u+a*v+d*w-c*z
def projected (a b c d u v w z : ℝ) :=
  (2*(a*u+b*v-c*w-d*z))^2+(2*(v*c+b*w+u*d+a*z))^2+
  (2*(v*d+b*z-u*c-a*w))^2

theorem splitSpeed (a b c d u v w z : ℝ) (h : a^2+b^2+c^2+d^2 = 1) :
    u^2+v^2+w^2+z^2 = projected a b c d u v w z/4 + (vertical a b c d u v w z)^2 := by
  unfold projected vertical
  linear_combination -(u^2+v^2+w^2+z^2)*h

theorem equality (a b c d u v w z : ℝ) (h : a^2+b^2+c^2+d^2 = 1) :
    projected a b c d u v w z = 4*(u^2+v^2+w^2+z^2) ↔ vertical a b c d u v w z = 0 := by
  have e := splitSpeed a b c d u v w z h
  constructor
  · intro j
    have l : (vertical a b c d u v w z)^2 = 0 := by linarith
    simpa using l
  · intro j; rw [j] at e; linarith

def lift (k s : ℝ) := (cos s*cos (k*s),cos s*sin (k*s),sin s*cos (k*s),-sin s*sin (k*s))

theorem same (k s : ℝ) :
    let q := lift k s
    hopf q.1 q.2.1 q.2.2.1 q.2.2.2 = base s := by
  simp only [lift,hopf,base,Prod.mk.injEq]
  refine ⟨?_,by ring,?_⟩
  · rw [cos_two_mul]
    linear_combination (cos s^2-sin s^2)*sin_sq_add_cos_sq (k*s) - sin_sq_add_cos_sq s
  · rw [sin_two_mul]
    linear_combination (-2*sin s*cos s)*sin_sq_add_cos_sq (k*s)

def energy (k s : ℝ) :=
  (deriv (fun t => (lift k t).1) s)^2+(deriv (fun t => (lift k t).2.1) s)^2+
  (deriv (fun t => (lift k t).2.2.1) s)^2+(deriv (fun t => (lift k t).2.2.2) s)^2

theorem speed (k s : ℝ) : energy k s = 1+k^2 := by
  have a := Real.hasDerivAt_cos s
  have b := Real.hasDerivAt_sin s
  have t := (hasDerivAt_id' s).const_mul k
  have n : HasDerivAt (fun x => -sin x) (-cos s) s := b.neg
  change (deriv (cos * fun x => cos (k*x)) s)^2 +
    (deriv (cos * fun x => sin (k*x)) s)^2 +
    (deriv (sin * fun x => cos (k*x)) s)^2 +
    (deriv ((-sin) * fun x => sin (k*x)) s)^2 = _
  have m : HasDerivAt (-sin) (-cos s) s := n
  rw [(a.mul t.cos).deriv,(a.mul t.sin).deriv,(b.mul t.cos).deriv,(m.mul t.sin).deriv]
  simp only [Pi.neg_apply]
  linear_combination (1+k^2)*(sin s^2+cos s^2)*sin_sq_add_cos_sq (k*s) +
    (1+k^2)*sin_sq_add_cos_sq s

theorem counterexample :
    lift 4 0 = lift 0 0 ∧ lift 4 (π/2) = lift 0 (π/2) ∧
    ∀ s, energy 4 s = 17 ∧ energy 0 s = 1 := by
  simp [lift,show 4*(π/2) = 2*π by ring,speed]
  norm_num

theorem unit (k s : ℝ) :
    let q := lift k s
    q.1^2+q.2.1^2+q.2.2.1^2+q.2.2.2^2 = 1 := by
  simp only [lift]
  linear_combination (sin s^2+cos s^2)*sin_sq_add_cos_sq (k*s) + sin_sq_add_cos_sq s

#print axioms unit
#print axioms splitSpeed
#print axioms equality
#print axioms same
#print axioms speed
#print axioms counterexample
end
end NativeSlotVertical
