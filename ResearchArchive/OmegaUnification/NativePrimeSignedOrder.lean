import NativePrimeSigned
namespace NativePrimeSignedOrder
open NativePrimeSigned NativeHopfOrderPeak NativeHopfRigidity NativeHopfStability Real
local notation "Q" => Quaternion ℝ
noncomputable section

def rev (x y : ℝ) := Y (cos y) (sin y) * X (cos x) (sin x)
def tag (p : Q) := (H p (axis 0 1)).imI
def leftRead (p : Q) := ((H p (axis 0 1)).imK,(H p ⟨0,0,0,1⟩).imI)
def rightRead (p : Q) := (-(H p ⟨0,0,0,1⟩).imJ,-(H p (axis 1 0)).imK)
def decode (p : Q) := if tag p = 0 then leftRead p else rightRead p

theorem forward (x y : ℝ) : tag (rotor x y) = 0 := by
  simp [tag,rotor,H,X,Y,axis]
  ring

theorem backward (x y : ℝ) : tag (rev x y) = signed x*signed y := by
  rw [formula,formula]
  simp [tag,rev,H,X,Y,axis,sin_two_mul]
  ring

theorem reverseRead (x y : ℝ) : rightRead (rev x y) = (signed x,signed y) := by
  rw [formula,formula]
  apply Prod.ext
  · simp [rightRead,rev,H,X,Y,axis,sin_two_mul]
    linear_combination 2*sin x*cos x * sin_sq_add_cos_sq y
  · simp [rightRead,rev,H,X,Y,axis,sin_two_mul]
    linear_combination 2*sin y*cos y * sin_sq_add_cos_sq x

theorem zero (x : ℝ) (hx : |x| ≤ 1/2) : signed x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have b := (stable x 0 hx (by norm_num)).1
    rw [h,formula] at b
    simpa using b
  · rintro rfl
    simp [formula]

theorem ambiguity (x y : ℝ) (hx : |x| ≤ 1/2) (hy : |y| ≤ 1/2) :
    tag (rev x y) = 0 ↔ x = 0 ∨ y = 0 := by
  rw [backward,mul_eq_zero,zero x hx,zero y hy]

theorem coincide (x y : ℝ) (h : x = 0 ∨ y = 0) : rev x y = rotor x y := by
  rcases h with rfl|rfl <;> ext <;> simp [rev,rotor,X,Y]

theorem both (x y : ℝ) (hx : |x| ≤ 1/2) (hy : |y| ≤ 1/2) :
    decode (rotor x y) = (signed x,signed y) ∧ decode (rev x y) = (signed x,signed y) := by
  have a : decode (rotor x y) = (signed x,signed y) := by
    rw [decode,ite_eq_left (forward x y)]
    exact splitRead x y
  refine ⟨a,?_⟩
  by_cases h : tag (rev x y) = 0
  · rwa [coincide x y ((ambiguity x y hx hy).mp h)]
  · rw [decode,ite_eq_right h,reverseRead]

open NativeWords NativeGainRH Filter

theorem unknownRH (p : ℕ → Q)
    (hp : ∀ n, p n = rotor (squareError n) (squareError n) ∨
      p n = rev (squareError n) (squareError n)) :
    controlled (fun n => (decode (p n)).1) ↔ RiemannHypothesis := by
  have t : ∀ᶠ n in atTop, (decode (p n)).1 = signed (squareError n) := by
    filter_upwards [vanishes.abs.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1/2))] with n a
    obtain ⟨l,r⟩ := both _ _ (le_of_lt a) (le_of_lt a)
    rcases hp n with e|e
    · rw [e,l]
    · rw [e,r]
  rw [← signedRH]
  constructor <;> rintro ⟨C,hC,h⟩ <;> refine ⟨C,hC,?_⟩
  · filter_upwards [t,h] with n e b
    rwa [← e]
  · filter_upwards [t,h] with n e b
    rwa [e]

#print axioms unknownRH
#print axioms forward
#print axioms backward
#print axioms ambiguity
#print axioms both
end
end NativePrimeSignedOrder
