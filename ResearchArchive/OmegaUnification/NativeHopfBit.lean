import NativeHopfSign
namespace NativeHopfBit
open NativeHopfOriented NativeHopfRaw NativeHopfHex NativeHopfRigidity
open NativeHopfFrame NativeHopfTime Real Quaternion
noncomputable section

def pair (q : Quaternion ℝ) := 2*(q.imI*q.imJ + q.imJ*q.imK + q.imK*q.imI)
def left (i : ℕ) := i = 0 ∨ i = 2 ∨ i = 6 ∨ i = 7
def right (i : ℕ) := i = 1 ∨ i = 2 ∨ i = 4 ∨ i = 7
open scoped Classical
def sign (p : Prop) : ℝ := if p then 1 else -1

set_option maxHeartbeats 2000000 in
theorem leftLaw (i : ℕ) (hi : i < 8) (q : Quaternion ℝ) (h : q.imI = 0) :
    pair (H (spin i) q) = sign (left i) * (2*q.imJ*q.imK) := by
  interval_cases i <;> norm_num [pair,H,spin,NativeHopfHex.sgn,h,sign,left] <;> ring

set_option maxHeartbeats 3000000 in
theorem rightLaw (i : ℕ) (hi : i < 8) (x : ℝ) :
    let q := H (rot x) (H (star (spin i)) axisI)
    q.imI = 0 ∧ 2*q.imJ*q.imK = sign (right i)*sin (π*x/64) := by
  rw [show π*x/64 = 2*(2*(π*x/256)) by ring,sin_two_mul,sin_two_mul,cos_two_mul']
  interval_cases i <;> norm_num [H,rot,spin,NativeHopfHex.sgn,axisI,sign,right] <;> ring

def bit (g : Fin 64) : Bool := decide (left (g.val/8) ↔ right (g.val%8))

theorem law (g : Fin 64) (x : ℝ) :
    pair (output g x) = sign (bit g = true)*sin (π*x/64) := by
  have comp (u v w : Quaternion ℝ) : H (u*v) w = H u (H v w) := by
    simp [H,star_mul,mul_assoc]
  obtain ⟨hi,hr⟩ := rightLaw (g.val%8) (by omega) x
  rw [output,comp,comp,leftLaw _ (by omega) _ hi,hr]
  unfold bit sign
  by_cases a : left (g.val/8) <;> by_cases b : right (g.val%8) <;> simp [a,b]

def read (b : Bool) (q : Quaternion ℝ) :=
  64 * arcsin (sign (b = true) * pair q) / π

theorem exactBit (g : Fin 64) (x : ℝ) (k : ℤ) (hx : |x| ≤ 32) :
    read (bit g) (output g (x+256*k)) = x := by
  have e : sign (bit g = true)*sign (bit g = true) = 1 := by
    unfold sign; split <;> norm_num
  have a := mul_le_mul_of_nonneg_left (abs_le.mp hx).1 pi_pos.le
  have b := mul_le_mul_of_nonneg_left (abs_le.mp hx).2 pi_pos.le
  rw [read,law,← mul_assoc,e,one_mul,
    show π*(x+256*k)/64 = π*x/64 + ((2*k:ℤ):ℝ)*(2*π) by push_cast; ring,
    sin_add_int_mul_two_pi,arcsin_sin (by linarith) (by linarith)]
  field_simp

theorem magnitude (g : Fin 64) (x : ℝ) (k : ℤ) (hx : |x| ≤ 32) :
    |read true (output g (x+256*k))| = |x| := by
  have h := congrArg abs (exactBit g x k hx)
  cases e : bit g <;> simp [e,read,sign,Real.arcsin_neg,abs_div] at h ⊢ <;> exact h

theorem necessary {T : Type} (tag : Fin 64 → T) (D : T → Quaternion ℝ → ℝ)
    (r : ℝ) (hr : 0 < r)
    (ok : ∀ (g : Fin 64) (x : ℝ), |x| ≤ r → D (tag g) (output g x) = x) :
    tag 0 ≠ tag 27 := by
  intro he
  have p := ok 0 r (abs_of_pos hr).le
  rw [he,NativeHopfSign.mirror,ok 27 (-r) (by rw [abs_neg,abs_of_pos hr])] at p
  linarith

#print axioms necessary
#print axioms magnitude
#print axioms exactBit
#print axioms leftLaw
#print axioms rightLaw
end
end NativeHopfBit
