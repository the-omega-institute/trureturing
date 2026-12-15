import NativeHopfFibreRead
namespace NativeHopfEcho
open NativeHopfFibreRead NativeHopfCanonical NativeHopfRaw NativeHopfRigidity
open NativeHopfFour NativeHopfQuadrature NativeWords Real Quaternion Filter
local notation "Q" => Quaternion ℝ
noncomputable section

def echo (x e m : ℝ) := cos (π*(x+m*e)/128)
def solve (a b c : ℝ) :=
  if b = 0 then √(4*a^2*(1-a^2)) else a*(a+c)/b-b

theorem recStep (x e m : ℝ) : echo x e (m-1) + echo x e (m+1) =
    2 * cos (π*e/128) * echo x e m := by
  unfold echo
  rw [show π*(x+(m-1)*e)/128 = π*(x+m*e)/128 - π*e/128 by ring,
      show π*(x+(m+1)*e)/128 = π*(x+m*e)/128 + π*e/128 by ring,cos_sub,cos_add]
  ring

theorem three (x e : ℝ) (h : |x| ≤ 64) :
    solve (echo x e 1) (echo x e 2) (echo x e 3) = cos (π*x/128) := by
  have p := recStep x e 1
  have q := recStep x e 2
  norm_num [show echo x e 0 = cos (π*x/128) by simp [echo]] at p q
  unfold solve
  split
  next z =>
    have eq : echo x e 1 ^ 2 + cos (π*e/128)^2 = 1 := by
      let t := π*(x+2*e)/128
      have ct : cos t = 0 := z
      have st := sin_sq_add_cos_sq t
      rw [ct] at st
      have w : echo x e 1 = sin t * sin (π*e/128) := by
        unfold echo
        rw [show π*(x+1*e)/128 = t - π*e/128 by unfold t; ring,cos_sub,ct,zero_mul,zero_add]
      rw [w,mul_pow,show sin t ^ 2 = 1 by linarith,one_mul]
      exact sin_sq_add_cos_sq _
    have pos : 0 ≤ cos (π*x/128) := by
      apply cos_nonneg_of_neg_pi_div_two_le_of_le
      · linarith [mul_le_mul_of_nonneg_left (abs_le.mp h).1 pi_pos.le]
      · linarith [mul_le_mul_of_nonneg_left (abs_le.mp h).2 pi_pos.le]
    rw [z,add_zero] at p
    rw [show 1 - echo x e 1 ^ 2 = cos (π*e/128)^2 by linarith,
      show 4*echo x e 1 ^ 2*cos (π*e/128)^2 = cos (π*x/128)^2 by rw [p]; ring,
      sqrt_sq pos]
  next z =>
    rw [q]
    field_simp
    nlinarith [congrArg (fun t : ℝ => t * echo x e 2) p]

def channel (p : Q) (x e m : ℝ) :=
  -(H p J * H (p * rot (x+m*e)) J).re

theorem measured (p : Q) (hp : normSq p = 1) (x e m : ℝ) :
    channel p x e m = echo x e m := by
  exact congrArg Prod.fst ((channels 0 p hp (x+m*e)).trans (coordinates 0 p hp _))

def decode (p : ℝ → Q) (x e : ℝ) :=
  128 * arccos (solve (channel (p 1) x e 1) (channel (p 2) x e 2)
    (channel (p 3) x e 3)) / π

theorem exactArc (p : ℝ → Q) (hp : ∀ m, normSq (p m) = 1) (x e : ℝ)
    (h : |x| ≤ 64) : decode p x e = |x| := by
  rw [decode,measured _ (hp _),measured _ (hp _),measured _ (hp _),three x e h,
    ← Real.cos_abs,abs_div,abs_mul,abs_of_pos pi_pos,abs_of_pos (by norm_num : (0:ℝ)<128),
    arccos_cos (by positivity) (by linarith [pi_pos,mul_le_mul_of_nonneg_left h pi_pos.le])]
  field_simp

theorem echoRH (S : Finset ℕ) (p : ℕ → ℝ → Q) (hp : ∀ n m, normSq (p n m) = 1)
    (e : ℕ → ℝ) :
    controlled (fun n => decode (p n) (remainder S n) (e n)) ↔ RiemannHypothesis := by
  rw [← speed S]
  have small := (limit S).abs.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)| < 64))
  constructor <;> rintro ⟨C,hC,b⟩ <;> refine ⟨C,hC,?_⟩ <;>
    filter_upwards [small,b] with n h t
  · simpa only [exactArc _ (hp n) _ _ h.le,abs_abs] using t
  · simpa only [exactArc _ (hp n) _ _ h.le,abs_abs] using t

theorem twoFail (a b r : ℝ) (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    ¬ ∃ D : ℝ → ℝ → ℝ, ∀ x e : ℝ, |x| ≤ r →
      D (echo x e a) (echo x e b) = |x| := by
  rintro ⟨D,h⟩
  let t := r/(2*a*b)
  have w : 2*a*b*t = r := by unfold t; field_simp
  have u := h 0 ((b-a)*t) (by simpa using hr.le)
  have v := h (-r) ((a+b)*t) (by rw [abs_neg,abs_of_pos hr])
  have A : echo (-r) ((a+b)*t) a = echo 0 ((b-a)*t) a := by
    unfold echo
    rw [show -r+a*((a+b)*t) = -(0+a*((b-a)*t)) by linarith,
      mul_neg,neg_div,Real.cos_neg]
  have B : echo (-r) ((a+b)*t) b = echo 0 ((b-a)*t) b := by
    unfold echo
    rw [show -r+b*((a+b)*t) = 0+b*((b-a)*t) by linarith]
  rw [A,B,u,abs_zero,abs_neg,abs_of_pos hr] at v
  exact hr.ne v

theorem sharp (r : ℝ) (hr : 64 < r) :
    ¬ ∃ D : ℝ → ℝ → ℝ → ℝ, ∀ x e : ℝ, |x| ≤ r →
      D (echo x e 1) (echo x e 2) (echo x e 3) = |x| := by
  rintro ⟨D,h⟩
  let t := min (r-64) 32
  have ht : 0 < t := lt_min (by linarith) (by norm_num)
  have hu : t ≤ 32 := min_le_right _ _
  have hv : t ≤ r-64 := min_le_left _ _
  have p := h (64-t) (t/2) (by rw [abs_le]; constructor <;> linarith)
  have q := h (64+t) (-128-t/2) (by rw [abs_le]; constructor <;> linarith)
  have A : echo (64+t) (-128-t/2) 1 = echo (64-t) (t/2) 1 := by
    unfold echo
    rw [show π*(64+t+1*(-128-t/2))/128 = -(π*(64-t+1*(t/2))/128) by ring,Real.cos_neg]
  have B : echo (64+t) (-128-t/2) 2 = echo (64-t) (t/2) 2 := by
    unfold echo
    rw [show π*(64+t+2*(-128-t/2))/128 = π/2-2*π by ring,cos_sub_two_pi,
      show π*(64-t+2*(t/2))/128 = π/2 by ring]
  have C : echo (64+t) (-128-t/2) 3 = echo (64-t) (t/2) 3 := by
    unfold echo
    rw [show π*(64+t+3*(-128-t/2))/128 = -(π*(64-t+3*(t/2))/128)-2*π by ring,
      cos_sub_two_pi,Real.cos_neg]
  rw [A,B,C,p,abs_of_pos (by linarith : 0 < 64-t),abs_of_pos (by linarith : 0 < 64+t)] at q
  linarith

#print axioms sharp
#print axioms twoFail
#print axioms three
#print axioms measured
#print axioms exactArc
#print axioms echoRH
end
end NativeHopfEcho
