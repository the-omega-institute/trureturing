import NativeFourLower
import Mathlib.Algebra.Quaternion

namespace NativeFive
noncomputable section
set_option maxHeartbeats 4000000

def rotor (n : ℕ) : Quaternion ℝ :=
  ⟨1/2,(bit n 4 : ℝ)/2,(bit n 2 : ℝ)/2,(bit n 1 : ℝ)/2⟩

def act (g : Gate) (q : Quaternion ℝ) :=
  rotor (g.val/8) * q * star (rotor (g.val%8))

def hopfT (q : Quaternion ℝ) :=
  (q * ⟨0,1,0,0⟩ * star q).imI + (q * ⟨0,0,1,0⟩ * star q).imJ +
  (q * ⟨0,0,0,1⟩ * star q).imK

theorem trace_form (q : Quaternion ℝ) :
    hopfT q = 4*q.re^2 - Quaternion.normSq q := by
  simp [hopfT,Quaternion.normSq_def']
  ring

theorem bit_sq (n d : ℕ) : (bit n d : ℝ)^2 = 1 := by
  unfold bit
  split <;> norm_num

theorem rot_unit (n : ℕ) : Quaternion.normSq (rotor n) = 1 := by
  rw [Quaternion.normSq_def']
  simp only [rotor,div_pow,bit_sq]
  norm_num

theorem rot_square (n : ℕ) : rotor n * rotor n = -star (rotor n) := by
  ext <;> simp [rotor] <;> nlinarith [bit_sq n 1,bit_sq n 2,bit_sq n 4]

theorem twice_act (g : Gate) (q : Quaternion ℝ) :
    act g (act g q) = star (rotor (g.val/8)) * q * rotor (g.val%8) := by
  unfold act
  rw [← mul_assoc,← mul_assoc,mul_assoc _ (star _) _,← star_mul,rot_square,rot_square]
  simp

theorem act_norm (g : Gate) (q : Quaternion ℝ) :
    Quaternion.normSq (act g q) = Quaternion.normSq q := by
  rw [act,map_mul,map_mul,Quaternion.normSq_star,rot_unit,rot_unit,one_mul,mul_one]

theorem trace_identity (g : Gate) (q : Quaternion ℝ) :
    hopfT (act g q) - hopfT (act g (act g q)) =
      4 * reading g q.re q.imI q.imJ q.imK := by
  rw [trace_form,trace_form,act_norm,act_norm,act_norm,twice_act]
  simp [act,rotor,reading,coeff]
  ring

def distanceT (g : Gate) (q : Quaternion ℝ) :=
  |hopfT (act g q) - hopfT (act g (act g q))|

theorem distance_eq (g : Gate) (q : Quaternion ℝ) :
    distanceT g q = 4 * |reading g q.re q.imI q.imJ q.imK| := by
  rw [distanceT,trace_identity,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]

theorem trace_upper (q : Quaternion ℝ) (e : ℝ)
    (h : ∀ j ∈ ([1,3,4,5,11] : List Gate), distanceT j q ≤ e)
    (g : Gate) : distanceT g q ≤ 39*e := by
  have hh : ∀ j ∈ ([1,3,4,5,11] : List Gate),
      |reading j q.re q.imI q.imJ q.imK| ≤ e/4 := by
    intro j hj
    have ht := h j hj
    rw [distance_eq] at ht
    linarith
  rw [distance_eq]
  linarith [five_probes _ _ _ _ _ hh g]

theorem trace_lower (a b c d : Gate) (C : ℝ) (hc : 0 ≤ C) :
    ∃ (w x y z : ℚ) (e : ℝ) (j : Gate),
      let q : Quaternion ℝ := ⟨w,x,y,z⟩
      Quaternion.normSq q = 1 ∧ 0 ≤ e ∧
      (∀ g ∈ [a,b,c,d], distanceT g q ≤ e) ∧ C*e < distanceT j q := by
  obtain ⟨w,x,y,z,e,j,hn,he,h,hj⟩ := four_lower a b c d C hc
  refine ⟨w,x,y,z,4*e,j,?_⟩
  simp only [Quaternion.normSq_def',distance_eq]
  refine ⟨by exact_mod_cast hn,by positivity,?_,?_⟩
  · exact fun g hg => mul_le_mul_of_nonneg_left (h g hg) (by norm_num)
  · linarith

#print axioms trace_upper
#print axioms trace_lower
#print axioms trace_identity
end
end NativeFive
