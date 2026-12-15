import NativeIterateNoise

namespace NativeWords.Hex

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

def agrees (q : Quaternion ℚ) (g : Fin 64) :=
  sumRay (step g q) = sumRay (step g (step g q))

def probes : List (Fin 64) := [1,3,4,5,7,11,14,21]

def axial (q : Quaternion ℚ) : Prop :=
  q = 1 ∨ q = -1

theorem trace_scalar (q : Quaternion ℚ) :
    sumRay q = 4*q.re^2 - Quaternion.normSq q := by
  simp [sumRay,response,hopfQ,dotV,basis,Quaternion.normSq_def']
  ring

theorem step_norm (g : Fin 64) (q : Quaternion ℚ) :
    Quaternion.normSq (step g q) = Quaternion.normSq q := by
  have hu : ∀ g : Fin 64, Quaternion.normSq (spin (g.val / 8)) = 1 ∧
      Quaternion.normSq (spin (g.val % 8)) = 1 := by decide +kernel
  rw [step,map_mul,map_mul,Quaternion.normSq_star,(hu g).1,(hu g).2,one_mul,mul_one]

theorem criterion (q : Quaternion ℚ) (g : Fin 64) :
    agrees q g ↔ (step g q).re^2 = (step (reverseGate g) q).re^2 := by
  rw [agrees, twice, trace_scalar, trace_scalar, step_norm, step_norm]
  constructor <;> intro h <;> linarith

theorem cross_zero (w x y z : ℚ)
    (h : ∀ g ∈ probes, agrees ⟨w,x,y,z⟩ g) :
    w*x = 0 ∧ w*y = 0 ∧ w*z = 0 ∧ x*y = 0 ∧ x*z = 0 ∧ y*z = 0 := by
  simp only [criterion] at h
  have h1 := h 1 (by decide)
  norm_num [reverseGate, step, spin, sign, Fin.val_ofNat] at h1
  have h4 := h 4 (by decide)
  norm_num [reverseGate, step, spin, sign, Fin.val_ofNat] at h4
  have h7 := h 7 (by decide)
  norm_num [reverseGate, step, spin, sign, Fin.val_ofNat] at h7
  have h11 := h 11 (by decide)
  norm_num [reverseGate, step, spin, sign, Fin.val_ofNat] at h11
  have h14 := h 14 (by decide)
  norm_num [reverseGate, step, spin, sign, Fin.val_ofNat] at h14
  have h21 := h 21 (by decide)
  norm_num [reverseGate, step, spin, sign, Fin.val_ofNat] at h21
  ring_nf at h1 h4 h7 h11 h14 h21
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith only [h1,h4,h7,h11,h14,h21]

theorem axes_pass (q : Quaternion ℚ) (h : axial q) : ∀ g, agrees q g := by
  simp only [criterion]
  rcases h with rfl|rfl <;> decide +kernel

theorem classify (w x y z : ℚ) (hn : w^2+x^2+y^2+z^2 = 1) :
    (∀ g ∈ probes, agrees ⟨w,x,y,z⟩ g) ↔ axial ⟨w,x,y,z⟩ := by
  refine ⟨fun h => ?_,fun h g _ => axes_pass _ h g⟩
  obtain ⟨a,b,c,d,e,f⟩ := cross_zero w x y z h
  simp only [criterion] at h
  have h3 := h 3 (by decide)
  have h5 := h 5 (by decide)
  norm_num [reverseGate, step, spin, sign, Fin.val_ofNat] at h3 h5
  ring_nf at h3 h5
  have hx : x = 0 := by
    rcases mul_eq_zero.mp d with ex|ey
    · exact ex
    · nlinarith
  subst x
  have hy : y = 0 := by nlinarith
  have hz : z = 0 := by nlinarith
  subst y z
  rcases sq_eq_one_iff.mp (show w^2 = 1 by simpa using hn) with rfl|rfl <;>
    simp [axial,Quaternion.ext_iff]

theorem all_gates (w x y z : ℚ) (hn : w^2+x^2+y^2+z^2 = 1) :
    (∀ g, agrees ⟨w,x,y,z⟩ g) ↔ axial ⟨w,x,y,z⟩ :=
  ⟨fun h => (classify w x y z hn).mp fun g _ => h g, axes_pass _⟩

#print axioms classify
#print axioms all_gates
end NativeWords.Hex
