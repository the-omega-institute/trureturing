import NativeSlotSegment
namespace NativeSlotHopf
open NativeSlotSegment
noncomputable section

def axis (z a : ℂ) := z.re*a.re + z.im*a.im

theorem axial (f : V → ℂ) (S : ∀ u v, ‖f u-f v‖^2 ≤ 4/21*∑ i, (u i-v i)^2)
    (u v : V) (h : f v = -f u) (n : ‖f u‖ = 1)
    (e : (∑ i, (v i-u i)^2) = 21) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    axis (f (line u v t)) (f u) = 1-2*t := by
  have p : ‖f v-f u‖^2 = 4 := by
    rw [h,show -f u-f u = (-2:ℂ)*f u by ring,norm_mul,n]
    norm_num
  rw [rigid f S u v (by rw [p,e]; norm_num) _ ht,h]
  have a := congrArg (fun x : ℝ => x^2) n
  simp only [Complex.sq_norm,Complex.normSq_apply] at a
  simp only [axis,mix,Complex.neg_re,Complex.neg_im]
  linear_combination (1-2*t)*a

theorem hopf (a b c d : ℝ) (u : a^2+b^2+c^2+d^2 = 1) :
    (a^2+b^2-c^2-d^2)^2 + (2*(b*c+a*d))^2 + (2*(b*d-a*c))^2 = 1 := by
  linear_combination (a^2+b^2+c^2+d^2+1)*u

theorem transverse (x y z t : ℝ) (u : x^2+y^2+z^2=1) (h : x = 1-2*t) :
    y^2+z^2 = 4*t*(1-t) := by
  rw [h] at u
  linarith

theorem obstruction (y z : ℝ → ℝ)
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, (1-2*t)^2 + (y t)^2 + (z t)^2 = 1)
    (K : ℝ) (k : 0 ≤ K) :
    ∃ t ∈ Set.Ioo (0:ℝ) 1, K*t^2 < (y t)^2+(z t)^2 := by
  let t := 1/(K+4)
  have p : 0 < t := by unfold t; positivity
  have b : t < 1 := by unfold t; rw [div_lt_iff₀ (by positivity : 0 < K+4)]; linarith
  have a : (K+4)*t = 1 := mul_div_cancel₀ _ (by positivity)
  refine ⟨t,⟨p,b⟩,?_⟩
  rw [transverse _ _ _ _ (h t ⟨p.le,b.le⟩) rfl]
  nlinarith only [congrArg (fun r : ℝ => r*t) a,p]

theorem lift (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ a c : ℝ, a^2+c^2 = 1 ∧ a^2-c^2 = 1-2*t ∧ (-2*a*c)^2 = 4*t*(1-t) := by
  refine ⟨Real.sqrt (1-t),Real.sqrt t,?_⟩
  rw [mul_pow,mul_pow,Real.sq_sqrt (sub_nonneg.mpr ht.2),Real.sq_sqrt ht.1]
  exact ⟨by ring,by ring,by ring⟩

#print axioms lift
#print axioms axial
#print axioms hopf
#print axioms transverse
#print axioms obstruction
end
end NativeSlotHopf
