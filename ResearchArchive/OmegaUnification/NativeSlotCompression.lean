import NativeSlotFourier
namespace NativeSlotCompression
open Real NativeSlotOffset NativeSlotAllAngles NativeSlotCycle NativeSlotFourier
noncomputable section

def move (t : ℝ) (v : V) := decode (rot t (coeff v,0))

theorem back (z : Space) : coeff (decode z) = z.1 := by
  funext i
  have w : weight i ≠ 0 := by cases i <;> norm_num [weight]
  unfold coeff decode
  rw [extract,mul_div_cancel_right₀ _ w]

theorem reset (s : ℝ) (z : Space) :
    move s (decode z) - decode (rot s z) = (sin (9*s)*z.2) • alt := by
  unfold move
  rw [back,splitSum,splitSum]
  have e : turn (9*s) (z.1 (.inl true)) 0 =
      turn (9*s) (z.1 (.inl true)) z.2 + sin (9*s)*z.2 := by unfold turn; ring
  simp only [rot,e,add_smul]
  abel

theorem defect (s t : ℝ) (v : V) :
    move s (move t v) - move (s+t) v =
      (sin (9*s)*sin (9*t)*(dot v alt/18)) • alt := by
  have h := reset s (rot t (coeff v,0))
  rw [groupLaw] at h
  unfold move at *
  rw [h]
  congr 1
  simp [rot,turn,coeff,vec,weight,mul_assoc]

theorem half (v : V) :
    move (π/18) (move (π/18) v) - step v = (dot v alt/18) • alt := by
  have h := defect (π/18) (π/18) v
  rw [show π/18+π/18=π/9 by ring, show 9*(π/18)=π/2 by ring,
    sin_pi_div_two,one_mul,one_mul,show move (π/9) v = step v from allSlots v 0] at h
  exact h

theorem exactHalf (v : V) :
    move (π/18) (move (π/18) v) = step v ↔ dot v alt = 0 := by
  have a : alt ≠ 0 := by
    intro h
    have e := congrFun h 0
    simp [alt] at e
  rw [← sub_eq_zero,half,smul_eq_zero]
  simp [a]

theorem invisible (s t : ℝ) (v : V) (j : Fin 8) (x : ℝ) :
    dot (move s (move t v)) (wave (j.val+1) x) =
    dot (move (s+t) v) (wave (j.val+1) x) := by
  have e (u w y : V) : dot (u-w) y = dot u y - dot w y := by
    simp [dot,sub_mul,Finset.sum_sub_distrib]
  have f (r : ℝ) (y : V) : dot (r • alt) y = r * dot alt y := by
    simp [dot,mul_assoc,Finset.mul_sum]
  have g : dot alt (wave (j.val+1) x) = 0 := edge true j x
  rw [← sub_eq_zero,← e,defect,f,g,mul_zero]

theorem criterion (f : V →ₗ[ℝ] ℝ) :
    (∀ s t v, f (move s (move t v)) = f (move (s+t) v)) ↔ f alt = 0 := by
  constructor
  · intro h
    have g := h (π/18) (π/18) alt
    have a : dot alt alt = 18 := by
      have p := NativeSlotFourier.gram (.inl true) (.inl true)
      simpa [vec,weight] using p
    rw [← sub_eq_zero,← map_sub,defect,show 9*(π/18) = π/2 by ring,
      sin_pi_div_two,a] at g
    norm_num at g
    exact g
  · intro h s t v
    rw [← sub_eq_zero,← map_sub,defect,map_smul,h,smul_zero]

#print axioms criterion
#print axioms defect
#print axioms exactHalf
#print axioms invisible
end
end NativeSlotCompression
