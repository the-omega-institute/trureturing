import NativeSlotSharpRaw
namespace NativeSlotRadial
open Real Finset NativeSlotFirst NativeSlotOffset NativeSlotRaw NativeSlotSharpRaw Filter
noncomputable section

def wave : V := fun i => cos (7*θ i.val)
def tube (x t : ℝ) : V := fun i => data x i + t*wave i

theorem vanish (j : ℕ) (a : 0 < j) (b : j < 18) :
    ∑ i : Fin 18, cos (j*θ i.val) = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => cos (j*θ k)) 18]
  simpa only [sin_add,sin_pi_div_two,cos_pi_div_two,one_mul,zero_mul,add_zero] using cancel (π/2) j a b

theorem mass : ∑ i, wave i ^ 2 = 9 := by
  have h (i : Fin 18) : wave i ^ 2 = (cos (14*θ i.val)+1)/2 := by
    rw [show 14*θ i.val = 2*(7*θ i.val) by ring,cos_two_mul]
    unfold wave
    ring
  have a := vanish 14 (by decide) (by decide)
  norm_num at a
  simp_rw [h]
  rw [← sum_div,sum_add_distrib,a]
  norm_num

theorem normal (x : ℝ) : ∑ i, data x i * wave i = 0 := by
  have h (j : ℕ) (p : 1 ≤ j) (q : j ≤ 6) :
      ∑ i : Fin 18, sin (j*(x+θ i.val))*wave i = 0 := by
    unfold wave
    rw [Fin.sum_univ_eq_sum_range (fun k => sin (j*(x+θ k))*cos (7*θ k)) 18]
    have e (k : ℕ) : sin (j*(x+θ k))*cos (7*θ k) =
        (sin (j*x+↑(j+7)*θ k) - sin (-(j*x)+(↑(7-j : ℕ) : ℝ)*θ k))/2 := by
      rw [Nat.cast_sub (by omega : j ≤ 7)]
      push_cast
      rw [show j*x+(j+7)*θ k = j*(x+θ k)+7*θ k by ring,
        show -(j*x)+(7-j)*θ k = 7*θ k-j*(x+θ k) by ring,sin_add,sin_sub]
      ring
    simp_rw [e]
    rw [← sum_div,sum_sub_distrib,cancel _ _ (by omega) (by omega),
      cancel _ _ (by omega) (by omega)]
    norm_num
  have h1 := h 1 (by decide) (by decide)
  have h2 := h 2 (by decide) (by decide)
  have h3 := h 3 (by decide) (by decide)
  have h4 := h 4 (by decide) (by decide)
  have h5 := h 5 (by decide) (by decide)
  have h6 := h 6 (by decide) (by decide)
  norm_num at h1 h2 h3 h4 h5 h6
  simp only [data,signal,add_mul,sub_mul,neg_mul,div_mul_eq_mul_div,
    mul_assoc,sum_add_distrib,sum_sub_distrib,sum_neg_distrib,← sum_div,← mul_sum,
    h1,h2,h3,h4,h5,h6]
  norm_num

theorem centered (x t : ℝ) : remove (tube x t) = tube x t := by
  have w : ∑ i, wave i = 0 := by simpa [wave] using vanish 7 (by decide) (by decide)
  have a : avg (tube x t) = 0 := by
    simp only [avg,tube,sum_add_distrib,← mul_sum,w,mul_zero,add_zero]
    exact zeroMean x
  funext i
  simp [remove,a]

theorem distSq (x t y s : ℝ) :
    ∑ i, (tube x t i - tube y s i)^2 =
      (∑ i, (data x i - data y i)^2) + 9*(t-s)^2 := by
  have e (i : Fin 18) : (tube x t i - tube y s i)^2 =
      (data x i - data y i)^2 + 2*(t-s)*(data x i*wave i - data y i*wave i)
      + (t-s)^2*wave i^2 := by unfold tube; ring
  simp only [e,sum_add_distrib,sum_sub_distrib,← mul_sum,normal,mass]
  ring

def out (x a : ℝ) : ℂ := ⟨a*cos (6*x),a*sin (6*x)⟩

theorem bound (x y a b : ℝ) (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    ‖out x a - out y b‖^2 ≤ (a-b)^2 + 4/21*∑ i, (data x i-data y i)^2 := by
  have h := NativeSlotChord.sharp.1 x y
  rw [← Fin.sum_univ_eq_sum_range (fun k => (signal (x+θ k)-signal (y+θ k))^2) 18] at h
  let D := (sin (6*x)-sin (6*y))^2+(cos (6*x)-cos (6*y))^2
  have l : a*b ≤ 1 := by simpa using mul_le_mul ha.2 hb.2 hb.1 zero_le_one
  calc
    _ = (a-b)^2+a*b*D := by
      rw [Complex.sq_norm,Complex.normSq_apply]
      simp only [Complex.sub_re,Complex.sub_im,out,D]
      linear_combination (a^2-a*b) * sin_sq_add_cos_sq (6*x) + (b^2-a*b) * sin_sq_add_cos_sq (6*y)
    _ ≤ _ := add_le_add le_rfl ((mul_le_of_le_one_left (by unfold D; positivity) l).trans h)

theorem realize (r : ℝ → ℝ) (z : r 0 = 1) (p : ∀ t, r t ∈ Set.Icc (0:ℝ) 1)
    (k : ∀ t s, (r t-r s)^2 ≤ 12/7*(t-s)^2) :
    ∃ f : V → ℂ, Stable f (4/21) ∧ Works f ∧ ∀ x t, f (tube x t) = out x (r t) := by
  let X := fun u : ℝ × ℝ => (WithLp.toLp 2 (tube u.1 u.2) : EuclideanSpace ℝ (Fin 18))
  let Y := fun u : ℝ × ℝ => out u.1 (r u.2)
  have h : ∀ u v, ‖Y u-Y v‖^2 ≤ 4/21*‖X u-X v‖^2 := by
    rintro ⟨x,t⟩ ⟨y,s⟩
    rw [EuclideanSpace.norm_sq_eq]
    simp only [X,Y,PiLp.sub_apply,Real.norm_eq_abs,sq_abs,distSq]
    linarith only [bound x y _ _ (p t) (p s),k t s]
  obtain ⟨g,e,b⟩ := NativeSlotCenter.extend X Y _ (by norm_num) h
  let f := fun u => g (WithLp.toLp 2 (remove u))
  have E (x t : ℝ) : f (tube x t) = out x (r t) := by
    unfold f
    rw [centered]
    exact e (x,t)
  have S : Stable f (4/21) := by
    intro u v
    have a := b (WithLp.toLp 2 (remove u)) (WithLp.toLp 2 (remove v))
    simp only [EuclideanSpace.norm_sq_eq,PiLp.sub_apply,Real.norm_eq_abs,sq_abs,energy] at a
    exact a.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by norm_num))
  refine ⟨f,S,?_,E⟩
  have A (x : ℝ) : f (data x) = target x := by
    have u : tube x 0 = data x := by funext i; simp [tube]
    simpa [u,z,out,target] using E x 0
  intro T D hd hD hT j
  have w := (residual T D hd hD hT j).const_mul (4/21)
  rw [mul_zero] at w
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds w
  · exact Eventually.of_forall fun _ => sq_nonneg _
  filter_upwards [hd] with n d
  obtain ⟨c,l⟩ := offset T D n d
  have m : f (obs T D n) = f (ref T D n) := by unfold f; rw [l,invariant]
  rw [m,← A]
  exact S _ _

theorem criterion (r : ℝ → ℝ) (z : r 0 = 1) (p : ∀ t, r t ∈ Set.Icc (0:ℝ) 1) :
    (∃ f : V → ℂ, Stable f (4/21) ∧ Works f ∧ ∀ x t, f (tube x t) = out x (r t)) ↔
      ∀ t s, (r t-r s)^2 ≤ 12/7*(t-s)^2 := by
  refine ⟨?_,realize r z p⟩
  rintro ⟨f,S,_,h⟩ t s
  have l := S (tube 0 t) (tube 0 s)
  rw [h,h,distSq,Complex.sq_norm,Complex.normSq_apply] at l
  simp [out] at l
  nlinarith

theorem different :
    ∃ f g : V → ℂ, Stable f (4/21) ∧ Works f ∧ Stable g (4/21) ∧ Works g ∧
      ∀ x t, f (tube x t) = target x ∧ g (tube x t) = out x (max 0 (1-|t|)) := by
  obtain ⟨f,a,b,c⟩ := realize (fun _ => 1) rfl (fun _ => by simp)
    (fun t s => by simp; positivity)
  have p (t : ℝ) : max 0 (1-|t|) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨le_max_left _ _,max_le zero_le_one (sub_le_self _ (abs_nonneg _))⟩
  have k (t s : ℝ) : (max 0 (1-|t|)-max 0 (1-|s|))^2 ≤ 12/7*(t-s)^2 := by
    have h := abs_sub_abs_le_abs_sub t s
    have j := abs_sub_abs_le_abs_sub s t
    rw [abs_sub_comm s t] at j
    have l : |max 0 (1-|t|)-max 0 (1-|s|)| ≤ |t-s| := by
      rw [abs_le]
      have := abs_nonneg (t-s)
      cases le_total 0 (1-|t|) with
      | inl u => rw [max_eq_right u]; cases le_total 0 (1-|s|) with
        | inl v => rw [max_eq_right v]; constructor <;> linarith
        | inr v => rw [max_eq_left v]; constructor <;> linarith
      | inr u => rw [max_eq_left u]; cases le_total 0 (1-|s|) with
        | inl v => rw [max_eq_right v]; constructor <;> linarith
        | inr v => rw [max_eq_left v]; constructor <;> linarith
    have m := pow_le_pow_left₀ (abs_nonneg _) l 2
    rw [sq_abs,sq_abs] at m
    nlinarith [sq_nonneg (t-s)]
  obtain ⟨g,d,e,h⟩ := realize (fun t => max 0 (1-|t|)) (by norm_num) p k
  exact ⟨f,g,a,b,d,e,fun x t => ⟨by simpa [out,target] using c x t,h x t⟩⟩

#print axioms criterion
#print axioms different
#print axioms vanish
#print axioms mass
#print axioms normal
#print axioms centered
#print axioms distSq
#print axioms bound
#print axioms realize
end
end NativeSlotRadial
