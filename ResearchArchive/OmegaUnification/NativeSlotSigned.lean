import NativeSlotRadial
namespace NativeSlotSigned
open Real Finset NativeSlotFirst NativeSlotOffset NativeSlotRaw NativeSlotSharpRaw NativeSlotRadial Filter
noncomputable section

theorem cap (f : V → ℂ) (S : Stable f (4/21)) (t a : ℝ)
    (h : ∀ x, f (tube x t) = out x a) : a ∈ Set.Icc (-1:ℝ) 1 := by
  by_cases z : a = 0
  · subst a; norm_num
  have p : 0 < a^2 := sq_pos_of_ne_zero z
  have j := NativeSlotSpeed.necessary (fun i : Fin 18 => θ i.val) (4/21/a^2) (by
    intro x y
    have l := S (tube x t) (tube y t)
    rw [h,h,distSq,Complex.sq_norm,Complex.normSq_apply] at l
    simp only [out,Complex.sub_re,Complex.sub_im,sub_self,zero_pow (by decide : 2 ≠ 0),
      mul_zero,add_zero,data] at l
    rw [div_mul_eq_mul_div,le_div_iff₀ p]
    convert l using 1
    ring)
  norm_num at j
  field_simp at j
  rw [le_div_iff₀ p] at j
  constructor <;> nlinarith

theorem signedBound (x y a b : ℝ) (ha : a ∈ Set.Icc (-1:ℝ) 1) (hb : b ∈ Set.Icc (-1:ℝ) 1) :
    ‖out x a - out y b‖^2 ≤ (a-b)^2 + 4/21*∑ i, (data x i-data y i)^2 := by
  have h := NativeSlotChord.sharp.1 x y
  rw [← Fin.sum_univ_eq_sum_range (fun k => (signal (x+θ k)-signal (y+θ k))^2) 18] at h
  let D := (sin (6*x)-sin (6*y))^2+(cos (6*x)-cos (6*y))^2
  have l : a*b ≤ 1 := by
    have A : |a| ≤ 1 := abs_le.mpr ha
    have B : |b| ≤ 1 := abs_le.mpr hb
    apply (le_abs_self _).trans
    rw [abs_mul]
    simpa using mul_le_mul A B (abs_nonneg _) zero_le_one
  calc
    _ = (a-b)^2+a*b*D := by
      rw [Complex.sq_norm,Complex.normSq_apply]
      simp only [Complex.sub_re,Complex.sub_im,out,D]
      linear_combination (a^2-a*b) * sin_sq_add_cos_sq (6*x) + (b^2-a*b) * sin_sq_add_cos_sq (6*y)
    _ ≤ _ := add_le_add le_rfl ((mul_le_of_le_one_left (by unfold D; positivity) l).trans h)

theorem signedRealize (r : ℝ → ℝ) (z : r 0 = 1) (p : ∀ t, r t ∈ Set.Icc (-1:ℝ) 1)
    (k : ∀ t s, (r t-r s)^2 ≤ 12/7*(t-s)^2) :
    ∃ f : V → ℂ, Stable f (4/21) ∧ Works f ∧ ∀ x t, f (tube x t) = out x (r t) := by
  let X := fun u : ℝ × ℝ => (WithLp.toLp 2 (tube u.1 u.2) : EuclideanSpace ℝ (Fin 18))
  let Y := fun u : ℝ × ℝ => out u.1 (r u.2)
  have h : ∀ u v, ‖Y u-Y v‖^2 ≤ 4/21*‖X u-X v‖^2 := by
    rintro ⟨x,t⟩ ⟨y,s⟩
    rw [EuclideanSpace.norm_sq_eq]
    simp only [X,Y,PiLp.sub_apply,Real.norm_eq_abs,sq_abs,distSq]
    linarith only [signedBound x y _ _ (p t) (p s),k t s]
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


theorem classify (r : ℝ → ℝ) :
    (∃ f : V → ℂ, Stable f (4/21) ∧ Works f ∧ ∀ x t, f (tube x t) = out x (r t)) ↔
    r 0 = 1 ∧ (∀ t, r t ∈ Set.Icc (-1:ℝ) 1) ∧
      ∀ t s, (r t-r s)^2 ≤ 12/7*(t-s)^2 := by
  constructor
  · rintro ⟨f,S,W,h⟩
    refine ⟨?_,fun t => cap f S t _ (fun x => h x t),?_⟩
    · have u : tube 0 0 = data 0 := by funext i; simp [tube]
      have v := h 0 0
      rw [u,forced f _ S W] at v
      simpa [target,out] using (congrArg Complex.re v).symm
    intro t s
    have l := S (tube 0 t) (tube 0 s)
    rw [h,h,distSq,Complex.sq_norm,Complex.normSq_apply] at l
    simp [out] at l
    nlinarith
  · rintro ⟨z,p,k⟩
    exact signedRealize r z p k

#print axioms cap
#print axioms signedBound
#print axioms signedRealize
#print axioms classify
end
end NativeSlotSigned
