import NativeSlotSigned
namespace NativeSlotRadius
open Real Finset NativeSlotOffset NativeSlotRaw NativeSlotSharpRaw NativeSlotRadial
noncomputable section

def cost (x : ℝ) (u : V) := ∑ i, (u i - data x i)^2
def slopeR := Real.sqrt (12/7)
def profile (t : ℝ) := max (1 - slopeR * |t|) (-1)
def stepR (a : ℝ) := (1-a)/slopeR

theorem lower (f : V → ℂ) (S : Stable f (4/21)) (W : Works f)
    (x a : ℝ) (u : V) (h : f u = out x a) :
    21/4*(1-a)^2 ≤ cost x u := by
  have j := S u (data x)
  rw [h,forced f _ S W] at j
  have e : ‖out x a - target x‖^2 = (1-a)^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [Complex.sub_re,Complex.sub_im,out,target]
    linear_combination (1-a)^2 * sin_sq_add_cos_sq (6*x)
  rw [e] at j
  unfold cost
  linarith

theorem slopeSq : slopeR ^ 2 = 12/7 := Real.sq_sqrt (by norm_num)

theorem fits (t s : ℝ) : (profile t-profile s)^2 ≤ 12/7*(t-s)^2 := by
  have h := abs_max_sub_max_le_abs (1-slopeR*|t|) (1-slopeR*|s|) (-1)
  have k := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,sq_abs,show 1-slopeR*|t|-(1-slopeR*|s|) = slopeR*(|s|-|t|) by ring,
    mul_pow,slopeSq] at k
  have l := pow_le_pow_left₀ (abs_nonneg _) (abs_abs_sub_abs_le_abs_sub s t) 2
  rw [sq_abs,sq_abs,sub_sq_comm s t] at l
  exact k.trans (mul_le_mul_of_nonneg_left l (by norm_num))

theorem attains :
    ∃ f : V → ℂ, Stable f (4/21) ∧ Works f ∧
      ∀ x a : ℝ, a ∈ Set.Icc (-1:ℝ) 1 →
        f (tube x (stepR a)) = out x a ∧ cost x (tube x (stepR a)) = 21/4*(1-a)^2 := by
  have p : 0 < slopeR := by unfold slopeR; positivity
  have b (t : ℝ) : profile t ∈ Set.Icc (-1:ℝ) 1 :=
    ⟨le_max_right _ _, max_le (sub_le_self _ (by positivity)) (by norm_num)⟩
  obtain ⟨f,S,W,h⟩ := (NativeSlotSigned.classify profile).mpr
    ⟨by norm_num [profile],b,fits⟩
  refine ⟨f,S,W,?_⟩
  intro x a ha
  have n : 0 ≤ stepR a := div_nonneg (sub_nonneg.mpr ha.2) p.le
  constructor
  · rw [h,profile,abs_of_nonneg n,stepR,mul_div_cancel₀ _ p.ne',sub_sub_cancel,max_eq_left ha.1]
  · have z : tube x 0 = data x := by funext i; simp [tube]
    have d := distSq x (stepR a) x 0
    rw [z] at d
    unfold cost
    rw [d,sub_zero,stepR,div_pow,slopeSq]
    simp
    ring

theorem sharp (x a : ℝ) (ha : a ∈ Set.Icc (-1:ℝ) 1) :
    IsLeast {c : ℝ | ∃ (f : V → ℂ) (u : V),
      Stable f (4/21) ∧ Works f ∧ f u = out x a ∧ cost x u = c} (21/4*(1-a)^2) := by
  obtain ⟨f,S,W,h⟩ := attains
  exact ⟨⟨f,tube x (stepR a),S,W,h x a ha⟩,by
    rintro _ ⟨g,u,B,C,e,rfl⟩
    exact lower g B C x a u e⟩

#print axioms lower
#print axioms slopeSq
#print axioms fits
#print axioms attains
#print axioms sharp
end
end NativeSlotRadius
