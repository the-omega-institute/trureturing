/- GID: D5/S3/Quantum/Measurement/HigherUnbiased/UniformMatchingCubic
   generality: I
   mirror-B: D5/B/S3/Quantum/Measurement/HigherUnbiased/UniformMatchingCubic
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Exceptional quaternion matching sums and exact normalized cubic equality contradiction. -/
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section

namespace D5.S3.Quantum.Measurement.HigherUnbiased.UniformMatchingCubic

/-- Equal three pair-matching sums force at least three of the four coordinates equal. -/
theorem matching_sums_three_equal (a b c d : ℝ)
    (h1 : a*b+c*d=a*c+b*d) (h2 : a*b+c*d=a*d+b*c) :
    (a=b ∧ a=c) ∨ (a=b ∧ a=d) ∨ (a=c ∧ a=d) ∨ (b=c ∧ b=d) := by
  have h1' : (a-d)*(b-c)=0 := by linear_combination h1
  have h2' : (a-c)*(b-d)=0 := by linear_combination h2
  rcases mul_eq_zero.mp h1' with h|h
  · have had := sub_eq_zero.mp h
    rcases mul_eq_zero.mp h2' with h|h
    · exact Or.inr (Or.inr (Or.inl ⟨sub_eq_zero.mp h,had⟩))
    · exact Or.inr (Or.inl ⟨had.trans (sub_eq_zero.mp h).symm,had⟩)
  · have hbc := sub_eq_zero.mp h
    rcases mul_eq_zero.mp h2' with h|h
    · have hac := sub_eq_zero.mp h
      exact Or.inl ⟨hac.trans hbc.symm,hac⟩
    · exact Or.inr (Or.inr (Or.inr ⟨hbc,sub_eq_zero.mp h⟩))

/-- Equal-coordinate exceptional relation has a strictly negative symmetric residue. -/
theorem matching_exceptional_residue (a b : ℝ) (h : a+3*b=1) :
    (3*a*b+3*b^2)^2-3*(3*a*b^2+b^3) = -12*a*b^3 := by
  linear_combination 3*b^2*(3*a+b)*h

def uniformB (s : ℝ) : ℝ := (1+2*s)/9
def uniformJ (s : ℝ) : ℝ := (1-4*s)/9
def uniformA (s : ℝ) : ℝ := (1+8*s)/27

/-- Scalar cubic of the normalized exceptional maximizer. -/
def residualCubic (s Q x : ℝ) : ℝ :=
  (4*uniformJ s-1/3)*(1-x)*(Q+x^2)+4*uniformB s*x*(Q+x^2)-4*uniformJ s*x*(1-x)

def cubicLeading (s : ℝ) : ℝ := (8*s+1)/3
def cubicSecond (s : ℝ) : ℝ := (5-32*s)/9
def cubicFirst (s Q : ℝ) : ℝ := (8*s/3+1/3)*Q+16*s/9-4/9
def cubicConst (s Q : ℝ) : ℝ := (1-16*s)*Q/9

theorem residual_expansion (s Q x : ℝ) :
    residualCubic s Q x = cubicLeading s*x^3+cubicSecond s*x^2+cubicFirst s Q*x+cubicConst s Q := by
  unfold residualCubic uniformB uniformJ cubicLeading cubicSecond cubicFirst cubicConst
  ring

theorem two_root_relation (s Q x y : ℝ) (hxy : x≠y)
    (hx : residualCubic s Q x=0) (hy : residualCubic s Q y=0) :
    cubicLeading s*(x^2+x*y+y^2)+cubicSecond s*(x+y)+cubicFirst s Q=0 := by
  rw [residual_expansion] at hx hy
  apply (mul_left_cancel₀ (sub_ne_zero.mpr hxy))
  linear_combination hx-hy

theorem distinct_root_sum (s Q x y z : ℝ) (hxy : x≠y) (hyz : y≠z) (hxz : x≠z)
    (hx : residualCubic s Q x=0) (hy : residualCubic s Q y=0) (hz : residualCubic s Q z=0) :
    cubicLeading s*(x+y+z)+cubicSecond s=0 := by
  have h1 := two_root_relation s Q x y hxy hx hy
  have h2 := two_root_relation s Q y z hyz hy hz
  apply (mul_left_cancel₀ (sub_ne_zero.mpr hxz))
  linear_combination h1-h2

theorem residual_two_same_factor (s b : ℝ) :
    residualCubic s (2*b-3*b^2) b = -2*b*(8*s+1)*(b-1)*(3*b-1)/9 := by
  unfold residualCubic uniformB uniformJ
  ring

theorem residual_two_same_no_go (s b Q : ℝ) (hs : 0<s) (hs1 : s<1) (hb : 0<b) (hb1 : b<1)
    (hQ : Q=2*b-3*b^2) (hrel : (uniformB s)^2=uniformA s*Q)
    (hF : residualCubic s Q b=0) : False := by
  rw [hQ,residual_two_same_factor] at hF
  have hb3 : 3*b-1=0 := by
    have hne : -2*b*(8*s+1)*(b-1)≠0 := by
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hb.ne') (by linarith)) (by linarith)
    have hp : (-2*b*(8*s+1)*(b-1))*(3*b-1)=0 := by linarith
    exact (mul_eq_zero.mp hp).resolve_left hne
  have he : b=1/3 := by linarith
  rw [he] at hQ
  norm_num at hQ
  rw [hQ] at hrel
  unfold uniformB uniformA at hrel
  have hh : s*(s-1)=0 := by linear_combination (81/4:ℝ)*hrel
  exact (mul_ne_zero hs.ne' (sub_ne_zero.mpr hs1.ne)) hh

/-- Exact impossibility of the noncyclic uniform matching cubic equality at positive p. -/
theorem uniform_cubic_no_go (s p q r Q : ℝ) (hs : 0<s) (hs1 : s<1)
    (hp : 0<p) (hq : 0<q) (hr : 0<r) (hsum : p+q+r=1)
    (hQ : Q=p*q+p*r+q*r) (hrel : (uniformB s)^2=uniformA s*Q)
    (hP : residualCubic s Q p=0) (hQF : residualCubic s Q q=0)
    (hR : residualCubic s Q r=0) : False := by
  by_cases hpq : p=q
  · apply residual_two_same_no_go s p Q hs hs1 hp (by linarith) _ hrel hP
    subst q
    nlinarith
  by_cases hqr : q=r
  · apply residual_two_same_no_go s q Q hs hs1 hq (by linarith) _ hrel hQF
    subst r
    nlinarith
  by_cases hpr : p=r
  · apply residual_two_same_no_go s p Q hs hs1 hp (by linarith) _ hrel hP
    subst r
    nlinarith
  have h := distinct_root_sum s Q p q r hpq hqr hpr hP hQF hR
  rw [hsum] at h
  unfold cubicLeading cubicSecond at h
  linarith

/-- Clearing the positive denominator gives the scalar cubic directly from the off-diagonal equation. -/
theorem uniform_offdiag_to_cubic (s x Q : ℝ)
    (hx : 0<x) (hx1 : x<1) (hQ : 0<Q)
    (h : 4*uniformB s*x/(1-x)+4*uniformJ s*(1-x/(Q+x^2))=1/3) :
    residualCubic s Q x=0 := by
  have hn : 1-x≠0 := by linarith
  have hm : Q+x^2≠0 := by positivity
  field_simp [hn,hm] at h
  unfold residualCubic
  linear_combination h/3

def symmTwo (a b c d : ℝ) : ℝ := a*b+a*c+a*d+b*c+b*d+c*d
def symmThree (a b c d : ℝ) : ℝ := a*b*c+a*b*d+a*c*d+b*c*d

theorem repeated_three_exceptional_no_go (a b : ℝ) (ha : 0<a) (hb : 0<b)
    (hsum : a+3*b=1) (hrel : (3*a*b+3*b^2)^2-3*(3*a*b^2+b^3)=0) : False := by
  have hr := matching_exceptional_residue a b hsum
  have hp : 0<12*a*b^3 := by positivity
  linarith

theorem matching_exceptional_no_go (a b c d : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (hsum : a+b+c+d=1)
    (h1 : a*b+c*d=a*c+b*d) (h2 : a*b+c*d=a*d+b*c)
    (hrel : (symmTwo a b c d)^2=3*symmThree a b c d) : False := by
  rcases matching_sums_three_equal a b c d h1 h2 with ⟨e1,e2⟩|⟨e1,e2⟩|⟨e1,e2⟩|⟨e1,e2⟩
  · subst b; subst c
    apply repeated_three_exceptional_no_go d a hd ha (by linarith)
    unfold symmTwo symmThree at hrel
    linear_combination hrel
  · subst b; subst d
    apply repeated_three_exceptional_no_go c a hc ha (by linarith)
    unfold symmTwo symmThree at hrel
    linear_combination hrel
  · subst c; subst d
    apply repeated_three_exceptional_no_go b a hb ha (by linarith)
    unfold symmTwo symmThree at hrel
    linear_combination hrel
  · subst c; subst d
    apply repeated_three_exceptional_no_go a b ha hb (by linarith)
    unfold symmTwo symmThree at hrel
    linear_combination hrel

end D5.S3.Quantum.Measurement.HigherUnbiased.UniformMatchingCubic
