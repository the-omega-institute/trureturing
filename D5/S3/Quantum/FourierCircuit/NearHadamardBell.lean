/- GID: D5/S3/Quantum/FourierCircuit/NearHadamardBell
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/NearHadamardBell
   mirror-E: none(waiver:explicit-physical-kernel-frame-neighborhood)
   anchors: []
   utility: none
   digest: Sharp paired Heron bounds and Walsh shear recovery give a two-mode Bell obstruction robust to noncommuting Gram perturbations. -/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace D5.S3.Quantum.FourierCircuit.NearHadamardBell

private theorem sharp_pos (x y z : ℝ) (hx : 0 ≤ x) (hs : x+y+z=0)
    (hm : 0 ≤ 12-12*(x^2+y^2+z^2)-(x^2+y^2+z^2)^2-48*x*y*z)
    (hp : 0 ≤ 12-12*(x^2+y^2+z^2)-(x^2+y^2+z^2)^2+48*x*y*z) :
    (x^2+3)^2 ≤ 12 := by
  let E := x^2+y^2+z^2
  let u := y*z
  have hm : 0 ≤ 12-12*E-E^2-48*x*u := by dsimp [E,u]; nlinarith only [hm]
  have hp : 0 ≤ 12-12*E-E^2+48*x*u := by dsimp [E,u]; nlinarith only [hp]
  have hE : E ≤ 1 := by nlinarith only [hm,hp,sq_nonneg E]
  have hEn : 0 ≤ E := by
    dsimp [E]
    positivity
  have heq : E=2*x^2-2*u := by
    dsimp [E,u]
    linear_combination -(x-y-z)*hs
  by_contra! hn
  have hx2 : (4:ℝ)/9 < x^2 := by
    by_contra! hc
    have hk := mul_nonneg (show 0≤4/9-x^2 by linarith)
      (show 0≤x^2+58/9 by positivity)
    nlinarith only [hn,hk]
  have hxl : 2/3<x := by
    by_contra! hc
    have hk := mul_nonneg (show 0≤2/3-x by linarith) (show 0≤2/3+x by linarith)
    nlinarith only [hx2,hk]
  have hu : 0 < u := by
    by_contra! hc
    have h1 : E-2*x^2≥0 := by linarith
    have h2 := mul_nonneg h1 (show 0≤E+2*x^2+12 by positivity)
    nlinarith only [h2,hm,hp,hn]
  have hx3 : x < 3/4 := by
    by_contra! ha
    have hh := mul_nonneg (show 0≤x-3/4 by linarith) (show 0≤x+3/4 by linarith)
    have hx2' : 9/16≤x^2 := by nlinarith only [hh]
    have hu' : 1/16≤u := by linarith
    have hEsc : 27/32≤E := by
      have hg : 2*E=3*x^2+(y-z)^2 := by
        dsimp [E]
        linear_combination -(x-y-z)*hs
      nlinarith only [hg,hx2',sq_nonneg (y-z)]
    have hmul := mul_nonneg hx (show 0≤u-1/16 by linarith)
    nlinarith only [hm,hEsc,hmul,ha,sq_nonneg E]
  have hxBound : x^2≤9/16 := by
    have hh := mul_nonneg (show 0≤3/4-x by linarith) (show 0≤3/4+x by linarith)
    nlinarith only [hh]
  have hneg : 24+8*x^2-48*x-4*u < 0 := by linarith only [hxl,hxBound,hu]
  have hdiff : 12-12*E-E^2-48*x*u =
      12-24*x^2-4*(x^2)^2+u*(24+8*x^2-48*x-4*u) := by rw [heq]; ring
  have hf := mul_neg_of_pos_of_neg hu hneg
  nlinarith only [hm,hdiff,hf,hn]

theorem sharp_Heron (x y z : ℝ) (hs : x+y+z=0)
    (hm : 0 ≤ 12-12*(x^2+y^2+z^2)-(x^2+y^2+z^2)^2-48*x*y*z)
    (hp : 0 ≤ 12-12*(x^2+y^2+z^2)-(x^2+y^2+z^2)^2+48*x*y*z) :
    (x^2+3)^2 ≤ 12 := by
  by_cases hx : 0≤x
  · exact sharp_pos x y z hx hs hm hp
  · have hm' : 0 ≤ 12-12*((-x)^2+(-y)^2+(-z)^2)-((-x)^2+(-y)^2+(-z)^2)^2-48*(-x)*(-y)*(-z) := by
      nlinarith only [hp]
    have hp' : 0 ≤ 12-12*((-x)^2+(-y)^2+(-z)^2)-((-x)^2+(-y)^2+(-z)^2)^2+48*(-x)*(-y)*(-z) := by
      nlinarith only [hm]
    simpa only [neg_sq] using sharp_pos (-x) (-y) (-z) (by linarith) (by linarith) hm' hp'

theorem visible_dot_lt (x : ℝ) (h : (x^2+3)^2≤12) : |x| < 11/16 := by
  by_contra! hn
  have h0 := mul_nonneg (show 0≤|x|-11/16 by linarith)
    (show 0≤|x|+11/16 by positivity)
  have h1 : (121:ℝ)/256≤x^2 := by nlinarith only [h0,sq_abs x]
  have h2 := mul_nonneg (show 0≤x^2-121/256 by linarith)
    (show 0≤x^2+6+121/256 by positivity)
  nlinarith only [h,h2]

theorem shear_from_raw_diagonals (δ t u : ℝ)
    (hplus : |(t+u)/2|≤8*δ) (hminus : |(t-u)/2|≤8*δ) :
    |t|≤16*δ ∧ |u|≤16*δ := by
  obtain ⟨ha,hb⟩ := abs_le.mp hplus
  obtain ⟨hc,hd⟩ := abs_le.mp hminus
  exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩

theorem nonkernel_weight (actual proxy a δ : ℝ)
    (hδ : δ≤1/800) (ha : |actual|<11/16)
    (hproxy : |proxy-actual|≤24*δ)
    (hread : proxy=1-a/2 ∨ proxy= -(1-a/2)) : 9/16<a := by
  obtain ⟨hal,hau⟩ := abs_lt.mp ha
  obtain ⟨hpl,hpu⟩ := abs_le.mp hproxy
  rcases hread with h|h <;> linarith

theorem normalized_shear (a c s : ℝ) (ha : (9:ℝ)/16<a) (hc : (9:ℝ)/16<c)
    (hs : |s|≤16/800) : |s / Real.sqrt (a*c)| ≤ 1/24 := by
  have ap : 0<a := by linarith
  have cp : 0<c := by linarith
  have hp : Real.sqrt (a*c) > 0 := Real.sqrt_pos.2 (mul_pos ap cp)
  have sq := Real.sq_sqrt (le_of_lt (mul_pos ap cp))
  have h₁ := mul_nonneg (show 0≤a-9/16 by linarith) (show 0≤c by linarith)
  have h₂ := mul_nonneg (show 0≤c-9/16 by linarith) (show 0≤(9:ℝ)/16 by norm_num)
  have hl : 9/16≤Real.sqrt (a*c) := by
    by_contra! h
    have hh := mul_pos (show 0<9/16-Real.sqrt (a*c) by linarith)
      (show 0<9/16+Real.sqrt (a*c) by linarith)
    nlinarith only [sq,h₁,h₂,hh]
  rw [abs_div, abs_of_pos hp]
  apply (div_le_iff₀ hp).2
  linarith only [hs, hl]


theorem bell_shears (ρ σ v a b : ℝ)
    (hr : |ρ| ≤ 1/24) (hs : |σ| ≤ 1/24)
    (hv : 0 ≤ v) (hv2 : v^2 = (1-ρ^2)*(1-σ^2))
    (ha : 9/8 < a) (hb : 1 ≤ b) :
    4 < a^2+b^2+2*a*b*(ρ*σ+v) := by
  obtain ⟨rl,ru⟩ := abs_le.mp hr
  obtain ⟨sl,su⟩ := abs_le.mp hs
  have rr : ρ^2≤1/576 := by
    nlinarith only [mul_nonneg (show 0≤1/24-ρ by linarith) (show 0≤1/24+ρ by linarith)]
  have ss : σ^2≤1/576 := by
    nlinarith only [mul_nonneg (show 0≤1/24-σ by linarith) (show 0≤1/24+σ by linarith)]
  have grp : -(1:ℝ)/576 ≤ ρ*σ := by nlinarith only [sq_nonneg (ρ+σ),rr,ss]
  have grv : (575:ℝ)/576 ≤ v := by
    have h₁ := mul_nonneg (show 0≤1/576-ρ^2 by linarith) (show 0≤1-σ^2 by linarith)
    have h₂ := mul_nonneg (show 0≤1/576-σ^2 by linarith) (show 0≤(575:ℝ)/576 by norm_num)
    by_contra! h
    have hl := mul_pos (show 0<575/576-v by linarith)
      (show 0<575/576+v by linarith)
    nlinarith only [hv2,h₁,h₂,hl]
  have ab : 0≤a*b := mul_nonneg (by linarith) (by linarith)
  have hk := mul_nonneg ab (show 0≤ρ*σ+v-(574:ℝ)/576 by linarith)
  have hj : 0≤ (a-b)^2 := sq_nonneg _
  have hl := mul_pos (show 0<a+b-17/8 by linarith) (show 0<a+b+17/8 by linarith)
  nlinarith only [hk,hj,hl]

private theorem large_pair (a b c : ℝ) (ha : 1/2<a) (hb : 1/2<b) (hc : 1/2<c)
    (hs : a+b+c=3) : 1 ≤ b*c ∨ 1 ≤ c*a ∨ 1 ≤ a*b := by
  have step (u v w : ℝ) (hu : 1 ≤ u) (hv : 1/2<v) (hw : 1/2<w)
      (hs' : u+v+w=3) : 1 ≤ u*v ∨ 1 ≤ u*w := by
    by_contra! hn
    have h2 : 0 ≤ (u-1)*(2-u) := mul_nonneg (by linarith) (by linarith)
    have h3 : u*v+u*w=u*(3-u) := by linear_combination u*hs'
    nlinarith only [h2,h3,hn.1,hn.2]
  by_cases ia : 1 ≤ a
  · rcases step a b c ia hb hc hs with k|k
    · exact Or.inr (Or.inr k)
    · exact Or.inr (Or.inl (by simpa [mul_comm] using k))
  by_cases ib : 1 ≤ b
  · rcases step b c a ib hc ha (by linarith) with k|k
    · exact Or.inl k
    · exact Or.inr (Or.inr (by simpa [mul_comm] using k))
  have ic : 1 ≤ c := by linarith
  rcases step c a b ic ha hb (by linarith) with k|k
  · exact Or.inr (Or.inl k)
  · exact Or.inl (by simpa [mul_comm] using k)

def TwoModeCap (x r s ρ σ : ℝ) : Prop :=
  ∃ a b v : ℝ, 0≤a ∧ 0≤b ∧ 0≤v ∧ a^2=x*(3-x) ∧ b^2=r*s ∧
    v^2=(1-ρ^2)*(1-σ^2) ∧ a^2+b^2+2*a*b*(ρ*σ+v)≤4

private theorem cap_false (x r s ρ σ : ℝ) (hx : 9/16<x) (hx' : 9/16<3-x)
    (hrs : 1≤r*s) (hr : |ρ|≤1/24) (hs : |σ|≤1/24) (h : TwoModeCap x r s ρ σ) :
    False := by
  obtain ⟨a,b,v,ha,hb,hv,ha2,hb2,hv2,hcap⟩ := h
  have hp := mul_pos (show 0<x-9/16 by linarith) (show 0<3-x-9/16 by linarith)
  have ha' : 9/8<a := by
    by_contra! hn
    have hq := mul_nonneg (show 0≤9/8-a by linarith) (show 0≤9/8+a by linarith)
    nlinarith only [hp,hq,ha2]
  have hb' : 1≤b := by
    by_contra! hn
    have hq := mul_pos (show 0<1-b by linarith) (show 0<1+b by linarith)
    nlinarith only [hq,hb2,hrs]
  exact (not_lt_of_ge hcap) (bell_shears ρ σ v a b hr hs hv hv2 ha' hb')

/-- The three sectors may have distinct signed shears. The cap is on the
actual two-mode squared nuclear norm, not its diagonal surrogate. -/
theorem robust_kernel_chart (x y z r s t ρ₀ σ₀ ρ₁ σ₁ ρ₂ σ₂ : ℝ)
    (hx : 9/16<x) (hx' : 9/16<3-x)
    (hy : 9/16<y) (hy' : 9/16<3-y)
    (hz : 9/16<z) (hz' : 9/16<3-z)
    (hr : 1/2<r) (hs : 1/2<s) (ht : 1/2<t) (hSum : r+s+t=3)
    (g₀ : |ρ₀|≤1/24 ∧ |σ₀|≤1/24)
    (g₁ : |ρ₁|≤1/24 ∧ |σ₁|≤1/24)
    (g₂ : |ρ₂|≤1/24 ∧ |σ₂|≤1/24)
    (b₀ : TwoModeCap x s t ρ₀ σ₀) (b₁ : TwoModeCap y t r ρ₁ σ₁)
    (b₂ : TwoModeCap z r s ρ₂ σ₂) : False := by
  rcases large_pair r s t hr hs ht hSum with h|h|h
  · exact cap_false x s t ρ₀ σ₀ hx hx' h g₀.1 g₀.2 b₀
  · exact cap_false y t r ρ₁ σ₁ hy hy' h g₁.1 g₁.2 b₁
  · exact cap_false z r s ρ₂ σ₂ hz hz' h g₂.1 g₂.2 b₂


/-- The exact squared nuclear norm formula for the two shared columns,
given their trace and Gram determinant factors. -/
theorem shared_pair_adapter
    (a c d f u w A B R S W trace det : ℝ)
    (hA : A^2=a*d) (hB : B^2=c*f)
    (hu : u*w=A*B*R*S)
    (hdet : det=(a*c-u^2)*(d*f-w^2))
    (hρ : u^2=a*c*R^2) (hσ : w^2=d*f*S^2)
    (htrace : trace=a*d+c*f+2*u*w)
    (hW : W^2=(1-R^2)*(1-S^2))
    (ha : 0≤A) (hb : 0≤B) (hv : 0≤W) :
    trace+2*Real.sqrt det=A^2+B^2+2*A*B*(R*S+W) := by
  have hsquare : (A*B*W)^2=det := by
    rw [mul_pow,mul_pow,hA,hB,hW,hdet,hρ,hσ]
    ring
  have hroot : Real.sqrt det=A*B*W := by
    rw [← hsquare,Real.sqrt_sq (mul_nonneg (mul_nonneg ha hb) hv)]
  rw [hroot,htrace]
  linear_combination -hA-hB+2*hu

/-- Split the raw-to-proxy error at the full Hadamard-rotated Gram.
The original input is a raw physical dot, not a diagonal proxy. -/
theorem proxy_dot_bound (actual rotated proxy δ : ℝ)
    (h₁ : |rotated-actual|≤8*δ) (h₂ : |proxy-rotated|≤16*δ) :
    |proxy-actual|≤24*δ := by
  obtain ⟨a,b⟩ := abs_le.mp h₁
  obtain ⟨c,d⟩ := abs_le.mp h₂
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- At the exact kernel frame the two shears vanish. This is a consequence
of unit diagonals and needs no commutation assumption. -/
theorem exact_frame_kills_shear (t u : ℝ)
    (a : (t+u)/2=0) (b : (t-u)/2=0) : t=0 ∧ u=0 := by
  exact ⟨by linarith, by linarith⟩

end D5.S3.Quantum.FourierCircuit.NearHadamardBell

#print axioms D5.S3.Quantum.FourierCircuit.NearHadamardBell.sharp_Heron
#print axioms D5.S3.Quantum.FourierCircuit.NearHadamardBell.visible_dot_lt
#print axioms D5.S3.Quantum.FourierCircuit.NearHadamardBell.shear_from_raw_diagonals
#print axioms D5.S3.Quantum.FourierCircuit.NearHadamardBell.nonkernel_weight
#print axioms D5.S3.Quantum.FourierCircuit.NearHadamardBell.normalized_shear
#print axioms D5.S3.Quantum.FourierCircuit.NearHadamardBell.bell_shears
#print axioms D5.S3.Quantum.FourierCircuit.NearHadamardBell.robust_kernel_chart
#print axioms D5.S3.Quantum.FourierCircuit.NearHadamardBell.shared_pair_adapter
