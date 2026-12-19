/- GID: D5/S3/Quantum/FourierCircuit/NearHadamardBell
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/NearHadamardBell
   mirror-E: none(waiver:explicit-physical-kernel-frame-neighborhood)
   anchors: []
   utility: none
   digest: Sharp paired Heron bounds and Walsh shear recovery give a two-mode Bell obstruction robust to noncommuting Gram perturbations. -/
import D5.S3.Quantum.FourierCircuit.PairedHeronKernelParity
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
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

/-- The first coordinate of a paired-Heron edge lies inside the rational cap. -/
theorem paired_heron_abs_lt (x y z : ℝ)
    (h : PairedHeronKernelParity.PairHeron x y z) : |x| < 11/16 :=
  visible_dot_lt x (sharp_Heron x y z h.1 h.2.1 h.2.2)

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

/-- The scalar readout of a nonkernel weight in the Hadamard comparison. -/
structure VisibleWeight (δ a : ℝ) where
  actual : ℝ
  other₁ : ℝ
  other₂ : ℝ
  rotated : ℝ
  proxy : ℝ
  heron : PairedHeronKernelParity.PairHeron actual other₁ other₂
  rawError : |rotated - actual| ≤ 8 * δ
  shearError : |proxy - rotated| ≤ 16 * δ
  signedReadout : proxy = 1 - a/2 ∨ proxy = -(1 - a/2)

private theorem VisibleWeight.lower {δ a : ℝ}
    (w : VisibleWeight δ a) (hδ : δ ≤ 1/800) : 9/16 < a :=
  nonkernel_weight w.actual w.proxy a δ hδ
    (paired_heron_abs_lt _ _ _ w.heron)
    (proxy_dot_bound _ _ _ _ w.rawError w.shearError) w.signedReadout

open Matrix

/-- Two shared modes of two real symmetric sector Grams. -/
def modeGram (a c u : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![a, u; u, c]

/-- The norm cap on the actual two-mode Gram product is a valid scalar cap
with the signed correlations of the two Gram factors. -/
theorem modeGram_twoModeCap
    (x r s u w : ℝ)
    (hx : 0 < x) (hx' : 0 < 3-x) (hr : 0 < r) (hs : 0 < s)
    (hP : 0 ≤ (modeGram x r u).det)
    (hQ : 0 ≤ (modeGram (3-x) s w).det)
    (hcap : (modeGram x r u * modeGram (3-x) s w).trace +
      2 * Real.sqrt (modeGram x r u * modeGram (3-x) s w).det ≤ 4) :
    TwoModeCap x r s (u / Real.sqrt (x*r)) (w / Real.sqrt ((3-x)*s)) := by
  let R := u / Real.sqrt (x*r)
  let S := w / Real.sqrt ((3-x)*s)
  have sqR := Real.sq_sqrt (mul_pos hx hr).le
  have sqS := Real.sq_sqrt (mul_pos hx' hs).le
  have sqA := Real.sq_sqrt (mul_pos hx hx').le
  have sqB := Real.sq_sqrt (mul_pos hr hs).le
  have neqR := (Real.sqrt_pos.2 (mul_pos hx hr)).ne'
  have neqS := (Real.sqrt_pos.2 (mul_pos hx' hs)).ne'
  have hR : u^2 = x*r*R^2 := by
    rw [← sqR]
    dsimp only [R]
    field_simp
  have hS : w^2 = (3-x)*s*S^2 := by
    rw [← sqS]
    dsimp only [S]
    field_simp
  have hP' : 0 ≤ x*r-u^2 := by simpa [modeGram, Matrix.det_fin_two, pow_two] using hP
  have hQ' : 0 ≤ (3-x)*s-w^2 := by simpa [modeGram, Matrix.det_fin_two, pow_two] using hQ
  have hRR : 0 ≤ 1-R^2 := by
    apply nonneg_of_mul_nonneg_right _ (mul_pos hx hr)
    nlinarith only [hP', hR]
  have hSS : 0 ≤ 1-S^2 := by
    apply nonneg_of_mul_nonneg_right _ (mul_pos hx' hs)
    nlinarith only [hQ', hS]
  let A := Real.sqrt (x*(3-x))
  let B := Real.sqrt (r*s)
  let W := Real.sqrt ((1-R^2)*(1-S^2))
  have sqW := Real.sq_sqrt (mul_nonneg hRR hSS)
  have hm : A*B = Real.sqrt (x*r) * Real.sqrt ((3-x)*s) := by
    dsimp only [A, B]
    rw [← Real.sqrt_mul (mul_pos hx hx').le, ← Real.sqrt_mul (mul_pos hx hr).le]
    congr 1
    ring
  have huw : u*w = A*B*R*S := by
    rw [hm]
    dsimp only [R, S]
    field_simp
  have hdet : (modeGram x r u * modeGram (3-x) s w).det =
      (x*r-u^2)*((3-x)*s-w^2) := by
    rw [Matrix.det_mul]
    simp [modeGram, Matrix.det_fin_two, pow_two]
  have htrace : (modeGram x r u * modeGram (3-x) s w).trace =
      x*(3-x)+r*s+2*u*w := by
    simp [modeGram, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  refine ⟨A, B, W, hA, hB, hW, sqA, sqB, sqW, ?_⟩
  rw [← shared_pair_adapter x r (3-x) s u w A B R S W _ _
    sqA sqB huw hdet hR hS htrace sqW hA hB hW]
  exact hcap

private theorem cap_with_readouts
    (δ x r s u w u' w' : ℝ) (hδ : δ ≤ 1/800)
    (hx : 9/16 < x) (hx' : 9/16 < 3-x) (hr : 9/16 < r) (hs : 9/16 < s)
    (hup : |(u+u')/2| ≤ 8*δ) (hum : |(u-u')/2| ≤ 8*δ)
    (hwp : |(w+w')/2| ≤ 8*δ) (hwm : |(w-w')/2| ≤ 8*δ)
    (hP : 0 ≤ (modeGram x r u).det)
    (hQ : 0 ≤ (modeGram (3-x) s w).det)
    (hcap : (modeGram x r u * modeGram (3-x) s w).trace +
      2 * Real.sqrt (modeGram x r u * modeGram (3-x) s w).det ≤ 4) :
    (|u / Real.sqrt (x*r)| ≤ 1/24 ∧ |w / Real.sqrt ((3-x)*s)| ≤ 1/24) ∧
      TwoModeCap x r s (u / Real.sqrt (x*r)) (w / Real.sqrt ((3-x)*s)) := by
  have eu := (shear_from_raw_diagonals δ u u' hup hum).1
  have ew := (shear_from_raw_diagonals δ w w' hwp hwm).1
  exact ⟨⟨normalized_shear x r u hx hr (by linarith),
    normalized_shear (3-x) s w hx' hs (by linarith)⟩,
    modeGram_twoModeCap x r s u w (by linarith) (by linarith)
      (by linarith) (by linarith) hP hQ hcap⟩

/-- Pairwise observations of the shears and the cap on the two-mode trace
and determinant. The two sign readouts bound the selected shear. -/
structure PairReadouts (δ x r s : ℝ) where
  u : ℝ
  w : ℝ
  otherU : ℝ
  otherW : ℝ
  uPlus : |(u+otherU)/2| ≤ 8*δ
  uMinus : |(u-otherU)/2| ≤ 8*δ
  wPlus : |(w+otherW)/2| ≤ 8*δ
  wMinus : |(w-otherW)/2| ≤ 8*δ
  detLeft : 0 ≤ (modeGram x r u).det
  detRight : 0 ≤ (modeGram (3-x) s w).det
  cap : (modeGram x r u * modeGram (3-x) s w).trace +
    2 * Real.sqrt (modeGram x r u * modeGram (3-x) s w).det ≤ 4

/-- Three literal two-mode Gram caps contradict paired-Heron and signed
diagonal comparison data in the scalar near-Hadamard chart. -/
theorem near_hadamard_readout_obstruction (δ x y z r s t : ℝ) (hδ : δ ≤ 1/800)
    (hx : VisibleWeight δ x) (hx' : VisibleWeight δ (3-x))
    (hy : VisibleWeight δ y) (hy' : VisibleWeight δ (3-y))
    (hz : VisibleWeight δ z) (hz' : VisibleWeight δ (3-z))
    (hr : VisibleWeight δ r) (hs : VisibleWeight δ s) (ht : VisibleWeight δ t)
    (hSum : r+s+t=3)
    (P : PairReadouts δ x s t) (Q : PairReadouts δ y t r)
    (T : PairReadouts δ z r s) : False := by
  have p := cap_with_readouts δ x s t _ _ _ _ hδ (hx.lower hδ) (hx'.lower hδ)
    (hs.lower hδ) (ht.lower hδ) P.uPlus P.uMinus P.wPlus P.wMinus P.detLeft P.detRight P.cap
  have q := cap_with_readouts δ y t r _ _ _ _ hδ (hy.lower hδ) (hy'.lower hδ)
    (ht.lower hδ) (hr.lower hδ) Q.uPlus Q.uMinus Q.wPlus Q.wMinus Q.detLeft Q.detRight Q.cap
  have t' := cap_with_readouts δ z r s _ _ _ _ hδ (hz.lower hδ) (hz'.lower hδ)
    (hr.lower hδ) (hs.lower hδ) T.uPlus T.uMinus T.wPlus T.wMinus T.detLeft T.detRight T.cap
  exact robust_kernel_chart x y z r s t _ _ _ _ _ _
    (hx.lower hδ) (hx'.lower hδ) (hy.lower hδ) (hy'.lower hδ) (hz.lower hδ) (hz'.lower hδ)
    (by have := hr.lower hδ; linarith) (by have := hs.lower hδ; linarith)
    (by have := ht.lower hδ; linarith) hSum p.1 q.1 t'.1 p.2 q.2 t'.2

end D5.S3.Quantum.FourierCircuit.NearHadamardBell

#print axioms D5.S3.Quantum.FourierCircuit.NearHadamardBell.sharp_Heron
#print axioms D5.S3.Quantum.FourierCircuit.NearHadamardBell.visible_dot_lt
#print axioms D5.S3.Quantum.FourierCircuit.NearHadamardBell.shear_from_raw_diagonals
#print axioms D5.S3.Quantum.FourierCircuit.NearHadamardBell.nonkernel_weight
#print axioms D5.S3.Quantum.FourierCircuit.NearHadamardBell.normalized_shear
#print axioms D5.S3.Quantum.FourierCircuit.NearHadamardBell.bell_shears
#print axioms D5.S3.Quantum.FourierCircuit.NearHadamardBell.robust_kernel_chart
#print axioms D5.S3.Quantum.FourierCircuit.NearHadamardBell.shared_pair_adapter
