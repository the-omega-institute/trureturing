/- GID: D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeCubic
   generality: I
   mirror-B: D5/B/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeCubic
   mirror-E: none(waiver:fixed-original-four-source-chart)
   anchors: []
   utility: none
   digest: Physical companion energy bounds imply a cubic lower loss near balance. -/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators ComplexConjugate

namespace D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeCubic

abbrev F := Fin 4
abbrev Mat := F → F → ℂ
local notation "cc" => starRingEnd ℂ

noncomputable section
def phase : F → ℂ := ![1,Complex.I,-1,-Complex.I]
def source (b : ℝ) (i j : F) : ℂ := ((1-b:ℝ):ℂ)+(b:ℂ)*phase i*cc (phase j)
def comp (a d : F → ℂ) (i j : F) : ℂ := cc (a i)*(a j)+cc (d i)*(d j)
def calibrated (b t : ℝ) (C : Mat) (i j : F) : ℂ :=
  2*source b i j^2*C i j - (if i=j then 1 else 0) - ((1-t:ℝ):ℂ)
def test (A : Mat) (z : F → ℂ) : ℂ :=
  ∑ i:F, ∑ j:F, cc (z i)*A i j*z j
def Positive (A : Mat) : Prop := ∀ z, 0 ≤ (test A z).re

def physical (b t : ℝ) : Prop :=
  ∃ a d : F → ℂ, (∀ i,comp a d i i=1) ∧ Positive (calibrated b t (comp a d))

def axis : F → ℂ := ![1,-1,1,-1]

def energy (a d z : F → ℂ) : ℝ :=
  let x := ∑ i:F, z i*a i
  let y := ∑ i:F, z i*d i
  x.re^2 + x.im^2 + y.re^2 + y.im^2

private theorem energy_nonneg (a d z : F → ℂ) : 0≤energy a d z := by
  unfold energy
  positivity

private theorem test_comp (a d z : F → ℂ) :
    (test (comp a d) z).re = energy a d z := by
  have h : test (comp a d) z =
      cc (∑ i:F, z i*a i)*(∑ i:F,z i*a i) +
      cc (∑ i:F,z i*d i)*(∑ i:F,z i*d i) := by
    simp only [test,comp,map_sum,map_mul,Finset.sum_mul_sum, ←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [h]
  simp only [energy,Complex.add_re,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

private theorem mass_total (a d : F → ℂ) (h : ∀ i, comp a d i i = 1) :
    energy a d (fun _ => 1) + energy a d axis + energy a d phase +
      energy a d (fun i => cc (phase i)) = 16 := by
  have hd (i : F) : (a i).re^2+(a i).im^2+(d i).re^2+(d i).im^2=1 := by
    have hi := congrArg Complex.re (h i)
    simp [comp,Complex.add_re,Complex.mul_re,Complex.conj_re,Complex.conj_im] at hi
    nlinarith only [hi]
  have eq : energy a d (fun _ => 1) + energy a d axis + energy a d phase +
      energy a d (fun i => cc (phase i)) =
      4 * ∑ i:F, ((a i).re^2+(a i).im^2+(d i).re^2+(d i).im^2) := by
    simp [energy,Fin.sum_univ_four,axis,phase,Complex.add_re,Complex.add_im,Complex.mul_re,
      Complex.mul_im,Complex.conj_re,Complex.conj_im]
    ring
  rw [eq]
  simp [hd]
  norm_num

private theorem psd_constant (b t : ℝ) (C : Mat) (hp : Positive (calibrated b t C)) :
    (5/4-t)*16 ≤
      2*(1-b)^2*(test C (fun _ => 1)).re +
        4*b*(1-b)*(test C (fun i => cc (phase i))).re + 2*b^2*(test C axis).re := by
  have h := hp (fun _ => 1)
  have he : (test (calibrated b t C) (fun _ => 1)).re =
      2*(1-b)^2*(test C (fun _ => 1)).re +
        4*b*(1-b)*(test C (fun i => cc (phase i))).re + 2*b^2*(test C axis).re - (5/4-t)*16 := by
    simp [test, calibrated, source, Fin.sum_univ_four, phase, axis, Complex.add_re,
      Complex.mul_re, Complex.sub_re, Complex.add_im, Complex.mul_im, Complex.sub_im,
      Complex.conj_re, Complex.conj_im, pow_two]
    ring
  rw [he] at h
  linarith

private theorem psd_alternating (b t : ℝ) (C : Mat) (hp : Positive (calibrated b t C)) :
    4 ≤ 2*(1-b)^2*(test C axis).re +
        4*b*(1-b)*(test C phase).re + 2*b^2*(test C (fun _ => 1)).re := by
  have h := hp axis
  have he : (test (calibrated b t C) axis).re =
      2*(1-b)^2*(test C axis).re +
        4*b*(1-b)*(test C phase).re +
        2*b^2*(test C (fun _ => 1)).re - 4 := by
    simp [test, calibrated, source, Fin.sum_univ_four, phase, axis, Complex.add_re,
      Complex.mul_re, Complex.sub_re, Complex.add_im, Complex.mul_im, Complex.sub_im,
      Complex.conj_re, Complex.conj_im, pow_two]
    ring
  rw [he] at h
  linarith

private theorem scalar_bound (s p t : ℝ) (hs : 0≤s) (hs' : s≤1/4)
    (h0 : 5/4-t≤(1-s^2)*(1-p)+(1+s)^2/2*p)
    (h02 : 3/2-t≤(1-s^2)*(1-p)+(1+s^2)*p) :
    1/2-s^3*(2-s)/(1-s)^2≤t := by
  let A := (1-s)^2/2
  let root := 1/(4*A)
  have ha : 0<A := div_pos (sq_pos_of_pos (by linarith)) (by norm_num)
  have hroot : 4*A*root=1 := by dsimp [root]; field_simp
  have hslope : 0 ≤ 1-s^2-(1+s)^2/2 := by
    have a : 0≤(1/4-s)*(1/4+s) := mul_nonneg (by linarith) (by linarith)
    nlinarith only [a,hs']
  have bound : 1/2+s^2-2*s^2*root≤t := by
    by_cases hpr : p≤root
    · have z := mul_le_mul_of_nonneg_left hpr (sq_nonneg s)
      nlinarith only [z,h02]
    · have z := mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge hpr)) hslope
      dsimp [A] at hroot
      nlinarith only [h0,z,hroot]
  have he : 1/2+s^2-2*s^2*root=1/2-s^3*(2-s)/(1-s)^2 := by
    have hh : 1-s≠0 := by linarith
    dsimp [root,A]
    field_simp
    ring
  rwa [he] at bound

/-- The original physical PSD forces the negative side of the threshold deviation
to be at most cubic in imbalance. No invariance or rank transfer is assumed. -/
theorem physical_cubic_lower (b t : ℝ) (hl : 3/8≤b) (hu : b≤5/8)
    (hp : physical b t) :
    let s := |1-2*b|
    1/2-s^3*(2-s)/(1-s)^2≤t := by
  dsimp only
  obtain ⟨a,d,hn,hps⟩ := hp
  let e0 := energy a d (fun _ => 1)
  let e2 := energy a d axis
  let e1 := energy a d phase
  let e3 := energy a d (fun i => cc (phase i))
  let s := |1-2*b|
  have hs : 0≤s := abs_nonneg _
  have hs' : s≤1/4 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hs2 : s^2=(1-2*b)^2 := sq_abs _
  have hbound : s≥(1-2*b) := le_abs_self _
  have hbound' : s≥(2*b-1) := by
    dsimp [s]
    linarith only [neg_le_abs (1-2*b)]
  have hA : 2*(1-b)^2≤(1+s)^2/2 := by
    have z := mul_nonneg (show 0≤(1+s)-2*(1-b) by linarith)
      (show 0≤(1+s)+2*(1-b) by linarith)
    nlinarith only [z]
  have hB : 2*b^2≤(1+s)^2/2 := by
    have z := mul_nonneg (show 0≤(1+s)-2*b by linarith)
      (show 0≤(1+s)+2*b by linarith)
    nlinarith only [z]
  have h0 := psd_constant b t _ hps
  have h2 := psd_alternating b t _ hps
  simp only [test_comp] at h0 h2
  change (5/4-t)*16 ≤ 2*(1-b)^2*e0+4*b*(1-b)*e3+2*b^2*e2 at h0
  change 4 ≤ 2*(1-b)^2*e2+4*b*(1-b)*e1+2*b^2*e0 at h2
  have n0 : 0≤e0 := energy_nonneg ..
  have n2 : 0≤e2 := energy_nonneg ..
  have he : e0+e2+e1+e3=16 := mass_total a d hn
  have hA0 := mul_le_mul_of_nonneg_right hA n0
  have hB2 := mul_le_mul_of_nonneg_right hB n2
  have hq : 4*b*(1-b)=1-s^2 := by rw [hs2]; ring
  have hq0 : 0≤4*b*(1-b) := mul_nonneg (by linarith) (by linarith)
  have hz := mul_nonneg hq0 (show 0≤e1 from energy_nonneg ..)
  rw [hq] at h0 h2 hz
  have hsum : 2*(1-b)^2+2*b^2=1+s^2 := by rw [hs2]; ring
  apply scalar_bound s ((e0+e2)/16) t hs hs'
  · have hh := congrArg (fun x : ℝ => (1-s^2)*x) he
    nlinarith only [h0,hA0,hB2,hz,hh]
  · have hh := congrArg (fun x : ℝ => (1-s^2)*x) he
    have hi := congrArg (fun x : ℝ => x*(e0+e2)) hsum
    nlinarith only [h0,h2,hh,hi]

end
end D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeCubic

#print axioms D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeCubic.physical_cubic_lower
