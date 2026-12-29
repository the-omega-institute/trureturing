/- GID: D5/S3/Quantum/FourierCircuit/KramersResidualPhaseRigidity
   generality: G
   mirror-B: D5/B/S3/Quantum/FourierCircuit/KramersResidualPhaseRigidity
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: [mathlib/module/Mathlib.Basic.Complex.Basic, mathlib/module/Mathlib.Tactic.Ring, mathlib/module/Mathlib.Tactic.Linarith, mathlib/module/Mathlib.Tactic.LinearCombination]
   utility: none
   digest: Exact uniqueness of a common tensor residual phase, including the degenerate opposite-cube case. -/
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open scoped ComplexConjugate

namespace D5.S3.Quantum.FourierCircuit.KramersResidualPhaseRigidity

private theorem normSq_cube (z : ℂ) : Complex.normSq (z^3)=Complex.normSq z^3 := by
  simp [pow_succ,Complex.normSq_mul]

private theorem weighted_minor (U V : ℂ) :
    ((Complex.normSq U*Complex.normSq V : ℝ) : ℂ)*(U-V)^3 =
      ((Complex.normSq U*Complex.normSq V : ℝ) : ℂ)*(U^3-V^3) -
      3*(Complex.normSq V : ℂ)*U^3*conj (U*conj V) +
      3*(Complex.normSq U : ℂ)*V^3*(U*conj V) := by
  simp only [Complex.ofReal_mul,← Complex.mul_conj,map_mul,Complex.conj_conj]
  ring

private theorem minor_residual_unique (U V U' V' : ℂ) (tau : ℝ)
    (hU : U≠0) (hV : V≠0)
    (huc : U^3=U'^3) (hvc : V^3=V'^3)
    (hun : Complex.normSq U=Complex.normSq U') (hvn : Complex.normSq V=Complex.normSq V')
    (hpc : (U-V)^3=(U'-V')^3)
    (hpn : Complex.normSq (U-V)=Complex.normSq (U'-V'))
    (hIm : ((U-V)^3).im=tau)
    (hpos : 0 < (U^3).im*tau) :
    U*conj V=U'*conj V' := by
  let u := Complex.normSq U
  let v := Complex.normSq V
  let X := U*conj V
  let X' := U'*conj V'
  have hu : 0<u := Complex.normSq_pos.mpr hU
  have hv : 0<v := Complex.normSq_pos.mpr hV
  have hnorm : Complex.normSq X=Complex.normSq X' := by
    simp [X,X',Complex.normSq_mul,Complex.normSq_conj,hun,hvn]
  have hre : X.re=X'.re := by
    rw [Complex.normSq_sub,Complex.normSq_sub,←hun,←hvn] at hpn
    exact (by dsimp [X,X']; linarith)
  have hident := weighted_minor U V
  have hident' := weighted_minor U' V'
  rw [←hun,←hvn,←huc,←hvc,←hpc] at hident'
  change ((u*v : ℝ) : ℂ)*(U-V)^3 =
    ((u*v : ℝ) : ℂ)*(U^3-V^3)-3*(v:ℂ)*U^3*conj X+3*(u:ℂ)*V^3*X at hident
  change ((u*v : ℝ) : ℂ)*(U-V)^3 =
    ((u*v : ℝ) : ℂ)*(U^3-V^3)-3*(v:ℂ)*U^3*conj X'+3*(u:ℂ)*V^3*X' at hident'
  have hcc : conj X'-conj X=X-X' := by
    apply Complex.ext <;> simp [Complex.sub_re,Complex.sub_im,Complex.conj_re,Complex.conj_im,hre]; ring
  have hd : 3*(v:ℂ)*U^3*(conj X'-conj X)+3*(u:ℂ)*V^3*(X-X')=0 := by
    linear_combination -hident+hident'
  rw [hcc] at hd
  have hzero : ((v:ℂ)*U^3+(u:ℂ)*V^3)*(X-X')=0 := by
    linear_combination hd/3
  change X=X'
  by_contra hneq
  have hz : X-X'≠0 := sub_ne_zero.mpr hneq
  have hcoef := (mul_eq_zero.mp hzero).resolve_right hz
  have hcoef' : (v:ℂ)*U^3=-((u:ℂ)*V^3) := by linear_combination hcoef
  have hn := congrArg Complex.normSq hcoef'
  simp only [Complex.normSq_mul,Complex.normSq_neg,Complex.normSq_ofReal,normSq_cube] at hn
  change (v*v)*u^3=(u*u)*v^3 at hn
  have hfac : u^2*v^2*(u-v)=0 := by linear_combination hn
  have huv : u=v := by
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (pow_ne_zero 2 hu.ne') (pow_ne_zero 2 hv.ne')))
  rw [←huv] at hcoef
  have hcoef2 : (u:ℂ)*(U^3+V^3)=0 := by linear_combination hcoef
  have huc0 : (u:ℂ)≠0 := by exact_mod_cast hu.ne'
  have hsumcube : U^3+V^3=0 := (mul_eq_zero.mp hcoef2).resolve_left huc0
  have hVu : V^3=-U^3 := by linear_combination hsumcube
  have hXcube : X^3=-(u^3:ℝ) := by
    dsimp [X]
    rw [mul_pow,← map_pow,hVu,map_neg]
    rw [mul_neg,Complex.mul_conj,normSq_cube]
  have hXnorm : Complex.normSq X=u^2 := by
    simp [X,Complex.normSq_mul,Complex.normSq_conj,pow_two,u,v,←huv]
  have himEq : X.im^2=X'.im^2 := by
    simp only [Complex.normSq_apply] at hnorm
    rw [hre] at hnorm
    nlinarith only [hnorm]
  have hi : X.im≠0 := by
    intro h
    have h' : X'.im=0 := by rw [h,zero_pow (by decide : (2:ℕ)≠0)] at himEq; nlinarith
    apply hneq
    apply Complex.ext
    · exact hre
    · rw [h,h']
  have hreal := congrArg Complex.re hXcube
  have himag := congrArg Complex.im hXcube
  simp only [pow_succ,pow_zero,one_mul,Complex.mul_re,Complex.mul_im,
    Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,neg_zero] at hreal himag
  have hshape0 : (X.im^2-3*X.re^2)*X.im=0 := by linear_combination -himag
  have hshape : X.im^2-3*X.re^2=0 := (mul_eq_zero.mp hshape0).resolve_right hi
  have hr2 : 4*X.re^2=u^2 := by
    simp [Complex.normSq_apply] at hXnorm
    nlinarith only [hXnorm,hshape]
  have hprod : (2*X.re-u)*(2*X.re+u)=0 := by linear_combination hr2
  have hreal' : X.re^3-3*X.re*X.im^2= -u^3 := by linear_combination hreal
  have hcubeR : 8*X.re^3=u^3 := by linear_combination -hreal'-3*X.re*hshape
  have hr : X.re=u/2 := by
    rcases mul_eq_zero.mp hprod with hh|hh
    · linarith
    · have hneg : X.re= -u/2 := by linarith
      rw [hneg] at hcubeR
      nlinarith only [hcubeR,pow_pos hu 3]
  have hsumX : X+conj X=(u:ℂ) := by
    apply Complex.ext <;> simp [Complex.add_re,Complex.add_im,Complex.conj_re,Complex.conj_im,hr]
  have hfinal : ((u*u : ℝ) : ℂ)*((U-V)^3+U^3)=0 := by
    rw [←huv,hVu] at hident
    push_cast at hident ⊢
    linear_combination hident-3*(u:ℂ)*U^3*hsumX
  have hnon : ((u*u:ℝ):ℂ)≠0 := by exact_mod_cast mul_ne_zero hu.ne' hu.ne'
  have hf := congrArg Complex.im ((mul_eq_zero.mp hfinal).resolve_left hnon)
  simp only [Complex.add_im,Complex.zero_im,hIm] at hf
  have hnegIm : (U^3).im= -tau := by linarith
  rw [hnegIm] at hpos
  nlinarith [sq_nonneg tau]

/-- Actual independent-triple coefficient data give a unique residual
phase after equality of the four individual cubes and magnitudes and
of the complex minor cubed. The latter and the minor norm are
reconstructed from the five oriented moments in the written argument. -/
theorem coefficient_residual_unique (A B C D A' B' C' D' : ℂ) (tau : ℝ)
    (hA : A≠0) (hB : B≠0) (hC : C≠0) (hD : D≠0)
    (hcA : A^3=A'^3) (hcB : B^3=B'^3) (hcC : C^3=C'^3) (hcD : D^3=D'^3)
    (hnA : Complex.normSq A=Complex.normSq A') (hnB : Complex.normSq B=Complex.normSq B')
    (hnC : Complex.normSq C=Complex.normSq C') (hnD : Complex.normSq D=Complex.normSq D')
    (htau : tau≠0) (hAi : (A^3).im=tau) (hCi : (C^3).im= -tau)
    (hprod : 0<(A^3).re+(C^3).re)
    (hpc : (A*conj C-B*conj D)^3=(A'*conj C'-B'*conj D')^3)
    (hpn : Complex.normSq (A*conj C-B*conj D)=Complex.normSq (A'*conj C'-B'*conj D'))
    (hpim : ((A*conj C-B*conj D)^3).im=tau) :
    A*D*conj (B*C)=A'*D'*conj (B'*C') := by
  have hU : A*conj C≠0 := mul_ne_zero hA (by simpa using hC)
  have hV : B*conj D≠0 := mul_ne_zero hB (by simpa using hD)
  have huc : (A*conj C)^3=(A'*conj C')^3 := by rw [mul_pow,mul_pow,←map_pow,←map_pow,hcA,hcC]
  have hvc : (B*conj D)^3=(B'*conj D')^3 := by rw [mul_pow,mul_pow,←map_pow,←map_pow,hcB,hcD]
  have hun : Complex.normSq (A*conj C)=Complex.normSq (A'*conj C') := by simp [Complex.normSq_mul,Complex.normSq_conj,hnA,hnC]
  have hvn : Complex.normSq (B*conj D)=Complex.normSq (B'*conj D') := by simp [Complex.normSq_mul,Complex.normSq_conj,hnB,hnD]
  have hImU : ((A*conj C)^3).im=tau*((A^3).re+(C^3).re) := by
    rw [mul_pow,←map_pow,Complex.mul_im,Complex.conj_re,Complex.conj_im,hAi,hCi]
    ring
  have hpos : 0<((A*conj C)^3).im*tau := by
    rw [hImU]
    have h := mul_pos hprod (sq_pos_of_ne_zero htau)
    nlinarith
  have hr := minor_residual_unique (A*conj C) (B*conj D) (A'*conj C') (B'*conj D') tau
    hU hV huc hvc hun hvn hpc hpn hpim hpos
  simp only [map_mul,Complex.conj_conj] at hr ⊢
  linear_combination hr

end D5.S3.Quantum.FourierCircuit.KramersResidualPhaseRigidity
