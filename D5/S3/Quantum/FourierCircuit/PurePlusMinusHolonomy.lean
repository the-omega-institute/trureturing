/- GID: D5/S3/Quantum/FourierCircuit/PurePlusMinusHolonomy
   generality: G
   mirror-B: D5/B/S3/Quantum/FourierCircuit/PurePlusMinusHolonomy
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Literal minus quaternion overlap gates forced by the pure-plus orientation chart cannot obey the cyclic product identity. -/
import Mathlib.Algebra.Quaternion
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false
open scoped Quaternion
namespace D5.S3.Quantum.FourierCircuit.PurePlusMinusHolonomy

-- Here x,y are the actual imaginary scalar and real J components of
-- the cyclic plus quaternion, with masses x^2=1/60 and y^2=1/15.
private theorem component_squares (x y : ℝ) (q : ℍ[ℝ])
    (hx : x^2=1/60) (hy : y^2=1/15)
    (hscalar : q.re^2+q.imI^2=2/5) (hvector : q.imJ^2+q.imK^2=3/5)
    (hcross : q.re/2+x*q.imI=0) (hcrossJ : y*q.imJ=0) :
    q.re= -2*x*q.imI ∧ q.re^2=1/40 ∧ q.imI^2=3/8 ∧
      q.imJ=0 ∧ q.imK^2=3/5 := by
  have hyne : y≠0 := by
    intro h
    rw [h] at hy
    norm_num at hy
  have hJ : q.imJ=0 := (mul_eq_zero.mp hcrossJ).resolve_left hyne
  have hr : q.re= -2*x*q.imI := by linarith only [hcross]
  have hr2 : q.re^2=4*x^2*q.imI^2 := by rw [hr]; ring
  rw [hx] at hr2
  refine ⟨hr, ?_, ?_, hJ, ?_⟩
  · nlinarith only [hr2,hscalar]
  · nlinarith only [hr2,hscalar]
  · rw [hJ] at hvector
    nlinarith only [hvector]

private theorem same_square_sign (x y : ℝ) (h : x^2=y^2) :
    x=y ∨ x= -y := by
  have hzero : (x-y)*(x+y)=0 := by nlinarith only [h]
  rcases mul_eq_zero.mp hzero with h1 | h2
  · left; linarith only [h1]
  · right; linarith only [h2]

private theorem scalar_pair_sign (x : ℝ) (u v : ℍ[ℝ])
    (hu : u.re= -2*x*u.imI) (hv : v.re= -2*x*v.imI)
    (h : v.imI^2=u.imI^2) :
    (v.re=u.re ∧ v.imI=u.imI) ∨
    (v.re= -u.re ∧ v.imI= -u.imI) := by
  rcases same_square_sign _ _ h with e | e
  · left
    exact ⟨by rw [hv,hu,e],e⟩
  · right
    refine ⟨?_,e⟩
    rw [hv,hu,e]
    ring

private theorem real_cycle_expansion (u v w : ℍ[ℝ])
    (hu : u.imJ=0) (hv : v.imJ=0) (hw : w.imJ=0) :
    (u*v*w).re=(u.re*v.re-u.imI*v.imI-u.imK*v.imK)*w.re-
      (u.re*v.imI+u.imI*v.re)*w.imI-
      (u.re*v.imK+u.imK*v.re)*w.imK := by
  simp only [Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,
    Quaternion.imK_mul,hu,hv,hw,zero_mul,mul_zero,sub_zero,add_zero]

/-- Actual oriented minus quaternion overlaps from the pure-plus chart.
The physical real cross-product gates and component masses imply that
their cyclic product cannot be the identity of the quaternion algebra.
The prior fixed-axis and transported-plus geometry is separate written
mathematics; the terminal here consumes the exact gates it supplies. -/
theorem pure_plus_minus_holonomy_impossible (x y : ℝ) (u v w : ℍ[ℝ])
    (hx : x^2=1/60) (hy : y^2=1/15)
    (huS : u.re^2+u.imI^2=2/5) (hvS : v.re^2+v.imI^2=2/5)
    (hwS : w.re^2+w.imI^2=2/5)
    (huV : u.imJ^2+u.imK^2=3/5) (hvV : v.imJ^2+v.imK^2=3/5)
    (hwV : w.imJ^2+w.imK^2=3/5)
    (huC : u.re/2+x*u.imI=0) (hvC : v.re/2+x*v.imI=0)
    (hwC : w.re/2+x*w.imI=0)
    (huJ : y*u.imJ=0) (hvJ : y*v.imJ=0) (hwJ : y*w.imJ=0) :
    u*v*w≠1 := by
  intro h
  obtain ⟨hur,huR,huI,huJ',huK⟩ := component_squares x y u hx hy huS huV huC huJ
  obtain ⟨hvr,hvR,hvI,hvJ',hvK⟩ := component_squares x y v hx hy hvS hvV hvC hvJ
  obtain ⟨hwr,hwR,hwI,hwJ',hwK⟩ := component_squares x y w hx hy hwS hwV hwC hwJ
  have hreal := congrArg (fun p : ℍ[ℝ] => p.re) h
  rw [real_cycle_expansion u v w huJ' hvJ' hwJ'] at hreal
  change (u.re*v.re-u.imI*v.imI-u.imK*v.imK)*w.re-
    (u.re*v.imI+u.imI*v.re)*w.imI-
    (u.re*v.imK+u.imK*v.re)*w.imK=1 at hreal
  have hR3 := congrArg (fun z : ℝ => u.re*z) huR
  have hRI := congrArg (fun z : ℝ => u.re*z) huI
  have hRK := congrArg (fun z : ℝ => u.re*z) huK
  have hRup : u.re≤1/6 := by
    by_contra! hn
    have hp := mul_pos (show 0<u.re-1/6 by linarith)
      (show 0<u.re+1/6 by linarith)
    nlinarith only [huR,hp]
  have hRlo : -(1:ℝ)/6≤u.re := by
    by_contra! hn
    have hp := mul_pos (show 0< -u.re-1/6 by linarith)
      (show 0< -u.re+1/6 by linarith)
    nlinarith only [huR,hp]
  rcases scalar_pair_sign x u v hur hvr (hvI.trans huI.symm) with
      ⟨hvr',hvi'⟩ | ⟨hvr',hvi'⟩ <;>
    rcases scalar_pair_sign x u w hur hwr (hwI.trans huI.symm) with
      ⟨hwr',hwi'⟩ | ⟨hwr',hwi'⟩ <;>
    rcases same_square_sign _ _ (hvK.trans huK.symm) with hvk' | hvk' <;>
    rcases same_square_sign _ _ (hwK.trans huK.symm) with hwk' | hwk' <;>
    rw [hvr',hvi',hwr',hwi',hvk',hwk'] at hreal <;>
    nlinarith only [hreal,hR3,hRI,hRK,hRup,hRlo]

#print axioms pure_plus_minus_holonomy_impossible
end D5.S3.Quantum.FourierCircuit.PurePlusMinusHolonomy
