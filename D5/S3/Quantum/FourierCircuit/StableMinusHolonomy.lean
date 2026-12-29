/- GID: D5/S3/Quantum/FourierCircuit/StableMinusHolonomy
   generality: G
   mirror-B: D5/B/S3/Quantum/FourierCircuit/StableMinusHolonomy
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Robust actual quaternion overlap obstruction from near-pure-plus component bounds and exact cyclic minus gates. -/
import Mathlib.Algebra.Quaternion
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false
open scoped Quaternion
namespace D5.S3.Quantum.FourierCircuit.StableMinusHolonomy

private theorem abs_of_square (x c : ℝ) (hc : 0≤c) (h : x^2≤c^2) :
    |x|≤c := by
  rw [← sq_abs x] at h
  by_contra! hn
  have hp := mul_pos (sub_pos.mpr hn) (show 0 < |x| + c by linarith only [hn,hc])
  nlinarith only [h,hp]

private theorem abs_product (x y a b : ℝ)
    (hx : |x|≤a) (hy : |y|≤b) (ha : 0≤a) :
    |x*y|≤a*b := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ha

private theorem component_caps (a b : ℍ[ℝ])
    (har : 12/25≤a.re) (hai : |a.imI|≤3/20)
    (haj : 23/100≤a.imJ) (hak : |a.imK|≤1/50)
    (hn : b.re^2+b.imI^2+b.imJ^2+b.imK^2=1)
    (hm : b.re^2+b.imI^2=2/3-(a.re^2+a.imI^2))
    (hc : a.re*b.re+a.imI*b.imI=0)
    (hd : a.imJ*b.imJ+a.imK*b.imK=0) :
    |b.re|≤5/24 ∧ |b.imJ|≤1/10 := by
  have har0 : 0≤a.re := by linarith only [har]
  have haj0 : 0≤a.imJ := by linarith only [haj]
  have har2 : ((12:ℝ)/25)^2≤a.re^2 := by
    have hp := mul_nonneg (sub_nonneg.mpr har) (show 0≤a.re+12/25 by linarith only [har])
    nlinarith only [hp]
  have hi2 : b.imI^2≤((2:ℝ)/3)^2 := by
    nlinarith only [hm,har2,sq_nonneg b.re,sq_nonneg a.imI]
  have hi := abs_of_square b.imI (2/3) (by norm_num) hi2
  have hk2 : b.imK^2≤(1:ℝ)^2 := by
    nlinarith only [hn,sq_nonneg b.re,sq_nonneg b.imI,sq_nonneg b.imJ]
  have hk := abs_of_square b.imK 1 (by norm_num) hk2
  have hce : a.re * |b.re| = |a.imI| * |b.imI| := by
    have he : a.re*b.re= -(a.imI*b.imI) := by linarith only [hc]
    have hh := congrArg abs he
    simpa only [abs_mul,abs_neg,abs_of_nonneg har0] using hh
  have hde : a.imJ * |b.imJ| = |a.imK| * |b.imK| := by
    have he : a.imJ*b.imJ= -(a.imK*b.imK) := by linarith only [hd]
    have hh := congrArg abs he
    simpa only [abs_mul,abs_neg,abs_of_nonneg haj0] using hh
  have hlr := mul_le_mul_of_nonneg_right har (abs_nonneg b.re)
  have hur := mul_le_mul hai hi (abs_nonneg _) (by norm_num : 0≤(3:ℝ)/20)
  have hlj := mul_le_mul_of_nonneg_right haj (abs_nonneg b.imJ)
  have huj := mul_le_mul hak hk (abs_nonneg _) (by norm_num : 0≤(1:ℝ)/50)
  constructor
  · linarith only [hlr,hur,hce]
  · linarith only [hlj,huj,hde]

private abbrev vecdot (p q : ℍ[ℝ]) : ℝ :=
  p.imI * q.imI + p.imJ * q.imJ + p.imK * q.imK
private abbrev planedet (p q : ℍ[ℝ]) : ℝ := p.imI * q.imK - p.imK * q.imI
private abbrev unitmass (p : ℍ[ℝ]) : Prop := p.re^2+p.imI^2+p.imJ^2+p.imK^2=1

private theorem dot_cap (p q : ℍ[ℝ]) (hp : unitmass p) (hq : unitmass q) :
    |vecdot p q|≤1 := by
  change p.re^2+p.imI^2+p.imJ^2+p.imK^2=1 at hp
  change q.re^2+q.imI^2+q.imJ^2+q.imK^2=1 at hq
  apply abs_le.mpr
  constructor
  · dsimp [vecdot, planedet]
    nlinarith only [hp,hq,sq_nonneg p.re,sq_nonneg q.re,
      sq_nonneg (p.imI+q.imI),sq_nonneg (p.imJ+q.imJ),sq_nonneg (p.imK+q.imK)]
  · dsimp [vecdot, planedet]
    nlinarith only [hp,hq,sq_nonneg p.re,sq_nonneg q.re,
      sq_nonneg (p.imI-q.imI),sq_nonneg (p.imJ-q.imJ),sq_nonneg (p.imK-q.imK)]

private theorem det_cap (p q : ℍ[ℝ]) (hp : unitmass p) (hq : unitmass q) :
    |planedet p q|≤1 := by
  change p.re^2+p.imI^2+p.imJ^2+p.imK^2=1 at hp
  change q.re^2+q.imI^2+q.imJ^2+q.imK^2=1 at hq
  apply abs_le.mpr
  constructor
  · dsimp [vecdot, planedet]
    nlinarith only [hp,hq,sq_nonneg p.re,sq_nonneg q.re,sq_nonneg p.imJ,sq_nonneg q.imJ,
      sq_nonneg (p.imI+q.imK),sq_nonneg (p.imK-q.imI)]
  · dsimp [vecdot, planedet]
    nlinarith only [hp,hq,sq_nonneg p.re,sq_nonneg q.re,sq_nonneg p.imJ,sq_nonneg q.imJ,
      sq_nonneg (p.imI-q.imK),sq_nonneg (p.imK+q.imI)]

private theorem scalar_cycle (u v w : ℍ[ℝ]) :
    (u*v*w).re=u.re*v.re*w.re-u.re*vecdot v w-v.re*vecdot u w-w.re*vecdot u v+
      u.imJ*planedet v w-v.imJ*planedet u w+w.imJ*planedet u v := by
  simp only [Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul,vecdot,planedet]
  ring

/-- The actual finite minus quaternion cycle is impossible under the
stable chart's plus component bounds and literal physical mass/cross
gates. This supplies the final robust holonomy obstruction, not the
preceding written quaternion tetrahedron and axis-error estimates. -/
theorem near_pure_plus_holonomy_impossible (A B : Fin 3 → ℍ[ℝ])
    (hA : ∀ i, 12/25≤(A i).re ∧ |(A i).imI|≤3/20 ∧
      23/100≤(A i).imJ ∧ |(A i).imK|≤1/50)
    (hN : ∀ i, (B i).re^2+(B i).imI^2+(B i).imJ^2+(B i).imK^2=1)
    (hM : ∀ i, (B i).re^2+(B i).imI^2=2/3-((A i).re^2+(A i).imI^2))
    (hC : ∀ i, (A i).re*(B i).re+(A i).imI*(B i).imI=0)
    (hD : ∀ i, (A i).imJ*(B i).imJ+(A i).imK*(B i).imK=0) :
    B 0*B 1*B 2≠1 := by
  intro h
  have caps (i : Fin 3) := component_caps (A i) (B i)
    (hA i).1 (hA i).2.1 (hA i).2.2.1 (hA i).2.2.2
    (hN i) (hM i) (hC i) (hD i)
  have c0 := caps 0
  have c1 := caps 1
  have c2 := caps 2
  have h0 := abs_product (B 0).re (B 1).re _ _ c0.1 c1.1 (by norm_num)
  have h1 := abs_product ((B 0).re*(B 1).re) (B 2).re _ _ h0 c2.1 (by norm_num)
  have d01 := dot_cap (B 0) (B 1) (hN 0) (hN 1)
  have d02 := dot_cap (B 0) (B 2) (hN 0) (hN 2)
  have d12 := dot_cap (B 1) (B 2) (hN 1) (hN 2)
  have l0 := abs_product (B 0).re _ _ _ c0.1 d12 (by norm_num)
  have l1 := abs_product (B 1).re _ _ _ c1.1 d02 (by norm_num)
  have l2 := abs_product (B 2).re _ _ _ c2.1 d01 (by norm_num)
  have e01 := det_cap (B 0) (B 1) (hN 0) (hN 1)
  have e02 := det_cap (B 0) (B 2) (hN 0) (hN 2)
  have e12 := det_cap (B 1) (B 2) (hN 1) (hN 2)
  have j0 := abs_product (B 0).imJ _ _ _ c0.2 e12 (by norm_num)
  have j1 := abs_product (B 1).imJ _ _ _ c1.2 e02 (by norm_num)
  have j2 := abs_product (B 2).imJ _ _ _ c2.2 e01 (by norm_num)
  have hr := congrArg (fun p : ℍ[ℝ] => p.re) h
  rw [scalar_cycle] at hr
  change (B 0).re*(B 1).re*(B 2).re-
    (B 0).re*vecdot (B 1) (B 2)-(B 1).re*vecdot (B 0) (B 2)-
    (B 2).re*vecdot (B 0) (B 1)+(B 0).imJ*planedet (B 1) (B 2)-
    (B 1).imJ*planedet (B 0) (B 2)+(B 2).imJ*planedet (B 0) (B 1)=1 at hr
  linarith only [hr,(abs_le.mp h1).2,(abs_le.mp l0).1,(abs_le.mp l1).1,
    (abs_le.mp l2).1,(abs_le.mp j0).2,(abs_le.mp j1).1,(abs_le.mp j2).2]


/-- The physical quaternion coordinate-distance bound from the axis
stability argument implies the component gates of the exact robust
holonomy terminal. The center is the actual cyclic plus quaternion,
with squared imaginary scalar and real J components 1/60,1/15. -/
theorem near_pure_plus_holonomy_from_distance (x y : ℝ) (A B : Fin 3 → ℍ[ℝ])
    (hx : x^2=1/60) (hy : y^2=1/15) (hx0 : 0≤x) (hy0 : 0≤y)
    (hNear : ∀ i, ((A i).re-1/2)^2+((A i).imI-x)^2+
      ((A i).imJ-y)^2+(A i).imK^2≤((1:ℝ)/50)^2)
    (hN : ∀ i, (B i).re^2+(B i).imI^2+(B i).imJ^2+(B i).imK^2=1)
    (hM : ∀ i, (B i).re^2+(B i).imI^2=2/3-((A i).re^2+(A i).imI^2))
    (hC : ∀ i, (A i).re*(B i).re+(A i).imI*(B i).imI=0)
    (hD : ∀ i, (A i).imJ*(B i).imJ+(A i).imK*(B i).imK=0) :
    B 0*B 1*B 2≠1 := by
  have hxup : x≤13/100 := (abs_le.mp (abs_of_square x (13/100)
    (by norm_num) (by rw [hx]; norm_num))).2
  have hylo : 1/4≤y := by
    by_contra! hn
    have hpos := mul_nonneg (show 0≤1/4-y by linarith only [hn])
      (show 0≤1/4+y by linarith only [hy0])
    nlinarith only [hy,hpos]
  apply near_pure_plus_holonomy_impossible A B _ hN hM hC hD
  intro i
  have hd := hNear i
  have hr := abs_of_square ((A i).re-1/2) (1/50) (by norm_num)
    (by nlinarith only [hd,sq_nonneg ((A i).imI-x),sq_nonneg ((A i).imJ-y),sq_nonneg (A i).imK])
  have hi := abs_of_square ((A i).imI-x) (1/50) (by norm_num)
    (by nlinarith only [hd,sq_nonneg ((A i).re-1/2),sq_nonneg ((A i).imJ-y),sq_nonneg (A i).imK])
  have hj := abs_of_square ((A i).imJ-y) (1/50) (by norm_num)
    (by nlinarith only [hd,sq_nonneg ((A i).re-1/2),sq_nonneg ((A i).imI-x),sq_nonneg (A i).imK])
  have hk := abs_of_square (A i).imK (1/50) (by norm_num)
    (by nlinarith only [hd,sq_nonneg ((A i).re-1/2),sq_nonneg ((A i).imI-x),sq_nonneg ((A i).imJ-y)])
  refine ⟨?_,abs_le.mpr ⟨?_,?_⟩,?_,hk⟩
  · linarith only [(abs_le.mp hr).1]
  · linarith only [hx0,(abs_le.mp hi).1]
  · linarith only [hxup,(abs_le.mp hi).2]
  · linarith only [hylo,(abs_le.mp hj).1]

#print axioms near_pure_plus_holonomy_from_distance
#print axioms near_pure_plus_holonomy_impossible
end D5.S3.Quantum.FourierCircuit.StableMinusHolonomy
