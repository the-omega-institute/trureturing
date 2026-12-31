/- GID: D5/S3/LinearAlgebra/RationalCPRankFourExposure
   generality: I
   mirror-B: D5/B/S3/LinearAlgebra/RationalCPRankFourExposure
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Exact split quadratic exposure and absence of nonzero rational zeros on the actual four-dimensional facet cone. -/
import D5.S3.LinearAlgebra.RationalCPRankFourCone

noncomputable section
open Matrix
open scoped Matrix BigOperators
set_option autoImplicit false
namespace D5.S3.LinearAlgebra.RationalCPRankFourExposure
open D5.S3.LinearAlgebra.RationalCPOrderSixData
open D5.S3.LinearAlgebra.RationalCPRankFourData
open D5.S3.LinearAlgebra.RationalCPRankFourCone

def bil (x y : Vec) : ℝ :=
  (x 1*y 2+x 2*y 1-x 0*y 3-x 3*y 0)/2 -
    t*(x 0*y 2+x 2*y 0+x 1*y 3+x 3*y 1)

theorem bil_diag (x : Vec) : bil x x=qR x := by unfold bil qR; ring
theorem pol_bil (x y : Vec) : polR x y=2*bil x y := by unfold polR qR bil; ring
theorem bil_sum_left {ι : Type*} [Fintype ι] (x : ι → Vec) (y : Vec) :
    bil (fun i => ∑ j, x j i) y=∑ j, bil (x j) y := by
  simp only [bil,div_eq_mul_inv,add_mul,sub_mul,mul_add,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,Finset.sum_mul,Finset.mul_sum]
theorem bil_sum_right {ι : Type*} [Fintype ι] (x : Vec) (y : ι → Vec) :
    bil x (fun i => ∑ j, y j i)=∑ j, bil x (y j) := by
  simp only [bil,div_eq_mul_inv,add_mul,sub_mul,mul_add,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,Finset.sum_mul,Finset.mul_sum]
theorem q_pair (x y : Vec) (a b : ℝ) :
    qR (fun i => a*x i+b*y i)=a^2*qR x+a*b*polR x y+b^2*qR y := by
  simp only [polR,qR]
  ring

def groupVec (c : Vtx → ℝ) (j : Fin 9) : Vec :=
  fun i => c (j,0)*rayR (j,0) i+c (j,1)*rayR (j,1) i

theorem group_span (c : Vtx → ℝ) (j : Fin 9) :
    ∃ a b : ℝ, ∀ i, groupVec c j i=a*atomR j i+b*conjugR j i := by
  let a := c (j,0)*(5/2+7/(2*t)) + c (j,1)*(1+3/(2*t))
  let b := c (j,0)*(5/2-7/(2*t)) + c (j,1)*(1-3/(2*t))
  refine ⟨a,b,fun i => ?_⟩
  have ht : t≠0 := t_pos.ne'
  simp [groupVec,rayR,genQ,atomR,conjugR,conjP,eval,a,b,Rat.cast_add,Rat.cast_mul]
  field_simp
  ring
theorem group_nn (c : Vtx → ℝ) (j : Fin 9) : 0≤qR (groupVec c j) := by
  obtain ⟨a,b,h⟩ := group_span c j
  have he : groupVec c j=fun i => a*atomR j i+b*conjugR j i := funext h
  rw [he,q_pair,atom_zeroR,atom_contactR,mul_zero,mul_zero,zero_add,zero_add]
  exact mul_nonneg (sq_nonneg _) (conjug_positiveR j).le
theorem group_zero_line (c : Vtx → ℝ) (j : Fin 9) (hzero : qR (groupVec c j)=0) :
    ∃ a : ℝ, ∀ i, groupVec c j i=a*atomR j i := by
  obtain ⟨a,b,h⟩ := group_span c j
  have he : groupVec c j=fun i => a*atomR j i+b*conjugR j i := funext h
  rw [he,q_pair,atom_zeroR,atom_contactR,mul_zero,mul_zero,zero_add,zero_add] at hzero
  have hb : b=0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hzero).resolve_right (conjug_positiveR j).ne')
  exact ⟨a,fun i => by simpa [hb] using h i⟩

theorem group_cross (c : Vtx → ℝ) (j k : Fin 9) :
    polR (groupVec c j) (groupVec c k)=
      c (j,0)*c (k,0)*polR (rayR (j,0)) (rayR (k,0))+
      c (j,0)*c (k,1)*polR (rayR (j,0)) (rayR (k,1))+
      c (j,1)*c (k,0)*polR (rayR (j,1)) (rayR (k,0))+
      c (j,1)*c (k,1)*polR (rayR (j,1)) (rayR (k,1)) := by
  unfold polR qR groupVec
  ring

theorem group_bil_nonneg (c : Vtx → ℝ) (hc : ∀ v, 0≤c v) (j k : Fin 9) :
    0≤bil (groupVec c j) (groupVec c k) := by
  by_cases h : j=k
  · subst k
    rw [bil_diag]
    exact group_nn c j
  · have hp (a b : Fin 2) : 0≤c (j,a)*c (k,b)*polR (rayR (j,a)) (rayR (k,b)) :=
      mul_nonneg (mul_nonneg (hc _) (hc _)) (cross_positiveR (j,a) (k,b) h).le
    have he := pol_bil (groupVec c j) (groupVec c k)
    rw [group_cross] at he
    linarith [hp 0 0,hp 0 1,hp 1 0,hp 1 1]

theorem group_bil_strict (c : Vtx → ℝ) (hc : ∀ v, 0≤c v)
    (v w : Vtx) (h : v.1≠w.1) (hv : 0<c v) (hw : 0<c w) :
    0<bil (groupVec c v.1) (groupVec c w.1) := by
  rcases v with ⟨j,a⟩
  rcases w with ⟨k,b⟩
  change j≠k at h
  let F : Fin 2 → Fin 2 → ℝ := fun i l =>
    c (j,i)*c (k,l)*polR (rayR (j,i)) (rayR (k,l))
  have hp (i l : Fin 2) : 0≤F i l :=
    mul_nonneg (mul_nonneg (hc _) (hc _)) (cross_positiveR (j,i) (k,l) h).le
  have hstrict : 0<F a b :=
    mul_pos (mul_pos hv hw) (cross_positiveR (j,a) (k,b) h)
  have h1 : F a b ≤ ∑ l, F a l :=
    Finset.single_le_sum (fun l _ => hp a l) (Finset.mem_univ b)
  have h2 : (∑ l, F a l) ≤ ∑ i : Fin 2, ∑ l, F i l :=
    Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun l _ => hp i l) (Finset.mem_univ a)
  have he : (∑ i : Fin 2, ∑ l, F i l)=2*bil (groupVec c j) (groupVec c k) := by
    rw [← pol_bil,group_cross]
    simp [F,Fin.sum_univ_two,add_assoc]
  change 0<bil (groupVec c j) (groupVec c k)
  linarith

theorem group_sum (c : Vtx → ℝ) (i : F4) :
    (∑ v : Vtx, c v*rayR v i)=∑ j : Fin 9, groupVec c j i := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  simp [groupVec,Fin.sum_univ_two]

theorem cone_q_sum (x : Vec) (c : Vtx → ℝ) (he : ∀ i,x i=∑ v,c v*rayR v i) :
    qR x=∑ j : Fin 9, ∑ k : Fin 9, bil (groupVec c j) (groupVec c k) := by
  have hx : x=fun i => ∑ j : Fin 9, groupVec c j i := funext (fun i => (he i).trans (group_sum c i))
  rw [← bil_diag,hx,bil_sum_left]
  simp_rw [bil_sum_right]

theorem copositive_on_cone (x : Vec) (hx : Cone x) : 0≤qR x := by
  obtain ⟨c,hc,he⟩ := cone_actual_decompose x hx
  rw [cone_q_sum x c he]
  exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => group_bil_nonneg c hc j k

theorem cone_zero_ray (x : Vec) (hx : Cone x) (hz : qR x=0) :
    x=0 ∨ ∃ j : Fin 9, ∃ a : ℝ, ∀ i,x i=a*atomR j i := by
  classical
  obtain ⟨c,hc,he⟩ := cone_actual_decompose x hx
  have hs := cone_q_sum x c he
  rw [hz] at hs
  have hzbil (j k : Fin 9) : bil (groupVec c j) (groupVec c k)=0 := by
    have h1 : bil (groupVec c j) (groupVec c k) ≤ ∑ l : Fin 9, bil (groupVec c j) (groupVec c l) :=
      Finset.single_le_sum (fun l _ => group_bil_nonneg c hc j l) (Finset.mem_univ k)
    have h2 : (∑ l : Fin 9, bil (groupVec c j) (groupVec c l)) ≤
        ∑ i : Fin 9, ∑ l : Fin 9, bil (groupVec c i) (groupVec c l) :=
      Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun l _ => group_bil_nonneg c hc i l) (Finset.mem_univ j)
    linarith [group_bil_nonneg c hc j k]
  by_cases hall : ∀ v, c v=0
  · left
    funext i
    rw [he]
    simp [hall]
  · push Not at hall
    obtain ⟨v,hv⟩ := hall
    have hvp : 0<c v := lt_of_le_of_ne (hc v) hv.symm
    have hout (w : Vtx) (h : v.1≠w.1) : c w=0 := by
      by_contra hw
      have hp := group_bil_strict c hc v w h hvp (lt_of_le_of_ne (hc w) (Ne.symm hw))
      linarith [hzbil v.1 w.1]
    have hg (j : Fin 9) (h : j≠v.1) : groupVec c j=0 := by
      funext i
      simp [groupVec,hout (j,0) h.symm,hout (j,1) h.symm]
    have hform : x=groupVec c v.1 := by
      funext i
      rw [he,group_sum]
      rw [Finset.sum_eq_single v.1]
      · intro j _ hj
        rw [hg j hj]
        rfl
      · simp
    have hq : qR (groupVec c v.1)=0 := by rw [← hform,hz]
    obtain ⟨a,ha⟩ := group_zero_line c v.1 hq
    right
    exact ⟨v.1,a,fun i => by rw [hform,ha]⟩

theorem atom_first_nonzero : ∀ j, atomP j 0≠0 := by decide +kernel
theorem atom_minor_nonzero : ∀ j,
    (atomP j 0).1*(atomP j 1).2-(atomP j 1).1*(atomP j 0).2≠0 := by decide +kernel
theorem rational_on_atom_zero (x : QVec) (j : Fin 9) (s : ℝ)
    (h : ∀ i, (x i:ℝ)=s*atomR j i) : x=0 := by
  have hx : eval (psub (pmul (x 0,0) (atomP j 1)) (pmul (x 1,0) (atomP j 0)))=0 := by
    rw [eval_psub,eval_mul,eval_mul]
    rw [show eval (x 0,0)=(x 0:ℝ) by simp [eval],show eval (x 1,0)=(x 1:ℝ) by simp [eval]]
    change (x 0:ℝ)*atomR j 1-(x 1:ℝ)*atomR j 0=0
    rw [h 0,h 1]
    ring
  have hp := eval_eq_zero hx
  have h0 : x 0*(atomP j 1).1-x 1*(atomP j 0).1=0 := by
    have hh := congrArg Prod.fst hp
    simpa [psub,pmul,sub_eq_add_neg] using hh
  have h1 : x 0*(atomP j 1).2-x 1*(atomP j 0).2=0 := by
    have hh := congrArg Prod.snd hp
    simpa [psub,pmul,sub_eq_add_neg] using hh
  have hm : x 0*((atomP j 0).1*(atomP j 1).2-(atomP j 1).1*(atomP j 0).2)=0 := by
    linear_combination (atomP j 0).1*h1-(atomP j 0).2*h0
  have hx0 : x 0=0 := (mul_eq_zero.mp hm).resolve_right (atom_minor_nonzero j)
  have hs : s=0 := by
    have he := h 0
    rw [hx0,Rat.cast_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_right (fun z => atom_first_nonzero j (eval_eq_zero z))
  funext i
  have he := h i
  rw [hs,zero_mul] at he
  exact_mod_cast he

theorem rational_zero_on_cone (x : QVec) (hx : Cone (fun i => (x i:ℝ)))
    (hz : qR (fun i => (x i:ℝ))=0) : x=0 := by
  rcases cone_zero_ray (fun i => (x i:ℝ)) hx hz with h|⟨j,a,h⟩
  · funext i
    have he := congrFun h i
    change (x i:ℝ)=0 at he
    exact_mod_cast he
  · exact rational_on_atom_zero x j a h

end D5.S3.LinearAlgebra.RationalCPRankFourExposure
