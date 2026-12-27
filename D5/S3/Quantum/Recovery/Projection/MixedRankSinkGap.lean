/- GID: D5/S3/Quantum/Recovery/Projection/MixedRankSinkGap
   generality: I
   mirror-B: D5/B/S3/Quantum/Recovery/Projection/MixedRankSinkGap
   mirror-E: none(waiver:quantitative-mixed-rank-receiving-gap)
   anchors: []
   utility: none
   digest: Finite full-quartic stability and sharp physical source-deficiency bound for a mixed-rank receiving destination. -/
import D5.S3.Quantum.Recovery.Projection.IncidenceRecoveryCone
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace D5.S3.Quantum.Recovery.Projection.MixedRankSinkGap
open IncidenceRecoveryCone
noncomputable section
set_option autoImplicit false

variable {I : Type*} [Fintype I] [DecidableEq I]

def physicalCost (n : I → ℝ) (k : ℝ) (i j : I) : ℝ :=
  if i=j then n i*min (n i) k else n i*k

def denominator (t : ℝ) (B : I → I → ℝ) (p : I → ℝ) (i : I) : ℝ :=
  t+∑ j,B i j*p j

def overlap (p q : I → ℝ) : ℝ := ∑ i,Real.sqrt (p i)*Real.sqrt (q i)

def rowDefect (t : ℝ) (B : I → I → ℝ) (p q : I → ℝ) : ℝ :=
  t+(∑ i,∑ j,q i*B i j*p j)-(overlap p q)^2

def sourceSlack (B : I → I → ℝ) (p q α cap : I → ℝ) : ℝ :=
  ∑ j,p j*(α j*cap j-∑ i,q i*B i j)

private theorem nonneg_quadratic_discriminant (a b c : ℝ)
    (ha : 0≤a) (H : ∀ u : ℝ,0≤a*u^2+2*b*u+c) :
    b^2≤a*c := by
  by_cases haz : a=0
  · have hb : b=0 := by
      by_contra hn
      have h := H (-(c+1)/(2*b))
      rw [haz,zero_mul,zero_add] at h
      have he : 2*b*(-(c+1)/(2*b))+c= -1 := by
        field_simp [hn]
        ring
      linarith only [h,he]
    simp [haz,hb]
  · have ha' : 0<a := lt_of_le_of_ne ha (Ne.symm haz)
    have h := H (-b/a)
    have he : a*(-b/a)^2+2*b*(-b/a)+c=c-b^2/a := by
      field_simp [haz]
      ring
    rw [he] at h
    simpa only [mul_comm] using (div_le_iff₀ ha').mp (sub_nonneg.mp h)

def diagForm (D x y : I → ℝ) : ℝ :=
  (∑ i,D i*(y i)^2)-(∑ i,x i*y i)^2

/-- The exact one-coordinate stability of a globally nonnegative diagonal
minus rank-one quadratic form. No interior stationary assumption is needed. -/
theorem diagonal_form_coordinate_stability (D x y : I → ℝ) (l : I)
    (H : ∀ v : I → ℝ,0≤diagForm D x v) :
    (D l*y l-x l*(∑ i,x i*y i))^2≤diagForm D x y*(D l-(x l)^2) := by
  classical
  have ha : 0≤D l-(x l)^2 := by
    have h := H (fun i=>if i=l then 1 else 0)
    unfold diagForm at h
    simp at h
    exact sub_nonneg.mpr h
  let a := D l-(x l)^2
  let b := D l*y l-x l*(∑ i,x i*y i)
  have hquad (u : ℝ) : 0≤a*u^2+2*b*u+diagForm D x y := by
    let v : I → ℝ := fun i=>y i+if i=l then u else 0
    have hd :
        (∑ i,D i*(v i)^2)=(∑ i,D i*(y i)^2)+D l*((y l+u)^2-(y l)^2) := by
      have he : (∑ i,(D i*(v i)^2-D i*(y i)^2))=D l*((y l+u)^2-(y l)^2) := by
        rw [Finset.sum_eq_single l]
        · simp [v]; ring
        · intro i _ hi; simp [v,hi]
        · simp
      rw [Finset.sum_sub_distrib] at he
      linarith only [he]
    have hx : (∑ i,x i*v i)=(∑ i,x i*y i)+x l*u := by
      simp [v,mul_add,Finset.sum_add_distrib]
    have he : diagForm D x v=a*u^2+2*b*u+diagForm D x y := by
      unfold diagForm
      rw [hd,hx]
      dsimp [a,b]
      ring
    rw [←he]
    exact H v
  have hh := nonneg_quadratic_discriminant a b (diagForm D x y) ha hquad
  simpa only [a,b,mul_comm] using hh

omit [DecidableEq I] in
private theorem denom_q_sum (t : ℝ) (B : I → I → ℝ) (p q : I → ℝ)
    (hq : prob q) :
    (∑ i,denominator t B p i*q i)=t+∑ i,∑ j,q i*B i j*p j := by
  unfold denominator
  simp_rw [add_mul,Finset.sum_add_distrib,←Finset.mul_sum,hq.2,mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Every full actual probability-pair gate controls the coordinate defect
at any fixed actual p,q, through the homogeneous quartic. -/
theorem actual_row_coordinate_stability (t : ℝ) (B : I → I → ℝ)
    (p q : I → ℝ) (hp : prob p) (hq : prob q) (l : I)
    (H : ∀ p' q' : I → ℝ,prob p' → prob q' → rowProbability t B p' q') :
    0≤rowDefect t B p q ∧
    0≤denominator t B p l-p l ∧
    (denominator t B p l*Real.sqrt (q l)-Real.sqrt (p l)*overlap p q)^2≤
      rowDefect t B p q*(denominator t B p l-p l) := by
  let x : I → ℝ := fun i=>Real.sqrt (p i)
  let y : I → ℝ := fun i=>Real.sqrt (q i)
  let D := denominator t B p
  have hx (i : I) : (x i)^2=p i := Real.sq_sqrt (hp.1 i)
  have hy (i : I) : (y i)^2=q i := Real.sq_sqrt (hq.1 i)
  have hxs : ∑ i,(x i)^2=1 := by simp_rw [hx,hp.2]
  have hform (v : I → ℝ) : diagForm D x v=rowQuartic t B x v := by
    unfold diagForm rowQuartic
    rw [hxs,mul_one]
    simp_rw [hx]
    dsimp [D,denominator]
    simp_rw [add_mul,Finset.sum_add_distrib,←Finset.mul_sum]
    congr 2
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_mul]
  have H' (v : I → ℝ) : 0≤diagForm D x v := by
    rw [hform]
    exact (quartic_all_iff_probability t B).2 H x v
  have he : diagForm D x y=rowDefect t B p q := by
    unfold diagForm rowDefect
    simp only [hy,D,denom_q_sum t B p q hq,x,y,overlap]
  have hdiag : 0≤D l-p l := by
    have h := H' (fun i=>if i=l then 1 else 0)
    unfold diagForm at h
    simp [hx] at h
    exact sub_nonneg.mpr h
  have hh := diagonal_form_coordinate_stability D x y l H'
  rw [he,hx] at hh
  refine ⟨?_,hdiag,?_⟩
  · rw [←he]; exact H' y
  · exact hh

omit [DecidableEq I] in
private theorem col_slack_lower (B C : I → I → ℝ) (q α cap : I → ℝ)
    (hB : ∀ i j,0≤B i j) (hα : ∀ j,0≤α j)
    (hc : ∀ j,(∑ i,C i j*B i j)≤cap j)
    (hdom : ∀ i j,q i≤α j*C i j) (j : I) :
    0≤(∑ i,(α j*C i j-q i)*B i j) ∧
    (∑ i,(α j*C i j-q i)*B i j)≤α j*cap j-∑ i,q i*B i j := by
  constructor
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (sub_nonneg.mpr (hdom i j)) (hB i j)
  · have hh := mul_le_mul_of_nonneg_left (hc j) (hα j)
    simp_rw [sub_mul,mul_assoc,Finset.sum_sub_distrib,←Finset.mul_sum]
    linarith only [hh]

omit [Fintype I] in
/-- Literal mixed-rank destination discount: a source price at least the
maximum-rank group price yields a positive deficit on every cross into
a strictly smaller-rank destination. -/
theorem low_rank_route_deficiency (n : I → ℝ) (k : ℝ) (l j : I)
    (Q C R α ql : ℝ) (hn : 0<n l) (hk : 0<k) (hQ : 0<Q) (hC : 0<C)
    (hR : min (n l) k<R) (hj : j≠l)
    (hql : ql=Q*(n l*min (n l) k)/C)
    (hα : Q*R/(k*C)≤α) :
    let Δ := Q*(R-min (n l) k)/(k*C)
    0<Δ ∧ ql+Δ*(n l*k)≤α*physicalCost n k l j := by
  let Δ := Q*(R-min (n l) k)/(k*C)
  have hΔ : 0<Δ := div_pos (mul_pos hQ (sub_pos.mpr hR)) (mul_pos hk hC)
  refine ⟨hΔ,?_⟩
  have hEq : ql+Δ*(n l*k)=(Q*R/(k*C))*(n l*k) := by
    rw [hql]
    unfold Δ
    field_simp [hk.ne',hC.ne']
    ring
  rw [hEq]
  simp only [physicalCost,Ne.symm hj,ite_false]
  exact mul_le_mul_of_nonneg_right hα (mul_pos hn hk).le

/-- General finite physical route deficiency controls all off-diagonal mass
entering one specified destination, without a restriction on actual support. -/
theorem sink_source_slack_bound (B C : I → I → ℝ) (p q α cap : I → ℝ) (l : I) (Δ Kcross : ℝ)
    (hB : ∀ i j,0≤B i j) (hp : ∀ j,0≤p j) (hα : ∀ j,0≤α j)
    (hc : ∀ j,(∑ i,C i j*B i j)≤cap j)
    (hdom : ∀ i j,q i≤α j*C i j)
    (hgap : ∀ j,j≠l → q l+Δ*Kcross≤α j*C l j) :
    0≤sourceSlack B p q α cap ∧
    Δ*Kcross*(∑ j,if j=l then 0 else p j*B l j)≤sourceSlack B p q α cap := by
  have hs (j : I) : 0≤α j*cap j-∑ i,q i*B i j :=
    (col_slack_lower B C q α cap hB hα hc hdom j).1.trans
      (col_slack_lower B C q α cap hB hα hc hdom j).2
  constructor
  · unfold sourceSlack
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hp j) (hs j)
  · unfold sourceSlack
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : j=l
    · simp [hj]
      exact mul_nonneg (hp l) (hs l)
    · simp only [hj,ite_false]
      have hsingle := Finset.single_le_sum
        (fun i (_ : i∈Finset.univ) => mul_nonneg (sub_nonneg.mpr (hdom i j)) (hB i j))
        (Finset.mem_univ l)
      have hgap' : Δ*Kcross≤α j*C l j-q l := by linarith only [hgap j hj]
      have hh := (mul_le_mul_of_nonneg_right hgap' (hB l j)).trans
        (hsingle.trans (col_slack_lower B C q α cap hB hα hc hdom j).2)
      have hh' := mul_le_mul_of_nonneg_left hh (hp j)
      nlinarith only [hh']

/-- Source saturation and destination-specific deficiency bound the actual
low-rank receiving denominator, even with arbitrary reverse and internal routes. -/
theorem sink_denominator_upper (t : ℝ) (B C : I → I → ℝ) (p q α cap : I → ℝ)
    (l : I) (Δ Kcross : ℝ) (hΔ : 0<Δ) (hK : 0<Kcross) (hll : 0<C l l)
    (hB : ∀ i j,0≤B i j) (hC : ∀ i j,0≤C i j)
    (hp : ∀ j,0≤p j) (hα : ∀ j,0≤α j)
    (hc : ∀ j,(∑ i,C i j*B i j)≤cap j)
    (hdom : ∀ i j,q i≤α j*C i j)
    (hgap : ∀ j,j≠l → q l+Δ*Kcross≤α j*C l j) :
    denominator t B p l≤t+p l*cap l/C l l+sourceSlack B p q α cap/(Δ*Kcross) := by
  have hs := (sink_source_slack_bound B C p q α cap l Δ Kcross hB hp hα hc hdom hgap).2
  have hd := (Finset.single_le_sum (fun i (_ : i∈Finset.univ) => mul_nonneg (hC i l) (hB i l))
    (Finset.mem_univ l)).trans (hc l)
  have hown : B l l≤cap l/C l l := (le_div_iff₀ hll).2 (by linarith only [hd])
  have hown' := mul_le_mul_of_nonneg_left hown (hp l)
  have hcross' : (∑ j,if j=l then 0 else p j*B l j)≤sourceSlack B p q α cap/(Δ*Kcross) :=
    (le_div_iff₀ (mul_pos hΔ hK)).2 (by linarith only [hs])
  have he : (∑ j,B l j*p j)=p l*B l l+∑ j,if j=l then 0 else p j*B l j := by
    have hterm (j : I) : B l j*p j=(if j=l then p l*B l l else 0)+(if j=l then 0 else p j*B l j) := by
      by_cases hj : j=l <;> simp [hj,mul_comm]
    simp_rw [hterm,Finset.sum_add_distrib]
    simp
  unfold denominator
  rw [he]
  rw [←mul_div_assoc] at hown'
  linarith only [hown',hcross']

omit [DecidableEq I] in
private theorem slack_identity (t t0 : ℝ) (B : I → I → ℝ)
    (p q α cap cap0 : I → ℝ)
    (hroot : (overlap p q)^2=t0+∑ j,p j*(α j*cap0 j)) :
    rowDefect t B p q+sourceSlack B p q α cap=
      t-t0+∑ j,p j*(α j*(cap j-cap0 j)) := by
  unfold rowDefect sourceSlack
  rw [hroot]
  simp_rw [mul_sub,Finset.sum_sub_distrib]
  have he : (∑ i,∑ j,q i*B i j*p j)=∑ j,p j*(∑ i,q i*B i j) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  linarith only [he]

/-- Quantitative escape-gap certificate at a deficient receiving destination.
A full physical gate cannot reach a relaxed tight pair if its receiving target
denominator exceeds its available own mass and every incoming route has positive
cost deficiency. The bound is uniform over all actual nonnegative matrices. -/
theorem quantitative_physical_sink_gap
    (t t0 : ℝ) (B : I → I → ℝ) (n : I → ℝ) (k : ℝ)
    (p q α cap cap0 : I → ℝ) (l : I) (Δ K L Dmax : ℝ)
    (hn : ∀ i,0<n i) (hk : 0<k) (hΔ : 0<Δ) (hK : 0≤K) (hD : 0≤Dmax)
    (ht : t0≤t) (hp : prob p) (hq : prob q) (hql : 0<q l)
    (hB : ∀ i j,0≤B i j) (hα : ∀ j,0≤α j)
    (hc : ∀ j,(∑ i,physicalCost n k i j*B i j)≤cap j)
    (hdom : ∀ i j,q i≤α j*physicalCost n k i j)
    (hgap : ∀ j,j≠l → q l+Δ*(n l*k)≤α j*physicalCost n k l j)
    (hroot : (overlap p q)^2=t0+∑ j,p j*(α j*cap0 j))
    (hgrowth : t-t0+∑ j,p j*(α j*(cap j-cap0 j))≤K*(t-t0))
    (hownGrowth : p l*(cap l-cap0 l)/(n l*min (n l) k)≤L*(t-t0))
    (hden : denominator t B p l≤Dmax)
    (H : ∀ p' q' : I → ℝ,prob p' → prob q' → rowProbability t B p' q') :
    overlap p q*Real.sqrt (p l)/Real.sqrt (q l) -
      (t0+p l*cap0 l/(n l*min (n l) k)) ≤
      (1+L+K/(Δ*(n l*k)))*(t-t0)+Real.sqrt (K*(t-t0)*Dmax/q l) := by
  let C := physicalCost n k
  have hC (i j : I) : 0≤C i j := by
    unfold C physicalCost
    split
    · exact mul_nonneg (hn i).le (le_min (hn i).le hk.le)
    · positivity [hn i]
  have hll : 0<C l l := by simp [C,physicalCost]; exact mul_pos (hn l) (lt_min_iff.mpr ⟨hn l,hk⟩)
  have hsl := (sink_source_slack_bound B C p q α cap l Δ (n l*k) hB hp.1 hα hc hdom hgap).1
  have hupper := sink_denominator_upper t B C p q α cap l Δ (n l*k)
    hΔ (mul_pos (hn l) hk) hll hB hC hp.1 hα hc hdom hgap
  have hstab := actual_row_coordinate_stability t B p q hp hq l H
  have he := slack_identity t t0 B p q α cap cap0 hroot
  have hf : rowDefect t B p q≤K*(t-t0) := by linarith only [hsl,hstab.1,he,hgrowth]
  have hs : sourceSlack B p q α cap≤K*(t-t0) := by linarith only [hsl,hstab.1,he,hgrowth]
  let target := overlap p q*Real.sqrt (p l)/Real.sqrt (q l)
  have hq0 : 0<Real.sqrt (q l) := Real.sqrt_pos.2 hql
  have hprod : rowDefect t B p q*(denominator t B p l-p l)≤K*(t-t0)*Dmax := by
    have hle : denominator t B p l-p l≤Dmax := by linarith only [hden,hp.1 l]
    exact mul_le_mul hf hle hstab.2.1 (by positivity)
  have hsq : (q l)*(denominator t B p l-target)^2≤K*(t-t0)*Dmax := by
    have hEq : denominator t B p l*Real.sqrt (q l)-Real.sqrt (p l)*overlap p q =
        Real.sqrt (q l)*(denominator t B p l-target) := by
      dsimp [target]
      field_simp [hq0.ne']
    have hh := hstab.2.2.trans hprod
    rw [hEq,mul_pow,Real.sq_sqrt hql.le] at hh
    exact hh
  have hrad0 : 0≤K*(t-t0)*Dmax/q l := by positivity
  have hrad : (target-denominator t B p l)^2≤(Real.sqrt (K*(t-t0)*Dmax/q l))^2 := by
    rw [Real.sq_sqrt hrad0]
    apply (le_div_iff₀ hql).2
    nlinarith only [hsq]
  have hclose := le_of_sq_le_sq hrad (Real.sqrt_nonneg _)
  have hs' := div_le_div_of_nonneg_right hs (show 0≤Δ*(n l*k) by positivity [hn l])
  have hCeq : C l l=n l*min (n l) k := by simp [C,physicalCost]
  rw [hCeq] at hupper
  have hg : p l*cap l/(n l*min (n l) k)-p l*cap0 l/(n l*min (n l) k)≤L*(t-t0) := by
    convert hownGrowth using 1
    ring
  change target-(t0+p l*cap0 l/(n l*min (n l) k))≤_
  have hlinear : (1+L+K/(Δ*(n l*k)))*(t-t0)=
      (t-t0)+L*(t-t0)+(K*(t-t0))/(Δ*(n l*k)) := by ring
  rw [hlinear]
  linarith only [hclose,hupper,hs',hg]

/-- An entirely explicit positive lower gap from the linear-plus-square-root
certificate; no numerical root or compactness argument is required. -/
theorem explicit_positive_gap (η C1 C2sq δ : ℝ)
    (hη : 0<η) (hC1 : 0<C1) (hC2 : 0<C2sq) (hδ : 0≤δ)
    (H : η≤C1*δ+Real.sqrt (C2sq*δ)) :
    min (η/(2*C1)) (η^2/(4*C2sq))≤δ := by
  by_contra! h
  have h1 : δ<η/(2*C1) := h.trans_le (min_le_left _ _)
  have h2 : δ<η^2/(4*C2sq) := h.trans_le (min_le_right _ _)
  have h1' := (lt_div_iff₀ (by positivity : 0<2*C1)).mp h1
  have h2' := (lt_div_iff₀ (by positivity : 0<4*C2sq)).mp h2
  have hs : Real.sqrt (C2sq*δ)<η/2 := by
    apply (sq_lt_sq₀ (Real.sqrt_nonneg _) (by positivity : 0≤η/2)).1
    rw [Real.sq_sqrt (by positivity)]
    nlinarith only [h2']
  linarith only [H,h1',hs]

/-- Literal rank-mixed receiver instance: branches (2,1,3), reference three,
zero private singleton commitments on sender and five on each receiver. -/
def exampleLoss : ℝ := (253+Real.sqrt 61881)/532
def exampleP : ℝ := (14*exampleLoss-3)/4
def exampleW : ℝ := 25+10*exampleP^2
def exampleN (i : Fin 3) : ℝ := if i=0 then 2 else if i=1 then 1 else 3
def exampleCap (t : ℝ) (j : Fin 3) : ℝ := if j=0 then 1 else 5*t-4
def exampleX (i : Fin 3) : ℝ := if i=0 then 5 else if i=1 then exampleP else 3*exampleP
def exampleY (i : Fin 3) : ℝ := exampleN i
def exampleProb (i : Fin 3) : ℝ := (exampleX i)^2/exampleW
def exampleDual (i : Fin 3) : ℝ := (exampleY i)^2/14
def examplePrice (_ : Fin 3) : ℝ := 1/14

private theorem example_root :
    (943/1000:ℝ)<exampleLoss ∧ exampleLoss<944/1000 ∧
      266*exampleLoss^2-253*exampleLoss+2=0 := by
  let z := Real.sqrt 61881
  have hz : z^2=61881 := Real.sq_sqrt (by norm_num)
  have hz0 : 0≤z := Real.sqrt_nonneg _
  have hlo : 2487/10<z := by
    apply (sq_lt_sq₀ (by norm_num : 0≤(2487/10:ℝ)) hz0).1
    nlinarith only [hz]
  have hhi : z<249 := by
    apply (sq_lt_sq₀ hz0 (by norm_num : 0≤(249:ℝ))).1
    nlinarith only [hz]
  have he : 532*exampleLoss-253=z := by unfold exampleLoss z; ring
  have hh : (532*exampleLoss-253)^2=61881 := by rw [he,hz]
  exact ⟨by linarith only [he,hlo],by linarith only [he,hhi],by nlinarith only [hh]⟩
private theorem example_P_bounds : (51/20:ℝ)<exampleP ∧ exampleP<13/5 := by
  unfold exampleP
  exact ⟨by linarith only [example_root.1],by linarith only [example_root.2.1]⟩
private theorem example_P_pos : 0<exampleP := by linarith only [example_P_bounds.1]
private theorem example_W_pos : 0<exampleW := by unfold exampleW; positivity
private theorem example_rel : exampleP*(19*exampleLoss-14)=10 := by
  unfold exampleP
  nlinarith only [example_root.2.2]
private theorem example_n_pos (i : Fin 3) : 0<exampleN i := by fin_cases i <;> norm_num [exampleN]
private theorem example_x_nonneg (i : Fin 3) : 0≤exampleX i := by
  fin_cases i <;> norm_num [exampleX] <;> linarith only [example_P_pos]
private theorem example_probs : prob exampleProb ∧ prob exampleDual := by
  constructor
  · refine ⟨fun _ => div_nonneg (sq_nonneg _) example_W_pos.le,?_⟩
    simp [exampleProb,Fin.sum_univ_three,exampleX]
    unfold exampleW
    field_simp [show 25+10*exampleP^2≠0 by positivity]
    ring
  · refine ⟨fun _ => by unfold exampleDual; positivity,?_⟩
    norm_num [exampleDual,exampleY,exampleN,Fin.sum_univ_three]
private theorem example_psqrt (i : Fin 3) :
    Real.sqrt (exampleProb i)=exampleX i/Real.sqrt exampleW := by
  unfold exampleProb
  rw [Real.sqrt_div (sq_nonneg _),Real.sqrt_sq (example_x_nonneg i)]
private theorem example_qsqrt (i : Fin 3) :
    Real.sqrt (exampleDual i)=exampleY i/Real.sqrt 14 := by
  unfold exampleDual
  have hn : 0≤exampleY i := (example_n_pos i).le
  rw [Real.sqrt_div (sq_nonneg _),Real.sqrt_sq hn]
private theorem example_over :
    overlap exampleProb exampleDual=10*(1+exampleP)/(Real.sqrt exampleW*Real.sqrt 14) := by
  unfold overlap
  simp_rw [example_psqrt,example_qsqrt]
  norm_num [Fin.sum_univ_three,exampleX,exampleY,exampleN]
  ring
private theorem example_over_sq :
    (overlap exampleProb exampleDual)^2=100*(1+exampleP)^2/(14*exampleW) := by
  rw [example_over,div_pow]
  simp only [mul_pow,Real.sq_sqrt example_W_pos.le,Real.sq_sqrt (by norm_num : (0:ℝ)≤14)]
  ring
private theorem example_target :
    overlap exampleProb exampleDual*Real.sqrt (exampleProb 1)/Real.sqrt (exampleDual 1)=
      10*exampleP*(1+exampleP)/exampleW := by
  rw [example_over,example_psqrt,example_qsqrt]
  norm_num [exampleX,exampleY,exampleN]
  have hW := Real.sqrt_pos.2 example_W_pos
  have h14 := Real.sqrt_pos.2 (show 0<(14:ℝ) by norm_num)
  field_simp [hW.ne',h14.ne',example_W_pos.ne']
  rw [Real.sq_sqrt example_W_pos.le]

private theorem example_pair_root :
    (overlap exampleProb exampleDual)^2=exampleLoss+
      ∑ j,exampleProb j*(examplePrice j*exampleCap exampleLoss j) := by
  rw [example_over_sq]
  norm_num [Fin.sum_univ_three,exampleProb,exampleX,examplePrice,exampleCap]
  field_simp [example_W_pos.ne']
  have h1 : 14*exampleLoss=4*exampleP+3 := by unfold exampleP; ring
  have h2 := congrArg (fun z : ℝ=>z*exampleP) example_rel
  unfold exampleW
  nlinarith only [h1,h2]

private theorem example_eta :
    (3/400:ℝ) <
    overlap exampleProb exampleDual*Real.sqrt (exampleProb 1)/Real.sqrt (exampleDual 1) -
      (exampleLoss+exampleProb 1*exampleCap exampleLoss 1/(exampleN 1*min (exampleN 1) 3)) := by
  rw [example_target]
  norm_num [exampleProb,exampleX,exampleCap,exampleN]
  have he : 10*exampleP*(1+exampleP)/exampleW -
      (exampleLoss+exampleP^2/exampleW*(5*exampleLoss-4)) =
      (25/exampleW)*(exampleLoss*(exampleP^2/(25/4)-1)) := by
    field_simp [example_W_pos.ne']
    have h := congrArg (fun z : ℝ=>z*exampleP) example_rel
    unfold exampleW
    nlinarith only [h]
  rw [he]
  have hPsq : exampleP^2<15/2 := by
    have hh := mul_pos (sub_pos.mpr example_P_bounds.2) (show 0<(13/5:ℝ)+exampleP by linarith only [example_P_pos])
    nlinarith only [hh]
  have hW : exampleW<100 := by unfold exampleW; linarith only [hPsq]
  have hA : (1/4:ℝ)<25/exampleW := by
    apply (lt_div_iff₀ example_W_pos).2
    linarith only [hW]
  have hC : (1/25:ℝ)<exampleP^2/(25/4)-1 := by
    have hh := mul_pos (sub_pos.mpr example_P_bounds.1)
      (show 0<exampleP+51/20 by linarith only [example_P_pos])
    nlinarith only [hh]
  have ht : 0<exampleLoss := by linarith only [example_root.1]
  have hf : (3/100:ℝ)<exampleLoss*(exampleP^2/(25/4)-1) := by
    have h := mul_lt_mul_of_pos_left hC ht
    linarith only [h,example_root.1]
  have hh1 := mul_lt_mul_of_pos_right hA (show (0:ℝ)<3/100 by norm_num)
  have hh2 := mul_lt_mul_of_pos_left hf (show 0<25/exampleW by positivity)
  norm_num at hh1
  exact hh1.trans hh2

/-- In the literal three-distinct-rank mixed receiving instance, no feasible
actual route reaches within one five-millionth of the relaxed binary root.
The result concerns every actual nonnegative effective row, every full
probability-pair test, and exact integer-branch physical source costs. -/
theorem literal_mixed_sink_gap (t : ℝ) (B : Fin 3 → Fin 3 → ℝ)
    (ht1 : t≤1) (hB : ∀ i j,0≤B i j)
    (hc : ∀ j,(∑ i,physicalCost exampleN 3 i j*B i j)≤exampleCap t j)
    (H : ∀ p q : Fin 3 → ℝ,prob p → prob q → rowProbability t B p q) :
    exampleLoss+1/5000000<t := by
  let p := exampleProb
  let q := exampleDual
  let α := examplePrice
  have hp : prob p := example_probs.1
  have hq : prob q := example_probs.2
  have hα (j : Fin 3) : 0≤α j := by dsimp [α,examplePrice]; norm_num
  have hdom (i j : Fin 3) : q i≤α j*physicalCost exampleN 3 i j := by
    fin_cases i <;> fin_cases j <;> norm_num [q,α,exampleDual,exampleY,exampleN,examplePrice,physicalCost]
  have hgap (j : Fin 3) (hj : j≠1) :
      q 1+(1/21:ℝ)*(exampleN 1*3)≤α j*physicalCost exampleN 3 1 j := by
    have hh := low_rank_route_deficiency exampleN 3 1 j (5/7) 10 3 (α j) (q 1)
      (example_n_pos 1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [exampleN]) hj (by norm_num [q,exampleDual,exampleY,exampleN])
      (by norm_num [α,examplePrice])
    have hh' := hh.2
    norm_num [exampleN,α,examplePrice] at hh' ⊢
    exact hh'
  have hroot : (overlap p q)^2=exampleLoss+∑ j,p j*(α j*exampleCap exampleLoss j) := example_pair_root
  have hs := (sink_source_slack_bound B (physicalCost exampleN 3) p q α (exampleCap t) 1 (1/21) (exampleN 1*3)
    hB hp.1 hα hc hdom hgap).1
  have hstab := actual_row_coordinate_stability t B p q hp hq 1 H
  have he := slack_identity t exampleLoss B p q α (exampleCap t) (exampleCap exampleLoss) hroot
  have ht : exampleLoss≤t := by
    by_contra! hlt
    have hh : (∑ j,p j*(α j*(exampleCap t j-exampleCap exampleLoss j)))≤0 := by
      apply Finset.sum_nonpos
      intro j _
      apply mul_nonpos_of_nonneg_of_nonpos (hp.1 j)
      apply mul_nonpos_of_nonneg_of_nonpos (hα j)
      fin_cases j <;> norm_num [exampleCap] <;> linarith only [hlt]
    linarith only [he,hs,hstab.1,hh,hlt]
  have hsum : p 0+p 1+p 2=1 := by simpa [Fin.sum_univ_three] using hp.2
  have hgrowth : t-exampleLoss+∑ j,p j*(α j*(exampleCap t j-exampleCap exampleLoss j))≤2*(t-exampleLoss) := by
    norm_num [Fin.sum_univ_three,α,examplePrice,exampleCap]
    have hh := mul_nonneg (sub_nonneg.mpr ht) (show 0≤1-(p 1+p 2) by linarith only [hsum,hp.1 0])
    nlinarith only [hh,ht]
  have hp1 : p 1≤1/10 := by
    dsimp [p,exampleProb,exampleX]
    norm_num
    apply (div_le_iff₀ example_W_pos).2
    unfold exampleW
    nlinarith only [sq_nonneg exampleP]
  have hownGrowth : p 1*(exampleCap t 1-exampleCap exampleLoss 1)/(exampleN 1*min (exampleN 1) 3)≤(1/2)*(t-exampleLoss) := by
    norm_num [exampleCap,exampleN]
    have hh := mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hp1)
    nlinarith only [hh]
  have hcost (i j : Fin 3) : 1≤physicalCost exampleN 3 i j := by
    fin_cases i <;> fin_cases j <;> norm_num [physicalCost,exampleN]
  have hB1 (i j : Fin 3) : B i j≤1 := by
    have hh := (Finset.single_le_sum (fun a (_ : a∈Finset.univ) =>
      mul_nonneg ((zero_le_one: (0:ℝ)≤1).trans (hcost a j)) (hB a j))
      (Finset.mem_univ i)).trans (hc j)
    have hcap1 : exampleCap t j≤1 := by
      fin_cases j <;> norm_num [exampleCap] <;> linarith only [ht1]
    have hh' := mul_le_mul_of_nonneg_right (hcost i j) (hB i j)
    linarith only [hh,hh',hcap1]
  have hden : denominator t B p 1≤2 := by
    have hh : (∑ j,B 1 j*p j)≤∑ j,p j := Finset.sum_le_sum (fun j _ =>
      (mul_le_mul_of_nonneg_right (hB1 1 j) (hp.1 j)).trans_eq (one_mul _))
    rw [hp.2] at hh
    unfold denominator
    linarith only [ht1,hh]
  have hh := quantitative_physical_sink_gap t exampleLoss B exampleN 3 p q α
    (exampleCap t) (exampleCap exampleLoss) 1 (1/21) 2 (1/2) 2
    example_n_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ht hp hq (by norm_num [q,exampleDual,exampleY,exampleN]) hB hα hc hdom hgap hroot hgrowth
    hownGrowth hden H
  have hη := example_eta
  change (3/400:ℝ)<overlap p q*Real.sqrt (p 1)/Real.sqrt (q 1) -
    (exampleLoss+p 1*exampleCap exampleLoss 1/(exampleN 1*min (exampleN 1) 3)) at hη
  have hh' : (3/400:ℝ)<(31/2)*(t-exampleLoss)+Real.sqrt (56*(t-exampleLoss)) := by
    have hsim : (1+(1/2:ℝ)+2/((1/21)*(exampleN 1*3)))*(t-exampleLoss)+
        Real.sqrt (2*(t-exampleLoss)*2/q 1)=
        (31/2)*(t-exampleLoss)+Real.sqrt (56*(t-exampleLoss)) := by
      have hqval : q 1=1/14 := by norm_num [q,exampleDual,exampleY,exampleN]
      have hnval : exampleN 1=1 := by norm_num [exampleN]
      rw [hqval,hnval]
      have harg : 2*(t-exampleLoss)*2/(1/14:ℝ)=56*(t-exampleLoss) := by ring
      rw [harg]
      ring
    rw [hsim] at hh
    exact hη.trans_le hh
  by_contra! hlt
  have hd0 : 0≤t-exampleLoss := sub_nonneg.mpr ht
  have hsqrt : Real.sqrt (56*(t-exampleLoss))≤7/2000 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [Real.sq_sqrt (by positivity)]
    nlinarith only [hlt]
  linarith only [hh',hlt,hsqrt]

end
end D5.S3.Quantum.Recovery.Projection.MixedRankSinkGap
