/- GID: D5/S3/Quantum/Recovery/Projection/EssentialMixtureLeadingSaddle
   generality: I
   mirror-B: D5/B/S3/Quantum/Recovery/Projection/EssentialMixtureLeadingSaddle
   mirror-E: none(waiver:actual-three-type-leading-recovery)
   anchors: []
   utility: none
   digest: Exact algebraic saddle with two actual probability adversaries for the three-type reference-two leading recovery cone. -/
import D5.S3.Quantum.Recovery.Projection.ReferenceRiskGrowth
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

open scoped BigOperators
namespace D5.S3.Quantum.Recovery.Projection.EssentialMixtureLeadingSaddle
open IncidenceRecoveryCone ReferenceRiskGrowth SymmetricRowRisk
noncomputable section
set_option autoImplicit false

def cubic (r : ℝ) : ℝ := 33*r^3+169*r^2+72*r-360
def mate (r : ℝ) : ℝ := 3*r+8-12/r
def scale (r s : ℝ) : ℝ := (5/6)/(1+r*s)
def lead (r s : ℝ) : ℝ := r*s*scale r s

def proportions : Fin 3 → ℝ := ![3/10,1/2,1/5]
def capacities : Fin 3 → ℝ := ![1,1/2,1/6]

/-- The physical unit-branch reference-two coefficient, multiplied by
the limiting labelled destination proportion. -/
def cost (l i : Fin 3) : ℝ :=
  proportions l*referenceDenom (fun (_ : Unit) (_ : Fin 3) => 1) 2 () l i

def admissible (G : Fin 3 → Fin 3 → ℝ) : Prop :=
  (∀ l i,0≤G l i) ∧ ∀ i,(∑ l,cost l i*G l i)≤capacities i

def leadingRoute (r s : ℝ) : Fin 3 → Fin 3 → ℝ :=
  let x := lead r s
  let d := scale r s
  !![x+r^2*d,0,0;0,x+s^2*d,0;2*(x+r*d),2*(x-s*d),5/6]

private def ratio (r s : ℝ) : ℝ := (r+4/3)/s
private def mass (r s : ℝ) : ℝ :=
  let a := ratio r s
  a*(4*a/5-4/3)/(s-4/5)
private def tot (r s : ℝ) : ℝ := 1+ratio r s+4/3

def atomA (s : ℝ) : Fin 3 → ℝ := ![0,1/(1+s),s/(1+s)]
def atomB (r s : ℝ) : Fin 3 → ℝ :=
  ![1/tot r s,ratio r s/tot r s,(4/3)/tot r s]

def weightA (r s : ℝ) : ℝ := mass r s*(1+s)^2
def weightB (r s : ℝ) : ℝ := (tot r s)^2

private theorem isolated_root :
    ∃ r : ℝ,11559/10000≤r ∧ r≤289/250 ∧ cubic r=0 ∧
      ∀ t : ℝ,0<t→cubic t=0→t=r := by
  have hc : Continuous (cubic) := by unfold cubic; fun_prop
  have h0 : (0:ℝ)∈Set.Icc (cubic (11559/10000)) (cubic (289/250)) := by
    constructor <;> norm_num [cubic]
  obtain ⟨r,hr,hroot⟩ := intermediate_value_Icc
    (show (11559/10000:ℝ)≤289/250 by norm_num) hc.continuousOn h0
  refine ⟨r,hr.1,hr.2,hroot,?_⟩
  intro t ht htr
  have hr0 : 0<r := by linarith [hr.1]
  have hfac : 0<33*(t^2+t*r+r^2)+169*(t+r)+72 := by positivity
  have he : (t-r)*(33*(t^2+t*r+r^2)+169*(t+r)+72)=0 := by
    unfold cubic at hroot htr
    linear_combination htr-hroot
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hfac.ne')

private theorem mate_facts (r : ℝ) (hr1 : 11559/10000≤r) (hr2 : r≤289/250)
    (hr : cubic r=0) :
    let s := mate r
    (1086/1000≤s ∧ s≤1088/1000) ∧
      3*r^2+8*r-r*s-12=0 ∧ 7*r*s+5*s^2-8*s-6=0 := by
  have hr0 : 0<r := by linarith
  let s := mate r
  have hlow : 12/r≤12/(11559/10000:ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hr1
  have hhigh : 12/(289/250:ℝ)≤12/r :=
    div_le_div_of_nonneg_left (by norm_num) hr0 hr2
  change (1086/1000≤s ∧ s≤1088/1000) ∧
    3*r^2+8*r-r*s-12=0 ∧ 7*r*s+5*s^2-8*s-6=0
  have hs1 : 1086/1000≤s := by dsimp [s,mate]; norm_num at hlow; linarith
  have hs2 : s≤1088/1000 := by dsimp [s,mate]; norm_num at hhigh; linarith
  refine ⟨⟨hs1,hs2⟩,?_,?_⟩
  · dsimp [s,mate]
    field_simp [hr0.ne'] <;> ring
  · have he : r^2*(7*r*s+5*s^2-8*s-6)=2*(r-1)*cubic r := by
      dsimp [s,mate,cubic]
      field_simp [hr0.ne'] <;> ring
    rw [hr,mul_zero] at he
    exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hr0.ne')

private theorem column_equalities (r s : ℝ) (hr : 0<r) (hs : 0<s)
    (h1 : 3*r^2+8*r-r*s-12=0) (h2 : 7*r*s+5*s^2-8*s-6=0) :
    lead r s+scale r s=5/6 ∧
    (3/10)*(lead r s+r^2*scale r s)+(2/5)*2*(lead r s+r*scale r s)=1 ∧
    (1/2)*(lead r s+s^2*scale r s)+(2/5)*2*(lead r s-s*scale r s)=1/2 := by
  have hD : scale r s*(1+r*s)=5/6 := by
    unfold scale
    field_simp [show 1+r*s≠0 by positivity] <;> ring
  unfold lead
  constructor
  · nlinarith only [hD]
  constructor
  · nlinarith only [hD, congrArg (fun x : ℝ=>x*scale r s) h1]
  · nlinarith only [hD, congrArg (fun x : ℝ=>x*scale r s) h2]

private theorem root_primal (r s : ℝ) (hr : 1<r) (hs : 0<s)
    (h1 : 3*r^2+8*r-r*s-12=0) (h2 : 7*r*s+5*s^2-8*s-6=0) :
    admissible (leadingRoute r s) ∧
    ∀ p : Fin 3 → ℝ,prob p →
      bilinear (leadingRoute r s) p p=
        lead r s+scale r s*(r*p 0-s*p 1+p 2)^2 := by
  have hr0 : 0<r := by linarith
  have hd : 0<scale r s := by unfold scale; positivity
  have hx : 0<lead r s := by unfold lead; positivity
  have hv : 0<lead r s-s*scale r s := by
    have he : lead r s-s*scale r s=(r-1)*s*scale r s := by unfold lead; ring
    rw [he]; positivity
  obtain ⟨hC,hb0,hb1⟩ := column_equalities r s hr0 hs h1 h2
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro l i
    fin_cases l <;> fin_cases i <;> norm_num [leadingRoute] <;> first | positivity | linarith only [hv]
  · intro i
    fin_cases i <;> norm_num [leadingRoute,cost,proportions,capacities,referenceDenom,Fin.sum_univ_succ]
      <;> linarith only [hb0,hb1]
  · intro p hp
    have hp' : p 0+p 1+p 2=1 := by
      simpa [Fin.sum_univ_succ,add_assoc] using hp.2
    have he : bilinear (leadingRoute r s) p p=
        lead r s*(p 0+p 1+p 2)^2+scale r s*(r*p 0-s*p 1+p 2)^2 := by
      norm_num [bilinear,leadingRoute,Fin.sum_univ_succ]
      unfold lead at *
      linear_combination (p 2)^2 * (Eq.symm hC)
    rw [he,hp']
    ring

private theorem moment_bounds (r s : ℝ) (hr1 : 11559/10000≤r) (hr2 : r≤289/250)
    (hs1 : 1086/1000≤s) (hs2 : s≤1088/1000) :
    2<ratio r s ∧ ratio r s<3 ∧ 0<mass r s ∧ 0<tot r s := by
  have hs0 : 0<s := by linarith
  have hA : 2<ratio r s := by unfold ratio; apply (lt_div_iff₀ hs0).2; linarith
  have hB : ratio r s<3 := by unfold ratio; apply (div_lt_iff₀ hs0).2; linarith
  have hm : 0<mass r s := by
    unfold mass
    exact div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  exact ⟨hA,hB,hm,by unfold tot; linarith⟩

private theorem atoms_prob (r s : ℝ) (hs : 0<s) (ha : 0<ratio r s)
    (ht : 0<tot r s) :
    prob (atomA s) ∧ prob (atomB r s) ∧
      r*atomA s 0-s*atomA s 1+atomA s 2=0 ∧
      r*atomB r s 0-s*atomB r s 1+atomB r s 2=0 := by
  have hs1 : 0<1+s := by positivity
  have hA : s*ratio r s=r+4/3 := by
    unfold ratio
    field_simp [hs.ne'] <;> ring
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩
  · intro i; fin_cases i <;> norm_num [atomA] <;> positivity
  · norm_num [atomA,Fin.sum_univ_succ]
    field_simp [hs1.ne'] <;> ring
  · intro i; fin_cases i <;> norm_num [atomB] <;> positivity
  · norm_num [atomB,Fin.sum_univ_succ]
    field_simp [ht.ne']
    unfold tot
    ring
  · norm_num [atomA]
    ring
  · norm_num [atomB]
    field_simp [ht.ne']
    linarith only [hA]

private def dualM (r s : ℝ) : Fin 3 → Fin 3 → ℝ :=
  let a := ratio r s
  let m := mass r s
  !![1,a,4/3;a,a^2+m,4*a/3+s*m;4/3,4*a/3+s*m,16/9+s^2*m]

private theorem mixture_score (r s : ℝ) (G : Fin 3 → Fin 3 → ℝ)
    (hs : 0<s) (ht : 0<tot r s) :
    weightA r s*bilinear G (atomA s) (atomA s)+
    weightB r s*bilinear G (atomB r s) (atomB r s)=
      ∑ l,∑ i,G l i*dualM r s l i := by
  have hs1 : 0<1+s := by positivity
  norm_num [weightA,weightB,bilinear,atomA,atomB,dualM,Fin.sum_univ_succ]
  field_simp [hs1.ne',ht.ne'] <;> ring

private theorem mass_tie (r s : ℝ) (hs : 1<s) :
    4*ratio r s/3+s*mass r s=4*((ratio r s)^2+mass r s)/5 := by
  have hmdef : (s-4/5)*mass r s=ratio r s*(4*ratio r s/5-4/3) := by
    unfold mass
    let a := ratio r s
    let d := s-4/5
    change d*(a*(4*a/5-4/3)/d)=a*(4*a/5-4/3)
    calc
      _ = (a*(4*a/5-4/3))*d/d := by ring
      _ = _ := mul_div_cancel_right₀ _ (show d≠0 by dsimp [d]; linarith)
  nlinarith only [hmdef]

private theorem dual_bound (r s : ℝ) (hs : 1<s) (ha : 2<ratio r s)
    (ha' : ratio r s<3) (hm : 0<mass r s)
    (G : Fin 3 → Fin 3 → ℝ) (hG : admissible G) :
    (∑ l,∑ i,G l i*dualM r s l i)≤
      10/3+((ratio r s)^2+mass r s)+
      (5/6)*(16/9+s^2*mass r s) := by
  let a := ratio r s
  let m := mass r s
  let b := a^2+m
  let c := 16/9+s^2*m
  have htie : 4*a/3+s*m=4*b/5 := mass_tie r s hs
  have hb : 0<b := by dsimp [b]; positivity
  have hc : 0<c := by dsimp [c]; positivity
  have haB : a≤10/3 := by dsimp [a]; linarith
  have hB : a≤(3/5)*(2*b) := by
    have hh : 0≤a*(a-2) := mul_nonneg (by dsimp [a]; linarith) (by dsimp [a]; linarith)
    dsimp [b]
    nlinarith only [hh,hm,ha]
  have hC0 : (4/3:ℝ)≤(3/5)*(5*c) := by
    dsimp [c]
    nlinarith only [mul_nonneg (sq_nonneg s) hm.le]
  have hC1 : 4*b/5≤5*c := by
    have hs2 : 1≤s^2 := by nlinarith only [hs,sq_nonneg (s-1)]
    have hsm := mul_nonneg (sub_nonneg.mpr hs2) hm.le
    have haa : a^2≤9 := by
      dsimp [a]
      nlinarith only [mul_nonneg (show 0≤3-ratio r s by linarith)
        (show 0≤3+ratio r s by linarith)]
    dsimp [b,c]
    nlinarith only [haa,hsm,hm]
  let R : Fin 3→ℝ := ![10/3,2*b,5*c]
  have hR (i : Fin 3) : 0≤R i := by
    fin_cases i <;> norm_num [R] <;> positivity
  have hcoef (l i : Fin 3) : dualM r s l i≤cost l i*R i := by
    fin_cases l <;> fin_cases i <;>
      norm_num [dualM,cost,referenceDenom,proportions,R] <;>
      change _≤_ <;> first
      | linarith only [haB,hB,hC0,hC1,htie]
      | dsimp [b,c,a,m] at *; linarith only [haB,hB,hC0,hC1,htie]
  calc
    _≤∑ l,∑ i,(cost l i*G l i)*R i := by
      apply Finset.sum_le_sum; intro l _
      apply Finset.sum_le_sum; intro i _
      have h := mul_le_mul_of_nonneg_left (hcoef l i) (hG.1 l i)
      nlinarith only [h]
    _=∑ i,(∑ l,cost l i*G l i)*R i := by
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_mul]
    _≤∑ i,capacities i*R i :=
      Finset.sum_le_sum fun i _=>mul_le_mul_of_nonneg_right (hG.2 i) (hR i)
    _=_ := by norm_num [capacities,R,b,c,a,m,Fin.sum_univ_succ] <;> ring

private theorem dual_attains (r s : ℝ) (hr : 1<r) (hs : 1<s)
    (h1 : 3*r^2+8*r-r*s-12=0) (h2 : 7*r*s+5*s^2-8*s-6=0)
    (ha : 0<ratio r s) (ht : 0<tot r s) :
    10/3+((ratio r s)^2+mass r s)+(5/6)*(16/9+s^2*mass r s)=
      (weightA r s+weightB r s)*lead r s := by
  let a := ratio r s
  let m := mass r s
  let b := a^2+m
  let c := 16/9+s^2*m
  have htie : 4*a/3+s*m=4*b/5 := mass_tie r s hs
  have hp := (root_primal r s hr (by linarith) h1 h2).2
  obtain ⟨hpa,hpb,ha0,hb0⟩ := atoms_prob r s (by linarith) ha ht
  have hpa' := hp (atomA s) hpa
  have hpb' := hp (atomB r s) hpb
  rw [ha0,zero_pow (by decide : (2:ℕ)≠0),mul_zero,add_zero] at hpa'
  rw [hb0,zero_pow (by decide : (2:ℕ)≠0),mul_zero,add_zero] at hpb'
  have hsum := mixture_score r s (leadingRoute r s) (by linarith) ht
  rw [hpa',hpb'] at hsum
  obtain ⟨_,hb1,hb2⟩ := column_equalities r s (by linarith) (by linarith) h1 h2
  have he : (∑ l,∑ i,leadingRoute r s l i*dualM r s l i)=
      10/3+b+(5/6)*c := by
    norm_num [leadingRoute,dualM,Fin.sum_univ_succ]
    change _=10/3+b+(5/6)*c
    dsimp [b,c,a,m] at htie ⊢
    linear_combination (10/3)*hb1+2*((ratio r s)^2+mass r s)*hb2+
      2*(lead r s-s*scale r s)*htie
  rw [he] at hsum
  change 10/3+b+(5/6)*c=_
  nlinarith only [hsum]

/-- Exact physical coefficient leading saddle for the unit-branch
three-type profile with proportions (3,5,2)/10, degrees (1,2,6)
and reference dimension two. The two exhibited probability tests
certify optimality against every nonnegative budget-feasible route. -/
theorem actual_essential_leading_saddle :
    ∃ r : ℝ,11559/10000≤r ∧ r≤289/250 ∧ cubic r=0 ∧
      (∀ t : ℝ,0<t→cubic t=0→t=r) ∧
      let s := mate r
      admissible (leadingRoute r s) ∧
      prob (atomA s) ∧ prob (atomB r s) ∧
      0<weightA r s ∧ 0<weightB r s ∧
      (∀ p : Fin 3→ℝ,prob p→lead r s≤bilinear (leadingRoute r s) p p) ∧
      (∀ G : Fin 3→Fin 3→ℝ,admissible G→
        weightA r s*bilinear G (atomA s) (atomA s)+
        weightB r s*bilinear G (atomB r s) (atomB r s)≤
          (weightA r s+weightB r s)*lead r s) ∧
      bilinear (leadingRoute r s) (atomA s) (atomA s)=lead r s ∧
      bilinear (leadingRoute r s) (atomB r s) (atomB r s)=lead r s := by
  obtain ⟨r,hr1,hr2,hr,hunique⟩ := isolated_root
  let s := mate r
  obtain ⟨⟨hs1,hs2⟩,h1,h2⟩ := mate_facts r hr1 hr2 hr
  obtain ⟨ha,ha',hm,ht⟩ := moment_bounds r s hr1 hr2 hs1 hs2
  have hr0 : 1<r := by linarith
  have hs0 : 1<s := by linarith
  have hd : 0<scale r s := by unfold scale; positivity
  obtain ⟨hg,hp⟩ := root_primal r s hr0 (by linarith) h1 h2
  obtain ⟨hpa,hpb,ha0,hb0⟩ := atoms_prob r s (by linarith) (by linarith) ht
  refine ⟨r,hr1,hr2,hr,hunique,hg,hpa,hpb,?_,?_,?_,?_,?_,?_⟩
  · unfold weightA; positivity
  · unfold weightB; positivity
  · intro p hprob
    rw [hp p hprob]
    exact le_add_of_nonneg_right (mul_nonneg hd.le (sq_nonneg _))
  · intro G hG
    rw [mixture_score r s G (by linarith) ht]
    exact (dual_bound r s hs0 ha ha' hm G hG).trans_eq
      (dual_attains r s hr0 hs0 h1 h2 (by linarith) ht)
  · rw [hp _ hpa,ha0]
    ring
  · rw [hp _ hpb,hb0]
    ring

#print axioms actual_essential_leading_saddle
end
end D5.S3.Quantum.Recovery.Projection.EssentialMixtureLeadingSaddle
