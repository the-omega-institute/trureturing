/- GID: D5/S3/Quantum/Recovery/Projection/PPTIncidenceDual
   generality: I
   mirror-B: D5/B/S3/Quantum/Recovery/Projection/PPTIncidenceDual
   mirror-E: none(waiver:exact-incidence-ppt-certificate)
   anchors: []
   utility: none
   digest: Finite incidence dual weak certificates and exact real CLDUI PPT contact obstruction. -/
import D5.S3.Quantum.Recovery.Projection.LiteralDirectedRoot
import Mathlib.Tactic
open scoped BigOperators
open IncidenceRecoveryCone
namespace D5.S3.Quantum.Recovery.Projection.PPTIncidenceDual
noncomputable section
set_option autoImplicit false
variable {I : Type*} [Fintype I]

def momentEnergy (M L N : I → I → ℝ) : ℝ :=
  (∑ i,∑ j,M i j*N i j)-(∑ i,∑ j,L i j)

def realPSD (L : I → I → ℝ) : Prop :=
  (∀ i j,L i j=L j i) ∧ ∀ v : I → ℝ,0≤∑ i,∑ j,L i j*v i*v j

def pptMoment (L N : I → I → ℝ) : Prop :=
  realPSD L ∧ (∀ i j,0≤N i j) ∧
  (∀ i,N i i=L i i) ∧ (∀ i j,(L i j)^2≤N i j*N j i)

def pptRowGate (t : ℝ) (B : I → I → ℝ) : Prop :=
  ∀ L N : I → I → ℝ,pptMoment L N→0≤momentEnergy (fun i j=>t+B i j) L N

def prodL (x y : I → ℝ) (i j : I) : ℝ := (x i*y i)*(x j*y j)
def prodN (x y : I → ℝ) (i j : I) : ℝ := (y i)^2*(x j)^2

theorem prod_psd (z : I → ℝ) : realPSD (fun i j=>z i*z j) := by
  constructor
  · intro i j; ring
  · intro v
    have h : (∑ i,∑ j,z i*z j*v i*v j)=(∑ i,z i*v i)^2 := by
      rw [pow_two,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [h]
    positivity

theorem product_ppt (x y : I → ℝ) : pptMoment (prodL x y) (prodN x y) := by
  refine ⟨prod_psd _,?_,?_,?_⟩
  · intro i j; unfold prodN; positivity
  · intro i; unfold prodL prodN; ring
  · intro i j; unfold prodL prodN; ring_nf; exact le_rfl

theorem shifted_product_energy (t : ℝ) (B : I → I → ℝ) (x y : I → ℝ) :
    momentEnergy (fun i j=>t+B i j) (prodL x y) (prodN x y)=rowQuartic t B x y := by
  unfold momentEnergy prodL prodN rowQuartic
  have hL : (∑ i,∑ j,(x i*y i)*(x j*y j))=(∑ i,x i*y i)^2 := by
    rw [pow_two,Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  have hN : (∑ i,∑ j,(t+B i j)*((y i)^2*(x j)^2)) =
      t*(∑ j,(x j)^2)*(∑ i,(y i)^2)+(∑ i,∑ j,B i j*(x j)^2*(y i)^2) := by
    have he (i j : I) : (t+B i j)*((y i)^2*(x j)^2)=
        t*(x j)^2*(y i)^2+B i j*(x j)^2*(y i)^2 := by ring
    simp_rw [he,Finset.sum_add_distrib]
    have ht : (∑ i,∑ j,t*(x j)^2*(y i)^2)=t*(∑ j,(x j)^2)*(∑ i,(y i)^2) := by
      simp_rw [←Finset.sum_mul,←Finset.mul_sum]
    rw [ht]
  rw [hL,hN]

theorem ppt_implies_actual_gate (t : ℝ) (B : I → I → ℝ) (H : pptRowGate t B) :
    ∀ p q : I → ℝ,prob p → prob q → rowProbability t B p q := by
  apply (quartic_all_iff_probability _ _).1
  intro x y
  rw [←shifted_product_energy]
  exact H _ _ (product_ppt x y)

def contactN (M : I → I → ℝ) (x y : I → ℝ) (i j : I) : ℝ :=
  (x i*y i)*(x j*y j)*Real.sqrt (M j i/M i j)

def flow (M : I → I → ℝ) (x y : I → ℝ) (i j : I) : ℝ :=
  Real.sqrt (M i j)*y i*x j

def defect (M : I → I → ℝ) (x y : I → ℝ) : ℝ :=
  (1/2:ℝ)*(∑ i,∑ j,(flow M x y i j-flow M x y j i)^2)

theorem contact_pair_ppt (M : I → I → ℝ) (x y : I → ℝ)
    (hM : ∀ i j,0<M i j) (hx : ∀ i,0≤x i) (hy : ∀ i,0≤y i) :
    pptMoment (prodL x y) (contactN M x y) := by
  refine ⟨prod_psd _,?_,?_,?_⟩
  · intro i j
    unfold contactN
    positivity [hx i,hx j,hy i,hy j]
  · intro i
    simp [contactN,prodL,(hM i i).ne']
  · intro i j
    have he : Real.sqrt (M j i/M i j)*Real.sqrt (M i j/M j i)=1 := by
      rw [←Real.sqrt_mul (div_nonneg (hM j i).le (hM i j).le)]
      have h : M j i/M i j*(M i j/M j i)=1 := by field_simp [(hM i j).ne',(hM j i).ne']
      rw [h,Real.sqrt_one]
    unfold contactN prodL
    apply le_of_eq
    calc
      ((x i*y i)*(x j*y j))^2 =
        ((x i*y i)*(x j*y j))^2*(Real.sqrt (M j i/M i j)*Real.sqrt (M i j/M j i)) := by rw [he,mul_one]
      _ = _ := by ring

omit [Fintype I] in theorem flow_sq (M : I → I → ℝ) (x y : I → ℝ) (hM : ∀ i j,0<M i j) (i j : I) :
    (flow M x y i j)^2=M i j*(y i)^2*(x j)^2 := by
  simp [flow,mul_pow,Real.sq_sqrt (hM i j).le]

omit [Fintype I] in theorem contact_flow (M : I → I → ℝ) (x y : I → ℝ) (hM : ∀ i j,0<M i j) (i j : I) :
    M i j*contactN M x y i j=flow M x y i j*flow M x y j i := by
  unfold contactN flow
  rw [Real.sqrt_div (hM j i).le]
  have hp := Real.sqrt_pos.2 (hM i j)
  have hs := Real.sq_sqrt (hM i j).le
  have hmul : M i j/Real.sqrt (M i j)=Real.sqrt (M i j) := by
    field_simp [hp.ne']
    nlinarith
  calc
    _ = (M i j/Real.sqrt (M i j))*Real.sqrt (M j i)*(x i*y i)*(x j*y j) := by ring
    _ = _ := by rw [hmul]; ring

theorem sym_square_identity (a : I → I → ℝ) :
    (∑ i,∑ j,a i j*a j i)=(∑ i,∑ j,(a i j)^2)-(1/2:ℝ)*(∑ i,∑ j,(a i j-a j i)^2) := by
  have he (i j : I) : (a i j-a j i)^2=(a i j)^2+(a j i)^2-2*(a i j*a j i) := by ring
  simp_rw [he,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum]
  have hs : (∑ i,∑ j,(a j i)^2)=(∑ i,∑ j,(a i j)^2) := Finset.sum_comm
  rw [hs]
  ring

theorem contact_defect_identity (t : ℝ) (B : I → I → ℝ) (x y : I → ℝ)
    (hM : ∀ i j,0<t+B i j) :
    momentEnergy (fun i j=>t+B i j) (prodL x y) (contactN (fun i j=>t+B i j) x y)=
      rowQuartic t B x y-defect (fun i j=>t+B i j) x y := by
  let M : I → I → ℝ := fun i j=>t+B i j
  change momentEnergy M (prodL x y) (contactN M x y)=_
  rw [←shifted_product_energy t B x y]
  change _=momentEnergy M (prodL x y) (prodN x y)-defect M x y
  unfold momentEnergy defect
  simp_rw [contact_flow M x y hM]
  rw [sym_square_identity]
  simp_rw [flow_sq M x y hM]
  have he (i j : I) : M i j*(y i)^2*(x j)^2=M i j*prodN x y i j := by
    unfold prodN; ring
  simp_rw [he]
  ring

theorem ppt_contact_stability (t : ℝ) (B : I → I → ℝ) (x y : I → ℝ)
    (hM : ∀ i j,0<t+B i j) (hx : ∀ i,0≤x i) (hy : ∀ i,0≤y i)
    (H : pptRowGate t B) :
    defect (fun i j=>t+B i j) x y≤rowQuartic t B x y := by
  have hh := H _ _ (contact_pair_ppt _ _ _ hM hx hy)
  rw [contact_defect_identity t B x y hM] at hh
  linarith

theorem strict_contact_not_ppt (t : ℝ) (B : I → I → ℝ) (x y : I → ℝ)
    (hM : ∀ i j,0<t+B i j) (hx : ∀ i,0≤x i) (hy : ∀ i,0≤y i)
    (htight : rowQuartic t B x y=0)
    (hskew : ∃ i j,flow (fun i j=>t+B i j) x y i j ≠ flow (fun i j=>t+B i j) x y j i) :
    ¬pptRowGate t B := by
  intro H
  have hh := ppt_contact_stability t B x y hM hx hy H
  rw [htight] at hh
  obtain ⟨i,j,hij⟩ := hskew
  have hpos : 0<defect (fun i j=>t+B i j) x y := by
    unfold defect
    apply mul_pos (by norm_num)
    apply Finset.sum_pos' (fun _ _=>Finset.sum_nonneg (fun _ _=>sq_nonneg _))
    refine ⟨i,Finset.mem_univ i,?_⟩
    exact Finset.sum_pos' (fun _ _=>sq_nonneg _) ⟨j,Finset.mem_univ j,sq_pos_of_ne_zero (sub_ne_zero.mpr hij)⟩
  exact (not_lt_of_ge hh) hpos

def beta (e : ℝ) (v : I → ℝ) (j : I) : ℝ := 1+e*(v j)^2

def deficit (o : I → I → Bool) (η : ℝ) (v : I → ℝ) (i j : I) : ℝ :=
  if o i j then (1-η)*(v i-v j)^2 else 0

def rankTwoL (r v : I → ℝ) (e : ℝ) (i j : I) : ℝ :=
  r i*r j*(1+e*v i*v j)

def rankTwoN (r v : I → ℝ) (o : I → I → Bool) (η e : ℝ) (i j : I) : ℝ :=
  r i*r j*(beta e v j-e*deficit o η v i j)

theorem sum_outer (a b : I → ℝ) :
    (∑ i,∑ j,a i*b j)=(∑ i,a i)*(∑ j,b j) := by
  simp_rw [←Finset.mul_sum,←Finset.sum_mul]

theorem sum_scaled_outer (a b : I → ℝ) (e : ℝ) :
    (∑ i,∑ j,e*a i*b j)=e*((∑ i,a i)*(∑ j,b j)) := by
  have he (i j : I) : e*a i*b j=e*(a i*b j) := by ring
  calc
    _ = ∑ i,∑ j,e*(a i*b j) := by simp_rw [he]
    _ = e*(∑ i,∑ j,a i*b j) := by simp only [Finset.mul_sum]
    _ = _ := by rw [sum_outer]

theorem rankTwo_psd (r v : I → ℝ) (e : ℝ) (he : 0≤e) :
    realPSD (rankTwoL r v e) := by
  constructor
  · intro i j; unfold rankTwoL; ring
  · intro x
    have h : (∑ i,∑ j,rankTwoL r v e i j*x i*x j)=
        (∑ i,r i*x i)^2+e*(∑ i,r i*v i*x i)^2 := by
      have heq (i j : I) : rankTwoL r v e i j*x i*x j =
          (r i*x i)*(r j*x j)+e*(r i*v i*x i)*(r j*v j*x j) := by
        unfold rankTwoL; ring
      simp_rw [heq,Finset.sum_add_distrib]
      rw [sum_outer (fun i=>r i*x i) (fun i=>r i*x i),
        sum_scaled_outer (fun i=>r i*v i*x i) (fun i=>r i*v i*x i) e]
      ring
    rw [h]
    positivity

omit [Fintype I] in theorem oriented_deficit_pair (r v : I → ℝ) (o : I → I → Bool)
    (η e : ℝ) (i j : I) (hij : o i j=true) (hji : o j i=false) :
    rankTwoN r v o η e i j*rankTwoN r v o η e j i-(rankTwoL r v e i j)^2 =
      (r i*r j)^2*e*(v i-v j)^2*(η-e*(1-η)*(v i)^2) := by
  simp [rankTwoN,rankTwoL,beta,deficit,hij,hji]
  ring

theorem rankTwo_ppt [DecidableEq I] (r v : I → ℝ) (o : I → I → Bool)
    (η e : ℝ) (hr : ∀ i,0≤r i) (_hη : 0≤η) (_hη1 : η≤1) (he : 0≤e)
    (hdiag : ∀ i,o i i=false)
    (hpair : ∀ i j,i≠j → o i j= !(o j i))
    (hpar : ∀ i,e*(1-η)*(v i)^2≤η)
    (hpos : ∀ i j,e*(1-η)*(v i-v j)^2≤1) :
    pptMoment (rankTwoL r v e) (rankTwoN r v o η e) := by
  refine ⟨rankTwo_psd r v e he,?_,?_,?_⟩
  · intro i j
    unfold rankTwoN beta deficit
    apply mul_nonneg (mul_nonneg (hr i) (hr j))
    cases h : o i j
    · simp; positivity
    · simp
      nlinarith only [hpos i j,mul_nonneg he (sq_nonneg (v j))]
  · intro i
    unfold rankTwoN rankTwoL beta deficit
    simp only [hdiag,Bool.false_eq_true,ite_false,mul_zero,sub_zero]
    ring
  · intro i j
    by_cases hij : i=j
    · subst j
      simp [rankTwoN,rankTwoL,beta,deficit,hdiag,pow_two]
      ring_nf
      exact le_rfl
    · have hh := hpair i j hij
      cases h : o i j
      · have h' : o j i=true := by cases hj : o j i <;> simp_all
        have hp := oriented_deficit_pair r v o η e j i h' h
        have hn : 0≤(r j*r i)^2*e*(v j-v i)^2*(η-e*(1-η)*(v j)^2) := by
          positivity [sub_nonneg.mpr (hpar j)]
        rw [←hp] at hn
        have heq : rankTwoL r v e j i=rankTwoL r v e i j := (rankTwo_psd r v e he).1 j i
        rw [heq,mul_comm (rankTwoN r v o η e j i)] at hn
        exact sub_nonneg.mp hn
      · have h' : o j i=false := by cases hj : o j i <;> simp_all
        have hp := oriented_deficit_pair r v o η e i j h h'
        have hn : 0≤(r i*r j)^2*e*(v i-v j)^2*(η-e*(1-η)*(v i)^2) := by
          positivity [sub_nonneg.mpr (hpar i)]
        rw [←hp] at hn
        exact sub_nonneg.mp hn

def filteredN (h : I → ℝ) (N : I → I → ℝ) (i j : I) : ℝ := (h i/h j)*N i j

theorem filter_ppt (h : I → ℝ) (L N : I → I → ℝ) (hh : ∀ i,0<h i)
    (H : pptMoment L N) : pptMoment L (filteredN h N) := by
  refine ⟨H.1,?_,?_,?_⟩
  · intro i j
    exact mul_nonneg (div_nonneg (hh i).le (hh j).le) (H.2.1 i j)
  · intro i
    simp [filteredN,(hh i).ne',H.2.2.1]
  · intro i j
    have he : filteredN h N i j*filteredN h N j i=N i j*N j i := by
      unfold filteredN
      field_simp [(hh i).ne',(hh j).ne']
    rw [he]
    exact H.2.2.2 i j

def gaugeA (t : ℝ) (B : I → I → ℝ) (r h : I → ℝ) (i j : I) : ℝ :=
  r i*r j*(h i/h j)*(t+B i j)

def orientedF (ell : I → I → ℝ) (v : I → ℝ) (o : I → I → Bool) : ℝ :=
  ∑ i,∑ j,ell i j*(if o i j then (v i-v j)^2 else 0)

def canonicalE (r v : I → ℝ) (ell : I → I → ℝ) (o : I → I → Bool) : ℝ :=
  (∑ i,r i*(v i)^2)-(∑ i,r i*v i)^2-orientedF ell v o

theorem rankTwo_sum (r v : I → ℝ) (e : ℝ) :
    (∑ i,∑ j,rankTwoL r v e i j)=(∑ i,r i)^2+e*(∑ i,r i*v i)^2 := by
  have heq (i j : I) : rankTwoL r v e i j=r i*r j+e*(r i*v i)*(r j*v j) := by
    unfold rankTwoL; ring
  simp_rw [heq,Finset.sum_add_distrib]
  rw [sum_outer r r,sum_scaled_outer (fun i=>r i*v i) (fun i=>r i*v i) e]
  ring

theorem deficit_sum (ell : I → I → ℝ) (v : I → ℝ) (o : I → I → Bool) (η : ℝ) :
    (∑ i,∑ j,ell i j*deficit o η v i j)=(1-η)*orientedF ell v o := by
  have heq (i j : I) : ell i j*deficit o η v i j=
      (1-η)*(ell i j*(if o i j then (v i-v j)^2 else 0)) := by
    unfold deficit
    split <;> ring
  simp_rw [heq,←Finset.mul_sum,orientedF]

theorem gauge_energy (t : ℝ) (B : I → I → ℝ) (r h v : I → ℝ)
    (o : I → I → Bool) (η e : ℝ) :
    momentEnergy (fun i j=>t+B i j) (rankTwoL r v e) (filteredN h (rankTwoN r v o η e)) =
      (∑ i,∑ j,gaugeA t B r h i j*(beta e v j-e*deficit o η v i j))-
      (∑ i,∑ j,rankTwoL r v e i j) := by
  unfold momentEnergy
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  unfold gaugeA filteredN rankTwoN
  ring

theorem quantitative_ppt_obstruction [DecidableEq I] (t δ η e : ℝ) (B : I → I → ℝ)
    (r h v s : I → ℝ) (ell : I → I → ℝ) (o : I → I → Bool)
    (hr : ∀ i,0≤r i) (hh : ∀ i,0<h i) (hr1 : ∑ i,r i=1)
    (hη : 0≤η) (hη1 : η≤1) (he : 0≤e)
    (hdiag : ∀ i,o i i=false)
    (hpair : ∀ i j,i≠j → o i j= !(o j i))
    (hpar : ∀ i,e*(1-η)*(v i)^2≤η)
    (hpos : ∀ i j,e*(1-η)*(v i-v j)^2≤1)
    (hcap : ∀ j,(∑ i,gaugeA t B r h i j)≤r j+δ*s j)
    (hfloor : ∀ i j,ell i j≤gaugeA t B r h i j)
    (H : pptRowGate t B) :
    e*(-canonicalE r v ell o-η*orientedF ell v o)≤
      δ*(∑ j,beta e v j*s j) := by
  have hp := H _ _ (filter_ppt h _ _ hh (rankTwo_ppt r v o η e hr hη hη1 he hdiag hpair hpar hpos))
  rw [gauge_energy,rankTwo_sum,hr1] at hp
  have hposβ (j : I) : 0≤beta e v j := by unfold beta; positivity
  have hd (i j : I) : 0≤deficit o η v i j := by
    unfold deficit
    split <;> positivity [sub_nonneg.mpr hη1]
  have hc : (∑ i,∑ j,gaugeA t B r h i j*beta e v j)≤
      (∑ j,beta e v j*r j)+δ*(∑ j,beta e v j*s j) := by
    rw [Finset.sum_comm]
    have hh' : (∑ j,∑ i,gaugeA t B r h i j*beta e v j)≤
        ∑ j,(r j+δ*s j)*beta e v j := by
      apply Finset.sum_le_sum
      intro j _
      rw [←Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hcap j) (hposβ j)
    apply hh'.trans_eq
    have heq (j : I) : (r j+δ*s j)*beta e v j=beta e v j*r j+δ*(beta e v j*s j) := by ring
    simp_rw [heq,Finset.sum_add_distrib,←Finset.mul_sum]
  have hf : (1-η)*orientedF ell v o≤ (∑ i,∑ j,gaugeA t B r h i j*deficit o η v i j) := by
    rw [←deficit_sum]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    exact mul_le_mul_of_nonneg_right (hfloor i j) (hd i j)
  have heq (i j : I) : gaugeA t B r h i j*(beta e v j-e*deficit o η v i j)=
      gaugeA t B r h i j*beta e v j-e*(gaugeA t B r h i j*deficit o η v i j) := by ring
  simp_rw [heq,Finset.sum_sub_distrib,←Finset.mul_sum] at hp
  have hβ : (∑ j,beta e v j*r j)=1+e*(∑ j,r j*(v j)^2) := by
    have heq' (j : I) : beta e v j*r j=r j+e*(r j*(v j)^2) := by unfold beta; ring
    simp_rw [heq',Finset.sum_add_distrib,←Finset.mul_sum,hr1]
  rw [hβ] at hc
  have hmul := mul_le_mul_of_nonneg_left hf he
  unfold canonicalE
  linarith

section Global
variable {R : Type*} [Fintype R]
theorem allocation_dual_bound (B C N : R → I → I → ℝ) (γ price : I → ℝ)
    (hB : ∀ a i j,0≤B a i j) (hprice : ∀ j,0≤price j)
    (hcap : ∀ j,(∑ a,∑ i,C a i j*B a i j)≤γ j)
    (hdom : ∀ a i j,N a i j≤price j*C a i j) :
    (∑ a,∑ i,∑ j,B a i j*N a i j)≤∑ j,price j*γ j := by
  have hh : (∑ a,∑ i,∑ j,B a i j*N a i j)≤
      ∑ a,∑ i,∑ j,price j*(C a i j*B a i j) := by
    apply Finset.sum_le_sum
    intro a _
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    have hb := mul_le_mul_of_nonneg_left (hdom a i j) (hB a i j)
    linarith only [hb,show B a i j*(price j*C a i j)=price j*(C a i j*B a i j) by ring]
  apply hh.trans
  rw [Finset.sum_comm (f:=fun a i=>∑ j,price j*(C a i j*B a i j))]
  simp_rw [Finset.sum_comm (f:=fun a j=>price j*(C a _ j*B a _ j))]
  rw [Finset.sum_comm (f:=fun i j=>∑ a,price j*(C a i j*B a i j))]
  apply Finset.sum_le_sum
  intro j _
  simp_rw [←Finset.mul_sum]
  rw [Finset.sum_comm (f:=fun i a=>C a i j*B a i j)]
  exact mul_le_mul_of_nonneg_left (hcap j) (hprice j)

theorem global_ppt_dual_lower (t : ℝ) (B C L N : R → I → I → ℝ) (γ price : I → ℝ)
    (hB : ∀ a i j,0≤B a i j) (hprice : ∀ j,0≤price j)
    (hcap : ∀ j,(∑ a,∑ i,C a i j*B a i j)≤γ j)
    (hdom : ∀ a i j,N a i j≤price j*C a i j)
    (H : ∀ a,pptRowGate t (B a))
    (hP : ∀ a,pptMoment (L a) (N a))
    (hnorm : (∑ a,∑ i,∑ j,N a i j)=1) :
    (∑ a,∑ i,∑ j,L a i j)-(∑ j,price j*γ j)≤t := by
  have hgate (a : R) := H a (L a) (N a) (hP a)
  have hsum := Finset.sum_nonneg (fun a (_ : a ∈ Finset.univ)=>hgate a)
  have heq (a : R) : momentEnergy (fun i j=>t+B a i j) (L a) (N a)=
      t*(∑ i,∑ j,N a i j)+(∑ i,∑ j,B a i j*N a i j)-(∑ i,∑ j,L a i j) := by
    unfold momentEnergy
    simp_rw [add_mul,Finset.sum_add_distrib,←Finset.mul_sum]
  simp_rw [heq,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum] at hsum
  rw [hnorm] at hsum
  have hh := allocation_dual_bound B C N γ price hB hprice hcap hdom
  linarith

variable {J : Type*} [Fintype J] [DecidableEq R]
def routeMoment (a : J → R) (w : J → ℝ) (p q : J → I → ℝ) (b : R) (i j : I) : ℝ :=
  ∑ k,if b=a k then w k*q k i*p k j else 0

theorem law_moment_identity (a : J → R) (w : J → ℝ) (p q : J → I → ℝ)
    (B : R → I → I → ℝ) :
    (∑ k,w k*(∑ i,∑ j,B (a k) i j*p k j*q k i))=
      ∑ b,∑ i,∑ j,B b i j*routeMoment a w p q b i j := by
  let f : R → I → I → J → ℝ := fun b i j k=>
    B b i j*(if b=a k then w k*q k i*p k j else 0)
  have hf : (∑ b,∑ i,∑ j,B b i j*routeMoment a w p q b i j)=
      ∑ b,∑ i,∑ j,∑ k,f b i j k := by
    simp_rw [routeMoment,Finset.mul_sum,f]
  rw [hf]
  have hs : (∑ b,∑ i,∑ j,∑ k,f b i j k)=
      ∑ k,∑ i,∑ j,∑ b,f b i j k := by
    calc
      _ = ∑ b,∑ i,∑ k,∑ j,f b i j k := by
        apply Finset.sum_congr rfl
        intro b _
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_comm
      _ = ∑ b,∑ k,∑ i,∑ j,f b i j k := by
        apply Finset.sum_congr rfl
        intro b _
        exact Finset.sum_comm
      _ = ∑ k,∑ b,∑ i,∑ j,f b i j k := Finset.sum_comm
      _ = ∑ k,∑ i,∑ b,∑ j,f b i j k := by
        apply Finset.sum_congr rfl
        intro k _
        exact Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_comm
  rw [hs]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [f,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  ring

theorem global_product_law_dual_lower (t : ℝ) (B C : R → I → I → ℝ)
    (γ price : I → ℝ) (a : J → R) (w : J → ℝ) (p q : J → I → ℝ)
    (hB : ∀ b i j,0≤B b i j) (hprice : ∀ j,0≤price j)
    (hcap : ∀ j,(∑ b,∑ i,C b i j*B b i j)≤γ j)
    (hdom : ∀ b i j,routeMoment a w p q b i j≤price j*C b i j)
    (H : ∀ k,rowProbability t (B (a k)) (p k) (q k))
    (hw : ∀ k,0≤w k) (hw1 : ∑ k,w k=1) :
    (∑ k,w k*(∑ i,Real.sqrt (p k i*q k i))^2)-(∑ j,price j*γ j)≤t := by
  have hsum := Finset.sum_le_sum
    (fun k (_ : k∈Finset.univ)=>mul_le_mul_of_nonneg_left (H k) (hw k))
  simp_rw [mul_add,Finset.sum_add_distrib,←Finset.sum_mul,hw1,one_mul] at hsum
  have hinner (k : J) (i : I) : (∑ j,B (a k) i j*p k j)*q k i =
      ∑ j,B (a k) i j*p k j*q k i := by rw [Finset.sum_mul]
  simp_rw [hinner] at hsum
  rw [law_moment_identity] at hsum
  have hc := allocation_dual_bound B C (routeMoment a w p q) γ price hB hprice hcap hdom
  linarith

end Global

section Literal
open LiteralDirectedRoot

def literalV : Fin 3 → ℝ := ![-3/10,1,0]
def literalO : Fin 3 → Fin 3 → Bool :=
  ![![false,false,false],![true,false,true],![true,false,false]]
def literalEll (t : ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![0,0,0],![l01 t,0,l12 t],![l02 t,0,0]]
def literalSlopeDen : Fin 3 → ℝ := ![35,20,32]
def literalSlope (t : ℝ) (j : Fin 3) : ℝ := r t j/den t j*literalSlopeDen j

theorem literal_F_identity (t : ℝ) :
    orientedF (literalEll t) literalV literalO=(169/100)*l01 t+(9/100)*l02 t+l12 t := by
  norm_num [orientedF,literalEll,literalV,literalO,Fin.sum_univ_three]
  ring

theorem literal_E_identity (t : ℝ) :
    canonicalE (r t) literalV (literalEll t) literalO=Ctest t := by
  rw [canonicalE,literal_F_identity]
  norm_num [Fin.sum_univ_three,literalV,Ctest]
  ring

theorem literal_ppt_bounds (t : ℝ) (htl : lo≤t) (htu : t≤hi) :
    canonicalE (r t) literalV (literalEll t) literalO< -(3/100000:ℝ) ∧
      orientedF (literalEll t) literalV literalO<2/5 := by
  have b_tt : Bnd t (9632423381807900/10000000000000000:ℝ) (9632423381808000/10000000000000000:ℝ) := ⟨by unfold lo at htl; linarith only [htl],by unfold hi at htu; linarith only [htu]⟩
  have b_c0 : Bnd (2:ℝ) (20000000000000000/10000000000000000:ℝ) (20000000000000000/10000000000000000:ℝ) := by norm_num [Bnd]
  have b_c2 : Bnd (5:ℝ) (50000000000000000/10000000000000000:ℝ) (50000000000000000/10000000000000000:ℝ) := by norm_num [Bnd]
  have b_c3 : Bnd (7:ℝ) (70000000000000000/10000000000000000:ℝ) (70000000000000000/10000000000000000:ℝ) := by norm_num [Bnd]
  have b_c5 : Bnd (20:ℝ) (200000000000000000/10000000000000000:ℝ) (200000000000000000/10000000000000000:ℝ) := by norm_num [Bnd]
  have b_c6 : Bnd (17:ℝ) (170000000000000000/10000000000000000:ℝ) (170000000000000000/10000000000000000:ℝ) := by norm_num [Bnd]
  have b_c7 : Bnd (35:ℝ) (350000000000000000/10000000000000000:ℝ) (350000000000000000/10000000000000000:ℝ) := by norm_num [Bnd]
  have b_c8 : Bnd (32:ℝ) (320000000000000000/10000000000000000:ℝ) (320000000000000000/10000000000000000:ℝ) := by norm_num [Bnd]
  let v12 : ℝ := (35:ℝ)*t
  have b_v12 : Bnd v12 (337134818363276500/10000000000000000:ℝ) (337134818363280000/10000000000000000:ℝ) := bmul b_c7 b_tt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v13 : ℝ := v12-(20:ℝ)
  have b_v13 : Bnd v13 (137134818363276500/10000000000000000:ℝ) (137134818363280000/10000000000000000:ℝ) := bsub b_v12 b_c5 (by norm_num) (by norm_num)
  let v14 : ℝ := (20:ℝ)*t
  have b_v14 : Bnd v14 (192648467636158000/10000000000000000:ℝ) (192648467636160000/10000000000000000:ℝ) := bmul b_c5 b_tt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v15 : ℝ := v14-(5:ℝ)
  have b_v15 : Bnd v15 (142648467636158000/10000000000000000:ℝ) (142648467636160000/10000000000000000:ℝ) := bsub b_v14 b_c2 (by norm_num) (by norm_num)
  let v16 : ℝ := (32:ℝ)*t
  have b_v16 : Bnd v16 (308237548217852800/10000000000000000:ℝ) (308237548217856000/10000000000000000:ℝ) := bmul b_c8 b_tt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v17 : ℝ := v16-(17:ℝ)
  have b_v17 : Bnd v17 (138237548217852800/10000000000000000:ℝ) (138237548217856000/10000000000000000:ℝ) := bsub b_v16 b_c6 (by norm_num) (by norm_num)
  let v18 : ℝ := (5:ℝ)/v13
  have b_v18 : Bnd v18 (3646047050395793/10000000000000000:ℝ) (3646047050395887/10000000000000000:ℝ) := bdiv b_c2 b_v13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v19 : ℝ := (7:ℝ)/v15
  have b_v19 : Bnd v19 (4907168030612316/10000000000000000:ℝ) (4907168030612386/10000000000000000:ℝ) := bdiv b_c3 b_v15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v20 : ℝ := (2:ℝ)/v17
  have b_v20 : Bnd v20 (1446784918991830/10000000000000000:ℝ) (1446784918991864/10000000000000000:ℝ) := bdiv b_c0 b_v17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v24 : ℝ := t*v18
  have b_v24 : Bnd v24 (3512026885940416/10000000000000000:ℝ) (3512026885940544/10000000000000000:ℝ) := bmul b_tt b_v18 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v25 : ℝ := v24*v19
  have b_v25 : Bnd v25 (1723410605733773/10000000000000000:ℝ) (1723410605733862/10000000000000000:ℝ) := bmul b_v24 b_v19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v26 : ℝ := v25*v15
  have b_v26 : Bnd v26 (24584188201582557/10000000000000000:ℝ) (24584188201584172/10000000000000000:ℝ) := bmul b_v25 b_v15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v27 : ℝ := v26/v13
  have b_v27 : Bnd v27 (1792702137575103/10000000000000000:ℝ) (1792702137575267/10000000000000000:ℝ) := bdiv b_v26 b_v13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v28 : ℝ := t*v19
  have b_v28 : Bnd v28 (4726792007653029/10000000000000000:ℝ) (4726792007653147/10000000000000000:ℝ) := bmul b_tt b_v19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v29 : ℝ := v28*v20
  have b_v29 : Bnd v29 (683865139188351/10000000000000000:ℝ) (683865139188385/10000000000000000:ℝ) := bmul b_v28 b_v20 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v30 : ℝ := v29*v15
  have b_v30 : Bnd v30 (9755231417500617/10000000000000000:ℝ) (9755231417501240/10000000000000000:ℝ) := bmul b_v29 b_v15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v31 : ℝ := v30/v17
  have b_v31 : Bnd v31 (705686084805759/10000000000000000:ℝ) (705686084805821/10000000000000000:ℝ) := bdiv b_v30 b_v17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v32 : ℝ := t*v18
  have b_v32 : Bnd v32 (3512026885940416/10000000000000000:ℝ) (3512026885940544/10000000000000000:ℝ) := bmul b_tt b_v18 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v33 : ℝ := v32*v20
  have b_v33 : Bnd v33 (508114753367243/10000000000000000:ℝ) (508114753367274/10000000000000000:ℝ) := bmul b_v32 b_v20 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v34 : ℝ := v33*v17
  have b_v34 : Bnd v34 (7024053771880663/10000000000000000:ℝ) (7024053771881255/10000000000000000:ℝ) := bmul b_v33 b_v17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v35 : ℝ := v34/v13
  have b_v35 : Bnd v35 (512200610735738/10000000000000000:ℝ) (512200610735796/10000000000000000:ℝ) := bdiv b_v34 b_v13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v36 : ℝ := v18-v27
  have b_v36 : Bnd v36 (1853344912820526/10000000000000000:ℝ) (1853344912820784/10000000000000000:ℝ) := bsub b_v18 b_v27 (by norm_num) (by norm_num)
  let v37 : ℝ := v36-v35
  have b_v37 : Bnd v37 (1341144302084730/10000000000000000:ℝ) (1341144302085046/10000000000000000:ℝ) := bsub b_v36 b_v35 (by norm_num) (by norm_num)
  let v40 : ℝ := v19-v27
  have b_v40 : Bnd v40 (3114465893037049/10000000000000000:ℝ) (3114465893037283/10000000000000000:ℝ) := bsub b_v19 b_v27 (by norm_num) (by norm_num)
  let v41 : ℝ := v40-v31
  have b_v41 : Bnd v41 (2408779808231228/10000000000000000:ℝ) (2408779808231524/10000000000000000:ℝ) := bsub b_v40 b_v31 (by norm_num) (by norm_num)
  let v118 : ℝ := v18*v18
  have b_v118 : Bnd v118 (1329365909369986/10000000000000000:ℝ) (1329365909370055/10000000000000000:ℝ) := bmul b_v18 b_v18 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v119 : ℝ := v37-v118
  have b_v119 : Bnd v119 (11778392714675/10000000000000000:ℝ) (11778392715060/10000000000000000:ℝ) := bsub b_v37 b_v118 (by norm_num) (by norm_num)
  have b_c120 : Bnd (9/100:ℝ) (900000000000000/10000000000000000:ℝ) (900000000000000/10000000000000000:ℝ) := by norm_num [Bnd]
  let v121 : ℝ := v119*(9/100:ℝ)
  have b_v121 : Bnd v121 (1060055344320/10000000000000000:ℝ) (1060055344356/10000000000000000:ℝ) := bmul b_v119 b_c120 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v122 : ℝ := v19*v19
  have b_v122 : Bnd v122 (2408029808066355/10000000000000000:ℝ) (2408029808066425/10000000000000000:ℝ) := bmul b_v19 b_v19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v123 : ℝ := v41-v122
  have b_v123 : Bnd v123 (750000164803/10000000000000000:ℝ) (750000165169/10000000000000000:ℝ) := bsub b_v41 b_v122 (by norm_num) (by norm_num)
  let v124 : ℝ := v121+v123
  have b_v124 : Bnd v124 (1810055509123/10000000000000000:ℝ) (1810055509525/10000000000000000:ℝ) := badd b_v121 b_v123 (by norm_num) (by norm_num)
  have b_c125 : Bnd (6/10:ℝ) (6000000000000000/10000000000000000:ℝ) (6000000000000000/10000000000000000:ℝ) := by norm_num [Bnd]
  let v126 : ℝ := v18*v19
  have b_v126 : Bnd v126 (1789176552381056/10000000000000000:ℝ) (1789176552381129/10000000000000000:ℝ) := bmul b_v18 b_v19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v127 : ℝ := v27-v126
  have b_v127 : Bnd v127 (3525585193974/10000000000000000:ℝ) (3525585194211/10000000000000000:ℝ) := bsub b_v27 b_v126 (by norm_num) (by norm_num)
  let v128 : ℝ := (6/10:ℝ)*v127
  have b_v128 : Bnd v128 (2115351116384/10000000000000000:ℝ) (2115351116527/10000000000000000:ℝ) := bmul b_c125 b_v127 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v129 : ℝ := v124-v128
  have b_v129 : Bnd v129 (-305295607404/10000000000000000:ℝ) (-305295606859/10000000000000000:ℝ) := bsub b_v124 b_v128 (by norm_num) (by norm_num)
  constructor
  · rw [literal_E_identity]
    change v129< -(3/100000:ℝ)
    linarith only [b_v129.2]
  · rw [literal_F_identity]
    change (169/100:ℝ)*v27+(9/100)*v35+v31<2/5
    linarith only [b_v27.2,b_v35.2,b_v31.2]

theorem literal_gauge_caps (t T : ℝ) (b : Fin 3 → Fin 3 → ℝ)
    (htl : lo≤t) (htu : t≤hi)
    (hcap : ∀ j,(∑ i,n i*b i j)≤cap T j) :
    ∀ j,(∑ i,gaugeA T b (r t) (h t) i j)≤r t j+(T-t)*literalSlope t j := by
  obtain ⟨hd,hr,_,_,_,_,_,_,_⟩ := literal_numerics t htl htu
  have he (i j : Fin 3) : gaugeA T b (r t) (h t) i j =
      (r t j/den t j)*n i*(T+b i j) := by
    unfold gaugeA h r
    field_simp [(hd i).ne',(hd j).ne']
  intro j
  simp_rw [he]
  have hs : (∑ i,r t j/den t j*n i*(T+b i j))=
      (r t j/den t j)*(14*T+∑ i,n i*b i j) := by
    norm_num [Fin.sum_univ_three,n]
    ring
  rw [hs]
  have hh := mul_le_mul_of_nonneg_left
    (show 14*T+(∑ i,n i*b i j)≤14*T+cap T j by linarith [hcap j])
    (div_nonneg (hr j).le (hd j).le)
  apply hh.trans_eq
  have heq : 14*T+cap T j=den t j+(T-t)*literalSlopeDen j := by
    fin_cases j <;> norm_num [cap,den,literalSlopeDen] <;> ring
  rw [heq]
  unfold literalSlope
  field_simp [(hd j).ne']

theorem literal_gauge_floors (t T : ℝ) (b : Fin 3 → Fin 3 → ℝ)
    (htl : lo≤t) (htu : t≤hi) (htT : t≤T) (hb : ∀ i j,0≤b i j) :
    ∀ i j,literalEll t i j≤gaugeA T b (r t) (h t) i j := by
  obtain ⟨hd,hr,_,_,_,_,_,_,_⟩ := literal_numerics t htl htu
  have ht0 : 0<t := by norm_num [lo] at htl; linarith
  have hbase (i j : Fin 3) : t*r t i*r t j*den t i/den t j≤
      gaugeA T b (r t) (h t) i j := by
    have he : gaugeA T b (r t) (h t) i j=
        (r t i*r t j*(den t i/den t j))*(T+b i j) := by
      unfold gaugeA h
      field_simp [(hd j).ne']
    rw [he]
    calc
      _ = (r t i*r t j*(den t i/den t j))*t := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [hb i j]) (by positivity [hr i,hr j,hd i,hd j])
  have hg0 (i j : Fin 3) : 0≤gaugeA T b (r t) (h t) i j :=
    (by positivity [hr i,hr j,ht0,hd i,hd j] : 0≤t*r t i*r t j*den t i/den t j).trans (hbase i j)
  intro i j
  fin_cases i <;> fin_cases j
  all_goals first
    | exact hg0 _ _
    | (change l01 t≤gaugeA T b (r t) (h t) 1 0; calc
        _ = t*r t 1*r t 0*den t 1/den t 0 := by unfold l01; ring
        _ ≤ _ := hbase 1 0)
    | (change l12 t≤gaugeA T b (r t) (h t) 1 2; exact hbase 1 2)
    | (change l02 t≤gaugeA T b (r t) (h t) 2 0; calc
        _ = t*r t 2*r t 0*den t 2/den t 0 := by unfold l02; ring
        _ ≤ _ := hbase 2 0)

theorem literal_slope_bound (t : ℝ) (htl : lo≤t) (htu : t≤hi) (hrt : ∑ i,r t i=1) :
    (∑ i,beta (1/50000) literalV i*literalSlope t i)≤4 := by
  obtain ⟨hd,hr,_,_,_,_,_,_,_⟩ := literal_numerics t htl htu
  have hden (i : Fin 3) : 12≤den t i := by
    norm_num [lo] at htl
    fin_cases i <;> norm_num [den] <;> linarith
  have hsd (i : Fin 3) : 0≤literalSlopeDen i ∧ literalSlopeDen i≤35 := by
    fin_cases i <;> norm_num [literalSlopeDen]
  have hs (i : Fin 3) : 0≤literalSlope t i ∧ literalSlope t i≤3*r t i := by
    unfold literalSlope
    constructor
    · positivity [(hsd i).1,hd i,hr i]
    · have hquot : literalSlopeDen i/den t i≤3 := (div_le_iff₀ (hd i)).2 (by linarith [(hsd i).2,hden i])
      calc
        _ = r t i*(literalSlopeDen i/den t i) := by ring
        _ ≤ r t i*3 := mul_le_mul_of_nonneg_left hquot (hr i).le
        _ = _ := by ring
  have hβ (i : Fin 3) : beta (1/50000) literalV i≤4/3 := by
    fin_cases i <;> norm_num [beta,literalV]
  calc
    _ ≤ ∑ i,4*r t i := by
      apply Finset.sum_le_sum
      intro i _
      calc
        _ ≤ (4/3:ℝ)*(3*r t i) :=
          mul_le_mul (hβ i) (hs i).2 (hs i).1 (by norm_num)
        _ = _ := by ring
    _ = _ := by rw [←Finset.mul_sum,hrt,mul_one]

theorem literal_ppt_gap (t T : ℝ) (htl : lo≤t) (htu : t≤hi) (hrt : ∑ i,r t i=1)
    (hT : (20:ℝ)/21≤T) (b : Fin 3 → Fin 3 → ℝ) (hb : ∀ i j,0≤b i j)
    (hcap : ∀ j,(∑ i,n i*b i j)≤cap T j)
    (H : pptRowGate T b) :
    (1/10000000000:ℝ)<T-t := by
  obtain ⟨hd,hr,_,_,_,_,_,_,_⟩ := literal_numerics t htl htu
  have hh (i : Fin 3) : 0<h t i := by unfold h; positivity [hd i]
  have htT := all_matrices_lower t T htl htu hrt hT b hcap (ppt_implies_actual_gate T b H)
  have hdiag : ∀ i,literalO i i=false := by intro i; fin_cases i <;> decide
  have hpair : ∀ i j,i≠j → literalO i j= !(literalO j i) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | decide
  have hpar : ∀ i:Fin 3,(1/50000:ℝ)*(1-1/50000)*(literalV i)^2≤1/50000 := by
    intro i; fin_cases i <;> norm_num [literalV]
  have hpos : ∀ i j:Fin 3,(1/50000:ℝ)*(1-1/50000)*(literalV i-literalV j)^2≤1 := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [literalV]
  have hq := quantitative_ppt_obstruction T (T-t) (1/50000) (1/50000) b
    (r t) (h t) literalV (literalSlope t) (literalEll t) literalO
    (fun i=>(hr i).le) hh hrt (by norm_num) (by norm_num) (by norm_num)
    hdiag hpair hpar hpos (literal_gauge_caps t T b htl htu hcap)
    (literal_gauge_floors t T b htl htu htT hb) H
  have hE := (literal_ppt_bounds t htl htu).1
  have hF := (literal_ppt_bounds t htl htu).2
  have hs := literal_slope_bound t htl htu hrt
  have hq2 := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr htT)
  linarith only [hq,hE,hF,hq2]

theorem literal_actual_with_ppt_gap :
    ∃ t : ℝ,lo≤t ∧ t≤hi ∧ (∑ i,r t i)=1 ∧
      (∀ i j,0≤LiteralDirectedRoot.B t i j) ∧
      (∀ j,(∑ i,n i*LiteralDirectedRoot.B t i j)=cap t j) ∧
      (∀ p q : Fin 3 → ℝ,prob p → prob q → rowProbability t (LiteralDirectedRoot.B t) p q) ∧
      (∀ T:ℝ,(20:ℝ)/21≤T → ∀ b : Fin 3 → Fin 3 → ℝ,
        (∀ i j,0≤b i j) → (∀ j,(∑ i,n i*b i j)≤cap T j) → pptRowGate T b →
          (1/10000000000:ℝ)<T-t) := by
  obtain ⟨t,htl,htu,hrt⟩ := root_exists
  exact ⟨t,htl,htu,hrt,B_nonnegative t htl htu,B_caps t htl htu,B_full_gate t htl htu hrt,
    fun T hT b hb hcap H=>literal_ppt_gap t T htl htu hrt hT b hb hcap H⟩

end Literal
end
end D5.S3.Quantum.Recovery.Projection.PPTIncidenceDual

#print axioms D5.S3.Quantum.Recovery.Projection.PPTIncidenceDual.prod_psd
#print axioms D5.S3.Quantum.Recovery.Projection.PPTIncidenceDual.product_ppt
#print axioms D5.S3.Quantum.Recovery.Projection.PPTIncidenceDual.shifted_product_energy
#print axioms D5.S3.Quantum.Recovery.Projection.PPTIncidenceDual.ppt_implies_actual_gate
#print axioms D5.S3.Quantum.Recovery.Projection.PPTIncidenceDual.contact_pair_ppt
#print axioms D5.S3.Quantum.Recovery.Projection.PPTIncidenceDual.flow_sq
#print axioms D5.S3.Quantum.Recovery.Projection.PPTIncidenceDual.contact_flow
#print axioms D5.S3.Quantum.Recovery.Projection.PPTIncidenceDual.sym_square_identity
#print axioms D5.S3.Quantum.Recovery.Projection.PPTIncidenceDual.contact_defect_identity
#print axioms D5.S3.Quantum.Recovery.Projection.PPTIncidenceDual.ppt_contact_stability
#print axioms D5.S3.Quantum.Recovery.Projection.PPTIncidenceDual.strict_contact_not_ppt
#print axioms D5.S3.Quantum.Recovery.Projection.PPTIncidenceDual.sum_outer
#print axioms D5.S3.Quantum.Recovery.Projection.PPTIncidenceDual.sum_scaled_outer
#print axioms D5.S3.Quantum.Recovery.Projection.PPTIncidenceDual.rankTwo_psd
#print axioms D5.S3.Quantum.Recovery.Projection.PPTIncidenceDual.oriented_deficit_pair
#print axioms D5.S3.Quantum.Recovery.Projection.PPTIncidenceDual.rankTwo_ppt
#print axioms D5.S3.Quantum.Recovery.Projection.PPTIncidenceDual.filter_ppt
#print axioms D5.S3.Quantum.Recovery.Projection.PPTIncidenceDual.rankTwo_sum
#print axioms D5.S3.Quantum.Recovery.Projection.PPTIncidenceDual.deficit_sum
#print axioms D5.S3.Quantum.Recovery.Projection.PPTIncidenceDual.gauge_energy
#print axioms D5.S3.Quantum.Recovery.Projection.PPTIncidenceDual.quantitative_ppt_obstruction
#print axioms D5.S3.Quantum.Recovery.Projection.PPTIncidenceDual.allocation_dual_bound
#print axioms D5.S3.Quantum.Recovery.Projection.PPTIncidenceDual.global_ppt_dual_lower
#print axioms D5.S3.Quantum.Recovery.Projection.PPTIncidenceDual.law_moment_identity
#print axioms D5.S3.Quantum.Recovery.Projection.PPTIncidenceDual.global_product_law_dual_lower
#print axioms D5.S3.Quantum.Recovery.Projection.PPTIncidenceDual.literal_F_identity
#print axioms D5.S3.Quantum.Recovery.Projection.PPTIncidenceDual.literal_E_identity
#print axioms D5.S3.Quantum.Recovery.Projection.PPTIncidenceDual.literal_ppt_bounds
#print axioms D5.S3.Quantum.Recovery.Projection.PPTIncidenceDual.literal_gauge_caps
#print axioms D5.S3.Quantum.Recovery.Projection.PPTIncidenceDual.literal_gauge_floors
#print axioms D5.S3.Quantum.Recovery.Projection.PPTIncidenceDual.literal_slope_bound
#print axioms D5.S3.Quantum.Recovery.Projection.PPTIncidenceDual.literal_ppt_gap
#print axioms D5.S3.Quantum.Recovery.Projection.PPTIncidenceDual.literal_actual_with_ppt_gap
