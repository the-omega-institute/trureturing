/- GID: D5/S3/Quantum/Recovery/Projection/FourTypeRankedFanIn
   generality: I
   mirror-B: D5/B/S3/Quantum/Recovery/Projection/FourTypeRankedFanIn
   mirror-E: none(waiver:heterogeneous-four-branch-fan-in)
   anchors: []
   utility: none
   digest: Exact four distinct branching types full physical gate optimum with heterogeneous deficient senders and mandatory fan-in. -/
import D5.S3.Quantum.Recovery.Projection.IncidenceRecoveryCone
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace D5.S3.Quantum.Recovery.Projection.FourTypeRankedFanIn
open IncidenceRecoveryCone
noncomputable section
set_option autoImplicit false

def loss : ℝ := (555+Real.sqrt 247265)/1085
def P : ℝ := (31*loss-14)/14
def forward : ℝ := loss*(P^2/((8/7:ℝ)^2)-1)
def ownA : ℝ := loss/14-(8/7)*forward
def ownB : ℝ := (5*loss-4)/16

def branch (i : Fin 4) : ℝ := (i.val:ℝ)+1
def physicalCost (i j : Fin 4) : ℝ :=
  if i=j then (branch i)^2 else 4*branch i
def cap (t : ℝ) (j : Fin 4) : ℝ :=
  if j=3 then 5*t-4 else t
def testX (i : Fin 4) : ℝ :=
  if i=3 then 14*P else 4*branch i

private theorem root_data :
    (969/1000:ℝ)<loss ∧ loss<970/1000 ∧
    1085*loss^2-1110*loss+56=0 := by
  let z := Real.sqrt 247265
  have hz0 : 0≤z := Real.sqrt_nonneg _
  have hz : z^2=247265 := Real.sq_sqrt (by norm_num)
  have hzlo : 497<z := by
    apply (sq_lt_sq₀ (by norm_num : 0≤(497:ℝ)) hz0).1
    nlinarith only [hz]
  have hzhi : z<2487/5 := by
    apply (sq_lt_sq₀ hz0 (by norm_num : 0≤(2487/5:ℝ))).1
    nlinarith only [hz]
  have he : 1085*loss-555=z := by unfold loss z; ring
  have hsq : (1085*loss-555)^2=247265 := by rw [he,hz]
  exact ⟨by linarith only [he,hzlo],by linarith only [he,hzhi],by nlinarith only [hsq]⟩

private theorem P_pos : 0<P := by unfold P; linarith only [root_data.1]
private theorem P_root : P*(35*loss-20)=16 := by unfold P; nlinarith only [root_data.2.2]
private theorem certX_pos (i : Fin 4) : 0<testX i := by
  fin_cases i <;> norm_num [testX,branch]
  linarith only [P_pos]
private theorem branch_pos (i : Fin 4) : 0<branch i := by unfold branch; positivity
private theorem domination (i j : Fin 4) : (branch i)^2≤physicalCost i j := by
  fin_cases i <;> fin_cases j <;> norm_num [branch,physicalCost]
private theorem strict_domination (i j : Fin 4) (hi : i≠3) (hj : i≠j) :
    (branch i)^2<physicalCost i j := by
  fin_cases i <;> fin_cases j <;> norm_num [branch,physicalCost] at *

def colEff (B : Fin 4 → Fin 4 → ℝ) (j : Fin 4) : ℝ :=
  ∑ i, (branch i)^2*B i j
def colPhys (B : Fin 4 → Fin 4 → ℝ) (j : Fin 4) : ℝ :=
  ∑ i, physicalCost i j*B i j

private theorem col_le (B : Fin 4 → Fin 4 → ℝ)
    (hB : ∀ i j,0≤B i j) (j : Fin 4) : colEff B j≤colPhys B j := by
  unfold colEff colPhys
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (domination i j) (hB i j)

private theorem test_xsq : (∑ i : Fin 4,(testX i)^2)=224+196*P^2 := by
  simp [Fin.sum_univ_four,testX,branch]
  ring
private theorem test_ysq : (∑ i : Fin 4,(branch i)^2)=30 := by
  norm_num [Fin.sum_univ_four,branch]
private theorem test_dot : (∑ i : Fin 4,testX i*branch i)=56*(1+P) := by
  simp [Fin.sum_univ_four,testX,branch]
  ring
private theorem test_cap (t : ℝ) :
    (∑ i : Fin 4,(testX i)^2*cap t i)=224*t+196*P^2*(5*t-4) := by
  simp [Fin.sum_univ_four,testX,branch,cap]
  ring
private theorem test_bilinear (B : Fin 4 → Fin 4 → ℝ) :
    (∑ l,∑ i,B l i*(testX i)^2*(branch l)^2)=
      ∑ j,(testX j)^2*colEff B j := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  unfold colEff
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem root_certificate :
    (56*(1+P))^2=30*loss*(224+196*P^2)+224*loss+196*P^2*(5*loss-4) := by
  have h1 : 31*loss=14*(P+1) := by unfold P; ring
  have h2 := congrArg (fun z : ℝ => z*P) P_root
  nlinarith only [h1,h2]

private theorem tested_budget (t : ℝ) (B : Fin 4 → Fin 4 → ℝ)
    (hB : ∀ i j,0≤B i j) (hcap : ∀ j,colPhys B j≤cap t j) :
    (∑ j,(testX j)^2*colEff B j)≤∑ j,(testX j)^2*cap t j := by
  apply Finset.sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_left ((col_le B hB j).trans (hcap j)) (sq_nonneg _)

/-- Full arbitrary actual four-distinct-branch probability-pair gate
and literal source budgets imply the exact radical loss bound. -/
theorem actual_fourtype_lower (t : ℝ) (B : Fin 4 → Fin 4 → ℝ)
    (hB : ∀ i j,0≤B i j) (hcap : ∀ j,colPhys B j≤cap t j)
    (H : ∀ p q : Fin 4 → ℝ,prob p → prob q → rowProbability t B p q) :
    loss≤t := by
  have h := (quartic_all_iff_probability t B).2 H testX branch
  unfold rowQuartic at h
  rw [test_xsq,test_ysq,test_bilinear,test_dot] at h
  have hb := tested_budget t B hB hcap
  rw [test_cap] at hb
  have hineq : (56*(1+P))^2≤30*t*(224+196*P^2)+224*t+196*P^2*(5*t-4) := by linarith only [h,hb]
  by_contra! hh
  have hpos : 0<6944+6860*P^2 := by positivity
  have hlt := mul_pos (sub_pos.mpr hh) hpos
  nlinarith only [hineq,root_certificate,hlt]

private theorem optimal_cols (B : Fin 4 → Fin 4 → ℝ)
    (hB : ∀ i j,0≤B i j) (hcap : ∀ j,colPhys B j≤cap loss j)
    (H : ∀ p q : Fin 4 → ℝ,prob p → prob q → rowProbability loss B p q) :
    (∀ j,colEff B j=cap loss j) ∧ rowQuartic loss B testX branch=0 := by
  have h := (quartic_all_iff_probability loss B).2 H testX branch
  have h' := h
  unfold rowQuartic at h'
  rw [test_xsq,test_ysq,test_bilinear,test_dot] at h'
  have hb := tested_budget loss B hB hcap
  rw [test_cap] at hb
  have he : (∑ j,(testX j)^2*colEff B j)=∑ j,(testX j)^2*cap loss j := by
    rw [test_cap]
    linarith only [h',hb,root_certificate]
  let f := fun j : Fin 4 => (testX j)^2*(cap loss j-colEff B j)
  have hf (j : Fin 4) : 0≤f j := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr ((col_le B hB j).trans (hcap j)))
  have hs : ∑ j,f j=0 := by
    unfold f
    simp_rw [mul_sub,Finset.sum_sub_distrib,he,sub_self]
  refine ⟨?_,?_⟩
  · intro j
    have hj := Finset.single_le_sum (fun i (_ : i∈Finset.univ) => hf i) (Finset.mem_univ j)
    rw [hs] at hj
    have hzero : f j=0 := le_antisymm hj (hf j)
    have hprod : (testX j)^2*(cap loss j-colEff B j)=0 := hzero
    have hne : (testX j)^2≠0 := pow_ne_zero _ (certX_pos j).ne'
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hne)).symm
  · unfold rowQuartic
    rw [test_xsq,test_ysq,test_bilinear,test_dot,he,test_cap]
    linarith only [root_certificate]

/-- At the exact loss, every source budget is saturated and every cross into
any of the three deficient rank destinations is impossible. -/
theorem actual_fourtype_support (B : Fin 4 → Fin 4 → ℝ)
    (hB : ∀ i j,0≤B i j) (hcap : ∀ j,colPhys B j≤cap loss j)
    (H : ∀ p q : Fin 4 → ℝ,prob p → prob q → rowProbability loss B p q) :
    (∀ j,colPhys B j=cap loss j) ∧
    (∀ i j,i≠3 → i≠j → B i j=0) := by
  obtain ⟨he,_⟩ := optimal_cols B hB hcap H
  have hp (j : Fin 4) : colPhys B j=cap loss j :=
    le_antisymm (hcap j) (by rw [←he j]; exact col_le B hB j)
  refine ⟨hp,?_⟩
  intro i j hi hj
  let f := fun l : Fin 4 => (physicalCost l j-(branch l)^2)*B l j
  have hf (l : Fin 4) : 0≤f l := mul_nonneg (sub_nonneg.mpr (domination l j)) (hB l j)
  have hs : ∑ l,f l=0 := by
    unfold f
    simp_rw [sub_mul,Finset.sum_sub_distrib]
    change colPhys B j-colEff B j=0
    rw [hp j,he j,sub_self]
  have hu := Finset.single_le_sum (fun l (_ : l∈Finset.univ) => hf l) (Finset.mem_univ i)
  rw [hs] at hu
  have hz : f i=0 := le_antisymm hu (hf i)
  have hne : physicalCost i j-(branch i)^2≠0 := (sub_pos.mpr (strict_domination i j hi hj)).ne'
  exact (mul_eq_zero.mp hz).resolve_left hne

/-- The compressed binary cone attains the exact root using one directed cross. -/
theorem compressed_attainment :
    0≤ownA ∧ 0<forward ∧ 0≤ownB ∧ rowCone loss ownA 0 forward ownB ∧
    14*ownA+16*forward=loss ∧ 16*ownB=5*loss-4 := by
  have hr := root_data
  let t := loss
  let Y : ℝ := (21*t-20)/16
  let u : ℝ := t*P/(8/7)
  let v : ℝ := 1-u
  have ht : 0<t := by linarith only [hr.1]
  have ht1 : t<1 := by linarith only [hr.2.1]
  have hy : 0<Y := by dsimp [Y,t]; linarith only [hr.1]
  have hP : 8/7<P := by unfold P; linarith only [hr.1]
  have hpq : P*(Y+t/(8/7))=1 := by dsimp [Y,t]; nlinarith only [P_root]
  have hpv : P*Y=v := by dsimp [v,u]; nlinarith only [hpq]
  have hu : 0≤u := by dsimp [u]; positivity
  have hv : 0<v := by rw [←hpv]; positivity
  have hc : 0<forward := by
    unfold forward
    apply mul_pos ht
    apply sub_pos.mpr
    apply (lt_div_iff₀ (by norm_num : 0<(8/7:ℝ)^2)).2
    nlinarith only [mul_pos (sub_pos.mpr hP) (show 0<P+(8/7:ℝ) by linarith)]
  have hxe : t+ownA-1=P*v := by
    unfold ownA forward
    dsimp [v,u,t]
    unfold P
    ring
  have hye : t+ownB-1=Y := by unfold ownB Y t; ring
  have hx0 : 0≤t+ownA-1 := by rw [hxe]; positivity
  have ha : 0≤ownA := by linarith only [hx0,ht1]
  have hb : 0≤ownB := by linarith only [hye,hy,ht1]
  refine ⟨ha,hc,hb,?_,by unfold ownA; ring,by unfold ownB; ring⟩
  unfold rowCone
  refine ⟨by simpa using ht.le,hx0,by rw [hye]; exact hy.le,by linarith only [hc,ht],
    u,v,hu,hv.le,?_,?_,by dsimp [v]; linarith⟩
  · unfold forward
    dsimp [u,t]
    ring_nf
    exact le_rfl
  · rw [hxe,hye]
    have hh : (P*v)*Y=v^2 := by rw [show (P*v)*Y=(P*Y)*v by ring,hpv]; ring
    rw [hh]

/-- Exact weighted reciprocal compression for arbitrary finite group weights,
without equal branching or equal physical coefficients. -/
theorem weighted_own_group {I : Type*} [Fintype I]
    (t a : ℝ) (ht : 0<t) (ha : 0≤a)
    (w u : I → ℝ) (hw : ∀ i,0≤w i) (hu : ∀ i,0≤u i)
    (hs : ∑ i,w i=1) :
    let m := ∑ i,w i*u i
    (∑ i,w i*(u i/(t+a*u i)))≤ m/(t+a*m) := by
  let m := ∑ i,w i*u i
  have hm : 0≤m := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hu i)
  have hineq (i : I) :
      u i/(t+a*u i)≤m/(t+a*m)+t/(t+a*m)^2*(u i-m) := by
    have hh := schmidt_tangent_identity t a (u i) m ht ha (hu i) hm
    have hn : 0≤t*a*(u i-m)^2/((t+a*m)^2*(t+a*u i)) := by positivity [hu i]
    linarith only [hh,hn]
  have hsum := Finset.sum_le_sum (fun i (_ : i∈Finset.univ) =>
    mul_le_mul_of_nonneg_left (hineq i) (hw i))
  change (∑ i,w i*(u i/(t+a*u i)))≤m/(t+a*m)
  calc
    _ ≤ ∑ i,w i*(m/(t+a*m)+t/(t+a*m)^2*(u i-m)) := hsum
    _ = m/(t+a*m) := by
      simp only [mul_add,Finset.sum_add_distrib]
      rw [←Finset.sum_mul,hs,one_mul]
      have hzero : (∑ i,w i*(u i-m))=0 := by
        simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,hs,one_mul]
        exact sub_self m
      have he (i : I) : w i*(t/(t+a*m)^2*(u i-m))=
          (t/(t+a*m)^2)*(w i*(u i-m)) := by ring
      simp_rw [he,←Finset.mul_sum,hzero,mul_zero,add_zero]

def witness (i j : Fin 4) : ℝ :=
  if i=j then (if i=3 then ownB else 14*ownA/(branch i)^2)
  else if i=3 then forward else 0

private theorem reciprocal_to_pair
    (B : Fin 4 → Fin 4 → ℝ) (p q : Fin 4 → ℝ) (hq : prob q) (hp : prob p) (t : ℝ)
    (ha : ∀ i,0<t+∑ j,B i j*p j)
    (h : ∑ i,p i/(t+∑ j,B i j*p j)≤1) : rowProbability t B p q := by
  let a := fun i=>t+∑ j,B i j*p j
  have hA (i : Fin 4) : 0<a i := ha i
  have hnon (i : Fin 4) : 0≤q i*a i := mul_nonneg (hq.1 i) (hA i).le
  have H := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i=>Real.sqrt (p i/a i)) (fun i=>Real.sqrt (q i*a i))
  have he (i : Fin 4) : Real.sqrt (p i/a i)*Real.sqrt (q i*a i)=Real.sqrt (p i*q i) := by
    rw [←Real.sqrt_mul (div_nonneg (hp.1 i) (hA i).le)]
    congr 1
    field_simp [(hA i).ne']
  simp_rw [he,Real.sq_sqrt (div_nonneg (hp.1 _) (hA _).le),Real.sq_sqrt (hnon _)] at H
  have hsum0 : 0≤∑ i,q i*a i := Finset.sum_nonneg fun i _=>hnon i
  have h' := mul_le_mul_of_nonneg_right h hsum0
  change (∑ i,p i/a i)*(∑ i,q i*a i)≤1*(∑ i,q i*a i) at h'
  have hsum : (∑ i,q i*a i)=t+∑ l,∑ i,B l i*p i*q l := by
    dsimp [a]
    simp_rw [mul_add,Finset.sum_add_distrib,←Finset.sum_mul, hq.2,one_mul,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  unfold rowProbability
  rw [←hsum]
  exact H.trans (by simpa using h')

/-- Literal four-distinct-branch matrix attains the exact loss, with exact
physical payments and all arbitrary probability-pair gates. -/
theorem actual_fourtype_attainment :
    (∀ i j,0≤witness i j) ∧ (∀ j,colPhys witness j=cap loss j) ∧
    (∀ p q : Fin 4 → ℝ,prob p → prob q → rowProbability loss witness p q) ∧
    (∀ j,j≠3 → 0<witness 3 j) := by
  obtain ⟨ha,hc,hb,Hcone,hA,hB⟩:=compressed_attainment
  have ht : 0<loss := by linarith only [root_data.1]
  have hnon (i j : Fin 4) : 0≤witness i j := by
    unfold witness
    split <;> split <;> positivity
  refine ⟨hnon,?_,?_,?_⟩
  · intro j
    fin_cases j <;> norm_num [colPhys,Fin.sum_univ_four,physicalCost,cap,witness,branch] <;>
      linarith only [hA,hB]
  · intro p q hp hq
    apply reciprocal_to_pair witness p q hq hp loss
    · intro i
      exact add_pos_of_pos_of_nonneg ht (Finset.sum_nonneg fun j _=>mul_nonneg (hnon i j) (hp.1 j))
    · let u : Fin 3 → ℝ := fun i=>14*p (Fin.castSucc i)/((i.val:ℝ)+1)^2
      let w : Fin 3 → ℝ := fun i=>((i.val:ℝ)+1)^2/14
      let m := p 0+p 1+p 2
      have hw (i : Fin 3) : 0≤w i := by dsimp [w]; positivity
      have hu (i : Fin 3) : 0≤u i := by dsimp [u]; positivity [hp.1 (Fin.castSucc i)]
      have hs : ∑ i,w i=1 := by norm_num [w,Fin.sum_univ_three]
      have hm : (∑ i,w i*u i)=m := by norm_num [w,u,Fin.sum_univ_three,m]; ring
      have hh:=weighted_own_group loss ownA ht ha w u hw hu hs
      dsimp only at hh
      rw [hm] at hh
      have hsum := hp.2
      norm_num [Fin.sum_univ_four] at hsum
      have hm0 : 0≤m := by dsimp [m]; positivity [hp.1 0,hp.1 1,hp.1 2]
      have hm1 : m≤1 := by dsimp [m]; linarith only [hsum,hp.1 3]
      have hlast : 1-m=p 3 := by dsimp [m]; linarith only [hsum]
      have hgate:= (row_cone_iff_resolvent _ _ _ _ _ ht ha le_rfl hc.le hb).1 Hcone m hm0 hm1
      have hEq1 : rowA loss ownA 0 m=loss+ownA*m := by unfold rowA; ring
      have hEq2 : rowD loss forward ownB m=loss+forward*m+ownB*p 3 := by unfold rowD; rw [hlast]
      rw [hEq1,hEq2,hlast] at hgate
      norm_num [u,w,Fin.sum_univ_three] at hh
      norm_num [Fin.sum_univ_four,witness,branch]
      dsimp [m] at hgate hh
      ring_nf at hgate hh ⊢
      linarith only [hgate,hh]
  · intro j hj
    unfold witness
    simp [Ne.symm hj,hc]

private theorem quadratic_linear_zero (a b : ℝ)
    (H : ∀ r : ℝ,0≤a*r^2+b*r) : b=0 := by
  have ha : 0≤a := by nlinarith only [H 1,H (-1)]
  have ha1 : 0<a+1 := by linarith
  by_contra hne
  have h := H (-b/(a+1))
  have he : a*(-b/(a+1))^2+b*(-b/(a+1))=-(b^2)/(a+1)^2 := by
    field_simp [ha1.ne']
    ring
  rw [he] at h
  have hh : -(b^2)/(a+1)^2<0 :=
    div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_ne_zero hne)) (sq_pos_of_pos ha1)
  exact (not_lt_of_ge h) hh

private def testDen (B : Fin 4 → Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  loss*(∑ j,(testX j)^2)+∑ j,B i j*(testX j)^2

private theorem quartic_diag (B : Fin 4 → Fin 4 → ℝ) (y : Fin 4 → ℝ) :
    rowQuartic loss B testX y=∑ i,testDen B i*(y i)^2-(∑ i,testX i*y i)^2 := by
  unfold rowQuartic testDen
  simp only [Fin.sum_univ_four]
  ring

private theorem optimal_stationary (B : Fin 4 → Fin 4 → ℝ)
    (H : ∀ y : Fin 4 → ℝ,0≤rowQuartic loss B testX y)
    (hz : rowQuartic loss B testX branch=0) (i : Fin 4) :
    testDen B i*branch i=testX i*(∑ j,testX j*branch j) := by
  let a := testDen B i-(testX i)^2
  let b := 2*(testDen B i*branch i-testX i*(∑ j,testX j*branch j))
  have hh (r : ℝ) : 0≤a*r^2+b*r := by
    let y : Fin 4 → ℝ := fun j=>if j=i then branch j+r else branch j
    have he : rowQuartic loss B testX y=rowQuartic loss B testX branch+a*r^2+b*r := by
      rw [quartic_diag,quartic_diag]
      fin_cases i <;> simp [Fin.sum_univ_four,y,a,b] <;> ring
    have h := H y
    rwa [he,hz,zero_add] at h
  have hb := quadratic_linear_zero a b hh
  dsimp [b] at hb
  linarith only [hb]

private theorem own_test_eq :
    4*(56*(1+P))-loss*(224+196*P^2)=224*ownA := by
  unfold ownA forward P
  ring

/-- At the exact unrestricted loss, all three distinct deficient senders must
have the same positive cross to the fourth destination; every coefficient is
forced without averaging the original physical labels. -/
theorem actual_fourtype_mandatory (B : Fin 4 → Fin 4 → ℝ)
    (hB : ∀ i j,0≤B i j) (hcap : ∀ j,colPhys B j≤cap loss j)
    (H : ∀ p q : Fin 4 → ℝ,prob p → prob q → rowProbability loss B p q) :
    B=witness := by
  obtain ⟨hs,hzero⟩ := actual_fourtype_support B hB hcap H
  obtain ⟨_,htight⟩ := optimal_cols B hB hcap H
  have hgate := (quartic_all_iff_probability loss B).2 H
  have hmass (i : Fin 4) (hi : i≠3) : (branch i)^2*B i i=14*ownA := by
    have hstat:=optimal_stationary B (hgate testX) htight i
    have htest : testX i=4*branch i := by simp [testX,hi]
    have hsum : (∑ j,B i j*(testX j)^2)=B i i*(testX i)^2 := by
      rw [Finset.sum_eq_single i]
      · intro j _ hj
        rw [hzero i j hi (Ne.symm hj),zero_mul]
      · simp
    unfold testDen at hstat
    rw [hsum,htest,test_xsq,test_dot] at hstat
    have he : (loss*(224+196*P^2)+B i i*(4*branch i)^2-4*(56*(1+P)))*branch i=0 := by
      nlinarith only [hstat]
    have hcancel := (mul_eq_zero.mp he).resolve_right (branch_pos i).ne'
    nlinarith only [hcancel,own_test_eq]
  obtain ⟨ha,hf,hb,_,hA,hB'⟩:=compressed_attainment
  have hd0 : B 0 0=14*ownA := by simpa [branch] using hmass 0 (by decide)
  have hd1 : B 1 1=14*ownA/4 := by
    have h := hmass 1 (by decide)
    norm_num [branch] at h
    linarith
  have hd2 : B 2 2=14*ownA/9 := by
    have h := hmass 2 (by decide)
    norm_num [branch] at h
    linarith
  have hf0 : B 3 0=forward := by
    have hh := hs 0
    norm_num [colPhys,Fin.sum_univ_four,physicalCost,cap,branch,
      hzero 1 0 (by decide) (by decide),hzero 2 0 (by decide) (by decide),hd0] at hh
    linarith only [hh,hA]
  have hf1 : B 3 1=forward := by
    have hh := hs 1
    norm_num [colPhys,Fin.sum_univ_four,physicalCost,cap,branch,
      hzero 0 1 (by decide) (by decide),hzero 2 1 (by decide) (by decide),hd1] at hh
    linarith only [hh,hA]
  have hf2 : B 3 2=forward := by
    have hh := hs 2
    norm_num [colPhys,Fin.sum_univ_four,physicalCost,cap,branch,
      hzero 0 2 (by decide) (by decide),hzero 1 2 (by decide) (by decide),hd2] at hh
    linarith only [hh,hA]
  have hd3 : B 3 3=ownB := by
    have hh := hs 3
    norm_num [colPhys,Fin.sum_univ_four,physicalCost,cap,branch,
      hzero 0 3 (by decide) (by decide),hzero 1 3 (by decide) (by decide),hzero 2 3 (by decide) (by decide)] at hh
    linarith only [hh,hB']
  funext i j
  by_cases hij : i=j
  · subst j
    fin_cases i <;> norm_num [witness,branch,hd0,hd1,hd2,hd3]
  · by_cases hi : i=3
    · subst i
      fin_cases j <;> norm_num [witness,hf0,hf1,hf2] at *
    · simp [witness,hij,hi,hzero i j hi hij]

end
end D5.S3.Quantum.Recovery.Projection.FourTypeRankedFanIn
