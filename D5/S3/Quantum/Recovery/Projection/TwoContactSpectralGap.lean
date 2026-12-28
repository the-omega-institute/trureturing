/- GID: D5/S3/Quantum/Recovery/Projection/TwoContactSpectralGap
   generality: I
   mirror-B: D5/B/S3/Quantum/Recovery/Projection/TwoContactSpectralGap
   mirror-E: none(waiver:exact-mixed-rank-two-contact)
   anchors: []
   utility: none
   digest: Exact two-contact physical optimum and uniform single-product dual gap. -/
import D5.S3.Quantum.Recovery.Projection.PPTIncidenceDual
import Mathlib.Tactic

open scoped BigOperators
open IncidenceRecoveryCone
open D5.S3.Quantum.Recovery.Projection.PPTIncidenceDual
namespace D5.S3.Quantum.Recovery.Projection.TwoContactSpectralGap
noncomputable section
set_option autoImplicit false
variable {I : Type*} [Fintype I]

def symM (η : ℝ) (v : I → ℝ) (i j : I) : ℝ := 1+η*v i*v j

def gaugeM (η : ℝ) (h v : I → ℝ) (i j : I) : ℝ := (h j/h i)*symM η v i j

def gaugeDefect (η : ℝ) (h v x y : I → ℝ) : ℝ :=
  (1/2:ℝ)*(∑ i,∑ j,symM η v i j/(h i*h j)*(h j*y i*x j-h i*y j*x i)^2)

theorem gauge_identity (t η : ℝ) (h v x y : I → ℝ)
    (hh : ∀ i,0<h i) :
    rowQuartic t (fun i j=>gaugeM η h v i j-t) x y =
      η*(∑ i,v i*x i*y i)^2+gaugeDefect η h v x y := by
  have hm (i j : I) : t+(gaugeM η h v i j-t)=gaugeM η h v i j := by ring
  rw [←shifted_product_energy]
  simp_rw [hm]
  unfold momentEnergy prodL prodN gaugeDefect
  have he (i j : I) :
      symM η v i j/(h i*h j)*(h j*y i*x j-h i*y j*x i)^2=
        gaugeM η h v i j*((y i)^2*(x j)^2)+gaugeM η h v j i*((y j)^2*(x i)^2)-
          2*(symM η v i j*((x i*y i)*(x j*y j))) := by
    unfold gaugeM symM
    field_simp [(hh i).ne',(hh j).ne']
    ring
  simp_rw [he,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum]
  have hswap : (∑ i,∑ j,gaugeM η h v j i*((y j)^2*(x i)^2))=
      ∑ i,∑ j,gaugeM η h v i j*((y i)^2*(x j)^2) := Finset.sum_comm
  rw [hswap]
  have hs (i j : I) : symM η v i j*((x i*y i)*(x j*y j))=
      (x i*y i)*(x j*y j)+η*(v i*x i*y i)*(v j*x j*y j) := by unfold symM; ring
  simp_rw [hs,Finset.sum_add_distrib]
  rw [sum_outer (fun i=>x i*y i) (fun i=>x i*y i),
    sum_scaled_outer (fun i=>v i*x i*y i) (fun i=>v i*x i*y i) η]
  rw [←Finset.sum_mul]
  ring

theorem gauge_defect_nonnegative (η : ℝ) (h v x y : I → ℝ)
    (hh : ∀ i,0<h i) (hS : ∀ i j,0≤symM η v i j) :
    0≤gaugeDefect η h v x y := by
  unfold gaugeDefect
  apply mul_nonneg (by norm_num)
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  exact mul_nonneg (div_nonneg (hS i j) (mul_nonneg (hh i).le (hh j).le)) (sq_nonneg _)

theorem gauge_actual_gate (t η : ℝ) (h v : I → ℝ)
    (hh : ∀ i,0<h i) (hS : ∀ i j,0≤symM η v i j) (hη : 0≤η) :
    ∀ p q : I → ℝ,prob p → prob q → rowProbability t (fun i j=>gaugeM η h v i j-t) p q := by
  apply (quartic_all_iff_probability _ _).1
  intro x y
  rw [gauge_identity t η h v x y hh]
  exact add_nonneg (mul_nonneg hη (sq_nonneg _)) (gauge_defect_nonnegative η h v x y hh hS)

def lZ (z : I → ℝ) (i j : I) : ℝ := z i*z j
def nZ (h z : I → ℝ) (i j : I) : ℝ := (h i/h j)*z i*z j

theorem z_product_energy (T : ℝ) (B : I → I → ℝ) (h z : I → ℝ)
    (hh : ∀ i,0<h i) (hz : ∀ i,0≤z i)
    (H : ∀ p q : I → ℝ,prob p → prob q → rowProbability T B p q) :
    0≤momentEnergy (fun i j=>T+B i j) (lZ z) (nZ h z) := by
  let x : I → ℝ := fun i=>Real.sqrt (z i)/Real.sqrt (h i)
  let y : I → ℝ := fun i=>Real.sqrt (z i)*Real.sqrt (h i)
  have hxy (i : I) : x i*y i=z i := by
    dsimp [x,y]
    field_simp [(Real.sqrt_pos.2 (hh i)).ne']
    nlinarith only [Real.sq_sqrt (hz i)]
  have hL : prodL x y=lZ z := by funext i j; unfold prodL lZ; rw [hxy,hxy]
  have hN : prodN x y=nZ h z := by
    funext i j
    unfold prodN nZ x y
    simp only [mul_pow,div_pow,Real.sq_sqrt (hz i),Real.sq_sqrt (hz j),Real.sq_sqrt (hh i).le,Real.sq_sqrt (hh j).le]
    ring
  rw [←hL,←hN,shifted_product_energy]
  exact (quartic_all_iff_probability _ _).2 H x y

def twoL (u w : I → ℝ) (a b : ℝ) (i j : I) : ℝ := a*lZ u i j+b*lZ w i j
def twoN (h u w : I → ℝ) (a b : ℝ) (i j : I) : ℝ := a*nZ h u i j+b*nZ h w i j

theorem two_energy (M : I → I → ℝ) (h u w : I → ℝ) (a b : ℝ) :
    momentEnergy M (twoL u w a b) (twoN h u w a b)=
      a*momentEnergy M (lZ u) (nZ h u)+b*momentEnergy M (lZ w) (nZ h w) := by
  unfold momentEnergy twoL twoN
  have he (i j : I) : M i j*(a*nZ h u i j+b*nZ h w i j)=
      a*(M i j*nZ h u i j)+b*(M i j*nZ h w i j) := by ring
  simp_rw [he,Finset.sum_add_distrib,←Finset.mul_sum]
  ring

def mass (C B : I → I → ℝ) (j : I) : ℝ := ∑ i,C i j*B i j

theorem two_contact_price_bound (T : ℝ) (B C : I → I → ℝ) (h u w π γ : I → ℝ) (a b : ℝ)
    (hh : ∀ i,0<h i) (hu : ∀ i,0≤u i) (hw : ∀ i,0≤w i) (ha : 0≤a) (hb : 0≤b)
    (hB : ∀ i j,0≤B i j) (hπ : ∀ j,0≤π j)
    (hcap : ∀ j,mass C B j≤γ j) (hdom : ∀ i j,twoN h u w a b i j≤π j*C i j)
    (H : ∀ p q : I → ℝ,prob p → prob q → rowProbability T B p q) :
    (∑ i,∑ j,twoL u w a b i j)≤T*(∑ i,∑ j,twoN h u w a b i j)+∑ j,π j*γ j := by
  have he : 0≤momentEnergy (fun i j=>T+B i j) (twoL u w a b) (twoN h u w a b) := by
    rw [two_energy]
    exact add_nonneg (mul_nonneg ha (z_product_energy T B h u hh hu H))
      (mul_nonneg hb (z_product_energy T B h w hh hw H))
  unfold momentEnergy at he
  simp_rw [add_mul,Finset.sum_add_distrib,←Finset.mul_sum] at he
  have hc : (∑ i,∑ j,B i j*twoN h u w a b i j)≤∑ j,π j*γ j := by
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro j _
    have h1 : (∑ i,B i j*twoN h u w a b i j)≤π j*mass C B j := by
      unfold mass
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      have hh := mul_le_mul_of_nonneg_left (hdom i j) (hB i j)
      linarith only [hh,show B i j*(π j*C i j)=π j*(C i j*B i j) by ring]
    exact h1.trans (mul_le_mul_of_nonneg_left (hcap j) (hπ j))
  linarith

section Literal

def X : ℝ := 1001/1000
def eta : ℝ := 500/3002001
def beta : ℝ := 2*X+3/X
def h : Fin 3 → ℝ := ![1,X,X^2]
def v : Fin 3 → ℝ := ![1,-beta,1]
def t : ℝ := (1+eta)/X^2
def B : Fin 3 → Fin 3 → ℝ := fun i j=>gaugeM eta h v i j-t
def cost (i j : Fin 3) : ℝ :=
  if i=j then (![4,1,6]:Fin 3→ℝ) i else (![4,2,6]:Fin 3→ℝ) i
def gamma (j : Fin 3) : ℝ := mass cost B j
def n : Fin 3 → ℝ := ![2,1,3]
def W2 : ℝ := 6*X^2/(3-2*X^2)
def W1 : ℝ := W2*(6*X^2+3)/4
def u (i : Fin 3) : ℝ := n i*(![W1,(2*W1+3*X^2)/beta,X^2]:Fin 3→ℝ) i
def w (i : Fin 3) : ℝ := n i*(![0,3/beta,1]:Fin 3→ℝ) i
def lam : ℝ := 2/W1
def mu : ℝ := 2*(1-X^4/W1)
def price (i : Fin 3) : ℝ := n i*(![W1,W2,1]:Fin 3→ℝ) i

theorem literal_gate : ∀ p q : Fin 3 → ℝ,prob p → prob q → rowProbability t B p q := by
  exact gauge_actual_gate t eta h v
    (by intro i; fin_cases i <;> norm_num [h,X])
    (by intro i j; fin_cases i <;> fin_cases j <;> norm_num [symM,eta,v,beta,X])
    (by norm_num [eta])

theorem literal_physical_bounds :
    (∀ i j,0≤B i j) ∧ (∀ j,0<gamma j ∧ gamma j<1/20) ∧
    (99/100:ℝ)<t ∧ (∀ i j,i≤j → (1/1000:ℝ)<B i j) := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [B,gaugeM,symM,t,X,eta,h,v,beta]
  constructor
  · intro j
    fin_cases j <;> norm_num [gamma,mass,cost,Fin.sum_univ_three,B,gaugeM,symM,t,X,eta,h,v,beta]
  constructor
  · norm_num [t,X,eta]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num at hij <;> norm_num [B,gaugeM,symM,t,X,eta,h,v,beta]

theorem literal_contact_prices :
    (∀ i j,twoN h u w lam mu i j≤price j*cost i j) ∧
    (∀ i j,0<B i j → twoN h u w lam mu i j=price j*cost i j) := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [twoN,nZ,h,u,w,n,lam,mu,W1,W2,price,cost,X,beta]
  · intro i j hp
    fin_cases i <;> fin_cases j <;>
      norm_num [B,gaugeM,symM,t,X,eta,h,v,beta] at hp <;>
      norm_num [twoN,nZ,h,u,w,n,lam,mu,W1,W2,price,cost,X,beta]

theorem literal_dual_identity :
    (∑ i,∑ j,twoL u w lam mu i j)=
      t*(∑ i,∑ j,twoN h u w lam mu i j)+∑ j,price j*gamma j := by
  norm_num [Fin.sum_univ_three,twoL,twoN,lZ,nZ,h,u,w,n,lam,mu,W1,W2,price,gamma,mass,cost,B,gaugeM,symM,t,X,eta,v,beta]

theorem literal_two_contact_optimum (T : ℝ) (b : Fin 3 → Fin 3 → ℝ)
    (hb : ∀ i j,0≤b i j) (hc : ∀ j,mass cost b j≤gamma j)
    (H : ∀ p q : Fin 3 → ℝ,prob p → prob q → rowProbability T b p q) :
    t≤T := by
  have he := two_contact_price_bound T b cost h u w price gamma lam mu
    (by intro i; fin_cases i <;> norm_num [h,X])
    (by intro i; fin_cases i <;> norm_num [u,n,W1,W2,X,beta])
    (by intro i; fin_cases i <;> norm_num [w,n,X,beta])
    (by norm_num [lam,W1,W2,X])
    (by norm_num [mu,W1,W2,X])
    hb (by intro i; fin_cases i <;> norm_num [price,n,W1,W2,X]) hc literal_contact_prices.1 H
  rw [literal_dual_identity] at he
  have htrace : 0<∑ i,∑ j,twoN h u w lam mu i j := by
    norm_num [Fin.sum_univ_three,twoN,nZ,h,u,w,n,lam,mu,W1,W2,X,beta]
  by_contra! hbad
  have hmul := mul_lt_mul_of_pos_right hbad htrace
  linarith

def atomGap (x y α : Fin 3 → ℝ) : ℝ :=
  t+(∑ j,gamma j*(x j)^2*α j)-(∑ i,x i*y i)^2
def routeSlack (x y α : Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  (x j)^2*B i j*(cost i j*α j-(y i)^2)

theorem gap_decomposition (x y α : Fin 3 → ℝ)
    (hxs : ∑ i,(x i)^2=1) (hys : ∑ i,(y i)^2=1) :
    atomGap x y α=rowQuartic t B x y+∑ i,∑ j,routeSlack x y α i j := by
  unfold atomGap rowQuartic routeSlack gamma mass
  rw [hxs,hys,mul_one,mul_one]
  have he (i j : Fin 3) : (x j)^2*B i j*(cost i j*α j-(y i)^2)=
      (cost i j*B i j)*(x j)^2*α j-B i j*(x j)^2*(y i)^2 := by ring
  simp_rw [he,Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f:=fun i j=>(cost i j*B i j)*(x j)^2*α j)]
  simp_rw [←Finset.sum_mul]
  ring

theorem literal_pair_defect (x y : Fin 3 → ℝ) :
    t*(X*y 0*x 1-y 1*x 0)^2≤gaugeDefect eta h v x y := by
  let F : Fin 3 → Fin 3 → ℝ := fun i j=>symM eta v i j/(h i*h j)*(h j*y i*x j-h i*y j*x i)^2
  have hF (i j : Fin 3) : 0≤F i j := by
    fin_cases i <;> fin_cases j <;> unfold F <;> norm_num [symM,eta,h,v,beta,X] <;> positivity
  have e01 : F 0 1=t*(X*y 0*x 1-y 1*x 0)^2 := by
    unfold F symM h v t eta beta X
    norm_num
  have e10 : F 1 0=t*(X*y 0*x 1-y 1*x 0)^2 := by
    unfold F symM h v t eta beta X
    norm_num
    ring
  unfold gaugeDefect
  change _≤(1/2)*(∑ i,∑ j,F i j)
  simp only [Fin.sum_univ_three]
  rw [e01,e10]
  linarith only [hF 0 0,hF 0 2,hF 1 1,hF 1 2,hF 2 0,hF 2 1,hF 2 2]

theorem uniform_atom_gap (x y α : Fin 3 → ℝ)
    (hx : ∀ i,0≤x i) (hy : ∀ i,0≤y i)
    (hxs : ∑ i,(x i)^2=1) (hys : ∑ i,(y i)^2=1)
    (hdom : ∀ i j,(y i)^2≤cost i j*α j) :
    (1/10000000000:ℝ)<atomGap x y α := by
  let ep : ℝ := 1/10000000000
  by_contra! hbad
  change atomGap x y α≤ep at hbad
  let G := rowQuartic t B x y
  let z (i : Fin 3) := x i*y i
  let Z : ℝ := ∑ i,z i
  have hB := literal_physical_bounds.1
  have hBpos := literal_physical_bounds.2.2.2
  have ht : (99/100:ℝ)<t := literal_physical_bounds.2.2.1
  have hG0 : 0≤G := (quartic_all_iff_probability _ _).2 literal_gate x y
  have hR0 (i j : Fin 3) : 0≤routeSlack x y α i j := by
    unfold routeSlack
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (hB i j)) (sub_nonneg.mpr (hdom i j))
  have hRsum : 0≤∑ i,∑ j,routeSlack x y α i j := Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>hR0 i j))
  have hdecomp := gap_decomposition x y α hxs hys
  change atomGap x y α=G+∑ i,∑ j,routeSlack x y α i j at hdecomp
  have hGe : G≤ep := by linarith [hdecomp,hRsum]
  have hRe : (∑ i,∑ j,routeSlack x y α i j)≤ep := by linarith [hdecomp,hG0]
  have hslot (i j : Fin 3) : routeSlack x y α i j≤ep := by
    have hh := Finset.single_le_sum (f:=fun k=>routeSlack x y α i k) (fun k _=>hR0 i k) (Finset.mem_univ j)
    exact hh.trans ((Finset.single_le_sum (f:=fun k=>∑ l,routeSlack x y α k l)
      (fun k _=>Finset.sum_nonneg (fun l _=>hR0 k l)) (Finset.mem_univ i)).trans hRe)
  have hx1 (i : Fin 3) : x i≤1 := by
    have hs := Finset.single_le_sum (f:=fun j=>(x j)^2) (fun _ _=>sq_nonneg _) (Finset.mem_univ i)
    rw [hxs] at hs
    nlinarith only [hs,hx i]
  have hy1 (i : Fin 3) : y i≤1 := by
    have hs := Finset.single_le_sum (f:=fun j=>(y j)^2) (fun _ _=>sq_nonneg _) (Finset.mem_univ i)
    rw [hys] at hs
    nlinarith only [hs,hy i]
  have hz0 (i : Fin 3) : 0≤z i := mul_nonneg (hx i) (hy i)
  have hZ0 : 0≤Z := Finset.sum_nonneg (fun i _=>hz0 i)
  have hGbase : t-Z^2≤G := by
    unfold G rowQuartic Z z
    rw [hxs,hys,mul_one,mul_one]
    have hsum : 0≤∑ i,∑ j,B i j*(x j)^2*(y i)^2 := by
      apply Finset.sum_nonneg; intro i _
      apply Finset.sum_nonneg; intro j _
      exact mul_nonneg (mul_nonneg (hB i j) (sq_nonneg _)) (sq_nonneg _)
    linarith
  have hZ : (9:ℝ)/10<Z := by
    by_contra! hn
    have hs := mul_le_mul hn hn hZ0 (by norm_num : 0≤(9/10:ℝ))
    norm_num [ep] at hGe
    nlinarith only [hs,hGe,hGbase,ht]
  have hhh (i : Fin 3) : 0<h i := by fin_cases i <;> norm_num [h,X]
  have hS (i j : Fin 3) : 0≤symM eta v i j := by
    fin_cases i <;> fin_cases j <;> norm_num [symM,eta,v,beta,X]
  have hID : G=eta*(z 0-beta*z 1+z 2)^2+gaugeDefect eta h v x y := by
    change rowQuartic t (fun i j=>gaugeM eta h v i j-t) x y=_
    rw [gauge_identity t eta h v x y hhh]
    norm_num [Fin.sum_univ_three,v,z]
    ring_nf
    tauto
  have hd0 := gauge_defect_nonnegative eta h v x y hhh hS
  let R := z 0-beta*z 1+z 2
  have hk : |R|≤1/1000 := by
    have hη : (1/10000:ℝ)≤eta := by norm_num [eta]
    have hm := mul_le_mul_of_nonneg_right hη (sq_nonneg R)
    have hsmall : R^2≤(1/1000:ℝ)^2 := by
      change G=eta*R^2+gaugeDefect eta h v x y at hID
      norm_num [ep] at hGe
      nlinarith only [hm,hID,hGe,hd0]
    rw [abs_le]
    constructor <;> by_contra! hbad <;> nlinarith only [hsmall,hbad]
  have hsum : Z=z 0+z 1+z 2 := by unfold Z; rw [Fin.sum_univ_three]
  have hz1 : (1/8:ℝ)<z 1 := by
    have hβ : beta≤6 := by norm_num [beta,X]
    have hm := mul_le_mul_of_nonneg_right hβ (hz0 1)
    have hR := (abs_le.mp hk).2
    change z 0-beta*z 1+z 2≤1/1000 at hR
    linarith
  have hxB : (1/8:ℝ)<x 1 := by
    have h := mul_le_mul_of_nonneg_left (hy1 1) (hx 1)
    change x 1*y 1≤x 1*1 at h
    change (1/8:ℝ)<x 1*y 1 at hz1
    linarith
  have hyB : (1/8:ℝ)<y 1 := by
    have h := mul_le_mul_of_nonneg_right (hx1 1) (hy 1)
    change (1/8:ℝ)<x 1*y 1 at hz1
    linarith
  have hpx : (1/64:ℝ)≤(x 1)^2 := by nlinarith only [hxB]
  have hpy : (1/64:ℝ)<(y 1)^2 := by nlinarith only [hyB]
  have hs2 (i : Fin 3) (hi : i≤1) : cost i 1*α 1-(y i)^2≤64000*ep := by
    have hm0 : (1/64:ℝ)*(1/1000)≤(x 1)^2*B i 1 :=
      mul_le_mul hpx (le_of_lt (hBpos i 1 hi)) (by norm_num) (sq_nonneg _)
    have hm : (1/64000:ℝ)≤(x 1)^2*B i 1 := by norm_num at hm0 ⊢; exact hm0
    have hl := mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr (hdom i 1))
    have hh := hslot i 1
    unfold routeSlack at hh
    linarith
  have hs20 := hs2 0 (by decide)
  have hs21 := hs2 1 (by decide)
  have hs20n := sub_nonneg.mpr (hdom 0 1)
  have hs21n := sub_nonneg.mpr (hdom 1 1)
  norm_num [cost,ep] at hs20 hs21 hs20n hs21n
  have hdiff : |(y 0)^2-4*(y 1)^2|≤32/1000000 := by
    rw [abs_le]
    constructor <;> linarith only [hs20,hs21,hs20n,hs21n]
  have hqdiff : (1/40:ℝ)<(y 0)^2-2*(y 1)^2 := by
    have hl := (abs_le.mp hdiff).1
    linarith only [hpy,hl]
  have hs3 (i : Fin 3) (hi : i≤2) :
      (x 2)^2*(cost i 2*α 2-(y i)^2)≤1000*ep := by
    have hm := mul_le_mul_of_nonneg_right (le_of_lt (hBpos i 2 hi))
      (mul_nonneg (sq_nonneg (x 2)) (sub_nonneg.mpr (hdom i 2)))
    have hslot' := hslot i 2
    unfold routeSlack at hslot'
    nlinarith only [hm,hslot']
  have hs30 := hs3 0 (by decide)
  have hs31 := hs3 1 (by decide)
  have hs30n := mul_nonneg (sq_nonneg (x 2)) (sub_nonneg.mpr (hdom 0 2))
  norm_num [cost,ep] at hs30 hs31 hs30n
  have hp3 : (x 2)^2≤12/1000000 := by
    have hm := mul_le_mul_of_nonneg_left hqdiff.le (sq_nonneg (x 2))
    nlinarith only [hm,hs30,hs31,hs30n]
  have hz2 : z 2≤4/1000 := by
    have hh := mul_le_mul_of_nonneg_left (hy1 2) (hx 2)
    change z 2≤x 2*1 at hh
    have hxx : x 2≤4/1000 := by
      by_contra! hn
      nlinarith only [hp3,hn]
    linarith
  let D := X*y 0*x 1-y 1*x 0
  have hpair : t*D^2≤gaugeDefect eta h v x y := literal_pair_defect x y
  have hsmall : D^2≤(1/50000:ℝ)^2 := by
    have ht0 : (1/4:ℝ)≤t := by linarith
    have hm := mul_le_mul_of_nonneg_right ht0 (sq_nonneg D)
    have hη0 : 0≤eta*(z 0-beta*z 1+z 2)^2 := by positivity [show 0≤eta by norm_num [eta]]
    norm_num [ep] at hGe
    nlinarith only [hGe,hID,hpair,hm,hη0]
  have hD : |D|≤1/50000 := by
    rw [abs_le]
    constructor <;> by_contra! hn <;> nlinarith only [hsmall,hn]
  have hid : y 1*(z 0-4*X*z 1)=-y 0*D+X*((y 0)^2-4*(y 1)^2)*x 1 := by
    unfold z D
    ring
  have hA : |-y 0*D|≤1/50000 := by
    rw [abs_mul,abs_neg,abs_of_nonneg (hy 0)]
    have hm := mul_le_mul (hy1 0) hD (abs_nonneg D) (by norm_num : 0≤(1:ℝ))
    linarith
  have hC : |X*((y 0)^2-4*(y 1)^2)*x 1|≤64/1000000 := by
    rw [abs_mul,abs_mul,abs_of_nonneg (show 0≤X by norm_num [X]),abs_of_nonneg (hx 1)]
    have hX : X≤2 := by norm_num [X]
    have hm := mul_le_mul hX hdiff (abs_nonneg _) (by norm_num : 0≤(2:ℝ))
    have hn := mul_le_mul hm (hx1 1) (hx 1) (by norm_num : 0≤(2:ℝ)*(32/1000000))
    linarith
  have htotal : |y 1*(z 0-4*X*z 1)|≤84/1000000 := by
    rw [hid]
    have hh := abs_add_le (-y 0*D) (X*((y 0)^2-4*(y 1)^2)*x 1)
    linarith
  rw [abs_mul,abs_of_nonneg (hy 1)] at htotal
  have hm := mul_le_mul_of_nonneg_right hyB.le (abs_nonneg (z 0-4*X*z 1))
  have hzclose : |z 0-4*X*z 1|≤5/1000 := by linarith
  have hl := (abs_le.mp hzclose).2
  have hklo := (abs_le.mp hk).1
  change -(1/1000:ℝ)≤z 0-beta*z 1+z 2 at hklo
  have hcoef : (1/2:ℝ)≤beta-4*X := by norm_num [beta,X]
  have hbig := mul_le_mul_of_nonneg_right hcoef (hz0 1)
  linarith only [hl,hklo,hz2,hbig,hz1]

theorem probability_single_dual_gap (p q α : Fin 3 → ℝ)
    (hp : prob p) (hq : prob q) (hdom : ∀ i j,q i≤cost i j*α j) :
    (∑ i,Real.sqrt (p i*q i))^2-(∑ j,gamma j*p j*α j)<t-1/10000000000 := by
  have hh := uniform_atom_gap (fun i=>Real.sqrt (p i)) (fun i=>Real.sqrt (q i)) α
    (fun _=>Real.sqrt_nonneg _) (fun _=>Real.sqrt_nonneg _)
    (by simp only [Real.sq_sqrt (hp.1 _)]; exact hp.2)
    (by simp only [Real.sq_sqrt (hq.1 _)]; exact hq.2)
    (by intro i j; rw [Real.sq_sqrt (hq.1 i)]; exact hdom i j)
  unfold atomGap at hh
  simp only [Real.sq_sqrt (hp.1 _),←Real.sqrt_mul (hp.1 _)] at hh
  linarith

theorem literal_actual_optimum_single_gap :
    t=3002501000000/3008008004001 ∧
    (∀ i j,0≤B i j) ∧ (∀ j,0<gamma j ∧ gamma j<1/20) ∧
    (∀ p q : Fin 3 → ℝ,prob p → prob q → rowProbability t B p q) ∧
    (∀ T b,(∀ i j,0≤b i j) → (∀ j,mass cost b j≤gamma j) →
      (∀ p q : Fin 3 → ℝ,prob p → prob q → rowProbability T b p q) → t≤T) ∧
    (∀ p q α : Fin 3 → ℝ,prob p → prob q → (∀ i j,q i≤cost i j*α j) →
      (∑ i,Real.sqrt (p i*q i))^2-(∑ j,gamma j*p j*α j)<t-1/10000000000) := by
  exact ⟨by norm_num [t,eta,X],literal_physical_bounds.1,literal_physical_bounds.2.1,
    literal_gate,literal_two_contact_optimum,probability_single_dual_gap⟩

theorem weighted_single_contact_gap {R : Type*} [Fintype R]
    (w : R → ℝ) (p q α : R → Fin 3 → ℝ)
    (hw : ∀ a,0≤w a) (hw1 : ∑ a,w a=1)
    (hp : ∀ a,prob (p a)) (hq : ∀ a,prob (q a))
    (hdom : ∀ a i j,q a i≤cost i j*α a j) :
    (∑ a,w a*((∑ i,Real.sqrt (p a i*q a i))^2-(∑ j,gamma j*p a j*α a j)))≤t-1/10000000000 := by
  have hh := Finset.sum_le_sum (fun a (_ : a∈Finset.univ)=>
    mul_le_mul_of_nonneg_left (probability_single_dual_gap (p a) (q a) (α a)
      (hp a) (hq a) (hdom a)).le (hw a))
  rw [←Finset.sum_mul,hw1,one_mul] at hh
  exact hh

end Literal
end
end D5.S3.Quantum.Recovery.Projection.TwoContactSpectralGap

#print axioms D5.S3.Quantum.Recovery.Projection.TwoContactSpectralGap.gauge_identity
#print axioms D5.S3.Quantum.Recovery.Projection.TwoContactSpectralGap.gauge_defect_nonnegative
#print axioms D5.S3.Quantum.Recovery.Projection.TwoContactSpectralGap.gauge_actual_gate
#print axioms D5.S3.Quantum.Recovery.Projection.TwoContactSpectralGap.z_product_energy
#print axioms D5.S3.Quantum.Recovery.Projection.TwoContactSpectralGap.two_energy
#print axioms D5.S3.Quantum.Recovery.Projection.TwoContactSpectralGap.two_contact_price_bound
#print axioms D5.S3.Quantum.Recovery.Projection.TwoContactSpectralGap.literal_gate
#print axioms D5.S3.Quantum.Recovery.Projection.TwoContactSpectralGap.literal_physical_bounds
#print axioms D5.S3.Quantum.Recovery.Projection.TwoContactSpectralGap.literal_contact_prices
#print axioms D5.S3.Quantum.Recovery.Projection.TwoContactSpectralGap.literal_dual_identity
#print axioms D5.S3.Quantum.Recovery.Projection.TwoContactSpectralGap.literal_two_contact_optimum
#print axioms D5.S3.Quantum.Recovery.Projection.TwoContactSpectralGap.gap_decomposition
#print axioms D5.S3.Quantum.Recovery.Projection.TwoContactSpectralGap.literal_pair_defect
#print axioms D5.S3.Quantum.Recovery.Projection.TwoContactSpectralGap.uniform_atom_gap
#print axioms D5.S3.Quantum.Recovery.Projection.TwoContactSpectralGap.probability_single_dual_gap
#print axioms D5.S3.Quantum.Recovery.Projection.TwoContactSpectralGap.literal_actual_optimum_single_gap
#print axioms D5.S3.Quantum.Recovery.Projection.TwoContactSpectralGap.weighted_single_contact_gap
