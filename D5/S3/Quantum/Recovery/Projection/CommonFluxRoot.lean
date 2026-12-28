/- GID: D5/S3/Quantum/Recovery/Projection/CommonFluxRoot
   generality: G
   mirror-B: D5/B/S3/Quantum/Recovery/Projection/CommonFluxRoot
   mirror-E: none(waiver:stationary-common-flux-recovery-gate)
   anchors: []
   utility: none
   digest: Arbitrary-size stationary common-flux recovery gate. -/
import D5.S3.Quantum.Recovery.Projection.DirectedThreeRoot
open scoped BigOperators
namespace D5.S3.Quantum.Recovery.Projection.CommonFluxRoot
noncomputable section
set_option autoImplicit false
variable {I : Type*} [Fintype I] [DecidableEq I]

def choiceWeight (K : I → I → ℝ) (f : I → I) : ℝ := ∏ i,K i (f i)

def mark (K : I → I → ℝ) (i : I) (g : I → ℝ) (j l : I) : ℝ :=
  K j l * (if j=i then g l else 1)

theorem choice_mark (K : I → I → ℝ) (i : I) (g : I → ℝ) (f : I → I) :
    choiceWeight (mark K i g) f = choiceWeight K f * g (f i) := by
  unfold choiceWeight mark
  rw [Finset.prod_mul_distrib]
  congr 1
  rw [←Finset.mul_prod_erase Finset.univ (fun j => if j=i then g (f j) else (1:ℝ)) (Finset.mem_univ i)]
  simp only [ite_true]
  have h : (∏ j ∈ Finset.univ.erase i, if j=i then g (f j) else (1:ℝ))=1 := by
    apply Finset.prod_eq_one
    intro j hj
    simp [(Finset.mem_erase.mp hj).1]
  rw [h,mul_one]

theorem mark_row_sum (K : I → I → ℝ) (i j : I) (g : I → ℝ) :
    (∑ l, mark K i g j l) = if j=i then (∑ l,K j l*g l) else (∑ l,K j l) := by
  by_cases h : j=i <;> simp [mark,h]

theorem choice_sum (K : I → I → ℝ) :
    (∑ f,choiceWeight K f) = ∏ i,∑ j,K i j := (Fintype.prod_sum K).symm

theorem choice_one_mark (K : I → I → ℝ) (i : I) (g : I → ℝ) :
    (∑ f,choiceWeight K f*g (f i)) =
      (∑ j,K i j*g j)*(∏ l ∈ Finset.univ.erase i,∑ j,K l j) := by
  simp_rw [←choice_mark]
  rw [choice_sum,←Finset.mul_prod_erase Finset.univ (fun l=>∑ j,mark K i g l j) (Finset.mem_univ i)]
  simp only [mark_row_sum,ite_true]
  congr 1
  apply Finset.prod_congr rfl
  intro l hl
  simp [(Finset.mem_erase.mp hl).1]

theorem choice_stochastic_mark (K : I → I → ℝ) (hrow : ∀ i,∑ j,K i j=1)
    (i : I) (g : I → ℝ) :
    (∑ f,choiceWeight K f*g (f i)) = ∑ j,K i j*g j := by
  rw [choice_one_mark]
  simp [hrow]

theorem choice_stochastic_two_marks (K : I → I → ℝ) (hrow : ∀ i,∑ j,K i j=1)
    (i k : I) (hik : i≠k) (g u : I → ℝ) :
    (∑ f,choiceWeight K f*g (f i)*u (f k)) =
      (∑ j,K i j*g j)*(∑ j,K k j*u j) := by
  simp_rw [←choice_mark K i g]
  rw [choice_one_mark]
  simp only [mark,ite_eq_right (Ne.symm hik),mul_one]
  have hp : (∏ l ∈ Finset.univ.erase k, ∑ j,mark K i g l j) = ∑ j,K i j*g j := by
    rw [←Finset.mul_prod_erase (Finset.univ.erase k) (fun l=>∑ j,mark K i g l j)
      (Finset.mem_erase.mpr ⟨hik,Finset.mem_univ i⟩)]
    rw [mark_row_sum]
    simp only [ite_true]
    have h : (∏ l ∈ (Finset.univ.erase k).erase i,∑ j,mark K i g l j)=1 := by
      apply Finset.prod_eq_one
      intro l hl
      rw [mark_row_sum,ite_eq_right (Finset.mem_erase.mp hl).1,hrow]
    rw [h,mul_one]
  change (∑ j,K k j*u j)*(∏ l ∈ Finset.univ.erase k,∑ j,mark K i g l j)=_
  rw [hp,mul_comm]

def fixedWeight (r : I → ℝ) (K : I → I → ℝ) (f : I → I) : ℝ :=
  ∑ i, if f i=i then r i/K i i else 0

def exponent (z : I → ℝ) (f : I → I) : ℝ := ∑ i,(z (f i)-z i)

def coeff (r : I → ℝ) (K : I → I → ℝ) (f : I → I) : ℝ :=
  choiceWeight K f*(1-fixedWeight r K f)

def diagonalCondition (r : I → ℝ) (K : I → I → ℝ) : Prop :=
  ∀ k, (∑ i ∈ Finset.univ.erase k,r i/K i i)≤1

theorem coefficient_nonnegative (r : I → ℝ) (K : I → I → ℝ)
    (hr : ∀ i,0≤r i) (hK : ∀ i j,0≤K i j) (H : diagonalCondition r K)
    (f : I → I) (hf : f ≠ id) : 0≤coeff r K f := by
  have hk : ∃ k,f k ≠ k := by
    by_contra! hn
    exact hf (funext hn)
  obtain ⟨k,hk⟩ := hk
  have hfix : fixedWeight r K f≤∑ i ∈ Finset.univ.erase k,r i/K i i := by
    unfold fixedWeight
    rw [←Finset.sum_erase_add Finset.univ (fun i=>if f i=i then r i/K i i else 0) (Finset.mem_univ k)]
    simp only [ite_eq_right hk,add_zero]
    apply Finset.sum_le_sum
    intro i _
    split
    · exact le_rfl
    · exact div_nonneg (hr i) (hK i i)
  exact mul_nonneg (Finset.prod_nonneg fun i _=>hK i (f i))
    (sub_nonneg.mpr (hfix.trans (H k)))

theorem coefficient_sum (r : I → ℝ) (K : I → I → ℝ)
    (hd : ∀ i,K i i≠0) (hr : ∑ i,r i=1) (hrow : ∀ i,∑ j,K i j=1) :
    (∑ f,coeff r K f)=0 := by
  have hm (i : I) :
      (∑ f,choiceWeight K f*(if f i=i then r i/K i i else 0))=r i := by
    rw [choice_stochastic_mark K hrow i (fun j=>if j=i then r i/K i i else 0)]
    simp only [mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    field_simp [hd i]
  unfold coeff fixedWeight
  simp_rw [mul_sub,mul_one,Finset.mul_sum]
  rw [Finset.sum_sub_distrib,choice_sum,Finset.sum_comm]
  rw [show (∑ i,∑ f,choiceWeight K f*(if f i=i then r i/K i i else 0))=∑ i,r i by simp_rw [hm]]
  simp [hrow,hr]

def drift (K : I → I → ℝ) (z : I → ℝ) (i : I) : ℝ := ∑ j,K i j*(z j-z i)

theorem mark_drift (r : I → ℝ) (K : I → I → ℝ) (z : I → ℝ)
    (hd : ∀ i,K i i≠0) (hrow : ∀ i,∑ j,K i j=1) (k i : I) :
    (∑ f,choiceWeight K f*(if f k=k then r k/K k k else 0)*(z (f i)-z i)) =
      if k=i then 0 else r k*drift K z i := by
  by_cases h : k=i
  · subst k
    simp only [ite_true]
    apply Finset.sum_eq_zero
    intro f _
    split <;> simp_all
  · rw [ite_eq_right h,choice_stochastic_two_marks K hrow k i h
      (fun j=>if j=k then r k/K k k else 0) (fun j=>z j-z i)]
    simp only [mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true,drift]
    have he : K k k*(r k/K k k)=r k := by field_simp [hd k]
    rw [he]

theorem coefficient_moment (r : I → ℝ) (K : I → I → ℝ) (z : I → ℝ)
    (hd : ∀ i,K i i≠0) (hr : ∑ i,r i=1)
    (hrow : ∀ i,∑ j,K i j=1) (hstat : ∀ j,∑ i,r i*K i j=r j) :
    (∑ f,coeff r K f*exponent z f)=0 := by
  have hsum : (∑ i,r i*drift K z i)=0 := by
    have hdri (i : I) : drift K z i=(∑ j,K i j*z j)-z i := by
      unfold drift
      rw [show (∑ j,K i j*(z j-z i))=(∑ j,K i j*z j)-(∑ j,K i j*z i) by simp_rw [mul_sub]; rw [Finset.sum_sub_distrib]]
      rw [←Finset.sum_mul,hrow,one_mul]
    simp_rw [hdri,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum,←mul_assoc]
    rw [Finset.sum_comm (f:=fun i j=>r i*K i j*z j)]
    simp only [←Finset.sum_mul,hstat,sub_self]
  have hi (i : I) :
      (∑ f,choiceWeight K f*(1-fixedWeight r K f)*(z (f i)-z i))=
        r i*drift K z i := by
    have he (f : I → I) :
        choiceWeight K f*(1-fixedWeight r K f)*(z (f i)-z i)=
          choiceWeight K f*(z (f i)-z i)-
          ∑ k,choiceWeight K f*(if f k=k then r k/K k k else 0)*(z (f i)-z i) := by
      unfold fixedWeight
      rw [←Finset.sum_mul,←Finset.mul_sum]
      ring
    simp_rw [he]
    rw [Finset.sum_sub_distrib,choice_stochastic_mark K hrow i (fun j=>z j-z i),Finset.sum_comm]
    simp_rw [mark_drift r K z hd hrow]
    change drift K z i - (∑ k,if k=i then 0 else r k*drift K z i)=_
    have h : (∑ k,if k=i then 0 else r k*drift K z i)=(1-r i)*drift K z i := by
      rw [←Finset.sum_erase_add Finset.univ (fun k=>if k=i then 0 else r k*drift K z i) (Finset.mem_univ i)]
      simp only [ite_true,add_zero]
      have he : (∑ k ∈ Finset.univ.erase i,if k=i then 0 else r k*drift K z i)=
          ∑ k ∈ Finset.univ.erase i,r k*drift K z i := by
        apply Finset.sum_congr rfl
        intro k hk
        simp [(Finset.mem_erase.mp hk).1]
      rw [he,←Finset.sum_mul]
      congr 1
      have hrest := Finset.sum_erase_add Finset.univ r (Finset.mem_univ i)
      linarith
    rw [h]
    ring
  unfold exponent coeff
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [hi]
  exact hsum

theorem exponential_certificate (r : I → ℝ) (K : I → I → ℝ) (z : I → ℝ)
    (hr : ∀ i,0≤r i) (hK : ∀ i j,0≤K i j) (hd : ∀ i,K i i≠0)
    (hr1 : ∑ i,r i=1) (hrow : ∀ i,∑ j,K i j=1)
    (hstat : ∀ j,∑ i,r i*K i j=r j) (H : diagonalCondition r K) :
    0≤∑ f,coeff r K f*Real.exp (exponent z f) := by
  have h (f : I → I) : coeff r K f*(1+exponent z f) ≤ coeff r K f*Real.exp (exponent z f) := by
    by_cases he : f=id
    · subst f
      simp [exponent]
    · apply mul_le_mul_of_nonneg_left _ (coefficient_nonnegative r K hr hK H f he)
      simpa [add_comm] using Real.add_one_le_exp (exponent z f)
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun f _=>h f)
  simp only [mul_add,mul_one,Finset.sum_add_distrib,coefficient_sum r K hd hr1 hrow,
    coefficient_moment r K z hd hr1 hrow hstat,zero_add] at hh
  exact hh
def expRows (K : I → I → ℝ) (z : I → ℝ) (i j : I) : ℝ :=
  K i j*Real.exp (z j-z i)

def expDen (K : I → I → ℝ) (z : I → ℝ) (i : I) : ℝ :=
  ∑ j,expRows K z i j

omit [DecidableEq I] in theorem exp_choice (K : I → I → ℝ) (z : I → ℝ) (f : I → I) :
    choiceWeight K f*Real.exp (exponent z f)=choiceWeight (expRows K z) f := by
  unfold choiceWeight exponent expRows
  rw [Real.exp_sum,Finset.prod_mul_distrib]

theorem exponential_expansion (r : I → ℝ) (K : I → I → ℝ) (z : I → ℝ)
    (hd : ∀ i,K i i≠0) (hp : ∀ i,expDen K z i≠0) :
    (∑ f,coeff r K f*Real.exp (exponent z f)) =
      (∏ i,expDen K z i)*(1-∑ i,r i/expDen K z i) := by
  have he (f : I → I) : coeff r K f*Real.exp (exponent z f)=
      choiceWeight (expRows K z) f*(1-fixedWeight r K f) := by
    unfold coeff
    rw [←exp_choice]
    ring
  simp_rw [he]
  unfold fixedWeight
  simp_rw [mul_sub,mul_one,Finset.mul_sum]
  rw [Finset.sum_sub_distrib,choice_sum,Finset.sum_comm]
  have hm (i : I) :
      (∑ f,choiceWeight (expRows K z) f*(if f i=i then r i/K i i else 0)) =
        (∏ j,expDen K z j)*(r i/expDen K z i) := by
    rw [choice_one_mark (expRows K z) i (fun j=>if j=i then r i/K i i else 0)]
    simp only [mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    have hdiag : expRows K z i i*(r i/K i i)=r i := by
      simp only [expRows,sub_self,Real.exp_zero,mul_one]
      field_simp [hd i]
    rw [hdiag,←Finset.prod_erase_mul Finset.univ (expDen K z) (Finset.mem_univ i)]
    change r i*(∏ l ∈ Finset.univ.erase i,expDen K z l)=_
    field_simp [hp i]
  simp_rw [hm]
  change (∏ i,expDen K z i)-(∑ i,(∏ j,expDen K z j)*(r i/expDen K z i))=_
  rw [←Finset.mul_sum]

theorem positive_resolvent (r : I → ℝ) (K : I → I → ℝ)
    (hr : ∀ i,0≤r i) (hK : ∀ i j,0≤K i j) (hd : ∀ i,0<K i i)
    (hr1 : ∑ i,r i=1) (hrow : ∀ i,∑ j,K i j=1)
    (hstat : ∀ j,∑ i,r i*K i j=r j) (H : diagonalCondition r K)
    (x : I → ℝ) (hx : ∀ i,0<x i) :
    (∑ i,r i*x i/(∑ j,K i j*x j))≤1 := by
  let z : I → ℝ := fun i=>Real.log (x i)
  have hDen (i : I) : expDen K z i=(∑ j,K i j*x j)/x i := by
    unfold expDen expRows z
    simp only [Real.exp_sub,Real.exp_log (hx _),←mul_div_assoc,Finset.sum_div]
  have hp (i : I) : 0<expDen K z i := by
    unfold expDen expRows
    exact Finset.sum_pos' (fun j _=>mul_nonneg (hK i j) (Real.exp_pos _).le)
      ⟨i,Finset.mem_univ i,mul_pos (hd i) (Real.exp_pos _)⟩
  have hh := exponential_certificate r K z hr hK (fun i=>(hd i).ne') hr1 hrow hstat H
  rw [exponential_expansion r K z (fun i=>(hd i).ne') (fun i=>(hp i).ne')] at hh
  have hb := (mul_nonneg_iff_of_pos_left (Finset.prod_pos (fun i _=>hp i))).1 hh
  apply sub_nonneg.mp at hb
  convert hb using 1
  apply Finset.sum_congr rfl
  intro i _
  rw [hDen,div_div_eq_mul_div]

open IncidenceRecoveryCone
def weightedForm (r : I → ℝ) (K : I → I → ℝ) (x y : I → ℝ) : ℝ :=
  (∑ i,r i*(∑ j,K i j*(x j)^2)*(y i)^2)-(∑ i,r i*x i*y i)^2

theorem weighted_form_nonnegative (r : I → ℝ) (K : I → I → ℝ)
    (hr : ∀ i,0≤r i) (hK : ∀ i j,0≤K i j) (hd : ∀ i,0<K i i)
    (hr1 : ∑ i,r i=1) (hrow : ∀ i,∑ j,K i j=1)
    (hstat : ∀ j,∑ i,r i*K i j=r j) (H : diagonalCondition r K)
    (x y : I → ℝ) :
    0≤weightedForm r K x y := by
  let W : ℝ := ∑ i,r i*(y i)^2
  have hW : 0≤W := Finset.sum_nonneg fun i _=>mul_nonneg (hr i) (sq_nonneg _)
  have hε (e : ℝ) (he : 0<e) :
      0≤weightedForm r K x y+e*W := by
    let p : I → ℝ := fun i=>(x i)^2+e
    have hp (i : I) : 0<p i := add_pos_of_nonneg_of_pos (sq_nonneg _) he
    let D : I → ℝ := fun i=>∑ j,K i j*p j
    have hD (i : I) : 0<D i := Finset.sum_pos' (fun j _=>mul_nonneg (hK i j) (hp j).le)
      ⟨i,Finset.mem_univ i,mul_pos (hd i) (hp i)⟩
    let u : I → ℝ := fun i=>Real.sqrt (r i)*x i/Real.sqrt (D i)
    let v : I → ℝ := fun i=>Real.sqrt (r i)*Real.sqrt (D i)*y i
    have hu (i : I) : (u i)^2=r i*(x i)^2/D i := by
      simp [u,div_pow,mul_pow,Real.sq_sqrt (hr i),Real.sq_sqrt (hD i).le]
    have hv (i : I) : (v i)^2=r i*D i*(y i)^2 := by
      simp [v,mul_pow,Real.sq_sqrt (hr i),Real.sq_sqrt (hD i).le]
    have huv (i : I) : u i*v i=r i*x i*y i := by
      dsimp [u,v]
      field_simp [(Real.sqrt_pos.2 (hD i)).ne']
      rw [mul_assoc]
      have hs := Real.sq_sqrt (hr i)
      nlinarith only [hs,congrArg (fun a : ℝ=>a*x i*y i) hs]
    have h1 : (∑ i,(u i)^2)≤1 := by
      simp_rw [hu]
      apply le_trans _ (positive_resolvent r K hr hK hd hr1 hrow hstat H p hp)
      apply Finset.sum_le_sum
      intro i _
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right he.le) (hr i)) (hD i).le
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
    have h3 := mul_le_mul_of_nonneg_right h1 (Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ)=>sq_nonneg (v i)))
    rw [one_mul] at h3
    have hsum := h2.trans h3
    simp_rw [huv,hv] at hsum
    have hD' (i : I) : D i=(∑ j,K i j*(x j)^2)+e := by
      dsimp [D,p]
      simp only [mul_add,Finset.sum_add_distrib,←Finset.sum_mul,hrow,one_mul]
    simp_rw [hD',mul_add,add_mul,Finset.sum_add_distrib] at hsum
    have hw : (∑ i,r i*e*(y i)^2)=e*W := by
      unfold W
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hw] at hsum
    unfold weightedForm
    linarith
  by_contra! hn
  let e : ℝ := -weightedForm r K x y/(2*(W+1))
  have he : 0<e := div_pos (by linarith) (by positivity)
  have hh := hε e he
  have heq : e*(2*(W+1)) = -weightedForm r K x y := by
    dsimp [e]
    field_simp [show 2*(W+1)≠0 by positivity]
  nlinarith only [hh,heq,he, mul_nonneg he.le hW]

def physicalB (t : ℝ) (h r : I → ℝ) (K : I → I → ℝ) (i j : I) : ℝ :=
  h j/h i*K i j/r j-t

omit [DecidableEq I] in theorem physical_form_identity (t : ℝ) (h r : I → ℝ) (K : I → I → ℝ)
    (hh : ∀ i,0<h i) (hr : ∀ i,0<r i) (x y : I → ℝ) :
    weightedForm r K (fun i=>x i*Real.sqrt (h i)/Real.sqrt (r i))
        (fun i=>y i/(Real.sqrt (h i)*Real.sqrt (r i))) =
      rowQuartic t (physicalB t h r K) x y := by
  let u : I → ℝ := fun i=>x i*Real.sqrt (h i)/Real.sqrt (r i)
  let v : I → ℝ := fun i=>y i/(Real.sqrt (h i)*Real.sqrt (r i))
  have hu (i : I) : (u i)^2=(x i)^2*(h i/r i) := by
    simp [u,div_pow,mul_pow,Real.sq_sqrt (hh i).le,Real.sq_sqrt (hr i).le]; ring
  have hv (i : I) : (v i)^2=(y i)^2/(h i*r i) := by
    simp [v,div_pow,mul_pow,Real.sq_sqrt (hh i).le,Real.sq_sqrt (hr i).le]
  have huv (i : I) : r i*u i*v i=x i*y i := by
    dsimp [u,v]
    field_simp [(Real.sqrt_pos.2 (hh i)).ne',(Real.sqrt_pos.2 (hr i)).ne']
    rw [Real.sq_sqrt (hr i).le]
    ring
  have he (i j : I) :
      r i*K i j*(u j)^2*(v i)^2=(h j/h i*K i j/r j)*(x j)^2*(y i)^2 := by
    rw [hu,hv]
    field_simp [(hh i).ne',(hr i).ne',(hr j).ne']
  change weightedForm r K u v = _
  unfold weightedForm rowQuartic physicalB
  simp only [Finset.mul_sum,Finset.sum_mul,←mul_assoc,he,huv]
  have he' (i j : I) : (h j/h i*K i j/r j)*(x j)^2*(y i)^2 =
      t*(x j)^2*(y i)^2+(h j/h i*K i j/r j-t)*(x j)^2*(y i)^2 := by ring
  simp_rw [he',Finset.sum_add_distrib]

theorem physical_probability_gate (t : ℝ) (h r : I → ℝ) (K : I → I → ℝ)
    (hh : ∀ i,0<h i) (hr : ∀ i,0<r i) (hK : ∀ i j,0≤K i j)
    (hd : ∀ i,0<K i i) (hr1 : ∑ i,r i=1) (hrow : ∀ i,∑ j,K i j=1)
    (hstat : ∀ j,∑ i,r i*K i j=r j) (H : diagonalCondition r K) :
    ∀ p q : I → ℝ,prob p → prob q → rowProbability t (physicalB t h r K) p q := by
  apply (quartic_all_iff_probability _ _).1
  intro x y
  rw [←physical_form_identity t h r K hh hr]
  exact weighted_form_nonnegative r K (fun i=>(hr i).le) hK hd hr1 hrow hstat H _ _

def fluxCondition (r : I → ℝ) (s : ℝ) : Prop :=
  ∀ k, (∑ i ∈ Finset.univ.erase k,(r i)^2/(r i-s))≤1

theorem common_flux_diagonal_iff (r : I → ℝ) (K : I → I → ℝ) (s : ℝ)
    (hr : ∀ i,0<r i) (hs : ∀ i,s<r i)
    (hdiag : ∀ i,K i i=1-s/r i) :
    diagonalCondition r K ↔ fluxCondition r s := by
  have h (i : I) : r i/K i i=(r i)^2/(r i-s) := by
    rw [hdiag]
    field_simp [(hr i).ne', (sub_pos.mpr (hs i)).ne']
  unfold diagonalCondition fluxCondition
  simp_rw [h]

theorem common_flux_physical_gate (t s : ℝ) (h r : I → ℝ) (K : I → I → ℝ)
    (hh : ∀ i,0<h i) (hr : ∀ i,0<r i) (hK : ∀ i j,0≤K i j)
    (hs : ∀ i,s<r i) (hdiag : ∀ i,K i i=1-s/r i)
    (hr1 : ∑ i,r i=1) (hrow : ∀ i,∑ j,K i j=1)
    (hstat : ∀ j,∑ i,r i*K i j=r j) (H : fluxCondition r s) :
    ∀ p q : I → ℝ,prob p → prob q → rowProbability t (physicalB t h r K) p q := by
  apply physical_probability_gate t h r K hh hr hK _ hr1 hrow hstat
    ((common_flux_diagonal_iff r K s hr hs hdiag).2 H)
  intro i
  rw [hdiag]
  exact sub_pos.mpr ((div_lt_one (hr i)).2 (hs i))

def literalR (i : Fin 4) : ℝ := (i.val+1)/10

def literalK (i j : Fin 4) : ℝ :=
  if i=j then 1-(1/20)/literalR i
  else (1/20)/literalR i*((if j=i+1 then 99/100 else 0)+1/300)

def literalX : Fin 4 → ℝ := ![1,8,4,2]
def literalY (i : Fin 4) : ℝ :=
  literalR i*literalX i/(∑ j,literalK i j*(literalX j)^2)

def literalB := physicalB (1/10000) literalR literalR literalK

theorem literal_dense_stationary :
    (∀ i j,0<literalK i j) ∧
    (∀ i,literalK i i=1-(1/20)/literalR i) ∧
    (∀ i,∑ j,literalK i j=1) ∧
    (∀ j,∑ i,literalR i*literalK i j=literalR j) ∧
    (∀ i j,0≤literalB i j) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [literalK,literalR]
  · intro i
    simp [literalK]
  · intro i
    fin_cases i <;> norm_num [literalK,literalR,Fin.sum_univ_succ]
  · intro j
    fin_cases j <;> norm_num [literalK,literalR,Fin.sum_univ_succ]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [literalB,physicalB,literalK,literalR]

theorem literal_dense_failure :
    ¬ (∀ p q : Fin 4 → ℝ,prob p → prob q → rowProbability (1/10000) literalB p q) := by
  intro H
  have hh := (quartic_all_iff_probability _ _).2 H literalX literalY
  norm_num [rowQuartic,literalX,literalY,literalB,physicalB,literalK,literalR,Fin.sum_univ_succ] at hh

end
end D5.S3.Quantum.Recovery.Projection.CommonFluxRoot
