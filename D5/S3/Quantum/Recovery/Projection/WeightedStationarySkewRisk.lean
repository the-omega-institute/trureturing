/- GID: D5/S3/Quantum/Recovery/Projection/WeightedStationarySkewRisk
   generality: I
   mirror-B: D5/B/S3/Quantum/Recovery/Projection/WeightedStationarySkewRisk
   mirror-E: none(waiver:actual-stationary-skew-recovery)
   anchors: []
   utility: none
   digest: Exact weighted stationary skew perturbation and literal three-label nonreversible recovery row. -/
import D5.S3.Quantum.Recovery.Projection.DoublyStochasticDirectedRisk
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

open scoped BigOperators
namespace D5.S3.Quantum.Recovery.Projection.WeightedStationarySkewRisk
open IncidenceRecoveryCone
noncomputable section
set_option autoImplicit false

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

/-- The actual shared-row kernel after weighting the positive
stationary matrix. Its constant risk is removed entrywise. -/
def weightedKernel (t : ℝ) (w : I → ℝ) (M : I → I → ℝ) (l i : I) : ℝ :=
  w l / w i * M l i - t

def variance (w p : I → ℝ) : ℝ :=
  ∑ i, (p i-w i)^2/w i

def centered (M : I → I → ℝ) (p : I → ℝ) (i : I) : ℝ :=
  (∑ j, M i j*p j)-1

/-- A direct reciprocal estimate for weighted stationary perturbations.
The quadratic moment is controlled by the same weighted deviation
as the positive first moment, without approximation to the inverse. -/
private theorem perturbation_reciprocal (w : I → ℝ) (M : I → I → ℝ)
    (α β lam μ : ℝ) (hα : 0<α) (hβ : 0<β)
    (hw : ∀ i,α≤w i) (hM : ∀ i j,β≤M i j)
    (hscale : μ≤lam*α*β)
    (p : I → ℝ) (hp : prob p)
    (hE : (∑ i,p i*centered M p i)=lam*variance w p)
    (hV : (∑ i,w i*(centered M p i)^2)≤μ*variance w p) :
    (∑ i,p i/(∑ j,M i j*p j))≤1 := by
  let a (i : I) := ∑ j,M i j*p j
  let z (i : I) := centered M p i
  have ha (i : I) : β≤a i := by
    calc
      β=β*(∑ j,p j) := by rw [hp.2,mul_one]
      _=∑ j,β*p j := Finset.mul_sum _ _ _
      _≤a i := Finset.sum_le_sum (fun j _=>mul_le_mul_of_nonneg_right (hM i j) (hp.1 j))
  have ha0 (i : I) : 0<a i := hβ.trans_le (ha i)
  have hw0 (i : I) : 0<w i := hα.trans_le (hw i)
  have hp1 (i : I) : p i≤1 := by
    rw [←hp.2]
    exact Finset.single_le_sum (fun j _=>hp.1 j) (Finset.mem_univ i)
  have hvar : 0≤variance w p := by
    unfold variance
    exact Finset.sum_nonneg (fun i _=>div_nonneg (sq_nonneg _) (hw0 i).le)
  have hab : 0<α*β := mul_pos hα hβ
  have hterm (i : I) : p i*(z i)^2/a i≤(1/(α*β))*(w i*(z i)^2) := by
    have h1 : p i/a i≤1/β :=
      (div_le_div_of_nonneg_right (hp1 i) (ha0 i).le).trans
        (div_le_div_of_nonneg_left (by norm_num) hβ (ha i))
    have h2 : 1/β≤(1/(α*β))*w i := by
      apply (div_le_iff₀ hβ).2
      calc
        1=α/α := (div_self hα.ne').symm
        _≤w i/α := div_le_div_of_nonneg_right (hw i) hα.le
        _=(1/(α*β))*w i*β := by field_simp [hα.ne',hβ.ne'] <;> ring
    calc
      _=(p i/a i)*(z i)^2 := by ring
      _≤((1/(α*β))*w i)*(z i)^2 := mul_le_mul_of_nonneg_right (h1.trans h2) (sq_nonneg _)
      _=_ := by ring
  have hrem : (∑ i,p i*(z i)^2/a i)≤lam*variance w p := by
    calc
      _≤∑ i,(1/(α*β))*(w i*(z i)^2) := Finset.sum_le_sum (fun i _=>hterm i)
      _=(1/(α*β))*(∑ i,w i*(z i)^2) := (Finset.mul_sum _ _ _).symm
      _≤(1/(α*β))*(μ*variance w p) := mul_le_mul_of_nonneg_left hV (by positivity)
      _≤lam*variance w p := by
        have hm : μ/(α*β)≤lam := (div_le_iff₀ hab).2 (by simpa [mul_assoc] using hscale)
        calc
          _= (μ/(α*β))*variance w p := by ring
          _≤_ := mul_le_mul_of_nonneg_right hm hvar
  have hidentity (i : I) : p i/a i=p i-p i*z i+p i*(z i)^2/a i := by
    have hz : a i=1+z i := by dsimp [a,z,centered]; ring
    field_simp [(ha0 i).ne']
    rw [hz]
    ring
  change (∑ i,p i/a i)≤1
  simp_rw [hidentity,Finset.sum_add_distrib,Finset.sum_sub_distrib,hp.2]
  change (∑ i,p i*z i)=lam*variance w p at hE
  linarith only [hE,hrem]

/-- Exact full actual row gate for a nonnegative weighted stationary
perturbation certified by finite first and second moments. The
normalization by w is performed on the source distribution only;
the reciprocal estimate then controls every destination distribution. -/
theorem actual_weighted_perturbation_row
    (t : ℝ) (w : I → ℝ) (M : I → I → ℝ)
    (α β lam μ : ℝ) (hα : 0<α) (hβ : 0<β)
    (hw : ∀ i,α≤w i) (hM : ∀ i j,β≤M i j) (hscale : μ≤lam*α*β)
    (hE : ∀ p : I → ℝ,prob p → (∑ i,p i*centered M p i)=lam*variance w p)
    (hV : ∀ p : I → ℝ,prob p → (∑ i,w i*(centered M p i)^2)≤μ*variance w p)
    (p q : I → ℝ) (hp : prob p) (hq : prob q) :
    rowProbability t (weightedKernel t w M) p q := by
  have hw0 (i : I) : 0<w i := hα.trans_le (hw i)
  let total : ℝ := ∑ i,p i/w i
  have htotal : 0<total := by
    have hn : 0≤total := Finset.sum_nonneg (fun i _=>div_nonneg (hp.1 i) (hw0 i).le)
    by_contra! h
    have hz : total=0 := le_antisymm h hn
    have hpz (i : I) : p i=0 := by
      have hi : p i/w i≤total :=
        Finset.single_le_sum (fun j _=>div_nonneg (hp.1 j) (hw0 j).le) (Finset.mem_univ i)
      rw [hz] at hi
      have hpi := (div_le_iff₀ (hw0 i)).1 hi
      exact le_antisymm (by simpa using hpi) (hp.1 i)
    have hsum:=hp.2
    simp [hpz] at hsum
  let r (i : I) := (p i/w i)/total
  have hr : prob r := by
    refine ⟨fun i=>div_nonneg (div_nonneg (hp.1 i) (hw0 i).le) htotal.le,?_⟩
    change (∑ i,(p i/w i)/total)=1
    rw [←Finset.sum_div]
    exact div_self htotal.ne'
  have hpr (i : I) : p i=w i*total*r i := by
    dsimp [r]
    field_simp [(hw0 i).ne',htotal.ne'] <;> ring
  have hrec := perturbation_reciprocal w M α β lam μ hα hβ hw hM hscale r hr (hE r hr) (hV r hr)
  let a (l : I) := t+∑ i,weightedKernel t w M l i*p i
  have hscore (l : I) : a l=w l*total*(∑ i,M l i*r i) := by
    dsimp [a,weightedKernel]
    have hsum : (∑ i,(w l/w i*M l i-t)*p i)=
        (∑ i,w l/w i*M l i*p i)-t*(∑ i,p i) := by
      simp_rw [sub_mul,Finset.sum_sub_distrib,←Finset.mul_sum]
    rw [hsum,hp.2,mul_one]
    have hh : (∑ i,w l/w i*M l i*p i)=w l*total*(∑ i,M l i*r i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [hpr]
      field_simp [(hw0 i).ne'] <;> ring
    rw [hh]
    ring
  have hMr (i : I) : 0<∑ j,M i j*r j := by
    have hle : β≤∑ j,M i j*r j := by
      calc
        β=β*(∑ j,r j) := by rw [hr.2,mul_one]
        _=∑ j,β*r j := Finset.mul_sum _ _ _
        _≤_ := Finset.sum_le_sum (fun j _=>mul_le_mul_of_nonneg_right (hM i j) (hr.1 j))
    exact hβ.trans_le hle
  have ha (i : I) : 0<a i := by
    rw [hscore]
    exact mul_pos (mul_pos (hw0 i) htotal) (hMr i)
  have hratio (i : I) : p i/a i=r i/(∑ j,M i j*r j) := by
    rw [hpr,hscore]
    field_simp [(hw0 i).ne',htotal.ne',(hMr i).ne'] <;> ring
  have hrec' : (∑ i,p i/a i)≤1 := by simpa only [hratio] using hrec
  exact DoublyStochasticDirectedRisk.reciprocal_row
    (weightedKernel t w M) p q hq hp t ha hrec'

/-- Concrete three-label circulation, with stationary weight w.
The signs are cyclic and no reversible constraint is imposed. -/
def skew3 (w : Fin 3 → ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![0,-w 2,w 1],![w 2,0,-w 0],![-w 1,w 0,0]]

def stationary3 (w : Fin 3 → ℝ) (lam κ : ℝ) (i j : Fin 3) : ℝ :=
  1+lam*((if i=j then 1/w i else 0)-1)+κ*skew3 w i j

private theorem stationary3_centered (w p : Fin 3 → ℝ) (lam κ : ℝ)
    (hp : prob p) (i : Fin 3) :
    centered (stationary3 w lam κ) p i =
      lam*(p i/w i-1)+κ*(∑ j,skew3 w i j*p j) := by
  have h:=hp.2
  rw [Fin.sum_univ_three] at h
  have hps : p 2=1-p 0-p 1 := by linarith only [h]
  fin_cases i <;> simp [centered,stationary3,skew3,Fin.sum_univ_three] <;>
    simp only [hps] <;> ring

private theorem energy3 (w p : Fin 3 → ℝ) (lam κ : ℝ)
    (hw : prob w) (hw0 : ∀ i,0<w i) (hp : prob p) :
    (∑ i,p i*centered (stationary3 w lam κ) p i)=lam*variance w p := by
  have hs:=hw.2
  have ht:=hp.2
  rw [Fin.sum_univ_three] at hs ht
  simp_rw [stationary3_centered w p lam κ hp]
  simp [variance,skew3,Fin.sum_univ_three]
  field_simp [(hw0 0).ne',(hw0 1).ne',(hw0 2).ne']
  have hws : w 2=1-w 0-w 1 := by linarith only [hs]
  have hps : p 2=1-p 0-p 1 := by linarith only [ht]
  simp only [hws,hps]
  ring

private theorem norm3 (w p : Fin 3 → ℝ) (lam κ : ℝ)
    (hw : prob w) (hw0 : ∀ i,0<w i) (hp : prob p) :
    (∑ i,w i*(centered (stationary3 w lam κ) p i)^2)=
      (lam^2+κ^2*w 0*w 1*w 2)*variance w p := by
  have hs:=hw.2
  have ht:=hp.2
  rw [Fin.sum_univ_three] at hs ht
  have hws : w 2=1-w 0-w 1 := by linarith only [hs]
  have hps : p 2=1-p 0-p 1 := by linarith only [ht]
  simp_rw [stationary3_centered w p lam κ hp]
  simp [variance,skew3,Fin.sum_univ_three]
  field_simp [(hw0 0).ne',(hw0 1).ne',(hw0 2).ne']
  rw [hws,hps]
  ring

private theorem stationary3_columns (w : Fin 3 → ℝ) (lam κ : ℝ)
    (hw : prob w) (hw0 : ∀ i,0<w i) (i : Fin 3) :
    (∑ l,w l*stationary3 w lam κ l i)=1 := by
  have hs:=hw.2
  rw [Fin.sum_univ_three] at hs
  have hws : w 2=1-w 0-w 1 := by linarith only [hs]
  fin_cases i <;> simp [stationary3,skew3,Fin.sum_univ_three] <;>
    field_simp [(hw0 0).ne',(hw0 1).ne',(hw0 2).ne'] <;>
    simp only [hws] <;> ring

/-- Literal finite three-label stationary circulation. In the
heterogeneous secular example the exact rational bounds below are
supplied by the positive secular root for private counts (0,2,4).
The proven kernel is nonnegative, uses the exact residual column
budgets 1/w_i−3t, and satisfies all actual shared row tests. The
private singleton completion and optimality lower bound use the
separate shared/private incidence theorem. -/
theorem actual_three_label_nonreversible_row
    (t : ℝ) (w : Fin 3 → ℝ)
    (hw : prob w)
    (ha : 292/1000≤w 0 ∧ w 0≤293/1000)
    (hb : 329/1000≤w 1 ∧ w 1≤330/1000)
    (hc : 377/1000≤w 2 ∧ w 2≤378/1000)
    (ht : 806/1000≤t ∧ t≤807/1000) :
    let M:=stationary3 w (1/100) (1/6)
    let B:=weightedKernel t w M
    (∀ l i,0≤B l i) ∧
    (∀ i,(∑ l,B l i)=1/w i-3*t) ∧
    (∀ p q : Fin 3 → ℝ,prob p → prob q → rowProbability t B p q) := by
  let M:=stationary3 w (1/100) (1/6)
  let B:=weightedKernel t w M
  have hwlow (i : Fin 3) : (292/1000:ℝ)≤w i := by
    fin_cases i
    · exact ha.1
    · change (292/1000:ℝ)≤w 1
      linarith only [hb.1]
    · change (292/1000:ℝ)≤w 2
      linarith only [hc.1]
  have hw0 (i : Fin 3) : 0<w i := by linarith [hwlow i]
  have hw1 (i : Fin 3) : w i≤1 := by
    fin_cases i
    · change w 0≤1; linarith only [ha.2]
    · change w 1≤1; linarith only [hb.2]
    · change w 2≤1; linarith only [hc.2]
  have hdiag (i : Fin 3) : 1≤M i i := by
    have hdiv (j : Fin 3) : 1≤1/w j := (le_div_iff₀ (hw0 j)).2 (by simpa using hw1 j)
    fin_cases i
    · have h0:=hdiv 0
      simpa [M,stationary3,skew3,one_div] using h0
    · have h1:=hdiv 1
      simpa [M,stationary3,skew3,one_div] using h1
    · have h2:=hdiv 2
      simpa [M,stationary3,skew3,one_div] using h2
  have h01 : (927/1000:ℝ)≤M 0 1 := by
    simp [M,stationary3,skew3]
    linarith only [hc.2]
  have h02 : (99/100:ℝ)+(329/1000)/6≤M 0 2 := by
    simp [M,stationary3,skew3]
    linarith only [hb.1]
  have h12 : (99/100:ℝ)-(293/1000)/6≤M 1 2 := by
    simp [M,stationary3,skew3]
    linarith only [ha.2]
  have hM (i j : Fin 3) : (9/10:ℝ)≤M i j := by
    by_cases h : i=j
    · subst j
      exact (by norm_num : (9/10:ℝ)≤1).trans (hdiag i)
    · fin_cases i <;> fin_cases j <;> simp [M,stationary3,skew3] at h ⊢ <;>
        linarith only [ha.1,ha.2,hb.1,hb.2,hc.1,hc.2]
  have hprod01 : t*w 1≤w 0*M 0 1 := by
    calc
      _≤(807/1000:ℝ)*(330/1000) := mul_le_mul ht.2 hb.2 (hw0 1).le (by norm_num)
      _≤(292/1000:ℝ)*(927/1000) := by norm_num
      _≤_ :=mul_le_mul ha.1 h01 (by norm_num) (hw0 0).le
  have hprod02 : t*w 2≤w 0*M 0 2 := by
    calc
      _≤(807/1000:ℝ)*(378/1000) := mul_le_mul ht.2 hc.2 (hw0 2).le (by norm_num)
      _≤(292/1000:ℝ)*(99/100+(329/1000)/6) := by norm_num
      _≤_ :=mul_le_mul ha.1 h02 (by norm_num) (hw0 0).le
  have hprod12 : t*w 2≤w 1*M 1 2 := by
    calc
      _≤(807/1000:ℝ)*(378/1000) := mul_le_mul ht.2 hc.2 (hw0 2).le (by norm_num)
      _≤(329/1000:ℝ)*(99/100-(293/1000)/6) := by norm_num
      _≤_ :=mul_le_mul hb.1 h12 (by norm_num) (hw0 1).le
  have hreverse (i j : Fin 3) (h : w j≤w i) : t*w j≤w i*M i j := by
    calc
      _≤(9/10:ℝ)*w j := mul_le_mul_of_nonneg_right (by linarith only [ht.2]) (hw0 j).le
      _≤(9/10:ℝ)*w i := mul_le_mul_of_nonneg_left h (by norm_num)
      _≤M i j*w i := mul_le_mul_of_nonneg_right (hM i j) (hw0 i).le
      _=_ := mul_comm _ _
  have hA (i j : Fin 3) : t≤w i/w j*M i j := by
    have hprod : t*w j≤w i*M i j := by
      fin_cases i <;> fin_cases j
      · exact hreverse 0 0 le_rfl
      · exact hprod01
      · exact hprod02
      · exact hreverse 1 0 (by linarith only [ha.2,hb.1])
      · exact hreverse 1 1 le_rfl
      · exact hprod12
      · exact hreverse 2 0 (by linarith only [ha.2,hc.1])
      · exact hreverse 2 1 (by linarith only [hb.2,hc.1])
      · exact hreverse 2 2 le_rfl
    have hh := (le_div_iff₀ (hw0 j)).2 hprod
    convert hh using 1 <;> ring
  refine ⟨fun l i=>sub_nonneg.mpr (hA l i),?_,?_⟩
  · intro i
    change (∑ l,(w l/w i*M l i-t))=_
    rw [Finset.sum_sub_distrib]
    have he : (∑ l,w l/w i*M l i)=(∑ l,w l*M l i)/w i := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro l _
      ring
    rw [he,stationary3_columns w (1/100) (1/6) hw hw0]
    simp
  · intro p q hp hq
    have hμ : (1/100:ℝ)^2+(1/6:ℝ)^2*w 0*w 1*w 2≤
        (1/100:ℝ)*(292/1000)*(9/10) := by
      have h1 : w 0*w 1*w 2≤(293/1000:ℝ)*(330/1000)*(378/1000) := by
        exact mul_le_mul (mul_le_mul ha.2 hb.2 (hw0 1).le (by norm_num)) hc.2
          (hw0 2).le (by norm_num)
      nlinarith only [h1]
    exact actual_weighted_perturbation_row t w M (292/1000) (9/10) (1/100)
      ((1/100)^2+(1/6)^2*w 0*w 1*w 2) (by norm_num) (by norm_num)
      hwlow hM hμ (fun p hp=>energy3 w p _ _ hw hw0 hp)
      (fun p hp=>(norm3 w p _ _ hw hw0 hp).le) p q hp hq

#print axioms actual_weighted_perturbation_row
#print axioms actual_three_label_nonreversible_row
end
end D5.S3.Quantum.Recovery.Projection.WeightedStationarySkewRisk
