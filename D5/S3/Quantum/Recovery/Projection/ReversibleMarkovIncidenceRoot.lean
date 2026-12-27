/- GID: D5/S3/Quantum/Recovery/Projection/ReversibleMarkovIncidenceRoot
   generality: I
   mirror-B: D5/B/S3/Quantum/Recovery/Projection/ReversibleMarkovIncidenceRoot
   mirror-E: none(waiver:exact-finite-mathematical-certificate)
   anchors: []
   utility: none
   digest: Exact partition row gate and literal directed Hessian obstruction at the Markov dual root. -/
import D5.S3.Quantum.Recovery.Projection.IncidenceRecoveryCone
import Mathlib.Tactic

open scoped BigOperators
namespace D5.S3.Quantum.Recovery.Projection.ReversibleMarkovIncidenceRoot
noncomputable section
set_option autoImplicit false

open IncidenceRecoveryCone

def directedK (i j : Fin 3) : ℝ :=
  if i=j then 35/100 else if j=i+1 then 24/100 else 41/100

def directedB (i j : Fin 3) : ℝ := 3*directedK i j-7/10

theorem directed_positive_budget :
    (∀ i j,0≤directedB i j) ∧
    (∀ j, (∑ i,directedB i j)=9/10) ∧
    (∀ i, (∑ j,directedK i j)=1) ∧
    (∀ j, (∑ i,directedK i j)=1) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [directedB,directedK]
  · intro j
    fin_cases j <;> norm_num [Fin.sum_univ_three,directedB,directedK]
  · intro i
    fin_cases i <;> norm_num [Fin.sum_univ_three,directedK]
  · intro j
    fin_cases j <;> norm_num [Fin.sum_univ_three,directedK]

def directedApply (x : Fin 3 → ℝ) (i : Fin 3) : ℝ := ∑ j,directedK i j*x j

theorem directed_hessian_identity (x : Fin 3 → ℝ) :
    (∑ i,x i*directedApply x i)-(∑ i,(directedApply x i)^2)=
      (9/10000:ℝ)*((x 0-x 1)^2+(x 0-x 2)^2+(x 1-x 2)^2) := by
  norm_num [Fin.sum_univ_three,directedApply,directedK]
  ring

theorem directed_hessian_nonnegative (x : Fin 3 → ℝ) :
    (∑ i,(directedApply x i)^2)≤∑ i,x i*directedApply x i := by
  have hh := directed_hessian_identity x
  have hz : 0≤(9/10000:ℝ)*((x 0-x 1)^2+(x 0-x 2)^2+(x 1-x 2)^2) := by positivity
  linarith

def witnessX (i : Fin 3) : ℝ := if i=0 then 0 else 1
def witnessY (i : Fin 3) : ℝ := if i=0 then 0 else if i=1 then 4 else 3

theorem directed_quartic_negative :
    rowQuartic (7/10) directedB witnessX witnessY= -(4/25:ℝ) := by
  norm_num [rowQuartic,Fin.sum_univ_three,directedB,directedK,witnessX,witnessY]

def rowMForm (M : Fin 3 → Fin 3 → ℝ) (x y : Fin 3 → ℝ) : ℝ :=
  (∑ l,∑ i,M l i*(x i)^2*(y l)^2) - (∑ i,x i*y i)^2

theorem shifted_row_identity (t : ℝ) (M : Fin 3 → Fin 3 → ℝ) (x y : Fin 3 → ℝ) :
    rowQuartic t (fun i j=> M i j-t) x y=rowMForm M x y := by
  simp [rowQuartic,rowMForm,Fin.sum_univ_three]
  ring

def rankOneM (h : Fin 3 → ℝ) (i j : Fin 3) : ℝ := h j/h i

def pairSplitM (h : Fin 3 → ℝ) (s : ℝ) (i j : Fin 3) : ℝ :=
  if i=2 then (if j=2 then rankOneM h i j/(1-s) else 0)
  else (if j=2 then 0 else rankOneM h i j/s)

def mixedM (h : Fin 3 → ℝ) (s a : ℝ) (i j : Fin 3) : ℝ :=
  (1-a)*rankOneM h i j+a*pairSplitM h s i j

theorem rankOne_gate (h x y : Fin 3 → ℝ) (hh : ∀ i,0<h i) :
    0≤rowMForm (rankOneM h) x y := by
  let u : Fin 3 → ℝ := fun i => Real.sqrt (h i)*x i
  let v : Fin 3 → ℝ := fun i => y i/Real.sqrt (h i)
  have huv (i : Fin 3) : u i*v i=x i*y i := by
    dsimp [u,v]
    field_simp [(Real.sqrt_pos.2 (hh i)).ne']
  have hu (i : Fin 3) : (u i)^2=h i*(x i)^2 := by
    simp [u,mul_pow,Real.sq_sqrt (hh i).le]
  have hv (i : Fin 3) : (v i)^2=(y i)^2/h i := by
    simp [v,div_pow,Real.sq_sqrt (hh i).le]
  have he (i j : Fin 3) : rankOneM h i j*(x j)^2*(y i)^2=(u j)^2*(v i)^2 := by
    rw [hu,hv]
    unfold rankOneM
    ring
  unfold rowMForm
  simp_rw [he,←huv]
  have hsum : (∑ l,∑ i,(u i)^2*(v l)^2)=(∑ i,(u i)^2)*(∑ l,(v l)^2) := by
    simp_rw [←Finset.sum_mul,Finset.mul_sum]
  rw [hsum]
  exact sub_nonneg.mpr (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v)

theorem pairSplit_gate (h x y : Fin 3 → ℝ) (hh : ∀ i,0<h i)
    (s : ℝ) (hs : 0<s) (hs1 : s<1) :
    0≤rowMForm (pairSplitM h s) x y := by
  let u : Fin 3 → ℝ := fun i => Real.sqrt (h i)*x i
  let v : Fin 3 → ℝ := fun i => y i/Real.sqrt (h i)
  have huv (i : Fin 3) : u i*v i=x i*y i := by
    dsimp [u,v]
    field_simp [(Real.sqrt_pos.2 (hh i)).ne']
  have hu (i : Fin 3) : (u i)^2=h i*(x i)^2 := by
    simp [u,mul_pow,Real.sq_sqrt (hh i).le]
  have hv (i : Fin 3) : (v i)^2=(y i)^2/h i := by
    simp [v,div_pow,Real.sq_sqrt (hh i).le]
  have he (i j : Fin 3) (d : ℝ) :
      rankOneM h i j/d*(x j)^2*(y i)^2=(u j)^2*(v i)^2/d := by
    rw [hu,hv]
    unfold rankOneM
    ring
  have hform : rowMForm (pairSplitM h s) x y =
      ((u 0)^2+(u 1)^2)*((v 0)^2+(v 1)^2)/s +
      ((u 2)^2*(v 2)^2)/(1-s) -
      (u 0*v 0+u 1*v 1+u 2*v 2)^2 := by
    unfold rowMForm
    simp [Fin.sum_univ_three, pairSplitM,he,←huv]
    ring
  rw [hform]
  let A := u 0*v 0+u 1*v 1
  let B := u 2*v 2
  have hAB : A^2/s+B^2/(1-s)-(A+B)^2 =
      ((1-s)*A-s*B)^2/(s*(1-s)) := by
    field_simp [hs.ne', (sub_pos.mpr hs1).ne']
    ring
  have hblock : A^2≤((u 0)^2+(u 1)^2)*((v 0)^2+(v 1)^2) := by
    dsimp [A]
    nlinarith only [sq_nonneg (u 0*v 1-u 1*v 0)]
  have hblock' := div_le_div_of_nonneg_right hblock hs.le
  have hnon : 0≤((1-s)*A-s*B)^2/(s*(1-s)) := by positivity [sub_pos.mpr hs1]
  have hB : B^2=(u 2)^2*(v 2)^2 := by dsimp [B]; ring
  rw [hB] at hAB
  change 0≤((u 0)^2+(u 1)^2)*((v 0)^2+(v 1)^2)/s +
      ((u 2)^2*(v 2)^2)/(1-s) - (A+B)^2
  linarith only [hblock',hAB,hnon]

theorem mixed_partition_gate (h x y : Fin 3 → ℝ) (hh : ∀ i,0<h i)
    (s a t : ℝ) (hs : 0<s) (hs1 : s<1) (ha : 0≤a) (ha1 : a≤1) :
    0≤rowQuartic t (fun i j=>mixedM h s a i j-t) x y := by
  rw [shifted_row_identity]
  have he : rowMForm (mixedM h s a) x y=
      (1-a)*rowMForm (rankOneM h) x y+a*rowMForm (pairSplitM h s) x y := by
    simp [rowMForm,mixedM,Fin.sum_univ_three]
    ring
  rw [he]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr ha1) (rankOne_gate h x y hh))
    (mul_nonneg ha (pairSplit_gate h x y hh s hs hs1))

def literalH (i : Fin 3) : ℝ :=
  if i=0 then 9/10 else if i=1 then 11/10 else 99/97

def literalCap (i : Fin 3) : ℝ :=
  if i=0 then 6/25 else if i=1 then 21/25 else 2919/4850

def literalB (i j : Fin 3) : ℝ :=
  mixedM literalH (200/297) (1/100) i j-41/50

theorem literal_reciprocal_failure :
    rankOneM literalH 1 0 < (41/50:ℝ) := by
  norm_num [rankOneM,literalH]

theorem literal_partition_budget :
    (∀ i j,0≤literalB i j) ∧
    (∀ j,(∑ i,literalB i j)=literalCap j) ∧
    (∀ j,0≤literalCap j ∧ literalCap j≤1) := by
  refine ⟨?_,?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [literalB,literalH,mixedM,pairSplitM,rankOneM]
  · intro j
    fin_cases j <;>
      norm_num [literalB,literalH,mixedM,pairSplitM,rankOneM,literalCap,Fin.sum_univ_three]
  · intro j
    fin_cases j <;> norm_num [literalCap]

theorem literal_partition_full_quartic (x y : Fin 3 → ℝ) :
    0≤rowQuartic (41/50) literalB x y := by
  have hh (i : Fin 3) : 0<literalH i := by
    fin_cases i <;> norm_num [literalH]
  exact mixed_partition_gate literalH x y hh (200/297) (1/100) (41/50)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem literal_root :
    (∑ i : Fin 3,(1/3:ℝ)/literalH i)=1 := by
  norm_num [literalH,Fin.sum_univ_three]

theorem directed_fails_full_gate :
    ¬ (∀ p q : Fin 3 → ℝ,prob p → prob q → rowProbability (7/10) directedB p q) := by
  intro hh
  have hq := (quartic_all_iff_probability (7/10) directedB).2 hh witnessX witnessY
  rw [directed_quartic_negative] at hq
  norm_num at hq

theorem literal_partition_full_probability_gate :
    ∀ p q : Fin 3 → ℝ,prob p → prob q → rowProbability (41/50) literalB p q :=
  (quartic_all_iff_probability (41/50) literalB).1 literal_partition_full_quartic

theorem finite_root_lower {I : Type*} [Fintype I] (t : ℝ) (B : I → I → ℝ)
    (q h : I → ℝ) (hq : ∀ i,0≤q i) (hh : ∀ i,0<h i)
    (hcol : ∀ j,(∑ i,q i*(t+B i j))≤h j)
    (H : ∀ p z : I → ℝ,prob p → prob z → rowProbability t B p z) :
    (∑ i,q i/h i)≤1 := by
  let x : I → ℝ := fun i=>Real.sqrt (q i)/h i
  let y : I → ℝ := fun i=>Real.sqrt (q i)
  have hx (i : I) : (x i)^2=q i/(h i)^2 := by
    simp [x,div_pow,Real.sq_sqrt (hq i)]
  have hy (i : I) : (y i)^2=q i := Real.sq_sqrt (hq i)
  have hxy (i : I) : x i*y i=q i/h i := by
    dsimp [x,y]
    rw [div_mul_eq_mul_div,←pow_two,Real.sq_sqrt (hq i)]
  have hform : t*(∑ i,(x i)^2)*(∑ i,(y i)^2)+(∑ l,∑ i,B l i*(x i)^2*(y l)^2)=
      ∑ j,(x j)^2*(∑ i,q i*(t+B i j)) := by
    have ht0 : t*(∑ i,(x i)^2)*(∑ i,(y i)^2)=
        ∑ j,∑ i,t*(x j)^2*(y i)^2 := by
      simp_rw [←Finset.mul_sum,←Finset.sum_mul]
      congr 1
      exact Finset.mul_sum Finset.univ (fun i=> (x i)^2) t
    rw [ht0,Finset.sum_comm (f:= fun l i => B l i*(x i)^2*(y l)^2),
      ←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [←Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hy]
    ring
  have Hx := (quartic_all_iff_probability t B).2 H x y
  unfold rowQuartic at Hx
  rw [hform] at Hx
  simp_rw [hxy] at Hx
  have hupper : (∑ j,(x j)^2*(∑ i,q i*(t+B i j)))≤∑ j,q j/h j := by
    apply Finset.sum_le_sum
    intro j _
    have hb := mul_le_mul_of_nonneg_left (hcol j) (sq_nonneg (x j))
    have he : (x j)^2*h j=q j/h j := by
      rw [hx]
      field_simp [(hh j).ne']
    exact hb.trans_eq he
  have hnon : 0≤∑ j,q j/h j := Finset.sum_nonneg fun j _=>div_nonneg (hq j) (hh j).le
  by_contra! hbad
  have hp := mul_pos (lt_trans zero_lt_one hbad) (sub_pos.mpr hbad)
  nlinarith only [Hx,hupper,hp,hnon]

end
end D5.S3.Quantum.Recovery.Projection.ReversibleMarkovIncidenceRoot
#print axioms D5.S3.Quantum.Recovery.Projection.ReversibleMarkovIncidenceRoot.directed_positive_budget
#print axioms D5.S3.Quantum.Recovery.Projection.ReversibleMarkovIncidenceRoot.directed_hessian_identity
#print axioms D5.S3.Quantum.Recovery.Projection.ReversibleMarkovIncidenceRoot.directed_hessian_nonnegative
#print axioms D5.S3.Quantum.Recovery.Projection.ReversibleMarkovIncidenceRoot.directed_quartic_negative
#print axioms D5.S3.Quantum.Recovery.Projection.ReversibleMarkovIncidenceRoot.shifted_row_identity
#print axioms D5.S3.Quantum.Recovery.Projection.ReversibleMarkovIncidenceRoot.rankOne_gate
#print axioms D5.S3.Quantum.Recovery.Projection.ReversibleMarkovIncidenceRoot.pairSplit_gate
#print axioms D5.S3.Quantum.Recovery.Projection.ReversibleMarkovIncidenceRoot.mixed_partition_gate
#print axioms D5.S3.Quantum.Recovery.Projection.ReversibleMarkovIncidenceRoot.literal_reciprocal_failure
#print axioms D5.S3.Quantum.Recovery.Projection.ReversibleMarkovIncidenceRoot.literal_partition_budget
#print axioms D5.S3.Quantum.Recovery.Projection.ReversibleMarkovIncidenceRoot.literal_partition_full_quartic
#print axioms D5.S3.Quantum.Recovery.Projection.ReversibleMarkovIncidenceRoot.literal_root
#print axioms D5.S3.Quantum.Recovery.Projection.ReversibleMarkovIncidenceRoot.directed_fails_full_gate
#print axioms D5.S3.Quantum.Recovery.Projection.ReversibleMarkovIncidenceRoot.literal_partition_full_probability_gate
#print axioms D5.S3.Quantum.Recovery.Projection.ReversibleMarkovIncidenceRoot.finite_root_lower
