/- GID: D5/S3/Quantum/Recovery/Projection/DoublyStochasticDirectedRisk
   generality: I
   mirror-B: D5/B/S3/Quantum/Recovery/Projection/DoublyStochasticDirectedRisk
   mirror-E: none(waiver:actual-asymmetric-incidence-fixed-route)
   anchors: []
   utility: none
   digest: Exact fixed quantum recovery risk of arbitrary doubly stochastic directed shared routes. -/
import D5.S3.Quantum.Recovery.Projection.ReferenceRiskGrowth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace D5.S3.Quantum.Recovery.Projection.DoublyStochasticDirectedRisk
open IncidenceRecoveryCone
open IncidenceSupportHierarchy (supportedProb routeBudget)
open ReferenceRiskGrowth
open SymmetricRowRisk (bilinear)
noncomputable section
set_option autoImplicit false

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

/-- The prescribed shared row uses one-quarter own plus one-quarter
of the arbitrary doubly stochastic destination kernel. -/
def directedKernel (S : I → I → ℝ) (l i : I) : ℝ :=
  ((if l=i then 1 else 0)+S l i)/4

def directedThreshold (I : Type*) [Fintype I] : ℝ :=
  1-1/(2*(Fintype.card I:ℝ))

private theorem contraction (S : I → I → ℝ)
    (hS : ∀ i j,0≤S i j) (hr : ∀ i,∑ j,S i j=1)
    (hc : ∀ j,∑ i,S i j=1) (y : I→ℝ) :
    (∑ i,(∑ j,S i j*y j)^2)≤∑ j,(y j)^2 := by
  have hJ (i : I) : (∑ j,S i j*y j)^2≤∑ j,S i j*(y j)^2 := by
    have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun j=>Real.sqrt (S i j)) (fun j=>Real.sqrt (S i j)*y j)
    have he (j : I) : Real.sqrt (S i j)*(Real.sqrt (S i j)*y j)=S i j*y j := by
      rw [←mul_assoc,←sq,Real.sq_sqrt (hS i j)]
    simp_rw [he,Real.sq_sqrt (hS i _),mul_pow,Real.sq_sqrt (hS i _),hr i,one_mul] at hh
    exact hh
  calc
    _ ≤ ∑ i,∑ j,S i j*(y j)^2 := Finset.sum_le_sum fun i _=>hJ i
    _ = ∑ j,∑ i,S i j*(y j)^2 := Finset.sum_comm
    _ = _ := by simp_rw [←Finset.sum_mul,hc,one_mul]

private theorem uniform_prob : prob (fun (_ : I)=>1/(Fintype.card I:ℝ)) := by
  have hI : (Fintype.card I:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  refine ⟨by intro i; positivity,?_⟩
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  field_simp [hI]

private theorem prob_le_one (p : I→ℝ) (hp : prob p) (i : I) : p i≤1 := by
  rw [←hp.2]
  exact Finset.single_le_sum (fun j _=>hp.1 j) (Finset.mem_univ i)

private theorem shared_mass (S : I→I→ℝ) (p : I→ℝ) (i : I) :
    (∑ j,directedKernel S i j*p j)=(p i+∑ j,S i j*p j)/4 := by
  calc
    _ = (∑ j,((if i=j then p j else 0)+S i j*p j))/4 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : i=j <;> simp [directedKernel,h] <;> ring
    _ = _ := by
      rw [Finset.sum_add_distrib]
      simp [eq_comm]

private theorem exact_denom (S : I→I→ℝ) (hr : ∀ i,∑ j,S i j=1) (p : I→ℝ) :
    let u : ℝ := 1/(Fintype.card I:ℝ)
    let y := fun i=>p i-u
    let s := fun i=>y i+∑ j,S i j*y j
    ∀ i, directedThreshold I+(∑ j,directedKernel S i j*p j)=1+s i/4 := by
  dsimp
  intro i
  rw [shared_mass]
  have h : (∑ j,S i j*(p j-1/(Fintype.card I:ℝ)))=
      (∑ j,S i j*p j)-1/(Fintype.card I:ℝ) := by
    simp_rw [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,hr,one_mul]
  rw [h]
  unfold directedThreshold
  have hI : (Fintype.card I:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp [hI] <;> ring

private theorem score_denom (B : I→I→ℝ) (p q : I→ℝ) (hq : prob q) (t : ℝ) :
    (∑ i,q i*(t+∑ j,B i j*p j))=t+bilinear B p q := by
  simp_rw [mul_add,Finset.sum_add_distrib,←Finset.sum_mul, hq.2,one_mul,Finset.mul_sum]
  unfold bilinear
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Weighted Cauchy converts the exact finite reciprocal residual
into the actual rowProbability inequality for arbitrary p,q. -/
private theorem reciprocal_row (B : I→I→ℝ) (p q : I→ℝ) (hq : prob q)
    (hp : prob p) (t : ℝ)
    (ha : ∀ i,0<t+∑ j,B i j*p j)
    (h : ∑ i,p i/(t+∑ j,B i j*p j)≤1) :
    rowProbability t B p q := by
  let a := fun i=>t+∑ j,B i j*p j
  have hA (i : I) : 0<a i := ha i
  have hnon (i : I) : 0≤q i*a i := mul_nonneg (hq.1 i) (hA i).le
  have H := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i=>Real.sqrt (p i/a i)) (fun i=>Real.sqrt (q i*a i))
  have he (i : I) : Real.sqrt (p i/a i)*Real.sqrt (q i*a i)=Real.sqrt (p i*q i) := by
    rw [←Real.sqrt_mul (div_nonneg (hp.1 i) (hA i).le)]
    congr 1
    field_simp [(hA i).ne'] <;> ring
  simp_rw [he,Real.sq_sqrt (div_nonneg (hp.1 _) (hA _).le),Real.sq_sqrt (hnon _)] at H
  have hsum0 : 0≤∑ i,q i*a i := Finset.sum_nonneg fun i _=>hnon i
  have h' := mul_le_mul_of_nonneg_right h hsum0
  change (∑ i,p i/a i)*(∑ i,q i*a i)≤1*(∑ i,q i*a i) at h'
  have hsum : (∑ i,q i*a i)=t+bilinear B p q := score_denom B p q hq t
  change (∑ i,Real.sqrt (p i*q i))^2≤t+bilinear B p q
  rw [←hsum]
  exact H.trans (by simpa using h')

private theorem reciprocal_bound (S : I→I→ℝ)
    (hS : ∀ i j,0≤S i j) (hr : ∀ i,∑ j,S i j=1)
    (hc : ∀ j,∑ i,S i j=1) (p : I→ℝ) (hp : prob p) :
    (∀ i,0<directedThreshold I+∑ j,directedKernel S i j*p j) ∧
    (∑ i,p i/(directedThreshold I+∑ j,directedKernel S i j*p j))≤1 := by
  let u : ℝ := 1/(Fintype.card I:ℝ)
  let y := fun i=>p i-u
  let w := fun i=>∑ j,S i j*y j
  let s := fun i=>y i+w i
  let a := fun i=>directedThreshold I+∑ j,directedKernel S i j*p j
  have hu : prob (fun (_ : I)=>u) := uniform_prob
  have hu1 : u≤1 := prob_le_one _ hu (Classical.choice ‹Nonempty I›)
  have hu0 : 0≤u := by positivity
  have hy : ∑ i,y i=0 := by simp [y,Finset.sum_sub_distrib,hp.2,hu.2]
  have hw : ∑ i,w i=0 := by
    dsimp [w]
    rw [Finset.sum_comm]
    simp_rw [←Finset.sum_mul,hc,one_mul,hy]
  have hs : ∑ i,s i=0 := by simp [s,Finset.sum_add_distrib,hy,hw]
  have hnorm : (∑ i,w i^2)≤∑ i,y i^2 := contraction S hS hr hc y
  have hidentity : 2*(∑ i,y i*s i)-(∑ i,s i^2)=
      (∑ i,y i^2)-(∑ i,w i^2) := by
    rw [Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [s]
    ring
  have hps : (∑ i,p i*s i)=∑ i,y i*s i := by
    have he (i : I) : p i*s i=y i*s i+u*s i := by dsimp [y]; ring
    simp_rw [he,Finset.sum_add_distrib,←Finset.mul_sum,hs,mul_zero,add_zero]
  have henergy : (∑ i,s i^2)≤2*(∑ i,p i*s i) := by
    rw [hps]
    linarith only [hidentity,hnorm]
  have ha (i : I) : a i=1+s i/4 := exact_denom S hr p i
  have hlo (i : I) : 1/2≤a i := by
    have hk : 0≤∑ j,directedKernel S i j*p j := by
      apply Finset.sum_nonneg
      intro j _
      apply mul_nonneg _ (hp.1 j)
      unfold directedKernel
      split <;> linarith only [hS i j]
    have ht : 1/2≤directedThreshold I := by
      unfold directedThreshold
      have he : 1/(2*(Fintype.card I:ℝ))=u/2 := by
        have hI : (Fintype.card I:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
        dsimp [u]
        field_simp [hI] <;> ring
      rw [he]
      linarith only [hu1]
    exact le_trans ht (le_add_of_nonneg_right hk)
  have hapos (i : I) : 0<a i := lt_of_lt_of_le (by norm_num) (hlo i)
  have hterm (i : I) : p i/a i=p i-p i*s i/4+(p i*s i^2/a i)/16 := by
    field_simp [(hapos i).ne'] <;> (try rw [ha i]) <;> ring
  have hbound (i : I) : p i*s i^2/a i ≤ 2*s i^2 := by
    apply (div_le_iff₀ (hapos i)).2
    have h := mul_le_mul_of_nonneg_right (prob_le_one p hp i) (sq_nonneg (s i))
    have h' := mul_le_mul_of_nonneg_right (hlo i) (sq_nonneg (s i))
    nlinarith only [h,h']
  have hb := Finset.sum_le_sum fun i (_ : i∈Finset.univ)=>hbound i
  rw [←Finset.mul_sum] at hb
  have he : (∑ i,p i/a i)=1-(∑ i,p i*s i)/4+(∑ i,p i*s i^2/a i)/16 := by
    simp_rw [hterm,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_div,hp.2]
  refine ⟨hapos,?_⟩
  change (∑ i,p i/a i)≤1
  linarith only [he,hb,henergy]

/-- Exact protected rowProbability threshold for a genuinely directed
shared row, arbitrary finite label count, not restricted to two labels
or symmetric kernels. Uniform p=q attains the lower certificate. -/
theorem actual_directed_shared_threshold (S : I→I→ℝ)
    (hS : ∀ i j,0≤S i j) (hr : ∀ i,∑ j,S i j=1)
    (hc : ∀ j,∑ i,S i j=1) (t : ℝ) :
    (∀ p q,prob p → prob q → rowProbability t (directedKernel S) p q) ↔
    directedThreshold I≤t := by
  let u : I→ℝ := fun _=>1/(Fintype.card I:ℝ)
  have hu : prob u := uniform_prob
  have hU (i : I) : directedThreshold I+∑ j,directedKernel S i j*u j=1 := by
    rw [exact_denom S hr u]
    simp [u]
  have hscore := score_denom (directedKernel S) u u hu (directedThreshold I)
  simp_rw [hU,mul_one,hu.2] at hscore
  constructor
  · intro H
    have hh := H u u hu hu
    change (∑ i,Real.sqrt (u i*u i))^2≤t+bilinear (directedKernel S) u u at hh
    have hs (i : I) : Real.sqrt (u i*u i)=u i := by rw [←sq,Real.sqrt_sq (hu.1 i)]
    simp_rw [hs,hu.2,one_pow] at hh
    linarith only [hh,hscore]
  · intro ht p q hp hq
    obtain ⟨ha,hb⟩ := reciprocal_bound S hS hr hc p hp
    have h := reciprocal_row (directedKernel S) p q hq hp (directedThreshold I) ha hb
    change (∑ i,Real.sqrt (p i*q i))^2≤directedThreshold I+bilinear (directedKernel S) p q at h
    change (∑ i,Real.sqrt (p i*q i))^2≤t+bilinear (directedKernel S) p q
    linarith only [h,ht]

/-- Actual incidence: one shared row and one private own singleton per
label. Both multiplicity and processed reference dimension are one. -/
def directedIncidence : Option I→I→ℕ
  | none,_ => 1
  | some j,i => if i=j then 1 else 0

def directedRoute (S : I→I→ℝ) (i : I) : Option I→I→ℝ
  | none,l => directedKernel S l i
  | some j,l => if i=j ∧ l=j then 1/2 else 0

private theorem incidence_support (j : Option I) :
    referenceSupport (directedIncidence : Option I→I→ℕ) j=
      match j with | none=>Finset.univ | some i=>{i} := by
  cases j with
  | none => ext i; simp [referenceSupport,directedIncidence]
  | some j =>
    ext i
    change i ∈ Finset.univ.filter (fun k : I=>0<directedIncidence (some j) k) ↔
      i∈({j}:Finset I)
    rw [Finset.mem_filter,Finset.mem_singleton]
    simp only [Finset.mem_univ,true_and,directedIncidence]
    by_cases h : i=j <;> simp [h]

private theorem singleton_mass (p : I→ℝ) (i : I)
    (hp : supportedProb ({i}:Finset I) (Fintype.card I) p) :
    p i=1 ∧ ∀ j,j≠i→p j=0 := by
  obtain ⟨h,U,hU,_,hzero⟩ := hp
  have hz (j : I) (hj : j≠i) : p j=0 := hzero j (fun h=>hj (Finset.mem_singleton.mp (hU h)))
  refine ⟨?_,hz⟩
  have he : (∑ j,p j)=p i := by
    apply Finset.sum_eq_single i
    · intro j _ hj; exact hz j hj
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  exact he.symm.trans h.2

/-- The explicit actual compatible route has unit source budgets,
and its full physical probability cone (shared and private rows)
has precisely the stated threshold. -/
theorem actual_directed_incidence_risk (S : I→I→ℝ)
    (hS : ∀ i j,0≤S i j) (hr : ∀ i,∑ j,S i j=1)
    (hc : ∀ j,∑ i,S i j=1) (t : ℝ) :
    routeBudget (referenceSupport (directedIncidence : Option I→I→ℕ)) (directedRoute S) ∧
      (referenceTests directedIncidence 1 t (directedRoute S) ↔ directedThreshold I≤t) := by
  have hcard : (Fintype.card I:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  have hkernel (l i : I) :
      referenceKernel directedIncidence 1 (directedRoute S) none l i=directedKernel S l i := by
    by_cases h : i=l <;> simp [referenceKernel,referenceDenom,directedIncidence,directedRoute,h]
  have hK : referenceKernel directedIncidence 1 (directedRoute S) none=directedKernel S :=
    funext fun l=>funext fun i=>hkernel l i
  have hprivate (i j l : I) :
      referenceKernel directedIncidence 1 (directedRoute S) (some j) l i=
        (if i=j ∧ l=j then 1/2 else 0) := by
    by_cases h : i=j <;> by_cases h' : l=j <;> by_cases e : i=l <;>
      simp [referenceKernel,referenceDenom,directedIncidence,directedRoute,h,h',e]
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro i j l
    cases j with
    | none =>
      simp only [directedRoute,directedKernel]
      split <;> linarith only [hS l i]
    | some j =>
      change 0≤(if i=j ∧ l=j then (1/2:ℝ) else 0)
      split <;> norm_num
  · intro i j l h
    rw [incidence_support] at h
    cases j with
    | none => simp at h
    | some j =>
      by_cases e : i=j ∧ l=j
      · exact False.elim (by simpa [e.1,e.2] using h)
      · simp [directedRoute,e]
  · intro i
    rw [Fintype.sum_option]
    have h : (∑ l,directedRoute S i none l)=1/2 := by
      simp only [directedRoute,directedKernel,←Finset.sum_div,Finset.sum_add_distrib,hc]
      simp <;> norm_num
    have hv (j : I) : (∑ l,directedRoute S i (some j) l)=if i=j then 1/2 else 0 := by
      by_cases e : i=j <;> simp [directedRoute,e]
    rw [h]
    simp_rw [hv]
    simp <;> norm_num
  · constructor
    · intro H
      apply (actual_directed_shared_threshold S hS hr hc t).1
      intro p q hp hq
      have hs (r : I→ℝ) (hh : prob r) :
          supportedProb (referenceSupport (directedIncidence : Option I→I→ℕ) none)
            (Fintype.card I) r :=
        ⟨hh,Finset.univ,by rw [incidence_support],by simp,
          fun i hi=>False.elim (hi (Finset.mem_univ i))⟩
      have hh := H none p q (hs p hp) (hs q hq)
      change rowProbability t (referenceKernel directedIncidence 1 (directedRoute S) none) p q at hh
      rw [hK] at hh
      exact hh
    · intro ht j p q hp hq
      cases j with
      | none =>
        change rowProbability t (referenceKernel directedIncidence 1 (directedRoute S) none) p q
        rw [hK]
        exact (actual_directed_shared_threshold S hS hr hc t).2 ht p q hp.1 hq.1
      | some i =>
        rw [incidence_support] at hp hq
        obtain ⟨hp1,hp0⟩ := singleton_mass p i hp
        obtain ⟨hq1,hq0⟩ := singleton_mass q i hq
        have he (j : I) : p j=if j=i then 1 else 0 := by by_cases h : j=i <;> simp [h,hp1,hp0]
        have hf (j : I) : q j=if j=i then 1 else 0 := by by_cases h : j=i <;> simp [h,hq1,hq0]
        have hroot (j : I) : Real.sqrt (p j*q j)=if j=i then 1 else 0 := by
          by_cases h : j=i <;> simp [he,hf,h]
        have hscore : bilinear (referenceKernel directedIncidence 1 (directedRoute S) (some i)) p q=1/2 := by
          unfold bilinear
          simp_rw [hprivate,he,hf]
          simp
        have ht' : 1/2≤t := by
          have hu := prob_le_one (fun (_ : I)=>1/(Fintype.card I:ℝ))
            (uniform_prob (I:=I)) i
          unfold directedThreshold at ht
          have hd : 1/(2*(Fintype.card I:ℝ))=(1/(Fintype.card I:ℝ))/2 := by
            field_simp [hcard] <;> ring
          rw [hd] at ht
          linarith only [hu,ht]
        change (∑ j,Real.sqrt (p j*q j))^2≤t+
          bilinear (referenceKernel directedIncidence 1 (directedRoute S) (some i)) p q
        rw [hscore]
        simp_rw [hroot]
        simp
        <;> linarith only [ht']

/-- The single pair-geometric relaxation loses directed cycle
information. Every nonsymmetric doubly stochastic kernel supplies
an actual feasible physical route at the sharp threshold for which
that symmetric copositive relaxation rejects the uniform test. -/
theorem actual_directed_geometric_relaxation_failure (S : I→I→ℝ)
    (hS : ∀ i j,0≤S i j) (hr : ∀ i,∑ j,S i j=1)
    (hc : ∀ j,∑ i,S i j=1) (hne : ∃ i j,S i j≠S j i) :
    referenceTests directedIncidence 1 (directedThreshold I) (directedRoute S) ∧
      ¬ (∀ p : I→ℝ,prob p→
        1≤∑ i,∑ j,Real.sqrt ((directedThreshold I+directedKernel S i j)*
          (directedThreshold I+directedKernel S j i))*p i*p j) := by
  refine ⟨(actual_directed_incidence_risk S hS hr hc _).2.mpr le_rfl,?_⟩
  let A : I→I→ℝ := fun i j=>directedThreshold I+directedKernel S i j
  let C : I→I→ℝ := fun i j=>Real.sqrt (A i j*A j i)
  let m : ℝ := Fintype.card I
  have hm : 0<m := by
    change 0<(Fintype.card I:ℝ)
    exact_mod_cast (Fintype.card_pos (α:=I))
  have hT : 1/2≤directedThreshold I := by
    have h := prob_le_one (fun (_ : I)=>1/(Fintype.card I:ℝ))
      (uniform_prob (I:=I)) (Classical.choice ‹Nonempty I›)
    unfold directedThreshold
    have he : 1/(2*(Fintype.card I:ℝ))=(1/(Fintype.card I:ℝ))/2 := by
      field_simp [hm.ne'] <;> ring
    rw [he]
    linarith only [h]
  have hA (i j : I) : 0≤A i j := by
    have hk : 0≤directedKernel S i j := by
      unfold directedKernel
      split <;> linarith only [hS i j]
    dsimp [A]
    linarith only [hT,hk]
  have hle (i j : I) : C i j≤(A i j+A j i)/2 := by
    have hs : (C i j)^2=A i j*A j i := Real.sq_sqrt (mul_nonneg (hA i j) (hA j i))
    have hn : 0≤C i j := Real.sqrt_nonneg _
    by_contra! hh
    have hprod := mul_pos (sub_pos.mpr hh)
      (show 0<C i j+(A i j+A j i)/2 by linarith only [hh,hn,hA i j,hA j i])
    nlinarith only [hs,hprod,sq_nonneg (A i j-A j i)]
  obtain ⟨i,j,hij⟩ := hne
  have hdiff : A i j≠A j i := by
    intro h
    apply hij
    by_cases e : i=j
    · simp [e]
    · have e' : j≠i := Ne.symm e
      simp [A,directedKernel,e,e'] at h
      linarith only [h]
  have hlt : C i j<(A i j+A j i)/2 := by
    have hs : (C i j)^2=A i j*A j i := Real.sq_sqrt (mul_nonneg (hA i j) (hA j i))
    have hn : 0≤C i j := Real.sqrt_nonneg _
    have hp : 0<(A i j-A j i)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hdiff)
    by_contra! hh
    have he : C i j=(A i j+A j i)/2 := le_antisymm (hle i j) hh
    rw [he] at hs
    nlinarith only [hs,hp]
  have hrow (k : I) : (∑ l,C k l)≤∑ l,(A k l+A l k)/2 :=
    Finset.sum_le_sum fun l _=>hle k l
  have hrowlt : (∑ l,C i l)<∑ l,(A i l+A l i)/2 :=
    Finset.sum_lt_sum (fun l _=>hle i l) ⟨j,Finset.mem_univ j,hlt⟩
  have htotal : (∑ k,∑ l,C k l)<∑ k,∑ l,(A k l+A l k)/2 :=
    Finset.sum_lt_sum (fun k _=>hrow k) ⟨i,Finset.mem_univ i,hrowlt⟩
  have hav : (∑ k,∑ l,(A k l+A l k)/2)=∑ k,∑ l,A k l := by
    simp_rw [←Finset.sum_div,Finset.sum_add_distrib]
    have he : (∑ k,∑ l,A l k)=∑ k,∑ l,A k l := Finset.sum_comm
    rw [he]
    ring
  have hsumA (k : I) : ∑ l,A k l=m := by
    have hB : ∑ l,directedKernel S k l=1/2 := by
      simp only [directedKernel,←Finset.sum_div,Finset.sum_add_distrib,hr]
      simp <;> norm_num
    simp_rw [A,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hB]
    change m*directedThreshold I+1/2=m
    unfold directedThreshold
    change m*(1-1/(2*m))+1/2=m
    field_simp [hm.ne'] <;> ring
  have hsum : (∑ k,∑ l,A k l) = m^2 := by simp [hsumA,nsmul_eq_mul,m,sq]
  rw [hav,hsum] at htotal
  intro H
  let u : I→ℝ := fun _=>1/m
  have hu : prob u := uniform_prob
  have hh := H u hu
  change 1≤∑ k,∑ l,C k l*u k*u l at hh
  have hu' : (∑ k,∑ l,C k l*u k*u l)=(∑ k,∑ l,C k l)/m^2 := by
    dsimp [u]
    simp_rw [←Finset.sum_mul]
    field_simp [hm.ne'] <;> ring
  rw [hu'] at hh
  have hbad := (le_div_iff₀ (sq_pos_of_pos hm)).1 hh
  linarith only [htotal,hbad]

#print axioms actual_directed_geometric_relaxation_failure
#print axioms actual_directed_shared_threshold
#print axioms actual_directed_incidence_risk
end
end D5.S3.Quantum.Recovery.Projection.DoublyStochasticDirectedRisk
