/- GID: D5/S3/Quantum/Recovery/Projection/SharedPrivateSecularRisk
   generality: I
   mirror-B: D5/B/S3/Quantum/Recovery/Projection/SharedPrivateSecularRisk
   mirror-E: none(waiver:actual-heterogeneous-incidence-secular-risk)
   anchors: []
   utility: none
   digest: Exact secular optimal recovery for heterogeneous private singleton counts. -/
import D5.S3.Quantum.Recovery.Projection.DoublyStochasticDirectedRisk
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Actual finite shared/private incidence route optimum at processed dimension one. -/

open scoped BigOperators
namespace D5.S3.Quantum.Recovery.Projection.SharedPrivateSecularRisk
open IncidenceRecoveryCone
open IncidenceSupportHierarchy (supportedProb routeBudget)
open ReferenceRiskGrowth
open SymmetricRowRisk (bilinear)
noncomputable section
set_option autoImplicit false

variable {I J : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype J] [DecidableEq J]

/-- One shared unit row and an arbitrary family of private singleton unit
rows. The map owner specifies each private row's sole actual label. -/
def sharedPrivateIncidence (owner : J → I) : Option J → I → ℕ
  | none, _ => 1
  | some j, i => if i=owner j then 1 else 0

def privateCount (owner : J → I) (i : I) : ℕ :=
  (Finset.univ.filter fun j=>owner j=i).card

def secularCoeff (owner : J→I) (t : ℝ) (i : I) : ℝ :=
  (Fintype.card I:ℝ)*t+1-(privateCount owner i:ℝ)*(1-t)

/-- At a secular solution the shared route is the rank-one ratio
minus the constant risk, and each private row has own mass 1-t. -/
def secularRoute (owner : J→I) (t : ℝ) (w : I→ℝ) (i : I) : Option J→I→ℝ
  | none,l => w l/w i-t
  | some j,l => if i=owner j ∧ l=owner j then 1-t else 0

private theorem shared_support (owner : J→I) :
    referenceSupport (sharedPrivateIncidence owner) none=Finset.univ := by
  ext i
  simp [referenceSupport,sharedPrivateIncidence]

private theorem private_support (owner : J→I) (j : J) :
    referenceSupport (sharedPrivateIncidence owner) (some j)={owner j} := by
  ext i
  change i∈Finset.univ.filter (fun k : I=>0<sharedPrivateIncidence owner (some j) k) ↔
    i∈({owner j}:Finset I)
  rw [Finset.mem_filter,Finset.mem_singleton]
  simp only [Finset.mem_univ,true_and,sharedPrivateIncidence]
  by_cases h : i=owner j <;> simp [h]

private theorem full_supported (owner : J→I) (p : I→ℝ) (hp : prob p) :
    supportedProb (referenceSupport (sharedPrivateIncidence owner) none)
      (Fintype.card I) p :=
  ⟨hp,Finset.univ,by rw [shared_support],by simp,
    fun i hi=>False.elim (hi (Finset.mem_univ i))⟩

private theorem singleton_supported (owner : J→I) (j : J) :
    supportedProb (referenceSupport (sharedPrivateIncidence owner) (some j))
      (Fintype.card I) (fun i=>if i=owner j then 1 else 0) := by
  refine ⟨⟨?_,?_⟩,{owner j},?_,?_,?_⟩
  · intro i
    change 0 ≤ (if i=owner j then (1:ℝ) else 0)
    split <;> norm_num
  · simp
  · rw [private_support]
  · simpa only [Finset.card_singleton] using (Nat.succ_le_of_lt (Fintype.card_pos (α:=I)))
  · intro i hi
    have h : i≠owner j := fun h=>hi (Finset.mem_singleton.mpr h)
    simp [h]

private theorem singleton_mass (p : I→ℝ) (i : I)
    (hp : supportedProb ({i}:Finset I) (Fintype.card I) p) :
    p=fun j=>if j=i then 1 else 0 := by
  obtain ⟨hpi,hz⟩ := DoublyStochasticDirectedRisk.singleton_mass p i hp
  funext j
  by_cases hj : j=i <;> simp [hj,hpi,hz]

private theorem delta_score (B : I→I→ℝ) (i : I) :
    bilinear B (fun j=>if j=i then 1 else 0) (fun j=>if j=i then 1 else 0)=B i i := by
  unfold bilinear
  simp

private theorem shared_kernel (owner : J→I) (a : I→Option J→I→ℝ)
    (l i : I) :
    referenceKernel (sharedPrivateIncidence owner) 1 a none l i=a i none l := by
  by_cases h : i=l <;> simp [referenceKernel,referenceDenom,sharedPrivateIncidence,h]

private theorem own_private_kernel (owner : J→I) (a : I→Option J→I→ℝ) (j : J) :
    referenceKernel (sharedPrivateIncidence owner) 1 a (some j) (owner j) (owner j)=
      a (owner j) (some j) (owner j) := by
  simp [referenceKernel,referenceDenom,sharedPrivateIncidence]

/-- The actual private singleton tests consume the necessary source
mass, so every feasible decoder's remaining shared budget is bounded
using the literal incidence owner counts. -/
private theorem shared_budget_bound (owner : J→I) (u : ℝ)
    (a : I→Option J→I→ℝ)
    (ha : routeBudget (referenceSupport (sharedPrivateIncidence owner)) a)
    (H : referenceTests (sharedPrivateIncidence owner) 1 u a) (i : I) :
    (∑ l,a i none l)≤1-(privateCount owner i:ℝ)*(1-u) := by
  have hpr (j : J) : 1-u≤a (owner j) (some j) (owner j) := by
    let p : I→ℝ := fun i=>if i=owner j then 1 else 0
    have hp : supportedProb (referenceSupport (sharedPrivateIncidence owner) (some j))
        (Fintype.card I) p := singleton_supported owner j
    have h := H (some j) p p hp hp
    change (∑ l,Real.sqrt (p l*p l))^2≤u+
      bilinear (referenceKernel (sharedPrivateIncidence owner) 1 a (some j)) p p at h
    have he (l : I) : Real.sqrt (p l*p l)=p l := by rw [←sq,Real.sqrt_sq (hp.1.1 l)]
    simp_rw [he,hp.1.2,one_pow] at h
    rw [show bilinear (referenceKernel (sharedPrivateIncidence owner) 1 a (some j)) p p=
      a (owner j) (some j) (owner j) from
        (delta_score _ (owner j)).trans (own_private_kernel owner a j)] at h
    linarith only [h]
  have hrow (j : J) : (if owner j=i then 1-u else 0)≤∑ l,a i (some j) l := by
    by_cases h : owner j=i
    · rw [if_pos h,←h]
      exact (hpr j).trans
        (Finset.single_le_sum (fun l _=>ha.1 (owner j) (some j) l) (Finset.mem_univ (owner j)))
    · rw [if_neg h]
      exact Finset.sum_nonneg fun l _=>ha.1 i (some j) l
  have hh := Finset.sum_le_sum fun j (_ : j∈Finset.univ)=>hrow j
  have hcount : (∑ j : J,if owner j=i then 1-u else 0)=
      (privateCount owner i:ℝ)*(1-u) := by
    rw [←Finset.sum_filter]
    simp [privateCount,nsmul_eq_mul] <;> ring
  rw [hcount] at hh
  have hsum := ha.2.2 i
  rw [Fintype.sum_option] at hsum
  linarith only [hh,hsum]

private theorem shared_uniform_score (owner : J→I) (a : I→Option J→I→ℝ) (p : I→ℝ) :
    (Fintype.card I:ℝ)*bilinear (referenceKernel (sharedPrivateIncidence owner) 1 a none)
      p (fun _=>1/(Fintype.card I:ℝ))=
      ∑ i,(∑ l,a i none l)*p i := by
  have hm : (Fintype.card I:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  unfold bilinear
  have h (l : I) : (∑ i,referenceKernel (sharedPrivateIncidence owner) 1 a none l i*p i*
      (1/(Fintype.card I:ℝ)))=(∑ i,a i none l*p i)*(1/(Fintype.card I:ℝ)) := by
    simp_rw [shared_kernel]
    rw [Finset.sum_mul]
  simp_rw [h]
  rw [←Finset.sum_mul]
  have he : (∑ l,∑ i,a i none l*p i)=∑ i,(∑ l,a i none l)*p i := by
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_mul]
  rw [he]
  field_simp [hm] <;> ring

/-- The exact secular lower certificate applies to every actual
compatible decoder, with no symmetry restriction. Uniform q and a
weight-square p attain the weighted column constraint. -/
theorem actual_secular_all_routes_lower (owner : J→I) (t : ℝ) (w : I→ℝ)
    (hw : ∀ i,0<w i) (hws : ∑ i,w i=1)
    (hC : ∀ i,secularCoeff owner t i*w i=1)
    (u : ℝ) (a : I→Option J→I→ℝ)
    (ha : routeBudget (referenceSupport (sharedPrivateIncidence owner)) a)
    (H : referenceTests (sharedPrivateIncidence owner) 1 u a) :
    t≤u := by
  let m : ℝ := Fintype.card I
  let L : ℝ := ∑ i,(w i)^2
  let p : I→ℝ := fun i=>(w i)^2/L
  let q : I→ℝ := fun _=>1/m
  have hm : 0<m := by change 0<(Fintype.card I:ℝ); exact_mod_cast (Fintype.card_pos (α:=I))
  have hL : 0<L := by
    unfold L
    exact Finset.sum_pos (fun i _=>sq_pos_of_pos (hw i)) Finset.univ_nonempty
  have hp : prob p := by
    refine ⟨?_,?_⟩
    · intro i; exact div_nonneg (sq_nonneg _) hL.le
    · dsimp [p]; rw [←Finset.sum_div]; exact div_self hL.ne'
  have hq : prob q := by
    refine ⟨?_,?_⟩
    · intro i; dsimp [q]; positivity
    · dsimp [q]; rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      change m*(1/m)=1
      field_simp [hm.ne']
  have hp0 (i : I) : 0<p i := div_pos (sq_pos_of_pos (hw i)) hL
  have hroot (i : I) : Real.sqrt (p i*q i)=w i/Real.sqrt (L*m) := by
    have he : p i*q i=(w i)^2/(L*m) := by dsimp [p,q]; field_simp [hm.ne',hL.ne'] <;> ring
    rw [he,Real.sqrt_div (sq_nonneg _),Real.sqrt_sq (hw i).le]
  have hF : (∑ i,Real.sqrt (p i*q i))^2=1/(L*m) := by
    simp_rw [hroot]
    rw [←Finset.sum_div,hws,div_pow,Real.sq_sqrt (mul_nonneg hL.le hm.le),one_pow]
  have hweighted : (∑ i,secularCoeff owner t i*p i)=1/L := by
    have he (i : I) : secularCoeff owner t i*p i=w i/L := by
      dsimp [p]
      rw [pow_two,←mul_div_assoc,←mul_assoc,hC,one_mul]
    simp_rw [he,←Finset.sum_div,hws]
  have htest := H none p q (full_supported owner p hp) (full_supported owner q hq)
  change (∑ i,Real.sqrt (p i*q i))^2≤u+
    bilinear (referenceKernel (sharedPrivateIncidence owner) 1 a none) p q at htest
  rw [hF] at htest
  have hscore := shared_uniform_score owner a p
  change m*bilinear (referenceKernel (sharedPrivateIncidence owner) 1 a none) p q=
    ∑ i,(∑ l,a i none l)*p i at hscore
  have hb : (∑ i,(∑ l,a i none l)*p i)≤
      ∑ i,(1-(privateCount owner i:ℝ)*(1-u))*p i :=
    Finset.sum_le_sum fun i _=>mul_le_mul_of_nonneg_right
      (shared_budget_bound owner u a ha H i) (hp.1 i)
  have hsum : (∑ i,secularCoeff owner u i*p i)=
      m*u+∑ i,(1-(privateCount owner i:ℝ)*(1-u))*p i := by
    have he (i : I) : secularCoeff owner u i*p i=
        m*u*p i+(1-(privateCount owner i:ℝ)*(1-u))*p i := by
      unfold secularCoeff
      change (m*u+1-(privateCount owner i:ℝ)*(1-u))*p i=_
      ring
    simp_rw [he,Finset.sum_add_distrib,←Finset.mul_sum,hp.2,mul_one]
  have hmtest := mul_le_mul_of_nonneg_left htest hm.le
  have hmF : m*(1/(L*m))=1/L := by field_simp [hL.ne',hm.ne']
  rw [hmF,mul_add,hscore] at hmtest
  have hlow : 1/L≤∑ i,secularCoeff owner u i*p i := by rw [hsum]; linarith only [hmtest,hb]
  by_contra! ht
  have hlt (i : I) : secularCoeff owner u i<secularCoeff owner t i := by
    unfold secularCoeff
    change m*u+1-(privateCount owner i:ℝ)*(1-u)<
      m*t+1-(privateCount owner i:ℝ)*(1-t)
    nlinarith only [mul_pos hm (sub_pos.mpr ht),
      mul_nonneg (show 0≤(privateCount owner i:ℝ) by positivity) (sub_pos.mpr ht).le]
  obtain ⟨i0⟩ := ‹Nonempty I›
  have hh : (∑ i,secularCoeff owner u i*p i)<∑ i,secularCoeff owner t i*p i :=
    Finset.sum_lt_sum (fun i _=>(mul_lt_mul_of_pos_right (hlt i) (hp0 i)).le)
      ⟨i0,Finset.mem_univ i0,mul_lt_mul_of_pos_right (hlt i0) (hp0 i0)⟩
  rw [hweighted] at hh
  exact (not_lt_of_ge hlow) hh

private theorem rankone_row_gate (t : ℝ) (w : I→ℝ) (hw : ∀ i,0<w i)
    (p q : I→ℝ) (hp : prob p) (hq : prob q) :
    rowProbability t (fun l i=>w l/w i-t) p q := by
  have H := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i=>Real.sqrt (p i/w i)) (fun i=>Real.sqrt (q i*w i))
  have he (i : I) : Real.sqrt (p i/w i)*Real.sqrt (q i*w i)=Real.sqrt (p i*q i) := by
    rw [←Real.sqrt_mul (div_nonneg (hp.1 i) (hw i).le)]
    congr 1
    field_simp [(hw i).ne'] <;> ring
  simp_rw [he,Real.sq_sqrt (div_nonneg (hp.1 _) (hw _).le),
    Real.sq_sqrt (mul_nonneg (hq.1 _) (hw _).le)] at H
  have hs : t+bilinear (fun l i=>w l/w i-t) p q=
      (∑ i,p i/w i)*(∑ l,q l*w l) := by
    unfold bilinear
    have h (l i : I) : (w l/w i-t)*p i*q l=
      (p i/w i)*(q l*w l)-t*p i*q l := by ring
    simp_rw [h,Finset.sum_sub_distrib,←Finset.sum_mul,←Finset.mul_sum,hp.2,hq.2,mul_one]
    ring
  change (∑ i,Real.sqrt (p i*q i))^2≤t+bilinear (fun l i=>w l/w i-t) p q
  rwa [hs]

/-- Actual compatible rank-one shared route with singleton private
allocations. Secular weights and the positive ratio condition are
sufficient for the full arbitrary-CPTP scalar route cone. -/
private theorem secular_route_attains (owner : J→I) (t : ℝ) (w : I→ℝ)
    (ht : t≤1) (hw : ∀ i,0<w i) (hws : ∑ i,w i=1)
    (hC : ∀ i,secularCoeff owner t i*w i=1)
    (hRatio : ∀ l i,t≤w l/w i) :
    routeBudget (referenceSupport (sharedPrivateIncidence owner)) (secularRoute owner t w) ∧
      referenceTests (sharedPrivateIncidence owner) 1 t (secularRoute owner t w) := by
  let a := secularRoute owner t w
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro i j l
    cases j with
    | none => exact sub_nonneg.mpr (hRatio l i)
    | some j =>
      change 0≤(if i=owner j ∧ l=owner j then 1-t else 0)
      split <;> linarith
  · intro i j l h
    cases j with
    | none => rw [shared_support] at h; simp at h
    | some j =>
      rw [private_support] at h
      by_cases he : i=owner j ∧ l=owner j
      · exact False.elim (by simpa [he.1,he.2] using h)
      · simp [secularRoute,he]
  · intro i
    rw [Fintype.sum_option]
    have hshared : (∑ l,a i none l)=
        1/w i-(Fintype.card I:ℝ)*t := by
      change (∑ l,(w l/w i-t))=_
      simp_rw [Finset.sum_sub_distrib,←Finset.sum_div,hws,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    have hpr (j : J) : (∑ l,a i (some j) l)=if owner j=i then 1-t else 0 := by
      by_cases h : owner j=i
      · simp [a,secularRoute,h]
      · have he : i≠owner j := Ne.symm h
        simp [a,secularRoute,h,he]
    rw [show (∑ l,secularRoute owner t w i none l)=(∑ l,a i none l) from rfl,hshared]
    change 1/w i-(Fintype.card I:ℝ)*t+(∑ j,∑ l,a i (some j) l)=1
    simp_rw [hpr]
    rw [←Finset.sum_filter]
    simp only [Finset.sum_const,nsmul_eq_mul]
    have h := (div_eq_iff (hw i).ne').2 (Eq.symm (hC i))
    change 1/w i=secularCoeff owner t i at h
    rw [h]
    unfold secularCoeff privateCount
    ring
  · intro j p q hp hq
    cases j with
    | none =>
      have he : referenceKernel (sharedPrivateIncidence owner) 1 a none=
          fun l i=>w l/w i-t := by
        funext l i
        exact shared_kernel owner a l i
      change rowProbability t (referenceKernel (sharedPrivateIncidence owner) 1 a none) p q
      rw [he]
      exact rankone_row_gate t w hw p q hp.1 hq.1
    | some j =>
      rw [private_support] at hp hq
      have he := singleton_mass p (owner j) hp
      have hf := singleton_mass q (owner j) hq
      change rowProbability t (referenceKernel (sharedPrivateIncidence owner) 1 a (some j)) p q
      rw [he,hf]
      change (∑ i,Real.sqrt ((if i=owner j then 1 else 0)*(if i=owner j then 1 else 0)))^2≤
        t+bilinear (referenceKernel (sharedPrivateIncidence owner) 1 a (some j))
          (fun i=>if i=owner j then 1 else 0) (fun i=>if i=owner j then 1 else 0)
      rw [delta_score,own_private_kernel]
      change _≤t+a (owner j) (some j) (owner j)
      have hroot (i : I) :
          Real.sqrt ((if i=owner j then (1:ℝ) else 0)*(if i=owner j then 1 else 0))=
            if i=owner j then 1 else 0 := by
        by_cases h : i=owner j <;> simp [h]
      simp_rw [hroot]
      simp [a,secularRoute]

/-- Full exact optimum on the actual heterogeneous integer incidence.
The written secular root existence theorem supplies the hypotheses
for arbitrary finite degree spread at most the shared label count. -/
theorem actual_shared_private_secular_optimum (owner : J→I) (t : ℝ) (w : I→ℝ)
    (ht : t≤1) (hw : ∀ i,0<w i) (hws : ∑ i,w i=1)
    (hC : ∀ i,secularCoeff owner t i*w i=1)
    (hRatio : ∀ l i,t≤w l/w i) :
    (routeBudget (referenceSupport (sharedPrivateIncidence owner)) (secularRoute owner t w) ∧
      referenceTests (sharedPrivateIncidence owner) 1 t (secularRoute owner t w)) ∧
    ∀ u a,routeBudget (referenceSupport (sharedPrivateIncidence owner)) a →
      referenceTests (sharedPrivateIncidence owner) 1 u a → t≤u :=
  ⟨secular_route_attains owner t w ht hw hws hC hRatio,
    fun u a ha H=>actual_secular_all_routes_lower owner t w hw hws hC u a ha H⟩

#print axioms actual_secular_all_routes_lower
#print axioms actual_shared_private_secular_optimum
end
end D5.S3.Quantum.Recovery.Projection.SharedPrivateSecularRisk
