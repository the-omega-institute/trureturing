/- GID: D5/S3/Combinatorics/FacialRandomEmbeddings/PhysicalChargeMoveConnectivity
   generality: I
   mirror-B: D5/B/S3/Combinatorics/FacialRandomEmbeddings/PhysicalChargeMoveConnectivity
   mirror-E: none(waiver:actual-fixed-excess-charge-move-graph)
   anchors: []
   utility: none
   digest: Literal two-site charge moves preserve five-count components; three-site moves connect every actual feasible histogram. -/
import D5.S3.Combinatorics.FacialRandomEmbeddings.ReversePhysicalMarkShift
import Mathlib.Logic.Relation
import Mathlib.Data.Fin.VecNotation

open scoped BigOperators
namespace D5.S3.Combinatorics.FacialRandomEmbeddings.PhysicalChargeMoveConnectivity
open PhysicalMarkCountShift ReversePhysicalMarkShift
open Relation
noncomputable section
set_option autoImplicit false

abbrev Profile (n δ : ℕ) := {p : ℕ×ℕ // p∈reverseHist n δ}

/-- The four literal excess values in category order. -/
def charge : Fin 4 → ℕ := ![0,1,2,5]

def categoryCount {n δ : ℕ} (p : Profile n δ) : Fin 4 → ℕ :=
  ![zeros n δ p.val,ones δ p.val,p.val.2,p.val.1]

def localCount {k : ℕ} (u : Fin k → Fin 4) (j : Fin 4) : ℕ :=
  ∑ i : Fin k, if u i=j then 1 else 0

/-- A realizable local charge-preserving replacement on the actual
full feasible count inventory. The removed local word must be
available and all four count changes are retained exactly. -/
def move {n δ : ℕ} (k : ℕ) (p q : Profile n δ) : Prop :=
  ∃ u v : Fin k → Fin 4,
    (∑ i,charge (u i))=(∑ i,charge (v i)) ∧
    (∀ j, localCount u j≤categoryCount p j ∧
      categoryCount p j+localCount v j=categoryCount q j+localCount u j)

def twoThree {n δ : ℕ} (p q : Profile n δ) : Prop := move 2 p q ∨ move 3 p q

private theorem move_symm {n δ k : ℕ} {p q : Profile n δ} (h : move k p q) :
    move k q p := by
  obtain ⟨u,v,hc,hb⟩:=h
  refine ⟨v,u,hc.symm,fun j=>?_⟩
  have hh:=hb j
  omega

private theorem pair_five_literal :
    ∀ u v : Fin 2 → Fin 4, (∑ i,charge (u i))=(∑ i,charge (v i)) →
      localCount u 3=localCount v 3 := by decide

private theorem pair_five_preserved {n δ : ℕ} {p q : Profile n δ} (h : move 2 p q) :
    p.val.1=q.val.1 := by
  obtain ⟨u,v,hc,hb⟩:=h
  have he:=pair_five_literal u v hc
  have hh:=(hb 3).2
  change p.val.1+localCount v 3=q.val.1+localCount u 3 at hh
  omega

private theorem member_between {n δ : ℕ} (p q : Profile n δ)
    (hc : p.val.1=q.val.1) (a : ℕ) (hl : p.val.2≤a) (hu : a≤q.val.2) :
    (p.val.1,a)∈reverseHist n δ := by
  have hp:=(mem_reverseHist n δ p.val).mp p.property
  have hq:=(mem_reverseHist n δ q.val).mp q.property
  apply (mem_reverseHist n δ (p.val.1,a)).mpr
  simp only [ones,Prod.fst,Prod.snd] at hp hq ⊢
  omega

private theorem pair_step_realized {n δ : ℕ} (p q : Profile n δ)
    (hc : p.val.1=q.val.1) (hb : q.val.2=p.val.2+1) : move 2 p q := by
  have hp:=reverse_balance n δ p.val p.property
  have hq:=reverse_balance n δ q.val q.property
  have hone : ones δ p.val=ones δ q.val+2 := by omega
  have hzero : zeros n δ q.val=zeros n δ p.val+1 := by omega
  have hu : ∀ j : Fin 4, localCount ![1,1] j = ![0,2,0,0] j := by decide
  have hv : ∀ j : Fin 4, localCount ![0,2] j = ![1,0,1,0] j := by decide
  refine ⟨![1,1],![0,2],by decide,fun j=>?_⟩
  rw [hu j,hv j]
  fin_cases j <;> norm_num [categoryCount] <;> omega

private theorem pair_walk_up {n δ : ℕ} :
    ∀ d : ℕ, ∀ p q : Profile n δ, p.val.1=q.val.1 → q.val.2=p.val.2+d →
      ReflTransGen (move 2) p q := by
  intro d
  induction d with
  | zero =>
    intro p q hc hb
    have h : p=q := Subtype.ext (Prod.ext hc (by omega))
    subst q
    exact ReflTransGen.refl
  | succ d ih =>
    intro p q hc hb
    let r : Profile n δ := ⟨(p.val.1,p.val.2+1),
      member_between p q hc (p.val.2+1) (by omega) (by omega)⟩
    have hr1 : r.val.1=q.val.1 := hc
    have hr2 : q.val.2=r.val.2+d := by change q.val.2=p.val.2+1+d; omega
    exact (ReflTransGen.single (pair_step_realized p r rfl rfl)).trans (ih r q hr1 hr2)

private theorem pair_walk_symm {n δ : ℕ} {p q : Profile n δ}
    (h : ReflTransGen (move 2) p q) : ReflTransGen (move 2) q p := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail h hp ih => exact (ReflTransGen.single (move_symm hp)).trans ih

/-- Exact pair-move components of the actual fixed-excess histogram.
A local replacement is a pair of literal same-charge words retaining
all category counts; such replacements connect exactly the profiles
with the same number of excess-five sites. -/
theorem actual_pair_components {n δ : ℕ} (p q : Profile n δ) :
    ReflTransGen (move 2) p q ↔ p.val.1=q.val.1 := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | tail h hp ih => exact ih.trans (pair_five_preserved hp)
  · intro hc
    by_cases hb : p.val.2≤q.val.2
    · exact pair_walk_up (q.val.2-p.val.2) p q hc (by omega)
    · exact pair_walk_symm (pair_walk_up (p.val.2-q.val.2) q p hc.symm (by omega))

private theorem triple_step_odd {n δ : ℕ} (p q : Profile n δ)
    (hc : q.val.1=p.val.1+1) (hb : p.val.2=q.val.2+2) : move 3 p q := by
  have hp:=reverse_balance n δ p.val p.property
  have hq:=reverse_balance n δ q.val q.property
  have hone : ones δ p.val=ones δ q.val+1 := by omega
  have hzero : zeros n δ q.val=zeros n δ p.val+2 := by omega
  have hu : ∀ j : Fin 4, localCount ![2,2,1] j = ![0,1,2,0] j := by decide
  have hv : ∀ j : Fin 4, localCount ![3,0,0] j = ![2,0,0,1] j := by decide
  refine ⟨![2,2,1],![3,0,0],by decide,fun j=>?_⟩
  rw [hu j,hv j]
  fin_cases j <;> norm_num [categoryCount] <;> omega

private theorem triple_step_even {n δ : ℕ} (p q : Profile n δ)
    (hc : q.val.1=p.val.1+1) (hb : p.val.2=q.val.2+3) : move 3 p q := by
  have hp:=reverse_balance n δ p.val p.property
  have hq:=reverse_balance n δ q.val q.property
  have hone : ones δ q.val=ones δ p.val+1 := by omega
  have hzero : zeros n δ q.val=zeros n δ p.val+1 := by omega
  have hu : ∀ j : Fin 4, localCount ![2,2,2] j = ![0,0,3,0] j := by decide
  have hv : ∀ j : Fin 4, localCount ![3,1,0] j = ![1,1,0,1] j := by decide
  refine ⟨![2,2,2],![3,1,0],by decide,fun j=>?_⟩
  rw [hu j,hv j]
  fin_cases j <;> norm_num [categoryCount] <;> omega

private theorem pair_into_three {n δ : ℕ} {p q : Profile n δ}
    (h : ReflTransGen (move 2) p q) : ReflTransGen twoThree p q := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail h hp ih => exact ih.tail (Or.inl hp)

private theorem advance_five {n δ : ℕ} (p q : Profile n δ)
    (hc : p.val.1<q.val.1) :
    ∃ t : Profile n δ,t.val.1=p.val.1+1 ∧ ReflTransGen twoThree p t := by
  let r:=δ-5*p.val.1
  have hp:=(mem_reverseHist n δ p.val).mp p.property
  have hq:=(mem_reverseHist n δ q.val).mp q.property
  have hr : 5≤r := by dsimp [r]; omega
  let a:=r/2
  have hmax : (p.val.1,a)∈reverseHist n δ := by
    apply (mem_reverseHist n δ (p.val.1,a)).mpr
    simp only [ones,Prod.fst,Prod.snd] at hp ⊢
    dsimp [a,r]
    omega
  let m : Profile n δ:=⟨(p.val.1,a),hmax⟩
  have hpm : ReflTransGen twoThree p m :=
    pair_into_three ((actual_pair_components p m).mpr rfl)
  by_cases hEven : r%2=0
  · have ha : 3≤a := by dsimp [a]; omega
    have hmem : (p.val.1+1,a-3)∈reverseHist n δ := by
      have hm:=(mem_reverseHist n δ m.val).mp m.property
      change 5*p.val.1+2*a≤δ ∧ p.val.1+a+ones δ (p.val.1,a)≤n at hm
      apply (mem_reverseHist n δ (p.val.1+1,a-3)).mpr
      simp only [ones,Prod.fst,Prod.snd] at hm ⊢
      dsimp [a,r] at *
      omega
    let t : Profile n δ:=⟨(p.val.1+1,a-3),hmem⟩
    refine ⟨t,rfl,hpm.tail (Or.inr (triple_step_even m t rfl ?_))⟩
    change a=a-3+3
    omega
  · have ha : 2≤a := by dsimp [a]; omega
    have hmem : (p.val.1+1,a-2)∈reverseHist n δ := by
      have hm:=(mem_reverseHist n δ m.val).mp m.property
      change 5*p.val.1+2*a≤δ ∧ p.val.1+a+ones δ (p.val.1,a)≤n at hm
      apply (mem_reverseHist n δ (p.val.1+1,a-2)).mpr
      simp only [ones,Prod.fst,Prod.snd] at hm ⊢
      dsimp [a,r] at *
      omega
    let t : Profile n δ:=⟨(p.val.1+1,a-2),hmem⟩
    refine ⟨t,rfl,hpm.tail (Or.inr (triple_step_odd m t rfl ?_))⟩
    change a=a-2+2
    omega

private theorem triple_walk_up {n δ : ℕ} :
    ∀ d : ℕ, ∀ p q : Profile n δ,q.val.1=p.val.1+d → ReflTransGen twoThree p q := by
  intro d
  induction d with
  | zero =>
    intro p q hc
    exact pair_into_three ((actual_pair_components p q).mpr (by omega))
  | succ d ih =>
    intro p q hc
    obtain ⟨t,ht,hpt⟩:=advance_five p q (by omega)
    exact hpt.trans (ih t q (by omega))

private theorem triple_walk_symm {n δ : ℕ} {p q : Profile n δ}
    (h : ReflTransGen twoThree p q) : ReflTransGen twoThree q p := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail h hp ih =>
    rcases hp with hp|hp
    · exact (ReflTransGen.single (show twoThree _ _ from Or.inl (move_symm hp))).trans ih
    · exact (ReflTransGen.single (show twoThree _ _ from Or.inr (move_symm hp))).trans ih

/-- Every pair of actual feasible fixed-excess profiles is connected
by literal replacements on two or three sites. The maximal feasible
two-count profile admits one of the two explicit triple transfers
to the next five-count slice. All n and all feasible delta are
covered; no high-density or asymptotic assumption occurs. -/
theorem actual_two_three_connected {n δ : ℕ} (p q : Profile n δ) :
    ReflTransGen twoThree p q := by
  by_cases hc : p.val.1≤q.val.1
  · exact triple_walk_up (q.val.1-p.val.1) p q (by omega)
  · exact triple_walk_symm (triple_walk_up (p.val.1-q.val.1) q p (by omega))

end
end D5.S3.Combinatorics.FacialRandomEmbeddings.PhysicalChargeMoveConnectivity
