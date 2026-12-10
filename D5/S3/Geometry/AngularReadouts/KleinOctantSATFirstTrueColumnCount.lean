/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueColumnCount
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueColumnCount
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Count the earlier neighbors of each numbered vertex using only its clause prefix. Each mixed neighbor is a distinct signed literal in the prefix or the complement of the current literal. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueEdgeEnumeration

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueColumnCount
open Complexity.SAT Finset
open KleinOctantSATClauseConflictGraph (Occ positions row lit)
open KleinOctantSATClauseFreeVariables (Var names name)
open KleinOctantSATFirstTrueGraph (Vertex adjacent)
open KleinOctantSATFirstTrueTable (number width edges)
open KleinOctantSATFirstTrueSourceAddress (prior)
open KleinOctantSATFirstTrueVertexNumbers (choice_number occurrence_number choiceIndex occurrenceIndex nameList)
set_option autoImplicit false

def flip (l : Literal) : Literal := ⟨l.var,!l.positive⟩
def neighbors (pre : Clause) (l : Literal) := insert (flip l) pre.toFinset
def contribution (pre : Clause) (l : Literal) := pre.length+(neighbors pre l).card

private def earlier (f : CNF) (x y : Vertex f) : ℕ :=
  if (number f x < number f y ∧ adjacent f x y) then 1 else 0

private theorem total (f : CNF) : (edges f).length=∑ y, ∑ x, earlier f x y := by
  classical
  have nd : (edges f).Nodup := ((List.nodup_finRange _).product (List.nodup_finRange _)).filter _
  let good (p : Fin (width f) × Fin (width f)) := p.1<p.2 ∧ adjacent f ((number f).symm p.1) ((number f).symm p.2)
  have setEq : (edges f).toFinset=univ.filter good := by
    ext ⟨i,j⟩; simp [good,KleinOctantSATFirstTrueTable.edge_iff]
  rw [←List.toFinset_card_of_nodup nd,setEq,Finset.card_filter,Fintype.sum_prod_type,Finset.sum_comm]
  let g (i j : Fin (width f)) : ℕ := if good (i,j) then 1 else 0
  change (∑ j, ∑ i,g i j)=_
  rw [←(number f).sum_comp (fun j => ∑ i,g i j)]
  apply sum_congr rfl
  intro y _
  rw [←(number f).sum_comp (fun i => g i (number f y))]
  simp [g,good,earlier]

private theorem choice_before (f : CNF) (v : Var f) (b : Bool) (i : Occ f) :
    number f (.inl (v,b)) < number f (.inr i) := by
  change (number f _).val < (number f _).val
  rw [choice_number,occurrence_number]
  have h : v.val ∈ nameList f := by simp [KleinOctantSATFirstTrueVertexNumbers.sorted_names]
  have le := List.idxOf_lt_length_of_mem h
  unfold choiceIndex occurrenceIndex
  cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega

private theorem choice_column (f : CNF) (v : Var f) (b : Bool) :
    (∑ x,earlier f x (.inl (v,b)))=b.toNat := by
  rw [Fintype.sum_sum_type]
  have first (u : Var f × Bool) : earlier f (.inl u) (.inl (v,b))=
      if u=(v,false) then b.toNat else 0 := by
    obtain ⟨w,c⟩ := u
    by_cases eq : w=v
    · subst w
      unfold earlier
      change (if (number f _).val < (number f _).val ∧ (v=v ∧ c≠b) then _ else _)=_
      rw [choice_number,choice_number]
      cases c <;> cases b <;> simp [choiceIndex]
    · simp [earlier,adjacent,eq]
  have last (i : Occ f) : earlier f (.inr i) (.inl (v,b))=0 := by
    simp [earlier,not_lt_of_gt (choice_before f v b i)]
  simp [first,last]

private theorem prefix_column (f : CNF) (i : Occ f) :
    (∑ j : Occ f, earlier f (.inr j) (.inr i))=(prior f i).length := by
  let r := row f i
  let xs := positions f
  let pick (x : Fin f.length × Literal) := if x.1=r then some x.2 else none
  let cnt (k : ℕ) (j : Occ f) : ℕ := if j.val<k ∧ row f j=r then 1 else 0
  have prefixCount (k : ℕ) (bound : k≤xs.length) :
      ((xs.take k).filterMap pick).length=∑ j : Occ f,cnt k j := by
    induction k with
    | zero => simp [cnt]
    | succ k ih =>
      have hk : k<xs.length := by omega
      let a : Occ f := ⟨k,hk⟩
      let bump := if row f a=r then 1 else 0
      have one (j : Occ f) : cnt (k+1) j=cnt k j+(if a=j then bump else 0) := by
        by_cases eq : a=j
        · subst j; simp [cnt,a,bump]
        · have ne : j.val≠k := fun same => eq (Fin.ext same.symm)
          have h : j.val<k+1 ↔ j.val<k := by omega
          simp [cnt,h,eq]
      simp_rw [one]
      rw [sum_add_distrib,Finset.sum_ite_eq,ite_eq_left (mem_univ _),←ih hk.le,List.take_succ_eq_append_getElem hk,
        List.filterMap_append,List.length_append]
      change _+(List.filterMap pick [xs.get a]).length=_+bump
      by_cases same : row f a=r
      · have h : (xs.get a).1=r := same
        simp only [List.filterMap_cons,pick,h,ite_true,List.filterMap_nil,List.length_cons,List.length_nil,bump,same]
      · have h : (xs.get a).1≠r := same
        simp only [List.filterMap_cons,pick,h,ite_false,List.filterMap_nil,List.length_nil,bump,same]
  change _=((xs.take i.val).filterMap pick).length
  rw [prefixCount _ i.isLt.le]
  apply sum_congr rfl
  intro j _
  unfold earlier
  change (if (number f _).val<(number f _).val ∧ (row f j=row f i ∧ j≠i) then _ else _)=_
  rw [occurrence_number,occurrence_number]
  simp only [occurrenceIndex,Nat.add_lt_add_iff_left,cnt,r]
  by_cases h : j.val < i.val
  · simp [h,ne_of_lt (show j < i from h)]
  · simp [h]

private theorem mixed_column (f : CNF) (i : Occ f) :
    (∑ x : Var f × Bool,earlier f (.inl x) (.inr i))=(neighbors (prior f i) (lit f i)).card := by
  let s := neighbors (prior f i) (lit f i)
  let pack (x : Var f × Bool) : Literal := ⟨x.1.val,x.2⟩
  have hit (x : Var f × Bool) :
      pack x∈s ↔ adjacent f (.inl x) (.inr i) := by
    rcases x with ⟨v,b⟩
    rw [←KleinOctantSATFirstTrueSourceAddress.local_iff]
    simp only [s,neighbors,mem_insert,List.mem_toFinset,pack,KleinOctantSATFirstTrueClauseScan.conflict]
    cases hl : lit f i with
    | mk u c => cases c <;> cases b <;> simp [flip,eq_comm,or_comm]
  have bij : (univ.filter fun x : Var f × Bool => pack x∈s).card=s.card := by
    apply card_bij (fun x _ => pack x)
    · intro x hx; exact (mem_filter.mp hx).2
    · rintro ⟨u,b⟩ _ ⟨v,c⟩ _ eq
      exact Prod.ext (Subtype.ext (congrArg Literal.var eq)) (congrArg Literal.positive eq)
    · intro l hl
      have known : l.var∈names f := by
        rcases mem_insert.mp hl with eq|pre
        · rw [eq]; exact (name f i).property
        · obtain ⟨j,_,_,same⟩ := (KleinOctantSATFirstTrueSourceAddress.prior_mem f i l).mp (List.mem_toFinset.mp pre)
          rw [←same]; exact (name f j).property
      exact ⟨(⟨l.var,known⟩,l.positive),mem_filter.mpr ⟨mem_univ _,hl⟩,rfl⟩
  change _=s.card
  rw [←bij,card_filter]
  apply sum_congr rfl
  rintro ⟨v,b⟩ _
  simp only [earlier,choice_before,true_and,hit]

theorem columns (f : CNF) : (edges f).length=(names f).card+
    ∑ i : Occ f,contribution (prior f i) (lit f i) := by
  rw [total,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp_rw [choice_column]
  have each (i : Occ f) : (∑ x,earlier f x (.inr i))=contribution (prior f i) (lit f i) := by
    rw [Fintype.sum_sum_type,mixed_column,prefix_column,contribution,Nat.add_comm]
  simp [each]

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueColumnCount
