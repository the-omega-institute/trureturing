/- GID: D5/S3/Geometry/AngularReadouts/ExactOneOrientedCrossingSum
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ExactOneOrientedCrossingSum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Partition the actual projected witness sum by its used selector columns. Swapping their private rows with their parent rows gives one residual port permutation per matching term. -/
import D5.S3.Geometry.AngularReadouts.ExactOneOrientedPortBlock
import D5.S3.Geometry.AngularReadouts.MatchingBlockComposition
import D5.S3.Geometry.AngularReadouts.ExactOnePrescribedMinor

namespace D5.S3.Geometry.AngularReadouts.ExactOneOrientedCrossingSum
open ExactOneOrientedTripleCover ExactOneOrientedTripleProjection Finset Equiv
set_option autoImplicit false
variable {t q : ℕ} {R : Type*} [CommSemiring R]

private def flip (S : Finset (Slot t)) : Node t → Node t
  | .inl s => if s∈S then .inr (parent s) else .inl s
  | .inr a => if a.1∈S ∧ a.2=a.1.2 then .inl a.1 else .inr a

private theorem twice (S : Finset (Slot t)) : Function.Involutive (flip S) := by
  rintro (s|⟨s,j⟩)
  · by_cases h : s∈S <;> simp [flip,parent,h]
  · by_cases h : s∈S <;> by_cases eq : j=s.2 <;> simp [flip,parent,h,eq]

private def exchange (S : Finset (Slot t)) : Perm (Node t) := (twice S).toPerm _

def assemble (S : Finset (Slot t)) (p : Perm (Anchor t)) : Perm (Node t) :=
  ((Equiv.refl (Slot t)).sumCongr p).trans (exchange S)

theorem assemble_slot (S : Finset (Slot t)) (p : Perm (Anchor t)) (s : Slot t) :
    assemble S p (.inl s)=(if s∈S then .inr (parent s) else .inl s) := rfl

theorem assemble_port (S : Finset (Slot t)) (p : Perm (Anchor t)) (a : Anchor t) :
    assemble S p (.inr a)=flip S (.inr (p a)) := rfl

def used (σ : Perm (Node t)) : Finset (Slot t) := univ.filter (fun s => σ (.inl s)≠.inl s)

theorem used_assemble (S : Finset (Slot t)) (p : Perm (Anchor t)) : used (assemble S p)=S := by
  ext s
  by_cases h : s∈S <;> simp [used,assemble_slot,h]

private def encoded (t : ℕ) : (Finset (Slot t) × Perm (Anchor t)) ↪ Perm (Node t) where
  toFun z := assemble z.1 z.2
  inj' := by
    rintro ⟨S,p⟩ ⟨T,r⟩ eq
    obtain rfl : S=T := by simpa only [used_assemble] using congrArg used eq
    refine Prod.ext rfl (Equiv.ext (fun a => ?_))
    have h := Equiv.congr_fun eq (.inr a)
    exact Sum.inr.inj ((twice S).injective h)

def term (X : Matrix (Fin q) (Fin q) R) (σ : Perm (Node (q*q))) := ∏ j, entry X (σ j) j

private theorem represented (X : Matrix (Fin q) (Fin q) R) (σ : Perm (Node (q*q)))
    (nz : term X σ≠0) : ∃ p, assemble (used σ) p=σ := by
  let S := used σ
  have slot (s : Slot (q*q)) : σ (.inl s)=flip S (.inl s) := by
    have live : entry X (σ (.inl s)) (.inl s)≠0 := fun h => nz (prod_eq_zero (mem_univ _) h)
    cases eq : σ (.inl s) with
    | inl u =>
      rw [eq] at live
      have same : u=s := by by_contra ne; simp [entry,ne] at live
      subst u
      simp [S,used,flip,eq]
    | inr a =>
      rw [eq] at live
      have same : a=parent s := by by_contra ne; simp [entry,ne] at live
      simp [S,used,flip,eq,same]
  let ρ := σ.trans (exchange S)
  have fixed (s : Slot (q*q)) : ρ (.inl s)=.inl s := by
    change flip S (σ (.inl s))=_
    rw [slot,twice S]
  have closed : Set.MapsTo ρ (Set.range Sum.inl) (Set.range Sum.inl) := by
    rintro _ ⟨s,rfl⟩; exact ⟨s,(fixed s).symm⟩
  obtain ⟨⟨l,p⟩,h⟩ := Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl closed
  change Equiv.sumCongr l p=ρ at h
  have idl : l=Equiv.refl _ := Equiv.ext (fun s =>
    Sum.inl.inj ((Equiv.congr_fun h (.inl s)).trans (fixed s)))
  subst l
  refine ⟨p,Equiv.ext (fun z => ?_)⟩
  change flip S (((Equiv.refl _).sumCongr p) z)=σ z
  rw [h]
  exact twice S (σ z)

def residual (X : Matrix (Fin q) (Fin q) R) (S : Finset (Slot (q*q))) :
    Matrix (Anchor (q*q)) (Anchor (q*q)) R := fun a b => entry X (flip S (.inr a)) (.inr b)

private theorem factored (X : Matrix (Fin q) (Fin q) R) (S : Finset (Slot (q*q))) (p : Perm (Anchor (q*q))) :
    term X (assemble S p) =
      (if ∀ s∈S, exitEnabled s=true then 1 else 0) * ∏ j, residual X S (p j) j := by
  rw [term,Fintype.prod_sum_type]
  congr 1
  by_cases enabled : ∀ s∈S, exitEnabled s=true
  · rw [ite_eq_left enabled]
    apply prod_eq_one
    intro s _
    by_cases hs : s∈S
    · simp [assemble_slot,entry,hs,enabled s hs]
    · simp [assemble_slot,entry,hs]
  · rw [ite_eq_right enabled]
    push Not at enabled
    obtain ⟨s,hs,no⟩ := enabled
    apply prod_eq_zero (mem_univ s)
    simp [assemble_slot,hs,entry,no]

private theorem outside (X : Matrix (Fin q) (Fin q) R) (i j : Node (q*q))
    (off : allowed (triples q) i j=false) : entry X i j=0 := by
  cases i with
  | inl s =>
    cases j with
    | inl u => simpa [entry,allowed] using congrArg (fun a => if a then (1:R) else 0) off
    | inr b =>
      have no : ¬(s.2≠b.1.2 ∧ b=arrival s b.1.2) := of_decide_eq_false off
      simp only [entry]
      split
      · rename_i yes; obtain ⟨hs,rfl⟩ := yes; exact False.elim (no ⟨by simp [arrival,hs],rfl⟩)
      · split
        · rename_i yes; obtain ⟨hs,_,rfl⟩ := yes; exact False.elim (no ⟨by simp [arrival,hs],rfl⟩)
        · rfl
  | inr a =>
    cases j with
    | inl s =>
      have ne : a≠parent s := of_decide_eq_false off
      simp [entry,ne]
    | inr b =>
      have no : ¬(a=b ∨ next (triples q) a=b) := of_decide_eq_false off
      simp [entry,not_or.mp no]

theorem witness_sum (X : Matrix (Fin q) (Fin q) R) :
    ExactOneMatchingWeights.total (mask (triples q)) (weights X) =
      ∑ S ∈ univ.filter (fun S : Finset (Slot (q*q)) => ∀ s∈S, exitEnabled s=true), (residual X S).permanent := by
  classical
  rw [ExactOneMatchingWeights.masked_permanent]
  rw [←MatchingBlockComposition.relabel number]
  have actual : (ExactOneMatchingWeights.masked (mask (triples q)) (weights X)).submatrix number number = entry X := by
    ext a b
    simp only [Matrix.submatrix_apply,ExactOneMatchingWeights.masked,mask,weights,Equiv.symm_apply_apply]
    cases h : allowed (triples q) a b
    · simp [outside X a b h]
    · simp
  rw [actual]
  change (∑ σ, term X σ)=_
  have restrict : (∑ σ ∈ univ.map (encoded (q*q)), term X σ)=∑ σ, term X σ := by
    apply sum_subset (subset_univ _)
    intro σ _ absent
    by_contra nz
    obtain ⟨p,eq⟩ := represented X σ nz
    exact absent (mem_map.mpr ⟨(used σ,p),mem_univ _,eq⟩)
  rw [←restrict,sum_map]
  change (∑ z : Finset (Slot (q*q)) × Perm (Anchor (q*q)), term X (assemble z.1 z.2))=_
  rw [Fintype.sum_prod_type,sum_filter]
  apply sum_congr rfl
  intro S _
  simp only [factored,←mul_sum]
  split <;> simp [Matrix.permanent]

def target (s : Slot t) : Anchor t := arrival s (if s.2=1 then 2 else 1)

def crossingWeight (X : Matrix (Fin q) (Fin q) R) (s : Slot (q*q)) : R :=
  let ij := finProdFinEquiv.symm s.1
  if s.2=1 then X ij.1 ij.2 else 1

def internalBlock (X : Matrix (Fin q) (Fin q) R) : Matrix (Anchor (q*q)) (Anchor (q*q)) R :=
  fun a b => entry X (.inr a) (.inr b)

theorem residual_minor (X : Matrix (Fin q) (Fin q) R) (S : Finset (Slot (q*q)))
    (enabled : ∀ s∈S, exitEnabled s=true) :
    (residual X S).permanent = (∏ i : S, crossingWeight X i.val) *
      ExactOnePrescribedMinor.completion (fun i : S => parent i.val) (fun i : S => target i.val)
        (internalBlock X) := by
  classical
  apply ExactOnePrescribedMinor.prescribed
  · intro a b h
    exact Subtype.ext (congrArg Prod.fst h)
  · intro a b h
    exact Subtype.ext (Prod.ext (congrArg (fun v : Anchor (q*q) => v.1.1) h) (congrArg (fun v : Anchor (q*q) => v.2) h))
  · intro i j
    have live := enabled i.val i.property
    simp only [exitEnabled,decide_eq_true_eq] at live
    obtain hi|⟨hi,diag⟩ := live
    · simp [residual,flip,parent,entry,crossingWeight,target,i.property,hi]
    · change i.val.1.divNat = i.val.1.modNat at diag
      simp [residual,flip,parent,entry,crossingWeight,target,i.property,hi,diag]
  · intro x j
    have free : ¬(x.val.1∈S ∧ x.val.2=x.val.1.2) := by
      rintro ⟨h,eq⟩
      exact x.property ⟨x.val.1,h⟩ (Prod.ext rfl eq.symm)
    simp [residual,flip,free,internalBlock]

theorem expansion (X : Matrix (Fin q) (Fin q) R) :
    ExactOneMatchingWeights.total (mask (triples q)) (weights X) =
      ∑ S ∈ univ.filter (fun S : Finset (Slot (q*q)) => ∀ s∈S, exitEnabled s=true),
        (∏ i : S, crossingWeight X i.val) *
          ExactOnePrescribedMinor.completion (fun i : S => parent i.val) (fun i : S => target i.val)
            (internalBlock X) := by
  rw [witness_sum]
  apply sum_congr rfl
  intro S h
  exact residual_minor X S (mem_filter.mp h).2

end D5.S3.Geometry.AngularReadouts.ExactOneOrientedCrossingSum
