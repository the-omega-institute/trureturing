/- GID: D5/S3/Combinatorics/ConstraintRelations/RelationProductBranching
   generality: G
   mirror-B: D5/B/S3/Combinatorics/ConstraintRelations/RelationProductBranching
   mirror-E: none(waiver:parameterized-finite-relation-factorization)
   anchors: []
   utility: none
   digest: Branching rows forced by functional subgraphs of opposite finite relation products. -/

import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Relation

/-! Branching rows in opposite finite relation products. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.ConstraintRelations.RelationProductBranching

variable {X Y : Type*}

/-- A row branches if its relation contains two distinct outputs there. -/
def BranchesAt (T : X → Y → Prop) (x : X) : Prop :=
  ∃ y z, y ≠ z ∧ T x y ∧ T x z

/-- Either two permutation paths share one intermediate, or the permutation
factors through permutation graphs contained in the two relations. -/
theorem shared_middle_or_permutation_factors [Finite X] (R S : X → X → Prop)
    (p : Equiv.Perm X) (hp : ∀ x, Relation.Comp R S x (p x)) :
    (∃ x y, x ≠ y ∧ ∃ k, R x k ∧ R y k ∧ S k (p x) ∧ S k (p y)) ∨
      ∃ a b : Equiv.Perm X, (∀ x, R x (a x)) ∧ (∀ x, S x (b x)) ∧ a.trans b = p := by
  classical
  choose k hk using hp
  by_cases hi : Function.Injective k
  · let a : Equiv.Perm X := Equiv.ofBijective k ⟨hi, Finite.surjective_of_injective hi⟩
    let b : Equiv.Perm X := a.symm.trans p
    refine Or.inr ⟨a, b, fun x => (hk x).1, ?_, ?_⟩
    · intro x
      have ha : k (a.symm x) = x := a.apply_symm_apply x
      simpa only [ha, b, Equiv.trans_apply] using (hk (a.symm x)).2
    · ext x
      change p (a.symm (a x)) = p x
      rw [a.symm_apply_apply]
  · obtain ⟨x,y,hxy,hne⟩ : ∃ x y, k x = k y ∧ x ≠ y := by
      simpa only [Function.Injective, not_forall, not_imp, exists_prop] using hi
    exact Or.inl ⟨x, y, hne, k x, (hk x).1, hxy.symm ▸ (hk y).1, (hk x).2,
      hxy.symm ▸ (hk y).2⟩

private theorem branches_of_shared_middle {R S : X → X → Prop} {p : Equiv.Perm X}
    {x y k : X} (hne : x ≠ y) (hrx : R x k) (hry : R y k)
    (hsx : S k (p x)) (hsy : S k (p y)) :
    BranchesAt (Relation.Comp R S) x ∧ BranchesAt (Relation.Comp R S) y := by
  have hne' : p x ≠ p y := fun e => hne (p.injective e)
  exact ⟨⟨p x, p y, hne', ⟨k,hrx,hsx⟩, ⟨k,hrx,hsy⟩⟩,
    ⟨p x, p y, hne', ⟨k,hry,hsx⟩, ⟨k,hry,hsy⟩⟩⟩

private theorem extra_first_edge {R S : X → X → Prop} {a b : Equiv.Perm X}
    (ha : ∀ x, R x (a x)) (hb : ∀ x, S x (b x))
    {u v : X} (huv : R u v) (hne : v ≠ a u) :
    BranchesAt (Relation.Comp R S) u ∧ BranchesAt (Relation.Comp S R) (b.symm u) := by
  have hbu : S (b.symm u) u := by simpa using hb (b.symm u)
  exact ⟨⟨b v, b (a u), fun e => hne (b.injective e), ⟨v, huv, hb v⟩,
      ⟨a u, ha u, hb (a u)⟩⟩, ⟨v, a u, hne, ⟨u, hbu, huv⟩, ⟨u, hbu, ha u⟩⟩⟩

/-- If the reverse product is not a permutation graph, there is a forward
branching row and at least two branching rows counted by product direction. -/
theorem branching_of_nonpermutation_reverse [Finite X] (R S : X → X → Prop)
    (p : Equiv.Perm X) (hp : ∀ x, Relation.Comp R S x (p x))
    (hn : ¬ ∃ q : Equiv.Perm X, ∀ x y, Relation.Comp S R x y ↔ q x = y) :
    (∃ x, BranchesAt (Relation.Comp R S) x) ∧
      ((∃ x y, x ≠ y ∧ BranchesAt (Relation.Comp R S) x ∧ BranchesAt (Relation.Comp R S) y) ∨
        ∃ y, BranchesAt (Relation.Comp S R) y) := by
  classical
  rcases shared_middle_or_permutation_factors R S p hp with h | ⟨a,b,ha,hb,_⟩
  · obtain ⟨x,y,hne,k,hrx,hry,hsx,hsy⟩ := h
    obtain ⟨hx,hy⟩ := branches_of_shared_middle hne hrx hry hsx hsy
    exact ⟨⟨x,hx⟩, Or.inl ⟨x,y,hne,hx,hy⟩⟩
  · have he : ∃ x y, Relation.Comp S R x y ∧ y ≠ a (b x) := by
      by_contra! h
      apply hn
      refine ⟨b.trans a, fun x y => ?_⟩
      change Relation.Comp S R x y ↔ a (b x) = y
      exact ⟨fun hxy => (h x y hxy).symm, fun e => ⟨b x,hb x,e ▸ ha (b x)⟩⟩
    obtain ⟨x,y,⟨k,hsk,hkr⟩,hne⟩ := he
    by_cases hk : k = b x
    · subst k
      obtain ⟨h₁,h₂⟩ := extra_first_edge ha hb hkr hne
      exact ⟨⟨b x,h₁⟩, Or.inr ⟨b.symm (b x),h₂⟩⟩
    · obtain ⟨h₁,h₂⟩ := extra_first_edge hb ha hsk hk
      exact ⟨⟨a.symm x,h₂⟩, Or.inr ⟨x,h₁⟩⟩

end D5.S3.Combinatorics.ConstraintRelations.RelationProductBranching
