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

/-- A permutation contained in a product with at most one branching row
factors through permutation graphs contained in the two relations. -/
theorem two_branches_or_permutation_factors [Finite X] (R S : X → X → Prop)
    (p : Equiv.Perm X) (hp : ∀ x, Relation.Comp R S x (p x)) :
    (∃ x y, x ≠ y ∧ BranchesAt (Relation.Comp R S) x ∧ BranchesAt (Relation.Comp R S) y) ∨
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
    have hne' : p x ≠ p y := fun e => hne (p.injective e)
    refine Or.inl ⟨x, y, hne, ⟨p x, p y, hne', ⟨k x, (hk x).1, (hk x).2⟩, ?_⟩, ⟨p x, p y, hne', ?_, ⟨k y, (hk y).1, (hk y).2⟩⟩⟩
    · exact ⟨k x, (hk x).1, hxy.symm ▸ (hk y).2⟩
    · exact ⟨k y, (hk y).1, hxy ▸ (hk x).2⟩

private theorem extra_first_edge {R S : X → X → Prop} {a b : Equiv.Perm X}
    (ha : ∀ x, R x (a x)) (hb : ∀ x, S x (b x))
    {u v : X} (huv : R u v) (hne : v ≠ a u) :
    BranchesAt (Relation.Comp R S) u ∧ BranchesAt (Relation.Comp S R) (b.symm u) := by
  have hbu : S (b.symm u) u := by simpa using hb (b.symm u)
  exact ⟨⟨b v, b (a u), fun e => hne (b.injective e), ⟨v, huv, hb v⟩,
      ⟨a u, ha u, hb (a u)⟩⟩, ⟨v, a u, hne, ⟨u, hbu, huv⟩, ⟨u, hbu, ha u⟩⟩⟩

/-- A noninjective graph in the reverse product forces one forward branching row
and at least two branching rows when both directions are counted. -/
theorem branching_of_noninjective_reverse [Finite X] (R S : X → X → Prop)
    (p : Equiv.Perm X) (hp : ∀ x, Relation.Comp R S x (p x))
    (f : X → X) (hf : ∀ x, Relation.Comp S R x (f x)) (hn : ¬ Function.Injective f) :
    (∃ x, BranchesAt (Relation.Comp R S) x) ∧
      ((∃ x y, x ≠ y ∧ BranchesAt (Relation.Comp R S) x ∧ BranchesAt (Relation.Comp R S) y) ∨
        ∃ y, BranchesAt (Relation.Comp S R) y) := by
  classical
  rcases two_branches_or_permutation_factors R S p hp with h | ⟨a,b,ha,hb,_⟩
  · obtain ⟨x,y,hne,hx,hy⟩ := h
    exact ⟨⟨x,hx⟩, Or.inl ⟨x,y,hne,hx,hy⟩⟩
  · have he : ∃ x, f x ≠ a (b x) := by
      by_contra! h
      exact hn (fun {x y} hxy => b.injective (a.injective ((h x).symm.trans (hxy.trans (h y)))))
    obtain ⟨x,hx⟩ := he
    obtain ⟨k,hsk,hkr⟩ := hf x
    by_cases hk : k = b x
    · subst k
      obtain ⟨h₁,h₂⟩ := extra_first_edge ha hb hkr hx
      exact ⟨⟨b x,h₁⟩, Or.inr ⟨b.symm (b x),h₂⟩⟩
    · obtain ⟨h₁,h₂⟩ := extra_first_edge hb ha hsk hk
      exact ⟨⟨a.symm x,h₂⟩, Or.inr ⟨x,h₁⟩⟩

private theorem not_branches_of_exact {T : X → Y → Prop} {p : X → Y}
    (h : ∀ x y, T x y ↔ p x = y) (x : X) : ¬ BranchesAt T x := by
  rintro ⟨y,z,hne,hy,hz⟩
  exact hne (((h x y).mp hy).symm.trans ((h x z).mp hz))

/-- An exact permutation product of two finite square relations has permutation
factors, with their order of composition fixed by the original graph. -/
theorem permutation_factors_of_exact_product [Finite X] (R S : X → X → Prop)
    (p : Equiv.Perm X) (hp : ∀ x y, Relation.Comp R S x y ↔ p x = y) :
    ∃ a b : Equiv.Perm X, (∀ x y, R x y ↔ a x = y) ∧
      (∀ x y, S x y ↔ b x = y) ∧ a.trans b = p := by
  rcases two_branches_or_permutation_factors R S p (fun x => (hp x _).mpr rfl) with h | h
  · obtain ⟨x,_,_,hx,_⟩ := h
    exact (not_branches_of_exact hp x hx).elim
  · obtain ⟨a,b,ha,hb,hab⟩ := h
    refine ⟨a,b,?_,?_,hab⟩
    · intro x y
      refine ⟨fun hy => ?_, fun e => e ▸ ha x⟩
      by_contra! hne
      exact not_branches_of_exact hp x (extra_first_edge ha hb hy (Ne.symm hne)).1
    · intro x y
      refine ⟨fun hy => ?_, fun e => e ▸ hb x⟩
      by_contra! hne
      exact not_branches_of_exact hp (a.symm x) (extra_first_edge hb ha hy (Ne.symm hne)).2

end D5.S3.Combinatorics.ConstraintRelations.RelationProductBranching
