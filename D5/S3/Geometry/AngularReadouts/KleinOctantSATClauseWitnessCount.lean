/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATClauseWitnessCount
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATClauseWitnessCount
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: For a fixed truth assignment the number of compatible quota-sized independent sets is the product of the true occurrence counts of the clauses. The weighted identity holds over every commutative semiring. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATClauseTransversals

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATClauseWitnessCount
open Complexity.SAT KleinOctantSATClauseConflictGraph KleinOctantSATClauseTransversals
open scoped Classical
set_option autoImplicit false
variable (f : CNF) (a : Assignment)
def Agrees (s : Top f) := ∀ i,s.val i=true → evalLiteral a (lit f i)=true
abbrev Fibre := {s : Top f // Agrees f a s}

noncomputable def chooseRows (s : Fibre f a) : Picks f a := fun r =>
  let i := (rowEquiv f s.val).symm r
  ⟨i.val,(rowEquiv f s.val).apply_symm_apply r,s.property _ i.property⟩

noncomputable def markRows (p : Picks f a) : Fibre f a :=
  ⟨fromPicks f p,by
    intro i h
    have eq : (p (row f i)).val=i := of_decide_eq_true h
    exact eq ▸ (p (row f i)).property.2⟩

noncomputable def matching : Fibre f a ≃ Picks f a where
  toFun := chooseRows f a
  invFun := markRows f a
  left_inv s := by
    apply Subtype.ext; apply Subtype.ext; funext i
    change decide (((rowEquiv f s.val).symm (row f i)).val=i)=s.val.val i
    cases hi : s.val.val i with
    | true =>
      exact decide_eq_true (congrArg Subtype.val ((rowEquiv f s.val).symm_apply_apply (⟨i,hi⟩ : Chosen f s.val.val)))
    | false =>
      apply decide_eq_false
      intro eq
      have mem := ((rowEquiv f s.val).symm (row f i)).property
      rw [eq,hi] at mem
      contradiction
  right_inv p := by
    funext r
    apply Subtype.ext
    let b := fromPicks f p
    let i := (rowEquiv f b).symm r
    have hr : row f i.val=r := (rowEquiv f b).apply_symm_apply r
    have eq : (p (row f i.val)).val=i.val := of_decide_eq_true i.property
    rw [hr] at eq
    exact eq.symm

theorem count : Fintype.card (Fibre f a)=∏ r : Fin f.length,
    Fintype.card {i : Occ f // row f i=r ∧ evalLiteral a (lit f i)=true} := by
  rw [Fintype.card_congr (matching f a)]
  exact Fintype.card_pi

theorem weighted {R : Type} [CommSemiring R] (w : Occ f → R) :
    (∑ s : Fibre f a,∏ r,w ((chooseRows f a s r).val)) =
      ∏ r : Fin f.length,∑ i : {j : Occ f // row f j=r ∧ evalLiteral a (lit f j)=true},w i.val := by
  rw [Fintype.prod_sum]
  exact (matching f a).sum_comp (fun p => ∏ r,w (p r).val)

end D5.S3.Geometry.AngularReadouts.KleinOctantSATClauseWitnessCount
