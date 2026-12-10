/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueBijection
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueBijection
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: In the first-true graph, independent sets meeting the block quota are in bijection with assignments satisfying the CNF on its occurring variables. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueGraph

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueBijection
open Complexity.SAT KleinOctantSATClauseConflictGraph KleinOctantSATClauseFreeVariables
open KleinOctantSATFirstTrueGraph
open KleinOctantSATPathIndependentQuota (size)
set_option autoImplicit false
variable (f : CNF)

def Independent (s : Vertex f → Bool) := ∀ x y, s x = true → s y = true → ¬adjacent f x y
abbrev QuotaSet := {s : Vertex f → Bool // Independent f s ∧ Fintype.card (Block f) ≤ size s}
abbrev Sat := {a : Var f → Bool // evalCNF (assign f a) f = true}
abbrev Selected (s : Vertex f → Bool) := {x // s x = true}

def mark (a : Var f → Bool) : Vertex f → Bool
  | .inl (v,b) => decide (a v = b)
  | .inr i => decide (first f a i)

theorem mark_independent (a : Var f → Bool) : Independent f (mark f a) := by
  rintro (⟨v,b⟩ | i) (⟨u,c⟩ | j) hx hy
  · obtain rfl := of_decide_eq_true hx
    obtain rfl := of_decide_eq_true hy
    rintro ⟨rfl,h⟩
    exact h rfl
  · obtain rfl := of_decide_eq_true hx
    exact (first_iff f a j).mp (of_decide_eq_true hy) v
  · obtain rfl := of_decide_eq_true hy
    exact (first_iff f a i).mp (of_decide_eq_true hx) u
  · exact fun ⟨r,h⟩ => h (first_unique f r (of_decide_eq_true hx) (of_decide_eq_true hy))

private def groupOf {s : Vertex f → Bool} (x : Selected f s) := block f x.val

private theorem selected_card (s : Vertex f → Bool) : Fintype.card (Selected f s) = size s :=
  Fintype.card_subtype _

def encode (a : Sat f) : QuotaSet f := by
  refine ⟨mark f a.val,mark_independent f a.val,?_⟩
  rw [←selected_card]
  apply Fintype.card_le_of_surjective (groupOf f)
  rintro (v | r)
  · exact ⟨⟨.inl (v,a.val v), by simp [mark]⟩,rfl⟩
  · obtain ⟨i,hr,h⟩ := (first_rows f a.val).mp a.property r
    exact ⟨⟨.inr i,decide_eq_true h⟩,congrArg Sum.inr hr⟩

private theorem groups_covered (s : QuotaSet f) :
    Function.Surjective (groupOf f (s := s.val)) := by
  have inj : Function.Injective (groupOf f (s := s.val)) := by
    intro x y h
    apply Subtype.ext
    by_contra ne
    exact s.property.1 _ _ x.property y.property (same_block f h ne)
  apply ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,?_⟩).2
  exact le_antisymm (Fintype.card_le_of_injective _ inj) ((selected_card f s.val).symm ▸ s.property.2)

def bit (s : QuotaSet f) (v : Var f) := s.val (.inl (v,true))

private theorem has_bit (s : QuotaSet f) (v : Var f) : ∃ b, s.val (.inl (v,b)) = true := by
  obtain ⟨⟨x,hx⟩,eq⟩ := groups_covered f s (.inl v)
  rcases x with ⟨u,b⟩ | i
  · obtain rfl := Sum.inl.inj eq
    exact ⟨b,hx⟩
  · cases eq

theorem selected_bit (s : QuotaSet f) (v : Var f) (b : Bool) :
    s.val (.inl (v,b)) = true ↔ bit f s v = b := by
  obtain ⟨c,hc⟩ := has_bit f s v
  have uniq (k : Bool) (hk : s.val (.inl (v,k)) = true) : c = k := by
    by_contra ne
    exact s.property.1 _ _ hc hk ⟨rfl,ne⟩
  cases c <;> cases b <;> simp_all [bit]

private theorem has_occ (s : QuotaSet f) (r : Fin f.length) :
    ∃ i, row f i = r ∧ s.val (.inr i) = true := by
  obtain ⟨⟨x,hx⟩,eq⟩ := groups_covered f s (.inr r)
  rcases x with x | i
  · cases eq
  · exact ⟨i,Sum.inr.inj eq,hx⟩

theorem selected_first (s : QuotaSet f) (i : Occ f) :
    s.val (.inr i) = true ↔ first f (bit f s) i := by
  have forward (j : Occ f) (h : s.val (.inr j) = true) : first f (bit f s) j := by
    apply (first_iff f _ j).mpr
    intro v
    exact s.property.1 _ _ ((selected_bit f s v _).mpr rfl) h
  refine ⟨forward i,fun h => ?_⟩
  obtain ⟨j,r,hj⟩ := has_occ f s (row f i)
  exact first_unique f r (forward j hj) h ▸ hj

def decode (s : QuotaSet f) : Sat f := by
  refine ⟨bit f s,(first_rows f _).mpr (fun r => ?_)⟩
  obtain ⟨i,hr,hi⟩ := has_occ f s r
  exact ⟨i,hr,(selected_first f s i).mp hi⟩

def equiv : Sat f ≃ QuotaSet f where
  toFun := encode f
  invFun := decode f
  left_inv a := by
    apply Subtype.ext
    funext v
    change decide (a.val v = true) = a.val v
    cases a.val v <;> rfl
  right_inv s := by
    apply Subtype.ext
    funext x
    apply Bool.eq_iff_iff.mpr
    rcases x with ⟨v,b⟩ | i
    · exact decide_eq_true_iff.trans (selected_bit f s v b).symm
    · exact decide_eq_true_iff.trans (selected_first f s i).symm

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueBijection
