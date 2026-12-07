/- GID: D5/S3/Geometry/AngularReadouts/WallTreeEncoding
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/WallTreeEncoding
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A bijective numbering of feedback and tree walls transports the original assignment sum to the two-entry contraction. -/
import D5.S3.Geometry.AngularReadouts.WallTreeContraction

namespace D5.S3.Geometry.AngularReadouts.WallTreeEncoding
open WallTreeContraction
open scoped BigOperators
set_option autoImplicit false

variable {R W : Type}

/-- Each tree edge is identified by a child slot at its upper endpoint. -/
def Wall : WallTreeContraction.Tree R → Type
  | .node d _ child => Fin d ⊕ (Σ i, Wall (child i))

/-- Reading a single global address per edge supplies all the recursive labels. -/
def edgeLabels : (t : WallTreeContraction.Tree R) → (Wall t → Bool) ≃ Labels t
  | .node d _ child =>
    (Equiv.sumArrowEquivProdArrow (Fin d) (Σ i, Wall (child i)) Bool).trans
      (Equiv.prodCongr (Equiv.refl _)
        ((Equiv.piCurry (fun i (_ : Wall (child i)) => Bool)).trans
          (Equiv.piCongrRight (fun i => edgeLabels (child i)))))

/-- Split one assignment on the input wall identifiers into feedback and tree bits.
    The layout locates every wall exactly once, in either order chosen by the input. -/
def decode {q : ℕ} (t : WallTreeContraction.Tree R) (layout : W ≃ (Fin q ⊕ Wall t)) :
    (W → Bool) ≃ (Fin q → Bool) × Labels t :=
  (layout.arrowCongr (Equiv.refl Bool)).trans
    ((Equiv.sumArrowEquivProdArrow _ _ Bool).trans
      (Equiv.prodCongr (Equiv.refl _) (edgeLabels t)))

/-- Entries depend on the feedback word, with a common tree shape. A per-assignment
    factorization of the input weight suffices to compute its global sum. -/
theorem assignment_sum [Fintype W] [DecidableEq W] [CommSemiring R] {q : ℕ}
    (t : WallTreeContraction.Tree ((Fin q → Bool) → R)) (layout : W ≃ (Fin q ⊕ Wall t))
    (rootBit : Bool) (weight : (W → Bool) → R)
    (factor : ∀ a, let p := decode t layout a
      weight a = assignedWeight t rootBit p.2 p.1) :
    ∑ a, weight a = ∑ seed : Fin q → Bool, read (message t) rootBit seed := by
  classical
  let _ := labelsFinite t
  let f : (Fin q → Bool) × Labels t → R := fun p => assignedWeight t rootBit p.2 p.1
  calc
    ∑ a, weight a = ∑ a, f (decode t layout a) := Finset.sum_congr rfl (fun a _ => factor a)
    _ = ∑ p, f p := (decode t layout).sum_comp f
    _ = _ := by
      rw [Fintype.sum_prod_type, message_correct]
      unfold total
      simp only [Finset.sum_apply, f]

/-- A wall is either shared between blocks or private to one specified block. -/
def splitBlocks {E I : Type} {P : I → Type} (layout : W ≃ (E ⊕ Σ i, P i)) :
    (W → Bool) ≃ (E → Bool) × ((i : I) → P i → Bool) :=
  (layout.arrowCongr (Equiv.refl Bool)).trans
    ((Equiv.sumArrowEquivProdArrow _ _ Bool).trans
      (Equiv.prodCongr (Equiv.refl _) (Equiv.piCurry (fun i (_ : P i) => Bool))))

/-- Private walls of disjoint blocks can be summed locally before contracting the tree.
    The local factor may depend on any of the shared labels. -/
theorem private_wall_sum [Fintype W] [DecidableEq W] [CommSemiring R]
    {E I : Type} [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
    {P : I → Type} [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
    (layout : W ≃ (E ⊕ Σ i, P i))
    (table : (E → Bool) → (i : I) → (P i → Bool) → R) :
    (∑ a : W → Bool, let p := splitBlocks layout a
      ∏ i, table p.1 i (p.2 i)) =
    ∑ e : E → Bool, ∏ i, ∑ h : P i → Bool, table e i h := by
  let f : (E → Bool) × ((i : I) → P i → Bool) → R :=
    fun p => ∏ i, table p.1 i (p.2 i)
  change ∑ a, f (splitBlocks layout a) = _
  rw [(splitBlocks layout).sum_comp f, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl (fun e _ => (Fintype.prod_sum (table e)).symm)

end D5.S3.Geometry.AngularReadouts.WallTreeEncoding
