/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATPathGraphCircuit
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATPathGraphCircuit
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A variable-or-constant substitution on the paired path graph computes the independence polynomial, and the marked rook graph specializes it further to the rational permanent at the same division-free circuit budget. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATPathIndependentProjection
import D5.S3.Geometry.AngularReadouts.KleinOctantSATBipyramidProjection
import D5.S3.Geometry.AngularReadouts.DiagonalSlotRooks

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATPathGraphCircuit
open Finset MvPolynomial KleinOctantSATSharedAxisFaces KleinOctantSATPathIndependentEncoding
open KleinOctantSATPinnedPathWeights (MeshVertex unary)
open KleinOctantSATPathIndependentProjection (activity partition)
open scoped Classical
set_option autoImplicit false
variable {V E I : Type} [Fintype V] [Fintype E] (d : E → V × V)
abbrev G := KleinOctantSATAxisListPalette.graph (KleinOctantSATSharedPathWitnesses.edges (ends d))
  (KleinOctantSATSharedPathWitnesses.bans (orient (V:=V) (E:=E)))
noncomputable abbrev P := KleinOctantSATBipyramidProjection.polynomial (G d)

def leaf (w : V → I ⊕ ℚ) (p : MeshVertex (V ⊕ V) (Path V E) × Axis) : I ⊕ ℚ :=
  match p.1 with
  | .inl (.inl (.inl (.inl v))) => if p.2=0 then .inr 0 else if p.2=1 then w v else .inr 1
  | .inl (.inl (.inl (.inr _))) => if p.2=1 then .inr 0 else .inr 1
  | .inl (.inr c) => if p.2=c then .inr 1 else .inr 0
  | _ => .inr 1

omit [Fintype V] [Fintype E] in
private theorem leaf_value (w : V → I ⊕ ℚ) (x : MeshVertex (V ⊕ V) (Path V E)) (a : Axis) :
    OmegaMatching.leaf (leaf w (x,a)) = unary (activity (OmegaMatching.leaf ∘ w)) x a := by
  rcases x with (((v|v)|_)|c)|_
  · fin_cases a <;> simp [leaf,activity,unary,OmegaMatching.leaf]
  · fin_cases a <;> simp [leaf,activity,unary,OmegaMatching.leaf]
  · simp [leaf,unary,OmegaMatching.leaf]
  · by_cases h : a=c <;> simp [leaf,unary,OmegaMatching.leaf,h]
  · simp [leaf,unary,OmegaMatching.leaf]

theorem project (w : V → I ⊕ ℚ) :
    bind₁ (OmegaMatching.leaf ∘ leaf w) (P d) =
      ∑ a : {a : V → Bool // Independent d a}, ∏ v, if a.val v then OmegaMatching.leaf (w v) else 1 := by
  apply Eq.trans _ (KleinOctantSATPathIndependentProjection.project d (OmegaMatching.leaf ∘ w))
  simp only [P,KleinOctantSATBipyramidProjection.polynomial,partition,map_sum,map_prod,bind₁_X_right,
    Function.comp_apply,leaf_value]
  congr 1
  ext; simp

theorem same_budget (w : V → I ⊕ ℚ) {s : ℕ} (h : Statement.Computes (P d) s) :
    Statement.Computes (∑ a : {a : V → Bool // Independent d a}, ∏ v, if a.val v then OmegaMatching.leaf (w v) else 1) s := by
  simpa only [project] using OmegaMatching.computes_project (leaf w) h

open ThreeLiteralRookClauses (Area)
open DiagonalSlotRooks (boardEdges)
abbrev board (k : ℕ) (e : ↥(boardEdges k)) := e.val

def rookLeaf (k : ℕ) (i : Fin (Area k+k)) : (Fin k × Fin k) ⊕ ℚ :=
  Sum.elim (fun x => Sum.inl (finProdFinEquiv.symm x)) (fun _ => .inr (-1)) (finSumFinEquiv.symm i)

private theorem rook_value (k : ℕ) (i : Fin (Area k+k)) :
    OmegaMatching.leaf (rookLeaf k i)=ThreeLiteralReverseProjection.substitution (fun r c : Fin k => X (r,c)) i := by
  unfold rookLeaf ThreeLiteralReverseProjection.substitution
  cases finSumFinEquiv.symm i <;> simp [OmegaMatching.leaf,ThreeLiteralReverseProjection.unflatten]

theorem permanent (k : ℕ) : bind₁ (OmegaMatching.leaf ∘ leaf (rookLeaf k)) (P (board k))=Statement.perm ℚ k := by
  rw [project]
  simp only [rook_value]
  apply Eq.trans _ (DiagonalSlotRooks.independent_permanent (fun i j : Fin k => X (i,j)))
  rw [Subsingleton.elim (fun x y : Fin (Area k+k) => Classical.propDecidable (x=y)) (instDecidableEqFin _)]
  let eqv := Equiv.subtypeEquivRight (p:=Independent (board k)) (q:=DiagonalSlotRooks.independent (boardEdges k))
    (fun a => ⟨fun h e he => h ⟨e,he⟩,fun h e => h e.val e.property⟩)
  exact Fintype.sum_equiv eqv _ _ (fun _ => rfl)

theorem permanent_budget (k s : ℕ) (h : Statement.Computes (P (board k)) s) :
    Statement.Computes (Statement.perm ℚ k) s := by
  simpa only [permanent] using OmegaMatching.computes_project (leaf (rookLeaf k)) h

end D5.S3.Geometry.AngularReadouts.KleinOctantSATPathGraphCircuit
