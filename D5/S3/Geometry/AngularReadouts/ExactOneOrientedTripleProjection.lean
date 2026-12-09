/- GID: D5/S3/Geometry/AngularReadouts/ExactOneOrientedTripleProjection
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ExactOneOrientedTripleProjection
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A coordinate projection on the oriented-triple support retains an X-to-Y matrix entry and a unit Y-to-X return. Open port chains pass a forced port in each active group. -/
import D5.S3.Geometry.AngularReadouts.ExactOneOrientedTripleCover

namespace D5.S3.Geometry.AngularReadouts.ExactOneOrientedTripleProjection
open ExactOneOrientedTripleCover
set_option autoImplicit false
variable {q : ℕ} {R : Type*} [CommSemiring R]

def triples (q : ℕ) : Input (q*q) q := fun h =>
  let ij : Fin q × Fin q := finProdFinEquiv.symm h
  ![ij.1,ij.2,ij.1]

private def exitEnabled (s : Slot (q*q)) : Bool :=
  let ij : Fin q × Fin q := finProdFinEquiv.symm s.1
  decide (s.2=1 ∨ (s.2=2 ∧ ij.1=ij.2))

private def active (a : Anchor (q*q)) := decide (a.1.2=1 ∨ a.1.2=2)

private def firstExit (a : Anchor (q*q)) :=
  ((ring (triples q) (group (triples q) a.1)).find? (fun b => b.1.2==b.2)) == some a

def entry (X : Matrix (Fin q) (Fin q) R) : Node (q*q) → Node (q*q) → R
  | .inl s,.inl u => if s=u then 1 else 0
  | .inr a,.inl s => if a=parent s ∧ exitEnabled s then 1 else 0
  | .inl s,.inr b =>
    let ij : Fin q × Fin q := finProdFinEquiv.symm s.1
    if s.2=1 ∧ b=arrival s 2 then X ij.1 ij.2
    else if s.2=2 ∧ ij.1=ij.2 ∧ b=arrival s 1 then 1 else 0
  | .inr a,.inr b =>
    if a=b then (if active a && firstExit a then 0 else 1)
    else if active a ∧ next (triples q) a=b ∧ (a.1.2≠a.2 ∨ b.1.2=b.2) then 1 else 0

def weights (X : Matrix (Fin q) (Fin q) R) : Matrix (Fin (size (q*q))) (Fin (size (q*q))) R :=
  fun i j => entry X (number.symm i) (number.symm j)

theorem substitution (X : Matrix (Fin q) (Fin q) R) (i j) :
    weights X i j=0 ∨ weights X i j=1 ∨ ∃ a b, weights X i j=X a b := by
  unfold weights
  cases number.symm i with
  | inl s =>
    cases number.symm j with
    | inl u => simp only [entry]; split <;> simp
    | inr b =>
      dsimp only [entry]
      split
      · exact Or.inr (Or.inr ⟨_,_,rfl⟩)
      · split <;> simp
  | inr a =>
    cases number.symm j with
    | inl s => simp only [entry]; split <;> simp
    | inr b => simp only [entry]; split <;> split <;> simp

end D5.S3.Geometry.AngularReadouts.ExactOneOrientedTripleProjection
