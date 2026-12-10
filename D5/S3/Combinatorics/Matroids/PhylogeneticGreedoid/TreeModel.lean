/- GID: D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/TreeModel
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Matroids/PhylogeneticGreedoid/TreeModel
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Selected leaves, edge concavity, phylogenetic score and graded recursive matrices. -/

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MonoidAlgebra.MapDomain

section

set_option autoImplicit false

open scoped BigOperators
open Finset

namespace D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid

/-- A leaf records membership in the ambient selected set X. Each edge carries
its original score function, indexed by its child. -/
inductive Tree (Γ : Type*) where
  | leaf (selected : Bool)
  | node (d : ℕ) (child : Fin d → Tree Γ) (φ : Fin d → ℕ → Γ)

namespace Tree

variable {Γ : Type*}

def size : Tree Γ → ℕ
  | .leaf selected => if selected then 1 else 0
  | .node _ child _ => ∑ i, (child i).size

/-- The columns are numbered in depth-first leaf order. The disjoint sum
separates the variables of a node from those in every child subtree. -/
def Vars : Tree Γ → Type
  | .leaf _ => PEmpty
  | .node _ child _ =>
    (Fin (∑ i, (child i).size) × Fin (∑ i, (child i).size)) ⊕
      (Σ i, (child i).Vars)

def Concave [Sub Γ] [Preorder Γ] : Tree Γ → Prop
  | .leaf _ => True
  | .node _ child φ =>
    ∀ i, (child i).Concave ∧
      Monotone (fun j : Fin (child i).size => φ i j.val - φ i (j.val + 1))

noncomputable def childColumns {d : ℕ} (child : Fin d → Tree Γ)
    (s : Finset (Fin (∑ i, (child i).size))) (i : Fin d) :
    Finset (Fin (child i).size) :=
  univ.filter fun j => finSigmaFinEquiv ⟨i, j⟩ ∈ s

/-- Negative score after subtracting the zero-count value of each edge. -/
noncomputable def exponent [AddCommGroup Γ] :
    (t : Tree Γ) → Finset (Fin t.size) → Γ
  | .leaf _, _ => 0
  | .node _ child φ, s =>
    ∑ i, ((child i).exponent (childColumns child s i) +
      (φ i 0 - φ i (childColumns child s i).card))

/-- The unnormalized phylogenetic score, summing the original edge values. -/
noncomputable def score [AddCommGroup Γ] :
    (t : Tree Γ) → Finset (Fin t.size) → Γ
  | .leaf _, _ => 0
  | .node _ child φ, s =>
    ∑ i, ((child i).score (childColumns child s i) +
      φ i (childColumns child s i).card)

/-- Exponents reverse the original score after a single constant shift. -/
theorem exponent_eq_score_empty_sub_score [AddCommGroup Γ]
    (t : Tree Γ) (s : Finset (Fin t.size)) :
    t.exponent s = t.score ∅ - t.score s := by
  induction t with
  | leaf selected => simp [exponent, score]
  | node d child φ ih =>
    have hz (i : Fin d) : childColumns child ∅ i = ∅ := by
      ext j
      simp [childColumns]
    rw [exponent, score, score, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    let S : Finset (Fin (∑ j, (child j).size)) := s
    change (child i).exponent (childColumns child S i) +
      (φ i 0 - φ i (childColumns child S i).card) =
      (child i).score (childColumns child ∅ i) + φ i (childColumns child ∅ i).card -
        ((child i).score (childColumns child S i) + φ i (childColumns child S i).card)
    rw [hz i, ih i]
    simp only [Finset.card_empty]
    abel

variable (R : Type*) [CommRing R] [AddCommGroup Γ]

/-- The recursive matrix of §4 with a fresh indeterminate in each entry of U.
The coefficient ring is the group algebra in the edge exponents. -/
noncomputable def matrix :
    (t : Tree Γ) → Matrix (Fin t.size) (Fin t.size) (AddMonoidAlgebra (MvPolynomial t.Vars R) Γ)
  | .leaf _ => 1
  | .node _ child φ =>
    let U : Matrix (Fin (∑ i, (child i).size)) (Fin (∑ i, (child i).size))
        (AddMonoidAlgebra (MvPolynomial (Tree.node _ child φ).Vars R) Γ) :=
      Matrix.of fun i j => AddMonoidAlgebra.single 0 (MvPolynomial.X (Sum.inl (i, j)))
    let B : Matrix (Σ i, Fin (child i).size) (Σ i, Fin (child i).size)
        (AddMonoidAlgebra (MvPolynomial (Tree.node _ child φ).Vars R) Γ) :=
      Matrix.blockDiagonal' fun i =>
        Matrix.diagonal (fun j : Fin (child i).size =>
          AddMonoidAlgebra.single (φ i j.val - φ i (j.val + 1)) 1) *
        (matrix (child i)).map
          (AddMonoidAlgebra.mapRingHom Γ
            (MvPolynomial.rename (R := R) (fun x : (child i).Vars => Sum.inr ⟨i, x⟩)).toRingHom)
    U * B.submatrix finSigmaFinEquiv.symm finSigmaFinEquiv.symm

variable [LinearOrder Γ]

/-- Strengthen the order claim with the two properties used by finite grids. -/
def MinorLeadingCoefficients (t : Tree Γ) : Prop :=
  ∀ (k : ℕ) (u v : Fin k ↪o Fin t.size),
    let s := univ.map v.toEmbedding
    let p := ((t.matrix R).submatrix u v).det
    let e := t.exponent s
    (∀ a < e, p.coeff a = 0) ∧
    (∃ m : t.Vars →₀ ℕ, (p.coeff e).coeff m = 1) ∧
    (∀ x : t.Vars, (p.coeff e).degreeOf x ≤ 1)

end Tree

/-- The unbounded finite-tree claim for the generic version of Proposition 4.1. -/
def RecursiveMinorTheorem (R Γ : Type*) [Field R] [AddCommGroup Γ]
    [LinearOrder Γ] [IsOrderedAddMonoid Γ] : Prop :=
  ∀ t : Tree Γ, t.Concave → t.MinorLeadingCoefficients R

end D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid

end
