/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueTwoClausePermanent
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueTwoClausePermanent
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A family of satisfiable two-literal CNFs projects its signed model polynomials and its serialized mesh readouts onto the generic rational permanent. Bound source bits and transfer division-free circuit size without overhead. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueTwoClauseGraph
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueMeshEmitter

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueTwoClausePermanent
open Complexity SAT MvPolynomial
open KleinOctantSATFirstTrueTwoClauseGraph (formula vertex lengths)
open KleinOctantSATFirstTrueCircuit (Label modelSum)
open ThreeLiteralRookClauses (Area)
open DiagonalSlotRooks (boardEdges)
open ThreeLiteralReverseProjection (substitution)
set_option autoImplicit false

abbrev board (k : ℕ) := formula (boardEdges k)
abbrev Cell (k : ℕ) := Fin k × Fin k

theorem resources (k : ℕ) : let n := k*k+k; let m := 2*k^3+k^2
    (board k).length≤n+m ∧ (encode (board k)).length≤1+(2*n+8)*(n+m) ∧
    (∀ c∈board k, c.length=2) ∧ Satisfiable (board k) := by
  obtain ⟨rows,bits⟩ := lengths (boardEdges k)
  have e := DiagonalSlotRooks.board_edge_bound k
  exact ⟨rows.le.trans (Nat.add_le_add_left e _),
    bits.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left e _)) _),
    fun _ h => KleinOctantSATFirstTrueTwoClauseGraph.width _ h,
    KleinOctantSATFirstTrueTwoClauseGraph.satisfiable _⟩

def weights {R : Type*} [CommRing R] {k : ℕ} (A : Matrix (Fin k) (Fin k) R) (p : Label (board k)) : R :=
  if p.2 then substitution A ((vertex (boardEdges k)).symm p.1) else 1

theorem permanent {R : Type*} [CommRing R] [Algebra ℚ R] {k : ℕ} (A : Matrix (Fin k) (Fin k) R) :
    aeval (weights A) (modelSum (board k))=A.permanent :=
  (KleinOctantSATFirstTrueTwoClauseGraph.weighted (boardEdges k) (substitution A)).trans
    (DiagonalSlotRooks.independent_permanent A)

def replacement (k : ℕ) (p : Label (board k)) : Cell k ⊕ ℚ :=
  if p.2 then (finSumFinEquiv.symm ((vertex (boardEdges k)).symm p.1)).elim
    (fun i => .inl (finProdFinEquiv.symm i)) (fun _ => .inr (-1)) else .inr 1

theorem projection (k : ℕ) :
    bind₁ (OmegaMatching.leaf ∘ replacement k) (modelSum (board k))=Statement.perm ℚ k := by
  let A : Matrix (Fin k) (Fin k) (MvPolynomial (Cell k) ℚ) := Matrix.of fun i j => X (i,j)
  have leaf : OmegaMatching.leaf ∘ replacement k=weights A := by
    funext p
    unfold Function.comp replacement weights
    split
    · unfold substitution
      cases finSumFinEquiv.symm ((vertex (boardEdges k)).symm p.1) <;>
        simp [ThreeLiteralReverseProjection.unflatten,A,OmegaMatching.leaf]
    · simp [OmegaMatching.leaf]
  rw [leaf,←aeval_eq_bind₁,permanent]
  simp only [A,Statement.perm,Matrix.permanent,Matrix.of_apply]

theorem transfer {k s : ℕ} (h : Statement.Computes (modelSum (board k)) s) :
    Statement.Computes (Statement.perm ℚ k) s := by
  rw [←projection]
  exact OmegaMatching.computes_project _ h

theorem mesh_transfer {k s : ℕ} (h : Statement.Computes
    (KleinOctantSATFirstTrueSignedFile.polynomial (KleinOctantSATFirstTrueSignedFile.mesh (board k))) s) :
    Statement.Computes (Statement.perm ℚ k) s := transfer (KleinOctantSATFirstTrueSignedFile.same_budget _ h)

def rawWeights {k : ℕ} (A : Matrix (Fin k) (Fin k) ℚ) (i : ℕ) (b : Bool) : ℚ :=
  if h : i<Area k+k then if b then substitution A ⟨i,h⟩ else 1 else 0

theorem readout {k : ℕ} (A : Matrix (Fin k) (Fin k) ℚ) :
    KleinOctantSATFirstTruePairReadout.interpret (rawWeights A)
      (KleinOctantSATFirstTrueMeshEmitter.target (encode (board k)))=some A.permanent := by
  rw [KleinOctantSATFirstTrueMeshEmitter.weighted]
  apply congrArg some
  have eq : (fun p : Label (board k) => rawWeights A p.1.val p.2)=weights A := by
    funext p
    simp only [rawWeights,dite_eq_left ((KleinOctantSATFirstTrueTwoClauseGraph.name_iff _ _).mp p.1.property)]
    rfl
  rw [eq]
  exact permanent A

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueTwoClausePermanent
