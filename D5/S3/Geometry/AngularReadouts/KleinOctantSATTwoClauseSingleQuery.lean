/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATTwoClauseSingleQuery
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATTwoClauseSingleQuery
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Obtain the permanent of a rational matrix from one nonnegative integer-weight query on the fixed two-clause file pair for its order. Give explicit binary input, answer and denominator bounds. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATTwoClauseResidueBounds
import D5.S3.Geometry.AngularReadouts.KleinOctantSATRationalBoardClearing

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATTwoClauseSingleQuery
open Complexity Finset ThreeLiteralRookClauses
open KleinOctantSATTwoClauseResidue (partition signed residue center)
open KleinOctantSATTwoClauseResidueBounds (slots exponent modulus radius)
open KleinOctantSATRationalBoardClearing (inputBits denominator cleared)
open KleinOctantSATFirstTrueTwoClausePermanent (board)
open KleinOctantSATFirstTrueTwoClauseGraph (vertex)
open KleinOctantSATFirstTrueCircuit (Label)
open KleinOctantSATFirstTruePairReadout (Weights interpret)
open DiagonalSlotRooks (boardEdges)
set_option autoImplicit false
variable {k : ℕ}

def external (w : Fin (slots k) → ℤ) : Weights := fun i b =>
  if h : i<slots k then if b then (w ⟨i,h⟩ : ℚ) else 1 else 1

theorem evaluate (w : Fin (slots k) → ℤ) :
    interpret (external w) (KleinOctantSATFirstTrueSourceReduction.target (SAT.encode (board k)))=some (partition w : ℚ) := by
  rw [KleinOctantSATFirstTrueSourceReduction.weighted,KleinOctantSATTwoClauseResidue.partition_cast]
  apply congrArg some
  have atVar (p : Label (board k)) : external w p.1.val p.2 =
      if p.2 then (w ((vertex (boardEdges k)).symm p.1) : ℚ) else 1 := by
    obtain ⟨i,hi⟩ := (vertex (boardEdges k)).surjective p.1
    rw [←hi,Equiv.symm_apply_apply]
    change external w i.val p.2=_
    simp [external,i.isLt]
  simp only [atVar]
  exact KleinOctantSATFirstTrueTwoClauseGraph.weighted (boardEdges k) (fun i => (w i : ℚ))

def query (A : Matrix (Fin k) (Fin k) ℚ) := residue (modulus k (inputBits A)) (signed (cleared A))
def decode (A : Matrix (Fin k) (Fin k) ℚ) (answer : ℤ) : ℚ :=
  (center (radius k (inputBits A)) answer : ℚ)/denominator A

theorem decode_query (A : Matrix (Fin k) (Fin k) ℚ) : decode A (partition (query A))=A.permanent := by
  let b := inputBits A
  let C := cleared A
  have h := KleinOctantSATTwoClauseResidueBounds.partition_bound (signed C) b
    (KleinOctantSATTwoClauseResidueBounds.signed_bound C b (KleinOctantSATRationalBoardClearing.entry_bound A))
  rw [KleinOctantSATTwoClauseResidue.partition_signed] at h
  have decoded := KleinOctantSATTwoClauseResidue.recover C (radius k b) (by omega) (by omega)
  change (center (radius k b) (partition (residue (2*(radius k b : ℤ)+1) (signed C))) : ℚ)/denominator A=A.permanent
  rw [decoded,KleinOctantSATRationalBoardClearing.permanent]
  exact mul_div_cancel_right₀ _ (by exact_mod_cast (KleinOctantSATRationalBoardClearing.denominator_pos A).ne')

theorem single_query (A : Matrix (Fin k) (Fin k) ℚ) : let b := inputBits A
    (∀ s, 0≤query A s ∧ (query A s).natAbs.size≤exponent k b+2) ∧
    (∀ i u, 0≤external (query A) i u) ∧
    (denominator A).size≤b+1 ∧
    ∃ y : ℤ, 0≤y ∧ y.natAbs.size≤exponent k (exponent k b+2)+1 ∧
      interpret (external (query A)) (KleinOctantSATFirstTrueSourceReduction.target (SAT.encode (board k)))=some (y : ℚ) ∧
      decode A y=A.permanent := by
  let b := inputBits A
  have hs := KleinOctantSATTwoClauseResidueBounds.residue_bits (signed (cleared A)) b
  have hy := KleinOctantSATTwoClauseResidueBounds.answer_bits (signed (cleared A)) b
  refine ⟨hs,?_,?_,_,hy.1,hy.2,evaluate _,decode_query _⟩
  · intro i u
    unfold external
    split_ifs with hi yes
    · exact_mod_cast (hs ⟨i,hi⟩).1
    all_goals norm_num
  · apply Nat.size_le.mpr
    have bound := KleinOctantSATRationalBoardClearing.denominator_bound A
    rw [pow_succ]
    have := Nat.two_pow_pos (inputBits A)
    omega

end D5.S3.Geometry.AngularReadouts.KleinOctantSATTwoClauseSingleQuery
