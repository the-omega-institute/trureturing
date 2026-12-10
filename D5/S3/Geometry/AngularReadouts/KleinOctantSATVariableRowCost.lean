/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATVariableRowCost
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATVariableRowCost
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Bound every variable-choice row by nine times the original CNF bits plus five times the output bits plus one. Obtain a uniform quadratic step bound for valid vertex numbers. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATVariableRowWriter

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATVariableRowCost
open Complexity
open SAT (CNF Clause Literal encode encodeClause encodeLiteral writeValues)
open KleinOctantSATFirstTrueMixedFlags (targets flags)
open KleinOctantSATMixedClauseWriter (words within finalFlag)
open KleinOctantSATFirstTrueVariableRows (row)
open KleinOctantSATFirstTrueConflictSuffix (cut)
open KleinOctantSATFormulaGraphWords (edgeBits)
set_option autoImplicit false

private theorem inner (c : Clause) (x j v : ℕ) (b seen : Bool) :
    within x j v b seen c≤9*(writeValues encodeLiteral c).length+
      5*(words x j (KleinOctantSATFirstTrueMixedFlags.clause v b seen c)).length+2 := by
  induction c generalizing j seen with
  | nil => simp [within,writeValues,words,targets,KleinOctantSATFirstTrueMixedFlags.clause]
  | cons l c ih =>
    let same := decide (l=⟨v,b⟩)
    let opp := decide (l=⟨v,!b⟩)
    let tail := KleinOctantSATFirstTrueMixedFlags.clause v b (seen || same) c
    have rest := ih (j+1) (seen || same)
    change within x (j+1) v b (seen || same) c≤9*(writeValues encodeLiteral c).length+5*(words x (j+1) tail).length+2 at rest
    let take := seen || opp
    have size : (words x j (take::tail)).length=(if take then x+j+2 else 0)+(words x (j+1) tail).length := by
      cases take <;> simp [words,targets,edgeBits]; omega
    have bit : (!seen && same).toNat≤1 := by cases (!seen && same) <;> decide
    have low := Nat.min_le_left l.var v
    simp only [within,writeValues,List.length_append,SATBounds.encodeLiteral_length,KleinOctantSATFirstTrueMixedFlags.clause,
      KleinOctantSATMixedLiteralWriter.ticks,KleinOctantSATMixedCellAction.ticks]
    change 2+(l.var+4*min l.var v+6+(2+(!seen && same).toNat+(if take then 5*x+5*j+13 else 1)+2))+
      within x (j+1) v b (seen || same) c+1≤9*(l.var+2+(writeValues encodeLiteral c).length)+
      5*(words x j (take::tail)).length+2
    rw [size]
    split <;> omega

private theorem locals (c : Clause) (x j v : ℕ) (b : Bool) : KleinOctantSATMixedClauseWriter.ticks x j v b c≤
    9*(encodeClause c).length+5*(words x j (KleinOctantSATFirstTrueMixedFlags.clause v b false c)).length := by
  have h := inner c x j v b false
  have bit : (finalFlag v b false c).toNat≤1 := by cases finalFlag v b false c <;> decide
  simp only [KleinOctantSATMixedClauseWriter.ticks,encodeClause,SAT.writeList,List.length_append,SATBounds.writeNat_length]
  omega

private theorem body (f : CNF) (x j v : ℕ) (b : Bool) :
    KleinOctantSATMixedSourceWriter.bodyTime x j v b f≤9*(writeValues encodeClause f).length+
      5*(words x j (flags v b f)).length+f.length+2 := by
  induction f generalizing j with
  | nil => simp [KleinOctantSATMixedSourceWriter.bodyTime,writeValues,flags,words,targets]
  | cons c f ih =>
    have h := locals c x j v b
    have rest := ih (j+c.length)
    simp only [KleinOctantSATMixedSourceWriter.bodyTime,writeValues,List.length_append,List.length_cons,
      flags,List.flatMap_cons,KleinOctantSATMixedClauseWriter.words_append,KleinOctantSATFirstTrueMixedFlags.clause_length] at rest ⊢
    omega

theorem output_bound (f : CNF) (x v : ℕ) (b : Bool) : KleinOctantSATVariableRowWriter.ticks f x v b≤
    9*(encode f).length+5*((row f x v b).flatMap edgeBits).length+1 := by
  have h := body f x (cut f) v b
  have lead : KleinOctantSATVariableRowWriter.leadTime x b=5*(KleinOctantSATVariableRowWriter.leadBits x b).length+1 := by
    cases b <;> simp [KleinOctantSATVariableRowWriter.leadTime,KleinOctantSATVariableRowWriter.leadBits,edgeBits]; omega
  rw [KleinOctantSATVariableRowWriter.ticks,lead,KleinOctantSATVariableRowWriter.row_bits]
  simp only [KleinOctantSATMixedSourceWriter.ticks,List.length_append,encode,SAT.writeList,SATBounds.writeNat_length]
  omega

private theorem length_words (x j : ℕ) (bs : List Bool) :
    (words x j bs).length≤bs.length*(x+j+bs.length+2) := by
  induction bs generalizing j with
  | nil => simp [words,targets]
  | cons b bs ih =>
    have h := ih (j+1)
    cases b <;> simp [words,targets,edgeBits] at h ⊢ <;> nlinarith only [h]

theorem source_bound (f : CNF) (x v : ℕ) (b : Bool) (hx : x<cut f) :
    let L := (encode f).length
    KleinOctantSATVariableRowWriter.ticks f x v b≤40*(L+1)^2 := by
  let L := (encode f).length
  let m := f.flatten.length
  have count := KleinOctantSATClauseQuotaReduction.counts f
  rw [KleinOctantSATFirstTrueVertexNumbers.flatten_count] at count
  change f.length+m≤L at count
  have dn : (KleinOctantSATFirstTrueVertexNumbers.nameList f).length≤L :=
    (List.length_filter_le ..).trans_eq List.length_range
  have cutBound : cut f≤2*L := by unfold cut; omega
  have len := length_words x (cut f) (flags v b f)
  rw [KleinOctantSATFirstTrueMixedFlags.flags_length] at len
  have top : (KleinOctantSATVariableRowWriter.leadBits x b).length≤2*x+3 := by
    cases b <;> simp [KleinOctantSATVariableRowWriter.leadBits,edgeBits]; omega
  have bound := output_bound f x v b
  rw [KleinOctantSATVariableRowWriter.row_bits,List.length_append] at bound
  have mul := Nat.mul_le_mul (show m≤L by omega) (show x+cut f+m+2≤5*L+2 by omega)
  change (words x (cut f) (flags v b f)).length ≤ m*(x+cut f+m+2) at len
  change _≤9*L+_+1 at bound
  nlinarith only [bound,len,top,mul,hx,cutBound,Nat.zero_le L,Nat.zero_le (L^2)]

end D5.S3.Geometry.AngularReadouts.KleinOctantSATVariableRowCost
