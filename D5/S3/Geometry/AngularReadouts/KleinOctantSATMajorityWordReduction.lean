/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATMajorityWordReduction
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATMajorityWordReduction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Total word map for strict-majority CNF, including malformed inputs. Count the selector formula overhead exactly and bound the actual paired output in the original input bit length. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATMajorityFileGap

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATMajorityWordReduction
open Complexity
open SAT (CNF Clause encode encodeClause)
open SATBounds (encodeClause_cons_length encode_cons_length)
open KleinOctantSATMajoritySelector (formula guardClause shift)
open KleinOctantSATMajorityDirectory (retag scan target)
open KleinOctantSATFirstTruePairReadout (positive)
open KleinOctantSATFirstTrueBijection (Sat)
open KleinOctantSATClauseFreeVariables (Var)
set_option autoImplicit false

private theorem shifted_size (c : Clause) : (encodeClause (c.map shift)).length=(encodeClause c).length+2*c.length := by
  induction c with
  | nil => rfl
  | cons l c ih => simp only [List.map_cons,encodeClause_cons_length,shift,List.length_cons,ih]; omega

theorem selector_bits (f : CNF) : (encode (formula f)).length=
    (encode f).length+3*f.length+2*f.flatten.length+9 := by
  have chunk (c : Clause) : (encodeClause (guardClause c)).length=3+(encodeClause c).length+2*c.length := by
    rw [guardClause,encodeClause_cons_length,shifted_size]; change 3+_= _; omega
  have each : (encode (f.map guardClause)).length=(encode f).length+3*f.length+2*f.flatten.length := by
    induction f with
    | nil => rfl
    | cons c f ih =>
      simp only [List.map_cons,encode_cons_length,List.length_cons,List.flatten_cons,List.length_append,ih,chunk]
      omega
  rw [formula,encode_cons_length,each]
  change 8+1+_=_
  omega

theorem retag_size (n : ℕ) (w : Word) : (scan n w).length≤n+w.length := by
  induction w generalizing n with
  | nil => simp [scan]
  | cons b w ih =>
    cases b with
    | true => simpa only [scan,List.length_cons,show n+(w.length+1)=(n+1)+w.length by omega] using ih (n+1)
    | false =>
      have h := ih 0
      have le : retag n≤n := by unfold retag; split_ifs <;> omega
      simp only [scan,List.length_append,SATBounds.writeNat_length,List.length_cons]
      omega

def language (w : Word) : Prop := ∃ f,SAT.decode w=some f ∧ 2^Fintype.card (Var f)<2*Fintype.card (Sat f)
def transform (w : Word) := ((SAT.decode w).map (fun f => target (encode (formula f)))).getD []

theorem decision (w : Word) : language w ↔ positive (transform w) := by
  cases h : SAT.decode w with
  | none => simp [language,transform,h,positive,KleinOctantSATFirstTruePairReadout.interpret,StackPair.decodePair,SAT.readNat]
  | some f => simp [language,transform,h,KleinOctantSATMajorityFileGap.strictly_positive]

theorem output_bits (w : Word) : (transform w).length≤938000*(4*w.length+10)^4 := by
  cases h : SAT.decode w with
  | none => simp [transform,h]
  | some f =>
    obtain rfl := KleinOctantListCodec.decode_iff.mp h
    let g := formula f
    have cost := KleinOctantSATFirstTruePairReadout.pair_bits (encode g)
    have shrink : (target (encode g)).length≤(KleinOctantSATFirstTruePairReadout.pair (encode g)).length := by
      rw [target,KleinOctantSATFirstTrueSourceReduction.actual_pair,KleinOctantSATFirstTrueMeshEmitter.actual_pair]
      unfold KleinOctantSATFirstTruePairReadout.pair
      rw [StackPair.decodePair_pairWords]
      simp only [pairWords_length]
      have h := retag_size 0 (KleinOctantSATFirstTrueTotalProjection.output (encode g))
      omega
    have rows := KleinOctantSATClauseQuotaReduction.counts f
    rw [KleinOctantSATFirstTrueVertexNumbers.flatten_count] at rows
    have size : (encode g).length+1≤4*(encode f).length+10 := by
      rw [selector_bits]; omega
    simp only [transform,SAT.decode_encode,Option.map_some,Option.getD_some]
    exact shrink.trans (cost.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left size 4)))

end D5.S3.Geometry.AngularReadouts.KleinOctantSATMajorityWordReduction
