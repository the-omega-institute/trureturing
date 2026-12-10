/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATMajorityDirectory
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATMajorityDirectory
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Rewrite unary field four as field two in the physical weight directory. Unit evaluation of the rewritten face file assigns minus one precisely to the true choice of source variable zero. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATSignedSourceHardness

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATMajorityDirectory
open Complexity MvPolynomial
open SAT (CNF encode writeNat writeValues)
open KleinOctantSATFirstTruePairReadout (interpret value Weights)
open KleinOctantSATFirstTrueSignedFile (word mesh polynomial)
open KleinOctantSATFirstTrueProjectionDirectory (directory entries)
open KleinOctantSATFirstTrueCircuit (modelSum Label)
set_option autoImplicit false

def retag (k : ℕ) := if k=4 then 2 else k

def scan (pending : ℕ) : Word → Word
  | [] => List.replicate pending true
  | true::w => scan (pending+1) w
  | false::w => writeNat (retag pending) ++ scan 0 w

private theorem field (k n : ℕ) (w : Word) :
    scan n (writeNat k++w)=writeNat (retag (n+k))++scan 0 w := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simpa only [writeNat,List.cons_append,scan,show n+1+k=n+(k+1) by omega] using ih (n+1)

theorem fields (ks : List ℕ) : scan 0 (writeValues writeNat ks)=writeValues writeNat (ks.map retag) := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp only [writeValues,List.map_cons,field,Nat.zero_add,ih]

def signWeight (v : ℕ) (b : Bool) : ℚ := if v=0 ∧ b=true then -1 else 1

theorem decoded_value (k : ℕ) : value (fun _ _ => 1) (retag k)=value signWeight k := by
  by_cases h : k=4
  · subst k; decide
  by_cases h0 : k=0
  · subst k; decide
  by_cases h1 : k=1
  · subst k; decide
  by_cases h2 : k=2
  · subst k; decide
  simp [retag,value,signWeight,h,h0,h1,h2]
  omega

def target (w : Word) := match StackPair.decodePair (KleinOctantSATFirstTrueSourceReduction.target w) with
  | some (faces,weights) => pairWords faces (scan 0 weights)
  | none => []

private theorem parsed (t : KleinOctantSATAxisTableWords.Table 3) (faces : Word)
    (ok : KleinOctantSATAxisTableWords.parse 3 faces=some t) (ks : List ℕ) (len : ks.length=t.vertices*3)
    (x : Weights) : interpret x (pairWords faces (writeValues writeNat ks))=
      some (MvPolynomial.eval (fun p => value x ((ks[(finProdFinEquiv p).val]?).getD 0)) (polynomial t)) := by
  have read := SAT.readMany_writeValues SAT.readNat writeNat SAT.readNat_writeNat ks []
  rw [len,List.append_nil] at read
  simp [interpret,StackPair.decodePair_pairWords,ok,read]

theorem retagged (t : KleinOctantSATAxisTableWords.Table 3) (faces : Word)
    (ok : KleinOctantSATAxisTableWords.parse 3 faces=some t) (ks : List ℕ) (len : ks.length=t.vertices*3) :
    interpret (fun _ _ => 1) (pairWords faces (scan 0 (writeValues writeNat ks)))=
      interpret signWeight (pairWords faces (writeValues writeNat ks)) := by
  rw [fields,parsed t faces ok _ (by simpa only [List.length_map] using len),parsed t faces ok ks len]
  apply congrArg (fun g => some (MvPolynomial.eval g (polynomial t)))
  funext p
  rw [List.getElem?_map]
  cases ks[(finProdFinEquiv p).val]? with
  | none => rfl
  | some k => exact decoded_value k

private theorem paired (f : CNF) : KleinOctantSATFirstTrueSourceReduction.target (encode f)=
    pairWords (word f) (directory f) := by
  rw [KleinOctantSATFirstTrueSourceReduction.actual_pair,KleinOctantSATFirstTrueMeshEmitter.actual_pair]
  simp only [KleinOctantSATFirstTruePairReadout.pair,KleinOctantSATFirstTruePairReadout.faces,
    SAT.decode_encode,Option.map_some,Option.getD_some,KleinOctantSATFirstTrueTapeReadout.valid_output]

theorem weighted (f : CNF) : interpret (fun _ _ => 1) (target (encode f))=
    some (MvPolynomial.eval (fun v : Label f => signWeight v.1.val v.2) (modelSum f)) := by
  rw [target,paired,StackPair.decodePair_pairWords]
  exact (retagged (mesh f) (word f) (KleinOctantSATFirstTrueSignedFile.file_spec f).1
    (entries f) List.length_ofFn).trans (KleinOctantSATFirstTruePairReadout.evaluated f signWeight)

end D5.S3.Geometry.AngularReadouts.KleinOctantSATMajorityDirectory
