/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueSourceProjection
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueSourceProjection
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Generate the complete rational substitution directory from a single CNF word. Determine marker and occurrence ranges from exact row counts and look up source names only for choice weights. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueRowCounter
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueIndexedDirectory

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueSourceProjection
open Complexity SAT
open KleinOctantSATFirstTrueVertexNumbers (nameList flatten_count sorted_names)
open KleinOctantSATFirstTrueIndexedDirectory (codes codesWith codes_eq directory_length)
open KleinOctantSATFirstTrueIndexedWeights (signedCode)
open KleinOctantSATFirstTrueIndexedLookup (indexFile locate readAddress read_address)
open KleinOctantSATFirstTrueAddressSweep (addresses pack)
open KleinOctantSATFirstTrueProjectionDirectory (entries directory)
open KleinOctantSATFirstTrueRowCounter (countRow count_edges)
open KleinOctantSATFirstTrueSignedTable (table)
open KleinOctantSATFirstTrueSignedFile (mesh polynomial Address)
set_option autoImplicit false

/-- A choice reads its original variable. Literal occurrences have weight one and block markers have weight minus one. -/
def weightCode (ns : List ℕ) (m i : ℕ) :=
  if i<2*ns.length then 3+2*(ns[i/2]?.getD 0)+i%2
  else if i<2*ns.length+m then 1 else 2

theorem weight_code (f : CNF) (i : ℕ) :
    weightCode (nameList f) f.flatten.length i = signedCode (indexFile f) i := by
  let ns := nameList f
  let xs := addresses (f.length+1) f
  have len : xs.length=f.flatten.length := by
    dsimp only [xs]
    rw [KleinOctantSATFirstTrueDirectoryLookup.ordered,List.length_ofFn,flatten_count]
  have parse := KleinOctantSATFirstTrueNameDirectoryMachine.parse f (KleinOctantSATFirstTrueAddressSweep.directory f)
  unfold signedCode locate indexFile
  rw [parse]
  change weightCode ns f.flatten.length i=(match (if i<2*ns.length then (ns[i/2]?).bind
    (fun n => some (Sum.inl (n,decide (i%2=1)))) else (readAddress (i-2*ns.length) (pack xs)).map Sum.inr) with
      | some (.inl (v,b)) => 3+2*v+b.toNat
      | some (.inr _) => 1
      | none => 2)
  by_cases choice : i<2*ns.length
  · have bound : i/2<ns.length := by omega
    simp only [weightCode,choice,ite_true,List.getElem?_eq_getElem bound,Option.getD_some,Option.bind_some]
    by_cases odd : i%2=1
    · simp [odd]
    · simp [odd]; omega
  · simp only [weightCode,choice,ite_false,read_address]
    by_cases occ : i<2*ns.length+f.flatten.length
    · have hi : i-2*ns.length < xs.length := by omega
      rw [ite_eq_left occ,List.getElem?_eq_getElem hi]; rfl
    · have hi : xs.length ≤ i-2*ns.length := by omega
      rw [ite_eq_right occ,List.getElem?_eq_none hi]; rfl

/-- The signed table has one original vertex per occurrence, two per variable, and one marker per block. -/
def sizes (f : CNF) (varCount occurrences : ℕ) :=
  let original := 2*varCount+occurrences
  (original+(varCount+f.length),varCount+(f.map (fun c => (countRow c).1)).sum+original)

theorem sizes_eq (f : CNF) : sizes f (nameList f).length f.flatten.length=
    ((table f).vertices,(table f).rows) := by
  simp [sizes,table,KleinOctantSATFirstTrueTable.table,KleinOctantSATFirstTrueTable.width,
    KleinOctantSATFirstTrueTable.quota,flatten_count,sorted_names,Nat.mul_comm]
  exact (count_edges f).symm

def assemble (f : CNF) : Complexity.Word :=
  let ns := nameList f
  let m := f.flatten.length
  let (v,e) := sizes f ns.length m
  writeValues writeNat (codesWith (weightCode ns m) v e)

/-- Parse one complete source word. Invalid encodings give no directory. -/
def generate (src : Complexity.Word) : Option Complexity.Word := (SAT.decode src).map assemble

theorem assemble_eq (f : CNF) : assemble f=directory f := by
  simp only [assemble,sizes_eq]
  have weights := funext (weight_code f)
  simp only [weights]
  exact congrArg (writeValues writeNat) (codes_eq f)

theorem generate_spec (src out : Complexity.Word) : generate src=some out ↔
    ∃ f : CNF, src=SAT.encode f ∧ out=directory f := by
  constructor
  · intro h
    obtain ⟨f,hf,ho⟩ := Option.map_eq_some_iff.mp h
    exact ⟨f,(KleinOctantSATFormulaGraphWords.decode_iff ..).mp hf,ho.symm.trans (assemble_eq f)⟩
  · rintro ⟨f,rfl,rfl⟩
    simp [generate,assemble_eq]

theorem projection (f : CNF) :
    MvPolynomial.bind₁ (fun p : Address (mesh f) => OmegaMatching.leaf
      ((KleinOctantSATFirstTrueProjectionDirectory.lookup f ((generate (SAT.encode f)).getD []) p).getD (.inr 0)))
      (polynomial (mesh f)) = KleinOctantSATFirstTrueCircuit.modelSum f := by
  simp only [generate,SAT.decode_encode,Option.map_some,Option.getD_some,assemble_eq,
    KleinOctantSATFirstTrueProjectionDirectory.lookup_directory]
  exact KleinOctantSATFirstTrueSignedFile.projection f

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueSourceProjection
