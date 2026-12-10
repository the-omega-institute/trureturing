/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueMeshEmitter
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueMeshEmitter
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Produce the path graph and paired triangle mesh from ordinary numeric lists derived from the source formula. Identify the verified writer stage, its valid-input cost, and the remaining uniform time premise for the signed decision reduction. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATPathNumberedRows
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueNumberedGraph
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTruePairReadout
import D5.S3.Geometry.AngularReadouts.KleinOctantSATBipyramidHardness

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueMeshEmitter
open Complexity StackProgram
open SAT (CNF encode writeNat)
open KleinOctantSATAxisTableWords (file parse Table)
open KleinOctantSATFirstTrueNumberedGraph (rows vertexCount vertex_count row_count)
open KleinOctantSATFirstTrueSignedTable (table)
open KleinOctantSATFirstTrueSignedFile (word)
open KleinOctantSATFirstTrueTotalProjection (output)
set_option autoImplicit false

def expandedRows (f : CNF) :=
  let r := rows f
  KleinOctantSATPathNumberedRows.rows (vertexCount f) r.length (fun i => r[i]?.getD (0,0))

def sites (f : CNF) :=
  let v := vertexCount f
  2*v+2*KleinOctantSATPathGraphFiles.pathCount v (rows f).length+3

def intermediate (f : CNF) := KleinOctantSATFormulaGraphWords.serialize (sites f) (expandedRows f)
abbrev numbered (f : CNF) := KleinOctantSATPathNumberedRows.graph (table f)

private theorem source (f : CNF) (i : ℕ) :
    ((rows f)[i]?).getD (0,0)=KleinOctantSATPathNumberedRows.sourceAt (table f) i := by
  rw [KleinOctantSATFirstTrueNumberedGraph.row_list]
  by_cases h : i<(table f).rows <;>
    simp [KleinOctantSATPathNumberedRows.sourceAt,h,KleinOctantSATFirstTrueNumberedGraph.endpoints]

theorem expanded (f : CNF) : expandedRows f=List.ofFn (fun i : Fin (numbered f).rows =>
    ((numbered f).atIndex i 0 |>.val,(numbered f).atIndex i 1 |>.val)) := by
  simp only [expandedRows,vertex_count,row_count,source,KleinOctantSATPathNumberedRows.row_list]

private theorem sites_eq (f : CNF) : sites f=(numbered f).vertices := by
  rw [sites,vertex_count,row_count]
  change 2*_+2*_+3=_+_+_*2+3
  omega

theorem intermediate_eq (f : CNF) : intermediate f=file (numbered f) := by
  simpa only [intermediate,sites,expandedRows,vertex_count,row_count,source,KleinOctantSATPathNumberedRows.graphFile]
    using KleinOctantSATPathNumberedRows.graph_file (table f)

private def body (base : ℕ) : List (ℕ × ℕ) → Word
  | [] => []
  | (a,b)::es => KleinOctantSATBipyramidBlockWriter.block a b base++body (base+6) es

private theorem body_eq {v n : ℕ} (rs : Fin n → Fin 2 → Fin v) (k : ℕ) :
    body k (List.ofFn fun i => ((rs i 0).val,(rs i 1).val))=KleinOctantSATBipyramidBlockWriter.segment rs k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ,KleinOctantSATBipyramidBlockWriter.segment_succ,body]
    exact congrArg (_++·) (ih (Fin.tail rs) (k+6))

def emitMesh (f : CNF) :=
  let es := expandedRows f
  let u := sites f
  writeNat (u+6*es.length)++writeNat (12*es.length)++body u es

theorem emit_eq (f : CNF) : emitMesh f=word f := by
  let A := numbered f
  change _=file (KleinOctantSATBipyramidFiles.table A)
  rw [KleinOctantSATBipyramidBlockWriter.file_layout,emitMesh,expanded,sites_eq,List.length_ofFn,body_eq]
  simp only [A,Nat.mul_comm 6,Nat.mul_comm 12]

theorem simple (f : CNF) : KleinOctantSATAxisColorReduction.SimpleRows (numbered f) :=
  KleinOctantSATBipyramidNumbering.simple _ _ _ (KleinOctantSATAxisListPalette.loopless _ _
    (KleinOctantSATSharedPathWitnesses.loopless _))

theorem write_run (f : CNF) : ∃ t≤1800*((intermediate f).length+1)^2, ∃ r,
    Exec KleinOctantSATBipyramidFileWriter.writer KleinOctantSATBipyramidFileWriter.writer.start
      (KleinOctantSATBipyramidFileWriter.initial (intermediate f)) t (true,r) ∧ r 0=emitMesh f := by
  rw [intermediate_eq,emit_eq]
  exact KleinOctantSATBipyramidFileWriter.valid_run (numbered f)

def pregraph (w : Word) := ((SAT.decode w).map intermediate).getD []
def target (w : Word) := pairWords (KleinOctantSATBipyramidFiles.reduce (pregraph w)) (output w)

theorem actual_pair (f : CNF) : target (encode f)=KleinOctantSATFirstTruePairReadout.pair (encode f) := by
  have ok := (KleinOctantSATAxisTableWords.parse_iff (file (numbered f)) (numbered f)).mpr rfl
  simp [target,pregraph,intermediate_eq,KleinOctantSATBipyramidFiles.reduce,KleinOctantSATAxisColorReduction.selectGraph,
    ok,simple,KleinOctantSATFirstTruePairReadout.pair,KleinOctantSATFirstTruePairReadout.faces]
  rfl

theorem weighted (f : CNF) (x : KleinOctantSATFirstTruePairReadout.Weights) :
    KleinOctantSATFirstTruePairReadout.interpret x (target (encode f))=some (MvPolynomial.eval
      (fun v : KleinOctantSATFirstTrueCircuit.Label f => x v.1.val v.2) (KleinOctantSATFirstTrueCircuit.modelSum f)) := by
  simpa only [actual_pair,KleinOctantSATFirstTruePairReadout.pair,KleinOctantSATFirstTruePairReadout.faces,
    SAT.decode_encode,Option.map_some,Option.getD_some,KleinOctantSATFirstTrueTapeReadout.valid_output]
    using KleinOctantSATFirstTruePairReadout.evaluated f x

private theorem invalid (w : Word) (h : SAT.decode w=none) :
    KleinOctantSATFirstTruePairReadout.interpret (fun _ _ => 1) (target w)=none := by
  let A := KleinOctantSATBipyramidFiles.table KleinOctantSATAxisColorReduction.clique
  have empty : output w=[] := (KleinOctantSATFirstTrueTapeReadout.empty_iff w).mpr h
  have selected : KleinOctantSATBipyramidFiles.reduce []=file A := rfl
  have parses : parse 3 (file A)=some A := (KleinOctantSATAxisTableWords.parse_iff ..).mpr rfl
  have miss : SAT.readMany SAT.readNat (A.vertices*3) []=none := rfl
  simp [target,pregraph,h,empty,selected,KleinOctantSATFirstTruePairReadout.interpret,parses,miss]

theorem decision (w : Word) : SAT.SAT w ↔ KleinOctantSATFirstTruePairReadout.positive (target w) := by
  cases h : SAT.decode w with
  | none =>
    have no : ¬SAT.SAT w := by rintro ⟨f,rfl,_⟩; simp at h
    simp [no,KleinOctantSATFirstTruePairReadout.positive,invalid w h]
  | some f =>
    obtain rfl := KleinOctantListCodec.decode_iff.mp h
    rw [actual_pair]
    exact KleinOctantSATFirstTruePairReadout.correct _

theorem reduction_of_pregraph (hw : PolyTime pregraph) : PolyRed SAT.SAT KleinOctantSATFirstTruePairReadout.positive :=
  ⟨target,TransducerPair.polyTime_pair (polyTime_comp KleinOctantSATBipyramidHardness.reduce_polytime hw)
    KleinOctantSATFirstTrueTotalProjection.polyTime,decision⟩

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueMeshEmitter
