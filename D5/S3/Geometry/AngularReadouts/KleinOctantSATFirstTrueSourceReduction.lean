/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueSourceReduction
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueSourceReduction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Reduce the remaining machine-time hypothesis for the weighted paired-face language to emitting the original ordered conflict and marker table from a raw CNF word. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATPathGraphTransducer

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueSourceReduction
open Complexity
open SAT (CNF encode decode readMany readNat)
open KleinOctantSATAxisTableWords (Table file parse parse_iff)
open KleinOctantSATAxisColorReduction (SimpleRows selectGraph)
open KleinOctantSATFirstTrueSignedTable (original marker label table)
open KleinOctantSATFirstTrueNumberedGraph (vertexCount rows)
open KleinOctantSATFirstTrueMeshEmitter (intermediate)
open KleinOctantSATFirstTrueTotalProjection (output)
open KleinOctantSATFirstTruePairReadout (interpret positive Weights)
set_option autoImplicit false

theorem simple (f : CNF) : SimpleRows (table f) := by
  intro i
  obtain ⟨e,rfl⟩ := finSumFinEquiv.surjective i
  have eq := KleinOctantSATFirstTrueSignedTable.row f e
  rcases e with j|j
  · let z := (KleinOctantSATFirstTrueTable.edges f).get j
    have mem : z∈KleinOctantSATFirstTrueTable.edges f := List.get_mem ..
    have lt := ((KleinOctantSATFirstTrueTable.edge_iff f z.1 z.2).mp mem).1
    intro h
    have same : (KleinOctantSATPathGraphFiles.endpoints (table f) (finSumFinEquiv (.inl j))).1=
        (KleinOctantSATPathGraphFiles.endpoints (table f) (finSumFinEquiv (.inl j))).2 := h
    rw [eq] at same
    change original f z.1=original f z.2 at same
    exact (ne_of_lt lt) ((KleinOctantSATFirstTrueTable.number f).symm.injective (Sum.inl.inj ((label f).injective same)))
  · intro h
    have same : (KleinOctantSATPathGraphFiles.endpoints (table f) (finSumFinEquiv (.inr j))).1=
        (KleinOctantSATPathGraphFiles.endpoints (table f) (finSumFinEquiv (.inr j))).2 := h
    rw [eq] at same
    have absurd := (label f).injective same
    cases absurd

def sourceFile (f : CNF) := KleinOctantSATFormulaGraphWords.serialize (vertexCount f) (rows f)
def source (w : Word) := sourceFile ((decode w).getD [])

theorem source_eq (f : CNF) : sourceFile f=file (table f) := by
  rw [sourceFile,KleinOctantSATFirstTrueNumberedGraph.vertex_count,KleinOctantSATFirstTrueNumberedGraph.row_list]
  exact KleinOctantSATPathGraphTransducer.serialized (table f)

theorem expansion (f : CNF) : KleinOctantSATPathGraphTransducer.expand (sourceFile f)=intermediate f := by
  have parse' := (parse_iff (file (table f)) (table f)).mpr rfl
  simp only [KleinOctantSATPathGraphTransducer.expand,source_eq,selectGraph,parse',ite_eq_left (simple f),
    KleinOctantSATFirstTrueMeshEmitter.intermediate_eq]

def target (w : Word) := pairWords (KleinOctantSATBipyramidFiles.reduce
  (KleinOctantSATPathGraphTransducer.expand (source w))) (output w)

theorem actual_pair (f : CNF) : target (encode f)=KleinOctantSATFirstTrueMeshEmitter.target (encode f) := by
  simp [target,source,KleinOctantSATFirstTrueMeshEmitter.target,KleinOctantSATFirstTrueMeshEmitter.pregraph,expansion]

theorem weighted (f : CNF) (x : Weights) : interpret x (target (encode f))=some (MvPolynomial.eval
    (fun v : KleinOctantSATFirstTrueCircuit.Label f => x v.1.val v.2) (KleinOctantSATFirstTrueCircuit.modelSum f)) := by
  rw [actual_pair]
  exact KleinOctantSATFirstTrueMeshEmitter.weighted f x

theorem decision (w : Word) : SAT.SAT w ↔ positive (target w) := by
  cases h : decode w with
  | some f =>
    obtain rfl := KleinOctantListCodec.decode_iff.mp h
    rw [actual_pair]
    exact KleinOctantSATFirstTrueMeshEmitter.decision _
  | none =>
    have bad : ¬SAT.SAT w := by rintro ⟨f,rfl,_⟩; simp at h
    have empty := (KleinOctantSATFirstTrueTapeReadout.empty_iff w).mpr h
    let G := KleinOctantSATFirstTrueMeshEmitter.numbered []
    let T := KleinOctantSATBipyramidFiles.table G
    have read := (parse_iff (file T) T).mpr rfl
    have src := (parse_iff (file G) G).mpr rfl
    have good : SimpleRows G := KleinOctantSATFirstTrueMeshEmitter.simple []
    have miss : readMany readNat (T.vertices*3) []=none := rfl
    have faces : KleinOctantSATBipyramidFiles.reduce (intermediate [])=file T := by
      rw [KleinOctantSATFirstTrueMeshEmitter.intermediate_eq]
      change file (KleinOctantSATBipyramidFiles.table (selectGraph (file G)))=_
      simp [selectGraph,src,good,T]
    simp [bad,positive,target,source,h,empty,expansion,faces,interpret,read,miss]

theorem reduction_of_source (hs : PolyTime source) : PolyRed SAT.SAT positive :=
  ⟨target,TransducerPair.polyTime_pair (polyTime_comp KleinOctantSATBipyramidHardness.reduce_polytime
    (polyTime_comp KleinOctantSATPathGraphTransducer.polyTime hs)) KleinOctantSATFirstTrueTotalProjection.polyTime,decision⟩

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueSourceReduction
