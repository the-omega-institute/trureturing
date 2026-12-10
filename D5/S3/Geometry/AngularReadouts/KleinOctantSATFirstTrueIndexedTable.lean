/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueIndexedTable
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueIndexedTable
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Enumerate and serialize the exact graph table from two physical words. Count unary terminators after the name list to determine the number of literal vertices without a separate size input. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueIndexedEdges
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFormulaGraphWords

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueIndexedTable
open Complexity SAT KleinOctantSATClauseFreeVariables
open KleinOctantSATClauseConflictGraph (positions)
open KleinOctantSATFirstTrueTable (width number edges table)
open KleinOctantSATFirstTrueIndexedLookup (indexFile)
open KleinOctantSATFirstTrueIndexedEdges (edge edge_eq)
open KleinOctantSATFirstTrueAddressSweep (addresses pack)
open KleinOctantSATAxisTableWords (file emit)
open KleinOctantSATFormulaGraphWords (edgeBits serialize)
set_option autoImplicit false

def vertexCount (index : Complexity.Word) : Option ℕ := do
  let (vs,tail) ← readList readNat index
  return 2*vs.length+tail.count false/2

private theorem zeros (xs : List (ℕ × ℕ)) : (pack xs).count false=2*xs.length := by
  have field (n : ℕ) : (writeNat n).count false=1 := by
    induction n with
    | zero => decide
    | succ n ih => simpa [writeNat] using ih
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨a,b⟩
    change ((writeNat a++writeNat b)++pack xs).count false=_
    simp [List.count_append,field,ih,Nat.mul_add,Nat.add_comm]; omega

theorem vertex_count (f : CNF) : vertexCount (indexFile f)=some (width f) := by
  have read := KleinOctantSATFirstTrueNameDirectoryMachine.parse f (KleinOctantSATFirstTrueAddressSweep.directory f)
  have addr : (addresses (f.length+1) f).length=(positions f).length := by
    rw [KleinOctantSATFirstTrueDirectoryLookup.ordered,List.length_ofFn]
  unfold vertexCount indexFile
  rw [read]
  simp [KleinOctantSATFirstTrueAddressSweep.directory,zeros,addr,
    KleinOctantSATFirstTrueVertexNumbers.sorted_names,KleinOctantSATFirstTrueTable.width,Nat.mul_comm]

def rows (src index : Complexity.Word) (v : ℕ) :=
  let ids := List.range v
  (ids.product ids).filter fun (i,j) => decide (i<j) && edge src index i j

theorem row_list (f : CNF) : rows (SAT.encode f) (indexFile f) (width f)=
    (edges f).map (fun (i,j) => (i.val,j.val)) := by
  rw [←KleinOctantSATFirstTrueEdgeEnumeration.enumeration]
  have w : width f=2*(KleinOctantSATFirstTrueVertexNumbers.nameList f).length+f.flatten.length := by
    rw [KleinOctantSATFirstTrueVertexNumbers.sorted_names,Finset.length_sort,←KleinOctantSATFirstTrueVertexNumbers.flatten_count]
    simp [width,Nat.mul_comm]
  simp only [rows,edge_eq,w,KleinOctantSATFirstTrueEdgeEnumeration.edgeAt,
    KleinOctantSATFirstTrueVertexNumbers.decode,KleinOctantSATFirstTrueEdgeEnumeration.edgeList]

def graphFile (src index : Complexity.Word) : Complexity.Word := (vertexCount index).elim [] fun v =>
  serialize v (rows src index v)

theorem graph_file (f : CNF) : graphFile (SAT.encode f) (indexFile f)=file (table f) := by
  simp only [graphFile,vertex_count,Option.elim_some,row_list,serialize,List.length_map,file,table]
  congr 1
  let es := edges f
  let bits (e : Fin (width f) × Fin (width f)) := edgeBits (e.1.val,e.2.val)
  have byRow (i : Fin es.length) : emit (fun x : Fin (width f) => writeNat x.val)
      ![(es.get i).1,(es.get i).2]=bits (es.get i) := by simp [emit,List.ofFn_succ,bits,edgeBits]
  change (es.map _).flatMap edgeBits=(List.ofFn _).flatMap _
  rw [List.flatMap_map,List.flatMap_def,List.flatMap_def,List.map_ofFn]
  apply congrArg List.flatten
  change es.map bits=_
  rw [←List.ofFn_getElem_eq_map es bits]
  exact congrArg List.ofFn (funext fun i => (byRow i).symm)

theorem file_length (f : CNF) : let L := (SAT.encode f).length
    (graphFile (SAT.encode f) (indexFile f)).length ≤ 54*L^3+9*L^2+3*L+2 := by
  rw [graph_file]
  let L := (SAT.encode f).length
  have h := (KleinOctantSATAxisTableWords.file_bounds (table f)).2
  obtain ⟨v,r,_⟩ := KleinOctantSATFirstTrueTable.graph_bounds f
  have cnt := KleinOctantSATClauseQuotaReduction.counts f
  have small : (table f).vertices ≤ 3*L := by dsimp [L]; omega
  change (table f).rows ≤ (table f).vertices^2 at r
  calc
    _ ≤ (table f).vertices+(table f).rows+2+(table f).rows*(2*(table f).vertices) := h
    _ ≤ 3*L+(3*L)^2+2+(3*L)^2*(2*(3*L)) := by gcongr <;> exact r.trans (Nat.pow_le_pow_left small _)
    _ = _ := by ring

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueIndexedTable
