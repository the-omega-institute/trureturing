/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueIndexedDirectory
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueIndexedDirectory
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Generate the rational projection directory from source and index words, and bound its unary length quadratically by separating the bounded number of potentially long fields from constant fields. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueIndexedWeights
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueIndexWriter

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueIndexedDirectory
open Complexity SAT KleinOctantSATFirstTrueSignedFile
open KleinOctantSATFirstTrueIndexedLookup (indexFile)
open KleinOctantSATFirstTrueIndexedEdges (edge)
open KleinOctantSATFirstTrueIndexedTable (rows vertexCount)
open KleinOctantSATFirstTrueIndexedWeights (meshCode meshCodeWith signedCode mesh_code)
open KleinOctantSATFirstTrueProjectionDirectory (entries code directory)
open KleinOctantSATFirstTrueSignedTable (table)
open KleinOctantSATFirstTrueTable (width quota)
open KleinOctantSATClauseFreeVariables (names)
set_option autoImplicit false

/-- Source and index headers determine the augmented graph sizes. -/
def signedSizes (src idx : Complexity.Word) : Option (ℕ × ℕ) := do
  let (clauses,_) ← readNat src
  let (varCount,_) ← readNat idx
  let n ← vertexCount idx
  return (n+(varCount+clauses),(rows src idx n).length+n)

theorem signed_sizes (f : CNF) : signedSizes (SAT.encode f) (indexFile f)=
    some ((table f).vertices,(table f).rows) := by
  have src : readNat (SAT.encode f)=some (f.length,writeValues encodeClause f) := readNat_writeNat ..
  have namesHeader : readNat (indexFile f)=some ((KleinOctantSATFirstTrueVertexNumbers.nameList f).length,
      KleinOctantSATFirstTrueNameDirectory.fields (KleinOctantSATFirstTrueVertexNumbers.nameList f)++
        KleinOctantSATFirstTrueAddressSweep.directory f) := by
    rw [indexFile,KleinOctantSATFirstTrueNameDirectoryMachine.layout,List.append_assoc,readNat_writeNat]
  unfold signedSizes
  rw [src,namesHeader]
  simp [KleinOctantSATFirstTrueIndexedTable.vertex_count,KleinOctantSATFirstTrueIndexedTable.row_list,
    KleinOctantSATFirstTrueVertexNumbers.sorted_names,table,quota,KleinOctantSATFirstTrueTable.table]

def codesWith (signed : ℕ → ℕ) (v e : ℕ) :=
  let vertexCount := 2*v+32*(e+v*2)+21
  (List.range (vertexCount*3)).map fun j => meshCodeWith signed v e (j/3) (j%3)

def codes (idx : Complexity.Word) := codesWith (signedCode idx)

theorem codes_eq (f : CNF) : codes (indexFile f) (table f).vertices (table f).rows=entries f := by
  have size := (KleinOctantSATPathGraphFiles.sizes (table f)).1
  unfold codes codesWith entries
  change (List.range ((2*(table f).vertices+32*((table f).rows+(table f).vertices*2)+21)*3)).map _=_
  rw [←size]
  apply List.ext_getElem (by simp)
  intro j ha hb
  have bound : j < (mesh f).vertices*3 := by simpa only [entries,List.length_ofFn] using hb
  let i : Fin ((mesh f).vertices*3) := ⟨j,bound⟩
  simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
  exact mesh_code f (finProdFinEquiv.symm i)

def generate (src idx : Complexity.Word) := (signedSizes src idx).elim [] fun (v,e) =>
  writeValues writeNat (codes idx v e)

theorem generate_eq (f : CNF) : generate (SAT.encode f) (indexFile f)=directory f := by
  simp [generate,signed_sizes,codes_eq,directory]

theorem projection (f : CNF) :
    MvPolynomial.bind₁ (fun p : Address (mesh f) => OmegaMatching.leaf
      ((KleinOctantSATFirstTrueProjectionDirectory.lookup f (generate (SAT.encode f) (indexFile f)) p).getD (.inr 0)))
      (polynomial (mesh f)) = KleinOctantSATFirstTrueCircuit.modelSum f := by
  simp only [generate_eq,KleinOctantSATFirstTrueProjectionDirectory.lookup_directory,Option.getD_some]
  exact KleinOctantSATFirstTrueSignedFile.projection f

private theorem bounded_write (xs : List ℕ) (B : ℕ) (ok : ∀ x∈xs, x+1≤B) :
    (writeValues writeNat xs).length ≤ xs.length*B := by
  induction xs with
  | nil => simp [writeValues]
  | cons a xs ih =>
    have h := ok a (by simp)
    have rem := ih (fun x hx => ok x (List.mem_cons_of_mem _ hx))
    simp only [writeValues,List.length_append,SATBounds.writeNat_length,List.length_cons,Nat.add_mul,one_mul]
    omega

private theorem constant_tail (idx : Complexity.Word) (v e i a : ℕ) (h : v ≤ i) : meshCode idx v e i a ≤ 1 := by
  simp only [meshCode,meshCodeWith,show ¬ i<v by omega,ite_false]
  split_ifs <;> omega

theorem directory_length (f : CNF) : (directory f).length ≤ 1760*((SAT.encode f).length+1)^2 := by
  let L := (SAT.encode f).length
  let v := (table f).vertices
  let e := (table f).rows
  let M := (mesh f).vertices
  let xs := entries f
  have length : xs.length=M*3 := List.length_ofFn
  have entry (j : ℕ) (hj : j<xs.length) : xs[j]=meshCode (indexFile f) v e (j/3) (j%3) := by
    have get := congrArg (fun z : List ℕ => z[j]?) (codes_eq f)
    change (codes (indexFile f) v e)[j]?=xs[j]? at get
    have bound : j<(codes (indexFile f) v e).length := by
      change j<(codes (indexFile f) (table f).vertices (table f).rows).length
      rwa [codes_eq]
    rw [List.getElem?_eq_getElem bound,List.getElem?_eq_getElem hj] at get
    simpa [codes,codesWith,meshCode] using (Option.some.inj get).symm
  have lo : ∀ x∈xs.take (v*3), x+1≤2*L+3 := by
    intro x hx
    have h : x∈xs := List.mem_of_mem_take hx
    change x∈List.ofFn _ at h
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h
    exact Nat.succ_le_succ (KleinOctantSATFirstTrueProjectionDirectory.code_bound f (replacement f (finProdFinEquiv.symm j)))
  have hi : ∀ x∈xs.drop (v*3), x+1≤2 := by
    intro x hx
    obtain ⟨j,hj,eq⟩ := List.getElem_of_mem hx
    subst x
    rw [List.getElem_drop,entry]
    have le : v ≤ (v*3+j)/3 := by omega
    have small := constant_tail (indexFile f) v e ((v*3+j)/3) ((v*3+j)%3) le
    omega
  have cat (a b : List ℕ) : writeValues writeNat (a++b)=writeValues writeNat a++writeValues writeNat b := by
    induction a with
    | nil => rfl
    | cons x a ih => simp [writeValues,ih,List.append_assoc]
  change (writeValues writeNat xs).length ≤ _
  conv_lhs => rw [←List.take_append_drop (v*3) xs,cat,List.length_append]
  have a := bounded_write _ _ lo
  have b := bounded_write _ _ hi
  have first : (xs.take (v*3)).length ≤ v*3 := by simp
  have rest : (xs.drop (v*3)).length ≤ M*3 := by simp [length]
  have hv := (KleinOctantSATFirstTrueSignedTable.bounds f).1
  have hm := (mesh_bounds f).1
  change v ≤ 4*L at hv
  change M ≤ 288*(L+1)^2 at hm
  have aa := a.trans (Nat.mul_le_mul_right _ (first.trans (Nat.mul_le_mul_right 3 hv)))
  have bb := b.trans (Nat.mul_le_mul_right _ (rest.trans (Nat.mul_le_mul_right 3 hm)))
  nlinarith only [aa,bb,Nat.zero_le L,Nat.zero_le (L^2)]

/-- A consumer can feed the index writer's actual tape output to the projection generator. -/
theorem indexed_run (f : CNF) : let w := SAT.encode f; let L := w.length
    ∃ t tape, t ≤ 550000*(L+1)^4 ∧
      Complexity.runInput (StackCompile.compile KleinOctantSATFirstTrueIndexWriter.machine) t w=some (true,tape) ∧
      generate w tape.output=directory f ∧ (generate w tape.output).length ≤ 1760*(L+1)^2 := by
  obtain ⟨t,tape,ht,run,hout⟩ := KleinOctantSATFirstTrueIndexWriter.tape_run f
  exact ⟨t,tape,ht,run,hout ▸ generate_eq f,hout ▸ generate_eq f ▸ directory_length f⟩

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueIndexedDirectory
