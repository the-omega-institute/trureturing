/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueIndexedLookup
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueIndexedLookup
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Recover each flat vertex from one name-and-address file. Row body offsets distinguish clauses, and columns distinguish literal occurrences inside a clause. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueNameDirectoryMachine
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueDirectoryLookup
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueEdgeEnumeration

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueIndexedLookup
open Complexity SAT KleinOctantSATClauseConflictGraph KleinOctantSATClauseFreeVariables
open KleinOctantSATFirstTrueGraph KleinOctantSATFirstTrueTable
open KleinOctantSATFirstTrueSourceAddress (before prior)
open KleinOctantSATFirstTrueAddressSweep (addresses pack)
open KleinOctantSATFirstTrueVertexNumbers (nameList)
set_option autoImplicit false

def indexFile (f : CNF) := KleinOctantSATFirstTrueNameDirectoryMachine.directory f ++
  KleinOctantSATFirstTrueAddressSweep.directory f

def readAddress : ℕ → Complexity.Word → Option (ℕ × ℕ)
  | n, bits => do
    let (col,rest) ← readNat bits
    let (base,tail) ← readNat rest
    match n with
    | 0 => return (col,base)
    | j+1 => readAddress j tail

theorem read_address (xs : List (ℕ × ℕ)) (i : ℕ) :
    readAddress i (pack xs)=xs[i]? := by
  induction xs generalizing i with
  | nil => cases i <;> rfl
  | cons x xs ih =>
    rcases x with ⟨j,b⟩
    change readAddress i ((writeNat j++writeNat b)++pack xs)=_
    cases i <;> rw [readAddress] <;> simp [List.append_assoc,ih]

/-- A choice has its source name and sign. A literal has its column and row body bit offset. -/
abbrev Location := (ℕ × Bool) ⊕ (ℕ × ℕ)
def locate (bits : Complexity.Word) (i : ℕ) : Option Location := do
  let (ns,tail) ← SAT.readList readNat bits
  if i < 2*ns.length then
    return .inl (←ns[i/2]?,decide (i%2=1))
  else (readAddress (i-2*ns.length) tail).map Sum.inr

def location (f : CNF) : Vertex f → Location
  | .inl (v,b) => .inl (v.val,b)
  | .inr i => .inr ((prior f i).length,(before f (row f i)).length)

theorem locate_number (f : CNF) (x : Vertex f) : locate (indexFile f) (number f x).val=some (location f x) := by
  have ns := KleinOctantSATFirstTrueNameDirectoryMachine.parse f (KleinOctantSATFirstTrueAddressSweep.directory f)
  simp only [locate,indexFile,ns]
  cases x with
  | inl x =>
    rcases x with ⟨v,b⟩
    let vs := nameList f
    let k := vs.idxOf v.val
    have mem : v.val∈vs := by simp [vs,KleinOctantSATFirstTrueVertexNumbers.sorted_names]
    have hk : k<vs.length := List.idxOf_lt_length_of_mem mem
    have get : vs[k]?=some v.val := List.getElem?_idxOf mem
    rw [KleinOctantSATFirstTrueVertexNumbers.choice_number]
    let n := 2*k+b.toNat
    have small : n<2*vs.length := by cases b <;> dsimp [n] <;> omega
    have div : n/2=k := by cases b <;> dsimp [n] <;> omega
    have parity : decide (n%2=1)=b := by cases b <;> simp [n]
    change (if n<2*vs.length then (vs[n/2]?).bind (fun z => some (Sum.inl (z,decide (n%2=1)))) else _) = _
    rw [ite_eq_left small,div,get,parity]; rfl
  | inr i =>
    rw [KleinOctantSATFirstTrueVertexNumbers.occurrence_number]
    simp [KleinOctantSATFirstTrueVertexNumbers.occurrenceIndex,KleinOctantSATFirstTrueAddressSweep.directory,
      read_address,KleinOctantSATFirstTrueDirectoryLookup.lookup,location]

theorem locate_outside (f : CNF) (i : ℕ) (h : width f ≤ i) : locate (indexFile f) i=none := by
  let vs := nameList f
  have len : vs.length=(names f).card := by simp [vs,KleinOctantSATFirstTrueVertexNumbers.sorted_names]
  change (names f).card*2+(positions f).length ≤ i at h
  have notChoice : ¬ i<2*vs.length := by omega
  have past : (addresses (f.length+1) f).length ≤ i-2*vs.length := by
    rw [KleinOctantSATFirstTrueDirectoryLookup.ordered,List.length_ofFn]
    omega
  have ns := KleinOctantSATFirstTrueNameDirectoryMachine.parse f (KleinOctantSATFirstTrueAddressSweep.directory f)
  unfold locate indexFile
  rw [ns]
  change (if i<2*vs.length then _ else (readAddress _ (pack _)).map Sum.inr)=_
  rw [ite_eq_right notChoice,read_address,List.getElem?_eq_none past]; rfl

private def offset (f : CNF) (i : ℕ) := (writeNat f.length).length+
  (writeValues encodeClause (f.take i)).length+(f[i]?.getD []).length+1

private theorem row_offset (f : CNF) (r : Fin f.length) : (before f r).length=offset f r.val := by
  simp [before,offset,Nat.add_assoc]

theorem row_offsets_strict (f : CNF) : StrictMono (fun r : Fin f.length => (before f r).length) := by
  have cat (a b : CNF) : writeValues encodeClause (a++b)=writeValues encodeClause a++writeValues encodeClause b := by
    induction a with
    | nil => rfl
    | cons c a ih => simp [writeValues,ih,List.append_assoc]
  have step (j : ℕ) (hj : j+1 < f.length) : offset f j < offset f (j+1) := by
    have h : j<f.length := by omega
    simp only [offset,List.take_succ_eq_append_getElem h,cat,writeValues,List.append_nil,List.length_append,
      List.getElem?_eq_getElem h,Option.getD_some]
    have sz : (f[j]).length+1 ≤ (encodeClause f[j]).length := by simp [encodeClause,writeList]
    omega
  have inc (j : ℕ) : ∀ i<j, j<f.length → offset f i<offset f j := by
    induction j with
    | zero => omega
    | succ j ih =>
      intro i lt bound
      by_cases eq : i=j
      · exact eq ▸ step j bound
      · exact lt_trans (ih i (by omega) (by omega)) (step j bound)
  intro i j lt
  change (before f i).length < (before f j).length
  rw [row_offset,row_offset]
  exact inc j.val i.val lt j.isLt

theorem occurrence_edge (f : CNF) (i j : Occ f) :
    adjacent f (.inr i) (.inr j) ↔ (before f (row f i)).length=(before f (row f j)).length ∧
      (prior f i).length≠(prior f j).length := by
  change (row f i=row f j ∧ i≠j) ↔ _
  rw [(row_offsets_strict f).injective.eq_iff]
  constructor
  · rintro ⟨eq,ne⟩
    refine ⟨eq,fun same => ne (Fin.ext ?_)⟩
    have hi := KleinOctantSATFirstTrueDirectoryLookup.occurrence_rank f i
    have hj := KleinOctantSATFirstTrueDirectoryLookup.occurrence_rank f j
    rw [eq,same] at hi
    exact hi.trans hj.symm
  · rintro ⟨eq,ne⟩
    exact ⟨eq,fun same => ne (same ▸ rfl)⟩

private theorem record_size (f : CNF) (i : Occ f) :
    (KleinOctantSATFirstTrueAddressFields.record (prior f i).length (before f (row f i)).length).length ≤
      (SAT.encode f).length := by
  obtain ⟨tail,eq⟩ := KleinOctantSATFirstTrueSourceAddress.source_split f i
  have count (c : Clause) : c.length ≤ (KleinOctantSATFirstTrueClauseScan.fields c).length := by
    induction c with
    | nil => rfl
    | cons l c ih =>
      simp only [KleinOctantSATFirstTrueClauseScan.fields,writeValues,List.length_cons,List.length_append,
        SATBounds.encodeLiteral_length] at ih ⊢
      omega
  have le := count (prior f i)
  rw [eq]
  simp only [KleinOctantSATFirstTrueAddressFields.record,List.length_append,SATBounds.writeNat_length,
    SATBounds.encodeLiteral_length]
  omega

theorem address_length (f : CNF) : (KleinOctantSATFirstTrueAddressSweep.directory f).length ≤
    f.flatten.length*(SAT.encode f).length := by
  let L := (SAT.encode f).length
  let xs := addresses (f.length+1) f
  have le (x : ℕ × ℕ) (hx : x∈xs) : (KleinOctantSATFirstTrueAddressFields.record x.1 x.2).length ≤ L := by
    change x∈addresses (f.length+1) f at hx
    rw [KleinOctantSATFirstTrueDirectoryLookup.ordered] at hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact record_size f i
  have bound (ys : List (ℕ × ℕ)) (h : ∀ x∈ys, (KleinOctantSATFirstTrueAddressFields.record x.1 x.2).length ≤ L) :
      (pack ys).length ≤ ys.length*L := by
    induction ys with
    | nil => simp [pack]
    | cons a ys ih =>
      have one := h a (by simp)
      have rest := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      simp only [pack,List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,one_mul] at rest ⊢
      omega
  have n : xs.length=f.flatten.length := by
    change (addresses (f.length+1) f).length=_
    rw [KleinOctantSATFirstTrueDirectoryLookup.ordered,List.length_ofFn,KleinOctantSATFirstTrueVertexNumbers.flatten_count]
  exact n ▸ bound xs le

theorem index_length (f : CNF) : (indexFile f).length ≤ (f.flatten.length+1)*(SAT.encode f).length := by
  have names := KleinOctantSATFirstTrueNameDirectoryMachine.directory_length f
  have addr := address_length f
  rw [indexFile,List.length_append,Nat.add_mul,one_mul]
  omega

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueIndexedLookup
