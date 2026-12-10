/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueSourceAddress
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueSourceAddress
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: For each globally numbered occurrence, its clause prefix and the bit offset of its row in the original CNF give a bounded query to the mixed-edge machine. The returned decision is the graph adjacency predicate. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueQueryMachine
import D5.S3.Geometry.AngularReadouts.KleinOctantSATClauseQuotaReduction

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueSourceAddress
open Complexity SAT KleinOctantSATClauseConflictGraph KleinOctantSATClauseFreeVariables
open KleinOctantSATFirstTrueGraph KleinOctantSATFirstTrueQueryMachine
open KleinOctantSATFirstTrueClauseScan (fields)
set_option autoImplicit false
variable (f : CNF)

private def pick (r : Fin f.length) (x : Fin f.length × Literal) := if x.1=r then some x.2 else none
def prior (i : Occ f) := ((positions f).take i.val).filterMap (pick f (row f i))
private def later (i : Occ f) := ((positions f).drop (i.val+1)).filterMap (pick f (row f i))

theorem prior_mem (i : Occ f) (l : Literal) :
    l ∈ prior f i ↔ ∃ j : Occ f, j < i ∧ row f j = row f i ∧ lit f j = l := by
  rw [prior,List.mem_filterMap]
  constructor
  · rintro ⟨x,hx,h⟩
    obtain ⟨j,lt,eq⟩ := List.mem_take_iff_getElem.mp hx
    let idx : Occ f := ⟨j,(Nat.lt_min.mp lt).2⟩
    subst x
    change (if row f idx=row f i then some (lit f idx) else none) = some l at h
    split at h
    · exact ⟨idx,(Nat.lt_min.mp lt).1,‹_›,Option.some.inj h⟩
    · cases h
  · rintro ⟨j,lt,hr,hl⟩
    exact ⟨(positions f).get j,List.mem_take_iff_getElem.mpr ⟨j.val,Nat.lt_min.mpr ⟨lt,j.isLt⟩,rfl⟩,
      by change (if row f j=row f i then some (lit f j) else none)=_; simp [hr,hl]⟩

private theorem single {α β : Type} [DecidableEq α] (r : α) (val : List β) (rs : List α) (nd : rs.Nodup) :
    (rs.flatMap fun t => if t=r then val else []) = if r∈rs then val else [] := by
  induction rs with
  | nil => simp
  | cons t ts ih =>
    obtain ⟨out,tail⟩ := List.nodup_cons.mp nd
    rw [List.flatMap_cons,ih tail]
    by_cases eq : t=r
    · subst t; simp [out]
    · simp [eq,Ne.symm eq]

private theorem whole (r : Fin f.length) : (positions f).filterMap (pick f r) = f.get r := by
  rw [positions,List.filterMap_flatMap]
  have one (s : Fin f.length) : ((f.get s).map fun l => (s,l)).filterMap (pick f r) =
      if s=r then f.get r else [] := by
    by_cases eq : s=r
    · subst s; simp [List.filterMap_map,pick,Function.comp_def]
    · simp [List.filterMap_map,pick,Function.comp_def,eq]
  simp_rw [one]
  simp [single _ _ _ (List.nodup_finRange _)]

theorem row_split (i : Occ f) : f.get (row f i) = prior f i ++ (lit f i :: later f i) := by
  have eq : (positions f).take i.val ++ ((positions f).get i :: (positions f).drop (i.val+1)) = positions f := by
    simp only [List.get_eq_getElem]
    rw [←List.drop_eq_getElem_cons i.isLt,List.take_append_drop]
  rw [←whole f (row f i),←eq]
  simp only [List.filterMap_append,List.filterMap_cons]
  have picked : pick f (row f i) ((positions f).get i) = some (lit f i) := ite_eq_left rfl
  rw [picked]
  rfl

theorem local_iff (v : Var f) (b : Bool) (i : Occ f) :
    KleinOctantSATFirstTrueClauseScan.conflict v.val b (prior f i) (lit f i) ↔
      adjacent f (.inl (v,b)) (.inr i) := by
  change (_ ∈ prior f i ∨ _ = _) ↔ bad f v b i
  rw [prior_mem,bad]
  have equal (j : Occ f) (p : Bool) : lit f j = ⟨v.val,p⟩ ↔ v=name f j ∧ (lit f j).positive=p := by
    constructor
    · intro h
      exact ⟨Subtype.ext (congrArg Literal.var h).symm,congrArg Literal.positive h⟩
    · rintro ⟨rfl,h⟩
      change lit f j = ⟨(lit f j).var,p⟩
      rw [←h]
  simp_rw [equal]
  cases b <;> cases s : (lit f i).positive <;> simp <;> grind

def before (r : Fin f.length) := SAT.writeNat f.length ++
  (SAT.writeValues SAT.encodeClause (f.take r.val) ++ SAT.writeNat (f.get r).length)

private theorem write_append {α : Type} (enc : α → Complexity.Word) (a b : List α) :
    SAT.writeValues enc (a++b) = SAT.writeValues enc a ++ SAT.writeValues enc b := by
  induction a with
  | nil => rfl
  | cons x a ih => simp [SAT.writeValues,ih,List.append_assoc]

theorem source_split (i : Occ f) : ∃ tail : Complexity.Word, SAT.encode f =
    before f (row f i) ++ (fields (prior f i) ++ (SAT.encodeLiteral (lit f i) ++ tail)) := by
  let r := row f i
  refine ⟨fields (later f i) ++ SAT.writeValues SAT.encodeClause (f.drop (r.val+1)),?_⟩
  have rows : f.take r.val ++ (f.get r :: f.drop (r.val+1)) = f := by
    simp only [List.get_eq_getElem]
    rw [←List.drop_eq_getElem_cons r.isLt,List.take_append_drop]
  change SAT.writeNat f.length ++ SAT.writeValues SAT.encodeClause f = _
  conv_lhs => arg 2; rw [←rows,write_append,SAT.writeValues]
  simp only [before,SAT.encodeClause,SAT.writeList,List.append_assoc]
  have contents := congrArg (SAT.writeValues SAT.encodeLiteral) (row_split f i)
  rw [write_append,SAT.writeValues] at contents
  change SAT.writeValues SAT.encodeLiteral (f.get r) = _ at contents
  simp only [contents,List.append_assoc,r]

def input (v : Var f) (b : Bool) (i : Occ f) :=
  query b v.val (prior f i).length (before f (row f i)).length (SAT.encode f)

theorem input_length (v : Var f) (b : Bool) (i : Occ f) :
    (input f v b i).length ≤ 3*(SAT.encode f).length+3 := by
  obtain ⟨j,_,vj⟩ := Finset.mem_image.mp v.property
  have hv := KleinOctantLiteralListReduction.index_lt (List.get_mem f (row f j)) (literal_mem f j)
  change (lit f j).var = v.val at vj
  rw [vj] at hv
  have size (ls : SAT.Clause) : ls.length ≤ (fields ls).length := by
    induction ls with
    | nil => rfl
    | cons l ls ih =>
      simp only [fields,SAT.writeValues,List.length_cons,List.length_append,SATBounds.encodeLiteral_length] at ih ⊢
      omega
  obtain ⟨tail,eq⟩ := source_split f i
  have h := congrArg List.length eq
  simp only [List.length_append] at h
  have := size (prior f i)
  simp only [input,query,List.length_cons,List.length_append,SATBounds.writeNat_length]
  omega

theorem correct (v : Var f) (b : Bool) (i : Occ f) : ∃ t tape,
    t ≤ 2000*((input f v b i).length+1)^2 ∧
    Complexity.runInput (StackCompile.compile machine) t (input f v b i) =
      some (decide (adjacent f (.inl (v,b)) (.inr i)),tape) := by
  obtain ⟨tail,eq⟩ := source_split f i
  obtain ⟨t,tape,ht,h⟩ := tape_run b v.val (before f (row f i)) (prior f i) (lit f i) tail
  refine ⟨t,tape,?_,?_⟩
  · simpa only [input,eq] using ht
  · simpa only [input,eq,propext (local_iff f v b i)] using h

theorem source_time (v : Var f) (b : Bool) (i : Occ f) : ∃ t tape,
    t ≤ 32000*((SAT.encode f).length+1)^2 ∧
    Complexity.runInput (StackCompile.compile machine) t (input f v b i) =
      some (decide (adjacent f (.inl (v,b)) (.inr i)),tape) := by
  obtain ⟨t,tape,ht,run⟩ := correct f v b i
  have h := input_length f v b i
  have h' : (input f v b i).length+1 ≤ 4*((SAT.encode f).length+1) := by omega
  refine ⟨t,tape,ht.trans ?_,run⟩
  calc
    _ ≤ 2000*(4*((SAT.encode f).length+1))^2 := by gcongr
    _ = _ := by ring

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueSourceAddress
