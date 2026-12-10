/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueVariableRows
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueVariableRows
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Replace the quadratic search over all candidate endpoints of each variable choice with its ordered complement and mixed occurrence targets. Certify the canonical source-file row order. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueMixedFlags

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueVariableRows
open Complexity.SAT (CNF)
open KleinOctantSATFirstTrueVertexNumbers (decode decodeWith nameList)
open KleinOctantSATFirstTrueEdgeEnumeration (edgeAt rawEdge focuses mixed edgeList)
open KleinOctantSATFirstTrueConflictSuffix (cut variableRows)
open KleinOctantSATFirstTrueMixedFlags (targets flags)
open KleinOctantSATClauseConflictIntervals (select)
set_option autoImplicit false

def row (f : CNF) (i v : ℕ) (b : Bool) :=
  ((if b then [] else [i+1]) ++ targets (cut f) (flags v b f)).map (Prod.mk i)

private def sign (i : ℕ) := decide (i%2=1)
private def ok (f : CNF) (i j : ℕ) := decide (i<j) && edgeAt f i j

private theorem bound (f : CNF) (i : ℕ) (hi : i<cut f) : i/2<(nameList f).length := by
  unfold cut at hi; omega

private theorem var (f : CNF) (i : ℕ) (hi : i<cut f) : decode f i=
    some (.inl ((nameList f)[i/2]'(bound f i hi),sign i)) := by
  simp [decode,decodeWith,hi,List.getElem?_eq_getElem (bound f i hi),sign]

private theorem left (f : CNF) (i j : ℕ) (hi : i<cut f) (hj : j<cut f) :
    ok f i j=decide (i%2=0 ∧ j=i+1) := by
  have nd : (nameList f).Nodup := List.Nodup.filter _ List.nodup_range
  apply Bool.eq_iff_iff.mpr
  simp only [ok,edgeAt,var f i hi,var f j hj,Option.bind_some,Option.map_some,rawEdge,
    Option.getD_some,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,bne_iff_ne,nd.getElem_inj_iff,sign]
  by_cases a : i%2=1 <;> by_cases b : j%2=1 <;> simp [a,b] <;> omega

private theorem right (f : CNF) (i n : ℕ) (hi : i<cut f) (hn : n<f.flatten.length) :
    let v := (nameList f)[i/2]'(bound f i hi)
    ok f i (cut f+n)=(flags v (sign i) f)[n]'(by simpa using hn) := by
  let v := (nameList f)[i/2]'(bound f i hi)
  have dec : decode f (cut f+n)=some (.inr n) := by
    unfold decode decodeWith
    simp only [cut,Nat.add_sub_cancel_left,show ¬2*(nameList f).length+n<2*(nameList f).length by omega,ite_false,hn,ite_true]
  have ord : decide (i<cut f+n)=true := decide_eq_true (by omega)
  have eq := congrArg (fun xs : List Bool => xs[n]?) (KleinOctantSATFirstTrueMixedFlags.layout v (sign i) f 0)
  rw [List.getElem?_eq_getElem (by simpa using hn : n<(flags v (sign i) f).length),List.getElem?_map] at eq
  simp only [ok,ord,Bool.true_and,edgeAt,var f i hi,dec,Option.bind_some,Option.map_some,Option.getD_some,rawEdge]
  exact congrArg (·.getD false) eq.symm

theorem ordered_row (f : CNF) (i : ℕ) (hi : i<cut f) :
    ((List.range (cut f+f.flatten.length)).filter (ok f i)).map (Prod.mk i)=
      row f i ((nameList f)[i/2]'(bound f i hi)) (sign i) := by
  have split : List.range (cut f+f.flatten.length)=List.range (cut f)++List.range' (cut f) f.flatten.length := by
    rw [List.range_eq_range']
    exact List.range'_eq_append_iff.mpr ⟨cut f,by omega,List.range_eq_range',by simp⟩
  have l : (List.range (cut f)).filter (ok f i) = if sign i then [] else [i+1] := by
    rw [List.filter_congr (fun j hj => left f i j hi (List.mem_range.mp hj))]
    unfold sign
    by_cases b : i%2=1
    · simp [b]
    · have h : i+1<cut f := by unfold cut at *; omega
      simp only [show i%2=0 by omega,true_and]
      rw [List.filter_eq,List.count_eq_one_of_mem List.nodup_range (List.mem_range.mpr h)]
      rfl
  let v := (nameList f)[i/2]'(bound f i hi)
  have r := KleinOctantSATFirstTrueMixedFlags.ordered (ok f i) (cut f) (flags v (sign i) f)
    (fun n hn => right f i n hi (by simpa using hn))
  rw [KleinOctantSATFirstTrueMixedFlags.flags_length] at r
  rw [split,List.filter_append,l,r]
  rfl

/-- Each source name emits the false choice, then the true choice. -/
def variablePrefix (f : CNF) := (List.finRange (cut f)).flatMap fun (i : Fin (cut f)) =>
  row f i.val ((nameList f)[i.val/2]'(bound f i i.isLt)) (sign i)

theorem prefix_eq (f : CNF) : variablePrefix f=variableRows f := by
  unfold variablePrefix variableRows select
  have nums : (List.finRange (cut f)).map Fin.val=List.range (cut f) := by simp
  rw [←nums,List.flatMap_map]
  apply List.flatMap_congr
  intro i _
  exact (ordered_row f i.val i.isLt).symm

theorem file_order (f : CNF) : edgeList f=variablePrefix f++KleinOctantSATClauseConflictSweep.rows (cut f) f := by
  rw [prefix_eq,KleinOctantSATFirstTrueConflictSuffix.layout]

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueVariableRows
