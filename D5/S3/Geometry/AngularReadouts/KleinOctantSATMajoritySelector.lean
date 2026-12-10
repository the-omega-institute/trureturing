/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATMajoritySelector
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATMajoritySelector
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Validate the selector CNF on its actual occurring variables. Variables zero and one are fresh, and the remaining occurring variables are exactly the original names shifted by two. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueVertexNumbers

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATMajoritySelector
open Complexity.SAT
open KleinOctantSATClauseFreeVariables (names Var assign)
open KleinOctantSATFirstTrueVertexNumbers (occursName occurs_iff)
set_option autoImplicit false

def shift (l : Literal) : Literal := ⟨l.var+2,l.positive⟩
def guardClause (c : Clause) : Clause := ⟨0,true⟩::c.map shift
def formula (f : CNF) : CNF := [⟨0,false⟩,⟨1,false⟩]::f.map guardClause

theorem zero_mem (f : CNF) : 0∈names (formula f) := by
  apply (occurs_iff ..).mp
  simp [occursName,formula]

theorem one_mem (f : CNF) : 1∈names (formula f) := by
  apply (occurs_iff ..).mp
  simp [occursName,formula]

theorem shifted_mem (f : CNF) (n : ℕ) : n+2∈names (formula f) ↔ n∈names f := by
  rw [←occurs_iff,←occurs_iff]
  simp [occursName,formula,guardClause,List.any_map,Function.comp_def,shift]

private theorem eval_shift (a : Assignment) (c : Clause) :
    evalClause a (c.map shift)=evalClause (fun n => a (n+2)) c := by
  unfold evalClause
  rw [List.any_map]
  rfl

theorem eval (f : CNF) (a : Assignment) : evalCNF a (formula f)=
    ((!a 0 || !a 1) && (a 0 || evalCNF (fun n => a (n+2)) f)) := by
  have xs : evalCNF a (f.map guardClause)=(a 0 || evalCNF (fun n => a (n+2)) f) := by
    induction f with
    | nil => simp
    | cons c f ih => cases h : a 0 <;> simp [guardClause,eval_shift,ih,h]
  simp [formula,xs]

def liftName {f : CNF} (v : Var f) : Var (formula f) := ⟨v.val+2,(shifted_mem f _).mpr v.property⟩
def selector (f : CNF) : Var (formula f) := ⟨0,zero_mem f⟩
def extra (f : CNF) : Var (formula f) := ⟨1,one_mem f⟩
def extend (f : CNF) (s t : Bool) (a : Var f → Bool) : Assignment
  | 0 => s
  | 1 => t
  | n+2 => assign f a n

def pack (f : CNF) (s t : Bool) (a : Var f → Bool) (i : Var (formula f)) := extend f s t a i.val
def restrictNames {f : CNF} (a : Var (formula f) → Bool) (i : Var f) := a (liftName i)

theorem restrict_pack (f : CNF) (s t : Bool) (a : Var f → Bool) : restrictNames (pack f s t a)=a := by
  funext v
  simp [restrictNames,pack,liftName,extend,assign,v.property]

theorem pack_restrict (f : CNF) (a : Var (formula f) → Bool) :
    pack f (a (selector f)) (a (extra f)) (restrictNames a)=a := by
  funext ⟨i,h⟩
  match i with
  | 0 => rfl
  | 1 => rfl
  | n+2 =>
    have hn := (shifted_mem f n).mp h
    simp [pack,extend,assign,hn,restrictNames,liftName]

theorem eval_pack (f : CNF) (s t : Bool) (a : Var f → Bool) :
    evalCNF (assign (formula f) (pack f s t a)) (formula f)=
      ((!s || !t) && (s || evalCNF (assign f a) f)) := by
  have same : assign (formula f) (pack f s t a)=extend f s t a := by
    funext i
    match i with
    | 0 => simp [assign,zero_mem,pack]
    | 1 => simp [assign,one_mem,pack]
    | n+2 =>
      by_cases h : n∈names f
      · simp [assign,(shifted_mem f n).mpr h,pack]
      · simp [assign,shifted_mem,h,extend]
  rw [same,eval]
  rfl

end D5.S3.Geometry.AngularReadouts.KleinOctantSATMajoritySelector
