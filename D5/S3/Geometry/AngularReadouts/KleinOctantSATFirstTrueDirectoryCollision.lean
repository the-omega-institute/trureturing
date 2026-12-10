/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueDirectoryCollision
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueDirectoryCollision
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Polarity disappears from the projection directory for unit clauses. Characterize satisfiability on that fragment and exhibit arbitrarily long equal directories for formulas of opposite truth status. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueTapeReadout

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueDirectoryCollision
open Complexity.SAT
open KleinOctantSATFirstTrueTapeReadout (valid_output)
open KleinOctantSATFirstTrueTotalProjection (output)
open KleinOctantSATFirstTrueColumnCount (flip)
open KleinOctantSATFirstTrueVertexNumbers (nameList sorted_names occurs_iff)
open KleinOctantSATClauseFreeVariables (names)
open KleinOctantSATFirstTrueRowCounter (countRow)
set_option autoImplicit false

def units (xs : List Literal) : CNF := xs.map fun l => [l]

private theorem properties (xs : List Literal) :
    (units xs).flatten=xs ∧ (units xs).length=xs.length ∧
      ((units xs).map (fun c => (countRow c).1)).sum=xs.length := by
  induction xs with
  | nil => decide
  | cons l xs ih =>
    have one : (countRow [l]).1=1 := rfl
    simp only [units,List.map_cons,List.flatten_cons,List.singleton_append,List.length_cons,List.sum_cons,one] at ih ⊢
    exact ⟨congrArg (l::·) ih.1,congrArg (·+1) ih.2.1,by omega⟩

private theorem occurring_names (xs : List Literal) : names (units xs)=(xs.map Literal.var).toFinset := by
  ext v
  rw [←occurs_iff]
  simp [KleinOctantSATFirstTrueVertexNumbers.occursName,units,List.any_eq_true]

/-- The physical directory on unit clauses depends only on the clause count and the set of variable names. -/
theorem same_directory (xs ys : List Literal) (len : xs.length=ys.length)
    (vars : (xs.map Literal.var).toFinset=(ys.map Literal.var).toFinset) :
    output (encode (units xs))=output (encode (units ys)) := by
  have n : nameList (units xs)=nameList (units ys) := by simp only [sorted_names,occurring_names,vars]
  have x := properties xs
  have y := properties ys
  simp only [valid_output,←KleinOctantSATFirstTrueProjectionBlocks.directory_eq,
    KleinOctantSATFirstTrueProjectionBlocks.assembleBlocks,KleinOctantSATFirstTrueSourceProjection.sizes,
    x.1,x.2.1,x.2.2,y.1,y.2.1,y.2.2,len,n]

private theorem eval_units (a : Assignment) (xs : List Literal) :
    evalCNF a (units xs)=true ↔ ∀ l∈xs, a l.var=l.positive := by
  simp [units,evalCNF,List.all_eq_true,evalClause,KleinOctantSATClauseTransversals.truth]

theorem satisfiable_iff (xs : List Literal) : Satisfiable (units xs) ↔ ∀ l∈xs, flip l∉xs := by
  constructor
  · rintro ⟨a,ok⟩ l hl hf
    have h := (eval_units a xs).mp ok
    have hlit := h l hl
    have hopp := h (flip l) hf
    rcases l with ⟨v,b⟩
    cases b <;> simp_all [KleinOctantSATFirstTrueColumnCount.flip]
  · intro compatible
    let a : Assignment := fun v => decide ((⟨v,true⟩ : Literal)∈xs)
    refine ⟨a,(eval_units a xs).mpr ?_⟩
    rintro ⟨v,b⟩ mem
    cases b with
    | false =>
      have h : (⟨v,true⟩ : Literal)∉xs := compatible _ mem
      simpa [a] using h
    | true => simpa [a] using mem

/-- Both formulas have the same number of input bits. Each extra clause repeats the positive unit. -/
theorem collision (k : ℕ) : ∃ f g : CNF, f.length=k+2 ∧ g.length=k+2 ∧
    (encode f).length=(encode g).length ∧ output (encode f)=output (encode g) ∧ Satisfiable f ∧ ¬Satisfiable g := by
  let pos : Literal := ⟨0,true⟩
  let neg : Literal := ⟨0,false⟩
  let tail := List.replicate k pos
  let yes := pos::pos::tail
  let no := neg::pos::tail
  have equal : output (encode (units yes))=output (encode (units no)) := by
    apply same_directory
    · rfl
    · rfl
  refine ⟨units yes,units no,?_,?_,?_,equal,?_,?_⟩
  · simp [units,yes,tail]
  · simp [units,no,tail]
  · change (encode ([pos]::units (pos::tail))).length=(encode ([neg]::units (pos::tail))).length
    rw [Complexity.SATBounds.encode_cons_length,Complexity.SATBounds.encode_cons_length]
    rfl
  · refine ⟨fun _ => true,(eval_units _ _).mpr ?_⟩
    intro l hl
    have eq : l=pos := by simp [yes,tail] at hl; tauto
    rw [eq]
  · intro sat
    have bad := (satisfiable_iff no).mp sat neg (List.mem_cons_self ..)
    exact bad (List.mem_cons_of_mem _ (List.mem_cons_self ..))

theorem no_directory_language : ¬∃ P : Word → Prop, ∀ w, Complexity.SAT.SAT w ↔ P (output w) := by
  rintro ⟨P,h⟩
  obtain ⟨f,g,_,_,_,eq,hf,hg⟩ := collision 0
  have yes := (h (encode f)).mp ⟨f,rfl,hf⟩
  rw [eq] at yes
  obtain ⟨z,hz,sat⟩ := (h (encode g)).mpr yes
  have hzg : z=g := by simpa only [decode_encode,Option.some.injEq] using congrArg decode hz
  exact hg (hzg ▸ sat)

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueDirectoryCollision
