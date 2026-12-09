/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantLiteralListReduction
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantLiteralListReduction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The public unary-indexed SAT language maps to the dense table and then the physical grid. The intermediate table has quadratic bit length. The remaining time premise is localized to the sparse-to-dense conversion. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantBinaryReduction
import D5.S0.Computability.BinaryMachine.LiteralListSAT

namespace D5.S3.Geometry.AngularReadouts.KleinOctantLiteralListReduction
set_option autoImplicit false
open Complexity KleinOctantBinaryFrame KleinOctantBinaryCNF KleinOctantMixedClausePairs
open Complexity.SAT (CNF Clause Literal Satisfiable)

private theorem item_le {α : Type} (enc : α → Word) {xs : List α} {x : α} (h : x∈xs) :
    (enc x).length≤(SAT.writeValues enc xs).length := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    rw [SAT.writeValues,List.length_append]
    rcases List.mem_cons.mp h with rfl|mem
    · omega
    · exact (ih mem).trans (by omega)

private theorem in_list {α : Type} (enc : α → Word) {xs : List α} {x : α} (h : x∈xs) :
    (enc x).length≤(SAT.writeList enc xs).length := by
  have := item_le enc h
  simp only [SAT.writeList,List.length_append]
  omega

theorem index_lt {f : CNF} {c : Clause} {l : Literal} (hc : c∈f) (hl : l∈c) :
    l.var<(SAT.encode f).length := by
  have h := (in_list SAT.encodeLiteral hl).trans (in_list SAT.encodeClause hc)
  change (SAT.encodeLiteral l).length≤(SAT.encode f).length at h
  simp only [SAT.encodeLiteral,List.length_cons,SATBounds.writeNat_length] at h
  omega

def incidence (f : CNF) : Matrix f.length (SAT.encode f).length :=
  fun r j p => decide ((⟨j.val,p⟩ : Literal) ∈ f.get r)

private theorem lit_true (a : SAT.Assignment) (l : Literal) :
    SAT.evalLiteral a l=true ↔ l.positive=a l.var := by
  obtain ⟨v,p⟩ := l
  cases p <;> cases h : a v <;> simp [SAT.evalLiteral,h]

theorem preserves (f : CNF) : Satisfiable f ↔ ∃ x, models (incidence f) x := by
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨fun j => a j.val,fun r => ?_⟩
    obtain ⟨l,hl,ok⟩ := List.any_eq_true.mp (List.all_eq_true.mp ha (f.get r) (List.get_mem f r))
    let j : Fin (SAT.encode f).length := ⟨l.var,index_lt (List.get_mem f r) hl⟩
    refine ⟨j,decide_eq_true ?_⟩
    change (⟨l.var,a l.var⟩ : Literal) ∈ f.get r
    rw [←(lit_true a l).1 ok]
    exact hl
  · rintro ⟨x,hx⟩
    let a (v : Nat) := if h : v<(SAT.encode f).length then x ⟨v,h⟩ else false
    refine ⟨a,List.all_eq_true.mpr ?_⟩
    intro c hc
    obtain ⟨r,hr⟩ := List.get_of_mem hc
    obtain ⟨j,ok⟩ := hx r
    refine List.any_eq_true.mpr ⟨⟨j.val,x j⟩,?_,(lit_true a _).2 ?_⟩
    · rw [←hr]
      exact of_decide_eq_true ok
    · simp [a,j.isLt]

def table (f : CNF) := pack (source (incidence f))

theorem table_correct (f : CNF) : Satisfiable f ↔ sourceLanguage (table f) := by
  rw [preserves]
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨source (incidence f),x,rfl,?_⟩
    rw [matrix_source]
    exact hx
  · rintro ⟨z,x,eq,hx⟩
    have parsed := congrArg (parse (fun c n => c*n*2)) eq
    simp only [table,parse_pack,Option.some.injEq] at parsed
    subst z
    rw [matrix_source] at hx
    exact ⟨x,hx⟩

theorem table_length (f : CNF) :
    let L := (SAT.encode f).length
    (table f).length≤2*L^2+2*L+2 := by
  let L := (SAT.encode f).length
  have c : f.length≤L := by dsimp only [L,SAT.encode,SAT.writeList]; simp only [List.length_append,SATBounds.writeNat_length]; omega
  rw [table,length_pack]
  change f.length+L+2+f.length*L*2≤2*L^2+2*L+2
  have h := Nat.mul_le_mul_right L c
  rw [pow_two]
  omega

/-- Re-encoding checks the canonical word before handing it to the dense interface. -/
def toDense (xs : Word) : Word :=
  match SAT.decode xs with
  | none => []
  | some f => if SAT.encode f=xs then table f else []

private theorem empty_source : ¬sourceLanguage [] := by
  rintro ⟨z,x,eq,_⟩
  have h := congrArg List.length eq
  rw [length_pack] at h
  simp at h
  omega

theorem correct (xs : Word) : SAT.SAT xs ↔ sourceLanguage (toDense xs) := by
  constructor
  · rintro ⟨f,rfl,h⟩
    simpa [toDense] using (table_correct f).1 h
  · cases h : SAT.decode xs with
    | none => simp [toDense,h,empty_source]
    | some f =>
      by_cases eq : SAT.encode f=xs
      · intro sat
        simp only [toDense,h,ite_eq_left eq] at sat
        exact ⟨f,eq,(table_correct f).2 sat⟩
      · simp [toDense,h,eq,empty_source]

theorem size (xs : Word) : (toDense xs).length≤2*xs.length^2+2*xs.length+2 := by
  cases h : SAT.decode xs with
  | none => simp [toDense,h]
  | some f =>
    by_cases eq : SAT.encode f=xs
    · subst xs
      simpa [toDense] using table_length f
    · simp [toDense,h,eq]

theorem reduction_of_converter (h : PolyTime toDense) : PolyRed SAT.SAT KleinOctantBinaryGrid.language :=
  ⟨_,polyTime_comp KleinOctantBinaryReduction.compiler_polytime h,
    fun xs => (correct xs).trans (KleinOctantBinaryCNF.correct (toDense xs))⟩


end D5.S3.Geometry.AngularReadouts.KleinOctantLiteralListReduction
