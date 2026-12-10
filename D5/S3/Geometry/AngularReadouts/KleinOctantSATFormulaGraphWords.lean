/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFormulaGraphWords
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFormulaGraphWords
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A total SAT-to-colouring word function serializes the exact edge list into the previous reduction's binary source language, with explicit output length bounds. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFormulaColorGraph
import D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisGraphTransducer

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFormulaGraphWords
open Complexity KleinOctantSATClauseColorChain KleinOctantSATFormulaColorGraph
open KleinOctantSATAxisTableWords (Table file parse parse_iff emit)
open KleinOctantSATAxisColorReduction (Colorable Source endpoints)
open KleinOctantSATSharedAxisFaces (Axis)
set_option autoImplicit false

private def table (v : ℕ) (es : Edges) (h : Fits v es) : Table 2 where
  vertices := v
  rows := es.length
  atIndex i :=
    let e := es.get i
    let bound := h e (List.get_mem es i)
    ![⟨e.1,bound.1⟩,⟨e.2,bound.2⟩]

def edgeBits (e : ℕ × ℕ) := SAT.writeNat e.1++SAT.writeNat e.2
def serialize (v : ℕ) (es : Edges) := SAT.writeNat v++SAT.writeNat es.length++es.flatMap edgeBits

private theorem table_layout (v : ℕ) (es : Edges) (h : Fits v es) : file (table v es h)=serialize v es := by
  unfold file serialize
  congr 1
  have row (i : Fin es.length) : emit (fun x => SAT.writeNat x.val) ((table v es h).atIndex i)=edgeBits (es.get i) := by
    simp [emit,table,List.ofFn_succ,edgeBits]
  change (List.ofFn _).flatMap _=_
  rw [List.flatMap_def,List.flatMap_def,List.map_ofFn]
  apply congrArg List.flatten
  rw [← List.ofFn_getElem_eq_map es edgeBits]
  exact congrArg List.ofFn (funext row)

private theorem table_correct (v : ℕ) (es : Edges) (h : Fits v es) : Colorable (table v es h) ↔ ∃ d, Good d es := by
  constructor
  · rintro ⟨a,ok⟩
    let d (i : ℕ) : Axis := if hi : i<v then a ⟨i,hi⟩ else 0
    refine ⟨d,?_⟩
    intro e he
    obtain ⟨j,hj,eq⟩ := List.getElem_of_mem he
    subst e
    have := ok ⟨j,hj⟩
    simpa [d,(h _ he).1,(h _ he).2,endpoints,table] using this
  · rintro ⟨d,ok⟩
    exact ⟨fun i => d i.val,fun j => ok _ (List.get_mem es j)⟩

theorem source_serialize (v : ℕ) (es : Edges) (h : Fits v es) : Source (serialize v es) ↔ ∃ d, Good d es := by
  have parsed := (parse_iff (serialize v es) (table v es h)).mpr (table_layout v es h).symm
  constructor
  · rintro ⟨G,hG,ok⟩; rw [parsed] at hG; cases hG; exact (table_correct ..).mp ok
  · intro good; exact ⟨_,parsed,(table_correct ..).mpr good⟩

def compileFormula (f : SAT.CNF) :=
  let V := (SAT.encode f).length
  serialize (vertices V f) (graph V f)

theorem formula_iff (f : SAT.CNF) : Source (compileFormula f) ↔ SAT.Satisfiable f :=
  (source_serialize _ _ (graph_fits _ _ (encoded_range f))).trans (graph_correct _ _ (encoded_range f))

private theorem read_values {A : Type} (parseOne : SAT.Parser A) (put : A → Word)
    (inv : ∀ w a t, parseOne w=some (a,t) → w=put a++t) (n : ℕ) (w t : Word) (xs : List A)
    (ok : SAT.readMany parseOne n w=some (xs,t)) : n=xs.length ∧ w=SAT.writeValues put xs++t := by
  induction n generalizing w xs with
  | zero =>
    cases ok
    simp [SAT.writeValues]
  | succ n ih =>
    obtain ⟨⟨a,s⟩,h₁,h⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨ys,u⟩,h₂,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    obtain ⟨num,word⟩ := ih s ys h₂
    simp [SAT.writeValues,inv w a s h₁,word,num]

private theorem read_list {A : Type} (one : SAT.Parser A) (put : A → Word)
    (inv : ∀ w a t, one w=some (a,t) → w=put a++t) (w : Word) (xs : List A) (t : Word)
    (h : SAT.readList one w=some (xs,t)) : w=SAT.writeList put xs++t := by
  obtain ⟨⟨n,s⟩,h₁,h₂⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rfl,body⟩ := read_values one put inv n s t xs h₂
  simp [SAT.writeList,SAT.readNat_eq_some h₁,body]

private theorem read_literal (w : Word) (l : SAT.Literal) (t : Word) (h : SAT.readLiteral w=some (l,t)) :
    w=SAT.encodeLiteral l++t := by
  cases w with
  | nil => contradiction
  | cons b w =>
    obtain ⟨⟨n,s⟩,hn,eq⟩ := Option.bind_eq_some_iff.mp h
    cases eq
    simp [SAT.encodeLiteral,SAT.readNat_eq_some hn]

theorem decode_iff (w : Word) (f : SAT.CNF) : SAT.decode w=some f ↔ w=SAT.encode f := by
  constructor
  · intro h
    unfold SAT.decode at h
    cases hp : SAT.readCNF w with
    | none => simp [hp] at h
    | some p =>
      obtain ⟨g,t⟩ := p
      cases t with
      | cons b t => simp [hp] at h
      | nil =>
        simp only [hp,Option.some.injEq] at h
        subst g
        have := read_list _ _ (read_list _ _ read_literal) w f [] hp
        simpa [SAT.encode,SAT.encodeClause] using this
  · rintro rfl; exact SAT.decode_encode f

/-- Ill-formed SAT files are sent to the empty word, which cannot be a graph file. -/
def reduce (w : Word) := (SAT.decode w).elim [] compileFormula

theorem word_iff (w : Word) : SAT.SAT w ↔ Source (reduce w) := by
  cases h : SAT.decode w with
  | none =>
    have invalid : ¬SAT.SAT w := by rintro ⟨f,rfl,_⟩; simp at h
    have empty : ¬Source [] := by rintro ⟨G,h,_⟩; simp [parse,SAT.readNat] at h
    simp [reduce,h,invalid,empty]
  | some f =>
    obtain rfl := (decode_iff ..).mp h
    simp [reduce,formula_iff]

theorem faces_iff (w : Word) : SAT.SAT w ↔ KleinOctantSATAxisFaceNP.faces (KleinOctantSATAxisColorReduction.reduce (reduce w)) := by
  rw [word_iff,KleinOctantSATAxisFaceNP.witness_iff,KleinOctantSATAxisColorReduction.word_reduction]

theorem counts_bound (f : SAT.CNF) : occurrences f+f.length≤(SAT.encode f).length := by
  have clause (c : SAT.Clause) : c.length≤(SAT.encodeClause c).length := by
    induction c with
    | nil => simp
    | cons l c ih => rw [List.length_cons,Complexity.SATBounds.encodeClause_cons_length]; omega
  induction f with
  | nil => simp [occurrences]
  | cons c f ih =>
    have := clause c
    simp only [occurrences,List.flatten_cons,List.length_append,List.length_cons,Complexity.SATBounds.encode_cons_length] at *
    omega

theorem output_bits (w : Word) : (reduce w).length≤150*(w.length+1)^2 := by
  cases h : SAT.decode w with
  | none => simp [reduce,h]
  | some f =>
    obtain rfl := (decode_iff ..).mp h
    let L := (SAT.encode f).length
    have hfit := graph_fits L f (encoded_range f)
    have b := (KleinOctantSATAxisTableWords.file_bounds (table _ _ hfit)).2
    rw [table_layout] at b
    change (serialize (vertices L f) (graph L f)).length ≤ vertices L f+(graph L f).length+2+
      (graph L f).length*(2*vertices L f) at b
    have counts := counts_bound f
    rw [graph_length] at b
    have hv : vertices L f≤3+5*L := by dsimp [L,vertices,pos] at *; omega
    have he : 3+3*L+5*occurrences f+f.length≤3+8*L := by dsimp [L] at *; omega
    have prod := Nat.mul_le_mul he (Nat.mul_le_mul_left 2 hv)
    simp only [reduce,h,Option.elim_some,compileFormula]
    change _≤150*(L+1)^2
    nlinarith only [b,hv,he,prod]

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFormulaGraphWords
