/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantListCodec
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantListCodec
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Every successful list parse determines the exact consumed prefix. On arbitrary words the dense converter therefore needs only the parser decision and the parsed clauses. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantLiteralListReduction

namespace D5.S3.Geometry.AngularReadouts.KleinOctantListCodec
set_option autoImplicit false
open Complexity

theorem literal_prefix {xs tail : Word} {l : SAT.Literal} (h : SAT.readLiteral xs=some (l,tail)) :
    xs=SAT.encodeLiteral l++tail := by
  cases xs with
  | nil => simp [SAT.readLiteral] at h
  | cons sign ys =>
    cases e : SAT.readNat ys with
    | none => simp [SAT.readLiteral,e] at h
    | some p =>
      obtain ⟨v,t⟩ := p
      simp [SAT.readLiteral,e] at h
      obtain ⟨rfl,rfl⟩ := h
      rw [SAT.readNat_eq_some e]
      rfl

private theorem many_prefix {α : Type} (encode : α → Word) (parse : SAT.Parser α)
    (reads : ∀ {w a t}, parse w=some (a,t) → w=encode a++t)
    (n : ℕ) {xs tail : Word} {as : List α} (h : SAT.readMany parse n xs=some (as,tail)) :
    as.length=n ∧ xs=SAT.writeValues encode as++tail := by
  induction n generalizing xs as tail with
  | zero =>
    change some ([],xs)=some (as,tail) at h
    cases h
    exact ⟨rfl,rfl⟩
  | succ n ih =>
    cases a : parse xs with
    | none => simp [SAT.readMany,a] at h
    | some p =>
      obtain ⟨v,ys⟩ := p
      cases b : SAT.readMany parse n ys with
      | none => simp [SAT.readMany,a,b] at h
      | some q =>
        obtain ⟨vs,zs⟩ := q
        simp [SAT.readMany,a,b] at h
        obtain ⟨rfl,rfl⟩ := h
        obtain ⟨sz,eq⟩ := ih b
        exact ⟨by simp [sz],by rw [reads a,eq,SAT.writeValues,List.append_assoc]⟩

private theorem list_prefix {α : Type} (encode : α → Word) (parse : SAT.Parser α)
    (reads : ∀ {w a t}, parse w=some (a,t) → w=encode a++t)
    {xs tail : Word} {as : List α} (h : SAT.readList parse xs=some (as,tail)) :
    xs=SAT.writeList encode as++tail := by
  cases e : SAT.readNat xs with
  | none => simp [SAT.readList,e] at h
  | some p =>
    obtain ⟨n,ys⟩ := p
    have h' : SAT.readMany parse n ys=some (as,tail) := by simpa [SAT.readList,e] using h
    obtain ⟨sz,eq⟩ := many_prefix encode parse reads n h'
    rw [SAT.readNat_eq_some e,eq,SAT.writeList,sz,List.append_assoc]

theorem clause_prefix {xs tail : Word} {c : SAT.Clause} (h : SAT.readClause xs=some (c,tail)) :
    xs=SAT.encodeClause c++tail :=
  list_prefix SAT.encodeLiteral SAT.readLiteral literal_prefix h

theorem formula_prefix {xs tail : Word} {f : SAT.CNF} (h : SAT.readCNF xs=some (f,tail)) :
    xs=SAT.encode f++tail :=
  list_prefix SAT.encodeClause SAT.readClause clause_prefix h

theorem decode_iff {xs : Word} {f : SAT.CNF} : SAT.decode xs=some f ↔ xs=SAT.encode f := by
  constructor
  · intro ok
    cases h : SAT.readCNF xs with
    | none => simp [SAT.decode,h] at ok
    | some p =>
      obtain ⟨g,t⟩ := p
      cases t with
      | nil =>
        simp [SAT.decode,h] at ok
        subst g
        simpa using formula_prefix h
      | cons b tail => simp [SAT.decode,h] at ok
  · rintro rfl
    exact SAT.decode_encode _

theorem converter_eq (xs : Word) : KleinOctantLiteralListReduction.toDense xs=
    (SAT.decode xs).elim [] KleinOctantLiteralListReduction.table := by
  cases h : SAT.decode xs with
  | none => simp [KleinOctantLiteralListReduction.toDense,h]
  | some f => simp [KleinOctantLiteralListReduction.toDense,h,(decode_iff.mp h).symm]


end D5.S3.Geometry.AngularReadouts.KleinOctantListCodec
