/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATEmptyLineThreshold
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATEmptyLineThreshold
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A signed threshold with two n plus one separated terms, at any given partition, accepts exactly matrices with no empty row or column. A three-by-three Hall obstruction delimits this test for the sparse negative probes. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATBalancedCancellation

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATEmptyLineThreshold
set_option autoImplicit false

open Finset Equiv KleinOctantSATBalancedCellPacking KleinOctantSATMultipleCutBudget
open KleinOctantSATMatchingCutSignature KleinOctantSATCutReassignment KleinOctantSATBalancedCover
open scoped Classical
variable {n : ℕ}
abbrev Line (n : ℕ) := Fin n ⊕ Fin n
def slot : Line n → Fin n → Cell n
  | .inl i,j => (i,j)
  | .inr j,i => (i,j)

private def blank (x : Bits n) (l : Line n) := ∀ k,x (slot l k)=false
private def leftBlank (Q : Finset (Cell n)) (a : View Q) (l : Line n) :=
  ∀ k (h : slot l k∈Q),a ⟨_,h⟩=false
private def rightBlank (Q : Finset (Cell n)) (b : Outside Q) (l : Line n) :=
  ∀ k (h : slot l k∉Q),b ⟨_,h⟩=false

private theorem parts (Q : Finset (Cell n)) (x : Bits n) (l : Line n) :
    leftBlank Q (readLeft Q x) l ∧ rightBlank Q (readRight Q x) l ↔ blank x l := by
  constructor
  · rintro ⟨a,b⟩ k
    by_cases h : slot l k∈Q
    · exact a k h
    · exact b k h
  · intro h
    exact ⟨fun k _ => h k,fun k _ => h k⟩

noncomputable def left (Q : Finset (Cell n)) (a : View Q) : Option (Line n) → ℚ
  | none => 1
  | some l => if leftBlank Q a l then -1 else 0
noncomputable def right (Q : Finset (Cell n)) (b : Outside Q) : Option (Line n) → ℚ
  | none => 1
  | some l => if rightBlank Q b l then 1 else 0

noncomputable def score (Q : Finset (Cell n)) (x : Bits n) : ℚ :=
  ∑ t,left Q (readLeft Q x) t*right Q (readRight Q x) t

theorem width (n : ℕ) : Fintype.card (Option (Line n))=2*n+1 := by simp [Line,two_mul]

private theorem counts (Q : Finset (Cell n)) (x : Bits n) :
    score Q x=1-((univ.filter (blank x)).card:ℚ) := by
  classical
  rw [score,Fintype.sum_option]
  have term (l : Line n) : left Q (readLeft Q x) (some l)*right Q (readRight Q x) (some l) =
      -(if blank x l then (1:ℚ) else 0) := by
    rw [←parts Q x l]
    by_cases a : leftBlank Q (readLeft Q x) l <;> by_cases b : rightBlank Q (readRight Q x) l <;>
      simp [left,right,a,b]
  simp_rw [term]
  rw [Finset.sum_neg_distrib]
  simp only [left,right,mul_one]
  rw [←Finset.sum_filter]
  simp [sub_eq_add_neg]

theorem threshold (Q : Finset (Cell n)) (x : Bits n) : 0<score Q x ↔ ¬EmptyLine x := by
  classical
  rw [counts,sub_pos]
  have eq : ((univ.filter (blank x)).card:ℚ)<1 ↔ (univ.filter (blank x)).card=0 := by
    rw [← Nat.cast_one (R:=ℚ),Nat.cast_lt]
    omega
  rw [eq,card_eq_zero,filter_eq_empty_iff]
  simp only [mem_univ,true_implies]
  constructor
  · rintro h (⟨j,hj⟩|⟨i,hi⟩)
    · exact @h (.inr j) hj
    · exact @h (.inl i) hi
  · intro h l v
    cases l with
    | inl i => exact h (.inr ⟨i,v⟩)
    | inr j => exact h (.inl ⟨j,v⟩)

/-- Two rows share the same sole neighbor. Every column is nonempty. -/
def obstruction : Bits 3 := fun z => decide ((z.1=2) ↔ z.2≠0)

theorem false_accept (Q : Finset (Cell 3)) : 0<score Q obstruction ∧ ¬Matches obstruction := by
  rw [threshold]
  constructor
  · unfold EmptyLine
    decide +kernel
  · rintro ⟨p,h⟩
    have a := h 1
    have b := h 2
    have ha : p 1=2 := by simpa [obstruction] using a
    have hb : p 2=2 := by simpa [obstruction] using b
    exact (by decide : (1:Fin 3)≠2) (p.injective (ha.trans hb.symm))


end D5.S3.Geometry.AngularReadouts.KleinOctantSATEmptyLineThreshold
