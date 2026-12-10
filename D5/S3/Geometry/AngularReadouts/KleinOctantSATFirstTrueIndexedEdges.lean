/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueIndexedEdges
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueIndexedEdges
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Decide every edge from the numeric vertex identifiers, original source bits and combined directory, using the row-body offset to read literal prefixes without any parsed formula at query time. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueIndexedLookup

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueIndexedEdges
open Complexity SAT KleinOctantSATClauseConflictGraph KleinOctantSATClauseFreeVariables
open KleinOctantSATFirstTrueGraph KleinOctantSATFirstTrueTable
open KleinOctantSATFirstTrueIndexedLookup
open KleinOctantSATFirstTrueSourceAddress (before prior)
open KleinOctantSATFirstTrueClauseScan (conflict fields)
set_option autoImplicit false

/-- Parse the addressed column within the row identified by its physical offset. -/
def mixed (src : Complexity.Word) (v : ℕ) (b : Bool) (col base : ℕ) : Bool :=
  (do
    let (pre,rest) ← readMany readLiteral col (src.drop base)
    let (l,_) ← readLiteral rest
    return decide (conflict v b pre l)).getD false

theorem mixed_correct (f : CNF) (v : Var f) (b : Bool) (i : Occ f) :
    mixed (SAT.encode f) v.val b (prior f i).length (before f (row f i)).length=true ↔
      adjacent f (.inl (v,b)) (.inr i) := by
  obtain ⟨tail,hs⟩ := KleinOctantSATFirstTrueSourceAddress.source_split f i
  have parse := readMany_writeValues readLiteral encodeLiteral readLiteral_encodeLiteral (prior f i)
    (encodeLiteral (lit f i)++tail)
  rw [mixed,hs,List.drop_left]
  simp [fields,parse]
  exact KleinOctantSATFirstTrueSourceAddress.local_iff f v b i

def test (src : Complexity.Word) : Location → Location → Bool
  | .inl (v,b),.inl (u,c) => v==u && b != c
  | .inr (col,base),.inr (j,addr) => base==addr && col != j
  | .inl (v,b),.inr (col,base) | .inr (col,base),.inl (v,b) => mixed src v b col base

theorem test_correct (f : CNF) (x y : Vertex f) :
    test (SAT.encode f) (location f x) (location f y)=true ↔ adjacent f x y := by
  cases x with
  | inl x =>
    rcases x with ⟨v,b⟩
    cases y with
    | inl y =>
      rcases y with ⟨u,c⟩
      change (v.val==u.val && b != c)=true ↔ v=u ∧ b≠c
      simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne,Subtype.ext_iff]
    | inr i => exact mixed_correct f v b i
  | inr i =>
    cases y with
    | inl y => rcases y with ⟨v,b⟩; exact mixed_correct f v b i
    | inr j => simpa [test,location] using (occurrence_edge f i j).symm

def edge (src index : Complexity.Word) (i j : ℕ) :=
  ((locate index i).bind fun x => (locate index j).map (test src x)).getD false

theorem edge_number (f : CNF) (x y : Vertex f) :
    edge (SAT.encode f) (indexFile f) (number f x).val (number f y).val=true ↔ adjacent f x y := by
  simp [edge,locate_number,test_correct]

theorem edge_outside (f : CNF) (i j : ℕ) (h : width f ≤ i ∨ width f ≤ j) :
    edge (SAT.encode f) (indexFile f) i j=false := by
  rcases h with h|h
  · simp [edge,locate_outside f i h]
  · simp [edge,locate_outside f j h]

/-- Extensional equality at all natural-number inputs, including both out-of-range cases. -/
theorem edge_eq (f : CNF) (i j : ℕ) : edge (SAT.encode f) (indexFile f) i j =
    KleinOctantSATFirstTrueEdgeEnumeration.edgeAt f i j := by
  by_cases hi : i<width f <;> by_cases hj : j<width f
  · let a : Fin (width f) := ⟨i,hi⟩
    let b : Fin (width f) := ⟨j,hj⟩
    apply Bool.eq_iff_iff.mpr
    have h := edge_number f ((number f).symm a) ((number f).symm b)
    simpa only [Equiv.apply_symm_apply] using h.trans (KleinOctantSATFirstTrueEdgeEnumeration.numbered f a b).symm
  all_goals
    first
    | have e := Nat.le_of_not_gt hi
      rw [edge_outside f i j (Or.inl e)]
      simp [KleinOctantSATFirstTrueEdgeEnumeration.edgeAt,KleinOctantSATFirstTrueVertexNumbers.decode_outside f i e]
    | have e := Nat.le_of_not_gt hj
      rw [edge_outside f i j (Or.inr e)]
      simp [KleinOctantSATFirstTrueEdgeEnumeration.edgeAt,KleinOctantSATFirstTrueVertexNumbers.decode_outside f j e]

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueIndexedEdges
