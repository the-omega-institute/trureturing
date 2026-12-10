/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueGraph
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueGraph
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A variable choice rules out a false occurrence and every occurrence following an already true literal in its row. Each satisfied clause has exactly one surviving occurrence. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATClauseFreeVariables

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueGraph
open Complexity.SAT KleinOctantSATClauseConflictGraph KleinOctantSATClauseFreeVariables
set_option autoImplicit false
variable (f : CNF)

abbrev Vertex := (Var f × Bool) ⊕ Occ f
abbrev Block := Var f ⊕ Fin f.length
def block : Vertex f → Block f := Sum.elim (Sum.inl ∘ Prod.fst) (Sum.inr ∘ row f)

def bad (v : Var f) (b : Bool) (i : Occ f) : Prop :=
  (v = name f i ∧ b ≠ (lit f i).positive) ∨
  ∃ j : Occ f, row f j = row f i ∧ j < i ∧ v = name f j ∧ b = (lit f j).positive

instance (v : Var f) (b : Bool) (i : Occ f) : Decidable (bad f v b i) := by
  unfold bad
  infer_instance

def adjacent : Vertex f → Vertex f → Prop
  | .inl x, .inl y => x.1 = y.1 ∧ x.2 ≠ y.2
  | .inr i, .inr j => row f i = row f j ∧ i ≠ j
  | .inl x, .inr i | .inr i, .inl x => bad f x.1 x.2 i

instance (x y : Vertex f) : Decidable (adjacent f x y) := by
  cases x <;> cases y <;> unfold adjacent <;> infer_instance

theorem symmetric (x y : Vertex f) : adjacent f x y → adjacent f y x := by
  cases x <;> cases y <;> simp only [adjacent]
  all_goals first | exact id | exact fun ⟨h,n⟩ => ⟨h.symm,n.symm⟩

theorem same_block {x y : Vertex f} (h : block f x = block f y) (n : x ≠ y) :
    adjacent f x y := by
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      exact ⟨Sum.inl.inj h,fun e => n (congrArg Sum.inl (Prod.ext (Sum.inl.inj h) e))⟩
    | inr y => cases h
  | inr x =>
    cases y with
    | inl y => cases h
    | inr y => exact ⟨Sum.inr.inj h,fun e => n (congrArg Sum.inr e)⟩

def holds (a : Var f → Bool) (i : Occ f) := a (name f i) = (lit f i).positive
def first (a : Var f → Bool) (i : Occ f) :=
  holds f a i ∧ ∀ j : Occ f, row f j = row f i → j < i → ¬holds f a j

instance (a : Var f → Bool) (i : Occ f) : Decidable (first f a i) := by
  unfold first holds
  infer_instance

theorem first_iff (a : Var f → Bool) (i : Occ f) :
    first f a i ↔ ∀ v, ¬bad f v (a v) i := by
  constructor
  · rintro ⟨t,earlier⟩ v (⟨rfl,h⟩ | ⟨j,r,lt,rfl,h⟩)
    · exact h t
    · exact earlier j r lt h
  · intro ok
    exact ⟨by
      by_contra h
      exact ok _ (Or.inl ⟨rfl,h⟩),
      fun j r lt h => ok _ (Or.inr ⟨j,r,lt,rfl,h⟩)⟩

theorem first_unique {a : Var f → Bool} {i j : Occ f} (r : row f i = row f j)
    (hi : first f a i) (hj : first f a j) : i = j := by
  rcases lt_trichotomy i j with lt | eq | gt
  · exact (hj.2 i r lt hi.1).elim
  · exact eq
  · exact (hi.2 j r.symm gt hj.1).elim

theorem first_rows (a : Var f → Bool) :
    evalCNF (assign f a) f = true ↔ ∀ r : Fin f.length, ∃ i, row f i = r ∧ first f a i := by
  classical
  rw [KleinOctantSATClauseTransversals.eval_iff]
  have lit_true (i : Occ f) : evalLiteral (assign f a) (lit f i) = true ↔ holds f a i := by
    rw [KleinOctantSATClauseTransversals.truth, at_name, holds]
  constructor
  · rintro ⟨p⟩ r
    let xs := Finset.univ.filter (fun i : Occ f => row f i = r ∧ holds f a i)
    have mem (i : Occ f) : i ∈ xs ↔ row f i = r ∧ holds f a i := by simp [xs]
    have nonempty : xs.Nonempty := ⟨(p r).val, (mem _).mpr ⟨(p r).property.1,
      (lit_true _).mp (p r).property.2⟩⟩
    obtain ⟨hr,ht⟩ := (mem _).mp (xs.min'_mem nonempty)
    exact ⟨xs.min' nonempty, hr, ht, fun j eq lt t =>
      (not_le_of_gt lt) (xs.min'_le _ ((mem j).mpr ⟨eq.trans hr,t⟩))⟩
  · intro h
    choose i hr ht using h
    exact ⟨fun r => ⟨i r,hr r,(lit_true _).mpr (ht r).1⟩⟩

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueGraph
