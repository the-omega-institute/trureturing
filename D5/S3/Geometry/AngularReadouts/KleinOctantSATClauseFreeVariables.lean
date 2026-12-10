/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATClauseFreeVariables
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATClauseFreeVariables
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Counting assignments only on variables appearing in the formula, each quota-sized independent set has exactly two raised to its number of unmentioned variables many extensions. Counting incidence pairs both ways includes both multiplicities. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATClauseWitnessCount

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATClauseFreeVariables
open Complexity.SAT KleinOctantSATClauseConflictGraph KleinOctantSATClauseTransversals KleinOctantSATClauseWitnessCount
open scoped Classical
set_option autoImplicit false
variable (f : CNF)
def names := Finset.univ.image fun i : Occ f => (lit f i).var
abbrev Var := ↥(names f)
def name (i : Occ f) : Var f := ⟨(lit f i).var,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
def assign (b : Var f → Bool) (i : ℕ) := if hi : i∈names f then b ⟨i,hi⟩ else false
theorem at_name (b : Var f → Bool) (i : Occ f) : assign f b (lit f i).var=b (name f i) := by
  have h : (lit f i).var ∈ names f := (name f i).property
  rw [assign,dite_eq_left h]
  rfl

variable (s : Top f)
def Used (v : Var f) := ∃ i,s.val i=true ∧ name f i=v
abbrev Free := {v : Var f // ¬Used f s v}
abbrev Extensions := {b : Var f → Bool // Agrees f (assign f b) s}

private noncomputable def base : Assignment := (extend_assignment f s).choose
private theorem base_true (i : Occ f) (h : s.val i=true) : base f s (lit f i).var=(lit f i).positive :=
  (truth _ _).mp ((extend_assignment f s).choose_spec i h)

noncomputable def complete (u : Free f s → Bool) : Var f → Bool := fun v =>
  if h : Used f s v then base f s v.val else u ⟨v,h⟩

noncomputable def extensionsEquiv : Extensions f s ≃ (Free f s → Bool) where
  toFun b := fun v => b.val v.val
  invFun u := ⟨complete f s u,by
    intro i h
    apply (truth _ _).mpr
    rw [at_name]
    have mem : Used f s (name f i) := ⟨i,h,rfl⟩
    rw [complete,dite_eq_left mem]
    exact base_true f s i h⟩
  left_inv b := by
    apply Subtype.ext; funext v
    by_cases h : Used f s v
    · obtain ⟨i,hi,rfl⟩ := h
      have mem : Used f s (name f i) := ⟨i,hi,rfl⟩
      have val := (truth _ _).mp (b.property i hi)
      rw [at_name] at val
      change complete f s (fun v => b.val v.val) (name f i)=b.val (name f i)
      rw [complete,dite_eq_left mem]
      exact (base_true f s i hi).trans val.symm
    · simp [complete,h]
  right_inv u := by funext v; simp [complete,v.property]

theorem extension_count : Fintype.card (Extensions f s)=2^Fintype.card (Free f s) := by
  rw [Fintype.card_congr (extensionsEquiv f s),Fintype.card_fun,Fintype.card_bool]

private theorem agreements (b : Var f → Bool) :
    (∑ s : Top f,if Agrees f (assign f b) s then 1 else 0) =
      Fintype.card (Fibre f (assign f b)) := by
  rw [Fintype.card_subtype]; simp

theorem double_count :
    (∑ b : Var f → Bool,∏ r : Fin f.length,
      Fintype.card {i : Occ f // row f i=r ∧ evalLiteral (assign f b) (lit f i)=true}) =
    ∑ s : Top f,2^Fintype.card (Free f s) := by
  simp_rw [←KleinOctantSATClauseWitnessCount.count,←agreements]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [←extension_count,Fintype.card_subtype]
  simp

end D5.S3.Geometry.AngularReadouts.KleinOctantSATClauseFreeVariables
