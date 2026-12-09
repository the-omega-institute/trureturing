/- GID: D5/S3/Geometry/AngularReadouts/FiniteReachabilityScan
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/FiniteReachabilityScan
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A finite set of reached vertices grows until closed. Scanning for at most as many rounds as vertices decides reflexive transitive reachability without enumerating paths. -/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Relation
import Mathlib.Tactic

namespace D5.S3.Geometry.AngularReadouts.FiniteReachabilityScan
set_option autoImplicit false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (edge : V → V → Bool)

def grow (s : Finset V) : Finset V := s ∪ Finset.univ.filter (fun v => ∃ u∈s, edge u v=true)
def rounds (a : V) : ℕ → Finset V
  | 0 => {a}
  | k+1 => grow edge (rounds a k)

private theorem mem_grow (s : Finset V) (v : V) :
    v ∈ grow edge s ↔ v∈s ∨ ∃ u∈s, edge u v=true := by simp [grow]

private theorem growth (a : V) (k : ℕ) : rounds edge a (k+1)=rounds edge a k ∨ k+1 ≤ (rounds edge a k).card := by
  induction k with
  | zero => exact Or.inr (by simp [rounds])
  | succ k ih =>
    rcases ih with same|large
    · exact Or.inl (congrArg (grow edge) same)
    · by_cases eq : rounds edge a (k+2)=rounds edge a (k+1)
      · exact Or.inl eq
      · right
        have sub : rounds edge a k ⊆ rounds edge a (k+1) := Finset.subset_union_left
        have ne : rounds edge a k≠rounds edge a (k+1) := fun h => eq (congrArg (grow edge) h.symm)
        have strict := Finset.card_lt_card (ssubset_of_subset_of_ne sub ne)
        omega

def check (a b : V) := decide (b∈rounds edge a (Fintype.card V))

theorem check_iff (a b : V) : check edge a b=true ↔ Relation.ReflTransGen (fun x y => edge x y=true) a b := by
  have stable : grow edge (rounds edge a (Fintype.card V))=rounds edge a (Fintype.card V) := by
    rcases growth edge a (Fintype.card V) with yes|no
    · exact yes
    · have h := (rounds edge a (Fintype.card V)).card_le_univ; omega
  have source (k) : a∈rounds edge a k := by
    induction k with
    | zero => simp [rounds]
    | succ k ih => exact (mem_grow edge ..).mpr (Or.inl ih)
  simp only [check,decide_eq_true_eq]
  constructor
  · suffices ∀ k u, u∈rounds edge a k → Relation.ReflTransGen (fun x y => edge x y=true) a u from this _ b
    intro k
    induction k with
    | zero =>
      intro u h
      obtain rfl : u=a := by simpa [rounds] using h
      exact .refl
    | succ k ih =>
      intro u h
      rcases (mem_grow edge ..).mp h with yes|⟨v,prev,step⟩
      · exact ih _ yes
      · exact (ih _ prev).tail step
  · intro h
    induction h with
    | refl => exact source _
    | tail _ step ih => rw [←stable]; exact (mem_grow edge ..).mpr (Or.inr ⟨_,ih,step⟩)

end D5.S3.Geometry.AngularReadouts.FiniteReachabilityScan
