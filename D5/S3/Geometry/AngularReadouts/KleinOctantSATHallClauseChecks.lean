/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATHallClauseChecks
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATHallClauseChecks
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Signed implication checks enforce arbitrary positive and negative monotone clauses. For each assignment the absent positive checks and present negative checks range independently over the unsatisfied clauses. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATHallImplications
import Mathlib.Data.Nat.Choose.Sum

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATHallClauseChecks
set_option autoImplicit false

open Finset Equiv KleinOctantSATHallImplications
variable {v p q : ℕ}

abbrev Site (v p q : ℕ) := Fin v ⊕ (Fin p ⊕ Fin q)
def index (v p q : ℕ) : Site v p q ≃ Fin (v+(p+q)) :=
  ((Equiv.refl (Fin v)).sumCongr finSumFinEquiv).trans finSumFinEquiv
abbrev Sets (v p q : ℕ) := Finset (Fin v) × (Finset (Fin p) × Finset (Fin q))

def unpacked (s : Sets v p q) : Finset (Site v p q) := s.1.disjSum (s.2.1ᶜ.disjSum s.2.2)

def bundle : Sets v p q ≃ Finset (Fin (v+(p+q))) where
  toFun s := (index v p q).finsetCongr (unpacked s)
  invFun t :=
    let raw := (index v p q).finsetCongr.symm t
    (raw.toLeft,(raw.toRight.toLeftᶜ,raw.toRight.toRight))
  left_inv := by rintro ⟨s,u,z⟩; simp only [symm_apply_apply,unpacked,toLeft_disjSum,toRight_disjSum,compl_compl]
  right_inv := by intro t; simp [unpacked,toLeft_disjSum_toRight]

def rawArc (P : Fin p → Finset (Fin v)) (N : Fin q → Finset (Fin v)) :
    Site v p q → Site v p q → Bool
  | .inl i, .inr (.inl j) => decide (i∈P j)
  | .inr (.inr j), .inl i => decide (i∈N j)
  | _,_ => false

def arcs (P : Fin p → Finset (Fin v)) (N : Fin q → Finset (Fin v)) :
    Arcs (v+(p+q)) := fun i j => rawArc P N ((index v p q).symm i) ((index v p q).symm j)

def missedPos (P : Fin p → Finset (Fin v)) (s : Finset (Fin v)) := univ.filter fun j => Disjoint s (P j)
def missedNeg (N : Fin q → Finset (Fin v)) (s : Finset (Fin v)) := univ.filter fun j => N j⊆s

theorem closed_iff (P : Fin p → Finset (Fin v)) (N : Fin q → Finset (Fin v)) (s : Sets v p q) :
    Closed (arcs P N) (bundle s) ↔ s.2.1⊆missedPos P s.1 ∧ s.2.2⊆missedNeg N s.1 := by
  have eq : Closed (arcs P N) (bundle s) ↔
      ∀ a∈unpacked s, ∀ b, b∉unpacked s → rawArc P N a b=false := by
    have mem (u : Site v p q) : index v p q u∈bundle s ↔ u∈unpacked s := by simp [bundle,finsetCongr_apply]
    constructor
    · intro h a ha b hb
      simpa [arcs] using h _ ((mem a).mpr ha) _ (mem_compl.mpr (mt (mem b).mp hb))
    · intro h i hi j hj
      obtain ⟨a,rfl⟩ := (index v p q).surjective i
      obtain ⟨b,rfl⟩ := (index v p q).surjective j
      simpa [arcs] using h a ((mem a).mp hi) b (mt (mem b).mpr (mem_compl.mp hj))
  rw [eq]
  constructor
  · intro h
    constructor
    · intro j hj
      simp only [missedPos,mem_filter,mem_univ,true_and,disjoint_left]
      intro i hi bad
      have e := h (.inl i) (by simpa [unpacked] using hi) (.inr (.inl j)) (by simpa [unpacked] using hj)
      simp [rawArc,bad] at e
    · intro j hj
      simp only [missedNeg,mem_filter,mem_univ,true_and]
      intro i hi
      by_contra out
      have e := h (.inr (.inr j)) (by simpa [unpacked] using hj) (.inl i) (by simpa [unpacked] using out)
      simp [rawArc,hi] at e
  · rintro ⟨hp,hn⟩ (i|j|j) hi (t|a|b) out <;> simp only [rawArc]
    · simp [unpacked] at hi out
      exact decide_eq_false ((disjoint_left.mp (mem_filter.mp (hp out)).2) hi)
    · simp [unpacked] at hi out
      exact decide_eq_false (fun h => out ((mem_filter.mp (hn hi)).2 h))

def positiveWeight : Site v p q → ℚ
  | .inr (.inr _) => -1
  | _ => 1

def negativeWeight : Site v p q → ℚ
  | .inr (.inl _) => -1
  | _ => 1

def yes (v p q : ℕ) := positiveWeight ∘ (index v p q).symm
def no (v p q : ℕ) := negativeWeight ∘ (index v p q).symm

private theorem compl_unpack (s : Sets v p q) : (unpacked s)ᶜ=s.1ᶜ.disjSum (s.2.1.disjSum s.2.2ᶜ) := by
  ext i
  rcases i with i|j|j <;> simp [unpacked]

theorem sign (s : Sets v p q) :
    (∏ i ∈ bundle s,yes v p q i)*(∏ j ∈ (bundle s)ᶜ,no v p q j)=
      (-1:ℚ)^s.2.1.card*(-1:ℚ)^s.2.2.card := by
  have comp : (bundle s)ᶜ=(index v p q).finsetCongr ((unpacked s)ᶜ) := by
    ext i
    obtain ⟨j,rfl⟩ := (index v p q).surjective i
    simp [bundle,finsetCongr_apply]
  rw [comp,compl_unpack]
  simp [bundle,unpacked,finsetCongr_apply,prod_map,prod_disjSum,yes,no,positiveWeight,negativeWeight,mul_comm]


end D5.S3.Geometry.AngularReadouts.KleinOctantSATHallClauseChecks
