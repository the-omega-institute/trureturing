/- GID: D5/S0/Computability/BinaryMachine/PositiveExactOne/PositiveExactOne
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Positive Exact One for the binary uni-domination reduction. -/

import D5.S0.Computability.BinaryMachine.SAT
import Lean.Elab.Tactic.Omega
import Lean.Elab.Tactic.Decide

set_option autoImplicit false

namespace Foucaud45946.PositiveExactOne

open Complexity

/-- The entries of a positive clause are variable indices. -/
structure Triple where
  first : Nat
  second : Nat
  third : Nat
deriving DecidableEq, Repr

abbrev Formula := List Triple

def Triple.vars (t : Triple) : List Nat := [t.first, t.second, t.third]

def Triple.Distinct (t : Triple) : Prop :=
  t.first ≠ t.second ∧ t.first ≠ t.third ∧ t.second ≠ t.third

instance (t : Triple) : Decidable t.Distinct :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem Triple.distinct_iff_nodup (t : Triple) : t.Distinct ↔ t.vars.Nodup := by
  simp [Triple.Distinct, Triple.vars, List.nodup_cons, and_assoc]

def bit (b : Bool) : Nat := if b then 1 else 0

def Triple.Holds (a : SAT.Assignment) (t : Triple) : Prop :=
  bit (a t.first) + bit (a t.second) + bit (a t.third) = 1

def Satisfies (a : SAT.Assignment) (g : Formula) : Prop :=
  ∀ t ∈ g, t.Holds a

def Satisfiable (g : Formula) : Prop :=
  ∃ a : SAT.Assignment, Satisfies a g

def WellFormed (g : Formula) : Prop :=
  ∀ t ∈ g, t.Distinct

def Below (g : Formula) (n : Nat) : Prop :=
  ∀ t ∈ g, t.first < n ∧ t.second < n ∧ t.third < n

@[simp] theorem satisfies_nil (a : SAT.Assignment) : Satisfies a [] := by
  simp [Satisfies]

@[simp] theorem satisfies_cons (a : SAT.Assignment) (t : Triple) (g : Formula) :
    Satisfies a (t :: g) ↔ t.Holds a ∧ Satisfies a g := by
  simp [Satisfies]

@[simp] theorem satisfies_append (a : SAT.Assignment) (g h : Formula) :
    Satisfies a (g ++ h) ↔ Satisfies a g ∧ Satisfies a h := by
  simp [Satisfies, List.mem_append, or_imp, forall_and]

theorem Triple.holds_congr {a b : SAT.Assignment} {t : Triple}
    (h₁ : a t.first = b t.first) (h₂ : a t.second = b t.second)
    (h₃ : a t.third = b t.third) : t.Holds a ↔ t.Holds b := by
  simp [Triple.Holds, h₁, h₂, h₃]

theorem satisfies_congr_below {a b : SAT.Assignment} {g : Formula} {n : Nat}
    (hg : Below g n) (hab : ∀ v < n, a v = b v) : Satisfies a g ↔ Satisfies b g := by
  have h (t : Triple) (ht : t ∈ g) : t.Holds a ↔ t.Holds b := by
    obtain ⟨hx, hy, hz⟩ := hg t ht
    exact Triple.holds_congr (hab _ hx) (hab _ hy) (hab _ hz)
  exact ⟨fun ha t ht => (h t ht).mp (ha t ht), fun hb t ht => (h t ht).mpr (hb t ht)⟩

/-- The three wheel clauses force the hub to true and all rim variables to false. -/
def wheel : Formula := [⟨0, 1, 2⟩, ⟨0, 2, 3⟩, ⟨0, 3, 1⟩]

theorem wheel_iff (a : SAT.Assignment) :
    Satisfies a wheel ↔ a 0 = true ∧ a 1 = false ∧ a 2 = false ∧ a 3 = false := by
  simp only [wheel, satisfies_cons, satisfies_nil, and_true, Triple.Holds]
  cases a 0 <;> cases a 1 <;> cases a 2 <;> cases a 3 <;> simp [bit]

/-- The rim must be false in the wheel, making its own exact-one clause impossible. -/
def noFormula : Formula := wheel ++ [⟨1, 2, 3⟩]

theorem noFormula_unsatisfiable : ¬ Satisfiable noFormula := by
  rintro ⟨a, ha⟩
  obtain ⟨hw, hr⟩ := (satisfies_append a _ _).mp ha
  obtain ⟨_, h₁, h₂, h₃⟩ := (wheel_iff a).mp hw
  simp [Triple.Holds, bit, h₁, h₂, h₃] at hr

theorem wheel_wellFormed : WellFormed wheel := by
  simp [WellFormed, wheel, Triple.Distinct]

theorem wheel_below : Below wheel 4 := by
  simp [Below, wheel]

theorem noFormula_wellFormed : WellFormed noFormula := by
  simp [WellFormed, noFormula, wheel, Triple.Distinct]

theorem noFormula_below : Below noFormula 4 := by
  simp [Below, noFormula, wheel]

end Foucaud45946.PositiveExactOne
