import Reg.Support.DependentFamily
import D5.S3.Combinatorics.Graph.ArcSemigroup.PolynomialBound

/-! Source reconstruction for the conditional arc-word bounds. Four-slot registration
requires a whole-family variation and sensitivity witness for the conditional law. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.ArcSemigroup.PolynomialBound

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.Graph.ArcSemigroup.PolynomialBound

structure WordState (V : Type) where
  finiteV : Fintype V
  decV : DecidableEq V
  G : Digraph V
  f : V → V

abbrev wordSignature : Signature where
  Params := ℕ × Type
  State p := WordState p.2
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Prop
  Anchor := Empty
  finiteAnchor := inferInstance

noncomputable def wordActual : Realization wordSignature :=
  realize wordSignature (fun _ p s => by
    letI := s.finiteV
    letI := s.decV
    exact ∃ w : List (Arc s.G), w ≠ [] ∧ evalFrom s.G id w = s.f ∧
      w.length ≤ (p.1 + 1) * Fintype.card p.2 ^ 7)
    (fun e => nomatch e)

def wordArena : Arena where
  signature := wordSignature
  Law obs := ∀ (C : ℕ), PebbleBound C → ∀ (V : Type) (s : WordState V),
    letI := s.finiteV
    letI := s.decV
    (∀ v, ¬ s.G.Adj v v) → 2 ≤ Fintype.card V → Generated s.G s.f →
      obs.readout () (C, V) s

abbrev wordScope := type_of% (@polynomial_word_bound)

theorem word_bridge : wordScope ↔ wordArena.Law wordActual := by
  constructor
  · intro h C hC V s hG hn hg
    exact @h C hC V s.finiteV s.decV s.G hG hn s.f hg
  · intro h C hC V fv dv G hG hn f hg
    exact h C hC V ⟨fv, dv, G, f⟩ hG hn hg

theorem word_positive : wordArena.Law wordActual :=
  word_bridge.mp (@polynomial_word_bound)

abbrev questionSignature : Signature where
  Params := Unit
  State _ := ℕ × ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Prop
  Anchor := Empty
  finiteAnchor := inferInstance

def questionReadout (k e : ℕ) : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (G : Digraph (Fin n)), (∀ v, ¬ G.Adj v v) →
    ∀ f : Fin n → Fin n, Generated G f →
      ∃ w : List (Arc G), w ≠ [] ∧ evalFrom G id w = f ∧ w.length ≤ k * n ^ e

def questionActual : Realization questionSignature :=
  realize questionSignature (fun _ _ s => questionReadout s.1 s.2) (fun e => nomatch e)

def questionArena : Arena where
  signature := questionSignature
  Law obs := (∃ C : ℕ, PebbleBound C) →
    ∃ k e : ℕ, 0 < k ∧ 0 < e ∧ obs.readout () () (k, e)

abbrev questionScope := type_of% (@result)

theorem question_bridge : questionScope ↔ questionArena.Law questionActual := Iff.rfl

theorem question_positive : questionArena.Law questionActual :=
  question_bridge.mp (@result)

-- The premise establishing a uniform pebble bound is the external library obligation.
-- The conditional laws have compiled source bridges, while variation and sensitivity
-- witnesses for the whole family and actual observational dependence remain open.
def wordCertificate : Option (Registration wordArena wordScope) := none

def questionCertificate : Option (Registration questionArena questionScope) := none

#print axioms word_bridge
#print axioms word_positive
#print axioms question_bridge
#print axioms question_positive

end Reg.D5.S3.Combinatorics.Graph.ArcSemigroup.PolynomialBound
