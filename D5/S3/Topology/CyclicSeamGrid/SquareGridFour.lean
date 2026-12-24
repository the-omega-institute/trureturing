/- GID: D5/S3/Topology/CyclicSeamGrid/SquareGridFour
   generality: I
   mirror-B: D5/B/S3/Topology/CyclicSeamGrid/SquareGridFour
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The two square grids have identical incidence counts but different reflected periods and coherent signs. -/

import D5.S3.Topology.CyclicSeamGrid.Monodromy
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases

namespace D5.S3.Topology.CyclicSeamGrid

open Function
set_option autoImplicit false

abbrev Grid4 := ZMod 4 × Fin 4

/-- A horizontal edge is indexed by its left endpoint, a vertical edge by
its lower endpoint. Both use the representative in the fundamental grid. -/
abbrev Edge4 := Grid4 ⊕ Grid4

/-- The one-step map for either seam. -/
def vertical4 (twist : Bool) : Grid4 → Grid4 :=
  step (fun u => if twist then -u else u)

/-- Endpoints in the positive direction of the indexed edge. -/
def edgeEnds4 (twist : Bool) : Edge4 → Grid4 × Grid4
  | .inl p => (p, (p.1 + 1, p.2))
  | .inr p => (p, vertical4 twist p)

/-- The corners in cyclic order, using the same vertical map on each side. -/
def corners4 (twist : Bool) (p : Grid4) : List Grid4 :=
  let q := (p.1 + 1, p.2)
  [p, q, vertical4 twist q, vertical4 twist p]

/-- Oriented edge incidences, with true denoting the positive edge direction.
On the reflected seam the top horizontal edge starts at -u-1 and occurs
positively in the face boundary. -/
def boundary4 (twist : Bool) (p : Grid4) : List (Edge4 × Bool) :=
  let reflected := twist && p.2 == 3
  let top : Grid4 := if reflected then (-p.1 - 1, 0) else (p.1, p.2 + 1)
  [(.inl p, true), (.inr (p.1 + 1, p.2), true),
   (.inl top, reflected), (.inr p, false)]

/-- A choice of sign for every face is coherent when its effective edge
directions on any two distinct faces sharing an edge are opposite. -/
def Coherent4 (twist : Bool) (s : Grid4 → Bool) : Prop :=
  ∀ (p q : Grid4) (e : Edge4) (b c : Bool), p ≠ q →
    (e,b) ∈ boundary4 twist p → (e,c) ∈ boundary4 twist q →
    (s p == b) ≠ (s q == c)

private theorem same_sign {twist : Bool} {s : Grid4 → Bool}
    (h : Coherent4 twist s) {p q : Grid4} {e : Edge4}
    (hpq : p ≠ q) (hp : (e,true) ∈ boundary4 twist p)
    (hq : (e,false) ∈ boundary4 twist q) : s p = s q := by
  have hh := h p q e true false hpq hp hq
  cases hp' : s p <;> cases hq' : s q <;> simp_all

private theorem horizontal_incidence :
    ∀ (twist : Bool) (p : Grid4),
      p ≠ (p.1 + 1, p.2) ∧
      (Sum.inr (p.1 + 1, p.2), true) ∈ boundary4 twist p ∧
      (Sum.inr (p.1 + 1, p.2), false) ∈ boundary4 twist (p.1 + 1, p.2) := by
  intro twist p
  fin_cases twist <;> fin_cases p <;> decide

private theorem vertical_incidence :
    ∀ (twist : Bool) (u : ZMod 4) (v : Fin 3),
      (u, v.succ) ≠ (u, v.castSucc) ∧
      (Sum.inl (u, v.succ), true) ∈ boundary4 twist (u, v.succ) ∧
      (Sum.inl (u, v.succ), false) ∈ boundary4 twist (u, v.castSucc) := by
  intro twist u v
  fin_cases twist <;> fin_cases u <;> fin_cases v <;> decide

private theorem constant_of_coherent {twist : Bool} {s : Grid4 → Bool}
    (h : Coherent4 twist s) (p : Grid4) : s p = s (0,0) := by
  have hH (q : Grid4) : s q = s (q.1 + 1,q.2) :=
    same_sign h (horizontal_incidence twist q).1
      (horizontal_incidence twist q).2.1 (horizontal_incidence twist q).2.2
  have hV (u : ZMod 4) (v : Fin 3) : s (u,v.succ) = s (u,v.castSucc) :=
    same_sign h (vertical_incidence twist u v).1
      (vertical_incidence twist u v).2.1 (vertical_incidence twist u v).2.2
  obtain ⟨u,v⟩ := p
  have hu : s (u,v) = s (0,v) := by
    have h0 : s (0,v) = s (1,v) := hH (0,v)
    have h1 : s (1,v) = s (2,v) := hH (1,v)
    have h2 : s (2,v) = s (3,v) := hH (2,v)
    fin_cases u <;> first | rfl | exact h0.symm | exact h1.symm.trans h0.symm |
      exact h2.symm.trans (h1.symm.trans h0.symm)
  have hv : s (0,v) = s (0,0) := by
    have h0 : s (0,1) = s (0,0) := hV 0 0
    have h1 : s (0,2) = s (0,1) := hV 0 1
    have h2 : s (0,3) = s (0,2) := hV 0 2
    fin_cases v <;> first | rfl | exact h0 | exact h1.trans h0 | exact h2.trans (h1.trans h0)
  exact hu.trans hv

/-- Global coherent signs on the identity-seam grid are precisely the two
constant assignments. The reflection seam allows no such assignment. -/
theorem coherent4_iff (twist : Bool) (s : Grid4 → Bool) :
    Coherent4 twist s ↔ twist = false ∧ ∀ p, s p = s (0,0) := by
  constructor
  · intro h
    have hc := constant_of_coherent h
    refine ⟨?_, hc⟩
    cases twist with
    | false => rfl
    | true =>
      have he := h (0,3) (3,0) (Sum.inl (3,0)) true true
        (by decide) (by decide) (by decide)
      exact (he (by rw [hc (0,3), hc (3,0)])).elim
  · rintro ⟨rfl,h⟩
    intro p q e b c hpq hp hq
    have hbc : b ≠ c := by
      intro heq
      subst c
      have htable : ∀ (p q : Grid4), p = q ∨
          ((boundary4 false p).filter (fun a => a ∈ boundary4 false q)).isEmpty = true := by
        decide
      have hempty := (htable p q).resolve_left hpq
      have hmem : (e,b) ∈ (boundary4 false p).filter
          (fun a => a ∈ boundary4 false q) := List.mem_filter.mpr ⟨hp, by simpa using hq⟩
      rw [List.isEmpty_iff] at hempty
      simp [hempty] at hmem
    rw [h p, h q]
    cases hb : s (0,0) <;> cases b <;> cases c <;> simp_all

end D5.S3.Topology.CyclicSeamGrid
