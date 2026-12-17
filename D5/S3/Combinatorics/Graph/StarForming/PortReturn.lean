/- GID: D5/S3/Combinatorics/Graph/StarForming/PortReturn
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/StarForming/PortReturn
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Graph-local witness and selection proofs with exact source hypotheses. -/

import OmegaMath.Combinatorics.StarForming.Boundary
import D5.S3.Combinatorics.Graph.StarForming.RegularBound

/-!
Received from the-omega-institute/subquorum-colorings, revision
48728b42d39ab3de5de251c61da5a404ec418a69, formal/StarForming/PortReturn.lean.
Copyright 2026 The Omega Institute and contributors. Apache-2.0.
Changes: canonical imports/namespaces; numerical-only suffixes await graph consumers.
The local statements use the corresponding OmegaMath proofs.
-/

namespace D5.S3.Combinatorics.Graph.StarForming.PortReturn

open D5.S3.Combinatorics.Graph.StarForming.Regular

def OnlyNeighbor {Vertex : Type} (adjacency : Vertex → Vertex → Prop)
    (selection : Vertex → Prop) (vertex neighbor : Vertex) : Prop :=
  Omega.StarForming.OnlyNeighbor adjacency selection vertex neighbor

def FailureShape {Vertex : Type} (adjacency : Vertex → Vertex → Prop)
    (selection : Vertex → Prop) (deleted outside : Vertex) : Prop :=
  Omega.StarForming.FailureShape adjacency selection deleted outside

theorem failure_iff_shapes {Vertex : Type}
    (adjacency : Vertex → Vertex → Prop) (selection : Vertex → Prop)
    (hforms : Forms adjacency selection) (deleted outside : Vertex)
    (hselected : selection deleted) (houtside : ¬ selection outside) :
    Failure adjacency selection deleted outside ↔
      FailureShape adjacency selection deleted outside :=
  Omega.StarForming.failure_iff_shapes (decideProp := Classical.propDecidable)
    adjacency selection hforms deleted outside hselected houtside

theorem protected_port_returns {Vertex : Type}
    (adjacency : Vertex → Vertex → Prop) (selection block core : Vertex → Prop)
    (hirreflexive : ∀ vertex, ¬ adjacency vertex vertex)
    (hsymmetric : ∀ first second, adjacency first second → adjacency second first)
    (hminimal : Minimal adjacency selection) (port exit : Vertex)
    (hhigh : High adjacency selection port) (hexit : core exit)
    (hboundary : ∀ neighbor, adjacency port neighbor → ¬ block neighbor → neighbor = exit)
    (hprotectedOmitted : ∀ outside, block outside → ¬ selection outside →
      adjacency outside port →
      TwoAt adjacency (fun vertex => selection vertex ∧ vertex ≠ port) outside)
    (hprotectedSelected : ∀ neighbor, block neighbor → selection neighbor →
      adjacency port neighbor → ∃ replacement, selection replacement ∧
        replacement ≠ port ∧ adjacency neighbor replacement)
    (hexitNeighbors : ∀ vertex, adjacency exit vertex → vertex ≠ port → core vertex) :
    ∃ outside, core outside ∧ Failure adjacency selection port outside ∧
      (outside = exit ∨ (¬ adjacency outside port ∧
        OnlyNeighbor adjacency selection outside exit ∧
        OnlyNeighbor adjacency selection exit port)) :=
  Omega.StarForming.protected_port_returns (decideProp := Classical.propDecidable)
    adjacency selection block core hsymmetric hminimal.1
    port exit (high_has_failure adjacency selection hirreflexive hminimal port hhigh)
    hhigh hexit hboundary hprotectedOmitted hprotectedSelected hexitNeighbors

theorem return_witness_unique {Vertex : Type}
    (adjacency : Vertex → Vertex → Prop) (selection : Vertex → Prop)
    (hforms : Forms adjacency selection) (first second outside : Vertex)
    (hfirst : High adjacency selection first) (hsecond : High adjacency selection second)
    (hfailureFirst : Failure adjacency selection first outside)
    (hfailureSecond : Failure adjacency selection second outside) : first = second := by
  exact failure_witnesses_disjoint adjacency selection hforms first second outside
    hfirst hsecond hfailureFirst hfailureSecond

theorem other_high_cannot_touch_return {Vertex : Type}
    (adjacency : Vertex → Vertex → Prop) (selection : Vertex → Prop)
    (port other outside : Vertex) (hdifferent : other ≠ port)
    (hhigh : High adjacency selection other)
    (hfailure : Failure adjacency selection port outside) :
    ¬ adjacency outside other := by
  intro hedge
  exact hfailure.2 (adjacent_high_survives adjacency selection other port outside
    hhigh hdifferent hedge)

end D5.S3.Combinatorics.Graph.StarForming.PortReturn
