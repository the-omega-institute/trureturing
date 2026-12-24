/- GID: D5/S3/Combinatorics/Graph/StarForming/PrivateClauses
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/StarForming/PrivateClauses
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Graph-local witness and selection proofs with exact source hypotheses. -/

import OmegaMath.Combinatorics.StarForming.Boundary
import D5.S3.Combinatorics.Graph.StarForming.RegularBound

/-!
Received from the-omega-institute/subquorum-colorings, revision
48728b42d39ab3de5de251c61da5a404ec418a69, formal/StarForming/PrivateClauses.lean.
Copyright 2026 The Omega Institute and contributors. Apache-2.0.
Changes: canonical imports/namespaces; numerical-only suffixes await graph consumers.
The local statements use the corresponding OmegaMath proofs.
-/

namespace D5.S3.Combinatorics.Graph.StarForming.PrivateClauses

open D5.S3.Combinatorics.Graph.StarForming.Regular

export Omega.StarForming (Clause Valid Support Hits Private PortWitness)

theorem forms_iff_hits {Vertex : Type} (adjacency : Vertex → Vertex → Prop)
    (selection : Vertex → Prop) : Forms adjacency selection ↔ Hits adjacency selection :=
  Omega.StarForming.forms_iff_hits (decideProp := Classical.propDecidable)
    adjacency selection

theorem minimal_iff_private {Vertex : Type} (adjacency : Vertex → Vertex → Prop)
    (selection : Vertex → Prop) :
    Minimal adjacency selection ↔ Hits adjacency selection ∧
      ∀ owner, selection owner → ∃ clause, Private adjacency selection clause owner :=
  Omega.StarForming.minimal_iff_private (decideProp := Classical.propDecidable)
    adjacency selection

theorem private_owner_unique {Vertex : Type} (adjacency : Vertex → Vertex → Prop)
    (selection : Vertex → Prop) (clause : Clause Vertex) (first second : Vertex)
    (hfirst : selection first) (_hsecond : selection second)
    (hprivateFirst : Private adjacency selection clause first)
    (hprivateSecond : Private adjacency selection clause second) : first = second :=
  Omega.StarForming.private_owner_unique adjacency selection clause first second hfirst
    hprivateFirst hprivateSecond

theorem support_mono {Vertex : Type} (inside ambient : Vertex → Vertex → Prop)
    (hinclusion : ∀ first second, inside first second → ambient first second)
    (clause : Clause Vertex) (vertex : Vertex)
    (hsupport : Support inside clause vertex) : Support ambient clause vertex :=
  Omega.StarForming.support_mono inside ambient hinclusion clause vertex hsupport

theorem boundary_certificate {Vertex : Type}
    (inside ambient : Vertex → Vertex → Prop) (core port selection : Vertex → Prop)
    (hinclusion : ∀ first second, inside first second → ambient first second)
    (hinside : ∀ first second, inside first second → core first ∧ core second)
    (hsymmInside : ∀ first second, inside first second → inside second first)
    (hsymmAmbient : ∀ first second, ambient first second → ambient second first)
    (hunchanged : ∀ vertex, core vertex → ¬ port vertex →
      ∀ neighbor, ambient vertex neighbor → inside vertex neighbor)
    (hminimal : Minimal ambient selection) (candidate : Vertex)
    (hcore : core candidate) (hnonport : ¬ port candidate) (hselected : selection candidate) :
    (∃ clause, Private inside (fun vertex => core vertex ∧ selection vertex) clause candidate) ∨
      PortWitness inside core port selection candidate :=
  Omega.StarForming.boundary_certificate (decideProp := Classical.propDecidable)
    inside ambient core port selection hinclusion hinside
    hsymmInside hsymmAmbient hunchanged hminimal candidate hcore hnonport hselected

end D5.S3.Combinatorics.Graph.StarForming.PrivateClauses
