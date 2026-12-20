/- GID: D5/S3/Combinatorics/Graph/StarForming/BoundaryLoss
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/StarForming/BoundaryLoss
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Graph-local witness and selection proofs with exact source hypotheses. -/

import D5.S3.Combinatorics.Graph.StarForming.PrivateClauses

/-!
Received from the-omega-institute/subquorum-colorings, revision
48728b42d39ab3de5de251c61da5a404ec418a69, formal/StarForming/BoundaryLoss.lean.
Copyright 2026 The Omega Institute and contributors. Apache-2.0.
Changes: canonical imports/namespaces; numerical-only suffixes await graph consumers.
The local statements use the corresponding OmegaMath proofs.
-/

namespace D5.S3.Combinatorics.Graph.StarForming.BoundaryLoss

open D5.S3.Combinatorics.Graph.StarForming.Regular D5.S3.Combinatorics.Graph.StarForming.PrivateClauses

def ExportWitness {Vertex : Type} (inside ambient : Vertex → Vertex → Prop)
    (core port selection : Vertex → Prop) (candidate boundary outside : Vertex) : Prop :=
  Omega.StarForming.ExportWitness inside ambient core port selection candidate boundary outside

theorem unsupported_has_export {Vertex : Type}
    (inside ambient : Vertex → Vertex → Prop) (core port selection : Vertex → Prop)
    (hinclusion : ∀ first second, inside first second → ambient first second)
    (hinside : ∀ first second, inside first second → core first ∧ core second)
    (hsymmInside : ∀ first second, inside first second → inside second first)
    (hsymmAmbient : ∀ first second, ambient first second → ambient second first)
    (hunchanged : ∀ vertex, core vertex → ¬ port vertex →
      ∀ neighbor, ambient vertex neighbor → inside vertex neighbor)
    (hminimal : Minimal ambient selection) (candidate : Vertex)
    (hcore : core candidate) (hnonport : ¬ port candidate) (hselected : selection candidate)
    (hunsupported : ¬ ∃ clause,
      Private inside (fun vertex => core vertex ∧ selection vertex) clause candidate) :
    ∃ boundary outside, ExportWitness inside ambient core port selection candidate boundary outside :=
  Omega.StarForming.unsupported_has_export (decideProp := Classical.propDecidable)
    inside ambient core port selection hinclusion hinside
    hsymmInside hsymmAmbient hunchanged hminimal candidate hcore hnonport hselected hunsupported

theorem exported_owner_unique {Vertex : Type}
    (inside ambient : Vertex → Vertex → Prop) (core port selection : Vertex → Prop)
    (first second firstBoundary secondBoundary outside : Vertex)
    (hfirst : ExportWitness inside ambient core port selection first firstBoundary outside)
    (hsecond : ExportWitness inside ambient core port selection second secondBoundary outside)
    (hcore : core second) (hselected : selection second) : first = second :=
  Omega.StarForming.exported_owner_unique inside ambient core port selection first second
    firstBoundary secondBoundary outside hfirst hsecond hcore hselected

end D5.S3.Combinatorics.Graph.StarForming.BoundaryLoss
