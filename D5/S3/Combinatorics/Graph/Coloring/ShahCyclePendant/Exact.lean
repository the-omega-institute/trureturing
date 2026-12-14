/- GID: D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Exact
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Exact
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The ordinary Ramsey number of an octagon with five leaves at one vertex. -/

import D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Replay
import D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Bipartite
import D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.TraceData.Marked4By5Clauses
import D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.TraceData.Marked4By5Trace1
import D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.TraceData.Marked4By5Trace2
import D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.TraceData.Marked4By6
import D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.TraceData.Marked4By7
import D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.TraceData.Marked5By6
import D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.TraceData.Marked4By8
import D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.TraceData.Marked5By7
import D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.TraceData.Marked6By6Clauses
import D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.TraceData.Marked6By6Trace
import D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.TraceData.Marked7By5Clauses1
import D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.TraceData.Marked7By5Clauses2
import D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.TraceData.Marked7By5Trace1
import D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.TraceData.Marked7By5Trace2
import D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.TraceData.Marked8By4Clauses1
import D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.TraceData.Marked8By4Clauses2
import D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.TraceData.Marked8By4Trace

/-! The marked matrix exclusions and the exact order of the first Shah case. -/

namespace D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant

open YoshidaTargetRamsey
open TraceData

section MarkedCertificates

set_option maxHeartbeats 0 in
-- Kernel replay checks the trace and every initial-clause witness.
set_option maxRecDepth 4096 in
private theorem marked_4_5 : ∀ red : Fin 8 → Fin 8 → Bool,
    ¬ AvoidingMatrix 4 5 red :=
  shah_marked_lrat 4 5
    [marked4_5Clauses]
    [marked4_5Trace1, marked4_5Trace2]

set_option maxHeartbeats 0 in
-- Kernel replay checks the trace and every initial-clause witness.
set_option maxRecDepth 4096 in
private theorem marked_4_6 : ∀ red : Fin 8 → Fin 8 → Bool,
    ¬ AvoidingMatrix 4 6 red :=
  shah_marked_lrat 4 6
    [marked4_6Clauses]
    [marked4_6Trace]

set_option maxHeartbeats 0 in
-- Kernel replay checks the trace and every initial-clause witness.
set_option maxRecDepth 4096 in
private theorem marked_4_7 : ∀ red : Fin 8 → Fin 8 → Bool,
    ¬ AvoidingMatrix 4 7 red :=
  shah_marked_lrat 4 7
    [marked4_7Clauses]
    [marked4_7Trace]

set_option maxHeartbeats 0 in
-- Kernel replay checks the trace and every initial-clause witness.
set_option maxRecDepth 4096 in
private theorem marked_5_6 : ∀ red : Fin 8 → Fin 8 → Bool,
    ¬ AvoidingMatrix 5 6 red :=
  shah_marked_lrat 5 6
    [marked5_6Clauses]
    [marked5_6Trace]

set_option maxHeartbeats 0 in
-- Kernel replay checks the trace and every initial-clause witness.
set_option maxRecDepth 4096 in
private theorem marked_4_8 : ∀ red : Fin 8 → Fin 8 → Bool,
    ¬ AvoidingMatrix 4 8 red :=
  shah_marked_lrat 4 8
    [marked4_8Clauses]
    [marked4_8Trace]

set_option maxHeartbeats 0 in
-- Kernel replay checks the trace and every initial-clause witness.
set_option maxRecDepth 4096 in
private theorem marked_5_7 : ∀ red : Fin 8 → Fin 8 → Bool,
    ¬ AvoidingMatrix 5 7 red :=
  shah_marked_lrat 5 7
    [marked5_7Clauses]
    [marked5_7Trace]

set_option maxHeartbeats 0 in
-- Kernel replay checks the trace and every initial-clause witness.
set_option maxRecDepth 4096 in
private theorem marked_6_6 : ∀ red : Fin 8 → Fin 8 → Bool,
    ¬ AvoidingMatrix 6 6 red :=
  shah_marked_lrat 6 6
    [marked6_6Clauses]
    [marked6_6Trace]

set_option maxHeartbeats 0 in
-- Kernel replay checks the trace and every initial-clause witness.
set_option maxRecDepth 4096 in
private theorem marked_7_5 : ∀ red : Fin 8 → Fin 8 → Bool,
    ¬ AvoidingMatrix 7 5 red :=
  shah_marked_lrat 7 5
    [marked7_5Clauses1, marked7_5Clauses2]
    [marked7_5Trace1, marked7_5Trace2]

set_option maxHeartbeats 0 in
-- Kernel replay checks the trace and every initial-clause witness.
set_option maxRecDepth 4096 in
private theorem marked_8_4 : ∀ red : Fin 8 → Fin 8 → Bool,
    ¬ AvoidingMatrix 8 4 red :=
  shah_marked_lrat 8 4
    [marked8_4Clauses1, marked8_4Clauses2]
    [marked8_4Trace]

end MarkedCertificates

set_option maxHeartbeats 2000000 in
-- Normalize the arithmetic alternatives in MarkCounts.
private theorem markedMatricesImpossible : MarkedMatricesImpossible := by
  intro a b red counts
  have cases : (a = 4 ∧ b = 5) ∨ (a = 4 ∧ b = 6) ∨ (a = 4 ∧ b = 7) ∨ (a = 5 ∧ b = 6) ∨
      (a = 4 ∧ b = 8) ∨ (a = 5 ∧ b = 7) ∨ (a = 6 ∧ b = 6) ∨ (a = 7 ∧ b = 5) ∨
      (a = 8 ∧ b = 4) := by
    unfold MarkCounts at counts
    omega
  rcases cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact marked_4_5 red
  · exact marked_4_6 red
  · exact marked_4_7 red
  · exact marked_5_6 red
  · exact marked_4_8 red
  · exact marked_5_7 red
  · exact marked_6_6 red
  · exact marked_7_5 red
  · exact marked_8_4 red

/-- The ordinary Ramsey number of an octagon with five leaves attached at one
vertex is seventeen. -/
theorem ramsey_seventeen :
    IsLeast {n | 0 < n ∧ OrdinaryForces target n} 17 :=
  ramsey_seventeen_of_certificates bipartiteAlternative markedMatricesImpossible

end D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant
