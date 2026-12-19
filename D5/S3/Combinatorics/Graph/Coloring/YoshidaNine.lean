/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaNine
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Coloring/YoshidaNine
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S3/Combinatorics/Graph/Coloring/YoshidaNine.fbw_exact; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/FiniteCoverage.ordinaryRows; result=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine.fbw_exact
   digest: Both Ramsey numbers of the six-edge graph F?B@w equal nine. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.FiniteCoverage
import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.LowerBound

/-! Both Ramsey numbers of the six-edge graph F?B@w equal nine. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaNine

open D5.S3.Combinatorics.Graph.Coloring YoshidaRamseyBounds YoshidaTargetRamsey

/-- Both Ramsey thresholds of the graph6 target `F?B@w` are nine. -/
theorem fbw_exact :
    IsLeast {n | 0 < n ∧ OrdinaryForces target n} 9 ∧
    IsLeast {n | 0 < n ∧ TargetForces target n} 9 :=
  exact_of_bounds (by decide) (forces_of_checks rootBounds ordinaryRows exceptionalRows)
    (fun _ hn => lowerBound (Nat.le_of_lt_succ hn))

-- The utility header contains fully qualified declaration addresses.
set_option linter.style.longLine.maxLineLength 251

end D5.S3.Combinatorics.Graph.Coloring.YoshidaNine
