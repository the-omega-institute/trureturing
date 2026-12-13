/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEight
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Coloring/YoshidaEight
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S3/Combinatorics/Graph/Coloring/YoshidaEight.elo_exact; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEight/Elo/Checked.catalogWitness_checked; result=D5/S3/Combinatorics/Graph/Coloring/YoshidaEight.elo_exact
   digest: The three remaining census graphs at order eight have both Ramsey thresholds equal to eight. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEight.Elo.Checked
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEight.EhW.Checked
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEight.ECXo.Checked
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEight.Lower

/-! The three remaining exact order-eight cases of Yoshida's six-edge question. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEight

open SimpleGraph Set YoshidaRamseyBounds YoshidaTargetRamsey

private theorem exact_congr {V W : Type*} {order : Nat} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H)
    (h : IsLeast {n | 0 < n ∧ OrdinaryForces G n} order ∧
      IsLeast {n | 0 < n ∧ TargetForces G n} order) :
    IsLeast {n | 0 < n ∧ OrdinaryForces H n} order ∧
    IsLeast {n | 0 < n ∧ TargetForces H n} order := by
  have ho : {n | 0 < n ∧ OrdinaryForces G n} = {n | 0 < n ∧ OrdinaryForces H n} :=
    Set.ext fun n => and_congr_right fun _ => (forces_congr e n).1
  have ht : {n | 0 < n ∧ TargetForces G n} = {n | 0 < n ∧ TargetForces H n} :=
    Set.ext fun n => and_congr_right fun _ => (forces_congr e n).2
  rw [← ho, ← ht]
  exact h

/-- The ordinary and target Ramsey numbers of `E?lo` are both eight. -/
theorem elo_exact :
    IsLeast {n | 0 < n ∧ OrdinaryForces zCensus n} 8 ∧
    IsLeast {n | 0 < n ∧ TargetForces zCensus n} 8 :=
  exact_congr zCensusIso
    (exact_of_bounds (by decide) Elo.forces (fun _ hn => zLower (Nat.le_of_lt_succ hn)))

/-- The ordinary and target Ramsey numbers of `E@hW` are both eight. -/
theorem ehw_exact :
    IsLeast {n | 0 < n ∧ OrdinaryForces rCensus n} 8 ∧
    IsLeast {n | 0 < n ∧ TargetForces rCensus n} 8 :=
  exact_congr rCensusIso
    (exact_of_bounds (by decide) EhW.forces (fun _ hn => rLower (Nat.le_of_lt_succ hn)))

/-- The ordinary and target Ramsey numbers of `ECXo` are both eight. -/
theorem ecxo_exact :
    IsLeast {n | 0 < n ∧ OrdinaryForces cCensus n} 8 ∧
    IsLeast {n | 0 < n ∧ TargetForces cCensus n} 8 :=
  exact_congr cCensusIso
    (exact_of_bounds (by decide) ECXo.forces (fun _ hn => cLower (Nat.le_of_lt_succ hn)))

-- The utility header contains fully qualified declaration addresses.
set_option linter.style.longLine.maxLineLength 261

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEight
