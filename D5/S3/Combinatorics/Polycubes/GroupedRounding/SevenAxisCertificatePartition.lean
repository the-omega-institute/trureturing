/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/SevenAxisCertificatePartition
   generality: I
   mirror-B: none(waiver:covered-by-seven-axis-cutoff-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A binary partition gives the same inventory of winning families. -/
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisCertificateCore

/-! A binary partition gives the same inventory of winning families. -/

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisCutoffDetails

inductive ReplayPlan where
  | verify
  | split (win lose : ReplayPlan)
  deriving Inhabited

def partitionPlan (fuel : Nat) (branch : PackedBranch) (plan : ReplayPlan) :
    List (Nat × PackedBranch) :=
  match fuel, plan with
  | fuel+1, .split win lose =>
    if branch.pending == 0 then [(fuel + 1, branch)] else
      let pivot := branch.pending.log2
      partitionPlan fuel (winningBranch branch pivot) win ++
        partitionPlan fuel (losingBranch branch pivot) lose
  | _, _ => [(fuel, branch)]

theorem certified_partition (fuel : Nat) (branch : PackedBranch) (plan : ReplayPlan) :
    ((partitionPlan fuel branch plan).flatMap fun (fuel, branch) =>
      packedEnumerate fuel branch) = packedEnumerate fuel branch := by
  induction fuel generalizing branch plan with
  | zero => simp [partitionPlan]
  | succ fuel ih =>
    cases plan with
    | verify => simp [partitionPlan]
    | split win lose =>
      by_cases empty : branch.pending = 0
      · simp [partitionPlan, empty]
      · simp only [partitionPlan, beq_iff_eq, ite_eq_right empty, List.flatMap_append, ih, packedEnumerate]

end D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisCutoffDetails
