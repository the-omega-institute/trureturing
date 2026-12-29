/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/SevenAxisCertificateReplay
   generality: I
   mirror-B: none(waiver:covered-by-seven-axis-cutoff-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Polycubes/GroupedRounding/SevenAxisCutoffSix.seven_axis_cutoff_six; instance=D5/S3/Combinatorics/Polycubes/GroupedRounding/SevenAxisCertificateReplay.fixedLeaves
   digest: Every family in the seven-axis prefix-order inventory passes the compact certificate check. -/
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisCertificatePartition
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisCertificateBatchA
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisCertificateBatchB
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisCertificateBatchC
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisCertificateBatchD
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisCertificateBatchE
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisCertificateBatchF
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisCertificateBatchG

/-! Every family in the seven-axis prefix-order inventory passes the compact certificate check. -/

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisCutoffDetails

set_option maxHeartbeats 80000000
set_option maxRecDepth 16384

def fixedLeaves : List (Nat × PackedBranch) :=
  leafGroup0 ++
  leafGroup1 ++
  leafGroup2 ++
  leafGroup3 ++
  leafGroup4 ++
  leafGroup5 ++
  leafGroup6 ++
  leafGroup7 ++
  leafGroup8 ++
  leafGroup9 ++
  leafGroup10 ++
  leafGroup11 ++
  leafGroup12 ++
  leafGroup13 ++
  leafGroup14 ++
  leafGroup15 ++
  leafGroup16 ++
  leafGroup17 ++
  leafGroup18 ++
  leafGroup19 ++
  leafGroup20 ++
  leafGroup21 ++
  leafGroup22 ++
  leafGroup23 ++
  leafGroup24 ++
  leafGroup25 ++
  leafGroup26 ++
  leafGroup27 ++
  leafGroup28 ++
  leafGroup29 ++
  leafGroup30 ++
  leafGroup31 ++
  leafGroup32 ++
  leafGroup33

theorem everyConcreteLeaf : (fixedLeaves.flatMap fun (fuel, branch) => packedEnumerate fuel branch).all compactValid = true := by
  simp only [fixedLeaves, List.flatMap_append, List.all_append,
    leafGroup0_passes,
    leafGroup1_passes,
    leafGroup2_passes,
    leafGroup3_passes,
    leafGroup4_passes,
    leafGroup5_passes,
    leafGroup6_passes,
    leafGroup7_passes,
    leafGroup8_passes,
    leafGroup9_passes,
    leafGroup10_passes,
    leafGroup11_passes,
    leafGroup12_passes,
    leafGroup13_passes,
    leafGroup14_passes,
    leafGroup15_passes,
    leafGroup16_passes,
    leafGroup17_passes,
    leafGroup18_passes,
    leafGroup19_passes,
    leafGroup20_passes,
    leafGroup21_passes,
    leafGroup22_passes,
    leafGroup23_passes,
    leafGroup24_passes,
    leafGroup25_passes,
    leafGroup26_passes,
    leafGroup27_passes,
    leafGroup28_passes,
    leafGroup29_passes,
    leafGroup30_passes,
    leafGroup31_passes,
    leafGroup32_passes,
    leafGroup33_passes,
    Bool.and_self]

def concretePlan : ReplayPlan := (.split (.split (.split (.split (.split (.split .verify (.split .verify (.split .verify (.split .verify .verify)))) (.split (.split .verify .verify) (.split (.split .verify (.split .verify (.split .verify .verify))) (.split (.split .verify (.split (.split .verify .verify) (.split (.split .verify (.split .verify .verify)) (.split .verify (.split .verify .verify))))) (.split (.split .verify (.split .verify (.split (.split .verify (.split .verify .verify)) (.split .verify (.split (.split .verify (.split .verify .verify)) (.split (.split .verify (.split .verify (.split .verify .verify))) (.split .verify .verify))))))) (.split .verify (.split .verify (.split (.split .verify .verify) (.split (.split .verify (.split .verify (.split .verify .verify))) (.split .verify (.split .verify (.split (.split (.split .verify .verify) (.split .verify (.split .verify (.split .verify .verify)))) (.split .verify (.split (.split .verify (.split .verify (.split .verify (.split .verify .verify)))) (.split (.split .verify (.split .verify .verify)) .verify))))))))))))))) (.split (.split .verify (.split (.split .verify (.split .verify (.split .verify (.split .verify .verify)))) (.split (.split .verify (.split (.split .verify .verify) (.split .verify (.split (.split .verify .verify) (.split (.split .verify (.split .verify .verify)) (.split .verify .verify)))))) (.split .verify (.split .verify (.split (.split .verify (.split .verify (.split .verify .verify))) (.split .verify (.split .verify (.split (.split .verify (.split .verify (.split .verify .verify))) (.split .verify (.split (.split .verify (.split .verify (.split .verify .verify))) (.split (.split .verify .verify) .verify)))))))))))) (.split (.split (.split (.split .verify .verify) (.split (.split (.split .verify .verify) (.split .verify (.split (.split .verify .verify) (.split (.split .verify .verify) (.split .verify .verify))))) (.split .verify (.split (.split .verify (.split .verify (.split .verify .verify))) (.split .verify (.split .verify (.split (.split .verify (.split .verify .verify)) (.split .verify (.split (.split .verify (.split .verify .verify)) (.split .verify .verify)))))))))) (.split (.split .verify .verify) (.split (.split (.split .verify (.split .verify (.split (.split .verify .verify) .verify))) (.split .verify (.split .verify (.split (.split .verify .verify) (.split .verify .verify))))) (.split (.split .verify (.split (.split .verify (.split .verify .verify)) (.split .verify (.split (.split .verify .verify) (.split .verify (.split (.split .verify .verify) (.split .verify .verify))))))) (.split .verify (.split (.split .verify (.split .verify .verify)) (.split .verify (.split (.split .verify (.split .verify .verify)) (.split .verify (.split (.split .verify .verify) (.split (.split .verify .verify) (.split .verify .verify)))))))))))) (.split (.split (.split (.split .verify (.split .verify (.split .verify .verify))) (.split (.split .verify (.split .verify (.split .verify .verify))) (.split .verify (.split .verify (.split (.split .verify .verify) (.split .verify (.split (.split .verify .verify) (.split .verify .verify)))))))) (.split (.split (.split (.split .verify (.split .verify .verify)) (.split .verify (.split .verify (.split .verify .verify)))) (.split (.split (.split .verify .verify) (.split .verify (.split (.split .verify .verify) (.split .verify (.split .verify (.split .verify .verify)))))) (.split (.split .verify (.split .verify .verify)) (.split .verify (.split (.split .verify (.split .verify .verify)) (.split .verify (.split (.split .verify .verify) (.split (.split .verify .verify) (.split .verify .verify))))))))) (.split (.split (.split (.split .verify .verify) (.split (.split .verify .verify) (.split .verify .verify))) (.split (.split .verify (.split (.split .verify .verify) (.split .verify (.split .verify (.split .verify .verify))))) (.split (.split .verify (.split (.split .verify .verify) (.split .verify (.split (.split .verify .verify) (.split (.split .verify .verify) .verify))))) (.split .verify (.split (.split .verify .verify) (.split .verify (.split (.split .verify .verify) (.split (.split .verify (.split .verify .verify)) (.split .verify .verify))))))))) (.split (.split .verify (.split .verify (.split .verify (.split .verify .verify)))) (.split (.split .verify (.split .verify (.split .verify (.split .verify .verify)))) (.split (.split .verify (.split .verify (.split .verify (.split (.split .verify .verify) .verify)))) (.split (.split .verify (.split .verify (.split (.split .verify .verify) (.split (.split .verify .verify) (.split .verify .verify))))) (.split .verify (.split (.split .verify (.split .verify (.split (.split .verify .verify) (.split .verify .verify)))) (.split .verify (.split .verify (.split .verify .verify)))))))))))) (.split (.split .verify (.split .verify (.split .verify (.split .verify (.split .verify (.split .verify .verify)))))) (.split (.split (.split .verify (.split .verify (.split .verify (.split .verify (.split .verify .verify))))) (.split .verify (.split .verify (.split .verify (.split (.split .verify .verify) (.split (.split .verify .verify) .verify)))))) (.split (.split (.split (.split .verify (.split .verify (.split .verify (.split .verify .verify)))) (.split (.split .verify (.split .verify (.split .verify (.split (.split .verify .verify) .verify)))) (.split .verify (.split .verify (.split (.split .verify .verify) (.split (.split .verify .verify) (.split .verify .verify))))))) (.split (.split .verify (.split .verify .verify)) (.split (.split .verify (.split .verify (.split .verify .verify))) (.split (.split .verify (.split .verify (.split (.split .verify .verify) .verify))) (.split (.split .verify (.split .verify (.split (.split .verify .verify) (.split .verify .verify)))) (.split .verify (.split .verify (.split .verify .verify)))))))) (.split (.split (.split .verify (.split .verify .verify)) (.split (.split .verify (.split .verify (.split .verify .verify))) (.split (.split .verify (.split .verify (.split (.split .verify .verify) .verify))) (.split .verify (.split .verify (.split .verify .verify)))))) (.split (.split (.split .verify .verify) (.split (.split .verify (.split .verify .verify)) (.split (.split (.split .verify (.split .verify .verify)) (.split (.split .verify (.split .verify .verify)) (.split .verify (.split .verify .verify)))) (.split (.split .verify (.split .verify .verify)) (.split (.split .verify (.split .verify (.split .verify .verify))) (.split .verify (.split .verify (.split .verify (.split .verify .verify))))))))) (.split (.split .verify (.split .verify (.split (.split (.split .verify .verify) (.split (.split .verify .verify) (.split .verify .verify))) (.split (.split .verify .verify) (.split (.split (.split .verify .verify) (.split .verify (.split .verify .verify))) (.split (.split .verify .verify) (.split (.split .verify (.split .verify .verify)) (.split .verify .verify)))))))) (.split .verify (.split .verify (.split (.split .verify .verify) (.split .verify (.split (.split .verify .verify) (.split (.split .verify (.split .verify .verify)) (.split .verify (.split .verify (.split .verify .verify))))))))))))))))))) (.split (.split (.split .verify (.split (.split .verify (.split .verify (.split .verify .verify))) (.split .verify (.split .verify (.split .verify (.split (.split .verify .verify) (.split .verify (.split .verify (.split .verify .verify))))))))) (.split (.split (.split (.split .verify (.split .verify .verify)) (.split .verify (.split .verify (.split .verify (.split .verify (.split .verify (.split .verify .verify))))))) (.split (.split (.split .verify .verify) (.split (.split .verify (.split .verify (.split .verify (.split .verify (.split .verify .verify))))) (.split .verify (.split .verify (.split .verify (.split .verify (.split (.split .verify .verify) .verify))))))) (.split (.split .verify (.split .verify .verify)) (.split (.split .verify (.split .verify (.split .verify .verify))) (.split (.split .verify (.split .verify (.split .verify (.split .verify .verify)))) (.split .verify (.split (.split .verify (.split .verify (.split .verify .verify))) (.split .verify (.split .verify (.split .verify .verify)))))))))) (.split (.split .verify (.split .verify (.split .verify (.split .verify .verify)))) (.split (.split (.split (.split .verify (.split .verify (.split .verify .verify))) (.split .verify (.split .verify (.split .verify (.split .verify .verify))))) (.split (.split .verify (.split .verify .verify)) (.split (.split .verify (.split .verify (.split .verify .verify))) (.split (.split .verify (.split .verify (.split .verify .verify))) (.split .verify (.split .verify (.split .verify .verify))))))) (.split (.split (.split .verify (.split .verify .verify)) (.split (.split .verify (.split .verify (.split .verify .verify))) (.split .verify (.split .verify (.split .verify .verify))))) (.split (.split .verify (.split (.split (.split .verify (.split .verify .verify)) (.split (.split .verify (.split .verify .verify)) (.split .verify (.split .verify .verify)))) (.split (.split .verify (.split .verify .verify)) (.split (.split .verify (.split .verify .verify)) (.split .verify (.split .verify (.split .verify .verify))))))) (.split (.split .verify (.split (.split .verify (.split (.split .verify .verify) (.split .verify .verify))) (.split .verify (.split (.split (.split .verify .verify) (.split .verify .verify)) (.split (.split .verify .verify) (.split (.split .verify .verify) (.split .verify .verify))))))) (.split .verify (.split (.split .verify .verify) (.split .verify (.split (.split .verify .verify) (.split (.split .verify (.split .verify .verify)) (.split .verify (.split .verify (.split .verify .verify))))))))))))))) (.split (.split (.split (.split (.split .verify (.split .verify (.split .verify (.split .verify (.split .verify .verify))))) (.split .verify (.split (.split .verify (.split .verify (.split .verify .verify))) (.split .verify (.split (.split .verify (.split .verify (.split .verify .verify))) (.split .verify (.split .verify (.split .verify .verify)))))))) (.split (.split (.split .verify (.split .verify (.split .verify .verify))) (.split (.split .verify .verify) (.split (.split .verify (.split .verify (.split .verify .verify))) (.split .verify (.split .verify (.split .verify .verify)))))) (.split (.split (.split .verify .verify) (.split .verify (.split .verify .verify))) (.split (.split (.split .verify (.split (.split .verify .verify) (.split .verify (.split .verify .verify)))) (.split .verify (.split (.split .verify (.split .verify .verify)) (.split .verify (.split .verify .verify))))) (.split (.split (.split .verify (.split .verify .verify)) (.split .verify (.split (.split (.split .verify .verify) (.split .verify .verify)) (.split .verify (.split (.split .verify .verify) (.split .verify .verify)))))) (.split .verify (.split .verify (.split .verify (.split (.split .verify (.split .verify .verify)) (.split .verify (.split .verify (.split .verify .verify)))))))))))) (.split (.split (.split .verify (.split .verify (.split (.split .verify .verify) (.split .verify (.split .verify .verify))))) (.split .verify (.split (.split .verify (.split .verify .verify)) (.split .verify (.split .verify .verify))))) (.split (.split (.split .verify (.split .verify (.split .verify .verify))) (.split (.split (.split .verify .verify) (.split .verify (.split .verify (.split .verify .verify)))) (.split (.split .verify (.split (.split .verify .verify) (.split .verify (.split (.split .verify .verify) .verify)))) (.split .verify (.split .verify (.split (.split .verify (.split .verify .verify)) (.split .verify (.split .verify (.split .verify .verify))))))))) (.split (.split .verify .verify) (.split (.split (.split .verify .verify) (.split .verify .verify)) (.split (.split (.split .verify (.split .verify (.split .verify .verify))) (.split .verify (.split .verify (.split .verify .verify)))) (.split (.split .verify (.split .verify (.split .verify (.split .verify (.split .verify .verify))))) (.split .verify (.split .verify (.split .verify (.split .verify (.split .verify .verify)))))))))))) (.split (.split .verify (.split (.split .verify (.split .verify .verify)) (.split (.split .verify (.split (.split .verify .verify) (.split .verify (.split .verify .verify)))) (.split .verify (.split .verify (.split (.split .verify .verify) (.split .verify (.split .verify (.split .verify .verify))))))))) (.split (.split (.split (.split .verify .verify) (.split (.split .verify (.split .verify (.split .verify .verify))) (.split .verify (.split .verify (.split .verify (.split .verify (.split .verify .verify))))))) (.split .verify (.split (.split (.split .verify (.split .verify .verify)) (.split .verify (.split .verify .verify))) (.split (.split .verify (.split .verify (.split .verify .verify))) (.split .verify (.split .verify (.split .verify (.split .verify .verify)))))))) (.split (.split (.split .verify (.split .verify (.split .verify (.split .verify .verify)))) (.split (.split (.split .verify .verify) (.split (.split .verify .verify) (.split .verify (.split .verify (.split .verify .verify))))) (.split .verify (.split .verify (.split .verify .verify))))) (.split .verify (.split (.split .verify .verify) (.split (.split .verify (.split .verify .verify)) (.split (.split .verify .verify) .verify)))))))))) (.split (.split (.split .verify (.split .verify (.split .verify (.split (.split .verify (.split .verify .verify)) (.split .verify (.split .verify (.split .verify .verify))))))) (.split (.split .verify (.split .verify (.split .verify .verify))) (.split (.split (.split .verify .verify) (.split .verify (.split .verify .verify))) (.split .verify (.split .verify .verify))))) (.split .verify .verify))) .verify)

instance : DecidableEq PackedBranch := fun a b =>
  if h : (a.pending, a.included) = (b.pending, b.included) then
    isTrue (by cases a; cases b; cases h; rfl)
  else isFalse (fun e => h (congrArg (fun t => (t.pending, t.included)) e))

theorem exactLeafPlan : partitionPlan 128 ⟨fullMask, 0⟩ concretePlan = fixedLeaves := by
  decide +kernel

theorem verifiedInventory :
    (packedEnumerate 128 ⟨fullMask, 0⟩).all compactValid = true := by
  rw [← certified_partition 128 ⟨fullMask, 0⟩ concretePlan, exactLeafPlan]
  exact everyConcreteLeaf

end D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisCutoffDetails
