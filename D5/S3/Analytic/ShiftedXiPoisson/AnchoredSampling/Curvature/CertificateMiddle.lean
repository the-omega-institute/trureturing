/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/CertificateMiddle
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/CertificateMiddle
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/Certificate.allRoots_negative; premises=D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/CertificateMiddle.entries_checked
   digest: Every rational scale and ratio root in this range has a verified negative curvature profile certificate. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.CertificateCore

set_option autoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.CertificateMiddle

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.CertificateCore

private def batch0 : List (Box × VerificationTree) := [
  (rootBox 76800 102400 77040 686938 687070 5729 5930, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 77040 102400 77280 687053 687185 5729 5930, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 77280 102400 77520 687169 687301 5730 5931, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 77520 102400 77760 687285 687418 5730 5931, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 77760 102400 78000 687402 687536 5730 5931, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 78000 102400 78240 687519 687654 5731 5932, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 78240 102400 78480 687637 687773 5731 5932, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 78480 102400 78720 687756 687892 5731 5932, .split 2 .leaf (.split 2 .leaf .leaf))
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem batch0_checked : batch0.all entryCheck = true := by
  decide +kernel

private def batch1 : List (Box × VerificationTree) := [
  (rootBox 78720 102400 78960 687876 688012 5732 5933, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 78960 102400 79200 687996 688133 5732 5933, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 79200 102400 79440 688117 688255 5732 5933, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 79440 102400 79680 688238 688377 5732 5933, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 79680 102400 79920 688360 688500 5733 5934, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 79920 102400 80160 688483 688623 5733 5934, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 80160 102400 80400 688607 688748 5734 5935, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 80400 102400 80640 688731 688873 5734 5935, .split 2 .leaf (.split 2 .leaf .leaf))
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem batch1_checked : batch1.all entryCheck = true := by
  decide +kernel

private def batch2 : List (Box × VerificationTree) := [
  (rootBox 80640 102400 80880 688856 688999 5734 5935, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 80880 102400 81120 688982 689125 5735 5936, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 81120 102400 81360 689109 689253 5735 5936, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 81360 102400 81600 689236 689381 5735 5936, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 81600 102400 81840 689364 689509 5736 5937, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 81840 102400 82080 689493 689639 5736 5937, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 82080 102400 82320 689622 689769 5736 5937, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 82320 102400 82560 689753 689900 5737 5938, .split 2 .leaf (.split 2 .leaf .leaf))
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem batch2_checked : batch2.all entryCheck = true := by
  decide +kernel

private def batch3 : List (Box × VerificationTree) := [
  (rootBox 82560 102400 82800 689884 690032 5737 5938, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 82800 102400 83040 690016 690165 5738 5939, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 83040 102400 83280 690149 690299 5713 5964, .split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)),
  (rootBox 83280 102400 83520 690282 690433 5713 5964, .split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)),
  (rootBox 83520 102400 83760 690416 690568 5714 5965, .split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)),
  (rootBox 83760 102400 84000 690552 690704 5714 5965, .split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)),
  (rootBox 84000 102400 84240 690688 690841 5714 5965, .split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)),
  (rootBox 84240 102400 84480 690825 690979 5715 5966, .split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem batch3_checked : batch3.all entryCheck = true := by
  decide +kernel

private def batch4 : List (Box × VerificationTree) := [
  (rootBox 84480 102400 84720 690962 691118 5715 5966, .split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)),
  (rootBox 84720 102400 84960 691101 691257 5716 5967, .split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)),
  (rootBox 84960 102400 85200 691240 691397 5716 5967, .split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)),
  (rootBox 85200 102400 85440 691381 691539 5717 5968, .split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)),
  (rootBox 85440 102400 85680 691522 691681 5717 5968, .split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)),
  (rootBox 85680 102400 85920 691664 691824 5717 5968, .split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)),
  (rootBox 85920 102400 86160 691807 691968 5718 5969, .split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)),
  (rootBox 86160 102400 86400 691951 692113 5718 5969, .split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem batch4_checked : batch4.all entryCheck = true := by
  decide +kernel

private def batch5 : List (Box × VerificationTree) := [
  (rootBox 86400 102400 86640 692096 692259 5719 5970, .split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)),
  (rootBox 86640 102400 86880 692242 692406 5719 5970, .split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)),
  (rootBox 86880 102400 87120 692389 692554 5720 5971, .split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)),
  (rootBox 87120 102400 87360 692537 692703 5720 5971, .split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)),
  (rootBox 87360 102400 87600 692686 692852 5721 5972, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 87600 102400 87840 692836 693003 5721 5972, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 87840 102400 88080 692987 693155 5722 5973, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 88080 102400 88320 693139 693308 5722 5973, .split 2 .leaf (.split 2 .leaf .leaf))
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem batch5_checked : batch5.all entryCheck = true := by
  decide +kernel

private def batch6 : List (Box × VerificationTree) := [
  (rootBox 88320 102400 88560 693292 693462 5723 5974, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 88560 102400 88800 693445 693617 5723 5974, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 88800 102400 89040 693600 693773 5724 5975, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 89040 102400 89280 693757 693930 5724 5975, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 89280 102400 89520 693914 694089 5725 5976, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 89520 102400 89760 694072 694248 5725 5976, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 89760 102400 90000 694231 694409 5726 5977, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 90000 102400 90240 694392 694570 5726 5977, .split 2 .leaf (.split 2 .leaf .leaf))
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem batch6_checked : batch6.all entryCheck = true := by
  decide +kernel

private def batch7 : List (Box × VerificationTree) := [
  (rootBox 90240 102400 90480 694554 694733 5727 5978, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 90480 102400 90720 694716 694897 5728 5979, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 90720 102400 90960 694880 695062 5728 5979, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 90960 102400 91200 695046 695229 5729 5980, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 91200 102400 91440 695212 695396 5729 5980, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 91440 102400 91680 695380 695565 5730 5981, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 91680 102400 91920 695549 695735 5730 5981, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 91920 102400 92160 695719 695907 5731 5982, .split 2 .leaf (.split 2 .leaf .leaf))
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem batch7_checked : batch7.all entryCheck = true := by
  decide +kernel

private def batch8 : List (Box × VerificationTree) := [
  (rootBox 92160 102400 92304 695893 696007 5777 5938, .split 2 .leaf .leaf),
  (rootBox 92304 102400 92448 695997 696111 5777 5938, .split 2 .leaf .leaf),
  (rootBox 92448 102400 92592 696100 696215 5777 5938, .split 2 .leaf .leaf),
  (rootBox 92592 102400 92736 696205 696320 5778 5939, .split 2 .leaf .leaf),
  (rootBox 92736 102400 92880 696310 696425 5778 5939, .split 2 .leaf .leaf),
  (rootBox 92880 102400 93024 696415 696531 5779 5940, .split 2 .leaf .leaf),
  (rootBox 93024 102400 93168 696521 696638 5779 5940, .split 2 .leaf .leaf),
  (rootBox 93168 102400 93312 696627 696744 5779 5940, .split 2 .leaf .leaf)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem batch8_checked : batch8.all entryCheck = true := by
  decide +kernel

private def batch9 : List (Box × VerificationTree) := [
  (rootBox 93312 102400 93456 696734 696852 5780 5941, .split 2 .leaf .leaf),
  (rootBox 93456 102400 93600 696841 696959 5780 5941, .split 2 .leaf .leaf),
  (rootBox 93600 102400 93744 696949 697068 5781 5942, .split 2 .leaf .leaf),
  (rootBox 93744 102400 93888 697057 697177 5781 5942, .split 2 .leaf .leaf),
  (rootBox 93888 102400 94032 697166 697286 5781 5942, .split 2 .leaf .leaf),
  (rootBox 94032 102400 94176 697275 697396 5782 5943, .split 2 .leaf .leaf),
  (rootBox 94176 102400 94320 697385 697506 5782 5943, .split 2 .leaf .leaf),
  (rootBox 94320 102400 94464 697496 697617 5783 5944, .split 2 .leaf .leaf)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem batch9_checked : batch9.all entryCheck = true := by
  decide +kernel

private def batch10 : List (Box × VerificationTree) := [
  (rootBox 94464 102400 94608 697606 697728 5783 5944, .split 2 .leaf .leaf),
  (rootBox 94608 102400 94752 697718 697840 5784 5945, .split 2 .leaf .leaf),
  (rootBox 94752 102400 94896 697830 697953 5784 5945, .split 2 .leaf .leaf),
  (rootBox 94896 102400 95040 697942 698066 5785 5946, .split 2 .leaf .leaf),
  (rootBox 95040 102400 95184 698055 698179 5785 5946, .split 2 .leaf .leaf),
  (rootBox 95184 102400 95328 698169 698293 5786 5947, .split 2 .leaf .leaf),
  (rootBox 95328 102400 95472 698283 698408 5786 5947, .split 2 .leaf .leaf),
  (rootBox 95472 102400 95616 698398 698523 5786 5947, .split 2 .leaf .leaf)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem batch10_checked : batch10.all entryCheck = true := by
  decide +kernel

private def batch11 : List (Box × VerificationTree) := [
  (rootBox 95616 102400 95760 698513 698639 5787 5948, .split 2 .leaf .leaf),
  (rootBox 95760 102400 95904 698629 698756 5787 5948, .split 2 .leaf .leaf),
  (rootBox 95904 102400 96048 698745 698873 5788 5949, .split 2 .leaf .leaf),
  (rootBox 96048 102400 96192 698862 698990 5788 5949, .split 2 .leaf .leaf),
  (rootBox 96192 102400 96336 698980 699108 5789 5950, .split 2 .leaf .leaf),
  (rootBox 96336 102400 96480 699098 699227 5789 5950, .split 2 .leaf .leaf),
  (rootBox 96480 102400 96624 699217 699346 5790 5951, .split 2 .leaf .leaf),
  (rootBox 96624 102400 96768 699336 699466 5790 5951, .split 2 .leaf .leaf)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem batch11_checked : batch11.all entryCheck = true := by
  decide +kernel

private def batch12 : List (Box × VerificationTree) := [
  (rootBox 96768 102400 96912 699456 699587 5791 5952, .split 2 .leaf .leaf),
  (rootBox 96912 102400 97056 699577 699708 5792 5953, .split 2 .leaf .leaf),
  (rootBox 97056 102400 97200 699698 699830 5792 5953, .split 2 .leaf .leaf),
  (rootBox 97200 102400 97344 699820 699952 5793 5954, .split 2 .leaf .leaf),
  (rootBox 97344 102400 97488 699942 700076 5793 5954, .split 2 .leaf .leaf),
  (rootBox 97488 102400 97632 700065 700199 5794 5955, .split 2 .leaf .leaf),
  (rootBox 97632 102400 97776 700189 700324 5794 5955, .split 2 .leaf .leaf),
  (rootBox 97776 102400 97920 700313 700449 5795 5956, .split 2 .leaf .leaf)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem batch12_checked : batch12.all entryCheck = true := by
  decide +kernel

private def batch13 : List (Box × VerificationTree) := [
  (rootBox 97920 102400 98064 700438 700574 5795 5956, .split 2 .leaf .leaf),
  (rootBox 98064 102400 98208 700564 700701 5796 5957, .split 2 .leaf .leaf),
  (rootBox 98208 102400 98352 700690 700828 5797 5958, .split 2 .leaf .leaf),
  (rootBox 98352 102400 98496 700817 700956 5797 5958, .split 2 .leaf .leaf),
  (rootBox 98496 102400 98640 700945 701084 5798 5959, .split 2 .leaf .leaf),
  (rootBox 98640 102400 98784 701073 701213 5798 5959, .split 2 .leaf .leaf),
  (rootBox 98784 102400 98928 701203 701343 5799 5960, .split 2 .leaf .leaf),
  (rootBox 98928 102400 99072 701332 701473 5800 5961, .split 2 .leaf .leaf)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem batch13_checked : batch13.all entryCheck = true := by
  decide +kernel

private def batch14 : List (Box × VerificationTree) := [
  (rootBox 99072 102400 99216 701463 701605 5800 5961, .split 2 .leaf .leaf),
  (rootBox 99216 102400 99360 701594 701737 5801 5962, .split 2 .leaf .leaf),
  (rootBox 99360 102400 99504 701726 701869 5802 5963, .split 2 .leaf .leaf),
  (rootBox 99504 102400 99648 701859 702003 5802 5963, .split 2 .leaf .leaf),
  (rootBox 99648 102400 99792 701992 702137 5803 5964, .split 2 .leaf .leaf),
  (rootBox 99792 102400 99936 702126 702272 5804 5965, .split 2 .leaf .leaf),
  (rootBox 99936 102400 100080 702261 702408 5804 5965, .split 2 .leaf .leaf),
  (rootBox 100080 102400 100224 702397 702544 5805 5966, .split 2 .leaf .leaf)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem batch14_checked : batch14.all entryCheck = true := by
  decide +kernel

private def batch15 : List (Box × VerificationTree) := [
  (rootBox 100224 102400 100368 702534 702681 5806 5967, .leaf),
  (rootBox 100368 102400 100512 702671 702819 5806 5967, .leaf),
  (rootBox 100512 102400 100656 702809 702958 5807 5968, .leaf),
  (rootBox 100656 102400 100800 702948 703098 5808 5969, .leaf),
  (rootBox 100800 102400 100944 703087 703238 5809 5970, .leaf),
  (rootBox 100944 102400 101088 703228 703380 5809 5970, .leaf),
  (rootBox 101088 102400 101232 703369 703522 5810 5971, .leaf),
  (rootBox 101232 102400 101376 703511 703665 5811 5972, .leaf)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem batch15_checked : batch15.all entryCheck = true := by
  decide +kernel

def entries : List (Box × VerificationTree) :=
  batch0 ++
  batch1 ++
  batch2 ++
  batch3 ++
  batch4 ++
  batch5 ++
  batch6 ++
  batch7 ++
  batch8 ++
  batch9 ++
  batch10 ++
  batch11 ++
  batch12 ++
  batch13 ++
  batch14 ++
  batch15

theorem entries_checked : entries.all entryCheck = true := by
  simp only [entries, List.all_append, Bool.and_true,
    batch0_checked, batch1_checked, batch2_checked, batch3_checked, batch4_checked,
    batch5_checked, batch6_checked, batch7_checked, batch8_checked, batch9_checked,
    batch10_checked, batch11_checked, batch12_checked, batch13_checked, batch14_checked,
    batch15_checked]

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.CertificateMiddle
