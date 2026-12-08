/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/CertificateLow
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/CertificateLow
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/Certificate.allRoots_negative; premises=D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/CertificateLow.entries_checked
   digest: Every rational scale and ratio root in this range has a verified negative curvature profile certificate. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.CertificateCore

set_option autoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.CertificateLow

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.CertificateCore

private def batch0 : List (Box × VerificationTree) := [
  (rootBox 0 102400 400 666654 666740 5648 5899, .split 2 (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))),
  (rootBox 400 102400 800 666715 666800 5648 5899, .split 2 (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))),
  (rootBox 800 102400 1200 666775 666861 5649 5900, .split 2 (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))),
  (rootBox 1200 102400 1600 666836 666922 5649 5900, .split 2 (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))),
  (rootBox 1600 102400 2000 666897 666984 5649 5900, .split 2 (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))),
  (rootBox 2000 102400 2400 666959 667046 5649 5900, .split 2 (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))),
  (rootBox 2400 102400 2800 667021 667108 5649 5900, .split 2 (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))),
  (rootBox 2800 102400 3200 667083 667170 5650 5901, .split 2 (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)))
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem batch0_checked : batch0.all entryCheck = true := by
  decide +kernel

private def batch1 : List (Box × VerificationTree) := [
  (rootBox 3200 102400 3600 667145 667233 5650 5901, .split 2 (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))),
  (rootBox 3600 102400 4000 667207 667295 5650 5901, .split 2 (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))),
  (rootBox 4000 102400 4400 667270 667359 5650 5901, .split 2 (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))),
  (rootBox 4400 102400 4800 667333 667422 5651 5902, .split 2 (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))),
  (rootBox 4800 102400 5200 667397 667486 5651 5902, .split 2 (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))),
  (rootBox 5200 102400 5600 667460 667550 5651 5902, .split 2 (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))),
  (rootBox 5600 102400 6000 667524 667614 5651 5902, .split 2 (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))),
  (rootBox 6000 102400 6400 667589 667678 5652 5903, .split 2 (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)))
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem batch1_checked : batch1.all entryCheck = true := by
  decide +kernel

private def batch2 : List (Box × VerificationTree) := [
  (rootBox 6400 102400 6800 667653 667743 5652 5903, .split 2 (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))),
  (rootBox 6800 102400 7200 667718 667808 5652 5903, .split 2 (.split 2 .leaf (.split 2 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))),
  (rootBox 7200 102400 7600 667783 667874 5652 5903, .split 2 (.split 2 .leaf (.split 2 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))),
  (rootBox 7600 102400 8000 667848 667939 5652 5903, .split 2 (.split 2 .leaf (.split 2 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))),
  (rootBox 8000 102400 8400 667914 668005 5653 5904, .split 2 (.split 2 .leaf (.split 2 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))),
  (rootBox 8400 102400 8800 667980 668072 5653 5904, .split 2 (.split 2 .leaf (.split 2 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))),
  (rootBox 8800 102400 9200 668046 668138 5653 5904, .split 2 (.split 2 .leaf (.split 2 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))),
  (rootBox 9200 102400 9600 668113 668205 5653 5904, .split 2 (.split 2 .leaf (.split 2 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)))
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem batch2_checked : batch2.all entryCheck = true := by
  decide +kernel

private def batch3 : List (Box × VerificationTree) := [
  (rootBox 9600 102400 10000 668180 668273 5654 5905, .split 2 (.split 2 .leaf (.split 2 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))),
  (rootBox 10000 102400 10400 668247 668340 5654 5905, .split 2 (.split 2 .leaf (.split 2 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))),
  (rootBox 10400 102400 10800 668315 668408 5654 5905, .split 2 (.split 2 .leaf (.split 2 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))),
  (rootBox 10800 102400 11200 668383 668476 5654 5905, .split 2 (.split 2 .leaf (.split 2 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))),
  (rootBox 11200 102400 11600 668451 668545 5655 5906, .split 2 (.split 2 .leaf (.split 2 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))),
  (rootBox 11600 102400 12000 668519 668613 5655 5906, .split 2 (.split 2 .leaf (.split 2 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))),
  (rootBox 12000 102400 12400 668588 668682 5655 5906, .split 2 (.split 2 .leaf (.split 2 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))),
  (rootBox 12400 102400 12800 668657 668752 5655 5906, .split 2 (.split 2 .leaf (.split 2 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)))
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem batch3_checked : batch3.all entryCheck = true := by
  decide +kernel

private def batch4 : List (Box × VerificationTree) := [
  (rootBox 12800 102400 13200 668727 668822 5655 5906, .split 2 (.split 2 .leaf (.split 2 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))),
  (rootBox 13200 102400 13600 668796 668892 5656 5907, .split 2 (.split 2 .leaf (.split 2 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))),
  (rootBox 13600 102400 14000 668866 668962 5656 5907, .split 2 (.split 2 .leaf (.split 2 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))),
  (rootBox 14000 102400 14400 668937 669033 5656 5907, .split 2 (.split 2 .leaf (.split 2 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))),
  (rootBox 14400 102400 14800 669008 669104 5656 5907, .split 2 (.split 2 .leaf (.split 2 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))),
  (rootBox 14800 102400 15200 669079 669176 5657 5908, .split 2 (.split 2 .leaf (.split 2 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))),
  (rootBox 15200 102400 15600 669150 669247 5657 5908, .split 2 (.split 2 .leaf (.split 2 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))),
  (rootBox 15600 102400 16000 669222 669319 5657 5908, .split 2 (.split 2 .leaf (.split 2 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)))
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem batch4_checked : batch4.all entryCheck = true := by
  decide +kernel

private def batch5 : List (Box × VerificationTree) := [
  (rootBox 16000 102400 16400 669294 669392 5657 5908, .split 2 (.split 2 .leaf (.split 2 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))),
  (rootBox 16400 102400 16800 669366 669465 5658 5909, .split 2 (.split 2 .leaf (.split 2 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))),
  (rootBox 16800 102400 17200 669439 669538 5658 5909, .split 2 (.split 2 .leaf (.split 2 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))),
  (rootBox 17200 102400 17600 669512 669611 5658 5909, .split 2 (.split 2 .leaf (.split 2 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))),
  (rootBox 17600 102400 18000 669586 669685 5658 5909, .split 2 (.split 2 .leaf (.split 2 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))),
  (rootBox 18000 102400 18400 669660 669759 5659 5910, .split 2 (.split 2 .leaf (.split 2 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))),
  (rootBox 18400 102400 18800 669734 669834 5659 5910, .split 2 (.split 2 .leaf (.split 2 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))),
  (rootBox 18800 102400 19200 669809 669909 5659 5910, .split 2 (.split 2 .leaf (.split 2 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)))
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem batch5_checked : batch5.all entryCheck = true := by
  decide +kernel

private def batch6 : List (Box × VerificationTree) := [
  (rootBox 19200 102400 19600 669884 669984 5659 5910, .split 2 (.split 2 .leaf (.split 2 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))),
  (rootBox 19600 102400 20000 669959 670060 5659 5910, .split 2 (.split 2 .leaf (.split 2 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))),
  (rootBox 20000 102400 20400 670035 670136 5660 5911, .split 2 (.split 2 .leaf (.split 2 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))),
  (rootBox 20400 102400 20800 670111 670213 5660 5911, .split 2 (.split 2 .leaf (.split 2 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))),
  (rootBox 20800 102400 21200 670187 670289 5660 5911, .split 2 (.split 2 .leaf (.split 2 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))),
  (rootBox 21200 102400 21600 670264 670367 5660 5911, .split 2 (.split 2 .leaf (.split 2 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))),
  (rootBox 21600 102400 22000 670341 670444 5661 5912, .split 2 (.split 2 .leaf (.split 2 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))),
  (rootBox 22000 102400 22400 670419 670522 5661 5912, .split 2 (.split 2 .leaf (.split 2 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)))
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem batch6_checked : batch6.all entryCheck = true := by
  decide +kernel

private def batch7 : List (Box × VerificationTree) := [
  (rootBox 22400 102400 22800 670497 670601 5661 5912, .split 2 (.split 2 .leaf (.split 2 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))),
  (rootBox 22800 102400 23200 670575 670679 5661 5912, .split 2 (.split 2 .leaf (.split 2 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))),
  (rootBox 23200 102400 23600 670654 670758 5662 5913, .split 2 (.split 2 .leaf (.split 2 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))),
  (rootBox 23600 102400 24000 670733 670838 5662 5913, .split 2 (.split 2 .leaf (.split 2 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))),
  (rootBox 24000 102400 24400 670812 670918 5662 5913, .split 2 (.split 2 .leaf (.split 2 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))),
  (rootBox 24400 102400 24800 670892 670998 5662 5913, .split 2 (.split 2 .leaf (.split 2 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))),
  (rootBox 24800 102400 25200 670973 671079 5663 5914, .split 2 (.split 2 .leaf (.split 2 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))),
  (rootBox 25200 102400 25600 671054 671160 5663 5914, .split 2 (.split 2 .leaf (.split 2 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)))
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem batch7_checked : batch7.all entryCheck = true := by
  decide +kernel

private def batch8 : List (Box × VerificationTree) := [
  (rootBox 25600 102400 26000 671135 671242 5663 5914, .split 2 (.split 2 .leaf (.split 2 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))),
  (rootBox 26000 102400 26400 671216 671324 5663 5914, .split 2 (.split 2 .leaf (.split 2 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))),
  (rootBox 26400 102400 26800 671298 671406 5664 5915, .split 2 (.split 2 .leaf (.split 2 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))),
  (rootBox 26800 102400 27200 671381 671489 5664 5915, .split 2 (.split 2 .leaf (.split 2 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))),
  (rootBox 27200 102400 27600 671464 671573 5664 5915, .split 2 (.split 2 .leaf (.split 2 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))),
  (rootBox 27600 102400 28000 671547 671656 5664 5915, .split 2 (.split 2 .leaf (.split 2 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))),
  (rootBox 28000 102400 28400 671631 671741 5665 5916, .split 2 (.split 2 .leaf (.split 2 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))),
  (rootBox 28400 102400 28800 671715 671825 5665 5916, .split 2 (.split 2 .leaf (.split 2 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)))
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem batch8_checked : batch8.all entryCheck = true := by
  decide +kernel

private def batch9 : List (Box × VerificationTree) := [
  (rootBox 28800 102400 29200 671800 671910 5665 5916, .split 2 (.split 2 .leaf (.split 2 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))),
  (rootBox 29200 102400 29600 671885 671996 5665 5916, .split 2 (.split 2 .leaf (.split 2 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))),
  (rootBox 29600 102400 30000 671970 672082 5666 5917, .split 2 (.split 2 .leaf (.split 2 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))),
  (rootBox 30000 102400 30400 672056 672168 5666 5917, .split 2 (.split 2 .leaf (.split 2 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))),
  (rootBox 30400 102400 30800 672143 672255 5666 5917, .split 2 (.split 2 .leaf (.split 2 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))),
  (rootBox 30800 102400 31000 672236 672293 5731 5852, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 31000 102400 31200 672279 672336 5731 5852, .split 2 .leaf .leaf),
  (rootBox 31200 102400 31600 672317 672430 5667 5918, .split 2 (.split 2 .leaf (.split 2 .leaf .leaf)) (.split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)))
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem batch9_checked : batch9.all entryCheck = true := by
  decide +kernel

private def batch10 : List (Box × VerificationTree) := [
  (rootBox 31600 102400 31800 672411 672468 5732 5853, .split 2 .leaf .leaf),
  (rootBox 31800 102400 32000 672455 672513 5732 5853, .split 2 .leaf .leaf),
  (rootBox 32000 102400 32200 672499 672557 5732 5853, .split 2 .leaf .leaf),
  (rootBox 32200 102400 32400 672544 672601 5732 5853, .split 2 .leaf .leaf),
  (rootBox 32400 102400 32600 672588 672646 5732 5853, .split 2 .leaf .leaf),
  (rootBox 32600 102400 32800 672633 672691 5732 5853, .split 2 .leaf .leaf),
  (rootBox 32800 102400 33000 672677 672735 5733 5854, .split 2 .leaf .leaf),
  (rootBox 33000 102400 33200 672722 672780 5733 5854, .split 2 .leaf .leaf)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem batch10_checked : batch10.all entryCheck = true := by
  decide +kernel

private def batch11 : List (Box × VerificationTree) := [
  (rootBox 33200 102400 33400 672767 672825 5733 5854, .split 2 .leaf .leaf),
  (rootBox 33400 102400 33600 672812 672871 5733 5854, .split 2 .leaf .leaf),
  (rootBox 33600 102400 33800 672857 672916 5733 5854, .split 2 .leaf .leaf),
  (rootBox 33800 102400 34000 672903 672961 5733 5854, .split 2 .leaf .leaf),
  (rootBox 34000 102400 34200 672948 673007 5733 5854, .split 2 .leaf .leaf),
  (rootBox 34200 102400 34400 672994 673053 5733 5854, .split 2 .leaf .leaf),
  (rootBox 34400 102400 34600 673039 673098 5734 5855, .split 2 .leaf .leaf),
  (rootBox 34600 102400 34800 673085 673144 5734 5855, .split 2 .leaf .leaf)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem batch11_checked : batch11.all entryCheck = true := by
  decide +kernel

private def batch12 : List (Box × VerificationTree) := [
  (rootBox 34800 102400 35000 673131 673190 5734 5855, .split 2 .leaf .leaf),
  (rootBox 35000 102400 35200 673177 673237 5734 5855, .split 2 .leaf .leaf),
  (rootBox 35200 102400 35400 673223 673283 5734 5855, .split 2 .leaf .leaf),
  (rootBox 35400 102400 35600 673270 673329 5734 5855, .split 2 .leaf .leaf),
  (rootBox 35600 102400 35800 673316 673376 5734 5855, .split 2 .leaf .leaf),
  (rootBox 35800 102400 36000 673363 673423 5735 5856, .split 2 .leaf .leaf),
  (rootBox 36000 102400 36200 673409 673470 5735 5856, .split 2 .leaf .leaf),
  (rootBox 36200 102400 36400 673456 673517 5735 5856, .split 2 .leaf .leaf)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem batch12_checked : batch12.all entryCheck = true := by
  decide +kernel

private def batch13 : List (Box × VerificationTree) := [
  (rootBox 36400 102400 36600 673503 673564 5735 5856, .split 2 .leaf .leaf),
  (rootBox 36600 102400 36800 673550 673611 5735 5856, .split 2 .leaf .leaf),
  (rootBox 36800 102400 37000 673597 673658 5735 5856, .split 2 .leaf .leaf),
  (rootBox 37000 102400 37200 673645 673706 5735 5856, .split 2 .leaf .leaf),
  (rootBox 37200 102400 37400 673692 673753 5735 5856, .split 2 .leaf .leaf),
  (rootBox 37400 102400 37600 673740 673801 5736 5857, .split 2 .leaf .leaf),
  (rootBox 37600 102400 37800 673788 673849 5736 5857, .split 2 .leaf .leaf),
  (rootBox 37800 102400 38000 673836 673897 5736 5857, .split 2 .leaf .leaf)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem batch13_checked : batch13.all entryCheck = true := by
  decide +kernel

private def batch14 : List (Box × VerificationTree) := [
  (rootBox 38000 102400 38200 673884 673945 5736 5857, .split 2 .leaf .leaf),
  (rootBox 38200 102400 38400 673932 673994 5736 5857, .split 2 .leaf .leaf),
  (rootBox 38400 102400 38600 673980 674042 5736 5857, .split 2 .leaf .leaf),
  (rootBox 38600 102400 38800 674029 674091 5736 5857, .split 2 .leaf .leaf),
  (rootBox 38800 102400 39000 674077 674139 5736 5857, .split 2 .leaf .leaf),
  (rootBox 39000 102400 39200 674126 674188 5737 5858, .split 2 .leaf .leaf),
  (rootBox 39200 102400 39400 674175 674237 5737 5858, .split 2 .leaf .leaf),
  (rootBox 39400 102400 39600 674224 674286 5737 5858, .split 2 .leaf .leaf)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem batch14_checked : batch14.all entryCheck = true := by
  decide +kernel

private def batch15 : List (Box × VerificationTree) := [
  (rootBox 39600 102400 39800 674273 674336 5737 5858, .split 2 .leaf .leaf),
  (rootBox 39800 102400 40000 674322 674385 5737 5858, .split 2 .leaf .leaf),
  (rootBox 40000 102400 40200 674372 674435 5737 5858, .split 2 .leaf .leaf),
  (rootBox 40200 102400 40400 674421 674484 5737 5858, .split 2 .leaf .leaf),
  (rootBox 40400 102400 40600 674471 674534 5738 5859, .split 2 .leaf .leaf),
  (rootBox 40600 102400 40800 674521 674584 5738 5859, .split 2 .leaf .leaf),
  (rootBox 40800 102400 41000 674571 674634 5738 5859, .split 2 .leaf .leaf),
  (rootBox 41000 102400 41200 674621 674685 5738 5859, .split 2 .leaf .leaf)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem batch15_checked : batch15.all entryCheck = true := by
  decide +kernel

private def batch16 : List (Box × VerificationTree) := [
  (rootBox 41200 102400 41400 674671 674735 5738 5859, .split 2 .leaf .leaf),
  (rootBox 41400 102400 41600 674722 674786 5738 5859, .split 2 .leaf .leaf),
  (rootBox 41600 102400 41800 674772 674837 5738 5859, .split 2 .leaf .leaf),
  (rootBox 41800 102400 42000 674823 674887 5738 5859, .split 2 .leaf .leaf),
  (rootBox 42000 102400 42200 674874 674939 5739 5860, .split 2 .leaf .leaf),
  (rootBox 42200 102400 42400 674925 674990 5739 5860, .split 2 .leaf .leaf),
  (rootBox 42400 102400 42600 674976 675041 5739 5860, .split 2 .leaf .leaf),
  (rootBox 42600 102400 42800 675028 675093 5739 5860, .split 2 .leaf .leaf)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem batch16_checked : batch16.all entryCheck = true := by
  decide +kernel

private def batch17 : List (Box × VerificationTree) := [
  (rootBox 42800 102400 43000 675079 675144 5739 5860, .split 2 .leaf .leaf),
  (rootBox 43000 102400 43200 675131 675196 5739 5860, .split 2 .leaf .leaf),
  (rootBox 43200 102400 43400 675183 675248 5739 5860, .split 2 .leaf .leaf),
  (rootBox 43400 102400 43600 675235 675300 5740 5861, .split 2 .leaf .leaf),
  (rootBox 43600 102400 43800 675287 675352 5740 5861, .split 2 .leaf .leaf),
  (rootBox 43800 102400 44000 675339 675405 5740 5861, .split 2 .leaf .leaf),
  (rootBox 44000 102400 44200 675391 675457 5740 5861, .split 2 .leaf .leaf),
  (rootBox 44200 102400 44400 675444 675510 5740 5861, .split 2 .leaf .leaf)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem batch17_checked : batch17.all entryCheck = true := by
  decide +kernel

private def batch18 : List (Box × VerificationTree) := [
  (rootBox 44400 102400 44600 675497 675563 5740 5861, .split 2 .leaf .leaf),
  (rootBox 44600 102400 44800 675550 675616 5740 5861, .split 2 .leaf .leaf),
  (rootBox 44800 102400 45000 675603 675669 5741 5862, .split 2 .leaf .leaf),
  (rootBox 45000 102400 45200 675656 675723 5741 5862, .split 2 .leaf .leaf),
  (rootBox 45200 102400 45400 675709 675776 5741 5862, .split 2 .leaf .leaf),
  (rootBox 45400 102400 45600 675763 675830 5741 5862, .split 2 .leaf .leaf),
  (rootBox 45600 102400 45800 675817 675884 5741 5862, .split 2 .leaf .leaf),
  (rootBox 45800 102400 46000 675870 675938 5741 5862, .split 2 .leaf .leaf)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem batch18_checked : batch18.all entryCheck = true := by
  decide +kernel

private def batch19 : List (Box × VerificationTree) := [
  (rootBox 46000 102400 46200 675924 675992 5741 5862, .split 2 .leaf .leaf),
  (rootBox 46200 102400 46400 675979 676047 5742 5863, .split 2 .leaf .leaf),
  (rootBox 46400 102400 46600 676033 676101 5742 5863, .split 2 .leaf .leaf),
  (rootBox 46600 102400 46800 676088 676156 5742 5863, .split 2 .leaf .leaf),
  (rootBox 46800 102400 47000 676142 676211 5742 5863, .split 2 .leaf .leaf),
  (rootBox 47000 102400 47200 676197 676266 5742 5863, .split 2 .leaf .leaf),
  (rootBox 47200 102400 47400 676252 676321 5742 5863, .split 2 .leaf .leaf),
  (rootBox 47400 102400 47600 676307 676376 5742 5863, .split 2 .leaf .leaf)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem batch19_checked : batch19.all entryCheck = true := by
  decide +kernel

private def batch20 : List (Box × VerificationTree) := [
  (rootBox 47600 102400 47800 676363 676432 5743 5864, .split 2 .leaf .leaf),
  (rootBox 47800 102400 48000 676418 676488 5743 5864, .split 2 .leaf .leaf),
  (rootBox 48000 102400 48200 676474 676544 5743 5864, .split 2 .leaf .leaf),
  (rootBox 48200 102400 48400 676530 676600 5723 5884, .split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)),
  (rootBox 48400 102400 48600 676586 676656 5723 5884, .split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)),
  (rootBox 48600 102400 48800 676642 676712 5723 5884, .split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)),
  (rootBox 48800 102400 49000 676699 676769 5723 5884, .split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)),
  (rootBox 49000 102400 49200 676755 676826 5744 5865, .split 2 .leaf .leaf)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem batch20_checked : batch20.all entryCheck = true := by
  decide +kernel

private def batch21 : List (Box × VerificationTree) := [
  (rootBox 49200 102400 49400 676812 676883 5724 5885, .split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)),
  (rootBox 49400 102400 49600 676869 676940 5724 5885, .split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)),
  (rootBox 49600 102400 49800 676926 676997 5724 5885, .split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)),
  (rootBox 49800 102400 50000 676984 677055 5724 5885, .split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)),
  (rootBox 50000 102400 50200 677041 677113 5724 5885, .split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)),
  (rootBox 50200 102400 50400 677099 677170 5724 5885, .split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)),
  (rootBox 50400 102400 50600 677157 677229 5725 5886, .split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)),
  (rootBox 50600 102400 50800 677215 677287 5725 5886, .split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem batch21_checked : batch21.all entryCheck = true := by
  decide +kernel

private def batch22 : List (Box × VerificationTree) := [
  (rootBox 50800 102400 51000 677273 677345 5725 5886, .split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)),
  (rootBox 51000 102400 51200 677332 677404 5725 5886, .split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)),
  (rootBox 51200 102400 51400 677390 677463 5725 5886, .split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)),
  (rootBox 51400 102400 51600 677449 677522 5725 5886, .split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)),
  (rootBox 51600 102400 51800 677508 677581 5725 5886, .split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)),
  (rootBox 51800 102400 52000 677567 677640 5726 5887, .split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)),
  (rootBox 52000 102400 52200 677627 677700 5726 5887, .split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)),
  (rootBox 52200 102400 52400 677686 677760 5726 5887, .split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem batch22_checked : batch22.all entryCheck = true := by
  decide +kernel

private def batch23 : List (Box × VerificationTree) := [
  (rootBox 52400 102400 52600 677746 677820 5726 5887, .split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)),
  (rootBox 52600 102400 52800 677806 677880 5726 5887, .split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)),
  (rootBox 52800 102400 53000 677866 677940 5726 5887, .split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)),
  (rootBox 53000 102400 53200 677927 678001 5726 5887, .split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)),
  (rootBox 53200 102400 53400 677987 678062 5727 5888, .split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)),
  (rootBox 53400 102400 53600 678048 678123 5727 5888, .split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)),
  (rootBox 53600 102400 53800 678109 678184 5727 5888, .split 2 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)),
  (rootBox 53800 102400 54000 678170 678245 5727 5888, .split 2 .leaf (.split 2 .leaf .leaf))
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem batch23_checked : batch23.all entryCheck = true := by
  decide +kernel

private def batch24 : List (Box × VerificationTree) := [
  (rootBox 54000 102400 54200 678232 678307 5727 5888, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 54200 102400 54400 678293 678369 5727 5888, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 54400 102400 54600 678355 678431 5728 5889, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 54600 102400 54800 678417 678493 5728 5889, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 54800 102400 55000 678479 678555 5728 5889, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 55000 102400 55200 678542 678618 5728 5889, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 55200 102400 55400 678604 678681 5728 5889, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 55400 102400 55600 678667 678744 5728 5889, .split 2 .leaf (.split 2 .leaf .leaf))
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem batch24_checked : batch24.all entryCheck = true := by
  decide +kernel

private def batch25 : List (Box × VerificationTree) := [
  (rootBox 55600 102400 55800 678730 678807 5728 5889, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 55800 102400 56000 678794 678871 5729 5890, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 56000 102400 56200 678857 678934 5729 5890, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 56200 102400 56400 678921 678998 5729 5890, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 56400 102400 56600 678985 679063 5729 5890, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 56600 102400 56800 679049 679127 5729 5890, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 56800 102400 57000 679113 679191 5729 5890, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 57000 102400 57200 679178 679256 5730 5891, .split 2 .leaf (.split 2 .leaf .leaf))
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem batch25_checked : batch25.all entryCheck = true := by
  decide +kernel

private def batch26 : List (Box × VerificationTree) := [
  (rootBox 57200 102400 57400 679243 679321 5730 5891, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 57400 102400 57600 679308 679387 5730 5891, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 57600 102400 57800 679373 679452 5730 5891, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 57800 102400 58000 679438 679518 5730 5891, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 58000 102400 58200 679504 679584 5730 5891, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 58200 102400 58400 679570 679650 5731 5892, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 58400 102400 58600 679636 679716 5731 5892, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 58600 102400 58800 679703 679783 5731 5892, .split 2 .leaf (.split 2 .leaf .leaf))
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem batch26_checked : batch26.all entryCheck = true := by
  decide +kernel

private def batch27 : List (Box × VerificationTree) := [
  (rootBox 58800 102400 59000 679769 679850 5731 5892, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 59000 102400 59200 679836 679917 5731 5892, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 59200 102400 59400 679903 679984 5731 5892, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 59400 102400 59600 679971 680052 5732 5893, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 59600 102400 59800 680038 680120 5732 5893, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 59800 102400 60000 680106 680188 5732 5893, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 60000 102400 60200 680174 680256 5732 5893, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 60200 102400 60400 680242 680325 5732 5893, .split 2 .leaf (.split 2 .leaf .leaf))
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem batch27_checked : batch27.all entryCheck = true := by
  decide +kernel

private def batch28 : List (Box × VerificationTree) := [
  (rootBox 60400 102400 60600 680311 680393 5732 5893, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 60600 102400 60800 680380 680463 5733 5894, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 60800 102400 61000 680449 680532 5733 5894, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 61000 102400 61200 680518 680601 5733 5894, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 61200 102400 61400 680588 680671 5733 5894, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 61400 102400 61600 680658 680741 5733 5894, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 61600 102400 61800 680728 680812 5733 5894, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 61800 102400 62000 680798 680882 5734 5895, .split 2 .leaf (.split 2 .leaf .leaf))
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem batch28_checked : batch28.all entryCheck = true := by
  decide +kernel

private def batch29 : List (Box × VerificationTree) := [
  (rootBox 62000 102400 62200 680868 680953 5734 5895, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 62200 102400 62400 680939 681024 5734 5895, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 62400 102400 62600 681010 681095 5734 5895, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 62600 102400 62800 681082 681167 5734 5895, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 62800 102400 63000 681153 681239 5734 5895, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 63000 102400 63200 681225 681311 5735 5896, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 63200 102400 63400 681297 681384 5735 5896, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 63400 102400 63600 681370 681456 5735 5896, .split 2 .leaf (.split 2 .leaf .leaf))
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem batch29_checked : batch29.all entryCheck = true := by
  decide +kernel

private def batch30 : List (Box × VerificationTree) := [
  (rootBox 63600 102400 63800 681443 681529 5735 5896, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 63800 102400 64000 681515 681602 5735 5896, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 64000 102400 64200 681589 681676 5736 5897, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 64200 102400 64400 681662 681750 5736 5897, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 64400 102400 64600 681736 681824 5736 5897, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 64600 102400 64800 681810 681898 5736 5897, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 64800 102400 65000 681884 681973 5736 5897, .split 2 .leaf (.split 2 .leaf .leaf)),
  (rootBox 65000 102400 65200 681959 682048 5736 5897, .split 2 .leaf .leaf)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem batch30_checked : batch30.all entryCheck = true := by
  decide +kernel

private def batch31 : List (Box × VerificationTree) := [
  (rootBox 65200 102400 65400 682034 682123 5737 5898, .split 2 .leaf .leaf),
  (rootBox 65400 102400 65600 682109 682198 5737 5898, .split 2 .leaf .leaf),
  (rootBox 65600 102400 65800 682185 682274 5737 5898, .split 2 .leaf .leaf),
  (rootBox 65800 102400 66000 682260 682350 5737 5898, .split 2 .leaf .leaf),
  (rootBox 66000 102400 66200 682337 682427 5737 5898, .split 2 .leaf .leaf),
  (rootBox 66200 102400 66400 682413 682503 5738 5899, .split 2 .leaf .leaf),
  (rootBox 66400 102400 66600 682490 682580 5738 5899, .split 2 .leaf .leaf),
  (rootBox 66600 102400 66800 682567 682658 5738 5899, .split 2 .leaf .leaf)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem batch31_checked : batch31.all entryCheck = true := by
  decide +kernel

private def batch32 : List (Box × VerificationTree) := [
  (rootBox 66800 102400 67000 682644 682735 5738 5899, .split 2 .leaf .leaf),
  (rootBox 67000 102400 67200 682721 682813 5738 5899, .split 2 .leaf .leaf),
  (rootBox 67200 102400 67400 682799 682891 5738 5899, .split 2 .leaf .leaf),
  (rootBox 67400 102400 67600 682877 682970 5739 5900, .split 2 .leaf .leaf),
  (rootBox 67600 102400 67800 682956 683048 5739 5900, .split 2 .leaf .leaf),
  (rootBox 67800 102400 68000 683035 683128 5739 5900, .split 2 .leaf .leaf),
  (rootBox 68000 102400 68200 683114 683207 5739 5900, .split 2 .leaf .leaf),
  (rootBox 68200 102400 68400 683193 683287 5739 5900, .split 2 .leaf .leaf)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem batch32_checked : batch32.all entryCheck = true := by
  decide +kernel

private def batch33 : List (Box × VerificationTree) := [
  (rootBox 68400 102400 68600 683273 683367 5740 5901, .split 2 .leaf .leaf),
  (rootBox 68600 102400 68800 683353 683447 5740 5901, .split 2 .leaf .leaf),
  (rootBox 68800 102400 69000 683433 683528 5740 5901, .split 2 .leaf .leaf),
  (rootBox 69000 102400 69200 683514 683609 5740 5901, .split 2 .leaf .leaf),
  (rootBox 69200 102400 69400 683595 683690 5740 5901, .split 2 .leaf .leaf),
  (rootBox 69400 102400 69600 683676 683772 5741 5902, .split 2 .leaf .leaf),
  (rootBox 69600 102400 69800 683758 683854 5741 5902, .split 2 .leaf .leaf),
  (rootBox 69800 102400 70000 683840 683936 5741 5902, .split 2 .leaf .leaf)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem batch33_checked : batch33.all entryCheck = true := by
  decide +kernel

private def batch34 : List (Box × VerificationTree) := [
  (rootBox 70000 102400 70200 683922 684019 5741 5902, .split 2 .leaf .leaf),
  (rootBox 70200 102400 70400 684005 684102 5741 5902, .split 2 .leaf .leaf),
  (rootBox 70400 102400 70600 684088 684185 5742 5903, .split 2 .leaf .leaf),
  (rootBox 70600 102400 70800 684172 684269 5742 5903, .split 2 .leaf .leaf),
  (rootBox 70800 102400 71000 684255 684353 5742 5903, .split 2 .leaf .leaf),
  (rootBox 71000 102400 71200 684339 684438 5742 5903, .split 2 .leaf .leaf),
  (rootBox 71200 102400 71400 684424 684522 5743 5904, .split 2 .leaf .leaf),
  (rootBox 71400 102400 71600 684508 684607 5743 5904, .split 2 .leaf .leaf)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem batch34_checked : batch34.all entryCheck = true := by
  decide +kernel

private def batch35 : List (Box × VerificationTree) := [
  (rootBox 71600 102400 71800 684594 684693 5743 5904, .split 2 .leaf .leaf),
  (rootBox 71800 102400 72000 684679 684779 5743 5904, .split 2 .leaf .leaf),
  (rootBox 72000 102400 72200 684765 684865 5743 5904, .split 2 .leaf .leaf),
  (rootBox 72200 102400 72400 684851 684951 5744 5905, .split 2 .leaf .leaf),
  (rootBox 72400 102400 72600 684938 685038 5744 5905, .split 2 .leaf .leaf),
  (rootBox 72600 102400 72800 685025 685126 5744 5905, .split 2 .leaf .leaf),
  (rootBox 72800 102400 73000 685112 685213 5744 5905, .split 2 .leaf .leaf),
  (rootBox 73000 102400 73200 685199 685301 5744 5905, .split 2 .leaf .leaf)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem batch35_checked : batch35.all entryCheck = true := by
  decide +kernel

private def batch36 : List (Box × VerificationTree) := [
  (rootBox 73200 102400 73400 685287 685390 5745 5906, .split 2 .leaf .leaf),
  (rootBox 73400 102400 73600 685376 685479 5745 5906, .split 2 .leaf .leaf),
  (rootBox 73600 102400 73800 685465 685568 5745 5906, .split 2 .leaf .leaf),
  (rootBox 73800 102400 74000 685554 685657 5745 5906, .split 2 .leaf .leaf),
  (rootBox 74000 102400 74200 685643 685747 5746 5907, .split 2 .leaf .leaf),
  (rootBox 74200 102400 74400 685733 685838 5746 5907, .split 2 .leaf .leaf),
  (rootBox 74400 102400 74600 685824 685928 5746 5907, .split 2 .leaf .leaf),
  (rootBox 74600 102400 74800 685914 686019 5746 5907, .split 2 .leaf .leaf)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem batch36_checked : batch36.all entryCheck = true := by
  decide +kernel

private def batch37 : List (Box × VerificationTree) := [
  (rootBox 74800 102400 75000 686006 686111 5747 5908, .split 2 .leaf .leaf),
  (rootBox 75000 102400 75200 686097 686203 5747 5908, .split 2 .leaf .leaf),
  (rootBox 75200 102400 75400 686189 686295 5747 5908, .split 2 .leaf .leaf),
  (rootBox 75400 102400 75600 686281 686388 5747 5908, .split 2 .leaf .leaf),
  (rootBox 75600 102400 75800 686374 686481 5747 5908, .split 2 .leaf .leaf),
  (rootBox 75800 102400 76000 686467 686575 5748 5909, .split 2 .leaf .leaf),
  (rootBox 76000 102400 76200 686561 686669 5748 5909, .split 2 .leaf .leaf),
  (rootBox 76200 102400 76400 686655 686763 5748 5909, .split 2 .leaf .leaf)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem batch37_checked : batch37.all entryCheck = true := by
  decide +kernel

private def batch38 : List (Box × VerificationTree) := [
  (rootBox 76400 102400 76600 686749 686858 5748 5909, .split 2 .leaf .leaf),
  (rootBox 76600 102400 76800 686844 686953 5749 5910, .split 2 .leaf .leaf)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem batch38_checked : batch38.all entryCheck = true := by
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
  batch15 ++
  batch16 ++
  batch17 ++
  batch18 ++
  batch19 ++
  batch20 ++
  batch21 ++
  batch22 ++
  batch23 ++
  batch24 ++
  batch25 ++
  batch26 ++
  batch27 ++
  batch28 ++
  batch29 ++
  batch30 ++
  batch31 ++
  batch32 ++
  batch33 ++
  batch34 ++
  batch35 ++
  batch36 ++
  batch37 ++
  batch38

theorem entries_checked : entries.all entryCheck = true := by
  simp only [entries, List.all_append, Bool.and_true,
    batch0_checked, batch1_checked, batch2_checked, batch3_checked, batch4_checked,
    batch5_checked, batch6_checked, batch7_checked, batch8_checked, batch9_checked,
    batch10_checked, batch11_checked, batch12_checked, batch13_checked, batch14_checked,
    batch15_checked, batch16_checked, batch17_checked, batch18_checked, batch19_checked,
    batch20_checked, batch21_checked, batch22_checked, batch23_checked, batch24_checked,
    batch25_checked, batch26_checked, batch27_checked, batch28_checked, batch29_checked,
    batch30_checked, batch31_checked, batch32_checked, batch33_checked, batch34_checked,
    batch35_checked, batch36_checked, batch37_checked, batch38_checked]

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.CertificateLow
