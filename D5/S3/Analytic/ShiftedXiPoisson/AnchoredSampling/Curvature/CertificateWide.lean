/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/CertificateWide
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/CertificateWide
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/Certificate.allRoots_negative; premises=D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/CertificateWide.entries_checked
   digest: Every rational scale and ratio root in this range has a verified negative curvature profile certificate. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.CertificateCore

set_option autoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.CertificateWide

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.CertificateCore

private def batch0 : List (Box × VerificationTree) := [
  (rootBox 12672 12800 12673 703659 703668 5876 5907, .leaf),
  (rootBox 12673 12800 12674 703667 703676 5876 5907, .leaf),
  (rootBox 12674 12800 12675 703675 703684 5876 5907, .leaf),
  (rootBox 12675 12800 12676 703683 703692 5876 5907, .leaf),
  (rootBox 12676 12800 12677 703691 703700 5876 5907, .leaf),
  (rootBox 12677 12800 12678 703699 703708 5876 5907, .leaf),
  (rootBox 12678 12800 12679 703707 703716 5876 5907, .leaf),
  (rootBox 12679 12800 12680 703715 703724 5876 5907, .leaf)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem batch0_checked : batch0.all entryCheck = true := by
  decide +kernel

private def batch1 : List (Box × VerificationTree) := [
  (rootBox 12680 12800 12681 703723 703732 5877 5908, .leaf),
  (rootBox 12681 12800 12682 703731 703740 5877 5908, .leaf),
  (rootBox 12682 12800 12683 703739 703748 5877 5908, .leaf),
  (rootBox 12683 12800 12684 703747 703756 5877 5908, .leaf),
  (rootBox 12684 12800 12685 703755 703764 5877 5908, .leaf),
  (rootBox 12685 12800 12686 703763 703772 5877 5908, .leaf),
  (rootBox 12686 12800 12687 703771 703780 5877 5908, .leaf),
  (rootBox 12687 12800 12688 703779 703788 5877 5908, .leaf)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem batch1_checked : batch1.all entryCheck = true := by
  decide +kernel

private def batch2 : List (Box × VerificationTree) := [
  (rootBox 12688 12800 12689 703787 703796 5877 5908, .leaf),
  (rootBox 12689 12800 12690 703795 703804 5877 5908, .leaf),
  (rootBox 12690 12800 12691 703803 703812 5877 5908, .leaf),
  (rootBox 12691 12800 12692 703811 703820 5877 5908, .leaf),
  (rootBox 12692 12800 12693 703819 703828 5877 5908, .leaf),
  (rootBox 12693 12800 12694 703827 703836 5877 5908, .leaf),
  (rootBox 12694 12800 12695 703835 703844 5877 5908, .leaf),
  (rootBox 12695 12800 12696 703843 703852 5877 5908, .leaf)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem batch2_checked : batch2.all entryCheck = true := by
  decide +kernel

private def batch3 : List (Box × VerificationTree) := [
  (rootBox 12696 12800 12697 703851 703860 5877 5908, .leaf),
  (rootBox 12697 12800 12698 703859 703868 5877 5908, .leaf),
  (rootBox 12698 12800 12699 703867 703876 5877 5908, .leaf),
  (rootBox 12699 12800 12700 703875 703884 5877 5908, .leaf),
  (rootBox 12700 12800 12701 703883 703892 5877 5908, .leaf),
  (rootBox 12701 12800 12702 703891 703900 5877 5908, .leaf),
  (rootBox 12702 12800 12703 703899 703908 5877 5908, .leaf),
  (rootBox 12703 12800 12704 703907 703917 5878 5909, .leaf)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem batch3_checked : batch3.all entryCheck = true := by
  decide +kernel

private def batch4 : List (Box × VerificationTree) := [
  (rootBox 12704 12800 12705 703915 703925 5878 5909, .leaf),
  (rootBox 12705 12800 12706 703923 703933 5878 5909, .leaf),
  (rootBox 12706 12800 12707 703931 703941 5878 5909, .leaf),
  (rootBox 12707 12800 12708 703939 703949 5878 5909, .leaf),
  (rootBox 12708 12800 12709 703947 703957 5878 5909, .leaf),
  (rootBox 12709 12800 12710 703955 703965 5878 5909, .leaf),
  (rootBox 12710 12800 12711 703963 703973 5878 5909, .leaf),
  (rootBox 12711 12800 12712 703971 703981 5878 5909, .leaf)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem batch4_checked : batch4.all entryCheck = true := by
  decide +kernel

private def batch5 : List (Box × VerificationTree) := [
  (rootBox 12712 12800 12713 703979 703989 5878 5909, .leaf),
  (rootBox 12713 12800 12714 703988 703997 5878 5909, .leaf),
  (rootBox 12714 12800 12715 703996 704005 5878 5909, .leaf),
  (rootBox 12715 12800 12716 704004 704013 5878 5909, .leaf),
  (rootBox 12716 12800 12717 704012 704021 5878 5909, .leaf),
  (rootBox 12717 12800 12718 704020 704030 5878 5909, .leaf),
  (rootBox 12718 12800 12719 704028 704038 5878 5909, .leaf),
  (rootBox 12719 12800 12720 704036 704046 5878 5909, .leaf)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem batch5_checked : batch5.all entryCheck = true := by
  decide +kernel

private def batch6 : List (Box × VerificationTree) := [
  (rootBox 12720 12800 12721 704044 704054 5878 5909, .leaf),
  (rootBox 12721 12800 12722 704052 704062 5878 5909, .leaf),
  (rootBox 12722 12800 12723 704060 704070 5878 5909, .leaf),
  (rootBox 12723 12800 12724 704068 704078 5878 5909, .leaf),
  (rootBox 12724 12800 12725 704077 704086 5878 5909, .leaf),
  (rootBox 12725 12800 12726 704085 704094 5879 5910, .leaf),
  (rootBox 12726 12800 12727 704093 704102 5879 5910, .leaf),
  (rootBox 12727 12800 12728 704101 704111 5879 5910, .leaf)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem batch6_checked : batch6.all entryCheck = true := by
  decide +kernel

private def batch7 : List (Box × VerificationTree) := [
  (rootBox 12728 12800 12729 704109 704119 5879 5910, .leaf),
  (rootBox 12729 12800 12730 704117 704127 5879 5910, .leaf),
  (rootBox 12730 12800 12731 704125 704135 5879 5910, .leaf),
  (rootBox 12731 12800 12732 704133 704143 5879 5910, .leaf),
  (rootBox 12732 12800 12733 704141 704151 5879 5910, .leaf),
  (rootBox 12733 12800 12734 704150 704159 5879 5910, .leaf),
  (rootBox 12734 12800 12735 704158 704167 5879 5910, .leaf),
  (rootBox 12735 12800 12736 704166 704176 5879 5910, .leaf)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem batch7_checked : batch7.all entryCheck = true := by
  decide +kernel

private def batch8 : List (Box × VerificationTree) := [
  (rootBox 12736 12800 12737 704174 704184 5879 5910, .leaf),
  (rootBox 12737 12800 12738 704182 704192 5879 5910, .leaf),
  (rootBox 12738 12800 12739 704190 704200 5879 5910, .leaf),
  (rootBox 12739 12800 12740 704198 704208 5879 5910, .leaf),
  (rootBox 12740 12800 12741 704207 704216 5879 5910, .leaf),
  (rootBox 12741 12800 12742 704215 704224 5879 5910, .leaf),
  (rootBox 12742 12800 12743 704223 704233 5879 5910, .leaf),
  (rootBox 12743 12800 12744 704231 704241 5879 5910, .leaf)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem batch8_checked : batch8.all entryCheck = true := by
  decide +kernel

private def batch9 : List (Box × VerificationTree) := [
  (rootBox 12744 12800 12745 704239 704249 5879 5910, .leaf),
  (rootBox 12745 12800 12746 704247 704257 5879 5910, .leaf),
  (rootBox 12746 12800 12747 704256 704265 5879 5910, .leaf),
  (rootBox 12747 12800 12748 704264 704273 5879 5910, .leaf),
  (rootBox 12748 12800 12749 704272 704282 5880 5911, .leaf),
  (rootBox 12749 12800 12750 704280 704290 5880 5911, .leaf),
  (rootBox 12750 12800 12751 704288 704298 5880 5911, .leaf),
  (rootBox 12751 12800 12752 704296 704306 5880 5911, .leaf)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem batch9_checked : batch9.all entryCheck = true := by
  decide +kernel

private def batch10 : List (Box × VerificationTree) := [
  (rootBox 12752 12800 12753 704305 704314 5880 5911, .leaf),
  (rootBox 12753 12800 12754 704313 704322 5880 5911, .leaf),
  (rootBox 12754 12800 12755 704321 704331 5880 5911, .leaf),
  (rootBox 12755 12800 12756 704329 704339 5880 5911, .leaf),
  (rootBox 12756 12800 12757 704337 704347 5880 5911, .leaf),
  (rootBox 12757 12800 12758 704346 704355 5880 5911, .leaf),
  (rootBox 12758 12800 12759 704354 704363 5880 5911, .leaf),
  (rootBox 12759 12800 12760 704362 704372 5880 5911, .leaf)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem batch10_checked : batch10.all entryCheck = true := by
  decide +kernel

private def batch11 : List (Box × VerificationTree) := [
  (rootBox 12760 12800 12761 704370 704380 5880 5911, .leaf),
  (rootBox 12761 12800 12762 704378 704388 5880 5911, .leaf),
  (rootBox 12762 12800 12763 704387 704396 5880 5911, .leaf),
  (rootBox 12763 12800 12764 704395 704404 5880 5911, .leaf),
  (rootBox 12764 12800 12765 704403 704413 5880 5911, .leaf),
  (rootBox 12765 12800 12766 704411 704421 5880 5911, .leaf),
  (rootBox 12766 12800 12767 704419 704429 5880 5911, .leaf),
  (rootBox 12767 12800 12768 704428 704437 5880 5911, .leaf)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem batch11_checked : batch11.all entryCheck = true := by
  decide +kernel

private def batch12 : List (Box × VerificationTree) := [
  (rootBox 12768 12800 12769 704436 704446 5880 5911, .leaf),
  (rootBox 12769 12800 12770 704444 704454 5881 5912, .leaf),
  (rootBox 12770 12800 12771 704452 704462 5881 5912, .leaf),
  (rootBox 12771 12800 12772 704461 704470 5881 5912, .leaf),
  (rootBox 12772 12800 12773 704469 704479 5881 5912, .leaf),
  (rootBox 12773 12800 12774 704477 704487 5881 5912, .leaf),
  (rootBox 12774 12800 12775 704485 704495 5881 5912, .leaf),
  (rootBox 12775 12800 12776 704493 704503 5881 5912, .leaf)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem batch12_checked : batch12.all entryCheck = true := by
  decide +kernel

private def batch13 : List (Box × VerificationTree) := [
  (rootBox 12776 12800 12777 704502 704512 5881 5912, .leaf),
  (rootBox 12777 12800 12778 704510 704520 5881 5912, .leaf),
  (rootBox 12778 12800 12779 704518 704528 5881 5912, .leaf),
  (rootBox 12779 12800 12780 704527 704536 5881 5912, .leaf),
  (rootBox 12780 12800 12781 704535 704545 5881 5912, .leaf),
  (rootBox 12781 12800 12782 704543 704553 5881 5912, .leaf),
  (rootBox 12782 12800 12783 704551 704561 5881 5912, .leaf),
  (rootBox 12783 12800 12784 704560 704569 5881 5912, .leaf)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem batch13_checked : batch13.all entryCheck = true := by
  decide +kernel

private def batch14 : List (Box × VerificationTree) := [
  (rootBox 12784 12800 12785 704568 704578 5881 5912, .leaf),
  (rootBox 12785 12800 12786 704576 704586 5881 5912, .leaf),
  (rootBox 12786 12800 12787 704584 704594 5881 5912, .leaf),
  (rootBox 12787 12800 12788 704593 704602 5881 5912, .leaf),
  (rootBox 12788 12800 12789 704601 704611 5881 5912, .leaf),
  (rootBox 12789 12800 12790 704609 704619 5881 5912, .leaf),
  (rootBox 12790 12800 12791 704618 704627 5881 5912, .leaf),
  (rootBox 12791 12800 12792 704626 704636 5882 5913, .leaf)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem batch14_checked : batch14.all entryCheck = true := by
  decide +kernel

private def batch15 : List (Box × VerificationTree) := [
  (rootBox 12792 12800 12793 704634 704644 5882 5913, .leaf),
  (rootBox 12793 12800 12794 704642 704652 5882 5913, .leaf),
  (rootBox 12794 12800 12795 704651 704661 5882 5913, .leaf),
  (rootBox 12795 12800 12796 704659 704669 5882 5913, .leaf),
  (rootBox 12796 12800 12797 704667 704677 5882 5913, .leaf),
  (rootBox 12797 12800 12798 704676 704685 5882 5913, .leaf),
  (rootBox 12798 12800 12799 704684 704694 5882 5913, .leaf),
  (rootBox 12799 12800 12800 704692 704702 5882 5913, .leaf)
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

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.CertificateWide
