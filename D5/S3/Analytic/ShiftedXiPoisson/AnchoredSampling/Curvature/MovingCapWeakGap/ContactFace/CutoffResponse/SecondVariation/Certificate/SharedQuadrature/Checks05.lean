/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/SharedQuadrature/Checks05
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/CancellationRayCertified.cancellation_ray_certified; instance=D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/PolarVerifiedInterval.cancelling_coefficient_interval
   digest: Kernel checks of repeated coefficient bounds in polar quadrature. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.SharedQuadrature.Tables

open NymanTaylor

namespace NymanTaylor.SharedQuadrature

set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

theorem check640 : jetTableRefines 5 (table36.mul table571) table583 = true := by decide +kernel

theorem check641 : replayReciprocal 5 table583 table584 = true := by decide +kernel

theorem check642 : jetTableRefines 5 (table12.mul table559) table12 = true := by decide +kernel

theorem check643 : jetTableRefines 5 (table559.mul table550) table585 = true := by decide +kernel

theorem check644 : jetTableRefines 5 (table248.mul table585) table250 = true := by decide +kernel

theorem check645 : jetTableRefines 5 (table252.mul table559) table253 = true := by decide +kernel

theorem check646 : jetTableRefines 5 (table256.mul table558) table257 = true := by decide +kernel

theorem check647 : jetTableRefines 5 (table246.mul table550) table259 = true := by decide +kernel

theorem check648 : jetTableRefines 5 (table247.mul table585) table586 = true := by decide +kernel

theorem check649 : jetTableRefines 5 (table282.mul table558) table587 = true := by decide +kernel

theorem check650 : jetTableRefines 5 (table285.mul table550) table588 = true := by decide +kernel

theorem check651 : jetTableRefines 5 (table248.mul table558) table289 = true := by decide +kernel

theorem check652 : jetTableRefines 5 (table290.mul table550) table291 = true := by decide +kernel

theorem check653 : jetTableRefines 5 (table247.mul table558) table589 = true := by decide +kernel

theorem check654 : jetTableRefines 5 (table304.mul table550) table590 = true := by decide +kernel

theorem check655 : jetTableRefines 5 (table581.mul table580) table591 = true := by decide +kernel

theorem check656 : jetTableRefines 5 (table577.mul table591) table592 = true := by decide +kernel

theorem check657 : replayReciprocal 5 table571 table593 = true := by decide +kernel

theorem check658 : jetTableRefines 5 (table214.mul table425) table594 = true := by decide +kernel

theorem check659 : jetTableRefines 5 (table21.mul table594) table594 = true := by decide +kernel

theorem check660 : jetTableRefines 5 (table594.mul table594) table324 = true := by decide +kernel

theorem check661 : jetTableRefines 5 (table595.mul table10) table596 = true := by decide +kernel

theorem check662 : jetTableRefines 5 (table596.add table12) table596 = true := by decide +kernel

theorem check663 : jetTableRefines 5 (table597.add table596) table598 = true := by decide +kernel

theorem check664 : jetTableRefines 5 (table427.mul table598) table599 = true := by decide +kernel

theorem check665 : jetTableRefines 5 (table8.add table599) table600 = true := by decide +kernel

theorem check666 : jetTableRefines 5 (table1.mul table600) table601 = true := by decide +kernel

theorem check667 : jetTableRefines 5 (table21.sub table601) table602 = true := by decide +kernel

theorem check668 : replayReciprocal 5 table603 table604 = true := by decide +kernel

theorem check669 : jetTableRefines 5 (table62.mul table604) table437 = true := by decide +kernel

theorem check670 : jetTableRefines 5 (table98.mul table604) table605 = true := by decide +kernel

theorem check671 : jetTableRefines 5 (table21.mul table605) table605 = true := by decide +kernel

theorem check672 : jetTableRefines 5 (table605.mul table605) table606 = true := by decide +kernel

theorem check673 : jetTableRefines 5 (table57.mul table604) table607 = true := by decide +kernel

theorem check674 : jetTableRefines 5 (table12.add table607) table607 = true := by decide +kernel

theorem check675 : jetTableRefines 5 (table21.mul table607) table607 = true := by decide +kernel

theorem check676 : jetTableRefines 5 (table607.mul table607) table608 = true := by decide +kernel

theorem check677 : jetTableRefines 5 (table12.add table608) table608 = true := by decide +kernel

theorem check678 : jetTableRefines 5 (table608.add table608) table609 = true := by decide +kernel

theorem check679 : jetTableRefines 5 (table144.mul table610) table611 = true := by decide +kernel

theorem check680 : jetTableRefines 5 (table21.mul table612) table612 = true := by decide +kernel

theorem check681 : jetTableRefines 5 (table600.sub table4) table613 = true := by decide +kernel

theorem check682 : jetTableRefines 5 (table25.mul table613) table614 = true := by decide +kernel

theorem check683 : jetTableRefines 5 (table25.mul table602) table615 = true := by decide +kernel

theorem check684 : replayReciprocal 5 table602 table616 = true := by decide +kernel

theorem check685 : jetTableRefines 5 (table186.mul table614) table617 = true := by decide +kernel

theorem check686 : jetTableRefines 5 (table182.sub table617) table618 = true := by decide +kernel

theorem check687 : jetTableRefines 5 (table1.mul table614) table619 = true := by decide +kernel

theorem check688 : jetTableRefines 5 (table21.mul table619) table619 = true := by decide +kernel

theorem check689 : jetTableRefines 5 (table619.mul table619) table620 = true := by decide +kernel

theorem check690 : jetTableRefines 5 (table191.mul table620) table621 = true := by decide +kernel

theorem check691 : jetTableRefines 5 (table618.sub table621) table622 = true := by decide +kernel

theorem check692 : jetTableRefines 5 (table21.mul table615) table615 = true := by decide +kernel

theorem check693 : jetTableRefines 5 (table615.mul table615) table623 = true := by decide +kernel

theorem check694 : jetTableRefines 5 (table623.mul table615) table624 = true := by decide +kernel

theorem check695 : jetTableRefines 5 (table191.mul table624) table625 = true := by decide +kernel

theorem check696 : jetTableRefines 5 (table197.mul table623) table626 = true := by decide +kernel

theorem check697 : jetTableRefines 5 (table625.sub table626) table627 = true := by decide +kernel

theorem check698 : jetTableRefines 5 (table200.mul table615) table628 = true := by decide +kernel

theorem check699 : jetTableRefines 5 (table627.add table628) table629 = true := by decide +kernel

theorem check700 : jetTableRefines 5 (table629.sub table203) table630 = true := by decide +kernel

theorem check701 : jetTableRefines 5 (table614.mul table622) table631 = true := by decide +kernel

theorem check702 : jetTableRefines 5 (table21.mul table602) table602 = true := by decide +kernel

theorem check703 : jetTableRefines 5 (table602.mul table602) table632 = true := by decide +kernel

theorem check704 : replayReciprocal 5 table632 table633 = true := by decide +kernel

theorem check705 : jetTableRefines 5 (table632.mul table602) table634 = true := by decide +kernel

theorem check706 : jetTableRefines 5 (table634.mul table602) table635 = true := by decide +kernel

theorem check707 : replayReciprocal 5 table635 table636 = true := by decide +kernel

theorem check708 : jetTableRefines 5 (table635.mul table602) table637 = true := by decide +kernel

theorem check709 : jetTableRefines 5 (table637.mul table602) table638 = true := by decide +kernel

theorem check710 : jetTableRefines 5 (table36.mul table638) table639 = true := by decide +kernel

theorem check711 : jetTableRefines 5 (table21.sub table615) table640 = true := by decide +kernel

theorem check712 : jetTableRefines 5 (table21.mul table640) table640 = true := by decide +kernel

theorem check713 : jetTableRefines 5 (table640.mul table640) table641 = true := by decide +kernel

theorem check714 : jetTableRefines 5 (table639.mul table641) table642 = true := by decide +kernel

theorem check715 : jetTableRefines 5 (table12.mul table624) table12 = true := by decide +kernel

theorem check716 : jetTableRefines 5 (table624.mul table615) table643 = true := by decide +kernel

theorem check717 : jetTableRefines 5 (table248.mul table643) table250 = true := by decide +kernel

theorem check718 : jetTableRefines 5 (table252.mul table624) table253 = true := by decide +kernel

theorem check719 : jetTableRefines 5 (table256.mul table623) table257 = true := by decide +kernel

theorem check720 : jetTableRefines 5 (table246.mul table615) table259 = true := by decide +kernel

theorem check721 : jetTableRefines 5 (table247.mul table643) table644 = true := by decide +kernel

theorem check722 : jetTableRefines 5 (table282.mul table623) table645 = true := by decide +kernel

theorem check723 : jetTableRefines 5 (table285.mul table615) table646 = true := by decide +kernel

theorem check724 : jetTableRefines 5 (table248.mul table623) table289 = true := by decide +kernel

theorem check725 : jetTableRefines 5 (table290.mul table615) table291 = true := by decide +kernel

theorem check726 : jetTableRefines 5 (table247.mul table623) table647 = true := by decide +kernel

theorem check727 : jetTableRefines 5 (table304.mul table615) table648 = true := by decide +kernel

theorem check728 : jetTableRefines 5 (table641.mul table640) table649 = true := by decide +kernel

theorem check729 : jetTableRefines 5 (table637.mul table649) table650 = true := by decide +kernel

theorem check730 : jetTableRefines 5 (table647.sub table648) table651 = true := by decide +kernel

theorem check731 : jetTableRefines 5 (table651.add table203) table652 = true := by decide +kernel

theorem check732 : jetTableRefines 5 (table337.mul table623) table653 = true := by decide +kernel

theorem check733 : jetTableRefines 5 (table282.mul table615) table654 = true := by decide +kernel

theorem check734 : jetTableRefines 5 (table653.sub table654) table655 = true := by decide +kernel

theorem check735 : jetTableRefines 5 (table655.add table180) table656 = true := by decide +kernel

theorem check736 : jetTableRefines 5 (table45.mul table615) table657 = true := by decide +kernel

theorem check737 : jetTableRefines 5 (table647.sub table657) table658 = true := by decide +kernel

theorem check738 : jetTableRefines 5 (table247.mul table652) table659 = true := by decide +kernel

theorem check739 : jetTableRefines 5 (table658.sub table659) table660 = true := by decide +kernel

theorem check740 : jetTableRefines 5 (table325.mul table652) table661 = true := by decide +kernel

theorem check741 : jetTableRefines 5 (table661.mul table246) table349 = true := by decide +kernel

theorem check742 : jetTableRefines 5 (table652.mul table12) table12 = true := by decide +kernel

theorem check743 : jetTableRefines 5 (table638.mul table602) table662 = true := by decide +kernel

theorem check744 : jetTableRefines 5 (table36.mul table662) table663 = true := by decide +kernel

theorem check745 : jetTableRefines 5 (table663.mul table640) table664 = true := by decide +kernel

theorem check746 : jetTableRefines 5 (table21.mul table613) table613 = true := by decide +kernel

theorem check747 : jetTableRefines 5 (table613.mul table613) table665 = true := by decide +kernel

theorem check748 : jetTableRefines 5 (table615.sub table24) table666 = true := by decide +kernel

theorem check749 : jetTableRefines 5 (table366.mul table666) table667 = true := by decide +kernel

theorem check750 : jetTableRefines 5 (table393.mul table666) table668 = true := by decide +kernel

theorem check751 : jetTableRefines 5 (table389.add table668) table669 = true := by decide +kernel

theorem check752 : jetTableRefines 5 (table21.mul table666) table666 = true := by decide +kernel

theorem check753 : jetTableRefines 5 (table666.mul table666) table670 = true := by decide +kernel

theorem check754 : jetTableRefines 5 (table397.mul table670) table671 = true := by decide +kernel

theorem check755 : jetTableRefines 5 (table672.add table596) table673 = true := by decide +kernel

theorem check756 : jetTableRefines 5 (table427.mul table673) table674 = true := by decide +kernel

theorem check757 : jetTableRefines 5 (table8.add table674) table675 = true := by decide +kernel

theorem check758 : jetTableRefines 5 (table1.mul table675) table676 = true := by decide +kernel

theorem check759 : jetTableRefines 5 (table21.sub table676) table677 = true := by decide +kernel

theorem check760 : replayReciprocal 5 table678 table679 = true := by decide +kernel

theorem check761 : jetTableRefines 5 (table62.mul table679) table533 = true := by decide +kernel

theorem check762 : jetTableRefines 5 (table98.mul table679) table680 = true := by decide +kernel

theorem check763 : jetTableRefines 5 (table21.mul table680) table680 = true := by decide +kernel

theorem check764 : jetTableRefines 5 (table680.mul table680) table681 = true := by decide +kernel

theorem check765 : jetTableRefines 5 (table57.mul table679) table682 = true := by decide +kernel

theorem check766 : jetTableRefines 5 (table12.add table682) table682 = true := by decide +kernel

theorem check767 : jetTableRefines 5 (table21.mul table682) table682 = true := by decide +kernel

end NymanTaylor.SharedQuadrature
