/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/SharedQuadrature/Checks06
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

theorem check768 : jetTableRefines 5 (table682.mul table682) table683 = true := by decide +kernel

theorem check769 : jetTableRefines 5 (table12.add table683) table683 = true := by decide +kernel

theorem check770 : jetTableRefines 5 (table683.add table683) table684 = true := by decide +kernel

theorem check771 : jetTableRefines 5 (table144.mul table685) table686 = true := by decide +kernel

theorem check772 : jetTableRefines 5 (table21.mul table687) table687 = true := by decide +kernel

theorem check773 : jetTableRefines 5 (table675.sub table4) table688 = true := by decide +kernel

theorem check774 : jetTableRefines 5 (table25.mul table688) table689 = true := by decide +kernel

theorem check775 : jetTableRefines 5 (table25.mul table677) table690 = true := by decide +kernel

theorem check776 : replayReciprocal 5 table677 table691 = true := by decide +kernel

theorem check777 : jetTableRefines 5 (table186.mul table689) table692 = true := by decide +kernel

theorem check778 : jetTableRefines 5 (table182.sub table692) table693 = true := by decide +kernel

theorem check779 : jetTableRefines 5 (table1.mul table689) table694 = true := by decide +kernel

theorem check780 : jetTableRefines 5 (table21.mul table694) table694 = true := by decide +kernel

theorem check781 : jetTableRefines 5 (table694.mul table694) table695 = true := by decide +kernel

theorem check782 : jetTableRefines 5 (table191.mul table695) table696 = true := by decide +kernel

theorem check783 : jetTableRefines 5 (table693.sub table696) table697 = true := by decide +kernel

theorem check784 : jetTableRefines 5 (table21.mul table690) table690 = true := by decide +kernel

theorem check785 : jetTableRefines 5 (table690.mul table690) table698 = true := by decide +kernel

theorem check786 : jetTableRefines 5 (table698.mul table690) table699 = true := by decide +kernel

theorem check787 : jetTableRefines 5 (table191.mul table699) table700 = true := by decide +kernel

theorem check788 : jetTableRefines 5 (table197.mul table698) table701 = true := by decide +kernel

theorem check789 : jetTableRefines 5 (table700.sub table701) table702 = true := by decide +kernel

theorem check790 : jetTableRefines 5 (table200.mul table690) table703 = true := by decide +kernel

theorem check791 : jetTableRefines 5 (table702.add table703) table704 = true := by decide +kernel

theorem check792 : jetTableRefines 5 (table704.sub table203) table705 = true := by decide +kernel

theorem check793 : jetTableRefines 5 (table689.mul table697) table706 = true := by decide +kernel

theorem check794 : jetTableRefines 5 (table21.mul table677) table677 = true := by decide +kernel

theorem check795 : jetTableRefines 5 (table677.mul table677) table707 = true := by decide +kernel

theorem check796 : replayReciprocal 5 table707 table708 = true := by decide +kernel

theorem check797 : jetTableRefines 5 (table707.mul table677) table709 = true := by decide +kernel

theorem check798 : jetTableRefines 5 (table709.mul table677) table710 = true := by decide +kernel

theorem check799 : replayReciprocal 5 table710 table711 = true := by decide +kernel

theorem check800 : jetTableRefines 5 (table710.mul table677) table712 = true := by decide +kernel

theorem check801 : jetTableRefines 5 (table712.mul table677) table713 = true := by decide +kernel

theorem check802 : jetTableRefines 5 (table36.mul table713) table714 = true := by decide +kernel

theorem check803 : jetTableRefines 5 (table21.sub table690) table715 = true := by decide +kernel

theorem check804 : jetTableRefines 5 (table21.mul table715) table715 = true := by decide +kernel

theorem check805 : jetTableRefines 5 (table715.mul table715) table716 = true := by decide +kernel

theorem check806 : jetTableRefines 5 (table714.mul table716) table717 = true := by decide +kernel

theorem check807 : jetTableRefines 5 (table12.mul table699) table12 = true := by decide +kernel

theorem check808 : jetTableRefines 5 (table699.mul table690) table718 = true := by decide +kernel

theorem check809 : jetTableRefines 5 (table248.mul table718) table250 = true := by decide +kernel

theorem check810 : jetTableRefines 5 (table252.mul table699) table253 = true := by decide +kernel

theorem check811 : jetTableRefines 5 (table256.mul table698) table257 = true := by decide +kernel

theorem check812 : jetTableRefines 5 (table246.mul table690) table259 = true := by decide +kernel

theorem check813 : jetTableRefines 5 (table247.mul table718) table719 = true := by decide +kernel

theorem check814 : jetTableRefines 5 (table282.mul table698) table720 = true := by decide +kernel

theorem check815 : jetTableRefines 5 (table285.mul table690) table721 = true := by decide +kernel

theorem check816 : jetTableRefines 5 (table248.mul table698) table289 = true := by decide +kernel

theorem check817 : jetTableRefines 5 (table290.mul table690) table291 = true := by decide +kernel

theorem check818 : jetTableRefines 5 (table247.mul table698) table722 = true := by decide +kernel

theorem check819 : jetTableRefines 5 (table304.mul table690) table723 = true := by decide +kernel

theorem check820 : jetTableRefines 5 (table716.mul table715) table724 = true := by decide +kernel

theorem check821 : jetTableRefines 5 (table712.mul table724) table725 = true := by decide +kernel

theorem check822 : jetTableRefines 5 (table726.mul table10) table727 = true := by decide +kernel

theorem check823 : jetTableRefines 5 (table727.add table12) table727 = true := by decide +kernel

theorem check824 : jetTableRefines 5 (table728.add table727) table729 = true := by decide +kernel

theorem check825 : jetTableRefines 5 (table427.mul table729) table730 = true := by decide +kernel

theorem check826 : jetTableRefines 5 (table6.add table730) table731 = true := by decide +kernel

theorem check827 : jetTableRefines 5 (table1.mul table731) table732 = true := by decide +kernel

theorem check828 : jetTableRefines 5 (table21.mul table732) table732 = true := by decide +kernel

theorem check829 : jetTableRefines 5 (table732.mul table732) table733 = true := by decide +kernel

theorem check830 : jetTableRefines 5 (table733.mul table85) table734 = true := by decide +kernel

theorem check831 : jetTableRefines 5 (table732.mul table30) table735 = true := by decide +kernel

theorem check832 : jetTableRefines 5 (table732.mul table115) table444 = true := by decide +kernel

theorem check833 : jetTableRefines 5 (table732.mul table139) table736 = true := by decide +kernel

theorem check834 : jetTableRefines 5 (table144.mul table737) table738 = true := by decide +kernel

theorem check835 : jetTableRefines 5 (table21.mul table739) table739 = true := by decide +kernel

theorem check836 : jetTableRefines 5 (table732.mul table85) table740 = true := by decide +kernel

theorem check837 : jetTableRefines 5 (table21.mul table731) table731 = true := by decide +kernel

theorem check838 : jetTableRefines 5 (table731.mul table731) table741 = true := by decide +kernel

theorem check839 : jetTableRefines 5 (table1.mul table741) table742 = true := by decide +kernel

theorem check840 : jetTableRefines 5 (table741.mul table731) table743 = true := by decide +kernel

theorem check841 : jetTableRefines 5 (table743.mul table731) table744 = true := by decide +kernel

theorem check842 : jetTableRefines 5 (table215.mul table744) table745 = true := by decide +kernel

theorem check843 : jetTableRefines 5 (table36.mul table743) table746 = true := by decide +kernel

theorem check844 : replayReciprocal 5 table746 table747 = true := by decide +kernel

theorem check845 : replayReciprocal 5 table743 table748 = true := by decide +kernel

theorem check846 : jetTableRefines 5 (table749.add table727) table750 = true := by decide +kernel

theorem check847 : jetTableRefines 5 (table427.mul table750) table751 = true := by decide +kernel

theorem check848 : jetTableRefines 5 (table6.add table751) table752 = true := by decide +kernel

theorem check849 : jetTableRefines 5 (table1.mul table752) table753 = true := by decide +kernel

theorem check850 : jetTableRefines 5 (table21.mul table753) table753 = true := by decide +kernel

theorem check851 : jetTableRefines 5 (table753.mul table753) table754 = true := by decide +kernel

theorem check852 : jetTableRefines 5 (table754.mul table85) table755 = true := by decide +kernel

theorem check853 : jetTableRefines 5 (table753.mul table30) table756 = true := by decide +kernel

theorem check854 : jetTableRefines 5 (table753.mul table115) table539 = true := by decide +kernel

theorem check855 : jetTableRefines 5 (table753.mul table139) table757 = true := by decide +kernel

theorem check856 : jetTableRefines 5 (table144.mul table758) table759 = true := by decide +kernel

theorem check857 : jetTableRefines 5 (table21.mul table760) table760 = true := by decide +kernel

theorem check858 : jetTableRefines 5 (table753.mul table85) table761 = true := by decide +kernel

theorem check859 : jetTableRefines 5 (table21.mul table752) table752 = true := by decide +kernel

theorem check860 : jetTableRefines 5 (table752.mul table752) table762 = true := by decide +kernel

theorem check861 : jetTableRefines 5 (table1.mul table762) table763 = true := by decide +kernel

theorem check862 : jetTableRefines 5 (table762.mul table752) table764 = true := by decide +kernel

theorem check863 : jetTableRefines 5 (table764.mul table752) table765 = true := by decide +kernel

theorem check864 : jetTableRefines 5 (table215.mul table765) table766 = true := by decide +kernel

theorem check865 : jetTableRefines 5 (table36.mul table764) table767 = true := by decide +kernel

theorem check866 : replayReciprocal 5 table767 table768 = true := by decide +kernel

theorem check867 : replayReciprocal 5 table764 table769 = true := by decide +kernel

theorem check868 : jetTableRefines 5 (table144.mul table770) table771 = true := by decide +kernel

theorem check869 : jetTableRefines 5 (table21.mul table772) table772 = true := by decide +kernel

theorem check870 : jetTableRefines 5 (table144.mul table773) table774 = true := by decide +kernel

theorem check871 : jetTableRefines 5 (table21.mul table775) table775 = true := by decide +kernel

theorem check872 : jetTableRefines 5 (table776.mul table10) table777 = true := by decide +kernel

theorem check873 : jetTableRefines 5 (table777.add table12) table777 = true := by decide +kernel

theorem check874 : jetTableRefines 5 (table778.add table777) table779 = true := by decide +kernel

theorem check875 : jetTableRefines 5 (table780.mul table10) table781 = true := by decide +kernel

theorem check876 : jetTableRefines 5 (table781.add table12) table781 = true := by decide +kernel

theorem check877 : jetTableRefines 5 (table782.add table781) table783 = true := by decide +kernel

theorem check878 : jetTableRefines 5 (table427.mul table779) table784 = true := by decide +kernel

theorem check879 : jetTableRefines 5 (table6.add table784) table785 = true := by decide +kernel

theorem check880 : jetTableRefines 5 (table427.mul table783) table786 = true := by decide +kernel

theorem check881 : jetTableRefines 5 (table8.add table786) table787 = true := by decide +kernel

theorem check882 : jetTableRefines 5 (table1.mul table787) table788 = true := by decide +kernel

theorem check883 : jetTableRefines 5 (table21.sub table788) table789 = true := by decide +kernel

theorem check884 : jetTableRefines 5 (table1.mul table785) table790 = true := by decide +kernel

theorem check885 : replayReciprocal 5 table791 table792 = true := by decide +kernel

theorem check886 : jetTableRefines 5 (table62.mul table792) table793 = true := by decide +kernel

theorem check887 : jetTableRefines 5 (table21.mul table793) table793 = true := by decide +kernel

theorem check888 : jetTableRefines 5 (table793.mul table793) table438 = true := by decide +kernel

theorem check889 : jetTableRefines 5 (table21.mul table790) table790 = true := by decide +kernel

theorem check890 : jetTableRefines 5 (table790.mul table790) table794 = true := by decide +kernel

theorem check891 : jetTableRefines 5 (table794.mul table85) table795 = true := by decide +kernel

theorem check892 : jetTableRefines 5 (table790.mul table30) table796 = true := by decide +kernel

theorem check893 : jetTableRefines 5 (table98.mul table792) table797 = true := by decide +kernel

theorem check894 : jetTableRefines 5 (table21.mul table797) table797 = true := by decide +kernel

theorem check895 : jetTableRefines 5 (table797.mul table797) table798 = true := by decide +kernel

end NymanTaylor.SharedQuadrature
