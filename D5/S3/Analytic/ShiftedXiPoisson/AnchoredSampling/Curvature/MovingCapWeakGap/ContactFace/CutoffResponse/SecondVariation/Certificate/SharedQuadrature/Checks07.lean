/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/SharedQuadrature/Checks07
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

theorem check896 : jetTableRefines 5 (table790.mul table115) table799 = true := by decide +kernel

theorem check897 : jetTableRefines 5 (table57.mul table792) table800 = true := by decide +kernel

theorem check898 : jetTableRefines 5 (table12.add table800) table800 = true := by decide +kernel

theorem check899 : jetTableRefines 5 (table21.mul table800) table800 = true := by decide +kernel

theorem check900 : jetTableRefines 5 (table800.mul table800) table801 = true := by decide +kernel

theorem check901 : jetTableRefines 5 (table12.add table801) table801 = true := by decide +kernel

theorem check902 : jetTableRefines 5 (table801.add table801) table802 = true := by decide +kernel

theorem check903 : jetTableRefines 5 (table790.mul table139) table803 = true := by decide +kernel

theorem check904 : jetTableRefines 5 (table144.mul table804) table805 = true := by decide +kernel

theorem check905 : jetTableRefines 5 (table21.mul table806) table806 = true := by decide +kernel

theorem check906 : jetTableRefines 5 (table790.mul table85) table807 = true := by decide +kernel

theorem check907 : jetTableRefines 5 (table787.sub table4) table808 = true := by decide +kernel

theorem check908 : jetTableRefines 5 (table25.mul table808) table809 = true := by decide +kernel

theorem check909 : jetTableRefines 5 (table25.mul table789) table810 = true := by decide +kernel

theorem check910 : replayReciprocal 5 table789 table811 = true := by decide +kernel

theorem check911 : jetTableRefines 5 (table186.mul table809) table812 = true := by decide +kernel

theorem check912 : jetTableRefines 5 (table182.sub table812) table813 = true := by decide +kernel

theorem check913 : jetTableRefines 5 (table1.mul table809) table814 = true := by decide +kernel

theorem check914 : jetTableRefines 5 (table21.mul table814) table814 = true := by decide +kernel

theorem check915 : jetTableRefines 5 (table814.mul table814) table815 = true := by decide +kernel

theorem check916 : jetTableRefines 5 (table191.mul table815) table816 = true := by decide +kernel

theorem check917 : jetTableRefines 5 (table813.sub table816) table817 = true := by decide +kernel

theorem check918 : jetTableRefines 5 (table21.mul table810) table810 = true := by decide +kernel

theorem check919 : jetTableRefines 5 (table810.mul table810) table818 = true := by decide +kernel

theorem check920 : jetTableRefines 5 (table818.mul table810) table819 = true := by decide +kernel

theorem check921 : jetTableRefines 5 (table191.mul table819) table820 = true := by decide +kernel

theorem check922 : jetTableRefines 5 (table197.mul table818) table821 = true := by decide +kernel

theorem check923 : jetTableRefines 5 (table820.sub table821) table822 = true := by decide +kernel

theorem check924 : jetTableRefines 5 (table200.mul table810) table823 = true := by decide +kernel

theorem check925 : jetTableRefines 5 (table822.add table823) table824 = true := by decide +kernel

theorem check926 : jetTableRefines 5 (table824.sub table203) table825 = true := by decide +kernel

theorem check927 : jetTableRefines 5 (table809.mul table817) table826 = true := by decide +kernel

theorem check928 : jetTableRefines 5 (table21.mul table785) table785 = true := by decide +kernel

theorem check929 : jetTableRefines 5 (table785.mul table785) table827 = true := by decide +kernel

theorem check930 : jetTableRefines 5 (table1.mul table827) table828 = true := by decide +kernel

theorem check931 : jetTableRefines 5 (table21.mul table789) table789 = true := by decide +kernel

theorem check932 : jetTableRefines 5 (table789.mul table789) table829 = true := by decide +kernel

theorem check933 : replayReciprocal 5 table829 table830 = true := by decide +kernel

theorem check934 : jetTableRefines 5 (table827.mul table785) table831 = true := by decide +kernel

theorem check935 : jetTableRefines 5 (table831.mul table785) table832 = true := by decide +kernel

theorem check936 : jetTableRefines 5 (table215.mul table832) table833 = true := by decide +kernel

theorem check937 : jetTableRefines 5 (table829.mul table789) table834 = true := by decide +kernel

theorem check938 : jetTableRefines 5 (table834.mul table789) table835 = true := by decide +kernel

theorem check939 : replayReciprocal 5 table835 table836 = true := by decide +kernel

theorem check940 : jetTableRefines 5 (table835.mul table789) table837 = true := by decide +kernel

theorem check941 : jetTableRefines 5 (table837.mul table789) table838 = true := by decide +kernel

theorem check942 : jetTableRefines 5 (table36.mul table838) table839 = true := by decide +kernel

theorem check943 : jetTableRefines 5 (table21.sub table810) table840 = true := by decide +kernel

theorem check944 : jetTableRefines 5 (table21.mul table840) table840 = true := by decide +kernel

theorem check945 : jetTableRefines 5 (table840.mul table840) table841 = true := by decide +kernel

theorem check946 : jetTableRefines 5 (table839.mul table841) table842 = true := by decide +kernel

theorem check947 : jetTableRefines 5 (table36.mul table831) table843 = true := by decide +kernel

theorem check948 : replayReciprocal 5 table843 table844 = true := by decide +kernel

theorem check949 : jetTableRefines 5 (table12.mul table819) table12 = true := by decide +kernel

theorem check950 : jetTableRefines 5 (table819.mul table810) table845 = true := by decide +kernel

theorem check951 : jetTableRefines 5 (table248.mul table845) table250 = true := by decide +kernel

theorem check952 : jetTableRefines 5 (table252.mul table819) table253 = true := by decide +kernel

theorem check953 : jetTableRefines 5 (table256.mul table818) table257 = true := by decide +kernel

theorem check954 : jetTableRefines 5 (table246.mul table810) table259 = true := by decide +kernel

theorem check955 : jetTableRefines 5 (table247.mul table845) table846 = true := by decide +kernel

theorem check956 : jetTableRefines 5 (table282.mul table818) table847 = true := by decide +kernel

theorem check957 : jetTableRefines 5 (table285.mul table810) table848 = true := by decide +kernel

theorem check958 : jetTableRefines 5 (table248.mul table818) table289 = true := by decide +kernel

theorem check959 : jetTableRefines 5 (table290.mul table810) table291 = true := by decide +kernel

theorem check960 : jetTableRefines 5 (table247.mul table818) table849 = true := by decide +kernel

theorem check961 : jetTableRefines 5 (table304.mul table810) table850 = true := by decide +kernel

theorem check962 : jetTableRefines 5 (table841.mul table840) table851 = true := by decide +kernel

theorem check963 : jetTableRefines 5 (table837.mul table851) table852 = true := by decide +kernel

theorem check964 : replayReciprocal 5 table831 table853 = true := by decide +kernel

theorem check965 : jetTableRefines 5 (table849.sub table850) table854 = true := by decide +kernel

theorem check966 : jetTableRefines 5 (table854.add table203) table855 = true := by decide +kernel

theorem check967 : jetTableRefines 5 (table337.mul table818) table856 = true := by decide +kernel

theorem check968 : jetTableRefines 5 (table282.mul table810) table857 = true := by decide +kernel

theorem check969 : jetTableRefines 5 (table856.sub table857) table858 = true := by decide +kernel

theorem check970 : jetTableRefines 5 (table858.add table180) table859 = true := by decide +kernel

theorem check971 : jetTableRefines 5 (table45.mul table810) table860 = true := by decide +kernel

theorem check972 : jetTableRefines 5 (table849.sub table860) table861 = true := by decide +kernel

theorem check973 : jetTableRefines 5 (table247.mul table855) table862 = true := by decide +kernel

theorem check974 : jetTableRefines 5 (table861.sub table862) table863 = true := by decide +kernel

theorem check975 : jetTableRefines 5 (table325.mul table855) table864 = true := by decide +kernel

theorem check976 : jetTableRefines 5 (table864.mul table246) table349 = true := by decide +kernel

theorem check977 : jetTableRefines 5 (table855.mul table12) table12 = true := by decide +kernel

theorem check978 : jetTableRefines 5 (table838.mul table789) table865 = true := by decide +kernel

theorem check979 : jetTableRefines 5 (table36.mul table865) table866 = true := by decide +kernel

theorem check980 : jetTableRefines 5 (table866.mul table840) table867 = true := by decide +kernel

theorem check981 : jetTableRefines 5 (table21.mul table808) table808 = true := by decide +kernel

theorem check982 : jetTableRefines 5 (table808.mul table808) table868 = true := by decide +kernel

theorem check983 : jetTableRefines 5 (table810.sub table24) table869 = true := by decide +kernel

theorem check984 : jetTableRefines 5 (table366.mul table869) table870 = true := by decide +kernel

theorem check985 : jetTableRefines 5 (table393.mul table869) table871 = true := by decide +kernel

theorem check986 : jetTableRefines 5 (table389.add table871) table872 = true := by decide +kernel

theorem check987 : jetTableRefines 5 (table21.mul table869) table869 = true := by decide +kernel

theorem check988 : jetTableRefines 5 (table869.mul table869) table873 = true := by decide +kernel

theorem check989 : jetTableRefines 5 (table397.mul table873) table874 = true := by decide +kernel

theorem check990 : jetTableRefines 5 (table875.add table777) table876 = true := by decide +kernel

theorem check991 : jetTableRefines 5 (table877.add table781) table878 = true := by decide +kernel

theorem check992 : jetTableRefines 5 (table427.mul table876) table879 = true := by decide +kernel

theorem check993 : jetTableRefines 5 (table6.add table879) table880 = true := by decide +kernel

theorem check994 : jetTableRefines 5 (table427.mul table878) table881 = true := by decide +kernel

theorem check995 : jetTableRefines 5 (table8.add table881) table882 = true := by decide +kernel

theorem check996 : jetTableRefines 5 (table1.mul table882) table883 = true := by decide +kernel

theorem check997 : jetTableRefines 5 (table21.sub table883) table884 = true := by decide +kernel

theorem check998 : jetTableRefines 5 (table1.mul table880) table885 = true := by decide +kernel

theorem check999 : replayReciprocal 5 table886 table887 = true := by decide +kernel

theorem check1000 : jetTableRefines 5 (table62.mul table887) table888 = true := by decide +kernel

theorem check1001 : jetTableRefines 5 (table21.mul table888) table888 = true := by decide +kernel

theorem check1002 : jetTableRefines 5 (table888.mul table888) table438 = true := by decide +kernel

theorem check1003 : jetTableRefines 5 (table21.mul table885) table885 = true := by decide +kernel

theorem check1004 : jetTableRefines 5 (table885.mul table885) table889 = true := by decide +kernel

theorem check1005 : jetTableRefines 5 (table889.mul table85) table890 = true := by decide +kernel

theorem check1006 : jetTableRefines 5 (table885.mul table30) table891 = true := by decide +kernel

theorem check1007 : jetTableRefines 5 (table98.mul table887) table892 = true := by decide +kernel

theorem check1008 : jetTableRefines 5 (table21.mul table892) table892 = true := by decide +kernel

theorem check1009 : jetTableRefines 5 (table892.mul table892) table893 = true := by decide +kernel

theorem check1010 : jetTableRefines 5 (table885.mul table115) table894 = true := by decide +kernel

theorem check1011 : jetTableRefines 5 (table57.mul table887) table895 = true := by decide +kernel

theorem check1012 : jetTableRefines 5 (table12.add table895) table895 = true := by decide +kernel

theorem check1013 : jetTableRefines 5 (table21.mul table895) table895 = true := by decide +kernel

theorem check1014 : jetTableRefines 5 (table895.mul table895) table896 = true := by decide +kernel

theorem check1015 : jetTableRefines 5 (table12.add table896) table896 = true := by decide +kernel

theorem check1016 : jetTableRefines 5 (table896.add table896) table897 = true := by decide +kernel

theorem check1017 : jetTableRefines 5 (table885.mul table139) table898 = true := by decide +kernel

theorem check1018 : jetTableRefines 5 (table144.mul table899) table900 = true := by decide +kernel

theorem check1019 : jetTableRefines 5 (table21.mul table901) table901 = true := by decide +kernel

theorem check1020 : jetTableRefines 5 (table885.mul table85) table902 = true := by decide +kernel

theorem check1021 : jetTableRefines 5 (table882.sub table4) table903 = true := by decide +kernel

theorem check1022 : jetTableRefines 5 (table25.mul table903) table904 = true := by decide +kernel

theorem check1023 : jetTableRefines 5 (table25.mul table884) table905 = true := by decide +kernel

end NymanTaylor.SharedQuadrature
