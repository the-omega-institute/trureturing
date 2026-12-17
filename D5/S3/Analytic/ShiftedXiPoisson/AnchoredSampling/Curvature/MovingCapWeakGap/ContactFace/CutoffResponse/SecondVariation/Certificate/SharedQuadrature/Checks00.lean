/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/SharedQuadrature/Checks00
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

theorem check0 : jetTableRefines 5 (table0.mul table1) table2 = true := by decide +kernel

theorem check1 : jetTableRefines 5 (table3.add table2) table4 = true := by decide +kernel

theorem check2 : jetTableRefines 5 (table3.add table5) table6 = true := by decide +kernel

theorem check3 : jetTableRefines 5 (table3.add table7) table8 = true := by decide +kernel

theorem check4 : jetTableRefines 5 (table9.mul table10) table11 = true := by decide +kernel

theorem check5 : jetTableRefines 5 (table12.mul table13) table12 = true := by decide +kernel

theorem check6 : jetTableRefines 5 (table11.add table12) table11 = true := by decide +kernel

theorem check7 : jetTableRefines 5 (table14.add table11) table15 = true := by decide +kernel

theorem check8 : jetTableRefines 5 (table16.mul table10) table17 = true := by decide +kernel

theorem check9 : jetTableRefines 5 (table17.add table12) table17 = true := by decide +kernel

theorem check10 : jetTableRefines 5 (table18.add table17) table19 = true := by decide +kernel

theorem check11 : jetTableRefines 5 (table1.mul table4) table20 = true := by decide +kernel

theorem check12 : jetTableRefines 5 (table21.sub table20) table22 = true := by decide +kernel

theorem check13 : replayReciprocal 5 table22 table23 = true := by decide +kernel

theorem check14 : jetTableRefines 5 (table24.mul table23) table25 = true := by decide +kernel

theorem check15 : jetTableRefines 5 (table1.mul table8) table26 = true := by decide +kernel

theorem check16 : jetTableRefines 5 (table21.sub table26) table27 = true := by decide +kernel

theorem check17 : jetTableRefines 5 (table1.mul table6) table28 = true := by decide +kernel

theorem check18 : jetTableRefines 5 (table29.sub table30) table31 = true := by decide +kernel

theorem check19 : jetTableRefines 5 (table27.sub table28) table32 = true := by decide +kernel

theorem check20 : jetTableRefines 5 (table27.add table28) table33 = true := by decide +kernel

theorem check21 : jetTableRefines 5 (table33.mul table33) table34 = true := by decide +kernel

theorem check22 : jetTableRefines 5 (table25.mul table33) table35 = true := by decide +kernel

theorem check23 : jetTableRefines 5 (table36.sub table35) table37 = true := by decide +kernel

theorem check24 : jetTableRefines 5 (table34.mul table37) table38 = true := by decide +kernel

theorem check25 : jetTableRefines 5 (table25.mul table32) table39 = true := by decide +kernel

theorem check26 : jetTableRefines 5 (table36.sub table39) table40 = true := by decide +kernel

theorem check27 : jetTableRefines 5 (table40.sub table35) table41 = true := by decide +kernel

theorem check28 : jetTableRefines 5 (table38.mul table41) table42 = true := by decide +kernel

theorem check29 : jetTableRefines 5 (table21.sub table39) table43 = true := by decide +kernel

theorem check30 : jetTableRefines 5 (table21.mul table43) table43 = true := by decide +kernel

theorem check31 : jetTableRefines 5 (table43.mul table43) table44 = true := by decide +kernel

theorem check32 : jetTableRefines 5 (table44.add table45) table46 = true := by decide +kernel

theorem check33 : jetTableRefines 5 (table29.sub table36) table47 = true := by decide +kernel

theorem check34 : jetTableRefines 5 (table47.mul table25) table48 = true := by decide +kernel

theorem check35 : jetTableRefines 5 (table48.mul table31) table49 = true := by decide +kernel

theorem check36 : jetTableRefines 5 (table49.mul table43) table50 = true := by decide +kernel

theorem check37 : jetTableRefines 5 (table25.mul table31) table51 = true := by decide +kernel

theorem check38 : jetTableRefines 5 (table21.mul table51) table51 = true := by decide +kernel

theorem check39 : jetTableRefines 5 (table51.mul table51) table52 = true := by decide +kernel

theorem check40 : jetTableRefines 5 (table36.mul table52) table53 = true := by decide +kernel

theorem check41 : replayReciprocal 5 table33 table54 = true := by decide +kernel

theorem check42 : jetTableRefines 5 (table30.mul table54) table55 = true := by decide +kernel

theorem check43 : jetTableRefines 5 (table55.add table55) table56 = true := by decide +kernel

theorem check44 : jetTableRefines 5 (table29.sub table25) table57 = true := by decide +kernel

theorem check45 : jetTableRefines 5 (table57.mul table30) table51 = true := by decide +kernel

theorem check46 : replayReciprocal 5 table37 table58 = true := by decide +kernel

theorem check47 : jetTableRefines 5 (table51.mul table58) table59 = true := by decide +kernel

theorem check48 : jetTableRefines 5 (table56.add table59) table60 = true := by decide +kernel

theorem check49 : jetTableRefines 5 (table57.mul table31) table61 = true := by decide +kernel

theorem check50 : jetTableRefines 5 (table25.mul table30) table61 = true := by decide +kernel

theorem check51 : jetTableRefines 5 (table61.sub table61) table62 = true := by decide +kernel

theorem check52 : replayReciprocal 5 table41 table63 = true := by decide +kernel

theorem check53 : jetTableRefines 5 (table62.mul table63) table64 = true := by decide +kernel

theorem check54 : jetTableRefines 5 (table60.add table64) table65 = true := by decide +kernel

theorem check55 : jetTableRefines 5 (table21.mul table55) table55 = true := by decide +kernel

theorem check56 : jetTableRefines 5 (table55.mul table55) table66 = true := by decide +kernel

theorem check57 : jetTableRefines 5 (table66.add table66) table67 = true := by decide +kernel

theorem check58 : jetTableRefines 5 (table21.mul table59) table59 = true := by decide +kernel

theorem check59 : jetTableRefines 5 (table59.mul table59) table68 = true := by decide +kernel

theorem check60 : jetTableRefines 5 (table67.add table68) table69 = true := by decide +kernel

theorem check61 : jetTableRefines 5 (table21.mul table64) table64 = true := by decide +kernel

theorem check62 : jetTableRefines 5 (table64.mul table64) table70 = true := by decide +kernel

theorem check63 : jetTableRefines 5 (table69.add table70) table71 = true := by decide +kernel

theorem check64 : jetTableRefines 5 (table46.mul table65) table72 = true := by decide +kernel

theorem check65 : jetTableRefines 5 (table50.sub table72) table73 = true := by decide +kernel

theorem check66 : replayReciprocal 5 table42 table74 = true := by decide +kernel

theorem check67 : jetTableRefines 5 (table73.mul table74) table75 = true := by decide +kernel

theorem check68 : jetTableRefines 5 (table36.mul table50) table76 = true := by decide +kernel

theorem check69 : jetTableRefines 5 (table76.mul table65) table77 = true := by decide +kernel

theorem check70 : jetTableRefines 5 (table53.sub table77) table78 = true := by decide +kernel

theorem check71 : jetTableRefines 5 (table21.mul table65) table65 = true := by decide +kernel

theorem check72 : jetTableRefines 5 (table65.mul table65) table79 = true := by decide +kernel

theorem check73 : jetTableRefines 5 (table79.add table71) table80 = true := by decide +kernel

theorem check74 : jetTableRefines 5 (table46.mul table80) table81 = true := by decide +kernel

theorem check75 : jetTableRefines 5 (table78.add table81) table82 = true := by decide +kernel

theorem check76 : jetTableRefines 5 (table82.mul table74) table83 = true := by decide +kernel

theorem check77 : jetTableRefines 5 (table30.sub table31) table84 = true := by decide +kernel

theorem check78 : replayReciprocal 5 table36 table85 = true := by decide +kernel

theorem check79 : jetTableRefines 5 (table84.mul table85) table30 = true := by decide +kernel

theorem check80 : jetTableRefines 5 (table21.mul table28) table28 = true := by decide +kernel

theorem check81 : jetTableRefines 5 (table28.mul table28) table86 = true := by decide +kernel

theorem check82 : jetTableRefines 5 (table86.mul table85) table87 = true := by decide +kernel

theorem check83 : jetTableRefines 5 (table87.mul table83) table88 = true := by decide +kernel

theorem check84 : jetTableRefines 5 (table28.mul table30) table89 = true := by decide +kernel

theorem check85 : jetTableRefines 5 (table89.mul table75) table90 = true := by decide +kernel

theorem check86 : jetTableRefines 5 (table88.sub table90) table91 = true := by decide +kernel

theorem check87 : jetTableRefines 5 (table21.mul table30) table30 = true := by decide +kernel

theorem check88 : jetTableRefines 5 (table30.mul table30) table92 = true := by decide +kernel

theorem check89 : jetTableRefines 5 (table46.mul table74) table93 = true := by decide +kernel

theorem check90 : jetTableRefines 5 (table92.mul table93) table94 = true := by decide +kernel

theorem check91 : jetTableRefines 5 (table91.add table94) table95 = true := by decide +kernel

theorem check92 : jetTableRefines 5 (table48.mul table30) table96 = true := by decide +kernel

theorem check93 : jetTableRefines 5 (table96.mul table43) table97 = true := by decide +kernel

theorem check94 : jetTableRefines 5 (table21.mul table61) table61 = true := by decide +kernel

theorem check95 : jetTableRefines 5 (table61.mul table61) table52 = true := by decide +kernel

theorem check96 : jetTableRefines 5 (table51.sub table61) table98 = true := by decide +kernel

theorem check97 : jetTableRefines 5 (table98.mul table63) table99 = true := by decide +kernel

theorem check98 : jetTableRefines 5 (table60.add table99) table100 = true := by decide +kernel

theorem check99 : jetTableRefines 5 (table21.mul table99) table99 = true := by decide +kernel

theorem check100 : jetTableRefines 5 (table99.mul table99) table101 = true := by decide +kernel

theorem check101 : jetTableRefines 5 (table69.add table101) table102 = true := by decide +kernel

theorem check102 : jetTableRefines 5 (table46.mul table100) table103 = true := by decide +kernel

theorem check103 : jetTableRefines 5 (table97.sub table103) table104 = true := by decide +kernel

theorem check104 : jetTableRefines 5 (table104.mul table74) table105 = true := by decide +kernel

theorem check105 : jetTableRefines 5 (table36.mul table97) table106 = true := by decide +kernel

theorem check106 : jetTableRefines 5 (table106.mul table100) table107 = true := by decide +kernel

theorem check107 : jetTableRefines 5 (table53.sub table107) table108 = true := by decide +kernel

theorem check108 : jetTableRefines 5 (table21.mul table100) table100 = true := by decide +kernel

theorem check109 : jetTableRefines 5 (table100.mul table100) table109 = true := by decide +kernel

theorem check110 : jetTableRefines 5 (table109.add table102) table110 = true := by decide +kernel

theorem check111 : jetTableRefines 5 (table46.mul table110) table111 = true := by decide +kernel

theorem check112 : jetTableRefines 5 (table108.add table111) table112 = true := by decide +kernel

theorem check113 : jetTableRefines 5 (table112.mul table74) table113 = true := by decide +kernel

theorem check114 : jetTableRefines 5 (table30.sub table30) table114 = true := by decide +kernel

theorem check115 : jetTableRefines 5 (table114.mul table85) table115 = true := by decide +kernel

theorem check116 : jetTableRefines 5 (table87.mul table113) table116 = true := by decide +kernel

theorem check117 : jetTableRefines 5 (table28.mul table115) table117 = true := by decide +kernel

theorem check118 : jetTableRefines 5 (table117.mul table105) table118 = true := by decide +kernel

theorem check119 : jetTableRefines 5 (table116.sub table118) table119 = true := by decide +kernel

theorem check120 : jetTableRefines 5 (table21.mul table115) table115 = true := by decide +kernel

theorem check121 : jetTableRefines 5 (table115.mul table115) table120 = true := by decide +kernel

theorem check122 : jetTableRefines 5 (table120.mul table93) table121 = true := by decide +kernel

theorem check123 : jetTableRefines 5 (table119.add table121) table122 = true := by decide +kernel

theorem check124 : jetTableRefines 5 (table48.mul table21) table48 = true := by decide +kernel

theorem check125 : jetTableRefines 5 (table48.mul table43) table123 = true := by decide +kernel

theorem check126 : jetTableRefines 5 (table25.mul table21) table25 = true := by decide +kernel

theorem check127 : jetTableRefines 5 (table21.mul table25) table25 = true := by decide +kernel

end NymanTaylor.SharedQuadrature
