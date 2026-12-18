/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/SharedQuadrature/Checks10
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

theorem check1280 : jetTableRefines 5 (table1116.mul table1106) table1118 = true := by decide +kernel

theorem check1281 : jetTableRefines 5 (table1118.mul table1106) table1119 = true := by decide +kernel

theorem check1282 : jetTableRefines 5 (table215.mul table1119) table1120 = true := by decide +kernel

theorem check1283 : jetTableRefines 5 (table36.mul table1118) table1121 = true := by decide +kernel

theorem check1284 : replayReciprocal 5 table1121 table1122 = true := by decide +kernel

theorem check1285 : replayReciprocal 5 table1118 table1123 = true := by decide +kernel

theorem check1286 : jetTableRefines 5 (table144.mul table1124) table1125 = true := by decide +kernel

theorem check1287 : jetTableRefines 5 (table21.mul table1126) table1126 = true := by decide +kernel

theorem check1288 : jetTableRefines 5 (table144.mul table1127) table1128 = true := by decide +kernel

theorem check1289 : jetTableRefines 5 (table21.mul table1129) table1129 = true := by decide +kernel

end NymanTaylor.SharedQuadrature
