/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/SharedQuadrature/Checks01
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

theorem check128 : jetTableRefines 5 (table25.mul table25) table124 = true := by decide +kernel

theorem check129 : jetTableRefines 5 (table36.mul table124) table125 = true := by decide +kernel

theorem check130 : jetTableRefines 5 (table29.mul table54) table12 = true := by decide +kernel

theorem check131 : jetTableRefines 5 (table12.add table12) table12 = true := by decide +kernel

theorem check132 : jetTableRefines 5 (table57.mul table29) table12 = true := by decide +kernel

theorem check133 : jetTableRefines 5 (table12.mul table58) table12 = true := by decide +kernel

theorem check134 : jetTableRefines 5 (table57.mul table21) table57 = true := by decide +kernel

theorem check135 : jetTableRefines 5 (table25.mul table29) table12 = true := by decide +kernel

theorem check136 : jetTableRefines 5 (table57.sub table12) table57 = true := by decide +kernel

theorem check137 : jetTableRefines 5 (table57.mul table63) table126 = true := by decide +kernel

theorem check138 : jetTableRefines 5 (table12.add table126) table126 = true := by decide +kernel

theorem check139 : jetTableRefines 5 (table21.mul table12) table12 = true := by decide +kernel

theorem check140 : jetTableRefines 5 (table12.mul table12) table12 = true := by decide +kernel

theorem check141 : jetTableRefines 5 (table21.mul table126) table126 = true := by decide +kernel

theorem check142 : jetTableRefines 5 (table126.mul table126) table127 = true := by decide +kernel

theorem check143 : jetTableRefines 5 (table12.add table127) table127 = true := by decide +kernel

theorem check144 : jetTableRefines 5 (table46.mul table126) table128 = true := by decide +kernel

theorem check145 : jetTableRefines 5 (table123.sub table128) table129 = true := by decide +kernel

theorem check146 : jetTableRefines 5 (table129.mul table74) table130 = true := by decide +kernel

theorem check147 : jetTableRefines 5 (table36.mul table123) table131 = true := by decide +kernel

theorem check148 : jetTableRefines 5 (table131.mul table126) table132 = true := by decide +kernel

theorem check149 : jetTableRefines 5 (table125.sub table132) table133 = true := by decide +kernel

theorem check150 : jetTableRefines 5 (table127.add table127) table134 = true := by decide +kernel

theorem check151 : jetTableRefines 5 (table46.mul table134) table135 = true := by decide +kernel

theorem check152 : jetTableRefines 5 (table133.add table135) table136 = true := by decide +kernel

theorem check153 : jetTableRefines 5 (table136.mul table74) table137 = true := by decide +kernel

theorem check154 : jetTableRefines 5 (table29.sub table21) table138 = true := by decide +kernel

theorem check155 : jetTableRefines 5 (table138.mul table85) table139 = true := by decide +kernel

theorem check156 : jetTableRefines 5 (table87.mul table137) table140 = true := by decide +kernel

theorem check157 : jetTableRefines 5 (table28.mul table139) table141 = true := by decide +kernel

theorem check158 : jetTableRefines 5 (table141.mul table130) table142 = true := by decide +kernel

theorem check159 : jetTableRefines 5 (table140.sub table142) table143 = true := by decide +kernel

theorem check160 : jetTableRefines 5 (table21.mul table139) table139 = true := by decide +kernel

theorem check161 : jetTableRefines 5 (table139.mul table139) table144 = true := by decide +kernel

theorem check162 : jetTableRefines 5 (table144.mul table93) table145 = true := by decide +kernel

theorem check163 : jetTableRefines 5 (table143.add table145) table146 = true := by decide +kernel

theorem check164 : jetTableRefines 5 (table48.mul table29) table12 = true := by decide +kernel

theorem check165 : jetTableRefines 5 (table12.mul table43) table12 = true := by decide +kernel

theorem check166 : jetTableRefines 5 (table36.mul table12) table12 = true := by decide +kernel

theorem check167 : jetTableRefines 5 (table21.mul table54) table54 = true := by decide +kernel

theorem check168 : jetTableRefines 5 (table54.add table54) table147 = true := by decide +kernel

theorem check169 : jetTableRefines 5 (table57.mul table58) table148 = true := by decide +kernel

theorem check170 : jetTableRefines 5 (table147.add table148) table149 = true := by decide +kernel

theorem check171 : jetTableRefines 5 (table12.sub table25) table57 = true := by decide +kernel

theorem check172 : jetTableRefines 5 (table149.add table126) table150 = true := by decide +kernel

theorem check173 : jetTableRefines 5 (table54.mul table54) table151 = true := by decide +kernel

theorem check174 : jetTableRefines 5 (table151.add table151) table152 = true := by decide +kernel

theorem check175 : jetTableRefines 5 (table21.mul table148) table148 = true := by decide +kernel

theorem check176 : jetTableRefines 5 (table148.mul table148) table153 = true := by decide +kernel

theorem check177 : jetTableRefines 5 (table152.add table153) table154 = true := by decide +kernel

theorem check178 : jetTableRefines 5 (table154.add table127) table155 = true := by decide +kernel

theorem check179 : jetTableRefines 5 (table46.mul table150) table156 = true := by decide +kernel

theorem check180 : jetTableRefines 5 (table12.sub table156) table157 = true := by decide +kernel

theorem check181 : jetTableRefines 5 (table157.mul table74) table158 = true := by decide +kernel

theorem check182 : jetTableRefines 5 (table12.mul table150) table12 = true := by decide +kernel

theorem check183 : jetTableRefines 5 (table12.sub table12) table12 = true := by decide +kernel

theorem check184 : jetTableRefines 5 (table21.mul table150) table150 = true := by decide +kernel

theorem check185 : jetTableRefines 5 (table150.mul table150) table159 = true := by decide +kernel

theorem check186 : jetTableRefines 5 (table159.add table155) table160 = true := by decide +kernel

theorem check187 : jetTableRefines 5 (table46.mul table160) table161 = true := by decide +kernel

theorem check188 : jetTableRefines 5 (table12.add table161) table161 = true := by decide +kernel

theorem check189 : jetTableRefines 5 (table161.mul table74) table162 = true := by decide +kernel

theorem check190 : jetTableRefines 5 (table21.sub table29) table163 = true := by decide +kernel

theorem check191 : jetTableRefines 5 (table163.mul table85) table85 = true := by decide +kernel

theorem check192 : jetTableRefines 5 (table87.mul table162) table164 = true := by decide +kernel

theorem check193 : jetTableRefines 5 (table28.mul table85) table165 = true := by decide +kernel

theorem check194 : jetTableRefines 5 (table165.mul table158) table166 = true := by decide +kernel

theorem check195 : jetTableRefines 5 (table164.sub table166) table167 = true := by decide +kernel

theorem check196 : jetTableRefines 5 (table21.mul table85) table85 = true := by decide +kernel

theorem check197 : jetTableRefines 5 (table85.mul table85) table144 = true := by decide +kernel

theorem check198 : jetTableRefines 5 (table167.add table145) table168 = true := by decide +kernel

theorem check199 : jetTableRefines 5 (table8.sub table4) table169 = true := by decide +kernel

theorem check200 : jetTableRefines 5 (table25.mul table169) table170 = true := by decide +kernel

theorem check201 : jetTableRefines 5 (table25.mul table27) table171 = true := by decide +kernel

theorem check202 : replayReciprocal 5 table27 table172 = true := by decide +kernel

theorem check203 : jetTableRefines 5 (table28.mul table172) table173 = true := by decide +kernel

theorem check204 : jetTableRefines 5 (table29.sub table174) table175 = true := by decide +kernel

theorem check205 : jetTableRefines 5 (table176.mul table24) table177 = true := by decide +kernel

theorem check206 : jetTableRefines 5 (table175.add table177) table178 = true := by decide +kernel

theorem check207 : jetTableRefines 5 (table21.mul table24) table24 = true := by decide +kernel

theorem check208 : jetTableRefines 5 (table24.mul table24) table179 = true := by decide +kernel

theorem check209 : jetTableRefines 5 (table180.mul table179) table181 = true := by decide +kernel

theorem check210 : jetTableRefines 5 (table178.sub table181) table182 = true := by decide +kernel

theorem check211 : jetTableRefines 5 (table180.mul table24) table183 = true := by decide +kernel

theorem check212 : jetTableRefines 5 (table184.sub table183) table185 = true := by decide +kernel

theorem check213 : jetTableRefines 5 (table185.mul table1) table186 = true := by decide +kernel

theorem check214 : jetTableRefines 5 (table186.mul table170) table187 = true := by decide +kernel

theorem check215 : jetTableRefines 5 (table182.sub table187) table188 = true := by decide +kernel

theorem check216 : jetTableRefines 5 (table1.mul table170) table189 = true := by decide +kernel

theorem check217 : jetTableRefines 5 (table21.mul table189) table189 = true := by decide +kernel

theorem check218 : jetTableRefines 5 (table189.mul table189) table190 = true := by decide +kernel

theorem check219 : jetTableRefines 5 (table191.mul table190) table192 = true := by decide +kernel

theorem check220 : jetTableRefines 5 (table188.sub table192) table193 = true := by decide +kernel

theorem check221 : jetTableRefines 5 (table21.mul table171) table171 = true := by decide +kernel

theorem check222 : jetTableRefines 5 (table171.mul table171) table194 = true := by decide +kernel

theorem check223 : jetTableRefines 5 (table194.mul table171) table195 = true := by decide +kernel

theorem check224 : jetTableRefines 5 (table191.mul table195) table196 = true := by decide +kernel

theorem check225 : jetTableRefines 5 (table197.mul table194) table198 = true := by decide +kernel

theorem check226 : jetTableRefines 5 (table196.sub table198) table199 = true := by decide +kernel

theorem check227 : jetTableRefines 5 (table200.mul table171) table201 = true := by decide +kernel

theorem check228 : jetTableRefines 5 (table199.add table201) table202 = true := by decide +kernel

theorem check229 : jetTableRefines 5 (table202.sub table203) table204 = true := by decide +kernel

theorem check230 : jetTableRefines 5 (table170.mul table193) table205 = true := by decide +kernel

theorem check231 : jetTableRefines 5 (table21.mul table6) table6 = true := by decide +kernel

theorem check232 : jetTableRefines 5 (table6.mul table6) table206 = true := by decide +kernel

theorem check233 : jetTableRefines 5 (table1.mul table206) table207 = true := by decide +kernel

theorem check234 : jetTableRefines 5 (table207.mul table204) table208 = true := by decide +kernel

theorem check235 : jetTableRefines 5 (table21.mul table27) table27 = true := by decide +kernel

theorem check236 : jetTableRefines 5 (table27.mul table27) table209 = true := by decide +kernel

theorem check237 : replayReciprocal 5 table209 table210 = true := by decide +kernel

theorem check238 : jetTableRefines 5 (table208.mul table210) table211 = true := by decide +kernel

theorem check239 : jetTableRefines 5 (table205.add table211) table212 = true := by decide +kernel

theorem check240 : jetTableRefines 5 (table21.mul table1) table213 = true := by decide +kernel

theorem check241 : jetTableRefines 5 (table213.mul table1) table214 = true := by decide +kernel

theorem check242 : jetTableRefines 5 (table214.mul table1) table215 = true := by decide +kernel

theorem check243 : jetTableRefines 5 (table206.mul table6) table216 = true := by decide +kernel

theorem check244 : jetTableRefines 5 (table216.mul table6) table217 = true := by decide +kernel

theorem check245 : jetTableRefines 5 (table215.mul table217) table218 = true := by decide +kernel

theorem check246 : jetTableRefines 5 (table218.mul table194) table219 = true := by decide +kernel

theorem check247 : jetTableRefines 5 (table209.mul table27) table220 = true := by decide +kernel

theorem check248 : jetTableRefines 5 (table220.mul table27) table221 = true := by decide +kernel

theorem check249 : replayReciprocal 5 table221 table222 = true := by decide +kernel

theorem check250 : jetTableRefines 5 (table219.mul table222) table223 = true := by decide +kernel

theorem check251 : jetTableRefines 5 (table212.sub table223) table224 = true := by decide +kernel

theorem check252 : jetTableRefines 5 (table6.mul table224) table225 = true := by decide +kernel

theorem check253 : jetTableRefines 5 (table221.mul table27) table226 = true := by decide +kernel

theorem check254 : jetTableRefines 5 (table226.mul table27) table227 = true := by decide +kernel

theorem check255 : jetTableRefines 5 (table36.mul table227) table228 = true := by decide +kernel

end NymanTaylor.SharedQuadrature
