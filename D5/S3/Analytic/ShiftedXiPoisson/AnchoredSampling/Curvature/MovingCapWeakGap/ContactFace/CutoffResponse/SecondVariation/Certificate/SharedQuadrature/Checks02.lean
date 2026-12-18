/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/SharedQuadrature/Checks02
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

theorem check256 : jetTableRefines 5 (table21.sub table171) table229 = true := by decide +kernel

theorem check257 : jetTableRefines 5 (table21.mul table229) table229 = true := by decide +kernel

theorem check258 : jetTableRefines 5 (table229.mul table229) table230 = true := by decide +kernel

theorem check259 : jetTableRefines 5 (table228.mul table230) table231 = true := by decide +kernel

theorem check260 : jetTableRefines 5 (table21.mul table173) table173 = true := by decide +kernel

theorem check261 : jetTableRefines 5 (table173.mul table173) table232 = true := by decide +kernel

theorem check262 : jetTableRefines 5 (table21.sub table232) table233 = true := by decide +kernel

theorem check263 : jetTableRefines 5 (table21.mul table233) table233 = true := by decide +kernel

theorem check264 : jetTableRefines 5 (table233.mul table233) table234 = true := by decide +kernel

theorem check265 : jetTableRefines 5 (table234.mul table233) table235 = true := by decide +kernel

theorem check266 : jetTableRefines 5 (table235.mul table233) table236 = true := by decide +kernel

theorem check267 : jetTableRefines 5 (table231.mul table236) table237 = true := by decide +kernel

theorem check268 : replayReciprocal 5 table237 table238 = true := by decide +kernel

theorem check269 : jetTableRefines 5 (table225.mul table238) table239 = true := by decide +kernel

theorem check270 : jetTableRefines 5 (table168.sub table146) table240 = true := by decide +kernel

theorem check271 : jetTableRefines 5 (table36.mul table216) table241 = true := by decide +kernel

theorem check272 : replayReciprocal 5 table241 table242 = true := by decide +kernel

theorem check273 : jetTableRefines 5 (table240.mul table242) table243 = true := by decide +kernel

theorem check274 : jetTableRefines 5 (table239.add table243) table244 = true := by decide +kernel

theorem check275 : jetTableRefines 5 (table232.mul table173) table245 = true := by decide +kernel

theorem check276 : jetTableRefines 5 (table245.mul table173) table246 = true := by decide +kernel

theorem check277 : jetTableRefines 5 (table246.mul table173) table12 = true := by decide +kernel

theorem check278 : jetTableRefines 5 (table12.mul table173) table12 = true := by decide +kernel

theorem check279 : jetTableRefines 5 (table12.mul table195) table12 = true := by decide +kernel

theorem check280 : jetTableRefines 5 (table247.mul table246) table248 = true := by decide +kernel

theorem check281 : jetTableRefines 5 (table195.mul table171) table249 = true := by decide +kernel

theorem check282 : jetTableRefines 5 (table248.mul table249) table250 = true := by decide +kernel

theorem check283 : jetTableRefines 5 (table12.add table250) table250 = true := by decide +kernel

theorem check284 : jetTableRefines 5 (table251.mul table246) table252 = true := by decide +kernel

theorem check285 : jetTableRefines 5 (table252.mul table195) table253 = true := by decide +kernel

theorem check286 : jetTableRefines 5 (table250.sub table253) table254 = true := by decide +kernel

theorem check287 : jetTableRefines 5 (table255.mul table246) table256 = true := by decide +kernel

theorem check288 : jetTableRefines 5 (table256.mul table194) table257 = true := by decide +kernel

theorem check289 : jetTableRefines 5 (table254.add table257) table258 = true := by decide +kernel

theorem check290 : jetTableRefines 5 (table246.mul table171) table259 = true := by decide +kernel

theorem check291 : jetTableRefines 5 (table258.sub table259) table260 = true := by decide +kernel

theorem check292 : jetTableRefines 5 (table261.mul table232) table262 = true := by decide +kernel

theorem check293 : jetTableRefines 5 (table262.mul table249) table263 = true := by decide +kernel

theorem check294 : jetTableRefines 5 (table260.add table263) table264 = true := by decide +kernel

theorem check295 : jetTableRefines 5 (table265.mul table232) table266 = true := by decide +kernel

theorem check296 : jetTableRefines 5 (table266.mul table195) table267 = true := by decide +kernel

theorem check297 : jetTableRefines 5 (table264.sub table267) table268 = true := by decide +kernel

theorem check298 : jetTableRefines 5 (table269.mul table232) table270 = true := by decide +kernel

theorem check299 : jetTableRefines 5 (table270.mul table194) table271 = true := by decide +kernel

theorem check300 : jetTableRefines 5 (table268.add table271) table272 = true := by decide +kernel

theorem check301 : jetTableRefines 5 (table273.mul table232) table274 = true := by decide +kernel

theorem check302 : jetTableRefines 5 (table274.mul table171) table275 = true := by decide +kernel

theorem check303 : jetTableRefines 5 (table272.sub table275) table276 = true := by decide +kernel

theorem check304 : jetTableRefines 5 (table191.mul table232) table277 = true := by decide +kernel

theorem check305 : jetTableRefines 5 (table276.add table277) table278 = true := by decide +kernel

theorem check306 : jetTableRefines 5 (table247.mul table249) table279 = true := by decide +kernel

theorem check307 : jetTableRefines 5 (table278.add table279) table280 = true := by decide +kernel

theorem check308 : jetTableRefines 5 (table280.sub table196) table281 = true := by decide +kernel

theorem check309 : jetTableRefines 5 (table282.mul table194) table283 = true := by decide +kernel

theorem check310 : jetTableRefines 5 (table281.add table283) table284 = true := by decide +kernel

theorem check311 : jetTableRefines 5 (table285.mul table171) table286 = true := by decide +kernel

theorem check312 : jetTableRefines 5 (table284.sub table286) table287 = true := by decide +kernel

theorem check313 : jetTableRefines 5 (table287.add table191) table288 = true := by decide +kernel

theorem check314 : jetTableRefines 5 (table248.mul table194) table289 = true := by decide +kernel

theorem check315 : jetTableRefines 5 (table45.mul table246) table290 = true := by decide +kernel

theorem check316 : jetTableRefines 5 (table290.mul table171) table291 = true := by decide +kernel

theorem check317 : jetTableRefines 5 (table289.sub table291) table292 = true := by decide +kernel

theorem check318 : jetTableRefines 5 (table262.mul table194) table293 = true := by decide +kernel

theorem check319 : jetTableRefines 5 (table292.add table293) table294 = true := by decide +kernel

theorem check320 : jetTableRefines 5 (table295.mul table232) table296 = true := by decide +kernel

theorem check321 : jetTableRefines 5 (table296.mul table171) table297 = true := by decide +kernel

theorem check322 : jetTableRefines 5 (table294.sub table297) table298 = true := by decide +kernel

theorem check323 : jetTableRefines 5 (table299.mul table232) table300 = true := by decide +kernel

theorem check324 : jetTableRefines 5 (table298.add table300) table301 = true := by decide +kernel

theorem check325 : jetTableRefines 5 (table247.mul table194) table302 = true := by decide +kernel

theorem check326 : jetTableRefines 5 (table301.add table302) table303 = true := by decide +kernel

theorem check327 : jetTableRefines 5 (table304.mul table171) table305 = true := by decide +kernel

theorem check328 : jetTableRefines 5 (table303.sub table305) table306 = true := by decide +kernel

theorem check329 : jetTableRefines 5 (table306.add table203) table307 = true := by decide +kernel

theorem check330 : jetTableRefines 5 (table230.mul table307) table308 = true := by decide +kernel

theorem check331 : jetTableRefines 5 (table230.mul table229) table309 = true := by decide +kernel

theorem check332 : jetTableRefines 5 (table226.mul table309) table310 = true := by decide +kernel

theorem check333 : jetTableRefines 5 (table310.mul table236) table311 = true := by decide +kernel

theorem check334 : jetTableRefines 5 (table36.mul table311) table312 = true := by decide +kernel

theorem check335 : replayReciprocal 5 table312 table313 = true := by decide +kernel

theorem check336 : jetTableRefines 5 (table288.mul table313) table314 = true := by decide +kernel

theorem check337 : jetTableRefines 5 (table308.mul table313) table315 = true := by decide +kernel

theorem check338 : jetTableRefines 5 (table314.sub table315) table316 = true := by decide +kernel

theorem check339 : jetTableRefines 5 (table122.sub table95) table317 = true := by decide +kernel

theorem check340 : jetTableRefines 5 (table214.mul table317) table318 = true := by decide +kernel

theorem check341 : replayReciprocal 5 table216 table319 = true := by decide +kernel

theorem check342 : jetTableRefines 5 (table318.mul table319) table320 = true := by decide +kernel

theorem check343 : jetTableRefines 5 (table316.add table320) table321 = true := by decide +kernel

theorem check344 : jetTableRefines 5 (table21.mul table321) table321 = true := by decide +kernel

theorem check345 : jetTableRefines 5 (table321.mul table321) table322 = true := by decide +kernel

theorem check346 : jetTableRefines 5 (table214.mul table244) table323 = true := by decide +kernel

theorem check347 : jetTableRefines 5 (table21.mul table323) table323 = true := by decide +kernel

theorem check348 : jetTableRefines 5 (table323.mul table323) table324 = true := by decide +kernel

theorem check349 : jetTableRefines 5 (table325.mul table324) table326 = true := by decide +kernel

theorem check350 : jetTableRefines 5 (table322.add table326) table327 = true := by decide +kernel

theorem check351 : replaySquareRoot 5 table327 table328 = true := by decide +kernel

theorem check352 : jetTableRefines 5 (table21.mul table244) table244 = true := by decide +kernel

theorem check353 : jetTableRefines 5 (table244.mul table244) table329 = true := by decide +kernel

theorem check354 : jetTableRefines 5 (table36.mul table329) table330 = true := by decide +kernel

theorem check355 : jetTableRefines 5 (table328.add table321) table331 = true := by decide +kernel

theorem check356 : replayReciprocal 5 table331 table332 = true := by decide +kernel

theorem check357 : jetTableRefines 5 (table330.mul table332) table333 = true := by decide +kernel

theorem check358 : jetTableRefines 5 (table86.mul table210) table334 = true := by decide +kernel

theorem check359 : jetTableRefines 5 (table302.sub table305) table335 = true := by decide +kernel

theorem check360 : jetTableRefines 5 (table335.add table203) table336 = true := by decide +kernel

theorem check361 : jetTableRefines 5 (table337.mul table194) table338 = true := by decide +kernel

theorem check362 : jetTableRefines 5 (table282.mul table171) table339 = true := by decide +kernel

theorem check363 : jetTableRefines 5 (table338.sub table339) table340 = true := by decide +kernel

theorem check364 : jetTableRefines 5 (table340.add table180) table341 = true := by decide +kernel

theorem check365 : jetTableRefines 5 (table45.mul table171) table342 = true := by decide +kernel

theorem check366 : jetTableRefines 5 (table302.sub table342) table343 = true := by decide +kernel

theorem check367 : jetTableRefines 5 (table247.mul table336) table344 = true := by decide +kernel

theorem check368 : jetTableRefines 5 (table343.sub table344) table345 = true := by decide +kernel

theorem check369 : jetTableRefines 5 (table345.mul table334) table346 = true := by decide +kernel

theorem check370 : jetTableRefines 5 (table341.add table346) table347 = true := by decide +kernel

theorem check371 : jetTableRefines 5 (table325.mul table336) table348 = true := by decide +kernel

theorem check372 : jetTableRefines 5 (table21.mul table334) table334 = true := by decide +kernel

theorem check373 : jetTableRefines 5 (table334.mul table334) table246 = true := by decide +kernel

theorem check374 : jetTableRefines 5 (table348.mul table246) table349 = true := by decide +kernel

theorem check375 : jetTableRefines 5 (table347.add table349) table350 = true := by decide +kernel

theorem check376 : jetTableRefines 5 (table246.mul table334) table12 = true := by decide +kernel

theorem check377 : jetTableRefines 5 (table336.mul table12) table12 = true := by decide +kernel

theorem check378 : jetTableRefines 5 (table350.sub table12) table350 = true := by decide +kernel

theorem check379 : jetTableRefines 5 (table227.mul table27) table351 = true := by decide +kernel

theorem check380 : jetTableRefines 5 (table36.mul table351) table352 = true := by decide +kernel

theorem check381 : jetTableRefines 5 (table352.mul table229) table353 = true := by decide +kernel

theorem check382 : jetTableRefines 5 (table21.sub table334) table354 = true := by decide +kernel

theorem check383 : jetTableRefines 5 (table21.mul table354) table354 = true := by decide +kernel

end NymanTaylor.SharedQuadrature
