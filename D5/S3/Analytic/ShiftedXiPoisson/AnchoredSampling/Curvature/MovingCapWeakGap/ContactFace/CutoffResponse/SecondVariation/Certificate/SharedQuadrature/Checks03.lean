/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/SharedQuadrature/Checks03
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

theorem check384 : jetTableRefines 5 (table354.mul table354) table355 = true := by decide +kernel

theorem check385 : jetTableRefines 5 (table355.mul table354) table356 = true := by decide +kernel

theorem check386 : jetTableRefines 5 (table356.mul table354) table357 = true := by decide +kernel

theorem check387 : jetTableRefines 5 (table353.mul table357) table358 = true := by decide +kernel

theorem check388 : replayReciprocal 5 table358 table359 = true := by decide +kernel

theorem check389 : jetTableRefines 5 (table350.mul table359) table360 = true := by decide +kernel

theorem check390 : jetTableRefines 5 (table206.mul table360) table361 = true := by decide +kernel

theorem check391 : jetTableRefines 5 (table21.mul table169) table169 = true := by decide +kernel

theorem check392 : jetTableRefines 5 (table169.mul table169) table362 = true := by decide +kernel

theorem check393 : jetTableRefines 5 (table304.mul table24) table363 = true := by decide +kernel

theorem check394 : jetTableRefines 5 (table203.sub table363) table364 = true := by decide +kernel

theorem check395 : jetTableRefines 5 (table247.mul table179) table365 = true := by decide +kernel

theorem check396 : jetTableRefines 5 (table364.add table365) table366 = true := by decide +kernel

theorem check397 : jetTableRefines 5 (table171.sub table24) table367 = true := by decide +kernel

theorem check398 : jetTableRefines 5 (table124.mul table25) table368 = true := by decide +kernel

theorem check399 : jetTableRefines 5 (table368.mul table25) table369 = true := by decide +kernel

theorem check400 : jetTableRefines 5 (table369.mul table25) table370 = true := by decide +kernel

theorem check401 : jetTableRefines 5 (table370.mul table25) table371 = true := by decide +kernel

theorem check402 : jetTableRefines 5 (table371.mul table25) table372 = true := by decide +kernel

theorem check403 : jetTableRefines 5 (table21.sub table24) table373 = true := by decide +kernel

theorem check404 : jetTableRefines 5 (table179.mul table24) table374 = true := by decide +kernel

theorem check405 : jetTableRefines 5 (table374.mul table24) table375 = true := by decide +kernel

theorem check406 : jetTableRefines 5 (table375.mul table24) table376 = true := by decide +kernel

theorem check407 : jetTableRefines 5 (table373.mul table376) table377 = true := by decide +kernel

theorem check408 : jetTableRefines 5 (table247.mul table377) table378 = true := by decide +kernel

theorem check409 : jetTableRefines 5 (table379.mul table374) table380 = true := by decide +kernel

theorem check410 : jetTableRefines 5 (table381.mul table375) table382 = true := by decide +kernel

theorem check411 : jetTableRefines 5 (table380.sub table382) table383 = true := by decide +kernel

theorem check412 : jetTableRefines 5 (table366.mul table383) table384 = true := by decide +kernel

theorem check413 : jetTableRefines 5 (table378.sub table384) table385 = true := by decide +kernel

theorem check414 : jetTableRefines 5 (table366.mul table367) table386 = true := by decide +kernel

theorem check415 : jetTableRefines 5 (table200.mul table374) table387 = true := by decide +kernel

theorem check416 : jetTableRefines 5 (table379.mul table179) table388 = true := by decide +kernel

theorem check417 : jetTableRefines 5 (table387.sub table388) table389 = true := by decide +kernel

theorem check418 : jetTableRefines 5 (table381.mul table179) table390 = true := by decide +kernel

theorem check419 : jetTableRefines 5 (table391.mul table24) table392 = true := by decide +kernel

theorem check420 : jetTableRefines 5 (table390.sub table392) table393 = true := by decide +kernel

theorem check421 : jetTableRefines 5 (table393.mul table367) table394 = true := by decide +kernel

theorem check422 : jetTableRefines 5 (table389.add table394) table395 = true := by decide +kernel

theorem check423 : jetTableRefines 5 (table247.mul table24) table396 = true := by decide +kernel

theorem check424 : jetTableRefines 5 (table396.sub table21) table397 = true := by decide +kernel

theorem check425 : jetTableRefines 5 (table21.mul table367) table367 = true := by decide +kernel

theorem check426 : jetTableRefines 5 (table367.mul table367) table398 = true := by decide +kernel

theorem check427 : jetTableRefines 5 (table397.mul table398) table399 = true := by decide +kernel

theorem check428 : jetTableRefines 5 (table395.add table399) table400 = true := by decide +kernel

theorem check429 : jetTableRefines 5 (table398.mul table367) table401 = true := by decide +kernel

theorem check430 : jetTableRefines 5 (table400.add table401) table402 = true := by decide +kernel

theorem check431 : jetTableRefines 5 (table386.mul table402) table403 = true := by decide +kernel

theorem check432 : jetTableRefines 5 (table385.add table403) table404 = true := by decide +kernel

theorem check433 : jetTableRefines 5 (table372.mul table404) table405 = true := by decide +kernel

theorem check434 : jetTableRefines 5 (table36.mul table377) table406 = true := by decide +kernel

theorem check435 : jetTableRefines 5 (table249.mul table171) table407 = true := by decide +kernel

theorem check436 : jetTableRefines 5 (table229.mul table407) table408 = true := by decide +kernel

theorem check437 : jetTableRefines 5 (table406.mul table408) table409 = true := by decide +kernel

theorem check438 : replayReciprocal 5 table409 table410 = true := by decide +kernel

theorem check439 : jetTableRefines 5 (table405.mul table410) table411 = true := by decide +kernel

theorem check440 : jetTableRefines 5 (table362.mul table411) table412 = true := by decide +kernel

theorem check441 : jetTableRefines 5 (table361.add table412) table413 = true := by decide +kernel

theorem check442 : jetTableRefines 5 (table95.mul table319) table414 = true := by decide +kernel

theorem check443 : jetTableRefines 5 (table413.add table414) table415 = true := by decide +kernel

theorem check444 : jetTableRefines 5 (table214.mul table333) table416 = true := by decide +kernel

theorem check445 : jetTableRefines 5 (table415.sub table416) table417 = true := by decide +kernel

theorem check446 : jetTableRefines 5 (table215.mul table1) table418 = true := by decide +kernel

theorem check447 : jetTableRefines 5 (table418.mul table333) table324 = true := by decide +kernel

theorem check448 : jetTableRefines 5 (table321.add table324) table419 = true := by decide +kernel

theorem check449 : jetTableRefines 5 (table21.mul table419) table419 = true := by decide +kernel

theorem check450 : jetTableRefines 5 (table419.mul table419) table420 = true := by decide +kernel

theorem check451 : jetTableRefines 5 (table324.add table420) table421 = true := by decide +kernel

theorem check452 : replaySquareRoot 5 table421 table422 = true := by decide +kernel

theorem check453 : jetTableRefines 5 (table29.sub table244) table423 = true := by decide +kernel

theorem check454 : replayReciprocal 5 table422 table424 = true := by decide +kernel

theorem check455 : jetTableRefines 5 (table423.mul table424) table425 = true := by decide +kernel

theorem check456 : jetTableRefines 5 (table419.mul table424) table426 = true := by decide +kernel

theorem check457 : jetTableRefines 5 (table427.mul table15) table428 = true := by decide +kernel

theorem check458 : jetTableRefines 5 (table6.add table428) table429 = true := by decide +kernel

theorem check459 : jetTableRefines 5 (table427.mul table19) table430 = true := by decide +kernel

theorem check460 : jetTableRefines 5 (table8.add table430) table431 = true := by decide +kernel

theorem check461 : jetTableRefines 5 (table1.mul table431) table432 = true := by decide +kernel

theorem check462 : jetTableRefines 5 (table21.sub table432) table433 = true := by decide +kernel

theorem check463 : jetTableRefines 5 (table1.mul table429) table434 = true := by decide +kernel

theorem check464 : replayReciprocal 5 table435 table436 = true := by decide +kernel

theorem check465 : jetTableRefines 5 (table62.mul table436) table437 = true := by decide +kernel

theorem check466 : jetTableRefines 5 (table21.mul table437) table437 = true := by decide +kernel

theorem check467 : jetTableRefines 5 (table437.mul table437) table438 = true := by decide +kernel

theorem check468 : jetTableRefines 5 (table21.mul table434) table434 = true := by decide +kernel

theorem check469 : jetTableRefines 5 (table434.mul table434) table439 = true := by decide +kernel

theorem check470 : jetTableRefines 5 (table439.mul table85) table440 = true := by decide +kernel

theorem check471 : jetTableRefines 5 (table434.mul table30) table441 = true := by decide +kernel

theorem check472 : jetTableRefines 5 (table98.mul table436) table442 = true := by decide +kernel

theorem check473 : jetTableRefines 5 (table21.mul table442) table442 = true := by decide +kernel

theorem check474 : jetTableRefines 5 (table442.mul table442) table443 = true := by decide +kernel

theorem check475 : jetTableRefines 5 (table434.mul table115) table444 = true := by decide +kernel

theorem check476 : jetTableRefines 5 (table57.mul table436) table445 = true := by decide +kernel

theorem check477 : jetTableRefines 5 (table12.add table445) table445 = true := by decide +kernel

theorem check478 : jetTableRefines 5 (table21.mul table445) table445 = true := by decide +kernel

theorem check479 : jetTableRefines 5 (table445.mul table445) table446 = true := by decide +kernel

theorem check480 : jetTableRefines 5 (table12.add table446) table446 = true := by decide +kernel

theorem check481 : jetTableRefines 5 (table446.add table446) table447 = true := by decide +kernel

theorem check482 : jetTableRefines 5 (table434.mul table139) table448 = true := by decide +kernel

theorem check483 : jetTableRefines 5 (table144.mul table449) table450 = true := by decide +kernel

theorem check484 : jetTableRefines 5 (table21.mul table451) table451 = true := by decide +kernel

theorem check485 : jetTableRefines 5 (table434.mul table85) table452 = true := by decide +kernel

theorem check486 : jetTableRefines 5 (table431.sub table4) table453 = true := by decide +kernel

theorem check487 : jetTableRefines 5 (table25.mul table453) table454 = true := by decide +kernel

theorem check488 : jetTableRefines 5 (table25.mul table433) table455 = true := by decide +kernel

theorem check489 : replayReciprocal 5 table433 table456 = true := by decide +kernel

theorem check490 : jetTableRefines 5 (table186.mul table454) table457 = true := by decide +kernel

theorem check491 : jetTableRefines 5 (table182.sub table457) table458 = true := by decide +kernel

theorem check492 : jetTableRefines 5 (table1.mul table454) table459 = true := by decide +kernel

theorem check493 : jetTableRefines 5 (table21.mul table459) table459 = true := by decide +kernel

theorem check494 : jetTableRefines 5 (table459.mul table459) table460 = true := by decide +kernel

theorem check495 : jetTableRefines 5 (table191.mul table460) table461 = true := by decide +kernel

theorem check496 : jetTableRefines 5 (table458.sub table461) table462 = true := by decide +kernel

theorem check497 : jetTableRefines 5 (table21.mul table455) table455 = true := by decide +kernel

theorem check498 : jetTableRefines 5 (table455.mul table455) table463 = true := by decide +kernel

theorem check499 : jetTableRefines 5 (table463.mul table455) table464 = true := by decide +kernel

theorem check500 : jetTableRefines 5 (table191.mul table464) table465 = true := by decide +kernel

theorem check501 : jetTableRefines 5 (table197.mul table463) table466 = true := by decide +kernel

theorem check502 : jetTableRefines 5 (table465.sub table466) table467 = true := by decide +kernel

theorem check503 : jetTableRefines 5 (table200.mul table455) table468 = true := by decide +kernel

theorem check504 : jetTableRefines 5 (table467.add table468) table469 = true := by decide +kernel

theorem check505 : jetTableRefines 5 (table469.sub table203) table470 = true := by decide +kernel

theorem check506 : jetTableRefines 5 (table454.mul table462) table471 = true := by decide +kernel

theorem check507 : jetTableRefines 5 (table21.mul table429) table429 = true := by decide +kernel

theorem check508 : jetTableRefines 5 (table429.mul table429) table472 = true := by decide +kernel

theorem check509 : jetTableRefines 5 (table1.mul table472) table473 = true := by decide +kernel

theorem check510 : jetTableRefines 5 (table21.mul table433) table433 = true := by decide +kernel

theorem check511 : jetTableRefines 5 (table433.mul table433) table474 = true := by decide +kernel

end NymanTaylor.SharedQuadrature
