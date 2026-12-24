/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/SharedQuadrature/Checks04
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

theorem check512 : replayReciprocal 5 table474 table475 = true := by decide +kernel

theorem check513 : jetTableRefines 5 (table472.mul table429) table476 = true := by decide +kernel

theorem check514 : jetTableRefines 5 (table476.mul table429) table477 = true := by decide +kernel

theorem check515 : jetTableRefines 5 (table215.mul table477) table478 = true := by decide +kernel

theorem check516 : jetTableRefines 5 (table474.mul table433) table479 = true := by decide +kernel

theorem check517 : jetTableRefines 5 (table479.mul table433) table480 = true := by decide +kernel

theorem check518 : replayReciprocal 5 table480 table481 = true := by decide +kernel

theorem check519 : jetTableRefines 5 (table480.mul table433) table482 = true := by decide +kernel

theorem check520 : jetTableRefines 5 (table482.mul table433) table483 = true := by decide +kernel

theorem check521 : jetTableRefines 5 (table36.mul table483) table484 = true := by decide +kernel

theorem check522 : jetTableRefines 5 (table21.sub table455) table485 = true := by decide +kernel

theorem check523 : jetTableRefines 5 (table21.mul table485) table485 = true := by decide +kernel

theorem check524 : jetTableRefines 5 (table485.mul table485) table486 = true := by decide +kernel

theorem check525 : jetTableRefines 5 (table484.mul table486) table487 = true := by decide +kernel

theorem check526 : jetTableRefines 5 (table36.mul table476) table488 = true := by decide +kernel

theorem check527 : replayReciprocal 5 table488 table489 = true := by decide +kernel

theorem check528 : jetTableRefines 5 (table12.mul table464) table12 = true := by decide +kernel

theorem check529 : jetTableRefines 5 (table464.mul table455) table490 = true := by decide +kernel

theorem check530 : jetTableRefines 5 (table248.mul table490) table250 = true := by decide +kernel

theorem check531 : jetTableRefines 5 (table252.mul table464) table253 = true := by decide +kernel

theorem check532 : jetTableRefines 5 (table256.mul table463) table257 = true := by decide +kernel

theorem check533 : jetTableRefines 5 (table246.mul table455) table259 = true := by decide +kernel

theorem check534 : jetTableRefines 5 (table247.mul table490) table491 = true := by decide +kernel

theorem check535 : jetTableRefines 5 (table282.mul table463) table492 = true := by decide +kernel

theorem check536 : jetTableRefines 5 (table285.mul table455) table493 = true := by decide +kernel

theorem check537 : jetTableRefines 5 (table248.mul table463) table289 = true := by decide +kernel

theorem check538 : jetTableRefines 5 (table290.mul table455) table291 = true := by decide +kernel

theorem check539 : jetTableRefines 5 (table247.mul table463) table494 = true := by decide +kernel

theorem check540 : jetTableRefines 5 (table304.mul table455) table495 = true := by decide +kernel

theorem check541 : jetTableRefines 5 (table486.mul table485) table496 = true := by decide +kernel

theorem check542 : jetTableRefines 5 (table482.mul table496) table497 = true := by decide +kernel

theorem check543 : replayReciprocal 5 table476 table498 = true := by decide +kernel

theorem check544 : jetTableRefines 5 (table494.sub table495) table499 = true := by decide +kernel

theorem check545 : jetTableRefines 5 (table499.add table203) table500 = true := by decide +kernel

theorem check546 : jetTableRefines 5 (table337.mul table463) table501 = true := by decide +kernel

theorem check547 : jetTableRefines 5 (table282.mul table455) table502 = true := by decide +kernel

theorem check548 : jetTableRefines 5 (table501.sub table502) table503 = true := by decide +kernel

theorem check549 : jetTableRefines 5 (table503.add table180) table504 = true := by decide +kernel

theorem check550 : jetTableRefines 5 (table45.mul table455) table505 = true := by decide +kernel

theorem check551 : jetTableRefines 5 (table494.sub table505) table506 = true := by decide +kernel

theorem check552 : jetTableRefines 5 (table247.mul table500) table507 = true := by decide +kernel

theorem check553 : jetTableRefines 5 (table506.sub table507) table508 = true := by decide +kernel

theorem check554 : jetTableRefines 5 (table325.mul table500) table509 = true := by decide +kernel

theorem check555 : jetTableRefines 5 (table509.mul table246) table349 = true := by decide +kernel

theorem check556 : jetTableRefines 5 (table500.mul table12) table12 = true := by decide +kernel

theorem check557 : jetTableRefines 5 (table483.mul table433) table510 = true := by decide +kernel

theorem check558 : jetTableRefines 5 (table36.mul table510) table511 = true := by decide +kernel

theorem check559 : jetTableRefines 5 (table511.mul table485) table512 = true := by decide +kernel

theorem check560 : jetTableRefines 5 (table21.mul table453) table453 = true := by decide +kernel

theorem check561 : jetTableRefines 5 (table453.mul table453) table513 = true := by decide +kernel

theorem check562 : jetTableRefines 5 (table455.sub table24) table514 = true := by decide +kernel

theorem check563 : jetTableRefines 5 (table366.mul table514) table515 = true := by decide +kernel

theorem check564 : jetTableRefines 5 (table393.mul table514) table516 = true := by decide +kernel

theorem check565 : jetTableRefines 5 (table389.add table516) table517 = true := by decide +kernel

theorem check566 : jetTableRefines 5 (table21.mul table514) table514 = true := by decide +kernel

theorem check567 : jetTableRefines 5 (table514.mul table514) table518 = true := by decide +kernel

theorem check568 : jetTableRefines 5 (table397.mul table518) table519 = true := by decide +kernel

theorem check569 : jetTableRefines 5 (table520.add table11) table521 = true := by decide +kernel

theorem check570 : jetTableRefines 5 (table522.add table17) table523 = true := by decide +kernel

theorem check571 : jetTableRefines 5 (table427.mul table521) table524 = true := by decide +kernel

theorem check572 : jetTableRefines 5 (table6.add table524) table525 = true := by decide +kernel

theorem check573 : jetTableRefines 5 (table427.mul table523) table526 = true := by decide +kernel

theorem check574 : jetTableRefines 5 (table8.add table526) table527 = true := by decide +kernel

theorem check575 : jetTableRefines 5 (table1.mul table527) table528 = true := by decide +kernel

theorem check576 : jetTableRefines 5 (table21.sub table528) table529 = true := by decide +kernel

theorem check577 : jetTableRefines 5 (table1.mul table525) table530 = true := by decide +kernel

theorem check578 : replayReciprocal 5 table531 table532 = true := by decide +kernel

theorem check579 : jetTableRefines 5 (table62.mul table532) table533 = true := by decide +kernel

theorem check580 : jetTableRefines 5 (table21.mul table533) table533 = true := by decide +kernel

theorem check581 : jetTableRefines 5 (table533.mul table533) table438 = true := by decide +kernel

theorem check582 : jetTableRefines 5 (table21.mul table530) table530 = true := by decide +kernel

theorem check583 : jetTableRefines 5 (table530.mul table530) table534 = true := by decide +kernel

theorem check584 : jetTableRefines 5 (table534.mul table85) table535 = true := by decide +kernel

theorem check585 : jetTableRefines 5 (table530.mul table30) table536 = true := by decide +kernel

theorem check586 : jetTableRefines 5 (table98.mul table532) table537 = true := by decide +kernel

theorem check587 : jetTableRefines 5 (table21.mul table537) table537 = true := by decide +kernel

theorem check588 : jetTableRefines 5 (table537.mul table537) table538 = true := by decide +kernel

theorem check589 : jetTableRefines 5 (table530.mul table115) table539 = true := by decide +kernel

theorem check590 : jetTableRefines 5 (table57.mul table532) table540 = true := by decide +kernel

theorem check591 : jetTableRefines 5 (table12.add table540) table540 = true := by decide +kernel

theorem check592 : jetTableRefines 5 (table21.mul table540) table540 = true := by decide +kernel

theorem check593 : jetTableRefines 5 (table540.mul table540) table541 = true := by decide +kernel

theorem check594 : jetTableRefines 5 (table12.add table541) table541 = true := by decide +kernel

theorem check595 : jetTableRefines 5 (table541.add table541) table542 = true := by decide +kernel

theorem check596 : jetTableRefines 5 (table530.mul table139) table543 = true := by decide +kernel

theorem check597 : jetTableRefines 5 (table144.mul table544) table545 = true := by decide +kernel

theorem check598 : jetTableRefines 5 (table21.mul table546) table546 = true := by decide +kernel

theorem check599 : jetTableRefines 5 (table530.mul table85) table547 = true := by decide +kernel

theorem check600 : jetTableRefines 5 (table527.sub table4) table548 = true := by decide +kernel

theorem check601 : jetTableRefines 5 (table25.mul table548) table549 = true := by decide +kernel

theorem check602 : jetTableRefines 5 (table25.mul table529) table550 = true := by decide +kernel

theorem check603 : replayReciprocal 5 table529 table551 = true := by decide +kernel

theorem check604 : jetTableRefines 5 (table186.mul table549) table552 = true := by decide +kernel

theorem check605 : jetTableRefines 5 (table182.sub table552) table553 = true := by decide +kernel

theorem check606 : jetTableRefines 5 (table1.mul table549) table554 = true := by decide +kernel

theorem check607 : jetTableRefines 5 (table21.mul table554) table554 = true := by decide +kernel

theorem check608 : jetTableRefines 5 (table554.mul table554) table555 = true := by decide +kernel

theorem check609 : jetTableRefines 5 (table191.mul table555) table556 = true := by decide +kernel

theorem check610 : jetTableRefines 5 (table553.sub table556) table557 = true := by decide +kernel

theorem check611 : jetTableRefines 5 (table21.mul table550) table550 = true := by decide +kernel

theorem check612 : jetTableRefines 5 (table550.mul table550) table558 = true := by decide +kernel

theorem check613 : jetTableRefines 5 (table558.mul table550) table559 = true := by decide +kernel

theorem check614 : jetTableRefines 5 (table191.mul table559) table560 = true := by decide +kernel

theorem check615 : jetTableRefines 5 (table197.mul table558) table561 = true := by decide +kernel

theorem check616 : jetTableRefines 5 (table560.sub table561) table562 = true := by decide +kernel

theorem check617 : jetTableRefines 5 (table200.mul table550) table563 = true := by decide +kernel

theorem check618 : jetTableRefines 5 (table562.add table563) table564 = true := by decide +kernel

theorem check619 : jetTableRefines 5 (table564.sub table203) table565 = true := by decide +kernel

theorem check620 : jetTableRefines 5 (table549.mul table557) table566 = true := by decide +kernel

theorem check621 : jetTableRefines 5 (table21.mul table525) table525 = true := by decide +kernel

theorem check622 : jetTableRefines 5 (table525.mul table525) table567 = true := by decide +kernel

theorem check623 : jetTableRefines 5 (table1.mul table567) table568 = true := by decide +kernel

theorem check624 : jetTableRefines 5 (table21.mul table529) table529 = true := by decide +kernel

theorem check625 : jetTableRefines 5 (table529.mul table529) table569 = true := by decide +kernel

theorem check626 : replayReciprocal 5 table569 table570 = true := by decide +kernel

theorem check627 : jetTableRefines 5 (table567.mul table525) table571 = true := by decide +kernel

theorem check628 : jetTableRefines 5 (table571.mul table525) table572 = true := by decide +kernel

theorem check629 : jetTableRefines 5 (table215.mul table572) table573 = true := by decide +kernel

theorem check630 : jetTableRefines 5 (table569.mul table529) table574 = true := by decide +kernel

theorem check631 : jetTableRefines 5 (table574.mul table529) table575 = true := by decide +kernel

theorem check632 : replayReciprocal 5 table575 table576 = true := by decide +kernel

theorem check633 : jetTableRefines 5 (table575.mul table529) table577 = true := by decide +kernel

theorem check634 : jetTableRefines 5 (table577.mul table529) table578 = true := by decide +kernel

theorem check635 : jetTableRefines 5 (table36.mul table578) table579 = true := by decide +kernel

theorem check636 : jetTableRefines 5 (table21.sub table550) table580 = true := by decide +kernel

theorem check637 : jetTableRefines 5 (table21.mul table580) table580 = true := by decide +kernel

theorem check638 : jetTableRefines 5 (table580.mul table580) table581 = true := by decide +kernel

theorem check639 : jetTableRefines 5 (table579.mul table581) table582 = true := by decide +kernel

end NymanTaylor.SharedQuadrature
