/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target44/Patterns91536
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target44/Upper.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target44/Upper.patterns_checked
   digest: Check a contiguous block of the certificate for G???No. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44.Patterns91536

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 1000000 in
private theorem checked1536_1544 : ∀ i, 1536 ≤ i → i < 1544 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1536) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked1544_1552 : ∀ i, 1544 ≤ i → i < 1552 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1544) (count := 8) rfl

private theorem checked1536_1552 : ∀ i, 1536 ≤ i → i < 1552 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1536_1544 checked1544_1552

set_option maxHeartbeats 1000000 in
private theorem checked1552_1560 : ∀ i, 1552 ≤ i → i < 1560 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1552) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked1560_1568 : ∀ i, 1560 ≤ i → i < 1568 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1560) (count := 8) rfl

private theorem checked1552_1568 : ∀ i, 1552 ≤ i → i < 1568 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1552_1560 checked1560_1568

private theorem checked1536_1568 : ∀ i, 1536 ≤ i → i < 1568 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1536_1552 checked1552_1568

set_option maxHeartbeats 1000000 in
private theorem checked1568_1576 : ∀ i, 1568 ≤ i → i < 1576 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1568) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked1576_1584 : ∀ i, 1576 ≤ i → i < 1584 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1576) (count := 8) rfl

private theorem checked1568_1584 : ∀ i, 1568 ≤ i → i < 1584 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1568_1576 checked1576_1584

set_option maxHeartbeats 1000000 in
private theorem checked1584_1592 : ∀ i, 1584 ≤ i → i < 1592 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1584) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked1592_1600 : ∀ i, 1592 ≤ i → i < 1600 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1592) (count := 8) rfl

private theorem checked1584_1600 : ∀ i, 1584 ≤ i → i < 1600 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1584_1592 checked1592_1600

private theorem checked1568_1600 : ∀ i, 1568 ≤ i → i < 1600 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1568_1584 checked1584_1600

private theorem checked1536_1600 : ∀ i, 1536 ≤ i → i < 1600 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1536_1568 checked1568_1600

set_option maxHeartbeats 1000000 in
private theorem checked1600_1608 : ∀ i, 1600 ≤ i → i < 1608 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1600) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked1608_1616 : ∀ i, 1608 ≤ i → i < 1616 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1608) (count := 8) rfl

private theorem checked1600_1616 : ∀ i, 1600 ≤ i → i < 1616 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1600_1608 checked1608_1616

set_option maxHeartbeats 1000000 in
private theorem checked1616_1624 : ∀ i, 1616 ≤ i → i < 1624 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1616) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked1624_1632 : ∀ i, 1624 ≤ i → i < 1632 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1624) (count := 8) rfl

private theorem checked1616_1632 : ∀ i, 1616 ≤ i → i < 1632 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1616_1624 checked1624_1632

private theorem checked1600_1632 : ∀ i, 1600 ≤ i → i < 1632 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1600_1616 checked1616_1632

set_option maxHeartbeats 1000000 in
private theorem checked1632_1640 : ∀ i, 1632 ≤ i → i < 1640 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1632) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked1640_1648 : ∀ i, 1640 ≤ i → i < 1648 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1640) (count := 8) rfl

private theorem checked1632_1648 : ∀ i, 1632 ≤ i → i < 1648 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1632_1640 checked1640_1648

set_option maxHeartbeats 1000000 in
private theorem checked1648_1656 : ∀ i, 1648 ≤ i → i < 1656 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1648) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked1656_1664 : ∀ i, 1656 ≤ i → i < 1664 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1656) (count := 8) rfl

private theorem checked1648_1664 : ∀ i, 1648 ≤ i → i < 1664 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1648_1656 checked1656_1664

private theorem checked1632_1664 : ∀ i, 1632 ≤ i → i < 1664 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1632_1648 checked1648_1664

private theorem checked1600_1664 : ∀ i, 1600 ≤ i → i < 1664 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1600_1632 checked1632_1664

private theorem checked1536_1664 : ∀ i, 1536 ≤ i → i < 1664 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1536_1600 checked1600_1664

set_option maxHeartbeats 1000000 in
private theorem checked1664_1672 : ∀ i, 1664 ≤ i → i < 1672 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1664) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked1672_1680 : ∀ i, 1672 ≤ i → i < 1680 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1672) (count := 8) rfl

private theorem checked1664_1680 : ∀ i, 1664 ≤ i → i < 1680 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1664_1672 checked1672_1680

set_option maxHeartbeats 1000000 in
private theorem checked1680_1688 : ∀ i, 1680 ≤ i → i < 1688 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1680) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked1688_1696 : ∀ i, 1688 ≤ i → i < 1696 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1688) (count := 8) rfl

private theorem checked1680_1696 : ∀ i, 1680 ≤ i → i < 1696 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1680_1688 checked1688_1696

private theorem checked1664_1696 : ∀ i, 1664 ≤ i → i < 1696 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1664_1680 checked1680_1696

set_option maxHeartbeats 1000000 in
private theorem checked1696_1704 : ∀ i, 1696 ≤ i → i < 1704 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1696) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked1704_1712 : ∀ i, 1704 ≤ i → i < 1712 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1704) (count := 8) rfl

private theorem checked1696_1712 : ∀ i, 1696 ≤ i → i < 1712 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1696_1704 checked1704_1712

set_option maxHeartbeats 1000000 in
private theorem checked1712_1720 : ∀ i, 1712 ≤ i → i < 1720 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1712) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked1720_1728 : ∀ i, 1720 ≤ i → i < 1728 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1720) (count := 8) rfl

private theorem checked1712_1728 : ∀ i, 1712 ≤ i → i < 1728 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1712_1720 checked1720_1728

private theorem checked1696_1728 : ∀ i, 1696 ≤ i → i < 1728 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1696_1712 checked1712_1728

private theorem checked1664_1728 : ∀ i, 1664 ≤ i → i < 1728 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1664_1696 checked1696_1728

set_option maxHeartbeats 1000000 in
private theorem checked1728_1736 : ∀ i, 1728 ≤ i → i < 1736 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1728) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked1736_1744 : ∀ i, 1736 ≤ i → i < 1744 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1736) (count := 8) rfl

private theorem checked1728_1744 : ∀ i, 1728 ≤ i → i < 1744 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1728_1736 checked1736_1744

set_option maxHeartbeats 1000000 in
private theorem checked1744_1752 : ∀ i, 1744 ≤ i → i < 1752 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1744) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked1752_1760 : ∀ i, 1752 ≤ i → i < 1760 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1752) (count := 8) rfl

private theorem checked1744_1760 : ∀ i, 1744 ≤ i → i < 1760 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1744_1752 checked1752_1760

private theorem checked1728_1760 : ∀ i, 1728 ≤ i → i < 1760 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1728_1744 checked1744_1760

set_option maxHeartbeats 1000000 in
private theorem checked1760_1768 : ∀ i, 1760 ≤ i → i < 1768 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1760) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked1768_1776 : ∀ i, 1768 ≤ i → i < 1776 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1768) (count := 8) rfl

private theorem checked1760_1776 : ∀ i, 1760 ≤ i → i < 1776 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1760_1768 checked1768_1776

set_option maxHeartbeats 1000000 in
private theorem checked1776_1784 : ∀ i, 1776 ≤ i → i < 1784 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1776) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked1784_1792 : ∀ i, 1784 ≤ i → i < 1792 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1784) (count := 8) rfl

private theorem checked1776_1792 : ∀ i, 1776 ≤ i → i < 1792 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1776_1784 checked1784_1792

private theorem checked1760_1792 : ∀ i, 1760 ≤ i → i < 1792 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1760_1776 checked1776_1792

private theorem checked1728_1792 : ∀ i, 1728 ≤ i → i < 1792 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1728_1760 checked1760_1792

private theorem checked1664_1792 : ∀ i, 1664 ≤ i → i < 1792 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1664_1728 checked1728_1792

theorem checked1536_1792 : ∀ i, 1536 ≤ i → i < 1792 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1536_1664 checked1664_1792

set_option linter.style.longLine.maxLineLength 143

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44.Patterns91536
