/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/TermPaths/Part08
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/TermPaths/Part08.checked1647
   digest: Combine exact sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.TermPaths.Part07

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

def out1647 : List Schedule := [] ++ (out1639.map ([[0], [2], [1, 5, 7], [3], [4], [6]] :: ·) ++
  out1640.map ([[0, 2], [1, 5, 7], [3], [4], [6]] :: ·) ++
  out198.map ([[0], [2], [1, 5], [7], [3, 4], [6]] :: ·) ++
  out1641.map ([[0], [2], [1], [5, 7], [3, 4], [6]] :: ·) ++
  out433.map ([[0], [2], [1, 5], [7], [3], [4, 6]] :: ·) ++
  out1642.map ([[0], [2], [1], [5, 7], [3], [4, 6]] :: ·) ++
  out1643.map ([[0], [2], [1], [5], [7], [3, 4, 6]] :: ·) ++
  out1644.map ([[0, 2], [1], [5], [7], [3, 4, 6]] :: ·) ++
  out1645.map ([[0], [2], [1, 5, 7], [3, 4, 6]] :: ·) ++
  out1646.map ([[0, 2], [1, 5, 7], [3, 4, 6]] :: ·) ++ [])

theorem checked1647 : fastSearch 0 11 [0, 2, 1, 5, 7, 3, 4, 6] = out1647 :=
  (fastSearch_step 0 10 [0, 2, 1, 5, 7, 3, 4, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 1, 5, 7, 3, 4, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next1647).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 5, 7], [3], [4], [6]] :: ·)) checked1639)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1, 5, 7], [3], [4], [6]] :: ·)) checked1640)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 5], [7], [3, 4], [6]] :: ·)) checked198)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1], [5, 7], [3, 4], [6]] :: ·)) checked1641)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 5], [7], [3], [4, 6]] :: ·)) checked433)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1], [5, 7], [3], [4, 6]] :: ·)) checked1642)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1], [5], [7], [3, 4, 6]] :: ·)) checked1643)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1], [5], [7], [3, 4, 6]] :: ·)) checked1644)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 5, 7], [3, 4, 6]] :: ·)) checked1645)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1, 5, 7], [3, 4, 6]] :: ·)) checked1646)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out1658 : List Schedule := [] ++ (out1648.map ([[0], [5], [1, 7], [2, 3], [4], [6]] :: ·) ++
  out1649.map ([[0], [5], [1, 7], [2], [3, 4], [6]] :: ·) ++
  out1650.map ([[0], [5], [1], [7], [2, 3, 4], [6]] :: ·) ++
  out1651.map ([[0, 5], [1], [7], [2, 3, 4], [6]] :: ·) ++
  out1652.map ([[0], [5], [1, 7], [2], [3], [4, 6]] :: ·) ++
  out606.map ([[0], [5], [1], [7], [2, 3], [4, 6]] :: ·) ++
  out1653.map ([[0, 5], [1, 7], [2, 3], [4, 6]] :: ·) ++
  out1654.map ([[0], [5], [1], [7], [2], [3, 4, 6]] :: ·) ++
  out1655.map ([[0, 5], [1], [7], [2], [3, 4, 6]] :: ·) ++
  out1656.map ([[0, 5], [1], [7], [2, 3, 4, 6]] :: ·) ++
  out1657.map ([[0, 5], [1, 7], [2, 3, 4, 6]] :: ·) ++ [])

theorem checked1658 : fastSearch 0 10 [0, 5, 1, 7, 2, 3, 4, 6] = out1658 :=
  (fastSearch_step 0 9 [0, 5, 1, 7, 2, 3, 4, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 5, 1, 7, 2, 3, 4, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 9 (afterEvent e)).map (e :: ·)) next1658).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [5], [1, 7], [2, 3], [4], [6]] :: ·)) checked1648)
      (congrArg₂ List.append (congrArg (List.map ([[0], [5], [1, 7], [2], [3, 4], [6]] :: ·)) checked1649)
      (congrArg₂ List.append (congrArg (List.map ([[0], [5], [1], [7], [2, 3, 4], [6]] :: ·)) checked1650)
      (congrArg₂ List.append (congrArg (List.map ([[0, 5], [1], [7], [2, 3, 4], [6]] :: ·)) checked1651)
      (congrArg₂ List.append (congrArg (List.map ([[0], [5], [1, 7], [2], [3], [4, 6]] :: ·)) checked1652)
      (congrArg₂ List.append (congrArg (List.map ([[0], [5], [1], [7], [2, 3], [4, 6]] :: ·)) checked606)
      (congrArg₂ List.append (congrArg (List.map ([[0, 5], [1, 7], [2, 3], [4, 6]] :: ·)) checked1653)
      (congrArg₂ List.append (congrArg (List.map ([[0], [5], [1], [7], [2], [3, 4, 6]] :: ·)) checked1654)
      (congrArg₂ List.append (congrArg (List.map ([[0, 5], [1], [7], [2], [3, 4, 6]] :: ·)) checked1655)
      (congrArg₂ List.append (congrArg (List.map ([[0, 5], [1], [7], [2, 3, 4, 6]] :: ·)) checked1656)
      (congrArg₂ List.append (congrArg (List.map ([[0, 5], [1, 7], [2, 3, 4, 6]] :: ·)) checked1657)
      (rfl : ([] : List Schedule) = []))))))))))))))

def out1674 : List Schedule := [] ++ (out1663.map ([[0], [1, 5, 7], [2], [3], [6], [4]] :: ·) ++
  out606.map ([[0], [1, 5], [7], [2, 3], [6], [4]] :: ·) ++
  out1664.map ([[0], [1], [5, 7], [2, 3], [6], [4]] :: ·) ++
  out1665.map ([[0, 1, 5, 7], [2, 3], [6], [4]] :: ·) ++
  out1666.map ([[0], [1, 5], [7], [2], [3, 6], [4]] :: ·) ++
  out1667.map ([[0], [1], [5, 7], [2], [3, 6], [4]] :: ·) ++
  out1668.map ([[0, 1, 5, 7], [2], [3, 6], [4]] :: ·) ++
  out1669.map ([[0], [1], [5], [7], [2, 3, 6], [4]] :: ·) ++
  out1670.map ([[0, 1], [5], [7], [2, 3, 6], [4]] :: ·) ++
  out1671.map ([[0, 1, 5], [7], [2, 3, 6], [4]] :: ·) ++
  out1672.map ([[0], [1, 5, 7], [2, 3, 6], [4]] :: ·) ++
  out1673.map ([[0, 1, 5, 7], [2, 3, 6], [4]] :: ·) ++ [])

theorem checked1674 : fastSearch 0 10 [0, 1, 5, 7, 2, 3, 6, 4] = out1674 :=
  (fastSearch_step 0 9 [0, 1, 5, 7, 2, 3, 6, 4]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 5, 7, 2, 3, 6, 4] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 9 (afterEvent e)).map (e :: ·)) next1674).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 5, 7], [2], [3], [6], [4]] :: ·)) checked1663)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 5], [7], [2, 3], [6], [4]] :: ·)) checked606)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [5, 7], [2, 3], [6], [4]] :: ·)) checked1664)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 5, 7], [2, 3], [6], [4]] :: ·)) checked1665)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 5], [7], [2], [3, 6], [4]] :: ·)) checked1666)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [5, 7], [2], [3, 6], [4]] :: ·)) checked1667)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 5, 7], [2], [3, 6], [4]] :: ·)) checked1668)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [5], [7], [2, 3, 6], [4]] :: ·)) checked1669)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [5], [7], [2, 3, 6], [4]] :: ·)) checked1670)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 5], [7], [2, 3, 6], [4]] :: ·)) checked1671)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 5, 7], [2, 3, 6], [4]] :: ·)) checked1672)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 5, 7], [2, 3, 6], [4]] :: ·)) checked1673)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out1681 : List Schedule := [] ++ (out1658.map ([[0], [1, 5], [2, 7], [3], [4], [6]] :: ·) ++
  out1659.map ([[0], [1, 5], [2], [7], [3, 4], [6]] :: ·) ++
  out1660.map ([[0], [1], [5], [2, 7], [3, 4], [6]] :: ·) ++
  out1661.map ([[0, 1, 5], [2, 7], [3, 4], [6]] :: ·) ++
  out1662.map ([[0], [1, 5], [2], [7], [3], [4, 6]] :: ·) ++
  out1674.map ([[0], [1], [5], [2, 7], [3], [4, 6]] :: ·) ++
  out1675.map ([[0, 1, 5], [2, 7], [3], [4, 6]] :: ·) ++
  out1676.map ([[0], [1], [5], [2], [7], [3, 4, 6]] :: ·) ++
  out1677.map ([[0, 1], [5], [2], [7], [3, 4, 6]] :: ·) ++
  out1678.map ([[0, 1, 5], [2], [7], [3, 4, 6]] :: ·) ++
  out1679.map ([[0], [1, 5], [2, 7], [3, 4, 6]] :: ·) ++
  out1680.map ([[0, 1, 5], [2, 7], [3, 4, 6]] :: ·) ++ [])

theorem checked1681 : fastSearch 0 11 [0, 1, 5, 2, 7, 3, 4, 6] = out1681 :=
  (fastSearch_step 0 10 [0, 1, 5, 2, 7, 3, 4, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 5, 2, 7, 3, 4, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next1681).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 5], [2, 7], [3], [4], [6]] :: ·)) checked1658)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 5], [2], [7], [3, 4], [6]] :: ·)) checked1659)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [5], [2, 7], [3, 4], [6]] :: ·)) checked1660)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 5], [2, 7], [3, 4], [6]] :: ·)) checked1661)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 5], [2], [7], [3], [4, 6]] :: ·)) checked1662)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [5], [2, 7], [3], [4, 6]] :: ·)) checked1674)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 5], [2, 7], [3], [4, 6]] :: ·)) checked1675)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [5], [2], [7], [3, 4, 6]] :: ·)) checked1676)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [5], [2], [7], [3, 4, 6]] :: ·)) checked1677)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 5], [2], [7], [3, 4, 6]] :: ·)) checked1678)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 5], [2, 7], [3, 4, 6]] :: ·)) checked1679)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 5], [2, 7], [3, 4, 6]] :: ·)) checked1680)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out1686 : List Schedule := [] ++ (out559.map ([[0], [1, 5], [2, 3], [7], [6], [4]] :: ·) ++
  out1662.map ([[0], [1, 5], [2], [3, 7], [6], [4]] :: ·) ++
  out1683.map ([[0], [1], [5], [2, 3, 7], [6], [4]] :: ·) ++
  out1684.map ([[0, 1], [5], [2, 3, 7], [6], [4]] :: ·) ++
  out1685.map ([[0, 1, 5], [2, 3, 7], [6], [4]] :: ·) ++ [])

theorem checked1686 : fastSearch 0 11 [0, 1, 5, 2, 3, 7, 6, 4] = out1686 :=
  (fastSearch_step 0 10 [0, 1, 5, 2, 3, 7, 6, 4]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 5, 2, 3, 7, 6, 4] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next1686).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 5], [2, 3], [7], [6], [4]] :: ·)) checked559)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 5], [2], [3, 7], [6], [4]] :: ·)) checked1662)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [5], [2, 3, 7], [6], [4]] :: ·)) checked1683)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [5], [2, 3, 7], [6], [4]] :: ·)) checked1684)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 5], [2, 3, 7], [6], [4]] :: ·)) checked1685)
      (rfl : ([] : List Schedule) = []))))))))

def out1698 : List Schedule := [] ++ (out1688.map ([[0], [1, 2, 5], [7], [3], [6], [4]] :: ·) ++
  out1642.map ([[0], [1, 2], [5, 7], [3], [6], [4]] :: ·) ++
  out1689.map ([[0], [1], [2, 5, 7], [3], [6], [4]] :: ·) ++
  out1690.map ([[0, 1], [2, 5, 7], [3], [6], [4]] :: ·) ++
  out1691.map ([[0, 1, 2, 5, 7], [3], [6], [4]] :: ·) ++
  out1692.map ([[0], [1, 2], [5], [7], [3, 6], [4]] :: ·) ++
  out1693.map ([[0], [1], [2, 5], [7], [3, 6], [4]] :: ·) ++
  out1694.map ([[0, 1, 2, 5], [7], [3, 6], [4]] :: ·) ++
  out1695.map ([[0], [1], [2], [5, 7], [3, 6], [4]] :: ·) ++
  out1696.map ([[0, 1, 2], [5, 7], [3, 6], [4]] :: ·) ++
  out1697.map ([[0, 1, 2, 5, 7], [3, 6], [4]] :: ·) ++ [])

theorem checked1698 : fastSearch 0 11 [0, 1, 2, 5, 7, 3, 6, 4] = out1698 :=
  (fastSearch_step 0 10 [0, 1, 2, 5, 7, 3, 6, 4]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 2, 5, 7, 3, 6, 4] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next1698).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 5], [7], [3], [6], [4]] :: ·)) checked1688)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2], [5, 7], [3], [6], [4]] :: ·)) checked1642)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 5, 7], [3], [6], [4]] :: ·)) checked1689)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2, 5, 7], [3], [6], [4]] :: ·)) checked1690)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 5, 7], [3], [6], [4]] :: ·)) checked1691)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2], [5], [7], [3, 6], [4]] :: ·)) checked1692)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 5], [7], [3, 6], [4]] :: ·)) checked1693)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 5], [7], [3, 6], [4]] :: ·)) checked1694)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2], [5, 7], [3, 6], [4]] :: ·)) checked1695)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [5, 7], [3, 6], [4]] :: ·)) checked1696)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 5, 7], [3, 6], [4]] :: ·)) checked1697)
      (rfl : ([] : List Schedule) = []))))))))))))))

def out1703 : List Schedule := [] ++ (out1638.map ([[0], [1, 2, 5], [3], [7], [4], [6]] :: ·) ++
  out1647.map ([[0], [1, 2], [5], [3, 7], [4], [6]] :: ·) ++
  out1681.map ([[0], [1], [2, 5], [3, 7], [4], [6]] :: ·) ++
  out1682.map ([[0, 1, 2, 5], [3, 7], [4], [6]] :: ·) ++
  out1608.map ([[0], [1, 2], [5], [3], [7], [4, 6]] :: ·) ++
  out1686.map ([[0], [1], [2, 5], [3], [7], [4, 6]] :: ·) ++
  out1687.map ([[0, 1, 2, 5], [3], [7], [4, 6]] :: ·) ++
  out1698.map ([[0], [1], [2], [5], [3, 7], [4, 6]] :: ·) ++
  out1699.map ([[0, 1, 2], [5], [3, 7], [4, 6]] :: ·) ++
  out1700.map ([[0, 1], [2, 5], [3, 7], [4, 6]] :: ·) ++
  out1701.map ([[0], [1, 2, 5], [3, 7], [4, 6]] :: ·) ++
  out1702.map ([[0, 1, 2, 5], [3, 7], [4, 6]] :: ·) ++ [])

theorem checked1703 : fastSearch 0 12 [0, 1, 2, 5, 3, 7, 4, 6] = out1703 :=
  (fastSearch_step 0 11 [0, 1, 2, 5, 3, 7, 4, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 2, 5, 3, 7, 4, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 11 (afterEvent e)).map (e :: ·)) next1703).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 5], [3], [7], [4], [6]] :: ·)) checked1638)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2], [5], [3, 7], [4], [6]] :: ·)) checked1647)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 5], [3, 7], [4], [6]] :: ·)) checked1681)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 5], [3, 7], [4], [6]] :: ·)) checked1682)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2], [5], [3], [7], [4, 6]] :: ·)) checked1608)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 5], [3], [7], [4, 6]] :: ·)) checked1686)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 5], [3], [7], [4, 6]] :: ·)) checked1687)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2], [5], [3, 7], [4, 6]] :: ·)) checked1698)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [5], [3, 7], [4, 6]] :: ·)) checked1699)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2, 5], [3, 7], [4, 6]] :: ·)) checked1700)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 5], [3, 7], [4, 6]] :: ·)) checked1701)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 5], [3, 7], [4, 6]] :: ·)) checked1702)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out1706 : List Schedule := [] ++ (out36.map ([[0], [1, 2, 3], [5], [4], [7], [6]] :: ·) ++
  out440.map ([[0], [1, 2], [3, 5], [4], [7], [6]] :: ·) ++
  out1591.map ([[0], [1], [2, 3, 5], [4], [7], [6]] :: ·) ++
  out1592.map ([[0, 1], [2, 3, 5], [4], [7], [6]] :: ·) ++
  out1593.map ([[0, 1, 2, 3, 5], [4], [7], [6]] :: ·) ++
  out1612.map ([[0], [1, 2], [3], [5], [4, 7], [6]] :: ·) ++
  out1636.map ([[0], [1], [2, 3], [5], [4, 7], [6]] :: ·) ++
  out1637.map ([[0, 1, 2, 3], [5], [4, 7], [6]] :: ·) ++
  out1703.map ([[0], [1], [2], [3, 5], [4, 7], [6]] :: ·) ++
  out1704.map ([[0, 1, 2], [3, 5], [4, 7], [6]] :: ·) ++
  out1705.map ([[0, 1, 2, 3, 5], [4, 7], [6]] :: ·) ++ [])

theorem checked1706 : fastSearch 0 13 [0, 1, 2, 3, 5, 4, 7, 6] = out1706 :=
  (fastSearch_step 0 12 [0, 1, 2, 3, 5, 4, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 2, 3, 5, 4, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 12 (afterEvent e)).map (e :: ·)) next1706).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 3], [5], [4], [7], [6]] :: ·)) checked36)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2], [3, 5], [4], [7], [6]] :: ·)) checked440)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 3, 5], [4], [7], [6]] :: ·)) checked1591)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2, 3, 5], [4], [7], [6]] :: ·)) checked1592)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3, 5], [4], [7], [6]] :: ·)) checked1593)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2], [3], [5], [4, 7], [6]] :: ·)) checked1612)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 3], [5], [4, 7], [6]] :: ·)) checked1636)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3], [5], [4, 7], [6]] :: ·)) checked1637)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2], [3, 5], [4, 7], [6]] :: ·)) checked1703)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [3, 5], [4, 7], [6]] :: ·)) checked1704)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3, 5], [4, 7], [6]] :: ·)) checked1705)
      (rfl : ([] : List Schedule) = []))))))))))))))

def out1713 : List Schedule := [] ++ (out1709.map ([[0], [3], [2, 5], [1, 7], [4], [6]] :: ·) ++
  out1710.map ([[0], [3], [2, 5], [1], [7], [4, 6]] :: ·) ++
  out1711.map ([[0], [3], [2], [5], [1, 7], [4, 6]] :: ·) ++
  out1712.map ([[0, 3], [2, 5], [1, 7], [4, 6]] :: ·) ++ [])

theorem checked1713 : fastSearch 0 12 [0, 3, 2, 5, 1, 7, 4, 6] = out1713 :=
  (fastSearch_step 0 11 [0, 3, 2, 5, 1, 7, 4, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 3, 2, 5, 1, 7, 4, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 11 (afterEvent e)).map (e :: ·)) next1713).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [2, 5], [1, 7], [4], [6]] :: ·)) checked1709)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [2, 5], [1], [7], [4, 6]] :: ·)) checked1710)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [2], [5], [1, 7], [4, 6]] :: ·)) checked1711)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [2, 5], [1, 7], [4, 6]] :: ·)) checked1712)
      (rfl : ([] : List Schedule) = [])))))))

def out1714 : List Schedule := [] ++ (out1713.map ([[0], [3], [2], [1, 5], [4, 7], [6]] :: ·) ++ [])

theorem checked1714 : fastSearch 0 13 [0, 3, 2, 1, 5, 4, 7, 6] = out1714 :=
  (fastSearch_step 0 12 [0, 3, 2, 1, 5, 4, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 3, 2, 1, 5, 4, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 12 (afterEvent e)).map (e :: ·)) next1714).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [2], [1, 5], [4, 7], [6]] :: ·)) checked1713)
      (rfl : ([] : List Schedule) = []))))

def out1728 : List Schedule := [] ++ (out1716.map ([[0], [2, 5], [1, 4], [7], [3], [6]] :: ·) ++
  out1717.map ([[0], [2, 5], [1], [4, 7], [3], [6]] :: ·) ++
  out1718.map ([[0], [2], [5], [1, 4, 7], [3], [6]] :: ·) ++
  out1719.map ([[0, 2], [5], [1, 4, 7], [3], [6]] :: ·) ++
  out1720.map ([[0, 2, 5], [1, 4, 7], [3], [6]] :: ·) ++
  out1721.map ([[0], [2, 5], [1], [4], [7], [3, 6]] :: ·) ++
  out1722.map ([[0], [2], [5], [1, 4], [7], [3, 6]] :: ·) ++
  out1723.map ([[0, 2, 5], [1, 4], [7], [3, 6]] :: ·) ++
  out1724.map ([[0], [2], [5], [1], [4, 7], [3, 6]] :: ·) ++
  out1725.map ([[0, 2, 5], [1], [4, 7], [3, 6]] :: ·) ++
  out1726.map ([[0], [2, 5], [1, 4, 7], [3, 6]] :: ·) ++
  out1727.map ([[0, 2, 5], [1, 4, 7], [3, 6]] :: ·) ++ [])

theorem checked1728 : fastSearch 0 12 [0, 2, 5, 1, 4, 7, 3, 6] = out1728 :=
  (fastSearch_step 0 11 [0, 2, 5, 1, 4, 7, 3, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 5, 1, 4, 7, 3, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 11 (afterEvent e)).map (e :: ·)) next1728).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 5], [1, 4], [7], [3], [6]] :: ·)) checked1716)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 5], [1], [4, 7], [3], [6]] :: ·)) checked1717)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [5], [1, 4, 7], [3], [6]] :: ·)) checked1718)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [5], [1, 4, 7], [3], [6]] :: ·)) checked1719)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 5], [1, 4, 7], [3], [6]] :: ·)) checked1720)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 5], [1], [4], [7], [3, 6]] :: ·)) checked1721)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [5], [1, 4], [7], [3, 6]] :: ·)) checked1722)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 5], [1, 4], [7], [3, 6]] :: ·)) checked1723)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [5], [1], [4, 7], [3, 6]] :: ·)) checked1724)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 5], [1], [4, 7], [3, 6]] :: ·)) checked1725)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 5], [1, 4, 7], [3, 6]] :: ·)) checked1726)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 5], [1, 4, 7], [3, 6]] :: ·)) checked1727)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out1729 : List Schedule := [] ++ (out1728.map ([[0], [2], [1, 5], [4], [3, 7], [6]] :: ·) ++ [])

theorem checked1729 : fastSearch 0 13 [0, 2, 1, 5, 4, 3, 7, 6] = out1729 :=
  (fastSearch_step 0 12 [0, 2, 1, 5, 4, 3, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 1, 5, 4, 3, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 12 (afterEvent e)).map (e :: ·)) next1729).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 5], [4], [3, 7], [6]] :: ·)) checked1728)
      (rfl : ([] : List Schedule) = []))))

def out1737 : List Schedule := [] ++ (out1734.map ([[0], [2], [1, 3, 7], [4], [6], [5]] :: ·) ++
  out1735.map ([[0, 2], [1, 3, 7], [4], [6], [5]] :: ·) ++
  out788.map ([[0], [2], [1, 3], [7], [4, 6], [5]] :: ·) ++
  out1736.map ([[0], [2], [1], [3, 7], [4, 6], [5]] :: ·) ++ [])

theorem checked1737 : fastSearch 0 12 [0, 2, 1, 3, 7, 4, 6, 5] = out1737 :=
  (fastSearch_step 0 11 [0, 2, 1, 3, 7, 4, 6, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 1, 3, 7, 4, 6, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 11 (afterEvent e)).map (e :: ·)) next1737).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 3, 7], [4], [6], [5]] :: ·)) checked1734)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1, 3, 7], [4], [6], [5]] :: ·)) checked1735)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 3], [7], [4, 6], [5]] :: ·)) checked788)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1], [3, 7], [4, 6], [5]] :: ·)) checked1736)
      (rfl : ([] : List Schedule) = [])))))))

def out1741 : List Schedule := [] ++ (out1394.map ([[0], [3], [1, 7], [2, 4], [6], [5]] :: ·) ++
  out1738.map ([[0], [3], [1, 7], [2], [4, 6], [5]] :: ·) ++
  out1739.map ([[0], [3], [1], [7], [2, 4, 6], [5]] :: ·) ++
  out1740.map ([[0, 3], [1], [7], [2, 4, 6], [5]] :: ·) ++ [])

theorem checked1741 : fastSearch 0 11 [0, 3, 1, 7, 2, 4, 6, 5] = out1741 :=
  (fastSearch_step 0 10 [0, 3, 1, 7, 2, 4, 6, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 3, 1, 7, 2, 4, 6, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next1741).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1, 7], [2, 4], [6], [5]] :: ·)) checked1394)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1, 7], [2], [4, 6], [5]] :: ·)) checked1738)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1], [7], [2, 4, 6], [5]] :: ·)) checked1739)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1], [7], [2, 4, 6], [5]] :: ·)) checked1740)
      (rfl : ([] : List Schedule) = [])))))))

def out1753 : List Schedule := [] ++ (out1742.map ([[0], [1, 3, 7], [2], [6], [4], [5]] :: ·) ++
  out969.map ([[0], [1, 3], [7], [2, 6], [4], [5]] :: ·) ++
  out1743.map ([[0], [1], [3, 7], [2, 6], [4], [5]] :: ·) ++
  out1744.map ([[0, 1, 3, 7], [2, 6], [4], [5]] :: ·) ++
  out1745.map ([[0], [1, 3], [7], [2], [6], [4, 5]] :: ·) ++
  out1746.map ([[0], [1], [3, 7], [2], [6], [4, 5]] :: ·) ++
  out1747.map ([[0, 1, 3, 7], [2], [6], [4, 5]] :: ·) ++
  out1748.map ([[0], [1], [3], [7], [2, 6], [4, 5]] :: ·) ++
  out1749.map ([[0, 1, 3], [7], [2, 6], [4, 5]] :: ·) ++
  out1750.map ([[0, 1], [3, 7], [2, 6], [4, 5]] :: ·) ++
  out1751.map ([[0], [1, 3, 7], [2, 6], [4, 5]] :: ·) ++
  out1752.map ([[0, 1, 3, 7], [2, 6], [4, 5]] :: ·) ++ [])

theorem checked1753 : fastSearch 0 11 [0, 1, 3, 7, 2, 6, 4, 5] = out1753 :=
  (fastSearch_step 0 10 [0, 1, 3, 7, 2, 6, 4, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 3, 7, 2, 6, 4, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next1753).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3, 7], [2], [6], [4], [5]] :: ·)) checked1742)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3], [7], [2, 6], [4], [5]] :: ·)) checked969)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3, 7], [2, 6], [4], [5]] :: ·)) checked1743)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3, 7], [2, 6], [4], [5]] :: ·)) checked1744)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3], [7], [2], [6], [4, 5]] :: ·)) checked1745)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3, 7], [2], [6], [4, 5]] :: ·)) checked1746)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3, 7], [2], [6], [4, 5]] :: ·)) checked1747)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3], [7], [2, 6], [4, 5]] :: ·)) checked1748)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [7], [2, 6], [4, 5]] :: ·)) checked1749)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [3, 7], [2, 6], [4, 5]] :: ·)) checked1750)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3, 7], [2, 6], [4, 5]] :: ·)) checked1751)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3, 7], [2, 6], [4, 5]] :: ·)) checked1752)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out1755 : List Schedule := [] ++ (out1741.map ([[0], [1, 3], [2, 7], [4], [6], [5]] :: ·) ++
  out946.map ([[0], [1, 3], [2], [7], [4, 6], [5]] :: ·) ++
  out1753.map ([[0], [1], [3], [2, 7], [4, 6], [5]] :: ·) ++
  out1754.map ([[0, 1, 3], [2, 7], [4, 6], [5]] :: ·) ++ [])

theorem checked1755 : fastSearch 0 12 [0, 1, 3, 2, 7, 4, 6, 5] = out1755 :=
  (fastSearch_step 0 11 [0, 1, 3, 2, 7, 4, 6, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 3, 2, 7, 4, 6, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 11 (afterEvent e)).map (e :: ·)) next1755).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3], [2, 7], [4], [6], [5]] :: ·)) checked1741)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3], [2], [7], [4, 6], [5]] :: ·)) checked946)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3], [2, 7], [4, 6], [5]] :: ·)) checked1753)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [2, 7], [4, 6], [5]] :: ·)) checked1754)
      (rfl : ([] : List Schedule) = [])))))))

def out1761 : List Schedule := [] ++ (out1757.map ([[0], [1, 2, 7], [4], [3], [6], [5]] :: ·) ++
  out1758.map ([[0], [1, 2], [7], [4], [3, 6], [5]] :: ·) ++
  out1759.map ([[0], [1], [2, 7], [4], [3, 6], [5]] :: ·) ++
  out1760.map ([[0, 1, 2, 7], [4], [3, 6], [5]] :: ·) ++ [])

theorem checked1761 : fastSearch 0 12 [0, 1, 2, 7, 4, 3, 6, 5] = out1761 :=
  (fastSearch_step 0 11 [0, 1, 2, 7, 4, 3, 6, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 2, 7, 4, 3, 6, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 11 (afterEvent e)).map (e :: ·)) next1761).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 7], [4], [3], [6], [5]] :: ·)) checked1757)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2], [7], [4], [3, 6], [5]] :: ·)) checked1758)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 7], [4], [3, 6], [5]] :: ·)) checked1759)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 7], [4], [3, 6], [5]] :: ·)) checked1760)
      (rfl : ([] : List Schedule) = [])))))))

def out1767 : List Schedule := [] ++ (out37.map ([[0], [1, 2, 3], [4], [7], [6], [5]] :: ·) ++
  out210.map ([[0], [1, 2], [3, 4], [7], [6], [5]] :: ·) ++
  out263.map ([[0], [1], [2, 3, 4], [7], [6], [5]] :: ·) ++
  out264.map ([[0, 1], [2, 3, 4], [7], [6], [5]] :: ·) ++
  out1733.map ([[0, 1, 2, 3, 4], [7], [6], [5]] :: ·) ++
  out1737.map ([[0], [1, 2], [3], [4, 7], [6], [5]] :: ·) ++
  out1755.map ([[0], [1], [2, 3], [4, 7], [6], [5]] :: ·) ++
  out1756.map ([[0, 1, 2, 3], [4, 7], [6], [5]] :: ·) ++
  out1761.map ([[0], [1], [2], [3, 4, 7], [6], [5]] :: ·) ++
  out1762.map ([[0, 1], [2], [3, 4, 7], [6], [5]] :: ·) ++
  out1763.map ([[0, 1, 2], [3, 4, 7], [6], [5]] :: ·) ++
  out1764.map ([[0, 1], [2, 3, 4, 7], [6], [5]] :: ·) ++
  out1765.map ([[0], [1, 2, 3, 4, 7], [6], [5]] :: ·) ++
  out1766.map ([[0, 1, 2, 3, 4, 7], [6], [5]] :: ·) ++ [])

theorem checked1767 : fastSearch 0 13 [0, 1, 2, 3, 4, 7, 6, 5] = out1767 :=
  (fastSearch_step 0 12 [0, 1, 2, 3, 4, 7, 6, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 2, 3, 4, 7, 6, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 12 (afterEvent e)).map (e :: ·)) next1767).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 3], [4], [7], [6], [5]] :: ·)) checked37)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2], [3, 4], [7], [6], [5]] :: ·)) checked210)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 3, 4], [7], [6], [5]] :: ·)) checked263)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2, 3, 4], [7], [6], [5]] :: ·)) checked264)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3, 4], [7], [6], [5]] :: ·)) checked1733)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2], [3], [4, 7], [6], [5]] :: ·)) checked1737)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 3], [4, 7], [6], [5]] :: ·)) checked1755)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3], [4, 7], [6], [5]] :: ·)) checked1756)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2], [3, 4, 7], [6], [5]] :: ·)) checked1761)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2], [3, 4, 7], [6], [5]] :: ·)) checked1762)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [3, 4, 7], [6], [5]] :: ·)) checked1763)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2, 3, 4, 7], [6], [5]] :: ·)) checked1764)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 3, 4, 7], [6], [5]] :: ·)) checked1765)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3, 4, 7], [6], [5]] :: ·)) checked1766)
      (rfl : ([] : List Schedule) = [])))))))))))))))))

def out1776 : List Schedule := [] ++ (out1772.map ([[0], [2, 4], [1, 7], [3], [6], [5]] :: ·) ++
  out1773.map ([[0], [2, 4], [1], [7], [3, 6], [5]] :: ·) ++
  out1774.map ([[0], [2], [4], [1, 7], [3, 6], [5]] :: ·) ++
  out1775.map ([[0, 2, 4], [1, 7], [3, 6], [5]] :: ·) ++ [])

theorem checked1776 : fastSearch 0 12 [0, 2, 4, 1, 7, 3, 6, 5] = out1776 :=
  (fastSearch_step 0 11 [0, 2, 4, 1, 7, 3, 6, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 4, 1, 7, 3, 6, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 11 (afterEvent e)).map (e :: ·)) next1776).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 4], [1, 7], [3], [6], [5]] :: ·)) checked1772)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 4], [1], [7], [3, 6], [5]] :: ·)) checked1773)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [4], [1, 7], [3, 6], [5]] :: ·)) checked1774)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 4], [1, 7], [3, 6], [5]] :: ·)) checked1775)
      (rfl : ([] : List Schedule) = [])))))))

def out1777 : List Schedule := [] ++ (out1776.map ([[0], [2], [1, 4], [3, 7], [6], [5]] :: ·) ++ [])

theorem checked1777 : fastSearch 0 13 [0, 2, 1, 4, 3, 7, 6, 5] = out1777 :=
  (fastSearch_step 0 12 [0, 2, 1, 4, 3, 7, 6, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 1, 4, 3, 7, 6, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 12 (afterEvent e)).map (e :: ·)) next1777).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 4], [3, 7], [6], [5]] :: ·)) checked1776)
      (rfl : ([] : List Schedule) = []))))

def out1794 : List Schedule := [] ++ (out42.map ([[0], [1, 2, 3], [4], [5], [6], [7]] :: ·) ++
  out214.map ([[0], [1, 2], [3, 4], [5], [6], [7]] :: ·) ++
  out268.map ([[0], [1], [2, 3, 4], [5], [6], [7]] :: ·) ++
  out269.map ([[0, 1], [2, 3, 4], [5], [6], [7]] :: ·) ++
  out270.map ([[0, 1, 2, 3, 4], [5], [6], [7]] :: ·) ++
  out445.map ([[0], [1, 2], [3], [4, 5], [6], [7]] :: ·) ++
  out632.map ([[0], [1], [2, 3], [4, 5], [6], [7]] :: ·) ++
  out633.map ([[0, 1, 2, 3], [4, 5], [6], [7]] :: ·) ++
  out695.map ([[0], [1], [2], [3, 4, 5], [6], [7]] :: ·) ++
  out696.map ([[0, 1], [2], [3, 4, 5], [6], [7]] :: ·) ++
  out697.map ([[0, 1, 2], [3, 4, 5], [6], [7]] :: ·) ++
  out698.map ([[0, 1], [2, 3, 4, 5], [6], [7]] :: ·) ++
  out699.map ([[0], [1, 2, 3, 4, 5], [6], [7]] :: ·) ++
  out700.map ([[0, 1, 2, 3, 4, 5], [6], [7]] :: ·) ++
  out832.map ([[0], [1, 2], [3], [4], [5, 6], [7]] :: ·) ++
  out1015.map ([[0], [1], [2, 3], [4], [5, 6], [7]] :: ·) ++
  out1016.map ([[0, 1, 2, 3], [4], [5, 6], [7]] :: ·) ++
  out1192.map ([[0], [1], [2], [3, 4], [5, 6], [7]] :: ·) ++
  out1193.map ([[0, 1, 2], [3, 4], [5, 6], [7]] :: ·) ++
  out1194.map ([[0, 1, 2, 3, 4], [5, 6], [7]] :: ·) ++
  out1243.map ([[0], [1], [2], [3], [4, 5, 6], [7]] :: ·) ++
  out1244.map ([[0, 1], [2], [3], [4, 5, 6], [7]] :: ·) ++
  out1245.map ([[0, 1, 2], [3], [4, 5, 6], [7]] :: ·) ++
  out1246.map ([[0], [1, 2, 3], [4, 5, 6], [7]] :: ·) ++
  out1247.map ([[0, 1, 2, 3], [4, 5, 6], [7]] :: ·) ++
  out1248.map ([[0, 1], [2], [3, 4, 5, 6], [7]] :: ·) ++
  out1249.map ([[0, 1, 2], [3, 4, 5, 6], [7]] :: ·) ++
  out1250.map ([[0], [1], [2, 3, 4, 5, 6], [7]] :: ·) ++
  out1251.map ([[0, 1], [2, 3, 4, 5, 6], [7]] :: ·) ++
  out1252.map ([[0], [1, 2, 3, 4, 5, 6], [7]] :: ·) ++
  out1253.map ([[0, 1, 2, 3, 4, 5, 6], [7]] :: ·) ++
  out1342.map ([[0], [1, 2], [3], [4], [5], [6, 7]] :: ·) ++
  out1457.map ([[0], [1], [2, 3], [4], [5], [6, 7]] :: ·) ++
  out1458.map ([[0, 1, 2, 3], [4], [5], [6, 7]] :: ·) ++
  out1583.map ([[0], [1], [2], [3, 4], [5], [6, 7]] :: ·) ++
  out1584.map ([[0, 1, 2], [3, 4], [5], [6, 7]] :: ·) ++
  out1585.map ([[0, 1, 2, 3, 4], [5], [6, 7]] :: ·) ++
  out1706.map ([[0], [1], [2], [3], [4, 5], [6, 7]] :: ·) ++
  out1707.map ([[0, 1, 2], [3], [4, 5], [6, 7]] :: ·) ++
  out1708.map ([[0, 1], [2, 3], [4, 5], [6, 7]] :: ·) ++
  out1714.map ([[0], [1, 2, 3], [4, 5], [6, 7]] :: ·) ++
  out1715.map ([[0, 1, 2, 3], [4, 5], [6, 7]] :: ·) ++
  out1729.map ([[0], [1, 2], [3, 4, 5], [6, 7]] :: ·) ++
  out1730.map ([[0, 1, 2], [3, 4, 5], [6, 7]] :: ·) ++
  out1731.map ([[0, 1], [2, 3, 4, 5], [6, 7]] :: ·) ++
  out1732.map ([[0, 1, 2, 3, 4, 5], [6, 7]] :: ·) ++
  out1767.map ([[0], [1], [2], [3], [4], [5, 6, 7]] :: ·) ++
  out1768.map ([[0, 1], [2], [3], [4], [5, 6, 7]] :: ·) ++
  out1769.map ([[0, 1, 2], [3], [4], [5, 6, 7]] :: ·) ++
  out1770.map ([[0], [1, 2, 3], [4], [5, 6, 7]] :: ·) ++
  out1771.map ([[0, 1, 2, 3], [4], [5, 6, 7]] :: ·) ++
  out1777.map ([[0], [1, 2], [3, 4], [5, 6, 7]] :: ·) ++
  out1778.map ([[0, 1, 2], [3, 4], [5, 6, 7]] :: ·) ++
  out1779.map ([[0], [1], [2, 3, 4], [5, 6, 7]] :: ·) ++
  out1780.map ([[0, 1], [2, 3, 4], [5, 6, 7]] :: ·) ++
  out1781.map ([[0], [1, 2, 3, 4], [5, 6, 7]] :: ·) ++
  out1782.map ([[0, 1, 2, 3, 4], [5, 6, 7]] :: ·) ++
  out1783.map ([[0, 1], [2], [3], [4, 5, 6, 7]] :: ·) ++
  out1784.map ([[0, 1, 2], [3], [4, 5, 6, 7]] :: ·) ++
  out1785.map ([[0, 1], [2, 3], [4, 5, 6, 7]] :: ·) ++
  out1786.map ([[0], [1, 2, 3], [4, 5, 6, 7]] :: ·) ++
  out1787.map ([[0, 1, 2, 3], [4, 5, 6, 7]] :: ·) ++
  out1788.map ([[0], [1], [2], [3, 4, 5, 6, 7]] :: ·) ++
  out1789.map ([[0, 1], [2], [3, 4, 5, 6, 7]] :: ·) ++
  out1790.map ([[0, 1, 2], [3, 4, 5, 6, 7]] :: ·) ++
  out1791.map ([[0], [1], [2, 3, 4, 5, 6, 7]] :: ·) ++
  out1792.map ([[0, 1], [2, 3, 4, 5, 6, 7]] :: ·) ++
  out1793.map ([[0], [1, 2, 3, 4, 5, 6, 7]] :: ·) ++ [])

theorem checked1794 : fastSearch 0 14 (List.range 8) = out1794 :=
  (fastSearch_step 0 13 (List.range 8)).trans (
    (congrArg (fun evs : List Event =>
      (if (List.range 8) = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 13 (afterEvent e)).map (e :: ·)) next1794).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 3], [4], [5], [6], [7]] :: ·)) checked42)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2], [3, 4], [5], [6], [7]] :: ·)) checked214)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 3, 4], [5], [6], [7]] :: ·)) checked268)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2, 3, 4], [5], [6], [7]] :: ·)) checked269)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3, 4], [5], [6], [7]] :: ·)) checked270)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2], [3], [4, 5], [6], [7]] :: ·)) checked445)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 3], [4, 5], [6], [7]] :: ·)) checked632)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3], [4, 5], [6], [7]] :: ·)) checked633)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2], [3, 4, 5], [6], [7]] :: ·)) checked695)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2], [3, 4, 5], [6], [7]] :: ·)) checked696)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [3, 4, 5], [6], [7]] :: ·)) checked697)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2, 3, 4, 5], [6], [7]] :: ·)) checked698)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 3, 4, 5], [6], [7]] :: ·)) checked699)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3, 4, 5], [6], [7]] :: ·)) checked700)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2], [3], [4], [5, 6], [7]] :: ·)) checked832)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 3], [4], [5, 6], [7]] :: ·)) checked1015)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3], [4], [5, 6], [7]] :: ·)) checked1016)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2], [3, 4], [5, 6], [7]] :: ·)) checked1192)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [3, 4], [5, 6], [7]] :: ·)) checked1193)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3, 4], [5, 6], [7]] :: ·)) checked1194)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2], [3], [4, 5, 6], [7]] :: ·)) checked1243)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2], [3], [4, 5, 6], [7]] :: ·)) checked1244)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [3], [4, 5, 6], [7]] :: ·)) checked1245)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 3], [4, 5, 6], [7]] :: ·)) checked1246)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3], [4, 5, 6], [7]] :: ·)) checked1247)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2], [3, 4, 5, 6], [7]] :: ·)) checked1248)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [3, 4, 5, 6], [7]] :: ·)) checked1249)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 3, 4, 5, 6], [7]] :: ·)) checked1250)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2, 3, 4, 5, 6], [7]] :: ·)) checked1251)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 3, 4, 5, 6], [7]] :: ·)) checked1252)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3, 4, 5, 6], [7]] :: ·)) checked1253)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2], [3], [4], [5], [6, 7]] :: ·)) checked1342)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 3], [4], [5], [6, 7]] :: ·)) checked1457)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3], [4], [5], [6, 7]] :: ·)) checked1458)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2], [3, 4], [5], [6, 7]] :: ·)) checked1583)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [3, 4], [5], [6, 7]] :: ·)) checked1584)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3, 4], [5], [6, 7]] :: ·)) checked1585)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2], [3], [4, 5], [6, 7]] :: ·)) checked1706)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [3], [4, 5], [6, 7]] :: ·)) checked1707)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2, 3], [4, 5], [6, 7]] :: ·)) checked1708)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 3], [4, 5], [6, 7]] :: ·)) checked1714)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3], [4, 5], [6, 7]] :: ·)) checked1715)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2], [3, 4, 5], [6, 7]] :: ·)) checked1729)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [3, 4, 5], [6, 7]] :: ·)) checked1730)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2, 3, 4, 5], [6, 7]] :: ·)) checked1731)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3, 4, 5], [6, 7]] :: ·)) checked1732)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2], [3], [4], [5, 6, 7]] :: ·)) checked1767)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2], [3], [4], [5, 6, 7]] :: ·)) checked1768)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [3], [4], [5, 6, 7]] :: ·)) checked1769)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 3], [4], [5, 6, 7]] :: ·)) checked1770)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3], [4], [5, 6, 7]] :: ·)) checked1771)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2], [3, 4], [5, 6, 7]] :: ·)) checked1777)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [3, 4], [5, 6, 7]] :: ·)) checked1778)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 3, 4], [5, 6, 7]] :: ·)) checked1779)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2, 3, 4], [5, 6, 7]] :: ·)) checked1780)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 3, 4], [5, 6, 7]] :: ·)) checked1781)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3, 4], [5, 6, 7]] :: ·)) checked1782)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2], [3], [4, 5, 6, 7]] :: ·)) checked1783)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [3], [4, 5, 6, 7]] :: ·)) checked1784)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2, 3], [4, 5, 6, 7]] :: ·)) checked1785)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 3], [4, 5, 6, 7]] :: ·)) checked1786)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3], [4, 5, 6, 7]] :: ·)) checked1787)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2], [3, 4, 5, 6, 7]] :: ·)) checked1788)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2], [3, 4, 5, 6, 7]] :: ·)) checked1789)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [3, 4, 5, 6, 7]] :: ·)) checked1790)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 3, 4, 5, 6, 7]] :: ·)) checked1791)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2, 3, 4, 5, 6, 7]] :: ·)) checked1792)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 3, 4, 5, 6, 7]] :: ·)) checked1793)
      (rfl : ([] : List Schedule) = [])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end MarkedDeterminantCoverage0
