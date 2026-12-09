/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/TermPaths/Part08
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/TermPaths/Part08.checked1620
   digest: Combine exact sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark7.TermPaths.Part07

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

def out1620 : List Schedule := [] ++ (out646.map ([[0, 2], [1, 4], [6], [3], [5], [7]] :: ·) ++
  out1596.map ([[0, 2], [1], [4, 6], [3], [5], [7]] :: ·) ++
  out1608.map ([[0], [2], [1, 4, 6], [3], [5], [7]] :: ·) ++
  out1609.map ([[0, 2], [1], [4], [6], [3, 5], [7]] :: ·) ++
  out1612.map ([[0], [2], [1, 4], [6], [3, 5], [7]] :: ·) ++
  out1613.map ([[0], [2], [1], [4, 6], [3, 5], [7]] :: ·) ++
  out1614.map ([[0, 2], [1, 4, 6], [3, 5], [7]] :: ·) ++
  out1615.map ([[0], [2], [1, 4, 6], [3], [5, 7]] :: ·) ++
  out1616.map ([[0, 2], [1, 4], [6], [3, 5, 7]] :: ·) ++
  out1617.map ([[0, 2], [1], [4, 6], [3, 5, 7]] :: ·) ++
  out1618.map ([[0], [2], [1, 4, 6], [3, 5, 7]] :: ·) ++
  out1619.map ([[0, 2], [1, 4, 6], [3, 5, 7]] :: ·) ++ [])

theorem checked1620 : fastSearch 7 12 [0, 2, 1, 4, 6, 3, 5, 7] = out1620 :=
  (fastSearch_step 7 11 [0, 2, 1, 4, 6, 3, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 1, 4, 6, 3, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 11 (afterEvent e)).map (e :: ·)) next1620).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1, 4], [6], [3], [5], [7]] :: ·)) checked646)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1], [4, 6], [3], [5], [7]] :: ·)) checked1596)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 4, 6], [3], [5], [7]] :: ·)) checked1608)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1], [4], [6], [3, 5], [7]] :: ·)) checked1609)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 4], [6], [3, 5], [7]] :: ·)) checked1612)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1], [4, 6], [3, 5], [7]] :: ·)) checked1613)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1, 4, 6], [3, 5], [7]] :: ·)) checked1614)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 4, 6], [3], [5, 7]] :: ·)) checked1615)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1, 4], [6], [3, 5, 7]] :: ·)) checked1616)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1], [4, 6], [3, 5, 7]] :: ·)) checked1617)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 4, 6], [3, 5, 7]] :: ·)) checked1618)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1, 4, 6], [3, 5, 7]] :: ·)) checked1619)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out1632 : List Schedule := [] ++ (out1622.map ([[1], [0, 4, 6], [2], [3], [5], [7]] :: ·) ++
  out201.map ([[1], [0, 4], [6], [2, 3], [5], [7]] :: ·) ++
  out1623.map ([[1], [0], [4, 6], [2, 3], [5], [7]] :: ·) ++
  out453.map ([[1], [0, 4], [6], [2], [3, 5], [7]] :: ·) ++
  out1624.map ([[1], [0], [4, 6], [2], [3, 5], [7]] :: ·) ++
  out1625.map ([[1], [0], [4], [6], [2, 3, 5], [7]] :: ·) ++
  out1626.map ([[1], [0, 4, 6], [2, 3, 5], [7]] :: ·) ++
  out1627.map ([[1], [0, 4, 6], [2], [3], [5, 7]] :: ·) ++
  out1628.map ([[1], [0, 4, 6], [2], [3, 5, 7]] :: ·) ++
  out1629.map ([[1], [0, 4], [6], [2, 3, 5, 7]] :: ·) ++
  out1630.map ([[1], [0], [4, 6], [2, 3, 5, 7]] :: ·) ++
  out1631.map ([[1], [0, 4, 6], [2, 3, 5, 7]] :: ·) ++ [])

theorem checked1632 : fastSearch 7 11 [1, 0, 4, 6, 2, 3, 5, 7] = out1632 :=
  (fastSearch_step 7 10 [1, 0, 4, 6, 2, 3, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 4, 6, 2, 3, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next1632).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 4, 6], [2], [3], [5], [7]] :: ·)) checked1622)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 4], [6], [2, 3], [5], [7]] :: ·)) checked201)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [4, 6], [2, 3], [5], [7]] :: ·)) checked1623)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 4], [6], [2], [3, 5], [7]] :: ·)) checked453)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [4, 6], [2], [3, 5], [7]] :: ·)) checked1624)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [4], [6], [2, 3, 5], [7]] :: ·)) checked1625)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 4, 6], [2, 3, 5], [7]] :: ·)) checked1626)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 4, 6], [2], [3], [5, 7]] :: ·)) checked1627)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 4, 6], [2], [3, 5, 7]] :: ·)) checked1628)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 4], [6], [2, 3, 5, 7]] :: ·)) checked1629)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [4, 6], [2, 3, 5, 7]] :: ·)) checked1630)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 4, 6], [2, 3, 5, 7]] :: ·)) checked1631)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out1644 : List Schedule := [] ++ (out1633.map ([[4], [0, 6], [1, 2], [3], [5], [7]] :: ·) ++
  out1634.map ([[4], [0, 6], [1], [2, 3], [5], [7]] :: ·) ++
  out1635.map ([[4], [0], [6], [1, 2, 3], [5], [7]] :: ·) ++
  out1636.map ([[4], [0, 6], [1], [2], [3, 5], [7]] :: ·) ++
  out1637.map ([[4], [0], [6], [1, 2], [3, 5], [7]] :: ·) ++
  out1638.map ([[4], [0], [6], [1], [2, 3, 5], [7]] :: ·) ++
  out1639.map ([[4], [0], [6], [1, 2, 3], [5, 7]] :: ·) ++
  out1640.map ([[4], [0, 6], [1, 2], [3, 5, 7]] :: ·) ++
  out1641.map ([[4], [0, 6], [1], [2, 3, 5, 7]] :: ·) ++
  out1642.map ([[4], [0], [6], [1, 2, 3, 5, 7]] :: ·) ++
  out1643.map ([[4], [0, 6], [1, 2, 3, 5, 7]] :: ·) ++ [])

theorem checked1644 : fastSearch 7 10 [4, 0, 6, 1, 2, 3, 5, 7] = out1644 :=
  (fastSearch_step 7 9 [4, 0, 6, 1, 2, 3, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [4, 0, 6, 1, 2, 3, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 9 (afterEvent e)).map (e :: ·)) next1644).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[4], [0, 6], [1, 2], [3], [5], [7]] :: ·)) checked1633)
      (congrArg₂ List.append (congrArg (List.map ([[4], [0, 6], [1], [2, 3], [5], [7]] :: ·)) checked1634)
      (congrArg₂ List.append (congrArg (List.map ([[4], [0], [6], [1, 2, 3], [5], [7]] :: ·)) checked1635)
      (congrArg₂ List.append (congrArg (List.map ([[4], [0, 6], [1], [2], [3, 5], [7]] :: ·)) checked1636)
      (congrArg₂ List.append (congrArg (List.map ([[4], [0], [6], [1, 2], [3, 5], [7]] :: ·)) checked1637)
      (congrArg₂ List.append (congrArg (List.map ([[4], [0], [6], [1], [2, 3, 5], [7]] :: ·)) checked1638)
      (congrArg₂ List.append (congrArg (List.map ([[4], [0], [6], [1, 2, 3], [5, 7]] :: ·)) checked1639)
      (congrArg₂ List.append (congrArg (List.map ([[4], [0, 6], [1, 2], [3, 5, 7]] :: ·)) checked1640)
      (congrArg₂ List.append (congrArg (List.map ([[4], [0, 6], [1], [2, 3, 5, 7]] :: ·)) checked1641)
      (congrArg₂ List.append (congrArg (List.map ([[4], [0], [6], [1, 2, 3, 5, 7]] :: ·)) checked1642)
      (congrArg₂ List.append (congrArg (List.map ([[4], [0, 6], [1, 2, 3, 5, 7]] :: ·)) checked1643)
      (rfl : ([] : List Schedule) = []))))))))))))))

def out1655 : List Schedule := [] ++ (out1648.map ([[0, 4, 6], [1], [2], [5], [3], [7]] :: ·) ++
  out1637.map ([[0, 4], [6], [1, 2], [5], [3], [7]] :: ·) ++
  out1649.map ([[0], [4, 6], [1, 2], [5], [3], [7]] :: ·) ++
  out1650.map ([[0, 4], [6], [1], [2, 5], [3], [7]] :: ·) ++
  out1651.map ([[0], [4, 6], [1], [2, 5], [3], [7]] :: ·) ++
  out606.map ([[0], [4], [6], [1, 2, 5], [3], [7]] :: ·) ++
  out1652.map ([[0, 4, 6], [1, 2, 5], [3], [7]] :: ·) ++
  out1653.map ([[0, 4, 6], [1], [2], [5], [3, 7]] :: ·) ++
  out611.map ([[0], [4], [6], [1, 2, 5], [3, 7]] :: ·) ++
  out1654.map ([[0, 4, 6], [1, 2, 5], [3, 7]] :: ·) ++ [])

theorem checked1655 : fastSearch 7 10 [0, 4, 6, 1, 2, 5, 3, 7] = out1655 :=
  (fastSearch_step 7 9 [0, 4, 6, 1, 2, 5, 3, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 4, 6, 1, 2, 5, 3, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 9 (afterEvent e)).map (e :: ·)) next1655).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4, 6], [1], [2], [5], [3], [7]] :: ·)) checked1648)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [6], [1, 2], [5], [3], [7]] :: ·)) checked1637)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4, 6], [1, 2], [5], [3], [7]] :: ·)) checked1649)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [6], [1], [2, 5], [3], [7]] :: ·)) checked1650)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4, 6], [1], [2, 5], [3], [7]] :: ·)) checked1651)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [6], [1, 2, 5], [3], [7]] :: ·)) checked606)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4, 6], [1, 2, 5], [3], [7]] :: ·)) checked1652)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4, 6], [1], [2], [5], [3, 7]] :: ·)) checked1653)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [6], [1, 2, 5], [3, 7]] :: ·)) checked611)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4, 6], [1, 2, 5], [3, 7]] :: ·)) checked1654)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out1663 : List Schedule := [] ++ (out1644.map ([[0, 4], [1, 6], [2], [3], [5], [7]] :: ·) ++
  out1645.map ([[0, 4], [1], [6], [2, 3], [5], [7]] :: ·) ++
  out1646.map ([[0], [4], [1, 6], [2, 3], [5], [7]] :: ·) ++
  out1647.map ([[0, 4], [1], [6], [2], [3, 5], [7]] :: ·) ++
  out1655.map ([[0], [4], [1, 6], [2], [3, 5], [7]] :: ·) ++
  out1656.map ([[0], [4], [1], [6], [2, 3, 5], [7]] :: ·) ++
  out1657.map ([[0, 4], [1, 6], [2, 3, 5], [7]] :: ·) ++
  out1658.map ([[0, 4], [1, 6], [2, 3], [5, 7]] :: ·) ++
  out1659.map ([[0, 4], [1, 6], [2], [3, 5, 7]] :: ·) ++
  out1660.map ([[0, 4], [1], [6], [2, 3, 5, 7]] :: ·) ++
  out1661.map ([[0], [4], [1, 6], [2, 3, 5, 7]] :: ·) ++
  out1662.map ([[0, 4], [1, 6], [2, 3, 5, 7]] :: ·) ++ [])

theorem checked1663 : fastSearch 7 11 [0, 4, 1, 6, 2, 3, 5, 7] = out1663 :=
  (fastSearch_step 7 10 [0, 4, 1, 6, 2, 3, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 4, 1, 6, 2, 3, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next1663).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [1, 6], [2], [3], [5], [7]] :: ·)) checked1644)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [1], [6], [2, 3], [5], [7]] :: ·)) checked1645)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [1, 6], [2, 3], [5], [7]] :: ·)) checked1646)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [1], [6], [2], [3, 5], [7]] :: ·)) checked1647)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [1, 6], [2], [3, 5], [7]] :: ·)) checked1655)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [1], [6], [2, 3, 5], [7]] :: ·)) checked1656)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [1, 6], [2, 3, 5], [7]] :: ·)) checked1657)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [1, 6], [2, 3], [5, 7]] :: ·)) checked1658)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [1, 6], [2], [3, 5, 7]] :: ·)) checked1659)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [1], [6], [2, 3, 5, 7]] :: ·)) checked1660)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [1, 6], [2, 3, 5, 7]] :: ·)) checked1661)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [1, 6], [2, 3, 5, 7]] :: ·)) checked1662)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out1666 : List Schedule := [] ++ (out584.map ([[0, 4], [1, 2], [6], [5], [3], [7]] :: ·) ++
  out1647.map ([[0, 4], [1], [2, 6], [5], [3], [7]] :: ·) ++
  out1664.map ([[0], [4], [1, 2, 6], [5], [3], [7]] :: ·) ++
  out1665.map ([[0], [4], [1, 2, 6], [5], [3, 7]] :: ·) ++ [])

theorem checked1666 : fastSearch 7 11 [0, 4, 1, 2, 6, 5, 3, 7] = out1666 :=
  (fastSearch_step 7 10 [0, 4, 1, 2, 6, 5, 3, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 4, 1, 2, 6, 5, 3, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next1666).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [1, 2], [6], [5], [3], [7]] :: ·)) checked584)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [1], [2, 6], [5], [3], [7]] :: ·)) checked1647)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [1, 2, 6], [5], [3], [7]] :: ·)) checked1664)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [1, 2, 6], [5], [3, 7]] :: ·)) checked1665)
      (rfl : ([] : List Schedule) = [])))))))

def out1677 : List Schedule := [] ++ (out1667.map ([[0, 1, 4], [6], [2], [5], [3], [7]] :: ·) ++
  out1624.map ([[0, 1], [4, 6], [2], [5], [3], [7]] :: ·) ++
  out1668.map ([[0], [1, 4, 6], [2], [5], [3], [7]] :: ·) ++
  out1669.map ([[0, 1], [4], [6], [2, 5], [3], [7]] :: ·) ++
  out1670.map ([[0], [1, 4], [6], [2, 5], [3], [7]] :: ·) ++
  out1671.map ([[0], [1], [4, 6], [2, 5], [3], [7]] :: ·) ++
  out1672.map ([[0, 1, 4], [6], [2], [5], [3, 7]] :: ·) ++
  out1673.map ([[0], [1, 4, 6], [2], [5], [3, 7]] :: ·) ++
  out1674.map ([[0, 1, 4, 6], [2], [5], [3, 7]] :: ·) ++
  out1675.map ([[0, 1], [4, 6], [2, 5], [3, 7]] :: ·) ++
  out1676.map ([[0, 1, 4, 6], [2, 5], [3, 7]] :: ·) ++ [])

theorem checked1677 : fastSearch 7 11 [0, 1, 4, 6, 2, 5, 3, 7] = out1677 :=
  (fastSearch_step 7 10 [0, 1, 4, 6, 2, 5, 3, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 4, 6, 2, 5, 3, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next1677).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [6], [2], [5], [3], [7]] :: ·)) checked1667)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [4, 6], [2], [5], [3], [7]] :: ·)) checked1624)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4, 6], [2], [5], [3], [7]] :: ·)) checked1668)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [4], [6], [2, 5], [3], [7]] :: ·)) checked1669)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4], [6], [2, 5], [3], [7]] :: ·)) checked1670)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4, 6], [2, 5], [3], [7]] :: ·)) checked1671)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [6], [2], [5], [3, 7]] :: ·)) checked1672)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4, 6], [2], [5], [3, 7]] :: ·)) checked1673)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4, 6], [2], [5], [3, 7]] :: ·)) checked1674)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [4, 6], [2, 5], [3, 7]] :: ·)) checked1675)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4, 6], [2, 5], [3, 7]] :: ·)) checked1676)
      (rfl : ([] : List Schedule) = []))))))))))))))

def out1684 : List Schedule := [] ++ (out1621.map ([[0, 1, 4], [2], [6], [3], [5], [7]] :: ·) ++
  out1632.map ([[0, 1], [4], [2, 6], [3], [5], [7]] :: ·) ++
  out1663.map ([[0], [1, 4], [2, 6], [3], [5], [7]] :: ·) ++
  out1586.map ([[0, 1], [4], [2], [6], [3, 5], [7]] :: ·) ++
  out1666.map ([[0], [1, 4], [2], [6], [3, 5], [7]] :: ·) ++
  out1677.map ([[0], [1], [4], [2, 6], [3, 5], [7]] :: ·) ++
  out1678.map ([[0, 1, 4], [2, 6], [3, 5], [7]] :: ·) ++
  out1679.map ([[0, 1, 4], [2], [6], [3], [5, 7]] :: ·) ++
  out1680.map ([[0, 1, 4], [2], [6], [3, 5, 7]] :: ·) ++
  out1681.map ([[0, 1], [4], [2, 6], [3, 5, 7]] :: ·) ++
  out1682.map ([[0], [1, 4], [2, 6], [3, 5, 7]] :: ·) ++
  out1683.map ([[0, 1, 4], [2, 6], [3, 5, 7]] :: ·) ++ [])

theorem checked1684 : fastSearch 7 12 [0, 1, 4, 2, 6, 3, 5, 7] = out1684 :=
  (fastSearch_step 7 11 [0, 1, 4, 2, 6, 3, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 4, 2, 6, 3, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 11 (afterEvent e)).map (e :: ·)) next1684).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [2], [6], [3], [5], [7]] :: ·)) checked1621)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [4], [2, 6], [3], [5], [7]] :: ·)) checked1632)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4], [2, 6], [3], [5], [7]] :: ·)) checked1663)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [4], [2], [6], [3, 5], [7]] :: ·)) checked1586)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4], [2], [6], [3, 5], [7]] :: ·)) checked1666)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4], [2, 6], [3, 5], [7]] :: ·)) checked1677)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [2, 6], [3, 5], [7]] :: ·)) checked1678)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [2], [6], [3], [5, 7]] :: ·)) checked1679)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [2], [6], [3, 5, 7]] :: ·)) checked1680)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [4], [2, 6], [3, 5, 7]] :: ·)) checked1681)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4], [2, 6], [3, 5, 7]] :: ·)) checked1682)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [2, 6], [3, 5, 7]] :: ·)) checked1683)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out1690 : List Schedule := [] ++ (out37.map ([[0, 1, 2], [4], [3], [6], [5], [7]] :: ·) ++
  out463.map ([[0, 1], [2, 4], [3], [6], [5], [7]] :: ·) ++
  out1573.map ([[0], [1, 2, 4], [3], [6], [5], [7]] :: ·) ++
  out1595.map ([[0, 1], [2], [4], [3, 6], [5], [7]] :: ·) ++
  out1620.map ([[0], [1, 2], [4], [3, 6], [5], [7]] :: ·) ++
  out1684.map ([[0], [1], [2, 4], [3, 6], [5], [7]] :: ·) ++
  out1685.map ([[0, 1, 2], [4], [3], [6], [5, 7]] :: ·) ++
  out1686.map ([[0], [1, 2, 4], [3], [6], [5, 7]] :: ·) ++
  out1687.map ([[0, 1, 2, 4], [3], [6], [5, 7]] :: ·) ++
  out1688.map ([[0, 1], [2, 4], [3, 6], [5, 7]] :: ·) ++
  out1689.map ([[0, 1, 2, 4], [3, 6], [5, 7]] :: ·) ++ [])

theorem checked1690 : fastSearch 7 13 [0, 1, 2, 4, 3, 6, 5, 7] = out1690 :=
  (fastSearch_step 7 12 [0, 1, 2, 4, 3, 6, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 2, 4, 3, 6, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 12 (afterEvent e)).map (e :: ·)) next1690).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [4], [3], [6], [5], [7]] :: ·)) checked37)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2, 4], [3], [6], [5], [7]] :: ·)) checked463)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 4], [3], [6], [5], [7]] :: ·)) checked1573)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2], [4], [3, 6], [5], [7]] :: ·)) checked1595)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2], [4], [3, 6], [5], [7]] :: ·)) checked1620)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 4], [3, 6], [5], [7]] :: ·)) checked1684)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [4], [3], [6], [5, 7]] :: ·)) checked1685)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 4], [3], [6], [5, 7]] :: ·)) checked1686)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 4], [3], [6], [5, 7]] :: ·)) checked1687)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2, 4], [3, 6], [5, 7]] :: ·)) checked1688)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 4], [3, 6], [5, 7]] :: ·)) checked1689)
      (rfl : ([] : List Schedule) = []))))))))))))))

def out1695 : List Schedule := [] ++ (out1691.map ([[2], [1, 4], [0, 6], [3], [5], [7]] :: ·) ++
  out1692.map ([[2], [1, 4], [0], [6], [3, 5], [7]] :: ·) ++
  out1693.map ([[2], [1], [4], [0, 6], [3, 5], [7]] :: ·) ++
  out1694.map ([[2], [1, 4], [0, 6], [3, 5, 7]] :: ·) ++ [])

theorem checked1695 : fastSearch 7 12 [2, 1, 4, 0, 6, 3, 5, 7] = out1695 :=
  (fastSearch_step 7 11 [2, 1, 4, 0, 6, 3, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [2, 1, 4, 0, 6, 3, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 11 (afterEvent e)).map (e :: ·)) next1695).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1, 4], [0, 6], [3], [5], [7]] :: ·)) checked1691)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1, 4], [0], [6], [3, 5], [7]] :: ·)) checked1692)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1], [4], [0, 6], [3, 5], [7]] :: ·)) checked1693)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1, 4], [0, 6], [3, 5, 7]] :: ·)) checked1694)
      (rfl : ([] : List Schedule) = [])))))))

def out1696 : List Schedule := [] ++ (out1695.map ([[2], [1], [0, 4], [3, 6], [5], [7]] :: ·) ++ [])

theorem checked1696 : fastSearch 7 13 [2, 1, 0, 4, 3, 6, 5, 7] = out1696 :=
  (fastSearch_step 7 12 [2, 1, 0, 4, 3, 6, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [2, 1, 0, 4, 3, 6, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 12 (afterEvent e)).map (e :: ·)) next1696).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1], [0, 4], [3, 6], [5], [7]] :: ·)) checked1695)
      (rfl : ([] : List Schedule) = []))))

def out1709 : List Schedule := [] ++ (out1697.map ([[1, 4], [0, 3], [6], [2], [5], [7]] :: ·) ++
  out1698.map ([[1, 4], [0], [3, 6], [2], [5], [7]] :: ·) ++
  out1699.map ([[1], [4], [0, 3, 6], [2], [5], [7]] :: ·) ++
  out1700.map ([[1, 4], [0], [3], [6], [2, 5], [7]] :: ·) ++
  out1701.map ([[1], [4], [0, 3], [6], [2, 5], [7]] :: ·) ++
  out1702.map ([[1], [4], [0], [3, 6], [2, 5], [7]] :: ·) ++
  out1703.map ([[1, 4], [0, 3, 6], [2, 5], [7]] :: ·) ++
  out1704.map ([[1], [4], [0, 3, 6], [2], [5, 7]] :: ·) ++
  out1705.map ([[1, 4], [0, 3], [6], [2, 5, 7]] :: ·) ++
  out1706.map ([[1, 4], [0], [3, 6], [2, 5, 7]] :: ·) ++
  out1707.map ([[1], [4], [0, 3, 6], [2, 5, 7]] :: ·) ++
  out1708.map ([[1, 4], [0, 3, 6], [2, 5, 7]] :: ·) ++ [])

theorem checked1709 : fastSearch 7 12 [1, 4, 0, 3, 6, 2, 5, 7] = out1709 :=
  (fastSearch_step 7 11 [1, 4, 0, 3, 6, 2, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 4, 0, 3, 6, 2, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 11 (afterEvent e)).map (e :: ·)) next1709).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0, 3], [6], [2], [5], [7]] :: ·)) checked1697)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0], [3, 6], [2], [5], [7]] :: ·)) checked1698)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0, 3, 6], [2], [5], [7]] :: ·)) checked1699)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0], [3], [6], [2, 5], [7]] :: ·)) checked1700)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0, 3], [6], [2, 5], [7]] :: ·)) checked1701)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0], [3, 6], [2, 5], [7]] :: ·)) checked1702)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0, 3, 6], [2, 5], [7]] :: ·)) checked1703)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0, 3, 6], [2], [5, 7]] :: ·)) checked1704)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0, 3], [6], [2, 5, 7]] :: ·)) checked1705)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0], [3, 6], [2, 5, 7]] :: ·)) checked1706)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0, 3, 6], [2, 5, 7]] :: ·)) checked1707)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0, 3, 6], [2, 5, 7]] :: ·)) checked1708)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out1710 : List Schedule := [] ++ (out1709.map ([[1], [0, 4], [3], [2, 6], [5], [7]] :: ·) ++ [])

theorem checked1710 : fastSearch 7 13 [1, 0, 4, 3, 2, 6, 5, 7] = out1710 :=
  (fastSearch_step 7 12 [1, 0, 4, 3, 2, 6, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 4, 3, 2, 6, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 12 (afterEvent e)).map (e :: ·)) next1710).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 4], [3], [2, 6], [5], [7]] :: ·)) checked1709)
      (rfl : ([] : List Schedule) = []))))

def out1714 : List Schedule := [] ++ (out1711.map ([[1], [0, 2, 6], [3], [5], [4], [7]] :: ·) ++
  out815.map ([[1], [0, 2], [6], [3, 5], [4], [7]] :: ·) ++
  out1712.map ([[1], [0], [2, 6], [3, 5], [4], [7]] :: ·) ++
  out1713.map ([[1], [0, 2, 6], [3], [5], [4, 7]] :: ·) ++ [])

theorem checked1714 : fastSearch 7 12 [1, 0, 2, 6, 3, 5, 4, 7] = out1714 :=
  (fastSearch_step 7 11 [1, 0, 2, 6, 3, 5, 4, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 2, 6, 3, 5, 4, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 11 (afterEvent e)).map (e :: ·)) next1714).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2, 6], [3], [5], [4], [7]] :: ·)) checked1711)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2], [6], [3, 5], [4], [7]] :: ·)) checked815)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [2, 6], [3, 5], [4], [7]] :: ·)) checked1712)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2, 6], [3], [5], [4, 7]] :: ·)) checked1713)
      (rfl : ([] : List Schedule) = [])))))))

def out1726 : List Schedule := [] ++ (out1716.map ([[0, 2, 6], [1], [5], [3], [4], [7]] :: ·) ++
  out991.map ([[0, 2], [6], [1, 5], [3], [4], [7]] :: ·) ++
  out1717.map ([[0], [2, 6], [1, 5], [3], [4], [7]] :: ·) ++
  out1718.map ([[0, 2], [6], [1], [5], [3, 4], [7]] :: ·) ++
  out1719.map ([[0], [2, 6], [1], [5], [3, 4], [7]] :: ·) ++
  out1720.map ([[0], [2], [6], [1, 5], [3, 4], [7]] :: ·) ++
  out1721.map ([[0, 2, 6], [1, 5], [3, 4], [7]] :: ·) ++
  out1722.map ([[0, 2, 6], [1], [5], [3], [4, 7]] :: ·) ++
  out1723.map ([[0, 2, 6], [1], [5], [3, 4, 7]] :: ·) ++
  out998.map ([[0, 2], [6], [1, 5], [3, 4, 7]] :: ·) ++
  out1724.map ([[0], [2, 6], [1, 5], [3, 4, 7]] :: ·) ++
  out1725.map ([[0, 2, 6], [1, 5], [3, 4, 7]] :: ·) ++ [])

theorem checked1726 : fastSearch 7 11 [0, 2, 6, 1, 5, 3, 4, 7] = out1726 :=
  (fastSearch_step 7 10 [0, 2, 6, 1, 5, 3, 4, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 6, 1, 5, 3, 4, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next1726).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 6], [1], [5], [3], [4], [7]] :: ·)) checked1716)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [6], [1, 5], [3], [4], [7]] :: ·)) checked991)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 6], [1, 5], [3], [4], [7]] :: ·)) checked1717)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [6], [1], [5], [3, 4], [7]] :: ·)) checked1718)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 6], [1], [5], [3, 4], [7]] :: ·)) checked1719)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [6], [1, 5], [3, 4], [7]] :: ·)) checked1720)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 6], [1, 5], [3, 4], [7]] :: ·)) checked1721)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 6], [1], [5], [3], [4, 7]] :: ·)) checked1722)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 6], [1], [5], [3, 4, 7]] :: ·)) checked1723)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [6], [1, 5], [3, 4, 7]] :: ·)) checked998)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 6], [1, 5], [3, 4, 7]] :: ·)) checked1724)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 6], [1, 5], [3, 4, 7]] :: ·)) checked1725)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out1728 : List Schedule := [] ++ (out1715.map ([[0, 2], [1, 6], [3], [5], [4], [7]] :: ·) ++
  out969.map ([[0, 2], [1], [6], [3, 5], [4], [7]] :: ·) ++
  out1726.map ([[0], [2], [1, 6], [3, 5], [4], [7]] :: ·) ++
  out1727.map ([[0, 2], [1, 6], [3, 5], [4, 7]] :: ·) ++ [])

theorem checked1728 : fastSearch 7 12 [0, 2, 1, 6, 3, 5, 4, 7] = out1728 :=
  (fastSearch_step 7 11 [0, 2, 1, 6, 3, 5, 4, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 1, 6, 3, 5, 4, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 11 (afterEvent e)).map (e :: ·)) next1728).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1, 6], [3], [5], [4], [7]] :: ·)) checked1715)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1], [6], [3, 5], [4], [7]] :: ·)) checked969)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 6], [3, 5], [4], [7]] :: ·)) checked1726)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1, 6], [3, 5], [4, 7]] :: ·)) checked1727)
      (rfl : ([] : List Schedule) = [])))))))

def out1733 : List Schedule := [] ++ (out1729.map ([[0, 1, 6], [3], [2], [5], [4], [7]] :: ·) ++
  out1730.map ([[0, 1], [6], [3], [2, 5], [4], [7]] :: ·) ++
  out1731.map ([[0], [1, 6], [3], [2, 5], [4], [7]] :: ·) ++
  out1732.map ([[0, 1, 6], [3], [2], [5], [4, 7]] :: ·) ++ [])

theorem checked1733 : fastSearch 7 12 [0, 1, 6, 3, 2, 5, 4, 7] = out1733 :=
  (fastSearch_step 7 11 [0, 1, 6, 3, 2, 5, 4, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 6, 3, 2, 5, 4, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 11 (afterEvent e)).map (e :: ·)) next1733).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 6], [3], [2], [5], [4], [7]] :: ·)) checked1729)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [6], [3], [2, 5], [4], [7]] :: ·)) checked1730)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 6], [3], [2, 5], [4], [7]] :: ·)) checked1731)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 6], [3], [2], [5], [4, 7]] :: ·)) checked1732)
      (rfl : ([] : List Schedule) = [])))))))

def out1741 : List Schedule := [] ++ (out38.map ([[0, 1, 2], [3], [6], [5], [4], [7]] :: ·) ++
  out213.map ([[0, 1], [2, 3], [6], [5], [4], [7]] :: ·) ++
  out267.map ([[0], [1, 2, 3], [6], [5], [4], [7]] :: ·) ++
  out1714.map ([[0, 1], [2], [3, 6], [5], [4], [7]] :: ·) ++
  out1728.map ([[0], [1, 2], [3, 6], [5], [4], [7]] :: ·) ++
  out1733.map ([[0], [1], [2, 3, 6], [5], [4], [7]] :: ·) ++
  out1734.map ([[0, 1, 2, 3, 6], [5], [4], [7]] :: ·) ++
  out1735.map ([[0, 1, 2], [3], [6], [5], [4, 7]] :: ·) ++
  out1736.map ([[0], [1, 2, 3], [6], [5], [4, 7]] :: ·) ++
  out1737.map ([[0, 1, 2, 3], [6], [5], [4, 7]] :: ·) ++
  out1738.map ([[0], [1], [2, 3, 6], [5], [4, 7]] :: ·) ++
  out1739.map ([[0], [1, 2, 3, 6], [5], [4, 7]] :: ·) ++
  out1740.map ([[0, 1, 2, 3, 6], [5], [4, 7]] :: ·) ++ [])

theorem checked1741 : fastSearch 7 13 [0, 1, 2, 3, 6, 5, 4, 7] = out1741 :=
  (fastSearch_step 7 12 [0, 1, 2, 3, 6, 5, 4, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 2, 3, 6, 5, 4, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 12 (afterEvent e)).map (e :: ·)) next1741).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [3], [6], [5], [4], [7]] :: ·)) checked38)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2, 3], [6], [5], [4], [7]] :: ·)) checked213)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 3], [6], [5], [4], [7]] :: ·)) checked267)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2], [3, 6], [5], [4], [7]] :: ·)) checked1714)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2], [3, 6], [5], [4], [7]] :: ·)) checked1728)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 3, 6], [5], [4], [7]] :: ·)) checked1733)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3, 6], [5], [4], [7]] :: ·)) checked1734)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [3], [6], [5], [4, 7]] :: ·)) checked1735)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 3], [6], [5], [4, 7]] :: ·)) checked1736)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3], [6], [5], [4, 7]] :: ·)) checked1737)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 3, 6], [5], [4, 7]] :: ·)) checked1738)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 3, 6], [5], [4, 7]] :: ·)) checked1739)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3, 6], [5], [4, 7]] :: ·)) checked1740)
      (rfl : ([] : List Schedule) = []))))))))))))))))

def out1747 : List Schedule := [] ++ (out1743.map ([[1, 3], [0, 6], [2], [5], [4], [7]] :: ·) ++
  out1744.map ([[1, 3], [0], [6], [2, 5], [4], [7]] :: ·) ++
  out1745.map ([[1], [3], [0, 6], [2, 5], [4], [7]] :: ·) ++
  out1746.map ([[1, 3], [0, 6], [2, 5], [4, 7]] :: ·) ++ [])

theorem checked1747 : fastSearch 7 12 [1, 3, 0, 6, 2, 5, 4, 7] = out1747 :=
  (fastSearch_step 7 11 [1, 3, 0, 6, 2, 5, 4, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 3, 0, 6, 2, 5, 4, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 11 (afterEvent e)).map (e :: ·)) next1747).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0, 6], [2], [5], [4], [7]] :: ·)) checked1743)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0], [6], [2, 5], [4], [7]] :: ·)) checked1744)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0, 6], [2, 5], [4], [7]] :: ·)) checked1745)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0, 6], [2, 5], [4, 7]] :: ·)) checked1746)
      (rfl : ([] : List Schedule) = [])))))))

def out1748 : List Schedule := [] ++ (out1747.map ([[1], [0, 3], [2, 6], [5], [4], [7]] :: ·) ++ [])

theorem checked1748 : fastSearch 7 13 [1, 0, 3, 2, 6, 5, 4, 7] = out1748 :=
  (fastSearch_step 7 12 [1, 0, 3, 2, 6, 5, 4, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 3, 2, 6, 5, 4, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 12 (afterEvent e)).map (e :: ·)) next1748).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3], [2, 6], [5], [4], [7]] :: ·)) checked1747)
      (rfl : ([] : List Schedule) = []))))

def out1794 : List Schedule := [] ++ (out47.map ([[0, 1, 2], [3], [4], [5], [6], [7]] :: ·) ++
  out219.map ([[0, 1], [2, 3], [4], [5], [6], [7]] :: ·) ++
  out273.map ([[0], [1, 2, 3], [4], [5], [6], [7]] :: ·) ++
  out471.map ([[0, 1], [2], [3, 4], [5], [6], [7]] :: ·) ++
  out671.map ([[0], [1, 2], [3, 4], [5], [6], [7]] :: ·) ++
  out733.map ([[0], [1], [2, 3, 4], [5], [6], [7]] :: ·) ++
  out734.map ([[0, 1, 2, 3, 4], [5], [6], [7]] :: ·) ++
  out863.map ([[0, 1], [2], [3], [4, 5], [6], [7]] :: ·) ++
  out1044.map ([[0], [1, 2], [3], [4, 5], [6], [7]] :: ·) ++
  out1205.map ([[0], [1], [2, 3], [4, 5], [6], [7]] :: ·) ++
  out1253.map ([[0], [1], [2], [3, 4, 5], [6], [7]] :: ·) ++
  out1254.map ([[0, 1, 2], [3, 4, 5], [6], [7]] :: ·) ++
  out1255.map ([[0], [1, 2, 3, 4, 5], [6], [7]] :: ·) ++
  out1256.map ([[0, 1, 2, 3, 4, 5], [6], [7]] :: ·) ++
  out1333.map ([[0, 1], [2], [3], [4], [5, 6], [7]] :: ·) ++
  out1451.map ([[0], [1, 2], [3], [4], [5, 6], [7]] :: ·) ++
  out1568.map ([[0], [1], [2, 3], [4], [5, 6], [7]] :: ·) ++
  out1690.map ([[0], [1], [2], [3, 4], [5, 6], [7]] :: ·) ++
  out1696.map ([[0, 1, 2], [3, 4], [5, 6], [7]] :: ·) ++
  out1710.map ([[0, 1], [2, 3, 4], [5, 6], [7]] :: ·) ++
  out1741.map ([[0], [1], [2], [3], [4, 5, 6], [7]] :: ·) ++
  out1742.map ([[0, 1, 2], [3], [4, 5, 6], [7]] :: ·) ++
  out1748.map ([[0, 1], [2, 3], [4, 5, 6], [7]] :: ·) ++
  out1749.map ([[0], [1, 2, 3], [4, 5, 6], [7]] :: ·) ++
  out1750.map ([[0, 1, 2, 3], [4, 5, 6], [7]] :: ·) ++
  out1751.map ([[0, 1, 2], [3, 4, 5, 6], [7]] :: ·) ++
  out1752.map ([[0], [1], [2, 3, 4, 5, 6], [7]] :: ·) ++
  out1753.map ([[0], [1, 2, 3, 4, 5, 6], [7]] :: ·) ++
  out1754.map ([[0, 1, 2, 3, 4, 5, 6], [7]] :: ·) ++
  out1755.map ([[0, 1, 2], [3], [4], [5], [6, 7]] :: ·) ++
  out1756.map ([[0], [1, 2, 3], [4], [5], [6, 7]] :: ·) ++
  out1757.map ([[0, 1, 2, 3], [4], [5], [6, 7]] :: ·) ++
  out1758.map ([[0], [1], [2, 3, 4], [5], [6, 7]] :: ·) ++
  out1759.map ([[0], [1, 2, 3, 4], [5], [6, 7]] :: ·) ++
  out1760.map ([[0, 1, 2, 3, 4], [5], [6, 7]] :: ·) ++
  out1761.map ([[0, 1], [2, 3], [4, 5], [6, 7]] :: ·) ++
  out1762.map ([[0, 1, 2, 3], [4, 5], [6, 7]] :: ·) ++
  out1763.map ([[0], [1], [2], [3, 4, 5], [6, 7]] :: ·) ++
  out1764.map ([[0, 1, 2], [3, 4, 5], [6, 7]] :: ·) ++
  out1765.map ([[0], [1], [2, 3, 4, 5], [6, 7]] :: ·) ++
  out1766.map ([[0, 1], [2, 3, 4, 5], [6, 7]] :: ·) ++
  out1767.map ([[0], [1, 2, 3, 4, 5], [6, 7]] :: ·) ++
  out1768.map ([[0, 1, 2, 3, 4, 5], [6, 7]] :: ·) ++
  out1769.map ([[0, 1, 2], [3], [4], [5, 6, 7]] :: ·) ++
  out1770.map ([[0, 1], [2, 3], [4], [5, 6, 7]] :: ·) ++
  out1771.map ([[0], [1, 2, 3], [4], [5, 6, 7]] :: ·) ++
  out1772.map ([[0, 1, 2, 3], [4], [5, 6, 7]] :: ·) ++
  out1773.map ([[0, 1], [2], [3, 4], [5, 6, 7]] :: ·) ++
  out1774.map ([[0], [1, 2], [3, 4], [5, 6, 7]] :: ·) ++
  out1775.map ([[0, 1, 2], [3, 4], [5, 6, 7]] :: ·) ++
  out1776.map ([[0], [1], [2, 3, 4], [5, 6, 7]] :: ·) ++
  out1777.map ([[0, 1], [2, 3, 4], [5, 6, 7]] :: ·) ++
  out1778.map ([[0], [1, 2, 3, 4], [5, 6, 7]] :: ·) ++
  out1779.map ([[0, 1, 2, 3, 4], [5, 6, 7]] :: ·) ++
  out1780.map ([[0, 1], [2], [3], [4, 5, 6, 7]] :: ·) ++
  out1781.map ([[0], [1, 2], [3], [4, 5, 6, 7]] :: ·) ++
  out1782.map ([[0, 1, 2], [3], [4, 5, 6, 7]] :: ·) ++
  out1783.map ([[0], [1], [2, 3], [4, 5, 6, 7]] :: ·) ++
  out1784.map ([[0, 1], [2, 3], [4, 5, 6, 7]] :: ·) ++
  out1785.map ([[0], [1, 2, 3], [4, 5, 6, 7]] :: ·) ++
  out1786.map ([[0, 1, 2, 3], [4, 5, 6, 7]] :: ·) ++
  out1787.map ([[0], [1], [2], [3, 4, 5, 6, 7]] :: ·) ++
  out1788.map ([[0, 1], [2], [3, 4, 5, 6, 7]] :: ·) ++
  out1789.map ([[0], [1, 2], [3, 4, 5, 6, 7]] :: ·) ++
  out1790.map ([[0, 1, 2], [3, 4, 5, 6, 7]] :: ·) ++
  out1791.map ([[0], [1], [2, 3, 4, 5, 6, 7]] :: ·) ++
  out1792.map ([[0, 1], [2, 3, 4, 5, 6, 7]] :: ·) ++
  out1793.map ([[0], [1, 2, 3, 4, 5, 6, 7]] :: ·) ++ [])

theorem checked1794 : fastSearch 7 14 (List.range 8) = out1794 :=
  (fastSearch_step 7 13 (List.range 8)).trans (
    (congrArg (fun evs : List Event =>
      (if (List.range 8) = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 13 (afterEvent e)).map (e :: ·)) next1794).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [3], [4], [5], [6], [7]] :: ·)) checked47)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2, 3], [4], [5], [6], [7]] :: ·)) checked219)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 3], [4], [5], [6], [7]] :: ·)) checked273)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2], [3, 4], [5], [6], [7]] :: ·)) checked471)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2], [3, 4], [5], [6], [7]] :: ·)) checked671)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 3, 4], [5], [6], [7]] :: ·)) checked733)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3, 4], [5], [6], [7]] :: ·)) checked734)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2], [3], [4, 5], [6], [7]] :: ·)) checked863)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2], [3], [4, 5], [6], [7]] :: ·)) checked1044)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 3], [4, 5], [6], [7]] :: ·)) checked1205)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2], [3, 4, 5], [6], [7]] :: ·)) checked1253)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [3, 4, 5], [6], [7]] :: ·)) checked1254)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 3, 4, 5], [6], [7]] :: ·)) checked1255)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3, 4, 5], [6], [7]] :: ·)) checked1256)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2], [3], [4], [5, 6], [7]] :: ·)) checked1333)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2], [3], [4], [5, 6], [7]] :: ·)) checked1451)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 3], [4], [5, 6], [7]] :: ·)) checked1568)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2], [3, 4], [5, 6], [7]] :: ·)) checked1690)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [3, 4], [5, 6], [7]] :: ·)) checked1696)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2, 3, 4], [5, 6], [7]] :: ·)) checked1710)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2], [3], [4, 5, 6], [7]] :: ·)) checked1741)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [3], [4, 5, 6], [7]] :: ·)) checked1742)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2, 3], [4, 5, 6], [7]] :: ·)) checked1748)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 3], [4, 5, 6], [7]] :: ·)) checked1749)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3], [4, 5, 6], [7]] :: ·)) checked1750)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [3, 4, 5, 6], [7]] :: ·)) checked1751)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 3, 4, 5, 6], [7]] :: ·)) checked1752)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 3, 4, 5, 6], [7]] :: ·)) checked1753)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3, 4, 5, 6], [7]] :: ·)) checked1754)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [3], [4], [5], [6, 7]] :: ·)) checked1755)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 3], [4], [5], [6, 7]] :: ·)) checked1756)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3], [4], [5], [6, 7]] :: ·)) checked1757)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 3, 4], [5], [6, 7]] :: ·)) checked1758)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 3, 4], [5], [6, 7]] :: ·)) checked1759)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3, 4], [5], [6, 7]] :: ·)) checked1760)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2, 3], [4, 5], [6, 7]] :: ·)) checked1761)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3], [4, 5], [6, 7]] :: ·)) checked1762)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2], [3, 4, 5], [6, 7]] :: ·)) checked1763)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [3, 4, 5], [6, 7]] :: ·)) checked1764)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 3, 4, 5], [6, 7]] :: ·)) checked1765)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2, 3, 4, 5], [6, 7]] :: ·)) checked1766)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 3, 4, 5], [6, 7]] :: ·)) checked1767)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3, 4, 5], [6, 7]] :: ·)) checked1768)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [3], [4], [5, 6, 7]] :: ·)) checked1769)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2, 3], [4], [5, 6, 7]] :: ·)) checked1770)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 3], [4], [5, 6, 7]] :: ·)) checked1771)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3], [4], [5, 6, 7]] :: ·)) checked1772)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2], [3, 4], [5, 6, 7]] :: ·)) checked1773)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2], [3, 4], [5, 6, 7]] :: ·)) checked1774)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [3, 4], [5, 6, 7]] :: ·)) checked1775)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 3, 4], [5, 6, 7]] :: ·)) checked1776)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2, 3, 4], [5, 6, 7]] :: ·)) checked1777)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 3, 4], [5, 6, 7]] :: ·)) checked1778)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3, 4], [5, 6, 7]] :: ·)) checked1779)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2], [3], [4, 5, 6, 7]] :: ·)) checked1780)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2], [3], [4, 5, 6, 7]] :: ·)) checked1781)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [3], [4, 5, 6, 7]] :: ·)) checked1782)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 3], [4, 5, 6, 7]] :: ·)) checked1783)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2, 3], [4, 5, 6, 7]] :: ·)) checked1784)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 3], [4, 5, 6, 7]] :: ·)) checked1785)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3], [4, 5, 6, 7]] :: ·)) checked1786)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2], [3, 4, 5, 6, 7]] :: ·)) checked1787)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2], [3, 4, 5, 6, 7]] :: ·)) checked1788)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2], [3, 4, 5, 6, 7]] :: ·)) checked1789)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [3, 4, 5, 6, 7]] :: ·)) checked1790)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 3, 4, 5, 6, 7]] :: ·)) checked1791)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2, 3, 4, 5, 6, 7]] :: ·)) checked1792)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 3, 4, 5, 6, 7]] :: ·)) checked1793)
      (rfl : ([] : List Schedule) = [])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end MarkedDeterminantCoverage7
