/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/TermPaths/Part07
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/TermPaths/Part07.checked1426
   digest: Combine exact sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.TermPaths.Part06

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

def out1426 : List Schedule := [] ++ (out1414.map ([[0], [1, 4], [3, 7], [2], [5], [6]] :: ·) ++
  out1415.map ([[0], [1, 4], [3], [7], [2, 5], [6]] :: ·) ++
  out1416.map ([[0], [1], [4], [3, 7], [2, 5], [6]] :: ·) ++
  out1417.map ([[0, 1, 4], [3, 7], [2, 5], [6]] :: ·) ++
  out1418.map ([[0], [1, 4], [3], [7], [2], [5, 6]] :: ·) ++
  out1419.map ([[0], [1], [4], [3, 7], [2], [5, 6]] :: ·) ++
  out1420.map ([[0, 1, 4], [3, 7], [2], [5, 6]] :: ·) ++
  out1421.map ([[0], [1], [4], [3], [7], [2, 5, 6]] :: ·) ++
  out1422.map ([[0, 1], [4], [3], [7], [2, 5, 6]] :: ·) ++
  out1423.map ([[0, 1, 4], [3], [7], [2, 5, 6]] :: ·) ++
  out1424.map ([[0], [1, 4], [3, 7], [2, 5, 6]] :: ·) ++
  out1425.map ([[0, 1, 4], [3, 7], [2, 5, 6]] :: ·) ++ [])

theorem checked1426 : fastSearch 0 11 [0, 1, 4, 3, 7, 2, 5, 6] = out1426 :=
  (fastSearch_step 0 10 [0, 1, 4, 3, 7, 2, 5, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 4, 3, 7, 2, 5, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next1426).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4], [3, 7], [2], [5], [6]] :: ·)) checked1414)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4], [3], [7], [2, 5], [6]] :: ·)) checked1415)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4], [3, 7], [2, 5], [6]] :: ·)) checked1416)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [3, 7], [2, 5], [6]] :: ·)) checked1417)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4], [3], [7], [2], [5, 6]] :: ·)) checked1418)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4], [3, 7], [2], [5, 6]] :: ·)) checked1419)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [3, 7], [2], [5, 6]] :: ·)) checked1420)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4], [3], [7], [2, 5, 6]] :: ·)) checked1421)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [4], [3], [7], [2, 5, 6]] :: ·)) checked1422)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [3], [7], [2, 5, 6]] :: ·)) checked1423)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4], [3, 7], [2, 5, 6]] :: ·)) checked1424)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [3, 7], [2, 5, 6]] :: ·)) checked1425)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out1438 : List Schedule := [] ++ (out1428.map ([[0], [1, 3, 4], [7], [2], [6], [5]] :: ·) ++
  out1408.map ([[0], [1, 3], [4, 7], [2], [6], [5]] :: ·) ++
  out1429.map ([[0], [1], [3, 4, 7], [2], [6], [5]] :: ·) ++
  out1430.map ([[0, 1], [3, 4, 7], [2], [6], [5]] :: ·) ++
  out1431.map ([[0, 1, 3, 4, 7], [2], [6], [5]] :: ·) ++
  out1432.map ([[0], [1, 3], [4], [7], [2, 6], [5]] :: ·) ++
  out1433.map ([[0], [1], [3, 4], [7], [2, 6], [5]] :: ·) ++
  out1434.map ([[0, 1, 3, 4], [7], [2, 6], [5]] :: ·) ++
  out1435.map ([[0], [1], [3], [4, 7], [2, 6], [5]] :: ·) ++
  out1436.map ([[0, 1, 3], [4, 7], [2, 6], [5]] :: ·) ++
  out1437.map ([[0, 1, 3, 4, 7], [2, 6], [5]] :: ·) ++ [])

theorem checked1438 : fastSearch 0 11 [0, 1, 3, 4, 7, 2, 6, 5] = out1438 :=
  (fastSearch_step 0 10 [0, 1, 3, 4, 7, 2, 6, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 3, 4, 7, 2, 6, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next1438).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3, 4], [7], [2], [6], [5]] :: ·)) checked1428)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3], [4, 7], [2], [6], [5]] :: ·)) checked1408)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3, 4, 7], [2], [6], [5]] :: ·)) checked1429)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [3, 4, 7], [2], [6], [5]] :: ·)) checked1430)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3, 4, 7], [2], [6], [5]] :: ·)) checked1431)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3], [4], [7], [2, 6], [5]] :: ·)) checked1432)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3, 4], [7], [2, 6], [5]] :: ·)) checked1433)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3, 4], [7], [2, 6], [5]] :: ·)) checked1434)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3], [4, 7], [2, 6], [5]] :: ·)) checked1435)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [4, 7], [2, 6], [5]] :: ·)) checked1436)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3, 4, 7], [2, 6], [5]] :: ·)) checked1437)
      (rfl : ([] : List Schedule) = []))))))))))))))

def out1443 : List Schedule := [] ++ (out242.map ([[0], [1, 3, 4], [2], [7], [5], [6]] :: ·) ++
  out1413.map ([[0], [1, 3], [4], [2, 7], [5], [6]] :: ·) ++
  out1426.map ([[0], [1], [3, 4], [2, 7], [5], [6]] :: ·) ++
  out1427.map ([[0, 1, 3, 4], [2, 7], [5], [6]] :: ·) ++
  out945.map ([[0], [1, 3], [4], [2], [7], [5, 6]] :: ·) ++
  out958.map ([[0], [1], [3, 4], [2], [7], [5, 6]] :: ·) ++
  out959.map ([[0, 1, 3, 4], [2], [7], [5, 6]] :: ·) ++
  out1438.map ([[0], [1], [3], [4], [2, 7], [5, 6]] :: ·) ++
  out1439.map ([[0, 1, 3], [4], [2, 7], [5, 6]] :: ·) ++
  out1440.map ([[0, 1], [3, 4], [2, 7], [5, 6]] :: ·) ++
  out1441.map ([[0], [1, 3, 4], [2, 7], [5, 6]] :: ·) ++
  out1442.map ([[0, 1, 3, 4], [2, 7], [5, 6]] :: ·) ++ [])

theorem checked1443 : fastSearch 0 12 [0, 1, 3, 4, 2, 7, 5, 6] = out1443 :=
  (fastSearch_step 0 11 [0, 1, 3, 4, 2, 7, 5, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 3, 4, 2, 7, 5, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 11 (afterEvent e)).map (e :: ·)) next1443).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3, 4], [2], [7], [5], [6]] :: ·)) checked242)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3], [4], [2, 7], [5], [6]] :: ·)) checked1413)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3, 4], [2, 7], [5], [6]] :: ·)) checked1426)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3, 4], [2, 7], [5], [6]] :: ·)) checked1427)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3], [4], [2], [7], [5, 6]] :: ·)) checked945)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3, 4], [2], [7], [5, 6]] :: ·)) checked958)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3, 4], [2], [7], [5, 6]] :: ·)) checked959)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3], [4], [2, 7], [5, 6]] :: ·)) checked1438)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [4], [2, 7], [5, 6]] :: ·)) checked1439)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [3, 4], [2, 7], [5, 6]] :: ·)) checked1440)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3, 4], [2, 7], [5, 6]] :: ·)) checked1441)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3, 4], [2, 7], [5, 6]] :: ·)) checked1442)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out1449 : List Schedule := [] ++ (out1445.map ([[0], [3], [1, 7], [2, 5], [4], [6]] :: ·) ++
  out1446.map ([[0], [3], [1, 7], [2], [5], [4, 6]] :: ·) ++
  out1447.map ([[0], [3], [1], [7], [2, 5], [4, 6]] :: ·) ++
  out1448.map ([[0, 3], [1, 7], [2, 5], [4, 6]] :: ·) ++ [])

theorem checked1449 : fastSearch 0 11 [0, 3, 1, 7, 2, 5, 4, 6] = out1449 :=
  (fastSearch_step 0 10 [0, 3, 1, 7, 2, 5, 4, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 3, 1, 7, 2, 5, 4, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next1449).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1, 7], [2, 5], [4], [6]] :: ·)) checked1445)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1, 7], [2], [5], [4, 6]] :: ·)) checked1446)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1], [7], [2, 5], [4, 6]] :: ·)) checked1447)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1, 7], [2, 5], [4, 6]] :: ·)) checked1448)
      (rfl : ([] : List Schedule) = [])))))))

def out1452 : List Schedule := [] ++ (out1449.map ([[0], [1, 3], [2, 7], [5], [4], [6]] :: ·) ++
  out623.map ([[0], [1, 3], [2], [7], [5], [4, 6]] :: ·) ++
  out1450.map ([[0], [1], [3], [2, 7], [5], [4, 6]] :: ·) ++
  out1451.map ([[0, 1, 3], [2, 7], [5], [4, 6]] :: ·) ++ [])

theorem checked1452 : fastSearch 0 12 [0, 1, 3, 2, 7, 5, 4, 6] = out1452 :=
  (fastSearch_step 0 11 [0, 1, 3, 2, 7, 5, 4, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 3, 2, 7, 5, 4, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 11 (afterEvent e)).map (e :: ·)) next1452).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3], [2, 7], [5], [4], [6]] :: ·)) checked1449)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3], [2], [7], [5], [4, 6]] :: ·)) checked623)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3], [2, 7], [5], [4, 6]] :: ·)) checked1450)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [2, 7], [5], [4, 6]] :: ·)) checked1451)
      (rfl : ([] : List Schedule) = [])))))))

def out1457 : List Schedule := [] ++ (out1371.map ([[0], [1, 3], [2, 4], [5], [7], [6]] :: ·) ++
  out599.map ([[0], [1, 3], [2], [4, 5], [7], [6]] :: ·) ++
  out1389.map ([[0], [1], [3], [2, 4, 5], [7], [6]] :: ·) ++
  out1390.map ([[0, 1], [3], [2, 4, 5], [7], [6]] :: ·) ++
  out1391.map ([[0, 1, 3], [2, 4, 5], [7], [6]] :: ·) ++
  out1403.map ([[0], [1, 3], [2], [4], [5, 7], [6]] :: ·) ++
  out1443.map ([[0], [1], [3], [2, 4], [5, 7], [6]] :: ·) ++
  out1444.map ([[0, 1, 3], [2, 4], [5, 7], [6]] :: ·) ++
  out1452.map ([[0], [1], [3], [2], [4, 5, 7], [6]] :: ·) ++
  out1453.map ([[0, 1], [3], [2], [4, 5, 7], [6]] :: ·) ++
  out1454.map ([[0, 1, 3], [2], [4, 5, 7], [6]] :: ·) ++
  out1455.map ([[0, 1], [3], [2, 4, 5, 7], [6]] :: ·) ++
  out1456.map ([[0, 1, 3], [2, 4, 5, 7], [6]] :: ·) ++ [])

theorem checked1457 : fastSearch 0 13 [0, 1, 3, 2, 4, 5, 7, 6] = out1457 :=
  (fastSearch_step 0 12 [0, 1, 3, 2, 4, 5, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 3, 2, 4, 5, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 12 (afterEvent e)).map (e :: ·)) next1457).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3], [2, 4], [5], [7], [6]] :: ·)) checked1371)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3], [2], [4, 5], [7], [6]] :: ·)) checked599)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3], [2, 4, 5], [7], [6]] :: ·)) checked1389)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [3], [2, 4, 5], [7], [6]] :: ·)) checked1390)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [2, 4, 5], [7], [6]] :: ·)) checked1391)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3], [2], [4], [5, 7], [6]] :: ·)) checked1403)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3], [2, 4], [5, 7], [6]] :: ·)) checked1443)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [2, 4], [5, 7], [6]] :: ·)) checked1444)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3], [2], [4, 5, 7], [6]] :: ·)) checked1452)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [3], [2], [4, 5, 7], [6]] :: ·)) checked1453)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [2], [4, 5, 7], [6]] :: ·)) checked1454)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [3], [2, 4, 5, 7], [6]] :: ·)) checked1455)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [2, 4, 5, 7], [6]] :: ·)) checked1456)
      (rfl : ([] : List Schedule) = []))))))))))))))))

def out1473 : List Schedule := [] ++ (out1461.map ([[0], [4, 5], [1, 2], [7], [3], [6]] :: ·) ++
  out1462.map ([[0], [4, 5], [1], [2, 7], [3], [6]] :: ·) ++
  out1463.map ([[0], [4], [5], [1, 2, 7], [3], [6]] :: ·) ++
  out1464.map ([[0, 4], [5], [1, 2, 7], [3], [6]] :: ·) ++
  out1465.map ([[0, 4, 5], [1, 2, 7], [3], [6]] :: ·) ++
  out1466.map ([[0], [4, 5], [1], [2], [7], [3, 6]] :: ·) ++
  out1467.map ([[0], [4], [5], [1, 2], [7], [3, 6]] :: ·) ++
  out1468.map ([[0, 4, 5], [1, 2], [7], [3, 6]] :: ·) ++
  out1469.map ([[0], [4], [5], [1], [2, 7], [3, 6]] :: ·) ++
  out1470.map ([[0, 4, 5], [1], [2, 7], [3, 6]] :: ·) ++
  out1471.map ([[0], [4, 5], [1, 2, 7], [3, 6]] :: ·) ++
  out1472.map ([[0, 4, 5], [1, 2, 7], [3, 6]] :: ·) ++ [])

theorem checked1473 : fastSearch 0 10 [0, 4, 5, 1, 2, 7, 3, 6] = out1473 :=
  (fastSearch_step 0 9 [0, 4, 5, 1, 2, 7, 3, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 4, 5, 1, 2, 7, 3, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 9 (afterEvent e)).map (e :: ·)) next1473).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4, 5], [1, 2], [7], [3], [6]] :: ·)) checked1461)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4, 5], [1], [2, 7], [3], [6]] :: ·)) checked1462)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [5], [1, 2, 7], [3], [6]] :: ·)) checked1463)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [5], [1, 2, 7], [3], [6]] :: ·)) checked1464)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4, 5], [1, 2, 7], [3], [6]] :: ·)) checked1465)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4, 5], [1], [2], [7], [3, 6]] :: ·)) checked1466)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [5], [1, 2], [7], [3, 6]] :: ·)) checked1467)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4, 5], [1, 2], [7], [3, 6]] :: ·)) checked1468)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [5], [1], [2, 7], [3, 6]] :: ·)) checked1469)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4, 5], [1], [2, 7], [3, 6]] :: ·)) checked1470)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4, 5], [1, 2, 7], [3, 6]] :: ·)) checked1471)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4, 5], [1, 2, 7], [3, 6]] :: ·)) checked1472)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out1475 : List Schedule := [] ++ (out1460.map ([[0], [4], [1, 5], [2, 3], [7], [6]] :: ·) ++
  out1473.map ([[0], [4], [1, 5], [2], [3, 7], [6]] :: ·) ++
  out248.map ([[0], [4], [1], [5], [2, 3, 7], [6]] :: ·) ++
  out1474.map ([[0, 4], [1], [5], [2, 3, 7], [6]] :: ·) ++ [])

theorem checked1475 : fastSearch 0 11 [0, 4, 1, 5, 2, 3, 7, 6] = out1475 :=
  (fastSearch_step 0 10 [0, 4, 1, 5, 2, 3, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 4, 1, 5, 2, 3, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next1475).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [1, 5], [2, 3], [7], [6]] :: ·)) checked1460)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [1, 5], [2], [3, 7], [6]] :: ·)) checked1473)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [1], [5], [2, 3, 7], [6]] :: ·)) checked248)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [1], [5], [2, 3, 7], [6]] :: ·)) checked1474)
      (rfl : ([] : List Schedule) = [])))))))

def out1485 : List Schedule := [] ++ (out1476.map ([[0], [4], [1, 2, 5], [7], [3], [6]] :: ·) ++
  out1477.map ([[0, 4], [1, 2, 5], [7], [3], [6]] :: ·) ++
  out186.map ([[0], [4], [1, 2], [5, 7], [3], [6]] :: ·) ++
  out1478.map ([[0], [4], [1], [2, 5, 7], [3], [6]] :: ·) ++
  out1479.map ([[0, 4], [1], [2, 5, 7], [3], [6]] :: ·) ++
  out1480.map ([[0, 4], [1, 2, 5, 7], [3], [6]] :: ·) ++
  out190.map ([[0], [4], [1, 2], [5], [7], [3, 6]] :: ·) ++
  out1481.map ([[0], [4], [1], [2, 5], [7], [3, 6]] :: ·) ++
  out1482.map ([[0], [4], [1], [2], [5, 7], [3, 6]] :: ·) ++
  out1483.map ([[0, 4], [1, 2], [5, 7], [3, 6]] :: ·) ++
  out1484.map ([[0, 4], [1, 2, 5, 7], [3, 6]] :: ·) ++ [])

theorem checked1485 : fastSearch 0 11 [0, 4, 1, 2, 5, 7, 3, 6] = out1485 :=
  (fastSearch_step 0 10 [0, 4, 1, 2, 5, 7, 3, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 4, 1, 2, 5, 7, 3, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next1485).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [1, 2, 5], [7], [3], [6]] :: ·)) checked1476)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [1, 2, 5], [7], [3], [6]] :: ·)) checked1477)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [1, 2], [5, 7], [3], [6]] :: ·)) checked186)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [1], [2, 5, 7], [3], [6]] :: ·)) checked1478)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [1], [2, 5, 7], [3], [6]] :: ·)) checked1479)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [1, 2, 5, 7], [3], [6]] :: ·)) checked1480)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [1, 2], [5], [7], [3, 6]] :: ·)) checked190)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [1], [2, 5], [7], [3, 6]] :: ·)) checked1481)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [1], [2], [5, 7], [3, 6]] :: ·)) checked1482)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [1, 2], [5, 7], [3, 6]] :: ·)) checked1483)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [1, 2, 5, 7], [3, 6]] :: ·)) checked1484)
      (rfl : ([] : List Schedule) = []))))))))))))))

def out1496 : List Schedule := [] ++ (out1487.map ([[0], [4], [1, 5, 7], [2], [3], [6]] :: ·) ++
  out1488.map ([[0, 4], [1, 5, 7], [2], [3], [6]] :: ·) ++
  out1489.map ([[0], [4], [1, 5], [7], [2, 3], [6]] :: ·) ++
  out1490.map ([[0], [4], [1], [5, 7], [2, 3], [6]] :: ·) ++
  out1469.map ([[0], [4], [1, 5], [7], [2], [3, 6]] :: ·) ++
  out1491.map ([[0], [4], [1], [5, 7], [2], [3, 6]] :: ·) ++
  out1492.map ([[0], [4], [1], [5], [7], [2, 3, 6]] :: ·) ++
  out1493.map ([[0, 4], [1], [5], [7], [2, 3, 6]] :: ·) ++
  out1494.map ([[0], [4], [1, 5, 7], [2, 3, 6]] :: ·) ++
  out1495.map ([[0, 4], [1, 5, 7], [2, 3, 6]] :: ·) ++ [])

theorem checked1496 : fastSearch 0 10 [0, 4, 1, 5, 7, 2, 3, 6] = out1496 :=
  (fastSearch_step 0 9 [0, 4, 1, 5, 7, 2, 3, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 4, 1, 5, 7, 2, 3, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 9 (afterEvent e)).map (e :: ·)) next1496).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [1, 5, 7], [2], [3], [6]] :: ·)) checked1487)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [1, 5, 7], [2], [3], [6]] :: ·)) checked1488)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [1, 5], [7], [2, 3], [6]] :: ·)) checked1489)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [1], [5, 7], [2, 3], [6]] :: ·)) checked1490)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [1, 5], [7], [2], [3, 6]] :: ·)) checked1469)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [1], [5, 7], [2], [3, 6]] :: ·)) checked1491)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [1], [5], [7], [2, 3, 6]] :: ·)) checked1492)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [1], [5], [7], [2, 3, 6]] :: ·)) checked1493)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [1, 5, 7], [2, 3, 6]] :: ·)) checked1494)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [1, 5, 7], [2, 3, 6]] :: ·)) checked1495)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out1511 : List Schedule := [] ++ (out1501.map ([[0], [1, 4, 5], [7], [2], [6], [3]] :: ·) ++
  out1491.map ([[0], [1, 4], [5, 7], [2], [6], [3]] :: ·) ++
  out1502.map ([[0], [1], [4, 5, 7], [2], [6], [3]] :: ·) ++
  out1503.map ([[0, 1], [4, 5, 7], [2], [6], [3]] :: ·) ++
  out1504.map ([[0, 1, 4, 5, 7], [2], [6], [3]] :: ·) ++
  out1505.map ([[0], [1, 4], [5], [7], [2, 6], [3]] :: ·) ++
  out1506.map ([[0], [1], [4, 5], [7], [2, 6], [3]] :: ·) ++
  out1507.map ([[0, 1, 4, 5], [7], [2, 6], [3]] :: ·) ++
  out1508.map ([[0], [1], [4], [5, 7], [2, 6], [3]] :: ·) ++
  out1509.map ([[0, 1, 4], [5, 7], [2, 6], [3]] :: ·) ++
  out1510.map ([[0, 1, 4, 5, 7], [2, 6], [3]] :: ·) ++ [])

theorem checked1511 : fastSearch 0 10 [0, 1, 4, 5, 7, 2, 6, 3] = out1511 :=
  (fastSearch_step 0 9 [0, 1, 4, 5, 7, 2, 6, 3]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 4, 5, 7, 2, 6, 3] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 9 (afterEvent e)).map (e :: ·)) next1511).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4, 5], [7], [2], [6], [3]] :: ·)) checked1501)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4], [5, 7], [2], [6], [3]] :: ·)) checked1491)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4, 5, 7], [2], [6], [3]] :: ·)) checked1502)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [4, 5, 7], [2], [6], [3]] :: ·)) checked1503)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4, 5, 7], [2], [6], [3]] :: ·)) checked1504)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4], [5], [7], [2, 6], [3]] :: ·)) checked1505)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4, 5], [7], [2, 6], [3]] :: ·)) checked1506)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4, 5], [7], [2, 6], [3]] :: ·)) checked1507)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4], [5, 7], [2, 6], [3]] :: ·)) checked1508)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [5, 7], [2, 6], [3]] :: ·)) checked1509)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4, 5, 7], [2, 6], [3]] :: ·)) checked1510)
      (rfl : ([] : List Schedule) = []))))))))))))))

def out1516 : List Schedule := [] ++ (out1486.map ([[0], [1, 4, 5], [2], [7], [3], [6]] :: ·) ++
  out1496.map ([[0], [1, 4], [5], [2, 7], [3], [6]] :: ·) ++
  out1497.map ([[0], [1], [4, 5], [2, 7], [3], [6]] :: ·) ++
  out1498.map ([[0, 1, 4, 5], [2, 7], [3], [6]] :: ·) ++
  out1481.map ([[0], [1, 4], [5], [2], [7], [3, 6]] :: ·) ++
  out1499.map ([[0], [1], [4, 5], [2], [7], [3, 6]] :: ·) ++
  out1500.map ([[0, 1, 4, 5], [2], [7], [3, 6]] :: ·) ++
  out1511.map ([[0], [1], [4], [5], [2, 7], [3, 6]] :: ·) ++
  out1512.map ([[0, 1, 4], [5], [2, 7], [3, 6]] :: ·) ++
  out1513.map ([[0, 1], [4, 5], [2, 7], [3, 6]] :: ·) ++
  out1514.map ([[0], [1, 4, 5], [2, 7], [3, 6]] :: ·) ++
  out1515.map ([[0, 1, 4, 5], [2, 7], [3, 6]] :: ·) ++ [])

theorem checked1516 : fastSearch 0 11 [0, 1, 4, 5, 2, 7, 3, 6] = out1516 :=
  (fastSearch_step 0 10 [0, 1, 4, 5, 2, 7, 3, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 4, 5, 2, 7, 3, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next1516).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4, 5], [2], [7], [3], [6]] :: ·)) checked1486)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4], [5], [2, 7], [3], [6]] :: ·)) checked1496)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4, 5], [2, 7], [3], [6]] :: ·)) checked1497)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4, 5], [2, 7], [3], [6]] :: ·)) checked1498)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4], [5], [2], [7], [3, 6]] :: ·)) checked1481)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4, 5], [2], [7], [3, 6]] :: ·)) checked1499)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4, 5], [2], [7], [3, 6]] :: ·)) checked1500)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4], [5], [2, 7], [3, 6]] :: ·)) checked1511)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [5], [2, 7], [3, 6]] :: ·)) checked1512)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [4, 5], [2, 7], [3, 6]] :: ·)) checked1513)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4, 5], [2, 7], [3, 6]] :: ·)) checked1514)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4, 5], [2, 7], [3, 6]] :: ·)) checked1515)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out1518 : List Schedule := [] ++ (out1475.map ([[0], [1, 4], [2, 5], [3], [7], [6]] :: ·) ++
  out1485.map ([[0], [1, 4], [2], [5], [3, 7], [6]] :: ·) ++
  out1516.map ([[0], [1], [4], [2, 5], [3, 7], [6]] :: ·) ++
  out1517.map ([[0, 1, 4], [2, 5], [3, 7], [6]] :: ·) ++ [])

theorem checked1518 : fastSearch 0 12 [0, 1, 4, 2, 5, 3, 7, 6] = out1518 :=
  (fastSearch_step 0 11 [0, 1, 4, 2, 5, 3, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 4, 2, 5, 3, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 11 (afterEvent e)).map (e :: ·)) next1518).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4], [2, 5], [3], [7], [6]] :: ·)) checked1475)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4], [2], [5], [3, 7], [6]] :: ·)) checked1485)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4], [2, 5], [3, 7], [6]] :: ·)) checked1516)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [2, 5], [3, 7], [6]] :: ·)) checked1517)
      (rfl : ([] : List Schedule) = [])))))))

def out1521 : List Schedule := [] ++ (out1360.map ([[0], [4], [1, 3], [2, 7], [5], [6]] :: ·) ++
  out872.map ([[0], [4], [1, 3], [2], [7], [5, 6]] :: ·) ++
  out1418.map ([[0], [4], [1], [3], [2, 7], [5, 6]] :: ·) ++
  out1520.map ([[0, 4], [1, 3], [2, 7], [5, 6]] :: ·) ++ [])

theorem checked1521 : fastSearch 0 11 [0, 4, 1, 3, 2, 7, 5, 6] = out1521 :=
  (fastSearch_step 0 10 [0, 4, 1, 3, 2, 7, 5, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 4, 1, 3, 2, 7, 5, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next1521).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [1, 3], [2, 7], [5], [6]] :: ·)) checked1360)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [1, 3], [2], [7], [5, 6]] :: ·)) checked872)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [1], [3], [2, 7], [5, 6]] :: ·)) checked1418)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [1, 3], [2, 7], [5, 6]] :: ·)) checked1520)
      (rfl : ([] : List Schedule) = [])))))))

def out1527 : List Schedule := [] ++ (out1524.map ([[0], [4], [1, 7], [2, 5], [3], [6]] :: ·) ++
  out1525.map ([[0], [4], [1, 7], [2], [5], [3, 6]] :: ·) ++
  out1491.map ([[0], [4], [1], [7], [2, 5], [3, 6]] :: ·) ++
  out1526.map ([[0, 4], [1, 7], [2, 5], [3, 6]] :: ·) ++ [])

theorem checked1527 : fastSearch 0 10 [0, 4, 1, 7, 2, 5, 3, 6] = out1527 :=
  (fastSearch_step 0 9 [0, 4, 1, 7, 2, 5, 3, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 4, 1, 7, 2, 5, 3, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 9 (afterEvent e)).map (e :: ·)) next1527).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [1, 7], [2, 5], [3], [6]] :: ·)) checked1524)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [1, 7], [2], [5], [3, 6]] :: ·)) checked1525)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [1], [7], [2, 5], [3, 6]] :: ·)) checked1491)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [1, 7], [2, 5], [3, 6]] :: ·)) checked1526)
      (rfl : ([] : List Schedule) = [])))))))

def out1533 : List Schedule := [] ++ (out1522.map ([[0], [4], [1, 2, 7], [3], [5], [6]] :: ·) ++
  out1523.map ([[0, 4], [1, 2, 7], [3], [5], [6]] :: ·) ++
  out186.map ([[0], [4], [1, 2], [7], [3, 5], [6]] :: ·) ++
  out1527.map ([[0], [4], [1], [2, 7], [3, 5], [6]] :: ·) ++
  out1319.map ([[0], [4], [1, 2], [7], [3], [5, 6]] :: ·) ++
  out1528.map ([[0], [4], [1], [2, 7], [3], [5, 6]] :: ·) ++
  out1529.map ([[0], [4], [1], [2], [7], [3, 5, 6]] :: ·) ++
  out1530.map ([[0, 4], [1], [2], [7], [3, 5, 6]] :: ·) ++
  out1531.map ([[0], [4], [1, 2, 7], [3, 5, 6]] :: ·) ++
  out1532.map ([[0, 4], [1, 2, 7], [3, 5, 6]] :: ·) ++ [])

theorem checked1533 : fastSearch 0 11 [0, 4, 1, 2, 7, 3, 5, 6] = out1533 :=
  (fastSearch_step 0 10 [0, 4, 1, 2, 7, 3, 5, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 4, 1, 2, 7, 3, 5, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next1533).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [1, 2, 7], [3], [5], [6]] :: ·)) checked1522)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [1, 2, 7], [3], [5], [6]] :: ·)) checked1523)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [1, 2], [7], [3, 5], [6]] :: ·)) checked186)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [1], [2, 7], [3, 5], [6]] :: ·)) checked1527)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [1, 2], [7], [3], [5, 6]] :: ·)) checked1319)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [1], [2, 7], [3], [5, 6]] :: ·)) checked1528)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [1], [2], [7], [3, 5, 6]] :: ·)) checked1529)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [1], [2], [7], [3, 5, 6]] :: ·)) checked1530)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [1, 2, 7], [3, 5, 6]] :: ·)) checked1531)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [1, 2, 7], [3, 5, 6]] :: ·)) checked1532)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out1544 : List Schedule := [] ++ (out1534.map ([[0], [1, 4, 7], [3], [2], [5], [6]] :: ·) ++
  out1535.map ([[0], [1, 4], [7], [3], [2, 5], [6]] :: ·) ++
  out1536.map ([[0], [1], [4, 7], [3], [2, 5], [6]] :: ·) ++
  out1537.map ([[0, 1, 4, 7], [3], [2, 5], [6]] :: ·) ++
  out1538.map ([[0], [1, 4], [7], [3], [2], [5, 6]] :: ·) ++
  out1429.map ([[0], [1], [4, 7], [3], [2], [5, 6]] :: ·) ++
  out1539.map ([[0, 1, 4, 7], [3], [2], [5, 6]] :: ·) ++
  out1540.map ([[0], [1], [4], [7], [3], [2, 5, 6]] :: ·) ++
  out1541.map ([[0, 1], [4], [7], [3], [2, 5, 6]] :: ·) ++
  out1425.map ([[0, 1, 4], [7], [3], [2, 5, 6]] :: ·) ++
  out1542.map ([[0], [1, 4, 7], [3], [2, 5, 6]] :: ·) ++
  out1543.map ([[0, 1, 4, 7], [3], [2, 5, 6]] :: ·) ++ [])

theorem checked1544 : fastSearch 0 11 [0, 1, 4, 7, 3, 2, 5, 6] = out1544 :=
  (fastSearch_step 0 10 [0, 1, 4, 7, 3, 2, 5, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 4, 7, 3, 2, 5, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next1544).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4, 7], [3], [2], [5], [6]] :: ·)) checked1534)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4], [7], [3], [2, 5], [6]] :: ·)) checked1535)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4, 7], [3], [2, 5], [6]] :: ·)) checked1536)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4, 7], [3], [2, 5], [6]] :: ·)) checked1537)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4], [7], [3], [2], [5, 6]] :: ·)) checked1538)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4, 7], [3], [2], [5, 6]] :: ·)) checked1429)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4, 7], [3], [2], [5, 6]] :: ·)) checked1539)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4], [7], [3], [2, 5, 6]] :: ·)) checked1540)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [4], [7], [3], [2, 5, 6]] :: ·)) checked1541)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [7], [3], [2, 5, 6]] :: ·)) checked1425)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4, 7], [3], [2, 5, 6]] :: ·)) checked1542)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4, 7], [3], [2, 5, 6]] :: ·)) checked1543)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out1559 : List Schedule := [] ++ (out1547.map ([[0], [1, 4, 7], [2], [6], [3], [5]] :: ·) ++
  out1548.map ([[0], [1, 4], [7], [2, 6], [3], [5]] :: ·) ++
  out1549.map ([[0], [1], [4, 7], [2, 6], [3], [5]] :: ·) ++
  out1550.map ([[0, 1, 4, 7], [2, 6], [3], [5]] :: ·) ++
  out1551.map ([[0], [1, 4], [7], [2], [6], [3, 5]] :: ·) ++
  out1552.map ([[0], [1], [4, 7], [2], [6], [3, 5]] :: ·) ++
  out1553.map ([[0, 1, 4, 7], [2], [6], [3, 5]] :: ·) ++
  out1554.map ([[0], [1], [4], [7], [2, 6], [3, 5]] :: ·) ++
  out1555.map ([[0, 1, 4], [7], [2, 6], [3, 5]] :: ·) ++
  out1556.map ([[0, 1], [4, 7], [2, 6], [3, 5]] :: ·) ++
  out1557.map ([[0], [1, 4, 7], [2, 6], [3, 5]] :: ·) ++
  out1558.map ([[0, 1, 4, 7], [2, 6], [3, 5]] :: ·) ++ [])

theorem checked1559 : fastSearch 0 10 [0, 1, 4, 7, 2, 6, 3, 5] = out1559 :=
  (fastSearch_step 0 9 [0, 1, 4, 7, 2, 6, 3, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 4, 7, 2, 6, 3, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 9 (afterEvent e)).map (e :: ·)) next1559).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4, 7], [2], [6], [3], [5]] :: ·)) checked1547)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4], [7], [2, 6], [3], [5]] :: ·)) checked1548)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4, 7], [2, 6], [3], [5]] :: ·)) checked1549)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4, 7], [2, 6], [3], [5]] :: ·)) checked1550)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4], [7], [2], [6], [3, 5]] :: ·)) checked1551)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4, 7], [2], [6], [3, 5]] :: ·)) checked1552)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4, 7], [2], [6], [3, 5]] :: ·)) checked1553)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4], [7], [2, 6], [3, 5]] :: ·)) checked1554)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [7], [2, 6], [3, 5]] :: ·)) checked1555)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [4, 7], [2, 6], [3, 5]] :: ·)) checked1556)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4, 7], [2, 6], [3, 5]] :: ·)) checked1557)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4, 7], [2, 6], [3, 5]] :: ·)) checked1558)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out1561 : List Schedule := [] ++ (out1528.map ([[0], [1, 4], [2, 7], [3], [6], [5]] :: ·) ++
  out1161.map ([[0], [1, 4], [2], [7], [3, 6], [5]] :: ·) ++
  out1559.map ([[0], [1], [4], [2, 7], [3, 6], [5]] :: ·) ++
  out1560.map ([[0, 1, 4], [2, 7], [3, 6], [5]] :: ·) ++ [])

theorem checked1561 : fastSearch 0 11 [0, 1, 4, 2, 7, 3, 6, 5] = out1561 :=
  (fastSearch_step 0 10 [0, 1, 4, 2, 7, 3, 6, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 4, 2, 7, 3, 6, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next1561).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4], [2, 7], [3], [6], [5]] :: ·)) checked1528)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4], [2], [7], [3, 6], [5]] :: ·)) checked1161)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4], [2, 7], [3, 6], [5]] :: ·)) checked1559)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [2, 7], [3, 6], [5]] :: ·)) checked1560)
      (rfl : ([] : List Schedule) = [])))))))

def out1565 : List Schedule := [] ++ (out1521.map ([[0], [1, 4], [2, 3], [7], [5], [6]] :: ·) ++
  out1533.map ([[0], [1, 4], [2], [3, 7], [5], [6]] :: ·) ++
  out1544.map ([[0], [1], [4], [2, 3, 7], [5], [6]] :: ·) ++
  out1545.map ([[0, 1], [4], [2, 3, 7], [5], [6]] :: ·) ++
  out1546.map ([[0, 1, 4], [2, 3, 7], [5], [6]] :: ·) ++
  out1138.map ([[0], [1, 4], [2], [3], [7], [5, 6]] :: ·) ++
  out958.map ([[0], [1], [4], [2, 3], [7], [5, 6]] :: ·) ++
  out1139.map ([[0, 1, 4], [2, 3], [7], [5, 6]] :: ·) ++
  out1561.map ([[0], [1], [4], [2], [3, 7], [5, 6]] :: ·) ++
  out1562.map ([[0, 1, 4], [2], [3, 7], [5, 6]] :: ·) ++
  out1563.map ([[0], [1, 4], [2, 3, 7], [5, 6]] :: ·) ++
  out1564.map ([[0, 1, 4], [2, 3, 7], [5, 6]] :: ·) ++ [])

theorem checked1565 : fastSearch 0 12 [0, 1, 4, 2, 3, 7, 5, 6] = out1565 :=
  (fastSearch_step 0 11 [0, 1, 4, 2, 3, 7, 5, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 4, 2, 3, 7, 5, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 11 (afterEvent e)).map (e :: ·)) next1565).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4], [2, 3], [7], [5], [6]] :: ·)) checked1521)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4], [2], [3, 7], [5], [6]] :: ·)) checked1533)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4], [2, 3, 7], [5], [6]] :: ·)) checked1544)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [4], [2, 3, 7], [5], [6]] :: ·)) checked1545)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [2, 3, 7], [5], [6]] :: ·)) checked1546)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4], [2], [3], [7], [5, 6]] :: ·)) checked1138)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4], [2, 3], [7], [5, 6]] :: ·)) checked958)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [2, 3], [7], [5, 6]] :: ·)) checked1139)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4], [2], [3, 7], [5, 6]] :: ·)) checked1561)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [2], [3, 7], [5, 6]] :: ·)) checked1562)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4], [2, 3, 7], [5, 6]] :: ·)) checked1563)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [2, 3, 7], [5, 6]] :: ·)) checked1564)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out1578 : List Schedule := [] ++ (out1567.map ([[0], [1, 2, 4], [7], [5], [3], [6]] :: ·) ++
  out1568.map ([[0], [1, 2], [4, 7], [5], [3], [6]] :: ·) ++
  out1569.map ([[0], [1], [2, 4, 7], [5], [3], [6]] :: ·) ++
  out1570.map ([[0, 1], [2, 4, 7], [5], [3], [6]] :: ·) ++
  out1571.map ([[0, 1, 2, 4, 7], [5], [3], [6]] :: ·) ++
  out1572.map ([[0], [1, 2], [4], [7], [5], [3, 6]] :: ·) ++
  out1573.map ([[0], [1], [2, 4], [7], [5], [3, 6]] :: ·) ++
  out1574.map ([[0, 1, 2, 4], [7], [5], [3, 6]] :: ·) ++
  out1575.map ([[0], [1], [2], [4, 7], [5], [3, 6]] :: ·) ++
  out1576.map ([[0, 1, 2], [4, 7], [5], [3, 6]] :: ·) ++
  out1577.map ([[0, 1, 2, 4, 7], [5], [3, 6]] :: ·) ++ [])

theorem checked1578 : fastSearch 0 12 [0, 1, 2, 4, 7, 5, 3, 6] = out1578 :=
  (fastSearch_step 0 11 [0, 1, 2, 4, 7, 5, 3, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 2, 4, 7, 5, 3, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 11 (afterEvent e)).map (e :: ·)) next1578).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 4], [7], [5], [3], [6]] :: ·)) checked1567)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2], [4, 7], [5], [3], [6]] :: ·)) checked1568)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 4, 7], [5], [3], [6]] :: ·)) checked1569)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2, 4, 7], [5], [3], [6]] :: ·)) checked1570)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 4, 7], [5], [3], [6]] :: ·)) checked1571)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2], [4], [7], [5], [3, 6]] :: ·)) checked1572)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 4], [7], [5], [3, 6]] :: ·)) checked1573)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 4], [7], [5], [3, 6]] :: ·)) checked1574)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2], [4, 7], [5], [3, 6]] :: ·)) checked1575)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [4, 7], [5], [3, 6]] :: ·)) checked1576)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 4, 7], [5], [3, 6]] :: ·)) checked1577)
      (rfl : ([] : List Schedule) = []))))))))))))))

def out1583 : List Schedule := [] ++ (out1459.map ([[0], [1, 2, 4], [3], [5], [7], [6]] :: ·) ++
  out203.map ([[0], [1, 2], [4], [3, 5], [7], [6]] :: ·) ++
  out1518.map ([[0], [1], [2, 4], [3, 5], [7], [6]] :: ·) ++
  out1519.map ([[0, 1, 2, 4], [3, 5], [7], [6]] :: ·) ++
  out1332.map ([[0], [1, 2], [4], [3], [5, 7], [6]] :: ·) ++
  out1565.map ([[0], [1], [2, 4], [3], [5, 7], [6]] :: ·) ++
  out1566.map ([[0, 1, 2, 4], [3], [5, 7], [6]] :: ·) ++
  out1578.map ([[0], [1], [2], [4], [3, 5, 7], [6]] :: ·) ++
  out1579.map ([[0, 1], [2], [4], [3, 5, 7], [6]] :: ·) ++
  out1580.map ([[0, 1, 2], [4], [3, 5, 7], [6]] :: ·) ++
  out1581.map ([[0], [1, 2, 4], [3, 5, 7], [6]] :: ·) ++
  out1582.map ([[0, 1, 2, 4], [3, 5, 7], [6]] :: ·) ++ [])

theorem checked1583 : fastSearch 0 13 [0, 1, 2, 4, 3, 5, 7, 6] = out1583 :=
  (fastSearch_step 0 12 [0, 1, 2, 4, 3, 5, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 2, 4, 3, 5, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 12 (afterEvent e)).map (e :: ·)) next1583).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 4], [3], [5], [7], [6]] :: ·)) checked1459)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2], [4], [3, 5], [7], [6]] :: ·)) checked203)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 4], [3, 5], [7], [6]] :: ·)) checked1518)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 4], [3, 5], [7], [6]] :: ·)) checked1519)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2], [4], [3], [5, 7], [6]] :: ·)) checked1332)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 4], [3], [5, 7], [6]] :: ·)) checked1565)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 4], [3], [5, 7], [6]] :: ·)) checked1566)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2], [4], [3, 5, 7], [6]] :: ·)) checked1578)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2], [4], [3, 5, 7], [6]] :: ·)) checked1579)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [4], [3, 5, 7], [6]] :: ·)) checked1580)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 4], [3, 5, 7], [6]] :: ·)) checked1581)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 4], [3, 5, 7], [6]] :: ·)) checked1582)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out1591 : List Schedule := [] ++ (out1586.map ([[0], [1, 5], [3], [2, 4], [7], [6]] :: ·) ++
  out1587.map ([[0], [1, 5], [3], [2], [4, 7], [6]] :: ·) ++
  out1588.map ([[0], [1], [5], [3], [2, 4, 7], [6]] :: ·) ++
  out1589.map ([[0, 1], [5], [3], [2, 4, 7], [6]] :: ·) ++
  out1590.map ([[0, 1, 5], [3], [2, 4, 7], [6]] :: ·) ++ [])

theorem checked1591 : fastSearch 0 12 [0, 1, 5, 3, 2, 4, 7, 6] = out1591 :=
  (fastSearch_step 0 11 [0, 1, 5, 3, 2, 4, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 5, 3, 2, 4, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 11 (afterEvent e)).map (e :: ·)) next1591).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 5], [3], [2, 4], [7], [6]] :: ·)) checked1586)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 5], [3], [2], [4, 7], [6]] :: ·)) checked1587)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [5], [3], [2, 4, 7], [6]] :: ·)) checked1588)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [5], [3], [2, 4, 7], [6]] :: ·)) checked1589)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 5], [3], [2, 4, 7], [6]] :: ·)) checked1590)
      (rfl : ([] : List Schedule) = []))))))))

def out1598 : List Schedule := [] ++ (out1594.map ([[0], [2, 5], [3], [1, 7], [4], [6]] :: ·) ++
  out1595.map ([[0], [2, 5], [3], [1], [7], [4, 6]] :: ·) ++
  out1596.map ([[0], [2], [5], [3], [1, 7], [4, 6]] :: ·) ++
  out1597.map ([[0, 2, 5], [3], [1, 7], [4, 6]] :: ·) ++ [])

theorem checked1598 : fastSearch 0 11 [0, 2, 5, 3, 1, 7, 4, 6] = out1598 :=
  (fastSearch_step 0 10 [0, 2, 5, 3, 1, 7, 4, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 5, 3, 1, 7, 4, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next1598).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 5], [3], [1, 7], [4], [6]] :: ·)) checked1594)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 5], [3], [1], [7], [4, 6]] :: ·)) checked1595)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [5], [3], [1, 7], [4, 6]] :: ·)) checked1596)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 5], [3], [1, 7], [4, 6]] :: ·)) checked1597)
      (rfl : ([] : List Schedule) = [])))))))

def out1603 : List Schedule := [] ++ (out1267.map ([[0], [2, 3], [1, 7], [5], [4], [6]] :: ·) ++
  out1600.map ([[0], [2, 3], [1], [7], [5], [4, 6]] :: ·) ++
  out1601.map ([[0], [2], [3], [1, 7], [5], [4, 6]] :: ·) ++
  out1602.map ([[0, 2, 3], [1, 7], [5], [4, 6]] :: ·) ++ [])

theorem checked1603 : fastSearch 0 11 [0, 2, 3, 1, 7, 5, 4, 6] = out1603 :=
  (fastSearch_step 0 10 [0, 2, 3, 1, 7, 5, 4, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 3, 1, 7, 5, 4, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next1603).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 3], [1, 7], [5], [4], [6]] :: ·)) checked1267)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 3], [1], [7], [5], [4, 6]] :: ·)) checked1600)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [3], [1, 7], [5], [4, 6]] :: ·)) checked1601)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 3], [1, 7], [5], [4, 6]] :: ·)) checked1602)
      (rfl : ([] : List Schedule) = [])))))))

def out1612 : List Schedule := [] ++ (out1598.map ([[0], [2], [1, 3, 5], [7], [4], [6]] :: ·) ++
  out1599.map ([[0, 2], [1, 3, 5], [7], [4], [6]] :: ·) ++
  out1603.map ([[0], [2], [1, 3], [5, 7], [4], [6]] :: ·) ++
  out1604.map ([[0], [2], [1], [3, 5, 7], [4], [6]] :: ·) ++
  out1605.map ([[0, 2], [1], [3, 5, 7], [4], [6]] :: ·) ++
  out1606.map ([[0, 2], [1, 3, 5, 7], [4], [6]] :: ·) ++
  out1607.map ([[0], [2], [1, 3], [5], [7], [4, 6]] :: ·) ++
  out1608.map ([[0], [2], [1], [3, 5], [7], [4, 6]] :: ·) ++
  out1609.map ([[0], [2], [1], [3], [5, 7], [4, 6]] :: ·) ++
  out1610.map ([[0, 2], [1, 3], [5, 7], [4, 6]] :: ·) ++
  out1611.map ([[0, 2], [1, 3, 5, 7], [4, 6]] :: ·) ++ [])

theorem checked1612 : fastSearch 0 12 [0, 2, 1, 3, 5, 7, 4, 6] = out1612 :=
  (fastSearch_step 0 11 [0, 2, 1, 3, 5, 7, 4, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 1, 3, 5, 7, 4, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 11 (afterEvent e)).map (e :: ·)) next1612).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 3, 5], [7], [4], [6]] :: ·)) checked1598)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1, 3, 5], [7], [4], [6]] :: ·)) checked1599)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 3], [5, 7], [4], [6]] :: ·)) checked1603)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1], [3, 5, 7], [4], [6]] :: ·)) checked1604)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1], [3, 5, 7], [4], [6]] :: ·)) checked1605)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1, 3, 5, 7], [4], [6]] :: ·)) checked1606)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 3], [5], [7], [4, 6]] :: ·)) checked1607)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1], [3, 5], [7], [4, 6]] :: ·)) checked1608)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1], [3], [5, 7], [4, 6]] :: ·)) checked1609)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1, 3], [5, 7], [4, 6]] :: ·)) checked1610)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1, 3, 5, 7], [4, 6]] :: ·)) checked1611)
      (rfl : ([] : List Schedule) = []))))))))))))))

def out1625 : List Schedule := [] ++ (out1614.map ([[0], [1, 3, 7], [5], [2], [4], [6]] :: ·) ++
  out1615.map ([[0], [1, 3], [7], [5], [2, 4], [6]] :: ·) ++
  out1616.map ([[0], [1], [3, 7], [5], [2, 4], [6]] :: ·) ++
  out1617.map ([[0, 1, 3, 7], [5], [2, 4], [6]] :: ·) ++
  out1447.map ([[0], [1, 3], [7], [5], [2], [4, 6]] :: ·) ++
  out1618.map ([[0], [1], [3, 7], [5], [2], [4, 6]] :: ·) ++
  out1619.map ([[0, 1, 3, 7], [5], [2], [4, 6]] :: ·) ++
  out1620.map ([[0], [1], [3], [7], [5], [2, 4, 6]] :: ·) ++
  out1621.map ([[0, 1], [3], [7], [5], [2, 4, 6]] :: ·) ++
  out1622.map ([[0, 1, 3], [7], [5], [2, 4, 6]] :: ·) ++
  out1623.map ([[0], [1, 3, 7], [5], [2, 4, 6]] :: ·) ++
  out1624.map ([[0, 1, 3, 7], [5], [2, 4, 6]] :: ·) ++ [])

theorem checked1625 : fastSearch 0 11 [0, 1, 3, 7, 5, 2, 4, 6] = out1625 :=
  (fastSearch_step 0 10 [0, 1, 3, 7, 5, 2, 4, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 3, 7, 5, 2, 4, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next1625).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3, 7], [5], [2], [4], [6]] :: ·)) checked1614)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3], [7], [5], [2, 4], [6]] :: ·)) checked1615)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3, 7], [5], [2, 4], [6]] :: ·)) checked1616)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3, 7], [5], [2, 4], [6]] :: ·)) checked1617)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3], [7], [5], [2], [4, 6]] :: ·)) checked1447)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3, 7], [5], [2], [4, 6]] :: ·)) checked1618)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3, 7], [5], [2], [4, 6]] :: ·)) checked1619)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3], [7], [5], [2, 4, 6]] :: ·)) checked1620)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [3], [7], [5], [2, 4, 6]] :: ·)) checked1621)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [7], [5], [2, 4, 6]] :: ·)) checked1622)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3, 7], [5], [2, 4, 6]] :: ·)) checked1623)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3, 7], [5], [2, 4, 6]] :: ·)) checked1624)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out1631 : List Schedule := [] ++ (out1629.map ([[0], [1, 3, 5], [2], [7], [6], [4]] :: ·) ++
  out596.map ([[0], [1, 3], [5], [2, 7], [6], [4]] :: ·) ++
  out612.map ([[0], [1], [3, 5], [2, 7], [6], [4]] :: ·) ++
  out1630.map ([[0, 1, 3, 5], [2, 7], [6], [4]] :: ·) ++ [])

theorem checked1631 : fastSearch 0 11 [0, 1, 3, 5, 2, 7, 6, 4] = out1631 :=
  (fastSearch_step 0 10 [0, 1, 3, 5, 2, 7, 6, 4]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 3, 5, 2, 7, 6, 4] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next1631).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3, 5], [2], [7], [6], [4]] :: ·)) checked1629)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3], [5], [2, 7], [6], [4]] :: ·)) checked596)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3, 5], [2, 7], [6], [4]] :: ·)) checked612)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3, 5], [2, 7], [6], [4]] :: ·)) checked1630)
      (rfl : ([] : List Schedule) = [])))))))

def out1636 : List Schedule := [] ++ (out598.map ([[0], [1, 3], [2, 5], [7], [4], [6]] :: ·) ++
  out1613.map ([[0], [1, 3], [2], [5, 7], [4], [6]] :: ·) ++
  out1625.map ([[0], [1], [3], [2, 5, 7], [4], [6]] :: ·) ++
  out1626.map ([[0, 1], [3], [2, 5, 7], [4], [6]] :: ·) ++
  out1627.map ([[0, 1, 3], [2, 5, 7], [4], [6]] :: ·) ++
  out1628.map ([[0], [1, 3], [2], [5], [7], [4, 6]] :: ·) ++
  out1631.map ([[0], [1], [3], [2, 5], [7], [4, 6]] :: ·) ++
  out1632.map ([[0, 1, 3], [2, 5], [7], [4, 6]] :: ·) ++
  out1633.map ([[0], [1], [3], [2], [5, 7], [4, 6]] :: ·) ++
  out1634.map ([[0, 1, 3], [2], [5, 7], [4, 6]] :: ·) ++
  out1635.map ([[0], [1, 3], [2, 5, 7], [4, 6]] :: ·) ++
  out626.map ([[0, 1, 3], [2, 5, 7], [4, 6]] :: ·) ++ [])

theorem checked1636 : fastSearch 0 12 [0, 1, 3, 2, 5, 7, 4, 6] = out1636 :=
  (fastSearch_step 0 11 [0, 1, 3, 2, 5, 7, 4, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 3, 2, 5, 7, 4, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 11 (afterEvent e)).map (e :: ·)) next1636).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3], [2, 5], [7], [4], [6]] :: ·)) checked598)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3], [2], [5, 7], [4], [6]] :: ·)) checked1613)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3], [2, 5, 7], [4], [6]] :: ·)) checked1625)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [3], [2, 5, 7], [4], [6]] :: ·)) checked1626)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [2, 5, 7], [4], [6]] :: ·)) checked1627)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3], [2], [5], [7], [4, 6]] :: ·)) checked1628)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3], [2, 5], [7], [4, 6]] :: ·)) checked1631)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [2, 5], [7], [4, 6]] :: ·)) checked1632)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3], [2], [5, 7], [4, 6]] :: ·)) checked1633)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [2], [5, 7], [4, 6]] :: ·)) checked1634)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3], [2, 5, 7], [4, 6]] :: ·)) checked1635)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [2, 5, 7], [4, 6]] :: ·)) checked626)
      (rfl : ([] : List Schedule) = [])))))))))))))))

end MarkedDeterminantCoverage0
