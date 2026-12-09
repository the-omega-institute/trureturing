/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/TermPaths/Part07
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/TermPaths/Part07.checked1394
   digest: Combine exact sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark7.TermPaths.Part06

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

def out1394 : List Schedule := [] ++ (out28.map ([[2], [0, 1, 3], [6], [4], [5], [7]] :: ·) ++
  out1265.map ([[2], [0, 1], [3, 6], [4], [5], [7]] :: ·) ++
  out1386.map ([[2], [0], [1, 3, 6], [4], [5], [7]] :: ·) ++
  out810.map ([[2], [0, 1], [3], [6], [4, 5], [7]] :: ·) ++
  out968.map ([[2], [0], [1, 3], [6], [4, 5], [7]] :: ·) ++
  out1387.map ([[2], [0], [1], [3, 6], [4, 5], [7]] :: ·) ++
  out1388.map ([[2], [0, 1, 3], [6], [4], [5, 7]] :: ·) ++
  out1389.map ([[2], [0], [1, 3, 6], [4], [5, 7]] :: ·) ++
  out1390.map ([[2], [0, 1, 3, 6], [4], [5, 7]] :: ·) ++
  out1391.map ([[2], [0, 1, 3], [6], [4, 5, 7]] :: ·) ++
  out1286.map ([[2], [0, 1], [3, 6], [4, 5, 7]] :: ·) ++
  out1392.map ([[2], [0], [1, 3, 6], [4, 5, 7]] :: ·) ++
  out1393.map ([[2], [0, 1, 3, 6], [4, 5, 7]] :: ·) ++ [])

theorem checked1394 : fastSearch 7 12 [2, 0, 1, 3, 6, 4, 5, 7] = out1394 :=
  (fastSearch_step 7 11 [2, 0, 1, 3, 6, 4, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [2, 0, 1, 3, 6, 4, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 11 (afterEvent e)).map (e :: ·)) next1394).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 1, 3], [6], [4], [5], [7]] :: ·)) checked28)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 1], [3, 6], [4], [5], [7]] :: ·)) checked1265)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [1, 3, 6], [4], [5], [7]] :: ·)) checked1386)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 1], [3], [6], [4, 5], [7]] :: ·)) checked810)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [1, 3], [6], [4, 5], [7]] :: ·)) checked968)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [1], [3, 6], [4, 5], [7]] :: ·)) checked1387)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 1, 3], [6], [4], [5, 7]] :: ·)) checked1388)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [1, 3, 6], [4], [5, 7]] :: ·)) checked1389)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 1, 3, 6], [4], [5, 7]] :: ·)) checked1390)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 1, 3], [6], [4, 5, 7]] :: ·)) checked1391)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 1], [3, 6], [4, 5, 7]] :: ·)) checked1286)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [1, 3, 6], [4, 5, 7]] :: ·)) checked1392)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 1, 3, 6], [4, 5, 7]] :: ·)) checked1393)
      (rfl : ([] : List Schedule) = []))))))))))))))))

def out1406 : List Schedule := [] ++ (out1395.map ([[2], [0, 3, 6], [1], [4], [5], [7]] :: ·) ++
  out1396.map ([[2], [0, 3], [6], [1, 4], [5], [7]] :: ·) ++
  out1397.map ([[2], [0], [3, 6], [1, 4], [5], [7]] :: ·) ++
  out1353.map ([[2], [0, 3], [6], [1], [4, 5], [7]] :: ·) ++
  out1398.map ([[2], [0], [3, 6], [1], [4, 5], [7]] :: ·) ++
  out1399.map ([[2], [0], [3], [6], [1, 4, 5], [7]] :: ·) ++
  out1400.map ([[2], [0, 3, 6], [1, 4, 5], [7]] :: ·) ++
  out1401.map ([[2], [0, 3, 6], [1], [4], [5, 7]] :: ·) ++
  out1402.map ([[2], [0, 3, 6], [1], [4, 5, 7]] :: ·) ++
  out1403.map ([[2], [0, 3], [6], [1, 4, 5, 7]] :: ·) ++
  out1404.map ([[2], [0], [3, 6], [1, 4, 5, 7]] :: ·) ++
  out1405.map ([[2], [0, 3, 6], [1, 4, 5, 7]] :: ·) ++ [])

theorem checked1406 : fastSearch 7 11 [2, 0, 3, 6, 1, 4, 5, 7] = out1406 :=
  (fastSearch_step 7 10 [2, 0, 3, 6, 1, 4, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [2, 0, 3, 6, 1, 4, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next1406).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 3, 6], [1], [4], [5], [7]] :: ·)) checked1395)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 3], [6], [1, 4], [5], [7]] :: ·)) checked1396)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [3, 6], [1, 4], [5], [7]] :: ·)) checked1397)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 3], [6], [1], [4, 5], [7]] :: ·)) checked1353)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [3, 6], [1], [4, 5], [7]] :: ·)) checked1398)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [3], [6], [1, 4, 5], [7]] :: ·)) checked1399)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 3, 6], [1, 4, 5], [7]] :: ·)) checked1400)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 3, 6], [1], [4], [5, 7]] :: ·)) checked1401)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 3, 6], [1], [4, 5, 7]] :: ·)) checked1402)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 3], [6], [1, 4, 5, 7]] :: ·)) checked1403)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [3, 6], [1, 4, 5, 7]] :: ·)) checked1404)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 3, 6], [1, 4, 5, 7]] :: ·)) checked1405)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out1419 : List Schedule := [] ++ (out1407.map ([[0, 3], [2, 6], [1], [4], [5], [7]] :: ·) ++
  out1408.map ([[0, 3], [2], [6], [1, 4], [5], [7]] :: ·) ++
  out1409.map ([[0], [3], [2, 6], [1, 4], [5], [7]] :: ·) ++
  out1410.map ([[0, 3], [2], [6], [1], [4, 5], [7]] :: ·) ++
  out1411.map ([[0], [3], [2, 6], [1], [4, 5], [7]] :: ·) ++
  out1412.map ([[0], [3], [2], [6], [1, 4, 5], [7]] :: ·) ++
  out1413.map ([[0, 3], [2, 6], [1, 4, 5], [7]] :: ·) ++
  out1414.map ([[0, 3], [2, 6], [1, 4], [5, 7]] :: ·) ++
  out1415.map ([[0, 3], [2, 6], [1], [4, 5, 7]] :: ·) ++
  out1416.map ([[0, 3], [2], [6], [1, 4, 5, 7]] :: ·) ++
  out1417.map ([[0], [3], [2, 6], [1, 4, 5, 7]] :: ·) ++
  out1418.map ([[0, 3], [2, 6], [1, 4, 5, 7]] :: ·) ++ [])

theorem checked1419 : fastSearch 7 11 [0, 3, 2, 6, 1, 4, 5, 7] = out1419 :=
  (fastSearch_step 7 10 [0, 3, 2, 6, 1, 4, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 3, 2, 6, 1, 4, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next1419).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [2, 6], [1], [4], [5], [7]] :: ·)) checked1407)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [2], [6], [1, 4], [5], [7]] :: ·)) checked1408)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [2, 6], [1, 4], [5], [7]] :: ·)) checked1409)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [2], [6], [1], [4, 5], [7]] :: ·)) checked1410)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [2, 6], [1], [4, 5], [7]] :: ·)) checked1411)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [2], [6], [1, 4, 5], [7]] :: ·)) checked1412)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [2, 6], [1, 4, 5], [7]] :: ·)) checked1413)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [2, 6], [1, 4], [5, 7]] :: ·)) checked1414)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [2, 6], [1], [4, 5, 7]] :: ·)) checked1415)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [2], [6], [1, 4, 5, 7]] :: ·)) checked1416)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [2, 6], [1, 4, 5, 7]] :: ·)) checked1417)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [2, 6], [1, 4, 5, 7]] :: ·)) checked1418)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out1430 : List Schedule := [] ++ (out1420.map ([[0, 2, 3], [6], [1], [5], [4], [7]] :: ·) ++
  out1398.map ([[0, 2], [3, 6], [1], [5], [4], [7]] :: ·) ++
  out1421.map ([[0], [2, 3, 6], [1], [5], [4], [7]] :: ·) ++
  out1422.map ([[0, 2], [3], [6], [1, 5], [4], [7]] :: ·) ++
  out1423.map ([[0], [2, 3], [6], [1, 5], [4], [7]] :: ·) ++
  out1424.map ([[0], [2], [3, 6], [1, 5], [4], [7]] :: ·) ++
  out1425.map ([[0, 2, 3], [6], [1], [5], [4, 7]] :: ·) ++
  out1426.map ([[0], [2, 3, 6], [1], [5], [4, 7]] :: ·) ++
  out1427.map ([[0, 2, 3, 6], [1], [5], [4, 7]] :: ·) ++
  out1428.map ([[0, 2], [3, 6], [1, 5], [4, 7]] :: ·) ++
  out1429.map ([[0, 2, 3, 6], [1, 5], [4, 7]] :: ·) ++ [])

theorem checked1430 : fastSearch 7 11 [0, 2, 3, 6, 1, 5, 4, 7] = out1430 :=
  (fastSearch_step 7 10 [0, 2, 3, 6, 1, 5, 4, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 3, 6, 1, 5, 4, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next1430).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 3], [6], [1], [5], [4], [7]] :: ·)) checked1420)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [3, 6], [1], [5], [4], [7]] :: ·)) checked1398)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 3, 6], [1], [5], [4], [7]] :: ·)) checked1421)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [3], [6], [1, 5], [4], [7]] :: ·)) checked1422)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 3], [6], [1, 5], [4], [7]] :: ·)) checked1423)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [3, 6], [1, 5], [4], [7]] :: ·)) checked1424)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 3], [6], [1], [5], [4, 7]] :: ·)) checked1425)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 3, 6], [1], [5], [4, 7]] :: ·)) checked1426)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 3, 6], [1], [5], [4, 7]] :: ·)) checked1427)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [3, 6], [1, 5], [4, 7]] :: ·)) checked1428)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 3, 6], [1, 5], [4, 7]] :: ·)) checked1429)
      (rfl : ([] : List Schedule) = []))))))))))))))

def out1437 : List Schedule := [] ++ (out247.map ([[0, 2, 3], [1], [6], [4], [5], [7]] :: ·) ++
  out1406.map ([[0, 2], [3], [1, 6], [4], [5], [7]] :: ·) ++
  out1419.map ([[0], [2, 3], [1, 6], [4], [5], [7]] :: ·) ++
  out968.map ([[0, 2], [3], [1], [6], [4, 5], [7]] :: ·) ++
  out983.map ([[0], [2, 3], [1], [6], [4, 5], [7]] :: ·) ++
  out1430.map ([[0], [2], [3], [1, 6], [4, 5], [7]] :: ·) ++
  out1431.map ([[0, 2, 3], [1, 6], [4, 5], [7]] :: ·) ++
  out1432.map ([[0, 2, 3], [1], [6], [4], [5, 7]] :: ·) ++
  out1433.map ([[0, 2, 3], [1], [6], [4, 5, 7]] :: ·) ++
  out1434.map ([[0, 2], [3], [1, 6], [4, 5, 7]] :: ·) ++
  out1435.map ([[0], [2, 3], [1, 6], [4, 5, 7]] :: ·) ++
  out1436.map ([[0, 2, 3], [1, 6], [4, 5, 7]] :: ·) ++ [])

theorem checked1437 : fastSearch 7 12 [0, 2, 3, 1, 6, 4, 5, 7] = out1437 :=
  (fastSearch_step 7 11 [0, 2, 3, 1, 6, 4, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 3, 1, 6, 4, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 11 (afterEvent e)).map (e :: ·)) next1437).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 3], [1], [6], [4], [5], [7]] :: ·)) checked247)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [3], [1, 6], [4], [5], [7]] :: ·)) checked1406)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 3], [1, 6], [4], [5], [7]] :: ·)) checked1419)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [3], [1], [6], [4, 5], [7]] :: ·)) checked968)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 3], [1], [6], [4, 5], [7]] :: ·)) checked983)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [3], [1, 6], [4, 5], [7]] :: ·)) checked1430)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 3], [1, 6], [4, 5], [7]] :: ·)) checked1431)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 3], [1], [6], [4], [5, 7]] :: ·)) checked1432)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 3], [1], [6], [4, 5, 7]] :: ·)) checked1433)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [3], [1, 6], [4, 5, 7]] :: ·)) checked1434)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 3], [1, 6], [4, 5, 7]] :: ·)) checked1435)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 3], [1, 6], [4, 5, 7]] :: ·)) checked1436)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out1442 : List Schedule := [] ++ (out1438.map ([[2], [0, 6], [1, 4], [3], [5], [7]] :: ·) ++
  out1439.map ([[2], [0, 6], [1], [4], [3, 5], [7]] :: ·) ++
  out1440.map ([[2], [0], [6], [1, 4], [3, 5], [7]] :: ·) ++
  out1441.map ([[2], [0, 6], [1, 4], [3, 5, 7]] :: ·) ++ [])

theorem checked1442 : fastSearch 7 11 [2, 0, 6, 1, 4, 3, 5, 7] = out1442 :=
  (fastSearch_step 7 10 [2, 0, 6, 1, 4, 3, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [2, 0, 6, 1, 4, 3, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next1442).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 6], [1, 4], [3], [5], [7]] :: ·)) checked1438)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 6], [1], [4], [3, 5], [7]] :: ·)) checked1439)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [6], [1, 4], [3, 5], [7]] :: ·)) checked1440)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 6], [1, 4], [3, 5, 7]] :: ·)) checked1441)
      (rfl : ([] : List Schedule) = [])))))))

def out1445 : List Schedule := [] ++ (out1442.map ([[0, 2], [1, 6], [4], [3], [5], [7]] :: ·) ++
  out661.map ([[0, 2], [1], [6], [4], [3, 5], [7]] :: ·) ++
  out1443.map ([[0], [2], [1, 6], [4], [3, 5], [7]] :: ·) ++
  out1444.map ([[0, 2], [1, 6], [4], [3, 5, 7]] :: ·) ++ [])

theorem checked1445 : fastSearch 7 12 [0, 2, 1, 6, 4, 3, 5, 7] = out1445 :=
  (fastSearch_step 7 11 [0, 2, 1, 6, 4, 3, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 1, 6, 4, 3, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 11 (afterEvent e)).map (e :: ·)) next1445).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1, 6], [4], [3], [5], [7]] :: ·)) checked1442)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1], [6], [4], [3, 5], [7]] :: ·)) checked661)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 6], [4], [3, 5], [7]] :: ·)) checked1443)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1, 6], [4], [3, 5, 7]] :: ·)) checked1444)
      (rfl : ([] : List Schedule) = [])))))))

def out1451 : List Schedule := [] ++ (out1363.map ([[0, 2], [1, 3], [4], [6], [5], [7]] :: ·) ++
  out648.map ([[0, 2], [1], [3, 4], [6], [5], [7]] :: ·) ++
  out1381.map ([[0], [2], [1, 3, 4], [6], [5], [7]] :: ·) ++
  out1394.map ([[0, 2], [1], [3], [4, 6], [5], [7]] :: ·) ++
  out1437.map ([[0], [2], [1, 3], [4, 6], [5], [7]] :: ·) ++
  out1445.map ([[0], [2], [1], [3, 4, 6], [5], [7]] :: ·) ++
  out1446.map ([[0], [2], [1, 3, 4], [6], [5, 7]] :: ·) ++
  out1447.map ([[0, 2], [1, 3], [4, 6], [5, 7]] :: ·) ++
  out1448.map ([[0], [2], [1], [3, 4, 6], [5, 7]] :: ·) ++
  out1449.map ([[0], [2], [1, 3, 4, 6], [5, 7]] :: ·) ++
  out1450.map ([[0, 2], [1, 3, 4, 6], [5, 7]] :: ·) ++ [])

theorem checked1451 : fastSearch 7 13 [0, 2, 1, 3, 4, 6, 5, 7] = out1451 :=
  (fastSearch_step 7 12 [0, 2, 1, 3, 4, 6, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 1, 3, 4, 6, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 12 (afterEvent e)).map (e :: ·)) next1451).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1, 3], [4], [6], [5], [7]] :: ·)) checked1363)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1], [3, 4], [6], [5], [7]] :: ·)) checked648)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 3, 4], [6], [5], [7]] :: ·)) checked1381)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1], [3], [4, 6], [5], [7]] :: ·)) checked1394)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 3], [4, 6], [5], [7]] :: ·)) checked1437)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1], [3, 4, 6], [5], [7]] :: ·)) checked1445)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 3, 4], [6], [5, 7]] :: ·)) checked1446)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1, 3], [4, 6], [5, 7]] :: ·)) checked1447)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1], [3, 4, 6], [5, 7]] :: ·)) checked1448)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 3, 4, 6], [5, 7]] :: ·)) checked1449)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1, 3, 4, 6], [5, 7]] :: ·)) checked1450)
      (rfl : ([] : List Schedule) = []))))))))))))))

def out1466 : List Schedule := [] ++ (out1454.map ([[3, 4], [0, 1], [6], [2], [5], [7]] :: ·) ++
  out1455.map ([[3, 4], [0], [1, 6], [2], [5], [7]] :: ·) ++
  out1456.map ([[3], [4], [0, 1, 6], [2], [5], [7]] :: ·) ++
  out1457.map ([[3, 4], [0], [1], [6], [2, 5], [7]] :: ·) ++
  out1458.map ([[3], [4], [0, 1], [6], [2, 5], [7]] :: ·) ++
  out1459.map ([[3], [4], [0], [1, 6], [2, 5], [7]] :: ·) ++
  out1460.map ([[3, 4], [0, 1, 6], [2, 5], [7]] :: ·) ++
  out1461.map ([[3], [4], [0, 1, 6], [2], [5, 7]] :: ·) ++
  out1462.map ([[3, 4], [0, 1], [6], [2, 5, 7]] :: ·) ++
  out1463.map ([[3, 4], [0], [1, 6], [2, 5, 7]] :: ·) ++
  out1464.map ([[3], [4], [0, 1, 6], [2, 5, 7]] :: ·) ++
  out1465.map ([[3, 4], [0, 1, 6], [2, 5, 7]] :: ·) ++ [])

theorem checked1466 : fastSearch 7 10 [3, 4, 0, 1, 6, 2, 5, 7] = out1466 :=
  (fastSearch_step 7 9 [3, 4, 0, 1, 6, 2, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [3, 4, 0, 1, 6, 2, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 9 (afterEvent e)).map (e :: ·)) next1466).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[3, 4], [0, 1], [6], [2], [5], [7]] :: ·)) checked1454)
      (congrArg₂ List.append (congrArg (List.map ([[3, 4], [0], [1, 6], [2], [5], [7]] :: ·)) checked1455)
      (congrArg₂ List.append (congrArg (List.map ([[3], [4], [0, 1, 6], [2], [5], [7]] :: ·)) checked1456)
      (congrArg₂ List.append (congrArg (List.map ([[3, 4], [0], [1], [6], [2, 5], [7]] :: ·)) checked1457)
      (congrArg₂ List.append (congrArg (List.map ([[3], [4], [0, 1], [6], [2, 5], [7]] :: ·)) checked1458)
      (congrArg₂ List.append (congrArg (List.map ([[3], [4], [0], [1, 6], [2, 5], [7]] :: ·)) checked1459)
      (congrArg₂ List.append (congrArg (List.map ([[3, 4], [0, 1, 6], [2, 5], [7]] :: ·)) checked1460)
      (congrArg₂ List.append (congrArg (List.map ([[3], [4], [0, 1, 6], [2], [5, 7]] :: ·)) checked1461)
      (congrArg₂ List.append (congrArg (List.map ([[3, 4], [0, 1], [6], [2, 5, 7]] :: ·)) checked1462)
      (congrArg₂ List.append (congrArg (List.map ([[3, 4], [0], [1, 6], [2, 5, 7]] :: ·)) checked1463)
      (congrArg₂ List.append (congrArg (List.map ([[3], [4], [0, 1, 6], [2, 5, 7]] :: ·)) checked1464)
      (congrArg₂ List.append (congrArg (List.map ([[3, 4], [0, 1, 6], [2, 5, 7]] :: ·)) checked1465)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out1468 : List Schedule := [] ++ (out1453.map ([[3], [0, 4], [1, 2], [6], [5], [7]] :: ·) ++
  out1466.map ([[3], [0, 4], [1], [2, 6], [5], [7]] :: ·) ++
  out253.map ([[3], [0], [4], [1, 2, 6], [5], [7]] :: ·) ++
  out1467.map ([[3], [0], [4], [1, 2, 6], [5, 7]] :: ·) ++ [])

theorem checked1468 : fastSearch 7 11 [3, 0, 4, 1, 2, 6, 5, 7] = out1468 :=
  (fastSearch_step 7 10 [3, 0, 4, 1, 2, 6, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [3, 0, 4, 1, 2, 6, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next1468).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 4], [1, 2], [6], [5], [7]] :: ·)) checked1453)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 4], [1], [2, 6], [5], [7]] :: ·)) checked1466)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0], [4], [1, 2, 6], [5], [7]] :: ·)) checked253)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0], [4], [1, 2, 6], [5, 7]] :: ·)) checked1467)
      (rfl : ([] : List Schedule) = [])))))))

def out1479 : List Schedule := [] ++ (out1469.map ([[3], [0, 1, 4], [6], [2], [5], [7]] :: ·) ++
  out189.map ([[3], [0, 1], [4, 6], [2], [5], [7]] :: ·) ++
  out1470.map ([[3], [0], [1, 4, 6], [2], [5], [7]] :: ·) ++
  out191.map ([[3], [0, 1], [4], [6], [2, 5], [7]] :: ·) ++
  out1471.map ([[3], [0], [1, 4], [6], [2, 5], [7]] :: ·) ++
  out1472.map ([[3], [0], [1], [4, 6], [2, 5], [7]] :: ·) ++
  out1473.map ([[3], [0, 1, 4], [6], [2], [5, 7]] :: ·) ++
  out1474.map ([[3], [0], [1, 4, 6], [2], [5, 7]] :: ·) ++
  out1475.map ([[3], [0, 1, 4, 6], [2], [5, 7]] :: ·) ++
  out1476.map ([[3], [0, 1, 4], [6], [2, 5, 7]] :: ·) ++
  out197.map ([[3], [0, 1], [4, 6], [2, 5, 7]] :: ·) ++
  out1477.map ([[3], [0], [1, 4, 6], [2, 5, 7]] :: ·) ++
  out1478.map ([[3], [0, 1, 4, 6], [2, 5, 7]] :: ·) ++ [])

theorem checked1479 : fastSearch 7 11 [3, 0, 1, 4, 6, 2, 5, 7] = out1479 :=
  (fastSearch_step 7 10 [3, 0, 1, 4, 6, 2, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [3, 0, 1, 4, 6, 2, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next1479).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 1, 4], [6], [2], [5], [7]] :: ·)) checked1469)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 1], [4, 6], [2], [5], [7]] :: ·)) checked189)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0], [1, 4, 6], [2], [5], [7]] :: ·)) checked1470)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 1], [4], [6], [2, 5], [7]] :: ·)) checked191)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0], [1, 4], [6], [2, 5], [7]] :: ·)) checked1471)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0], [1], [4, 6], [2, 5], [7]] :: ·)) checked1472)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 1, 4], [6], [2], [5, 7]] :: ·)) checked1473)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0], [1, 4, 6], [2], [5, 7]] :: ·)) checked1474)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 1, 4, 6], [2], [5, 7]] :: ·)) checked1475)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 1, 4], [6], [2, 5, 7]] :: ·)) checked1476)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 1], [4, 6], [2, 5, 7]] :: ·)) checked197)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0], [1, 4, 6], [2, 5, 7]] :: ·)) checked1477)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 1, 4, 6], [2, 5, 7]] :: ·)) checked1478)
      (rfl : ([] : List Schedule) = []))))))))))))))))

def out1492 : List Schedule := [] ++ (out1481.map ([[3], [0, 4, 6], [1], [2], [5], [7]] :: ·) ++
  out1482.map ([[3], [0, 4], [6], [1, 2], [5], [7]] :: ·) ++
  out1483.map ([[3], [0], [4, 6], [1, 2], [5], [7]] :: ·) ++
  out1459.map ([[3], [0, 4], [6], [1], [2, 5], [7]] :: ·) ++
  out1484.map ([[3], [0], [4, 6], [1], [2, 5], [7]] :: ·) ++
  out1485.map ([[3], [0], [4], [6], [1, 2, 5], [7]] :: ·) ++
  out1486.map ([[3], [0, 4, 6], [1, 2, 5], [7]] :: ·) ++
  out1487.map ([[3], [0, 4, 6], [1], [2], [5, 7]] :: ·) ++
  out1488.map ([[3], [0, 4, 6], [1], [2, 5, 7]] :: ·) ++
  out1489.map ([[3], [0, 4], [6], [1, 2, 5, 7]] :: ·) ++
  out1490.map ([[3], [0], [4, 6], [1, 2, 5, 7]] :: ·) ++
  out1491.map ([[3], [0, 4, 6], [1, 2, 5, 7]] :: ·) ++ [])

theorem checked1492 : fastSearch 7 10 [3, 0, 4, 6, 1, 2, 5, 7] = out1492 :=
  (fastSearch_step 7 9 [3, 0, 4, 6, 1, 2, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [3, 0, 4, 6, 1, 2, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 9 (afterEvent e)).map (e :: ·)) next1492).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 4, 6], [1], [2], [5], [7]] :: ·)) checked1481)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 4], [6], [1, 2], [5], [7]] :: ·)) checked1482)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0], [4, 6], [1, 2], [5], [7]] :: ·)) checked1483)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 4], [6], [1], [2, 5], [7]] :: ·)) checked1459)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0], [4, 6], [1], [2, 5], [7]] :: ·)) checked1484)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0], [4], [6], [1, 2, 5], [7]] :: ·)) checked1485)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 4, 6], [1, 2, 5], [7]] :: ·)) checked1486)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 4, 6], [1], [2], [5, 7]] :: ·)) checked1487)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 4, 6], [1], [2, 5, 7]] :: ·)) checked1488)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 4], [6], [1, 2, 5, 7]] :: ·)) checked1489)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0], [4, 6], [1, 2, 5, 7]] :: ·)) checked1490)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 4, 6], [1, 2, 5, 7]] :: ·)) checked1491)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out1505 : List Schedule := [] ++ (out1495.map ([[0, 3, 4], [6], [1], [5], [2], [7]] :: ·) ++
  out1484.map ([[0, 3], [4, 6], [1], [5], [2], [7]] :: ·) ++
  out1496.map ([[0], [3, 4, 6], [1], [5], [2], [7]] :: ·) ++
  out1497.map ([[0, 3], [4], [6], [1, 5], [2], [7]] :: ·) ++
  out1498.map ([[0], [3, 4], [6], [1, 5], [2], [7]] :: ·) ++
  out1499.map ([[0], [3], [4, 6], [1, 5], [2], [7]] :: ·) ++
  out1500.map ([[0, 3, 4], [6], [1], [5], [2, 7]] :: ·) ++
  out1501.map ([[0], [3, 4, 6], [1], [5], [2, 7]] :: ·) ++
  out1502.map ([[0, 3, 4, 6], [1], [5], [2, 7]] :: ·) ++
  out1503.map ([[0, 3], [4, 6], [1, 5], [2, 7]] :: ·) ++
  out1504.map ([[0, 3, 4, 6], [1, 5], [2, 7]] :: ·) ++ [])

theorem checked1505 : fastSearch 7 10 [0, 3, 4, 6, 1, 5, 2, 7] = out1505 :=
  (fastSearch_step 7 9 [0, 3, 4, 6, 1, 5, 2, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 3, 4, 6, 1, 5, 2, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 9 (afterEvent e)).map (e :: ·)) next1505).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 4], [6], [1], [5], [2], [7]] :: ·)) checked1495)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [4, 6], [1], [5], [2], [7]] :: ·)) checked1484)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 4, 6], [1], [5], [2], [7]] :: ·)) checked1496)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [4], [6], [1, 5], [2], [7]] :: ·)) checked1497)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 4], [6], [1, 5], [2], [7]] :: ·)) checked1498)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [4, 6], [1, 5], [2], [7]] :: ·)) checked1499)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 4], [6], [1], [5], [2, 7]] :: ·)) checked1500)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 4, 6], [1], [5], [2, 7]] :: ·)) checked1501)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 4, 6], [1], [5], [2, 7]] :: ·)) checked1502)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [4, 6], [1, 5], [2, 7]] :: ·)) checked1503)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 4, 6], [1, 5], [2, 7]] :: ·)) checked1504)
      (rfl : ([] : List Schedule) = []))))))))))))))

def out1512 : List Schedule := [] ++ (out1480.map ([[0, 3, 4], [1], [6], [2], [5], [7]] :: ·) ++
  out1492.map ([[0, 3], [4], [1, 6], [2], [5], [7]] :: ·) ++
  out1493.map ([[0], [3, 4], [1, 6], [2], [5], [7]] :: ·) ++
  out1471.map ([[0, 3], [4], [1], [6], [2, 5], [7]] :: ·) ++
  out1494.map ([[0], [3, 4], [1], [6], [2, 5], [7]] :: ·) ++
  out1505.map ([[0], [3], [4], [1, 6], [2, 5], [7]] :: ·) ++
  out1506.map ([[0, 3, 4], [1, 6], [2, 5], [7]] :: ·) ++
  out1507.map ([[0, 3, 4], [1], [6], [2], [5, 7]] :: ·) ++
  out1508.map ([[0, 3, 4], [1], [6], [2, 5, 7]] :: ·) ++
  out1509.map ([[0, 3], [4], [1, 6], [2, 5, 7]] :: ·) ++
  out1510.map ([[0], [3, 4], [1, 6], [2, 5, 7]] :: ·) ++
  out1511.map ([[0, 3, 4], [1, 6], [2, 5, 7]] :: ·) ++ [])

theorem checked1512 : fastSearch 7 11 [0, 3, 4, 1, 6, 2, 5, 7] = out1512 :=
  (fastSearch_step 7 10 [0, 3, 4, 1, 6, 2, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 3, 4, 1, 6, 2, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next1512).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 4], [1], [6], [2], [5], [7]] :: ·)) checked1480)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [4], [1, 6], [2], [5], [7]] :: ·)) checked1492)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 4], [1, 6], [2], [5], [7]] :: ·)) checked1493)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [4], [1], [6], [2, 5], [7]] :: ·)) checked1471)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 4], [1], [6], [2, 5], [7]] :: ·)) checked1494)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [4], [1, 6], [2, 5], [7]] :: ·)) checked1505)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 4], [1, 6], [2, 5], [7]] :: ·)) checked1506)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 4], [1], [6], [2], [5, 7]] :: ·)) checked1507)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 4], [1], [6], [2, 5, 7]] :: ·)) checked1508)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [4], [1, 6], [2, 5, 7]] :: ·)) checked1509)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 4], [1, 6], [2, 5, 7]] :: ·)) checked1510)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 4], [1, 6], [2, 5, 7]] :: ·)) checked1511)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out1514 : List Schedule := [] ++ (out1468.map ([[0, 3], [1, 4], [2], [6], [5], [7]] :: ·) ++
  out1479.map ([[0, 3], [1], [4], [2, 6], [5], [7]] :: ·) ++
  out1512.map ([[0], [3], [1, 4], [2, 6], [5], [7]] :: ·) ++
  out1513.map ([[0, 3], [1, 4], [2, 6], [5, 7]] :: ·) ++ [])

theorem checked1514 : fastSearch 7 12 [0, 3, 1, 4, 2, 6, 5, 7] = out1514 :=
  (fastSearch_step 7 11 [0, 3, 1, 4, 2, 6, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 3, 1, 4, 2, 6, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 11 (afterEvent e)).map (e :: ·)) next1514).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1, 4], [2], [6], [5], [7]] :: ·)) checked1468)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1], [4], [2, 6], [5], [7]] :: ·)) checked1479)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1, 4], [2, 6], [5], [7]] :: ·)) checked1512)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1, 4], [2, 6], [5, 7]] :: ·)) checked1513)
      (rfl : ([] : List Schedule) = [])))))))

def out1520 : List Schedule := [] ++ (out1517.map ([[3], [0, 6], [1, 4], [2], [5], [7]] :: ·) ++
  out1518.map ([[3], [0, 6], [1], [4], [2, 5], [7]] :: ·) ++
  out1484.map ([[3], [0], [6], [1, 4], [2, 5], [7]] :: ·) ++
  out1519.map ([[3], [0, 6], [1, 4], [2, 5, 7]] :: ·) ++ [])

theorem checked1520 : fastSearch 7 10 [3, 0, 6, 1, 4, 2, 5, 7] = out1520 :=
  (fastSearch_step 7 9 [3, 0, 6, 1, 4, 2, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [3, 0, 6, 1, 4, 2, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 9 (afterEvent e)).map (e :: ·)) next1520).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 6], [1, 4], [2], [5], [7]] :: ·)) checked1517)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 6], [1], [4], [2, 5], [7]] :: ·)) checked1518)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0], [6], [1, 4], [2, 5], [7]] :: ·)) checked1484)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 6], [1, 4], [2, 5, 7]] :: ·)) checked1519)
      (rfl : ([] : List Schedule) = [])))))))

def out1528 : List Schedule := [] ++ (out1516.map ([[3], [0, 1, 6], [2], [4], [5], [7]] :: ·) ++
  out189.map ([[3], [0, 1], [6], [2, 4], [5], [7]] :: ·) ++
  out1520.map ([[3], [0], [1, 6], [2, 4], [5], [7]] :: ·) ++
  out1304.map ([[3], [0, 1], [6], [2], [4, 5], [7]] :: ·) ++
  out1521.map ([[3], [0], [1, 6], [2], [4, 5], [7]] :: ·) ++
  out1522.map ([[3], [0], [1], [6], [2, 4, 5], [7]] :: ·) ++
  out1523.map ([[3], [0, 1, 6], [2, 4, 5], [7]] :: ·) ++
  out1524.map ([[3], [0, 1, 6], [2], [4], [5, 7]] :: ·) ++
  out1525.map ([[3], [0, 1, 6], [2], [4, 5, 7]] :: ·) ++
  out1310.map ([[3], [0, 1], [6], [2, 4, 5, 7]] :: ·) ++
  out1526.map ([[3], [0], [1, 6], [2, 4, 5, 7]] :: ·) ++
  out1527.map ([[3], [0, 1, 6], [2, 4, 5, 7]] :: ·) ++ [])

theorem checked1528 : fastSearch 7 11 [3, 0, 1, 6, 2, 4, 5, 7] = out1528 :=
  (fastSearch_step 7 10 [3, 0, 1, 6, 2, 4, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [3, 0, 1, 6, 2, 4, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next1528).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 1, 6], [2], [4], [5], [7]] :: ·)) checked1516)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 1], [6], [2, 4], [5], [7]] :: ·)) checked189)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0], [1, 6], [2, 4], [5], [7]] :: ·)) checked1520)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 1], [6], [2], [4, 5], [7]] :: ·)) checked1304)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0], [1, 6], [2], [4, 5], [7]] :: ·)) checked1521)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0], [1], [6], [2, 4, 5], [7]] :: ·)) checked1522)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 1, 6], [2, 4, 5], [7]] :: ·)) checked1523)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 1, 6], [2], [4], [5, 7]] :: ·)) checked1524)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 1, 6], [2], [4, 5, 7]] :: ·)) checked1525)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 1], [6], [2, 4, 5, 7]] :: ·)) checked1310)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0], [1, 6], [2, 4, 5, 7]] :: ·)) checked1526)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 1, 6], [2, 4, 5, 7]] :: ·)) checked1527)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out1539 : List Schedule := [] ++ (out1529.map ([[0, 3, 6], [2], [1], [4], [5], [7]] :: ·) ++
  out1530.map ([[0, 3], [6], [2], [1, 4], [5], [7]] :: ·) ++
  out1531.map ([[0], [3, 6], [2], [1, 4], [5], [7]] :: ·) ++
  out1532.map ([[0, 3], [6], [2], [1], [4, 5], [7]] :: ·) ++
  out1421.map ([[0], [3, 6], [2], [1], [4, 5], [7]] :: ·) ++
  out1533.map ([[0], [3], [6], [2], [1, 4, 5], [7]] :: ·) ++
  out1534.map ([[0, 3, 6], [2], [1, 4, 5], [7]] :: ·) ++
  out1535.map ([[0, 3, 6], [2], [1], [4], [5, 7]] :: ·) ++
  out1536.map ([[0, 3, 6], [2], [1], [4, 5, 7]] :: ·) ++
  out1418.map ([[0, 3], [6], [2], [1, 4, 5, 7]] :: ·) ++
  out1537.map ([[0], [3, 6], [2], [1, 4, 5, 7]] :: ·) ++
  out1538.map ([[0, 3, 6], [2], [1, 4, 5, 7]] :: ·) ++ [])

theorem checked1539 : fastSearch 7 11 [0, 3, 6, 2, 1, 4, 5, 7] = out1539 :=
  (fastSearch_step 7 10 [0, 3, 6, 2, 1, 4, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 3, 6, 2, 1, 4, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next1539).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 6], [2], [1], [4], [5], [7]] :: ·)) checked1529)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [6], [2], [1, 4], [5], [7]] :: ·)) checked1530)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 6], [2], [1, 4], [5], [7]] :: ·)) checked1531)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [6], [2], [1], [4, 5], [7]] :: ·)) checked1532)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 6], [2], [1], [4, 5], [7]] :: ·)) checked1421)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [6], [2], [1, 4, 5], [7]] :: ·)) checked1533)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 6], [2], [1, 4, 5], [7]] :: ·)) checked1534)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 6], [2], [1], [4], [5, 7]] :: ·)) checked1535)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 6], [2], [1], [4, 5, 7]] :: ·)) checked1536)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [6], [2], [1, 4, 5, 7]] :: ·)) checked1418)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 6], [2], [1, 4, 5, 7]] :: ·)) checked1537)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 6], [2], [1, 4, 5, 7]] :: ·)) checked1538)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out1542 : List Schedule := [] ++ (out1521.map ([[0, 3], [1, 6], [2], [5], [4], [7]] :: ·) ++
  out1170.map ([[0, 3], [1], [6], [2, 5], [4], [7]] :: ·) ++
  out1540.map ([[0], [3], [1, 6], [2, 5], [4], [7]] :: ·) ++
  out1541.map ([[0, 3], [1, 6], [2, 5], [4, 7]] :: ·) ++ [])

theorem checked1542 : fastSearch 7 11 [0, 3, 1, 6, 2, 5, 4, 7] = out1542 :=
  (fastSearch_step 7 10 [0, 3, 1, 6, 2, 5, 4, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 3, 1, 6, 2, 5, 4, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next1542).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1, 6], [2], [5], [4], [7]] :: ·)) checked1521)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1], [6], [2, 5], [4], [7]] :: ·)) checked1170)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1, 6], [2, 5], [4], [7]] :: ·)) checked1540)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1, 6], [2, 5], [4, 7]] :: ·)) checked1541)
      (rfl : ([] : List Schedule) = [])))))))

def out1549 : List Schedule := [] ++ (out1515.map ([[0, 3], [1, 2], [6], [4], [5], [7]] :: ·) ++
  out1528.map ([[0, 3], [1], [2, 6], [4], [5], [7]] :: ·) ++
  out1539.map ([[0], [3], [1, 2, 6], [4], [5], [7]] :: ·) ++
  out1148.map ([[0, 3], [1], [2], [6], [4, 5], [7]] :: ·) ++
  out983.map ([[0], [3], [1, 2], [6], [4, 5], [7]] :: ·) ++
  out1542.map ([[0], [3], [1], [2, 6], [4, 5], [7]] :: ·) ++
  out1543.map ([[0, 3], [1, 2, 6], [4, 5], [7]] :: ·) ++
  out1544.map ([[0], [3], [1, 2, 6], [4], [5, 7]] :: ·) ++
  out1545.map ([[0, 3], [1, 2], [6], [4, 5, 7]] :: ·) ++
  out1546.map ([[0, 3], [1], [2, 6], [4, 5, 7]] :: ·) ++
  out1547.map ([[0], [3], [1, 2, 6], [4, 5, 7]] :: ·) ++
  out1548.map ([[0, 3], [1, 2, 6], [4, 5, 7]] :: ·) ++ [])

theorem checked1549 : fastSearch 7 12 [0, 3, 1, 2, 6, 4, 5, 7] = out1549 :=
  (fastSearch_step 7 11 [0, 3, 1, 2, 6, 4, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 3, 1, 2, 6, 4, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 11 (afterEvent e)).map (e :: ·)) next1549).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1, 2], [6], [4], [5], [7]] :: ·)) checked1515)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1], [2, 6], [4], [5], [7]] :: ·)) checked1528)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1, 2, 6], [4], [5], [7]] :: ·)) checked1539)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1], [2], [6], [4, 5], [7]] :: ·)) checked1148)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1, 2], [6], [4, 5], [7]] :: ·)) checked983)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1], [2, 6], [4, 5], [7]] :: ·)) checked1542)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1, 2, 6], [4, 5], [7]] :: ·)) checked1543)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1, 2, 6], [4], [5, 7]] :: ·)) checked1544)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1, 2], [6], [4, 5, 7]] :: ·)) checked1545)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1], [2, 6], [4, 5, 7]] :: ·)) checked1546)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1, 2, 6], [4, 5, 7]] :: ·)) checked1547)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1, 2, 6], [4, 5, 7]] :: ·)) checked1548)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out1563 : List Schedule := [] ++ (out1550.map ([[0, 1, 3], [6], [4], [2], [5], [7]] :: ·) ++
  out1551.map ([[0, 1], [3, 6], [4], [2], [5], [7]] :: ·) ++
  out1552.map ([[0], [1, 3, 6], [4], [2], [5], [7]] :: ·) ++
  out1553.map ([[0, 1], [3], [6], [4], [2, 5], [7]] :: ·) ++
  out1554.map ([[0], [1, 3], [6], [4], [2, 5], [7]] :: ·) ++
  out1555.map ([[0], [1], [3, 6], [4], [2, 5], [7]] :: ·) ++
  out1556.map ([[0, 1, 3], [6], [4], [2], [5, 7]] :: ·) ++
  out1557.map ([[0], [1, 3, 6], [4], [2], [5, 7]] :: ·) ++
  out1558.map ([[0, 1, 3, 6], [4], [2], [5, 7]] :: ·) ++
  out1559.map ([[0, 1, 3], [6], [4], [2, 5, 7]] :: ·) ++
  out1560.map ([[0, 1], [3, 6], [4], [2, 5, 7]] :: ·) ++
  out1561.map ([[0], [1, 3, 6], [4], [2, 5, 7]] :: ·) ++
  out1562.map ([[0, 1, 3, 6], [4], [2, 5, 7]] :: ·) ++ [])

theorem checked1563 : fastSearch 7 12 [0, 1, 3, 6, 4, 2, 5, 7] = out1563 :=
  (fastSearch_step 7 11 [0, 1, 3, 6, 4, 2, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 3, 6, 4, 2, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 11 (afterEvent e)).map (e :: ·)) next1563).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [6], [4], [2], [5], [7]] :: ·)) checked1550)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [3, 6], [4], [2], [5], [7]] :: ·)) checked1551)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3, 6], [4], [2], [5], [7]] :: ·)) checked1552)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [3], [6], [4], [2, 5], [7]] :: ·)) checked1553)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3], [6], [4], [2, 5], [7]] :: ·)) checked1554)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3, 6], [4], [2, 5], [7]] :: ·)) checked1555)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [6], [4], [2], [5, 7]] :: ·)) checked1556)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3, 6], [4], [2], [5, 7]] :: ·)) checked1557)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3, 6], [4], [2], [5, 7]] :: ·)) checked1558)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [6], [4], [2, 5, 7]] :: ·)) checked1559)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [3, 6], [4], [2, 5, 7]] :: ·)) checked1560)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3, 6], [4], [2, 5, 7]] :: ·)) checked1561)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3, 6], [4], [2, 5, 7]] :: ·)) checked1562)
      (rfl : ([] : List Schedule) = []))))))))))))))))

def out1568 : List Schedule := [] ++ (out1452.map ([[0, 1, 3], [2], [4], [6], [5], [7]] :: ·) ++
  out207.map ([[0, 1], [3], [2, 4], [6], [5], [7]] :: ·) ++
  out1514.map ([[0], [1, 3], [2, 4], [6], [5], [7]] :: ·) ++
  out1319.map ([[0, 1], [3], [2], [4, 6], [5], [7]] :: ·) ++
  out1549.map ([[0], [1, 3], [2], [4, 6], [5], [7]] :: ·) ++
  out1563.map ([[0], [1], [3], [2, 4, 6], [5], [7]] :: ·) ++
  out1564.map ([[0, 1, 3], [2, 4, 6], [5], [7]] :: ·) ++
  out1565.map ([[0, 1, 3], [2], [4], [6], [5, 7]] :: ·) ++
  out1566.map ([[0], [1], [3], [2, 4, 6], [5, 7]] :: ·) ++
  out1567.map ([[0, 1, 3], [2, 4, 6], [5, 7]] :: ·) ++ [])

theorem checked1568 : fastSearch 7 13 [0, 1, 3, 2, 4, 6, 5, 7] = out1568 :=
  (fastSearch_step 7 12 [0, 1, 3, 2, 4, 6, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 3, 2, 4, 6, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 12 (afterEvent e)).map (e :: ·)) next1568).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [2], [4], [6], [5], [7]] :: ·)) checked1452)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [3], [2, 4], [6], [5], [7]] :: ·)) checked207)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3], [2, 4], [6], [5], [7]] :: ·)) checked1514)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [3], [2], [4, 6], [5], [7]] :: ·)) checked1319)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3], [2], [4, 6], [5], [7]] :: ·)) checked1549)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3], [2, 4, 6], [5], [7]] :: ·)) checked1563)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [2, 4, 6], [5], [7]] :: ·)) checked1564)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [2], [4], [6], [5, 7]] :: ·)) checked1565)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3], [2, 4, 6], [5, 7]] :: ·)) checked1566)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [2, 4, 6], [5, 7]] :: ·)) checked1567)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out1573 : List Schedule := [] ++ (out1569.map ([[0, 4], [2], [1, 3], [6], [5], [7]] :: ·) ++
  out1570.map ([[0, 4], [2], [1], [3, 6], [5], [7]] :: ·) ++
  out1571.map ([[0], [4], [2], [1, 3, 6], [5], [7]] :: ·) ++
  out1572.map ([[0], [4], [2], [1, 3, 6], [5, 7]] :: ·) ++ [])

theorem checked1573 : fastSearch 7 12 [0, 4, 2, 1, 3, 6, 5, 7] = out1573 :=
  (fastSearch_step 7 11 [0, 4, 2, 1, 3, 6, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 4, 2, 1, 3, 6, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 11 (afterEvent e)).map (e :: ·)) next1573).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [2], [1, 3], [6], [5], [7]] :: ·)) checked1569)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [2], [1], [3, 6], [5], [7]] :: ·)) checked1570)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [2], [1, 3, 6], [5], [7]] :: ·)) checked1571)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [2], [1, 3, 6], [5, 7]] :: ·)) checked1572)
      (rfl : ([] : List Schedule) = [])))))))

def out1578 : List Schedule := [] ++ (out1574.map ([[1, 4], [2], [0, 6], [3], [5], [7]] :: ·) ++
  out1575.map ([[1, 4], [2], [0], [6], [3, 5], [7]] :: ·) ++
  out1576.map ([[1], [4], [2], [0, 6], [3, 5], [7]] :: ·) ++
  out1577.map ([[1, 4], [2], [0, 6], [3, 5, 7]] :: ·) ++ [])

theorem checked1578 : fastSearch 7 11 [1, 4, 2, 0, 6, 3, 5, 7] = out1578 :=
  (fastSearch_step 7 10 [1, 4, 2, 0, 6, 3, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 4, 2, 0, 6, 3, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next1578).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [2], [0, 6], [3], [5], [7]] :: ·)) checked1574)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [2], [0], [6], [3, 5], [7]] :: ·)) checked1575)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [2], [0, 6], [3, 5], [7]] :: ·)) checked1576)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [2], [0, 6], [3, 5, 7]] :: ·)) checked1577)
      (rfl : ([] : List Schedule) = [])))))))

def out1583 : List Schedule := [] ++ (out1579.map ([[1, 2], [0, 6], [4], [3], [5], [7]] :: ·) ++
  out1580.map ([[1, 2], [0], [6], [4], [3, 5], [7]] :: ·) ++
  out1581.map ([[1], [2], [0, 6], [4], [3, 5], [7]] :: ·) ++
  out1582.map ([[1, 2], [0, 6], [4], [3, 5, 7]] :: ·) ++ [])

theorem checked1583 : fastSearch 7 11 [1, 2, 0, 6, 4, 3, 5, 7] = out1583 :=
  (fastSearch_step 7 10 [1, 2, 0, 6, 4, 3, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 2, 0, 6, 4, 3, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next1583).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [0, 6], [4], [3], [5], [7]] :: ·)) checked1579)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [0], [6], [4], [3, 5], [7]] :: ·)) checked1580)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [0, 6], [4], [3, 5], [7]] :: ·)) checked1581)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [0, 6], [4], [3, 5, 7]] :: ·)) checked1582)
      (rfl : ([] : List Schedule) = [])))))))

def out1595 : List Schedule := [] ++ (out1578.map ([[1], [0, 2, 4], [6], [3], [5], [7]] :: ·) ++
  out1583.map ([[1], [0, 2], [4, 6], [3], [5], [7]] :: ·) ++
  out1584.map ([[1], [0], [2, 4, 6], [3], [5], [7]] :: ·) ++
  out1585.map ([[1], [0, 2], [4], [6], [3, 5], [7]] :: ·) ++
  out1586.map ([[1], [0], [2, 4], [6], [3, 5], [7]] :: ·) ++
  out1587.map ([[1], [0], [2], [4, 6], [3, 5], [7]] :: ·) ++
  out1588.map ([[1], [0, 2, 4], [6], [3], [5, 7]] :: ·) ++
  out1589.map ([[1], [0], [2, 4, 6], [3], [5, 7]] :: ·) ++
  out1590.map ([[1], [0, 2, 4, 6], [3], [5, 7]] :: ·) ++
  out1591.map ([[1], [0, 2, 4], [6], [3, 5, 7]] :: ·) ++
  out1592.map ([[1], [0, 2], [4, 6], [3, 5, 7]] :: ·) ++
  out1593.map ([[1], [0], [2, 4, 6], [3, 5, 7]] :: ·) ++
  out1594.map ([[1], [0, 2, 4, 6], [3, 5, 7]] :: ·) ++ [])

theorem checked1595 : fastSearch 7 12 [1, 0, 2, 4, 6, 3, 5, 7] = out1595 :=
  (fastSearch_step 7 11 [1, 0, 2, 4, 6, 3, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 2, 4, 6, 3, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 11 (afterEvent e)).map (e :: ·)) next1595).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2, 4], [6], [3], [5], [7]] :: ·)) checked1578)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2], [4, 6], [3], [5], [7]] :: ·)) checked1583)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [2, 4, 6], [3], [5], [7]] :: ·)) checked1584)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2], [4], [6], [3, 5], [7]] :: ·)) checked1585)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [2, 4], [6], [3, 5], [7]] :: ·)) checked1586)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [2], [4, 6], [3, 5], [7]] :: ·)) checked1587)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2, 4], [6], [3], [5, 7]] :: ·)) checked1588)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [2, 4, 6], [3], [5, 7]] :: ·)) checked1589)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2, 4, 6], [3], [5, 7]] :: ·)) checked1590)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2, 4], [6], [3, 5, 7]] :: ·)) checked1591)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2], [4, 6], [3, 5, 7]] :: ·)) checked1592)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [2, 4, 6], [3, 5, 7]] :: ·)) checked1593)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2, 4, 6], [3, 5, 7]] :: ·)) checked1594)
      (rfl : ([] : List Schedule) = []))))))))))))))))

def out1608 : List Schedule := [] ++ (out1597.map ([[0, 2, 6], [4], [1], [3], [5], [7]] :: ·) ++
  out1598.map ([[0, 2], [6], [4], [1, 3], [5], [7]] :: ·) ++
  out1599.map ([[0], [2, 6], [4], [1, 3], [5], [7]] :: ·) ++
  out1440.map ([[0, 2], [6], [4], [1], [3, 5], [7]] :: ·) ++
  out1600.map ([[0], [2, 6], [4], [1], [3, 5], [7]] :: ·) ++
  out1601.map ([[0], [2], [6], [4], [1, 3, 5], [7]] :: ·) ++
  out1602.map ([[0, 2, 6], [4], [1, 3, 5], [7]] :: ·) ++
  out1603.map ([[0, 2, 6], [4], [1], [3], [5, 7]] :: ·) ++
  out1604.map ([[0, 2, 6], [4], [1], [3, 5, 7]] :: ·) ++
  out1605.map ([[0, 2], [6], [4], [1, 3, 5, 7]] :: ·) ++
  out1606.map ([[0], [2, 6], [4], [1, 3, 5, 7]] :: ·) ++
  out1607.map ([[0, 2, 6], [4], [1, 3, 5, 7]] :: ·) ++ [])

theorem checked1608 : fastSearch 7 11 [0, 2, 6, 4, 1, 3, 5, 7] = out1608 :=
  (fastSearch_step 7 10 [0, 2, 6, 4, 1, 3, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 6, 4, 1, 3, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next1608).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 6], [4], [1], [3], [5], [7]] :: ·)) checked1597)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [6], [4], [1, 3], [5], [7]] :: ·)) checked1598)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 6], [4], [1, 3], [5], [7]] :: ·)) checked1599)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [6], [4], [1], [3, 5], [7]] :: ·)) checked1440)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 6], [4], [1], [3, 5], [7]] :: ·)) checked1600)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [6], [4], [1, 3, 5], [7]] :: ·)) checked1601)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 6], [4], [1, 3, 5], [7]] :: ·)) checked1602)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 6], [4], [1], [3], [5, 7]] :: ·)) checked1603)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 6], [4], [1], [3, 5, 7]] :: ·)) checked1604)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [6], [4], [1, 3, 5, 7]] :: ·)) checked1605)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 6], [4], [1, 3, 5, 7]] :: ·)) checked1606)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 6], [4], [1, 3, 5, 7]] :: ·)) checked1607)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out1612 : List Schedule := [] ++ (out1610.map ([[0, 2, 4], [1], [6], [5], [3], [7]] :: ·) ++
  out644.map ([[0, 2], [4], [1, 6], [5], [3], [7]] :: ·) ++
  out652.map ([[0], [2, 4], [1, 6], [5], [3], [7]] :: ·) ++
  out1611.map ([[0, 2, 4], [1], [6], [5], [3, 7]] :: ·) ++ [])

theorem checked1612 : fastSearch 7 11 [0, 2, 4, 1, 6, 5, 3, 7] = out1612 :=
  (fastSearch_step 7 10 [0, 2, 4, 1, 6, 5, 3, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 4, 1, 6, 5, 3, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next1612).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 4], [1], [6], [5], [3], [7]] :: ·)) checked1610)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [4], [1, 6], [5], [3], [7]] :: ·)) checked644)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 4], [1, 6], [5], [3], [7]] :: ·)) checked652)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 4], [1], [6], [5], [3, 7]] :: ·)) checked1611)
      (rfl : ([] : List Schedule) = [])))))))

end MarkedDeterminantCoverage7
