/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/TermPaths/Part03
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/TermPaths/Part03.checked484
   digest: Combine exact sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark7.TermPaths.Part02

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

def out484 : List Schedule := [] ++ (out472.map ([[2, 4], [0, 3], [1], [5], [6], [7]] :: ·) ++
  out473.map ([[2, 4], [0], [3], [1, 5], [6], [7]] :: ·) ++
  out474.map ([[2], [4], [0, 3], [1, 5], [6], [7]] :: ·) ++
  out475.map ([[2, 4], [0], [3], [1], [5, 6], [7]] :: ·) ++
  out476.map ([[2], [4], [0, 3], [1], [5, 6], [7]] :: ·) ++
  out477.map ([[2], [4], [0], [3], [1, 5, 6], [7]] :: ·) ++
  out478.map ([[2, 4], [0, 3], [1, 5, 6], [7]] :: ·) ++
  out479.map ([[2, 4], [0, 3], [1, 5], [6, 7]] :: ·) ++
  out480.map ([[2, 4], [0, 3], [1], [5, 6, 7]] :: ·) ++
  out481.map ([[2, 4], [0], [3], [1, 5, 6, 7]] :: ·) ++
  out482.map ([[2], [4], [0, 3], [1, 5, 6, 7]] :: ·) ++
  out483.map ([[2, 4], [0, 3], [1, 5, 6, 7]] :: ·) ++ [])

theorem checked484 : fastSearch 7 11 [2, 4, 0, 3, 1, 5, 6, 7] = out484 :=
  (fastSearch_step 7 10 [2, 4, 0, 3, 1, 5, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [2, 4, 0, 3, 1, 5, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next484).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [0, 3], [1], [5], [6], [7]] :: ·)) checked472)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [0], [3], [1, 5], [6], [7]] :: ·)) checked473)
      (congrArg₂ List.append (congrArg (List.map ([[2], [4], [0, 3], [1, 5], [6], [7]] :: ·)) checked474)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [0], [3], [1], [5, 6], [7]] :: ·)) checked475)
      (congrArg₂ List.append (congrArg (List.map ([[2], [4], [0, 3], [1], [5, 6], [7]] :: ·)) checked476)
      (congrArg₂ List.append (congrArg (List.map ([[2], [4], [0], [3], [1, 5, 6], [7]] :: ·)) checked477)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [0, 3], [1, 5, 6], [7]] :: ·)) checked478)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [0, 3], [1, 5], [6, 7]] :: ·)) checked479)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [0, 3], [1], [5, 6, 7]] :: ·)) checked480)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [0], [3], [1, 5, 6, 7]] :: ·)) checked481)
      (congrArg₂ List.append (congrArg (List.map ([[2], [4], [0, 3], [1, 5, 6, 7]] :: ·)) checked482)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [0, 3], [1, 5, 6, 7]] :: ·)) checked483)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out503 : List Schedule := [] ++ (out491.map ([[2, 4, 5], [0], [6], [1], [3], [7]] :: ·) ++
  out492.map ([[2, 4], [5], [0, 6], [1], [3], [7]] :: ·) ++
  out493.map ([[2], [4, 5], [0, 6], [1], [3], [7]] :: ·) ++
  out494.map ([[2, 4], [5], [0], [6], [1, 3], [7]] :: ·) ++
  out495.map ([[2], [4, 5], [0], [6], [1, 3], [7]] :: ·) ++
  out496.map ([[2], [4], [5], [0, 6], [1, 3], [7]] :: ·) ++
  out497.map ([[2, 4, 5], [0, 6], [1, 3], [7]] :: ·) ++
  out498.map ([[2, 4, 5], [0], [6], [1], [3, 7]] :: ·) ++
  out499.map ([[2, 4, 5], [0], [6], [1, 3, 7]] :: ·) ++
  out500.map ([[2, 4], [5], [0, 6], [1, 3, 7]] :: ·) ++
  out501.map ([[2], [4, 5], [0, 6], [1, 3, 7]] :: ·) ++
  out502.map ([[2, 4, 5], [0, 6], [1, 3, 7]] :: ·) ++ [])

theorem checked503 : fastSearch 7 9 [2, 4, 5, 0, 6, 1, 3, 7] = out503 :=
  (fastSearch_step 7 8 [2, 4, 5, 0, 6, 1, 3, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [2, 4, 5, 0, 6, 1, 3, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 8 (afterEvent e)).map (e :: ·)) next503).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4, 5], [0], [6], [1], [3], [7]] :: ·)) checked491)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [5], [0, 6], [1], [3], [7]] :: ·)) checked492)
      (congrArg₂ List.append (congrArg (List.map ([[2], [4, 5], [0, 6], [1], [3], [7]] :: ·)) checked493)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [5], [0], [6], [1, 3], [7]] :: ·)) checked494)
      (congrArg₂ List.append (congrArg (List.map ([[2], [4, 5], [0], [6], [1, 3], [7]] :: ·)) checked495)
      (congrArg₂ List.append (congrArg (List.map ([[2], [4], [5], [0, 6], [1, 3], [7]] :: ·)) checked496)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4, 5], [0, 6], [1, 3], [7]] :: ·)) checked497)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4, 5], [0], [6], [1], [3, 7]] :: ·)) checked498)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4, 5], [0], [6], [1, 3, 7]] :: ·)) checked499)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [5], [0, 6], [1, 3, 7]] :: ·)) checked500)
      (congrArg₂ List.append (congrArg (List.map ([[2], [4, 5], [0, 6], [1, 3, 7]] :: ·)) checked501)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4, 5], [0, 6], [1, 3, 7]] :: ·)) checked502)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out505 : List Schedule := [] ++ (out489.map ([[2, 4], [0, 5], [1], [6], [3], [7]] :: ·) ++
  out490.map ([[2, 4], [0], [5], [1, 6], [3], [7]] :: ·) ++
  out503.map ([[2], [4], [0, 5], [1, 6], [3], [7]] :: ·) ++
  out504.map ([[2, 4], [0, 5], [1, 6], [3, 7]] :: ·) ++ [])

theorem checked505 : fastSearch 7 10 [2, 4, 0, 5, 1, 6, 3, 7] = out505 :=
  (fastSearch_step 7 9 [2, 4, 0, 5, 1, 6, 3, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [2, 4, 0, 5, 1, 6, 3, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 9 (afterEvent e)).map (e :: ·)) next505).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [0, 5], [1], [6], [3], [7]] :: ·)) checked489)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [0], [5], [1, 6], [3], [7]] :: ·)) checked490)
      (congrArg₂ List.append (congrArg (List.map ([[2], [4], [0, 5], [1, 6], [3], [7]] :: ·)) checked503)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [0, 5], [1, 6], [3, 7]] :: ·)) checked504)
      (rfl : ([] : List Schedule) = [])))))))

def out512 : List Schedule := [] ++ (out485.map ([[2, 4], [0, 1], [5], [3], [6], [7]] :: ·) ++
  out486.map ([[2, 4], [0], [1, 5], [3], [6], [7]] :: ·) ++
  out487.map ([[2], [4], [0, 1, 5], [3], [6], [7]] :: ·) ++
  out488.map ([[2, 4], [0], [1], [5], [3, 6], [7]] :: ·) ++
  out299.map ([[2], [4], [0, 1], [5], [3, 6], [7]] :: ·) ++
  out505.map ([[2], [4], [0], [1, 5], [3, 6], [7]] :: ·) ++
  out506.map ([[2, 4], [0, 1, 5], [3, 6], [7]] :: ·) ++
  out507.map ([[2], [4], [0, 1, 5], [3], [6, 7]] :: ·) ++
  out508.map ([[2, 4], [0, 1], [5], [3, 6, 7]] :: ·) ++
  out509.map ([[2, 4], [0], [1, 5], [3, 6, 7]] :: ·) ++
  out510.map ([[2], [4], [0, 1, 5], [3, 6, 7]] :: ·) ++
  out511.map ([[2, 4], [0, 1, 5], [3, 6, 7]] :: ·) ++ [])

theorem checked512 : fastSearch 7 11 [2, 4, 0, 1, 5, 3, 6, 7] = out512 :=
  (fastSearch_step 7 10 [2, 4, 0, 1, 5, 3, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [2, 4, 0, 1, 5, 3, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next512).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [0, 1], [5], [3], [6], [7]] :: ·)) checked485)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [0], [1, 5], [3], [6], [7]] :: ·)) checked486)
      (congrArg₂ List.append (congrArg (List.map ([[2], [4], [0, 1, 5], [3], [6], [7]] :: ·)) checked487)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [0], [1], [5], [3, 6], [7]] :: ·)) checked488)
      (congrArg₂ List.append (congrArg (List.map ([[2], [4], [0, 1], [5], [3, 6], [7]] :: ·)) checked299)
      (congrArg₂ List.append (congrArg (List.map ([[2], [4], [0], [1, 5], [3, 6], [7]] :: ·)) checked505)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [0, 1, 5], [3, 6], [7]] :: ·)) checked506)
      (congrArg₂ List.append (congrArg (List.map ([[2], [4], [0, 1, 5], [3], [6, 7]] :: ·)) checked507)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [0, 1], [5], [3, 6, 7]] :: ·)) checked508)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [0], [1, 5], [3, 6, 7]] :: ·)) checked509)
      (congrArg₂ List.append (congrArg (List.map ([[2], [4], [0, 1, 5], [3, 6, 7]] :: ·)) checked510)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [0, 1, 5], [3, 6, 7]] :: ·)) checked511)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out522 : List Schedule := [] ++ (out514.map ([[2, 4], [0, 1], [3], [6], [5], [7]] :: ·) ++
  out475.map ([[2, 4], [0], [1, 3], [6], [5], [7]] :: ·) ++
  out515.map ([[2], [4], [0, 1, 3], [6], [5], [7]] :: ·) ++
  out516.map ([[2, 4], [0], [1], [3, 6], [5], [7]] :: ·) ++
  out405.map ([[2], [4], [0, 1], [3, 6], [5], [7]] :: ·) ++
  out517.map ([[2], [4], [0], [1, 3, 6], [5], [7]] :: ·) ++
  out518.map ([[2], [4], [0, 1, 3], [6], [5, 7]] :: ·) ++
  out438.map ([[2, 4], [0, 1], [3, 6], [5, 7]] :: ·) ++
  out519.map ([[2], [4], [0], [1, 3, 6], [5, 7]] :: ·) ++
  out520.map ([[2], [4], [0, 1, 3, 6], [5, 7]] :: ·) ++
  out521.map ([[2, 4], [0, 1, 3, 6], [5, 7]] :: ·) ++ [])

theorem checked522 : fastSearch 7 11 [2, 4, 0, 1, 3, 6, 5, 7] = out522 :=
  (fastSearch_step 7 10 [2, 4, 0, 1, 3, 6, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [2, 4, 0, 1, 3, 6, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next522).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [0, 1], [3], [6], [5], [7]] :: ·)) checked514)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [0], [1, 3], [6], [5], [7]] :: ·)) checked475)
      (congrArg₂ List.append (congrArg (List.map ([[2], [4], [0, 1, 3], [6], [5], [7]] :: ·)) checked515)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [0], [1], [3, 6], [5], [7]] :: ·)) checked516)
      (congrArg₂ List.append (congrArg (List.map ([[2], [4], [0, 1], [3, 6], [5], [7]] :: ·)) checked405)
      (congrArg₂ List.append (congrArg (List.map ([[2], [4], [0], [1, 3, 6], [5], [7]] :: ·)) checked517)
      (congrArg₂ List.append (congrArg (List.map ([[2], [4], [0, 1, 3], [6], [5, 7]] :: ·)) checked518)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [0, 1], [3, 6], [5, 7]] :: ·)) checked438)
      (congrArg₂ List.append (congrArg (List.map ([[2], [4], [0], [1, 3, 6], [5, 7]] :: ·)) checked519)
      (congrArg₂ List.append (congrArg (List.map ([[2], [4], [0, 1, 3, 6], [5, 7]] :: ·)) checked520)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [0, 1, 3, 6], [5, 7]] :: ·)) checked521)
      (rfl : ([] : List Schedule) = []))))))))))))))

def out535 : List Schedule := [] ++ (out523.map ([[2, 4], [0, 3], [6], [1], [5], [7]] :: ·) ++
  out524.map ([[2, 4], [0], [3, 6], [1], [5], [7]] :: ·) ++
  out525.map ([[2], [4], [0, 3, 6], [1], [5], [7]] :: ·) ++
  out526.map ([[2, 4], [0], [3], [6], [1, 5], [7]] :: ·) ++
  out527.map ([[2], [4], [0, 3], [6], [1, 5], [7]] :: ·) ++
  out528.map ([[2], [4], [0], [3, 6], [1, 5], [7]] :: ·) ++
  out529.map ([[2, 4], [0, 3, 6], [1, 5], [7]] :: ·) ++
  out530.map ([[2], [4], [0, 3, 6], [1], [5, 7]] :: ·) ++
  out531.map ([[2, 4], [0, 3], [6], [1, 5, 7]] :: ·) ++
  out532.map ([[2, 4], [0], [3, 6], [1, 5, 7]] :: ·) ++
  out533.map ([[2], [4], [0, 3, 6], [1, 5, 7]] :: ·) ++
  out534.map ([[2, 4], [0, 3, 6], [1, 5, 7]] :: ·) ++ [])

theorem checked535 : fastSearch 7 10 [2, 4, 0, 3, 6, 1, 5, 7] = out535 :=
  (fastSearch_step 7 9 [2, 4, 0, 3, 6, 1, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [2, 4, 0, 3, 6, 1, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 9 (afterEvent e)).map (e :: ·)) next535).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [0, 3], [6], [1], [5], [7]] :: ·)) checked523)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [0], [3, 6], [1], [5], [7]] :: ·)) checked524)
      (congrArg₂ List.append (congrArg (List.map ([[2], [4], [0, 3, 6], [1], [5], [7]] :: ·)) checked525)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [0], [3], [6], [1, 5], [7]] :: ·)) checked526)
      (congrArg₂ List.append (congrArg (List.map ([[2], [4], [0, 3], [6], [1, 5], [7]] :: ·)) checked527)
      (congrArg₂ List.append (congrArg (List.map ([[2], [4], [0], [3, 6], [1, 5], [7]] :: ·)) checked528)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [0, 3, 6], [1, 5], [7]] :: ·)) checked529)
      (congrArg₂ List.append (congrArg (List.map ([[2], [4], [0, 3, 6], [1], [5, 7]] :: ·)) checked530)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [0, 3], [6], [1, 5, 7]] :: ·)) checked531)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [0], [3, 6], [1, 5, 7]] :: ·)) checked532)
      (congrArg₂ List.append (congrArg (List.map ([[2], [4], [0, 3, 6], [1, 5, 7]] :: ·)) checked533)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [0, 3, 6], [1, 5, 7]] :: ·)) checked534)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out536 : List Schedule := [] ++ (out535.map ([[2], [0, 4], [3], [1, 6], [5], [7]] :: ·) ++ [])

theorem checked536 : fastSearch 7 11 [2, 0, 4, 3, 1, 6, 5, 7] = out536 :=
  (fastSearch_step 7 10 [2, 0, 4, 3, 1, 6, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [2, 0, 4, 3, 1, 6, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next536).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 4], [3], [1, 6], [5], [7]] :: ·)) checked535)
      (rfl : ([] : List Schedule) = []))))

def out543 : List Schedule := [] ++ (out484.map ([[2], [0, 4], [1, 3], [5], [6], [7]] :: ·) ++
  out512.map ([[2], [0, 4], [1], [3, 5], [6], [7]] :: ·) ++
  out513.map ([[2], [0], [4], [1, 3, 5], [6], [7]] :: ·) ++
  out522.map ([[2], [0, 4], [1], [3], [5, 6], [7]] :: ·) ++
  out536.map ([[2], [0], [4], [1, 3], [5, 6], [7]] :: ·) ++
  out537.map ([[2], [0], [4], [1], [3, 5, 6], [7]] :: ·) ++
  out538.map ([[2], [0], [4], [1, 3, 5], [6, 7]] :: ·) ++
  out539.map ([[2], [0, 4], [1, 3], [5, 6, 7]] :: ·) ++
  out540.map ([[2], [0, 4], [1], [3, 5, 6, 7]] :: ·) ++
  out541.map ([[2], [0], [4], [1, 3, 5, 6, 7]] :: ·) ++
  out542.map ([[2], [0, 4], [1, 3, 5, 6, 7]] :: ·) ++ [])

theorem checked543 : fastSearch 7 12 [2, 0, 4, 1, 3, 5, 6, 7] = out543 :=
  (fastSearch_step 7 11 [2, 0, 4, 1, 3, 5, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [2, 0, 4, 1, 3, 5, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 11 (afterEvent e)).map (e :: ·)) next543).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 4], [1, 3], [5], [6], [7]] :: ·)) checked484)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 4], [1], [3, 5], [6], [7]] :: ·)) checked512)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [4], [1, 3, 5], [6], [7]] :: ·)) checked513)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 4], [1], [3], [5, 6], [7]] :: ·)) checked522)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [4], [1, 3], [5, 6], [7]] :: ·)) checked536)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [4], [1], [3, 5, 6], [7]] :: ·)) checked537)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [4], [1, 3, 5], [6, 7]] :: ·)) checked538)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 4], [1, 3], [5, 6, 7]] :: ·)) checked539)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 4], [1], [3, 5, 6, 7]] :: ·)) checked540)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [4], [1, 3, 5, 6, 7]] :: ·)) checked541)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 4], [1, 3, 5, 6, 7]] :: ·)) checked542)
      (rfl : ([] : List Schedule) = []))))))))))))))

def out549 : List Schedule := [] ++ (out505.map ([[2], [0, 4], [1, 5], [6], [3], [7]] :: ·) ++
  out546.map ([[2], [0, 4], [1], [5, 6], [3], [7]] :: ·) ++
  out547.map ([[2], [0], [4], [1, 5, 6], [3], [7]] :: ·) ++
  out548.map ([[2], [0], [4], [1, 5, 6], [3, 7]] :: ·) ++ [])

theorem checked549 : fastSearch 7 11 [2, 0, 4, 1, 5, 6, 3, 7] = out549 :=
  (fastSearch_step 7 10 [2, 0, 4, 1, 5, 6, 3, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [2, 0, 4, 1, 5, 6, 3, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next549).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 4], [1, 5], [6], [3], [7]] :: ·)) checked505)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 4], [1], [5, 6], [3], [7]] :: ·)) checked546)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [4], [1, 5, 6], [3], [7]] :: ·)) checked547)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [4], [1, 5, 6], [3, 7]] :: ·)) checked548)
      (rfl : ([] : List Schedule) = [])))))))

def out557 : List Schedule := [] ++ (out544.map ([[2], [0, 1, 4], [5], [3], [6], [7]] :: ·) ++
  out303.map ([[2], [0, 1], [4, 5], [3], [6], [7]] :: ·) ++
  out545.map ([[2], [0], [1, 4, 5], [3], [6], [7]] :: ·) ++
  out317.map ([[2], [0, 1], [4], [5], [3, 6], [7]] :: ·) ++
  out549.map ([[2], [0], [1, 4], [5], [3, 6], [7]] :: ·) ++
  out550.map ([[2], [0], [1], [4, 5], [3, 6], [7]] :: ·) ++
  out551.map ([[2], [0, 1, 4], [5], [3], [6, 7]] :: ·) ++
  out552.map ([[2], [0], [1, 4, 5], [3], [6, 7]] :: ·) ++
  out553.map ([[2], [0, 1, 4, 5], [3], [6, 7]] :: ·) ++
  out554.map ([[2], [0, 1, 4], [5], [3, 6, 7]] :: ·) ++
  out340.map ([[2], [0, 1], [4, 5], [3, 6, 7]] :: ·) ++
  out555.map ([[2], [0], [1, 4, 5], [3, 6, 7]] :: ·) ++
  out556.map ([[2], [0, 1, 4, 5], [3, 6, 7]] :: ·) ++ [])

theorem checked557 : fastSearch 7 12 [2, 0, 1, 4, 5, 3, 6, 7] = out557 :=
  (fastSearch_step 7 11 [2, 0, 1, 4, 5, 3, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [2, 0, 1, 4, 5, 3, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 11 (afterEvent e)).map (e :: ·)) next557).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 1, 4], [5], [3], [6], [7]] :: ·)) checked544)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 1], [4, 5], [3], [6], [7]] :: ·)) checked303)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [1, 4, 5], [3], [6], [7]] :: ·)) checked545)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 1], [4], [5], [3, 6], [7]] :: ·)) checked317)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [1, 4], [5], [3, 6], [7]] :: ·)) checked549)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [1], [4, 5], [3, 6], [7]] :: ·)) checked550)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 1, 4], [5], [3], [6, 7]] :: ·)) checked551)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [1, 4, 5], [3], [6, 7]] :: ·)) checked552)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 1, 4, 5], [3], [6, 7]] :: ·)) checked553)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 1, 4], [5], [3, 6, 7]] :: ·)) checked554)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 1], [4, 5], [3, 6, 7]] :: ·)) checked340)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [1, 4, 5], [3, 6, 7]] :: ·)) checked555)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 1, 4, 5], [3, 6, 7]] :: ·)) checked556)
      (rfl : ([] : List Schedule) = []))))))))))))))))

def out570 : List Schedule := [] ++ (out559.map ([[2], [0, 4, 5], [1], [3], [6], [7]] :: ·) ++
  out560.map ([[2], [0, 4], [5], [1, 3], [6], [7]] :: ·) ++
  out561.map ([[2], [0], [4, 5], [1, 3], [6], [7]] :: ·) ++
  out505.map ([[2], [0, 4], [5], [1], [3, 6], [7]] :: ·) ++
  out562.map ([[2], [0], [4, 5], [1], [3, 6], [7]] :: ·) ++
  out563.map ([[2], [0], [4], [5], [1, 3, 6], [7]] :: ·) ++
  out564.map ([[2], [0, 4, 5], [1, 3, 6], [7]] :: ·) ++
  out565.map ([[2], [0, 4, 5], [1], [3], [6, 7]] :: ·) ++
  out566.map ([[2], [0, 4, 5], [1], [3, 6, 7]] :: ·) ++
  out567.map ([[2], [0, 4], [5], [1, 3, 6, 7]] :: ·) ++
  out568.map ([[2], [0], [4, 5], [1, 3, 6, 7]] :: ·) ++
  out569.map ([[2], [0, 4, 5], [1, 3, 6, 7]] :: ·) ++ [])

theorem checked570 : fastSearch 7 11 [2, 0, 4, 5, 1, 3, 6, 7] = out570 :=
  (fastSearch_step 7 10 [2, 0, 4, 5, 1, 3, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [2, 0, 4, 5, 1, 3, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next570).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 4, 5], [1], [3], [6], [7]] :: ·)) checked559)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 4], [5], [1, 3], [6], [7]] :: ·)) checked560)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [4, 5], [1, 3], [6], [7]] :: ·)) checked561)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 4], [5], [1], [3, 6], [7]] :: ·)) checked505)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [4, 5], [1], [3, 6], [7]] :: ·)) checked562)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [4], [5], [1, 3, 6], [7]] :: ·)) checked563)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 4, 5], [1, 3, 6], [7]] :: ·)) checked564)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 4, 5], [1], [3], [6, 7]] :: ·)) checked565)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 4, 5], [1], [3, 6, 7]] :: ·)) checked566)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 4], [5], [1, 3, 6, 7]] :: ·)) checked567)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [4, 5], [1, 3, 6, 7]] :: ·)) checked568)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 4, 5], [1, 3, 6, 7]] :: ·)) checked569)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out583 : List Schedule := [] ++ (out571.map ([[0, 4], [2, 5], [1], [3], [6], [7]] :: ·) ++
  out572.map ([[0, 4], [2], [5], [1, 3], [6], [7]] :: ·) ++
  out573.map ([[0], [4], [2, 5], [1, 3], [6], [7]] :: ·) ++
  out574.map ([[0, 4], [2], [5], [1], [3, 6], [7]] :: ·) ++
  out575.map ([[0], [4], [2, 5], [1], [3, 6], [7]] :: ·) ++
  out576.map ([[0], [4], [2], [5], [1, 3, 6], [7]] :: ·) ++
  out577.map ([[0, 4], [2, 5], [1, 3, 6], [7]] :: ·) ++
  out578.map ([[0, 4], [2, 5], [1, 3], [6, 7]] :: ·) ++
  out579.map ([[0, 4], [2, 5], [1], [3, 6, 7]] :: ·) ++
  out580.map ([[0, 4], [2], [5], [1, 3, 6, 7]] :: ·) ++
  out581.map ([[0], [4], [2, 5], [1, 3, 6, 7]] :: ·) ++
  out582.map ([[0, 4], [2, 5], [1, 3, 6, 7]] :: ·) ++ [])

theorem checked583 : fastSearch 7 11 [0, 4, 2, 5, 1, 3, 6, 7] = out583 :=
  (fastSearch_step 7 10 [0, 4, 2, 5, 1, 3, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 4, 2, 5, 1, 3, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next583).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [2, 5], [1], [3], [6], [7]] :: ·)) checked571)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [2], [5], [1, 3], [6], [7]] :: ·)) checked572)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [2, 5], [1, 3], [6], [7]] :: ·)) checked573)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [2], [5], [1], [3, 6], [7]] :: ·)) checked574)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [2, 5], [1], [3, 6], [7]] :: ·)) checked575)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [2], [5], [1, 3, 6], [7]] :: ·)) checked576)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [2, 5], [1, 3, 6], [7]] :: ·)) checked577)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [2, 5], [1, 3], [6, 7]] :: ·)) checked578)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [2, 5], [1], [3, 6, 7]] :: ·)) checked579)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [2], [5], [1, 3, 6, 7]] :: ·)) checked580)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [2, 5], [1, 3, 6, 7]] :: ·)) checked581)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [2, 5], [1, 3, 6, 7]] :: ·)) checked582)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out587 : List Schedule := [] ++ (out574.map ([[0, 4], [2], [1, 5], [6], [3], [7]] :: ·) ++
  out584.map ([[0, 4], [2], [1], [5, 6], [3], [7]] :: ·) ++
  out585.map ([[0], [4], [2], [1, 5, 6], [3], [7]] :: ·) ++
  out586.map ([[0], [4], [2], [1, 5, 6], [3, 7]] :: ·) ++ [])

theorem checked587 : fastSearch 7 11 [0, 4, 2, 1, 5, 6, 3, 7] = out587 :=
  (fastSearch_step 7 10 [0, 4, 2, 1, 5, 6, 3, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 4, 2, 1, 5, 6, 3, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next587).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [2], [1, 5], [6], [3], [7]] :: ·)) checked574)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [2], [1], [5, 6], [3], [7]] :: ·)) checked584)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [2], [1, 5, 6], [3], [7]] :: ·)) checked585)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [2], [1, 5, 6], [3, 7]] :: ·)) checked586)
      (rfl : ([] : List Schedule) = [])))))))

def out603 : List Schedule := [] ++ (out590.map ([[2], [0, 4, 5], [6], [1], [3], [7]] :: ·) ++
  out591.map ([[2], [0, 4], [5, 6], [1], [3], [7]] :: ·) ++
  out592.map ([[2], [0], [4, 5, 6], [1], [3], [7]] :: ·) ++
  out593.map ([[2], [0, 4], [5], [6], [1, 3], [7]] :: ·) ++
  out594.map ([[2], [0], [4, 5], [6], [1, 3], [7]] :: ·) ++
  out595.map ([[2], [0], [4], [5, 6], [1, 3], [7]] :: ·) ++
  out596.map ([[2], [0, 4, 5], [6], [1], [3, 7]] :: ·) ++
  out597.map ([[2], [0], [4, 5, 6], [1], [3, 7]] :: ·) ++
  out598.map ([[2], [0, 4, 5, 6], [1], [3, 7]] :: ·) ++
  out599.map ([[2], [0, 4, 5], [6], [1, 3, 7]] :: ·) ++
  out600.map ([[2], [0, 4], [5, 6], [1, 3, 7]] :: ·) ++
  out601.map ([[2], [0], [4, 5, 6], [1, 3, 7]] :: ·) ++
  out602.map ([[2], [0, 4, 5, 6], [1, 3, 7]] :: ·) ++ [])

theorem checked603 : fastSearch 7 10 [2, 0, 4, 5, 6, 1, 3, 7] = out603 :=
  (fastSearch_step 7 9 [2, 0, 4, 5, 6, 1, 3, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [2, 0, 4, 5, 6, 1, 3, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 9 (afterEvent e)).map (e :: ·)) next603).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 4, 5], [6], [1], [3], [7]] :: ·)) checked590)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 4], [5, 6], [1], [3], [7]] :: ·)) checked591)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [4, 5, 6], [1], [3], [7]] :: ·)) checked592)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 4], [5], [6], [1, 3], [7]] :: ·)) checked593)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [4, 5], [6], [1, 3], [7]] :: ·)) checked594)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [4], [5, 6], [1, 3], [7]] :: ·)) checked595)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 4, 5], [6], [1], [3, 7]] :: ·)) checked596)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [4, 5, 6], [1], [3, 7]] :: ·)) checked597)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 4, 5, 6], [1], [3, 7]] :: ·)) checked598)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 4, 5], [6], [1, 3, 7]] :: ·)) checked599)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 4], [5, 6], [1, 3, 7]] :: ·)) checked600)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [4, 5, 6], [1, 3, 7]] :: ·)) checked601)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 4, 5, 6], [1, 3, 7]] :: ·)) checked602)
      (rfl : ([] : List Schedule) = []))))))))))))))))

def out616 : List Schedule := [] ++ (out604.map ([[0, 4], [2, 5], [6], [1], [3], [7]] :: ·) ++
  out605.map ([[0, 4], [2], [5, 6], [1], [3], [7]] :: ·) ++
  out606.map ([[0], [4], [2, 5, 6], [1], [3], [7]] :: ·) ++
  out607.map ([[0, 4], [2], [5], [6], [1, 3], [7]] :: ·) ++
  out608.map ([[0], [4], [2, 5], [6], [1, 3], [7]] :: ·) ++
  out609.map ([[0], [4], [2], [5, 6], [1, 3], [7]] :: ·) ++
  out610.map ([[0, 4], [2, 5, 6], [1, 3], [7]] :: ·) ++
  out611.map ([[0], [4], [2, 5, 6], [1], [3, 7]] :: ·) ++
  out612.map ([[0, 4], [2, 5], [6], [1, 3, 7]] :: ·) ++
  out613.map ([[0, 4], [2], [5, 6], [1, 3, 7]] :: ·) ++
  out614.map ([[0], [4], [2, 5, 6], [1, 3, 7]] :: ·) ++
  out615.map ([[0, 4], [2, 5, 6], [1, 3, 7]] :: ·) ++ [])

theorem checked616 : fastSearch 7 10 [0, 4, 2, 5, 6, 1, 3, 7] = out616 :=
  (fastSearch_step 7 9 [0, 4, 2, 5, 6, 1, 3, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 4, 2, 5, 6, 1, 3, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 9 (afterEvent e)).map (e :: ·)) next616).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [2, 5], [6], [1], [3], [7]] :: ·)) checked604)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [2], [5, 6], [1], [3], [7]] :: ·)) checked605)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [2, 5, 6], [1], [3], [7]] :: ·)) checked606)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [2], [5], [6], [1, 3], [7]] :: ·)) checked607)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [2, 5], [6], [1, 3], [7]] :: ·)) checked608)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [2], [5, 6], [1, 3], [7]] :: ·)) checked609)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [2, 5, 6], [1, 3], [7]] :: ·)) checked610)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [2, 5, 6], [1], [3, 7]] :: ·)) checked611)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [2, 5], [6], [1, 3, 7]] :: ·)) checked612)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [2], [5, 6], [1, 3, 7]] :: ·)) checked613)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [2, 5, 6], [1, 3, 7]] :: ·)) checked614)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [2, 5, 6], [1, 3, 7]] :: ·)) checked615)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out623 : List Schedule := [] ++ (out588.map ([[0, 2, 4], [5], [1], [6], [3], [7]] :: ·) ++
  out562.map ([[0, 2], [4, 5], [1], [6], [3], [7]] :: ·) ++
  out589.map ([[0], [2, 4, 5], [1], [6], [3], [7]] :: ·) ++
  out603.map ([[0, 2], [4], [5], [1, 6], [3], [7]] :: ·) ++
  out616.map ([[0], [2, 4], [5], [1, 6], [3], [7]] :: ·) ++
  out617.map ([[0], [2], [4, 5], [1, 6], [3], [7]] :: ·) ++
  out618.map ([[0, 2, 4], [5], [1], [6], [3, 7]] :: ·) ++
  out619.map ([[0], [2, 4, 5], [1], [6], [3, 7]] :: ·) ++
  out620.map ([[0, 2, 4, 5], [1], [6], [3, 7]] :: ·) ++
  out621.map ([[0, 2], [4, 5], [1, 6], [3, 7]] :: ·) ++
  out622.map ([[0, 2, 4, 5], [1, 6], [3, 7]] :: ·) ++ [])

theorem checked623 : fastSearch 7 11 [0, 2, 4, 5, 1, 6, 3, 7] = out623 :=
  (fastSearch_step 7 10 [0, 2, 4, 5, 1, 6, 3, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 4, 5, 1, 6, 3, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next623).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 4], [5], [1], [6], [3], [7]] :: ·)) checked588)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [4, 5], [1], [6], [3], [7]] :: ·)) checked562)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 4, 5], [1], [6], [3], [7]] :: ·)) checked589)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [4], [5], [1, 6], [3], [7]] :: ·)) checked603)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 4], [5], [1, 6], [3], [7]] :: ·)) checked616)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [4, 5], [1, 6], [3], [7]] :: ·)) checked617)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 4], [5], [1], [6], [3, 7]] :: ·)) checked618)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 4, 5], [1], [6], [3, 7]] :: ·)) checked619)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 4, 5], [1], [6], [3, 7]] :: ·)) checked620)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [4, 5], [1, 6], [3, 7]] :: ·)) checked621)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 4, 5], [1, 6], [3, 7]] :: ·)) checked622)
      (rfl : ([] : List Schedule) = []))))))))))))))

def out630 : List Schedule := [] ++ (out558.map ([[0, 2, 4], [1], [5], [3], [6], [7]] :: ·) ++
  out570.map ([[0, 2], [4], [1, 5], [3], [6], [7]] :: ·) ++
  out583.map ([[0], [2, 4], [1, 5], [3], [6], [7]] :: ·) ++
  out549.map ([[0, 2], [4], [1], [5], [3, 6], [7]] :: ·) ++
  out587.map ([[0], [2, 4], [1], [5], [3, 6], [7]] :: ·) ++
  out623.map ([[0], [2], [4], [1, 5], [3, 6], [7]] :: ·) ++
  out624.map ([[0, 2, 4], [1, 5], [3, 6], [7]] :: ·) ++
  out625.map ([[0, 2, 4], [1], [5], [3], [6, 7]] :: ·) ++
  out626.map ([[0, 2, 4], [1], [5], [3, 6, 7]] :: ·) ++
  out627.map ([[0, 2], [4], [1, 5], [3, 6, 7]] :: ·) ++
  out628.map ([[0], [2, 4], [1, 5], [3, 6, 7]] :: ·) ++
  out629.map ([[0, 2, 4], [1, 5], [3, 6, 7]] :: ·) ++ [])

theorem checked630 : fastSearch 7 12 [0, 2, 4, 1, 5, 3, 6, 7] = out630 :=
  (fastSearch_step 7 11 [0, 2, 4, 1, 5, 3, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 4, 1, 5, 3, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 11 (afterEvent e)).map (e :: ·)) next630).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 4], [1], [5], [3], [6], [7]] :: ·)) checked558)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [4], [1, 5], [3], [6], [7]] :: ·)) checked570)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 4], [1, 5], [3], [6], [7]] :: ·)) checked583)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [4], [1], [5], [3, 6], [7]] :: ·)) checked549)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 4], [1], [5], [3, 6], [7]] :: ·)) checked587)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [4], [1, 5], [3, 6], [7]] :: ·)) checked623)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 4], [1, 5], [3, 6], [7]] :: ·)) checked624)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 4], [1], [5], [3], [6, 7]] :: ·)) checked625)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 4], [1], [5], [3, 6, 7]] :: ·)) checked626)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [4], [1, 5], [3, 6, 7]] :: ·)) checked627)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 4], [1, 5], [3, 6, 7]] :: ·)) checked628)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 4], [1, 5], [3, 6, 7]] :: ·)) checked629)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out643 : List Schedule := [] ++ (out632.map ([[2, 4], [0, 6], [1], [3], [5], [7]] :: ·) ++
  out524.map ([[2, 4], [0], [6], [1, 3], [5], [7]] :: ·) ++
  out633.map ([[2], [4], [0, 6], [1, 3], [5], [7]] :: ·) ++
  out634.map ([[2, 4], [0], [6], [1], [3, 5], [7]] :: ·) ++
  out635.map ([[2], [4], [0, 6], [1], [3, 5], [7]] :: ·) ++
  out636.map ([[2], [4], [0], [6], [1, 3, 5], [7]] :: ·) ++
  out637.map ([[2, 4], [0, 6], [1, 3, 5], [7]] :: ·) ++
  out638.map ([[2, 4], [0, 6], [1, 3], [5, 7]] :: ·) ++
  out639.map ([[2, 4], [0, 6], [1], [3, 5, 7]] :: ·) ++
  out640.map ([[2, 4], [0], [6], [1, 3, 5, 7]] :: ·) ++
  out641.map ([[2], [4], [0, 6], [1, 3, 5, 7]] :: ·) ++
  out642.map ([[2, 4], [0, 6], [1, 3, 5, 7]] :: ·) ++ [])

theorem checked643 : fastSearch 7 10 [2, 4, 0, 6, 1, 3, 5, 7] = out643 :=
  (fastSearch_step 7 9 [2, 4, 0, 6, 1, 3, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [2, 4, 0, 6, 1, 3, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 9 (afterEvent e)).map (e :: ·)) next643).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [0, 6], [1], [3], [5], [7]] :: ·)) checked632)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [0], [6], [1, 3], [5], [7]] :: ·)) checked524)
      (congrArg₂ List.append (congrArg (List.map ([[2], [4], [0, 6], [1, 3], [5], [7]] :: ·)) checked633)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [0], [6], [1], [3, 5], [7]] :: ·)) checked634)
      (congrArg₂ List.append (congrArg (List.map ([[2], [4], [0, 6], [1], [3, 5], [7]] :: ·)) checked635)
      (congrArg₂ List.append (congrArg (List.map ([[2], [4], [0], [6], [1, 3, 5], [7]] :: ·)) checked636)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [0, 6], [1, 3, 5], [7]] :: ·)) checked637)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [0, 6], [1, 3], [5, 7]] :: ·)) checked638)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [0, 6], [1], [3, 5, 7]] :: ·)) checked639)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [0], [6], [1, 3, 5, 7]] :: ·)) checked640)
      (congrArg₂ List.append (congrArg (List.map ([[2], [4], [0, 6], [1, 3, 5, 7]] :: ·)) checked641)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [0, 6], [1, 3, 5, 7]] :: ·)) checked642)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out646 : List Schedule := [] ++ (out643.map ([[2], [0, 4], [1, 6], [3], [5], [7]] :: ·) ++
  out546.map ([[2], [0, 4], [1], [6], [3, 5], [7]] :: ·) ++
  out644.map ([[2], [0], [4], [1, 6], [3, 5], [7]] :: ·) ++
  out645.map ([[2], [0, 4], [1, 6], [3, 5, 7]] :: ·) ++ [])

theorem checked646 : fastSearch 7 11 [2, 0, 4, 1, 6, 3, 5, 7] = out646 :=
  (fastSearch_step 7 10 [2, 0, 4, 1, 6, 3, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [2, 0, 4, 1, 6, 3, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next646).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 4], [1, 6], [3], [5], [7]] :: ·)) checked643)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 4], [1], [6], [3, 5], [7]] :: ·)) checked546)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [4], [1, 6], [3, 5], [7]] :: ·)) checked644)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 4], [1, 6], [3, 5, 7]] :: ·)) checked645)
      (rfl : ([] : List Schedule) = [])))))))

def out648 : List Schedule := [] ++ (out631.map ([[2], [0, 1, 4], [3], [6], [5], [7]] :: ·) ++
  out409.map ([[2], [0, 1], [4], [3, 6], [5], [7]] :: ·) ++
  out646.map ([[2], [0], [1, 4], [3, 6], [5], [7]] :: ·) ++
  out647.map ([[2], [0, 1, 4], [3], [6], [5, 7]] :: ·) ++ [])

theorem checked648 : fastSearch 7 12 [2, 0, 1, 4, 3, 6, 5, 7] = out648 :=
  (fastSearch_step 7 11 [2, 0, 1, 4, 3, 6, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [2, 0, 1, 4, 3, 6, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 11 (afterEvent e)).map (e :: ·)) next648).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 1, 4], [3], [6], [5], [7]] :: ·)) checked631)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 1], [4], [3, 6], [5], [7]] :: ·)) checked409)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [1, 4], [3, 6], [5], [7]] :: ·)) checked646)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 1, 4], [3], [6], [5, 7]] :: ·)) checked647)
      (rfl : ([] : List Schedule) = [])))))))

def out654 : List Schedule := [] ++ (out651.map ([[0, 4], [2], [1, 6], [3], [5], [7]] :: ·) ++
  out584.map ([[0, 4], [2], [1], [6], [3, 5], [7]] :: ·) ++
  out652.map ([[0], [4], [2], [1, 6], [3, 5], [7]] :: ·) ++
  out653.map ([[0, 4], [2], [1, 6], [3, 5, 7]] :: ·) ++ [])

theorem checked654 : fastSearch 7 11 [0, 4, 2, 1, 6, 3, 5, 7] = out654 :=
  (fastSearch_step 7 10 [0, 4, 2, 1, 6, 3, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 4, 2, 1, 6, 3, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next654).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [2], [1, 6], [3], [5], [7]] :: ·)) checked651)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [2], [1], [6], [3, 5], [7]] :: ·)) checked584)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [2], [1, 6], [3, 5], [7]] :: ·)) checked652)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [2], [1, 6], [3, 5, 7]] :: ·)) checked653)
      (rfl : ([] : List Schedule) = [])))))))

def out660 : List Schedule := [] ++ (out649.map ([[0, 2, 4], [1], [3], [6], [5], [7]] :: ·) ++
  out536.map ([[0, 2], [4], [1, 3], [6], [5], [7]] :: ·) ++
  out650.map ([[0], [2, 4], [1, 3], [6], [5], [7]] :: ·) ++
  out646.map ([[0, 2], [4], [1], [3, 6], [5], [7]] :: ·) ++
  out654.map ([[0], [2, 4], [1], [3, 6], [5], [7]] :: ·) ++
  out655.map ([[0], [2], [4], [1, 3, 6], [5], [7]] :: ·) ++
  out656.map ([[0, 2, 4], [1, 3, 6], [5], [7]] :: ·) ++
  out657.map ([[0, 2, 4], [1], [3], [6], [5, 7]] :: ·) ++
  out658.map ([[0], [2], [4], [1, 3, 6], [5, 7]] :: ·) ++
  out659.map ([[0, 2, 4], [1, 3, 6], [5, 7]] :: ·) ++ [])

theorem checked660 : fastSearch 7 12 [0, 2, 4, 1, 3, 6, 5, 7] = out660 :=
  (fastSearch_step 7 11 [0, 2, 4, 1, 3, 6, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 4, 1, 3, 6, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 11 (afterEvent e)).map (e :: ·)) next660).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 4], [1], [3], [6], [5], [7]] :: ·)) checked649)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [4], [1, 3], [6], [5], [7]] :: ·)) checked536)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 4], [1, 3], [6], [5], [7]] :: ·)) checked650)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [4], [1], [3, 6], [5], [7]] :: ·)) checked646)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 4], [1], [3, 6], [5], [7]] :: ·)) checked654)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [4], [1, 3, 6], [5], [7]] :: ·)) checked655)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 4], [1, 3, 6], [5], [7]] :: ·)) checked656)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 4], [1], [3], [6], [5, 7]] :: ·)) checked657)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [4], [1, 3, 6], [5, 7]] :: ·)) checked658)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 4], [1, 3, 6], [5, 7]] :: ·)) checked659)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out664 : List Schedule := [] ++ (out537.map ([[0, 2], [1, 4], [6], [5], [3], [7]] :: ·) ++
  out661.map ([[0, 2], [1], [4, 6], [5], [3], [7]] :: ·) ++
  out662.map ([[0], [2], [1, 4, 6], [5], [3], [7]] :: ·) ++
  out663.map ([[0], [2], [1, 4, 6], [5], [3, 7]] :: ·) ++ [])

theorem checked664 : fastSearch 7 12 [0, 2, 1, 4, 6, 5, 3, 7] = out664 :=
  (fastSearch_step 7 11 [0, 2, 1, 4, 6, 5, 3, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 1, 4, 6, 5, 3, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 11 (afterEvent e)).map (e :: ·)) next664).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1, 4], [6], [5], [3], [7]] :: ·)) checked537)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1], [4, 6], [5], [3], [7]] :: ·)) checked661)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 4, 6], [5], [3], [7]] :: ·)) checked662)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 4, 6], [5], [3, 7]] :: ·)) checked663)
      (rfl : ([] : List Schedule) = [])))))))

def out671 : List Schedule := [] ++ (out543.map ([[0, 2], [1, 4], [3], [5], [6], [7]] :: ·) ++
  out557.map ([[0, 2], [1], [4], [3, 5], [6], [7]] :: ·) ++
  out630.map ([[0], [2], [1, 4], [3, 5], [6], [7]] :: ·) ++
  out648.map ([[0, 2], [1], [4], [3], [5, 6], [7]] :: ·) ++
  out660.map ([[0], [2], [1, 4], [3], [5, 6], [7]] :: ·) ++
  out664.map ([[0], [2], [1], [4], [3, 5, 6], [7]] :: ·) ++
  out665.map ([[0, 2], [1, 4], [3, 5, 6], [7]] :: ·) ++
  out666.map ([[0, 2], [1, 4], [3, 5], [6, 7]] :: ·) ++
  out667.map ([[0, 2], [1, 4], [3], [5, 6, 7]] :: ·) ++
  out668.map ([[0, 2], [1], [4], [3, 5, 6, 7]] :: ·) ++
  out669.map ([[0], [2], [1, 4], [3, 5, 6, 7]] :: ·) ++
  out670.map ([[0, 2], [1, 4], [3, 5, 6, 7]] :: ·) ++ [])

theorem checked671 : fastSearch 7 13 [0, 2, 1, 4, 3, 5, 6, 7] = out671 :=
  (fastSearch_step 7 12 [0, 2, 1, 4, 3, 5, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 1, 4, 3, 5, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 12 (afterEvent e)).map (e :: ·)) next671).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1, 4], [3], [5], [6], [7]] :: ·)) checked543)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1], [4], [3, 5], [6], [7]] :: ·)) checked557)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 4], [3, 5], [6], [7]] :: ·)) checked630)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1], [4], [3], [5, 6], [7]] :: ·)) checked648)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 4], [3], [5, 6], [7]] :: ·)) checked660)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1], [4], [3, 5, 6], [7]] :: ·)) checked664)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1, 4], [3, 5, 6], [7]] :: ·)) checked665)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1, 4], [3, 5], [6, 7]] :: ·)) checked666)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1, 4], [3], [5, 6, 7]] :: ·)) checked667)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1], [4], [3, 5, 6, 7]] :: ·)) checked668)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 4], [3, 5, 6, 7]] :: ·)) checked669)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1, 4], [3, 5, 6, 7]] :: ·)) checked670)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out677 : List Schedule := [] ++ (out673.map ([[1, 4], [0, 5], [3], [2], [6], [7]] :: ·) ++
  out674.map ([[1, 4], [0], [5], [3], [2, 6], [7]] :: ·) ++
  out675.map ([[1], [4], [0, 5], [3], [2, 6], [7]] :: ·) ++
  out676.map ([[1, 4], [0, 5], [3], [2, 6, 7]] :: ·) ++ [])

theorem checked677 : fastSearch 7 11 [1, 4, 0, 5, 3, 2, 6, 7] = out677 :=
  (fastSearch_step 7 10 [1, 4, 0, 5, 3, 2, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 4, 0, 5, 3, 2, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next677).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0, 5], [3], [2], [6], [7]] :: ·)) checked673)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0], [5], [3], [2, 6], [7]] :: ·)) checked674)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0, 5], [3], [2, 6], [7]] :: ·)) checked675)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0, 5], [3], [2, 6, 7]] :: ·)) checked676)
      (rfl : ([] : List Schedule) = [])))))))

def out688 : List Schedule := [] ++ (out678.map ([[1, 4], [0, 3], [5], [6], [2], [7]] :: ·) ++
  out674.map ([[1, 4], [0], [3, 5], [6], [2], [7]] :: ·) ++
  out679.map ([[1], [4], [0, 3, 5], [6], [2], [7]] :: ·) ++
  out680.map ([[1, 4], [0], [3], [5, 6], [2], [7]] :: ·) ++
  out681.map ([[1], [4], [0, 3], [5, 6], [2], [7]] :: ·) ++
  out682.map ([[1], [4], [0], [3, 5, 6], [2], [7]] :: ·) ++
  out683.map ([[1], [4], [0, 3, 5], [6], [2, 7]] :: ·) ++
  out684.map ([[1, 4], [0, 3], [5, 6], [2, 7]] :: ·) ++
  out685.map ([[1], [4], [0], [3, 5, 6], [2, 7]] :: ·) ++
  out686.map ([[1], [4], [0, 3, 5, 6], [2, 7]] :: ·) ++
  out687.map ([[1, 4], [0, 3, 5, 6], [2, 7]] :: ·) ++ [])

theorem checked688 : fastSearch 7 11 [1, 4, 0, 3, 5, 6, 2, 7] = out688 :=
  (fastSearch_step 7 10 [1, 4, 0, 3, 5, 6, 2, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 4, 0, 3, 5, 6, 2, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next688).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0, 3], [5], [6], [2], [7]] :: ·)) checked678)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0], [3, 5], [6], [2], [7]] :: ·)) checked674)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0, 3, 5], [6], [2], [7]] :: ·)) checked679)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0], [3], [5, 6], [2], [7]] :: ·)) checked680)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0, 3], [5, 6], [2], [7]] :: ·)) checked681)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0], [3, 5, 6], [2], [7]] :: ·)) checked682)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0, 3, 5], [6], [2, 7]] :: ·)) checked683)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0, 3], [5, 6], [2, 7]] :: ·)) checked684)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0], [3, 5, 6], [2, 7]] :: ·)) checked685)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0, 3, 5, 6], [2, 7]] :: ·)) checked686)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0, 3, 5, 6], [2, 7]] :: ·)) checked687)
      (rfl : ([] : List Schedule) = []))))))))))))))

def out691 : List Schedule := [] ++ (out677.map ([[1], [0, 4], [3, 5], [2], [6], [7]] :: ·) ++
  out688.map ([[1], [0, 4], [3], [5], [2, 6], [7]] :: ·) ++
  out689.map ([[1], [0], [4], [3, 5], [2, 6], [7]] :: ·) ++
  out690.map ([[1], [0, 4], [3, 5], [2, 6, 7]] :: ·) ++ [])

theorem checked691 : fastSearch 7 12 [1, 0, 4, 3, 5, 2, 6, 7] = out691 :=
  (fastSearch_step 7 11 [1, 0, 4, 3, 5, 2, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 4, 3, 5, 2, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 11 (afterEvent e)).map (e :: ·)) next691).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 4], [3, 5], [2], [6], [7]] :: ·)) checked677)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 4], [3], [5], [2, 6], [7]] :: ·)) checked688)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [4], [3, 5], [2, 6], [7]] :: ·)) checked689)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 4], [3, 5], [2, 6, 7]] :: ·)) checked690)
      (rfl : ([] : List Schedule) = [])))))))

def out704 : List Schedule := [] ++ (out692.map ([[0, 4], [1, 3], [5], [2], [6], [7]] :: ·) ++
  out693.map ([[0, 4], [1], [3, 5], [2], [6], [7]] :: ·) ++
  out694.map ([[0], [4], [1, 3, 5], [2], [6], [7]] :: ·) ++
  out695.map ([[0, 4], [1], [3], [5], [2, 6], [7]] :: ·) ++
  out696.map ([[0], [4], [1, 3], [5], [2, 6], [7]] :: ·) ++
  out697.map ([[0], [4], [1], [3, 5], [2, 6], [7]] :: ·) ++
  out698.map ([[0, 4], [1, 3, 5], [2, 6], [7]] :: ·) ++
  out699.map ([[0], [4], [1, 3, 5], [2], [6, 7]] :: ·) ++
  out700.map ([[0, 4], [1, 3], [5], [2, 6, 7]] :: ·) ++
  out701.map ([[0, 4], [1], [3, 5], [2, 6, 7]] :: ·) ++
  out702.map ([[0], [4], [1, 3, 5], [2, 6, 7]] :: ·) ++
  out703.map ([[0, 4], [1, 3, 5], [2, 6, 7]] :: ·) ++ [])

theorem checked704 : fastSearch 7 12 [0, 4, 1, 3, 5, 2, 6, 7] = out704 :=
  (fastSearch_step 7 11 [0, 4, 1, 3, 5, 2, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 4, 1, 3, 5, 2, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 11 (afterEvent e)).map (e :: ·)) next704).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [1, 3], [5], [2], [6], [7]] :: ·)) checked692)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [1], [3, 5], [2], [6], [7]] :: ·)) checked693)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [1, 3, 5], [2], [6], [7]] :: ·)) checked694)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [1], [3], [5], [2, 6], [7]] :: ·)) checked695)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [1, 3], [5], [2, 6], [7]] :: ·)) checked696)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [1], [3, 5], [2, 6], [7]] :: ·)) checked697)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [1, 3, 5], [2, 6], [7]] :: ·)) checked698)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [1, 3, 5], [2], [6, 7]] :: ·)) checked699)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [1, 3], [5], [2, 6, 7]] :: ·)) checked700)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [1], [3, 5], [2, 6, 7]] :: ·)) checked701)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [1, 3, 5], [2, 6, 7]] :: ·)) checked702)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [1, 3, 5], [2, 6, 7]] :: ·)) checked703)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out715 : List Schedule := [] ++ (out705.map ([[1, 4], [0, 3], [6], [2], [5], [7]] :: ·) ++
  out706.map ([[1, 4], [0], [3, 6], [2], [5], [7]] :: ·) ++
  out707.map ([[1], [4], [0, 3, 6], [2], [5], [7]] :: ·) ++
  out680.map ([[1, 4], [0], [3], [6], [2, 5], [7]] :: ·) ++
  out681.map ([[1], [4], [0, 3], [6], [2, 5], [7]] :: ·) ++
  out708.map ([[1], [4], [0], [3, 6], [2, 5], [7]] :: ·) ++
  out709.map ([[1, 4], [0, 3, 6], [2, 5], [7]] :: ·) ++
  out710.map ([[1], [4], [0, 3, 6], [2], [5, 7]] :: ·) ++
  out711.map ([[1, 4], [0, 3], [6], [2, 5, 7]] :: ·) ++
  out712.map ([[1, 4], [0], [3, 6], [2, 5, 7]] :: ·) ++
  out713.map ([[1], [4], [0, 3, 6], [2, 5, 7]] :: ·) ++
  out714.map ([[1, 4], [0, 3, 6], [2, 5, 7]] :: ·) ++ [])

theorem checked715 : fastSearch 7 11 [1, 4, 0, 3, 6, 2, 5, 7] = out715 :=
  (fastSearch_step 7 10 [1, 4, 0, 3, 6, 2, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 4, 0, 3, 6, 2, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next715).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0, 3], [6], [2], [5], [7]] :: ·)) checked705)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0], [3, 6], [2], [5], [7]] :: ·)) checked706)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0, 3, 6], [2], [5], [7]] :: ·)) checked707)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0], [3], [6], [2, 5], [7]] :: ·)) checked680)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0, 3], [6], [2, 5], [7]] :: ·)) checked681)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0], [3, 6], [2, 5], [7]] :: ·)) checked708)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0, 3, 6], [2, 5], [7]] :: ·)) checked709)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0, 3, 6], [2], [5, 7]] :: ·)) checked710)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0, 3], [6], [2, 5, 7]] :: ·)) checked711)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0], [3, 6], [2, 5, 7]] :: ·)) checked712)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0, 3, 6], [2, 5, 7]] :: ·)) checked713)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0, 3, 6], [2, 5, 7]] :: ·)) checked714)
      (rfl : ([] : List Schedule) = [])))))))))))))))

end MarkedDeterminantCoverage7
