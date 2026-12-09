/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/TermPaths/Part03
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/TermPaths/Part03.checked522
   digest: Combine exact sweep branches for mark 6. -/
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark6.TermPaths.Part02

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage6

set_option maxRecDepth 200000
set_option maxHeartbeats 0

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

def out522 : List Schedule := [] ++ (out515.map ([[2, 3], [1, 5], [0], [4], [7], [6]] :: ·) ++
  out516.map ([[2, 3], [1], [5], [0, 4], [7], [6]] :: ·) ++
  out517.map ([[2], [3], [1, 5], [0, 4], [7], [6]] :: ·) ++
  out518.map ([[2, 3], [1], [5], [0], [4, 7], [6]] :: ·) ++
  out519.map ([[2], [3], [1, 5], [0], [4, 7], [6]] :: ·) ++
  out520.map ([[2], [3], [1], [5], [0, 4, 7], [6]] :: ·) ++
  out521.map ([[2, 3], [1, 5], [0, 4, 7], [6]] :: ·) ++ [])

theorem checked522 : fastSearch 6 11 [2, 3, 1, 5, 0, 4, 7, 6] = out522 :=
  (fastSearch_step 6 10 [2, 3, 1, 5, 0, 4, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [2, 3, 1, 5, 0, 4, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 10 (afterEvent e)).map (e :: ·)) next522).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[2, 3], [1, 5], [0], [4], [7], [6]] :: ·)) checked515)
      (congrArg₂ List.append (congrArg (List.map ([[2, 3], [1], [5], [0, 4], [7], [6]] :: ·)) checked516)
      (congrArg₂ List.append (congrArg (List.map ([[2], [3], [1, 5], [0, 4], [7], [6]] :: ·)) checked517)
      (congrArg₂ List.append (congrArg (List.map ([[2, 3], [1], [5], [0], [4, 7], [6]] :: ·)) checked518)
      (congrArg₂ List.append (congrArg (List.map ([[2], [3], [1, 5], [0], [4, 7], [6]] :: ·)) checked519)
      (congrArg₂ List.append (congrArg (List.map ([[2], [3], [1], [5], [0, 4, 7], [6]] :: ·)) checked520)
      (congrArg₂ List.append (congrArg (List.map ([[2, 3], [1, 5], [0, 4, 7], [6]] :: ·)) checked521)
      (rfl : ([] : List Schedule) = []))))))))))

def out528 : List Schedule := [] ++ (out524.map ([[2], [1, 3, 5], [0], [7], [4], [6]] :: ·) ++
  out525.map ([[2], [1, 3], [5], [0, 7], [4], [6]] :: ·) ++
  out526.map ([[2], [1], [3, 5], [0, 7], [4], [6]] :: ·) ++
  out527.map ([[2], [1, 3, 5], [0], [7], [4, 6]] :: ·) ++ [])

theorem checked528 : fastSearch 6 11 [2, 1, 3, 5, 0, 7, 4, 6] = out528 :=
  (fastSearch_step 6 10 [2, 1, 3, 5, 0, 7, 4, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [2, 1, 3, 5, 0, 7, 4, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 10 (afterEvent e)).map (e :: ·)) next528).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1, 3, 5], [0], [7], [4], [6]] :: ·)) checked524)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1, 3], [5], [0, 7], [4], [6]] :: ·)) checked525)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1], [3, 5], [0, 7], [4], [6]] :: ·)) checked526)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1, 3, 5], [0], [7], [4, 6]] :: ·)) checked527)
      (rfl : ([] : List Schedule) = [])))))))

def out529 : List Schedule := [] ++ (out522.map ([[2], [1, 3], [0, 5], [4], [7], [6]] :: ·) ++
  out523.map ([[2], [1, 3], [0], [5], [4, 7], [6]] :: ·) ++
  out528.map ([[2], [1], [3], [0, 5], [4, 7], [6]] :: ·) ++ [])

theorem checked529 : fastSearch 6 12 [2, 1, 3, 0, 5, 4, 7, 6] = out529 :=
  (fastSearch_step 6 11 [2, 1, 3, 0, 5, 4, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [2, 1, 3, 0, 5, 4, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 11 (afterEvent e)).map (e :: ·)) next529).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1, 3], [0, 5], [4], [7], [6]] :: ·)) checked522)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1, 3], [0], [5], [4, 7], [6]] :: ·)) checked523)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1], [3], [0, 5], [4, 7], [6]] :: ·)) checked528)
      (rfl : ([] : List Schedule) = []))))))

def out534 : List Schedule := [] ++ (out530.map ([[2], [1, 3], [0, 4], [7], [5], [6]] :: ·) ++
  out531.map ([[2], [1, 3], [0], [4, 7], [5], [6]] :: ·) ++
  out532.map ([[2], [1], [3], [0, 4, 7], [5], [6]] :: ·) ++
  out533.map ([[2], [1], [3], [0, 4, 7], [5, 6]] :: ·) ++ [])

theorem checked534 : fastSearch 6 12 [2, 1, 3, 0, 4, 7, 5, 6] = out534 :=
  (fastSearch_step 6 11 [2, 1, 3, 0, 4, 7, 5, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [2, 1, 3, 0, 4, 7, 5, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 11 (afterEvent e)).map (e :: ·)) next534).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1, 3], [0, 4], [7], [5], [6]] :: ·)) checked530)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1, 3], [0], [4, 7], [5], [6]] :: ·)) checked531)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1], [3], [0, 4, 7], [5], [6]] :: ·)) checked532)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1], [3], [0, 4, 7], [5, 6]] :: ·)) checked533)
      (rfl : ([] : List Schedule) = [])))))))

def out538 : List Schedule := [] ++ (out535.map ([[2], [1, 4], [0, 7], [3], [5], [6]] :: ·) ++
  out265.map ([[2], [1, 4], [0], [7], [3, 5], [6]] :: ·) ++
  out536.map ([[2], [1], [4], [0, 7], [3, 5], [6]] :: ·) ++
  out537.map ([[2], [1, 4], [0, 7], [3, 5, 6]] :: ·) ++ [])

theorem checked538 : fastSearch 6 11 [2, 1, 4, 0, 7, 3, 5, 6] = out538 :=
  (fastSearch_step 6 10 [2, 1, 4, 0, 7, 3, 5, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [2, 1, 4, 0, 7, 3, 5, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 10 (afterEvent e)).map (e :: ·)) next538).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1, 4], [0, 7], [3], [5], [6]] :: ·)) checked535)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1, 4], [0], [7], [3, 5], [6]] :: ·)) checked265)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1], [4], [0, 7], [3, 5], [6]] :: ·)) checked536)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1, 4], [0, 7], [3, 5, 6]] :: ·)) checked537)
      (rfl : ([] : List Schedule) = [])))))))

def out539 : List Schedule := [] ++ (out538.map ([[2], [1], [0, 4], [3, 7], [5], [6]] :: ·) ++ [])

theorem checked539 : fastSearch 6 12 [2, 1, 0, 4, 3, 7, 5, 6] = out539 :=
  (fastSearch_step 6 11 [2, 1, 0, 4, 3, 7, 5, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [2, 1, 0, 4, 3, 7, 5, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 11 (afterEvent e)).map (e :: ·)) next539).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1], [0, 4], [3, 7], [5], [6]] :: ·)) checked538)
      (rfl : ([] : List Schedule) = []))))

def out542 : List Schedule := [] ++ (out8.map ([[2], [1], [0, 3, 4], [5], [7], [6]] :: ·) ++
  out529.map ([[2], [1], [0, 3], [4, 5], [7], [6]] :: ·) ++
  out9.map ([[2], [1], [0], [3, 4, 5], [7], [6]] :: ·) ++
  out534.map ([[2], [1], [0, 3], [4], [5, 7], [6]] :: ·) ++
  out539.map ([[2], [1], [0], [3, 4], [5, 7], [6]] :: ·) ++
  out540.map ([[2], [1], [0], [3], [4, 5, 7], [6]] :: ·) ++
  out541.map ([[2], [1], [0, 3, 4, 5, 7], [6]] :: ·) ++ [])

theorem checked542 : fastSearch 6 13 [2, 1, 0, 3, 4, 5, 7, 6] = out542 :=
  (fastSearch_step 6 12 [2, 1, 0, 3, 4, 5, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [2, 1, 0, 3, 4, 5, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 12 (afterEvent e)).map (e :: ·)) next542).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1], [0, 3, 4], [5], [7], [6]] :: ·)) checked8)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1], [0, 3], [4, 5], [7], [6]] :: ·)) checked529)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1], [0], [3, 4, 5], [7], [6]] :: ·)) checked9)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1], [0, 3], [4], [5, 7], [6]] :: ·)) checked534)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1], [0], [3, 4], [5, 7], [6]] :: ·)) checked539)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1], [0], [3], [4, 5, 7], [6]] :: ·)) checked540)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1], [0, 3, 4, 5, 7], [6]] :: ·)) checked541)
      (rfl : ([] : List Schedule) = []))))))))))

def out547 : List Schedule := [] ++ (out544.map ([[3], [0, 4], [2, 5], [1], [7], [6]] :: ·) ++
  out545.map ([[3], [0, 4], [2], [5], [1, 7], [6]] :: ·) ++
  out546.map ([[3], [0], [4], [2, 5], [1, 7], [6]] :: ·) ++ [])

theorem checked547 : fastSearch 6 11 [3, 0, 4, 2, 5, 1, 7, 6] = out547 :=
  (fastSearch_step 6 10 [3, 0, 4, 2, 5, 1, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [3, 0, 4, 2, 5, 1, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 10 (afterEvent e)).map (e :: ·)) next547).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 4], [2, 5], [1], [7], [6]] :: ·)) checked544)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 4], [2], [5], [1, 7], [6]] :: ·)) checked545)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0], [4], [2, 5], [1, 7], [6]] :: ·)) checked546)
      (rfl : ([] : List Schedule) = []))))))

def out552 : List Schedule := [] ++ (out90.map ([[3], [0, 2, 4], [1], [5], [7], [6]] :: ·) ++
  out543.map ([[3], [0, 2], [4], [1, 5], [7], [6]] :: ·) ++
  out547.map ([[3], [0], [2, 4], [1, 5], [7], [6]] :: ·) ++
  out548.map ([[3], [0, 2], [4], [1], [5, 7], [6]] :: ·) ++
  out549.map ([[3], [0], [2, 4], [1], [5, 7], [6]] :: ·) ++
  out550.map ([[3], [0], [2], [4], [1, 5, 7], [6]] :: ·) ++
  out551.map ([[3], [0, 2, 4], [1, 5, 7], [6]] :: ·) ++ [])

theorem checked552 : fastSearch 6 12 [3, 0, 2, 4, 1, 5, 7, 6] = out552 :=
  (fastSearch_step 6 11 [3, 0, 2, 4, 1, 5, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [3, 0, 2, 4, 1, 5, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 11 (afterEvent e)).map (e :: ·)) next552).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 2, 4], [1], [5], [7], [6]] :: ·)) checked90)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 2], [4], [1, 5], [7], [6]] :: ·)) checked543)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0], [2, 4], [1, 5], [7], [6]] :: ·)) checked547)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 2], [4], [1], [5, 7], [6]] :: ·)) checked548)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0], [2, 4], [1], [5, 7], [6]] :: ·)) checked549)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0], [2], [4], [1, 5, 7], [6]] :: ·)) checked550)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 2, 4], [1, 5, 7], [6]] :: ·)) checked551)
      (rfl : ([] : List Schedule) = []))))))))))

def out556 : List Schedule := [] ++ (out553.map ([[3], [0, 2], [1, 5], [4], [7], [6]] :: ·) ++
  out554.map ([[3], [0, 2], [1], [5], [4, 7], [6]] :: ·) ++
  out555.map ([[3], [0], [2], [1, 5], [4, 7], [6]] :: ·) ++ [])

theorem checked556 : fastSearch 6 12 [3, 0, 2, 1, 5, 4, 7, 6] = out556 :=
  (fastSearch_step 6 11 [3, 0, 2, 1, 5, 4, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [3, 0, 2, 1, 5, 4, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 11 (afterEvent e)).map (e :: ·)) next556).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 2], [1, 5], [4], [7], [6]] :: ·)) checked553)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 2], [1], [5], [4, 7], [6]] :: ·)) checked554)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0], [2], [1, 5], [4, 7], [6]] :: ·)) checked555)
      (rfl : ([] : List Schedule) = []))))))

def out560 : List Schedule := [] ++ (out548.map ([[3], [0, 2], [1, 4], [7], [5], [6]] :: ·) ++
  out557.map ([[3], [0, 2], [1], [4, 7], [5], [6]] :: ·) ++
  out558.map ([[3], [0], [2], [1, 4, 7], [5], [6]] :: ·) ++
  out559.map ([[3], [0], [2], [1, 4, 7], [5, 6]] :: ·) ++ [])

theorem checked560 : fastSearch 6 12 [3, 0, 2, 1, 4, 7, 5, 6] = out560 :=
  (fastSearch_step 6 11 [3, 0, 2, 1, 4, 7, 5, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [3, 0, 2, 1, 4, 7, 5, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 11 (afterEvent e)).map (e :: ·)) next560).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 2], [1, 4], [7], [5], [6]] :: ·)) checked548)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 2], [1], [4, 7], [5], [6]] :: ·)) checked557)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0], [2], [1, 4, 7], [5], [6]] :: ·)) checked558)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0], [2], [1, 4, 7], [5, 6]] :: ·)) checked559)
      (rfl : ([] : List Schedule) = [])))))))

def out574 : List Schedule := [] ++ (out562.map ([[0, 3, 4], [2], [7], [1], [5], [6]] :: ·) ++
  out563.map ([[0, 3], [4], [2, 7], [1], [5], [6]] :: ·) ++
  out564.map ([[0], [3, 4], [2, 7], [1], [5], [6]] :: ·) ++
  out565.map ([[0, 3], [4], [2], [7], [1, 5], [6]] :: ·) ++
  out566.map ([[0], [3, 4], [2], [7], [1, 5], [6]] :: ·) ++
  out567.map ([[0], [3], [4], [2, 7], [1, 5], [6]] :: ·) ++
  out568.map ([[0, 3, 4], [2, 7], [1, 5], [6]] :: ·) ++
  out569.map ([[0, 3, 4], [2], [7], [1], [5, 6]] :: ·) ++
  out570.map ([[0, 3, 4], [2], [7], [1, 5, 6]] :: ·) ++
  out571.map ([[0, 3], [4], [2, 7], [1, 5, 6]] :: ·) ++
  out572.map ([[0], [3, 4], [2, 7], [1, 5, 6]] :: ·) ++
  out573.map ([[0, 3, 4], [2, 7], [1, 5, 6]] :: ·) ++ [])

theorem checked574 : fastSearch 6 11 [0, 3, 4, 2, 7, 1, 5, 6] = out574 :=
  (fastSearch_step 6 10 [0, 3, 4, 2, 7, 1, 5, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 3, 4, 2, 7, 1, 5, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 10 (afterEvent e)).map (e :: ·)) next574).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 4], [2], [7], [1], [5], [6]] :: ·)) checked562)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [4], [2, 7], [1], [5], [6]] :: ·)) checked563)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 4], [2, 7], [1], [5], [6]] :: ·)) checked564)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [4], [2], [7], [1, 5], [6]] :: ·)) checked565)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 4], [2], [7], [1, 5], [6]] :: ·)) checked566)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [4], [2, 7], [1, 5], [6]] :: ·)) checked567)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 4], [2, 7], [1, 5], [6]] :: ·)) checked568)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 4], [2], [7], [1], [5, 6]] :: ·)) checked569)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 4], [2], [7], [1, 5, 6]] :: ·)) checked570)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [4], [2, 7], [1, 5, 6]] :: ·)) checked571)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 4], [2, 7], [1, 5, 6]] :: ·)) checked572)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 4], [2, 7], [1, 5, 6]] :: ·)) checked573)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out576 : List Schedule := [] ++ (out549.map ([[0, 3], [2, 4], [1], [7], [5], [6]] :: ·) ++
  out561.map ([[0, 3], [2], [4], [1, 7], [5], [6]] :: ·) ++
  out574.map ([[0], [3], [2, 4], [1, 7], [5], [6]] :: ·) ++
  out575.map ([[0, 3], [2, 4], [1, 7], [5, 6]] :: ·) ++ [])

theorem checked576 : fastSearch 6 12 [0, 3, 2, 4, 1, 7, 5, 6] = out576 :=
  (fastSearch_step 6 11 [0, 3, 2, 4, 1, 7, 5, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 3, 2, 4, 1, 7, 5, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 11 (afterEvent e)).map (e :: ·)) next576).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [2, 4], [1], [7], [5], [6]] :: ·)) checked549)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [2], [4], [1, 7], [5], [6]] :: ·)) checked561)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [2, 4], [1, 7], [5], [6]] :: ·)) checked574)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [2, 4], [1, 7], [5, 6]] :: ·)) checked575)
      (rfl : ([] : List Schedule) = [])))))))

def out578 : List Schedule := [] ++ (out552.map ([[0, 3], [2], [1, 4], [5], [7], [6]] :: ·) ++
  out556.map ([[0, 3], [2], [1], [4, 5], [7], [6]] :: ·) ++
  out103.map ([[0], [3], [2], [1, 4, 5], [7], [6]] :: ·) ++
  out560.map ([[0, 3], [2], [1], [4], [5, 7], [6]] :: ·) ++
  out576.map ([[0], [3], [2], [1, 4], [5, 7], [6]] :: ·) ++
  out577.map ([[0], [3], [2], [1], [4, 5, 7], [6]] :: ·) ++ [])

theorem checked578 : fastSearch 6 13 [0, 3, 2, 1, 4, 5, 7, 6] = out578 :=
  (fastSearch_step 6 12 [0, 3, 2, 1, 4, 5, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 3, 2, 1, 4, 5, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 12 (afterEvent e)).map (e :: ·)) next578).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [2], [1, 4], [5], [7], [6]] :: ·)) checked552)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [2], [1], [4, 5], [7], [6]] :: ·)) checked556)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [2], [1, 4, 5], [7], [6]] :: ·)) checked103)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [2], [1], [4], [5, 7], [6]] :: ·)) checked560)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [2], [1, 4], [5, 7], [6]] :: ·)) checked576)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [2], [1], [4, 5, 7], [6]] :: ·)) checked577)
      (rfl : ([] : List Schedule) = [])))))))))

def out582 : List Schedule := [] ++ (out143.map ([[1, 4], [0, 5], [3], [2], [7], [6]] :: ·) ++
  out580.map ([[1, 4], [0], [5], [3], [2, 7], [6]] :: ·) ++
  out581.map ([[1], [4], [0, 5], [3], [2, 7], [6]] :: ·) ++ [])

theorem checked582 : fastSearch 6 11 [1, 4, 0, 5, 3, 2, 7, 6] = out582 :=
  (fastSearch_step 6 10 [1, 4, 0, 5, 3, 2, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 4, 0, 5, 3, 2, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 10 (afterEvent e)).map (e :: ·)) next582).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0, 5], [3], [2], [7], [6]] :: ·)) checked143)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0], [5], [3], [2, 7], [6]] :: ·)) checked580)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0, 5], [3], [2, 7], [6]] :: ·)) checked581)
      (rfl : ([] : List Schedule) = []))))))

def out593 : List Schedule := [] ++ (out583.map ([[1, 4], [0, 3], [5], [7], [2], [6]] :: ·) ++
  out580.map ([[1, 4], [0], [3, 5], [7], [2], [6]] :: ·) ++
  out584.map ([[1], [4], [0, 3, 5], [7], [2], [6]] :: ·) ++
  out585.map ([[1, 4], [0], [3], [5, 7], [2], [6]] :: ·) ++
  out586.map ([[1], [4], [0, 3], [5, 7], [2], [6]] :: ·) ++
  out587.map ([[1], [4], [0], [3, 5, 7], [2], [6]] :: ·) ++
  out588.map ([[1], [4], [0, 3, 5], [7], [2, 6]] :: ·) ++
  out589.map ([[1, 4], [0, 3], [5, 7], [2, 6]] :: ·) ++
  out590.map ([[1], [4], [0], [3, 5, 7], [2, 6]] :: ·) ++
  out591.map ([[1], [4], [0, 3, 5, 7], [2, 6]] :: ·) ++
  out592.map ([[1, 4], [0, 3, 5, 7], [2, 6]] :: ·) ++ [])

theorem checked593 : fastSearch 6 11 [1, 4, 0, 3, 5, 7, 2, 6] = out593 :=
  (fastSearch_step 6 10 [1, 4, 0, 3, 5, 7, 2, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 4, 0, 3, 5, 7, 2, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 10 (afterEvent e)).map (e :: ·)) next593).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0, 3], [5], [7], [2], [6]] :: ·)) checked583)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0], [3, 5], [7], [2], [6]] :: ·)) checked580)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0, 3, 5], [7], [2], [6]] :: ·)) checked584)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0], [3], [5, 7], [2], [6]] :: ·)) checked585)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0, 3], [5, 7], [2], [6]] :: ·)) checked586)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0], [3, 5, 7], [2], [6]] :: ·)) checked587)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0, 3, 5], [7], [2, 6]] :: ·)) checked588)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0, 3], [5, 7], [2, 6]] :: ·)) checked589)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0], [3, 5, 7], [2, 6]] :: ·)) checked590)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0, 3, 5, 7], [2, 6]] :: ·)) checked591)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0, 3, 5, 7], [2, 6]] :: ·)) checked592)
      (rfl : ([] : List Schedule) = []))))))))))))))

def out595 : List Schedule := [] ++ (out582.map ([[1], [0, 4], [3, 5], [2], [7], [6]] :: ·) ++
  out593.map ([[1], [0, 4], [3], [5], [2, 7], [6]] :: ·) ++
  out594.map ([[1], [0], [4], [3, 5], [2, 7], [6]] :: ·) ++ [])

theorem checked595 : fastSearch 6 12 [1, 0, 4, 3, 5, 2, 7, 6] = out595 :=
  (fastSearch_step 6 11 [1, 0, 4, 3, 5, 2, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 4, 3, 5, 2, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 11 (afterEvent e)).map (e :: ·)) next595).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 4], [3, 5], [2], [7], [6]] :: ·)) checked582)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 4], [3], [5], [2, 7], [6]] :: ·)) checked593)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [4], [3, 5], [2, 7], [6]] :: ·)) checked594)
      (rfl : ([] : List Schedule) = []))))))

def out602 : List Schedule := [] ++ (out596.map ([[0, 4], [1, 3], [5], [2], [7], [6]] :: ·) ++
  out597.map ([[0, 4], [1], [3, 5], [2], [7], [6]] :: ·) ++
  out303.map ([[0], [4], [1, 3, 5], [2], [7], [6]] :: ·) ++
  out598.map ([[0, 4], [1], [3], [5], [2, 7], [6]] :: ·) ++
  out599.map ([[0], [4], [1, 3], [5], [2, 7], [6]] :: ·) ++
  out600.map ([[0], [4], [1], [3, 5], [2, 7], [6]] :: ·) ++
  out601.map ([[0, 4], [1, 3, 5], [2, 7], [6]] :: ·) ++ [])

theorem checked602 : fastSearch 6 12 [0, 4, 1, 3, 5, 2, 7, 6] = out602 :=
  (fastSearch_step 6 11 [0, 4, 1, 3, 5, 2, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 4, 1, 3, 5, 2, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 11 (afterEvent e)).map (e :: ·)) next602).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [1, 3], [5], [2], [7], [6]] :: ·)) checked596)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [1], [3, 5], [2], [7], [6]] :: ·)) checked597)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [1, 3, 5], [2], [7], [6]] :: ·)) checked303)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [1], [3], [5], [2, 7], [6]] :: ·)) checked598)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [1, 3], [5], [2, 7], [6]] :: ·)) checked599)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [1], [3, 5], [2, 7], [6]] :: ·)) checked600)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [1, 3, 5], [2, 7], [6]] :: ·)) checked601)
      (rfl : ([] : List Schedule) = []))))))))))

def out613 : List Schedule := [] ++ (out603.map ([[1, 4], [0, 3], [7], [2], [5], [6]] :: ·) ++
  out604.map ([[1, 4], [0], [3, 7], [2], [5], [6]] :: ·) ++
  out605.map ([[1], [4], [0, 3, 7], [2], [5], [6]] :: ·) ++
  out585.map ([[1, 4], [0], [3], [7], [2, 5], [6]] :: ·) ++
  out586.map ([[1], [4], [0, 3], [7], [2, 5], [6]] :: ·) ++
  out606.map ([[1], [4], [0], [3, 7], [2, 5], [6]] :: ·) ++
  out607.map ([[1, 4], [0, 3, 7], [2, 5], [6]] :: ·) ++
  out608.map ([[1], [4], [0, 3, 7], [2], [5, 6]] :: ·) ++
  out609.map ([[1, 4], [0, 3], [7], [2, 5, 6]] :: ·) ++
  out610.map ([[1, 4], [0], [3, 7], [2, 5, 6]] :: ·) ++
  out611.map ([[1], [4], [0, 3, 7], [2, 5, 6]] :: ·) ++
  out612.map ([[1, 4], [0, 3, 7], [2, 5, 6]] :: ·) ++ [])

theorem checked613 : fastSearch 6 11 [1, 4, 0, 3, 7, 2, 5, 6] = out613 :=
  (fastSearch_step 6 10 [1, 4, 0, 3, 7, 2, 5, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 4, 0, 3, 7, 2, 5, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 10 (afterEvent e)).map (e :: ·)) next613).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0, 3], [7], [2], [5], [6]] :: ·)) checked603)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0], [3, 7], [2], [5], [6]] :: ·)) checked604)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0, 3, 7], [2], [5], [6]] :: ·)) checked605)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0], [3], [7], [2, 5], [6]] :: ·)) checked585)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0, 3], [7], [2, 5], [6]] :: ·)) checked586)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0], [3, 7], [2, 5], [6]] :: ·)) checked606)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0, 3, 7], [2, 5], [6]] :: ·)) checked607)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0, 3, 7], [2], [5, 6]] :: ·)) checked608)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0, 3], [7], [2, 5, 6]] :: ·)) checked609)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0], [3, 7], [2, 5, 6]] :: ·)) checked610)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0, 3, 7], [2, 5, 6]] :: ·)) checked611)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0, 3, 7], [2, 5, 6]] :: ·)) checked612)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out614 : List Schedule := [] ++ (out613.map ([[1], [0, 4], [3], [2, 7], [5], [6]] :: ·) ++ [])

theorem checked614 : fastSearch 6 12 [1, 0, 4, 3, 2, 7, 5, 6] = out614 :=
  (fastSearch_step 6 11 [1, 0, 4, 3, 2, 7, 5, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 4, 3, 2, 7, 5, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 11 (afterEvent e)).map (e :: ·)) next614).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 4], [3], [2, 7], [5], [6]] :: ·)) checked613)
      (rfl : ([] : List Schedule) = []))))

def out621 : List Schedule := [] ++ (out617.map ([[0, 4], [3], [1, 7], [2], [5], [6]] :: ·) ++
  out618.map ([[0, 4], [3], [1], [7], [2, 5], [6]] :: ·) ++
  out619.map ([[0], [4], [3], [1, 7], [2, 5], [6]] :: ·) ++
  out620.map ([[0, 4], [3], [1, 7], [2, 5, 6]] :: ·) ++ [])

theorem checked621 : fastSearch 6 11 [0, 4, 3, 1, 7, 2, 5, 6] = out621 :=
  (fastSearch_step 6 10 [0, 4, 3, 1, 7, 2, 5, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 4, 3, 1, 7, 2, 5, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 10 (afterEvent e)).map (e :: ·)) next621).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [3], [1, 7], [2], [5], [6]] :: ·)) checked617)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [3], [1], [7], [2, 5], [6]] :: ·)) checked618)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [3], [1, 7], [2, 5], [6]] :: ·)) checked619)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [3], [1, 7], [2, 5, 6]] :: ·)) checked620)
      (rfl : ([] : List Schedule) = [])))))))

def out623 : List Schedule := [] ++ (out615.map ([[0, 4], [1, 3], [2], [7], [5], [6]] :: ·) ++
  out616.map ([[0, 4], [1], [3], [2, 7], [5], [6]] :: ·) ++
  out621.map ([[0], [4], [1, 3], [2, 7], [5], [6]] :: ·) ++
  out622.map ([[0, 4], [1, 3], [2, 7], [5, 6]] :: ·) ++ [])

theorem checked623 : fastSearch 6 12 [0, 4, 1, 3, 2, 7, 5, 6] = out623 :=
  (fastSearch_step 6 11 [0, 4, 1, 3, 2, 7, 5, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 4, 1, 3, 2, 7, 5, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 11 (afterEvent e)).map (e :: ·)) next623).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [1, 3], [2], [7], [5], [6]] :: ·)) checked615)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [1], [3], [2, 7], [5], [6]] :: ·)) checked616)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [1, 3], [2, 7], [5], [6]] :: ·)) checked621)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [1, 3], [2, 7], [5, 6]] :: ·)) checked622)
      (rfl : ([] : List Schedule) = [])))))))

def out626 : List Schedule := [] ++ (out312.map ([[0, 1, 4], [3], [2], [5], [7], [6]] :: ·) ++
  out595.map ([[0, 1], [4], [3], [2, 5], [7], [6]] :: ·) ++
  out602.map ([[0], [1, 4], [3], [2, 5], [7], [6]] :: ·) ++
  out614.map ([[0, 1], [4], [3], [2], [5, 7], [6]] :: ·) ++
  out623.map ([[0], [1, 4], [3], [2], [5, 7], [6]] :: ·) ++
  out624.map ([[0], [1], [4], [3], [2, 5, 7], [6]] :: ·) ++
  out625.map ([[0, 1, 4], [3], [2, 5, 7], [6]] :: ·) ++ [])

theorem checked626 : fastSearch 6 13 [0, 1, 4, 3, 2, 5, 7, 6] = out626 :=
  (fastSearch_step 6 12 [0, 1, 4, 3, 2, 5, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 4, 3, 2, 5, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 12 (afterEvent e)).map (e :: ·)) next626).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [3], [2], [5], [7], [6]] :: ·)) checked312)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [4], [3], [2, 5], [7], [6]] :: ·)) checked595)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4], [3], [2, 5], [7], [6]] :: ·)) checked602)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [4], [3], [2], [5, 7], [6]] :: ·)) checked614)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4], [3], [2], [5, 7], [6]] :: ·)) checked623)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4], [3], [2, 5, 7], [6]] :: ·)) checked624)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [3], [2, 5, 7], [6]] :: ·)) checked625)
      (rfl : ([] : List Schedule) = []))))))))))

def out634 : List Schedule := [] ++ (out629.map ([[3], [1, 5], [0, 2], [4], [7], [6]] :: ·) ++
  out630.map ([[3], [1, 5], [0], [2, 4], [7], [6]] :: ·) ++
  out631.map ([[3], [1], [5], [0, 2, 4], [7], [6]] :: ·) ++
  out632.map ([[3], [1, 5], [0], [2], [4, 7], [6]] :: ·) ++
  out58.map ([[3], [1], [5], [0, 2], [4, 7], [6]] :: ·) ++
  out633.map ([[3], [1], [5], [0], [2, 4, 7], [6]] :: ·) ++ [])

theorem checked634 : fastSearch 6 11 [3, 1, 5, 0, 2, 4, 7, 6] = out634 :=
  (fastSearch_step 6 10 [3, 1, 5, 0, 2, 4, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [3, 1, 5, 0, 2, 4, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 10 (afterEvent e)).map (e :: ·)) next634).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[3], [1, 5], [0, 2], [4], [7], [6]] :: ·)) checked629)
      (congrArg₂ List.append (congrArg (List.map ([[3], [1, 5], [0], [2, 4], [7], [6]] :: ·)) checked630)
      (congrArg₂ List.append (congrArg (List.map ([[3], [1], [5], [0, 2, 4], [7], [6]] :: ·)) checked631)
      (congrArg₂ List.append (congrArg (List.map ([[3], [1, 5], [0], [2], [4, 7], [6]] :: ·)) checked632)
      (congrArg₂ List.append (congrArg (List.map ([[3], [1], [5], [0, 2], [4, 7], [6]] :: ·)) checked58)
      (congrArg₂ List.append (congrArg (List.map ([[3], [1], [5], [0], [2, 4, 7], [6]] :: ·)) checked633)
      (rfl : ([] : List Schedule) = [])))))))))

def out643 : List Schedule := [] ++ (out636.map ([[1, 3, 5], [0], [4], [2], [7], [6]] :: ·) ++
  out637.map ([[1, 3], [5], [0, 4], [2], [7], [6]] :: ·) ++
  out638.map ([[1], [3, 5], [0, 4], [2], [7], [6]] :: ·) ++
  out639.map ([[1, 3], [5], [0], [4], [2, 7], [6]] :: ·) ++
  out640.map ([[1], [3, 5], [0], [4], [2, 7], [6]] :: ·) ++
  out641.map ([[1], [3], [5], [0, 4], [2, 7], [6]] :: ·) ++
  out642.map ([[1, 3, 5], [0, 4], [2, 7], [6]] :: ·) ++ [])

theorem checked643 : fastSearch 6 11 [1, 3, 5, 0, 4, 2, 7, 6] = out643 :=
  (fastSearch_step 6 10 [1, 3, 5, 0, 4, 2, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 3, 5, 0, 4, 2, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 10 (afterEvent e)).map (e :: ·)) next643).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3, 5], [0], [4], [2], [7], [6]] :: ·)) checked636)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [5], [0, 4], [2], [7], [6]] :: ·)) checked637)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3, 5], [0, 4], [2], [7], [6]] :: ·)) checked638)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [5], [0], [4], [2, 7], [6]] :: ·)) checked639)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3, 5], [0], [4], [2, 7], [6]] :: ·)) checked640)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [5], [0, 4], [2, 7], [6]] :: ·)) checked641)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3, 5], [0, 4], [2, 7], [6]] :: ·)) checked642)
      (rfl : ([] : List Schedule) = []))))))))))

def out651 : List Schedule := [] ++ (out644.map ([[1, 3, 5], [0], [2], [7], [4], [6]] :: ·) ++
  out58.map ([[1, 3], [5], [0, 2], [7], [4], [6]] :: ·) ++
  out59.map ([[1], [3, 5], [0, 2], [7], [4], [6]] :: ·) ++
  out645.map ([[1, 3], [5], [0], [2, 7], [4], [6]] :: ·) ++
  out355.map ([[1], [3, 5], [0], [2, 7], [4], [6]] :: ·) ++
  out646.map ([[1], [3], [5], [0, 2, 7], [4], [6]] :: ·) ++
  out647.map ([[1, 3, 5], [0, 2, 7], [4], [6]] :: ·) ++
  out648.map ([[1, 3, 5], [0], [2], [7], [4, 6]] :: ·) ++
  out649.map ([[1], [3], [5], [0, 2, 7], [4, 6]] :: ·) ++
  out650.map ([[1, 3, 5], [0, 2, 7], [4, 6]] :: ·) ++ [])

theorem checked651 : fastSearch 6 11 [1, 3, 5, 0, 2, 7, 4, 6] = out651 :=
  (fastSearch_step 6 10 [1, 3, 5, 0, 2, 7, 4, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 3, 5, 0, 2, 7, 4, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 10 (afterEvent e)).map (e :: ·)) next651).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3, 5], [0], [2], [7], [4], [6]] :: ·)) checked644)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [5], [0, 2], [7], [4], [6]] :: ·)) checked58)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3, 5], [0, 2], [7], [4], [6]] :: ·)) checked59)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [5], [0], [2, 7], [4], [6]] :: ·)) checked645)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3, 5], [0], [2, 7], [4], [6]] :: ·)) checked355)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [5], [0, 2, 7], [4], [6]] :: ·)) checked646)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3, 5], [0, 2, 7], [4], [6]] :: ·)) checked647)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3, 5], [0], [2], [7], [4, 6]] :: ·)) checked648)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [5], [0, 2, 7], [4, 6]] :: ·)) checked649)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3, 5], [0, 2, 7], [4, 6]] :: ·)) checked650)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out654 : List Schedule := [] ++ (out634.map ([[1, 3], [0, 5], [2], [4], [7], [6]] :: ·) ++
  out635.map ([[1, 3], [0], [5], [2, 4], [7], [6]] :: ·) ++
  out643.map ([[1], [3], [0, 5], [2, 4], [7], [6]] :: ·) ++
  out466.map ([[1, 3], [0], [5], [2], [4, 7], [6]] :: ·) ++
  out651.map ([[1], [3], [0, 5], [2], [4, 7], [6]] :: ·) ++
  out652.map ([[1], [3], [0], [5], [2, 4, 7], [6]] :: ·) ++
  out653.map ([[1, 3], [0, 5], [2, 4, 7], [6]] :: ·) ++ [])

theorem checked654 : fastSearch 6 12 [1, 3, 0, 5, 2, 4, 7, 6] = out654 :=
  (fastSearch_step 6 11 [1, 3, 0, 5, 2, 4, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 3, 0, 5, 2, 4, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 11 (afterEvent e)).map (e :: ·)) next654).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0, 5], [2], [4], [7], [6]] :: ·)) checked634)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0], [5], [2, 4], [7], [6]] :: ·)) checked635)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0, 5], [2, 4], [7], [6]] :: ·)) checked643)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0], [5], [2], [4, 7], [6]] :: ·)) checked466)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0, 5], [2], [4, 7], [6]] :: ·)) checked651)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0], [5], [2, 4, 7], [6]] :: ·)) checked652)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0, 5], [2, 4, 7], [6]] :: ·)) checked653)
      (rfl : ([] : List Schedule) = []))))))))))

def out663 : List Schedule := [] ++ (out346.map ([[1, 3], [0, 2], [5], [7], [4], [6]] :: ·) ++
  out466.map ([[1, 3], [0], [2, 5], [7], [4], [6]] :: ·) ++
  out655.map ([[1], [3], [0, 2, 5], [7], [4], [6]] :: ·) ++
  out656.map ([[1, 3], [0], [2], [5, 7], [4], [6]] :: ·) ++
  out657.map ([[1], [3], [0, 2], [5, 7], [4], [6]] :: ·) ++
  out658.map ([[1], [3], [0], [2, 5, 7], [4], [6]] :: ·) ++
  out66.map ([[1], [3], [0, 2, 5], [7], [4, 6]] :: ·) ++
  out659.map ([[1, 3], [0, 2], [5, 7], [4, 6]] :: ·) ++
  out660.map ([[1], [3], [0], [2, 5, 7], [4, 6]] :: ·) ++
  out661.map ([[1], [3], [0, 2, 5, 7], [4, 6]] :: ·) ++
  out662.map ([[1, 3], [0, 2, 5, 7], [4, 6]] :: ·) ++ [])

theorem checked663 : fastSearch 6 12 [1, 3, 0, 2, 5, 7, 4, 6] = out663 :=
  (fastSearch_step 6 11 [1, 3, 0, 2, 5, 7, 4, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 3, 0, 2, 5, 7, 4, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 11 (afterEvent e)).map (e :: ·)) next663).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0, 2], [5], [7], [4], [6]] :: ·)) checked346)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0], [2, 5], [7], [4], [6]] :: ·)) checked466)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0, 2, 5], [7], [4], [6]] :: ·)) checked655)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0], [2], [5, 7], [4], [6]] :: ·)) checked656)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0, 2], [5, 7], [4], [6]] :: ·)) checked657)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0], [2, 5, 7], [4], [6]] :: ·)) checked658)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0, 2, 5], [7], [4, 6]] :: ·)) checked66)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0, 2], [5, 7], [4, 6]] :: ·)) checked659)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0], [2, 5, 7], [4, 6]] :: ·)) checked660)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0, 2, 5, 7], [4, 6]] :: ·)) checked661)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0, 2, 5, 7], [4, 6]] :: ·)) checked662)
      (rfl : ([] : List Schedule) = []))))))))))))))

def out676 : List Schedule := [] ++ (out645.map ([[1, 3], [0, 5], [7], [2], [4], [6]] :: ·) ++
  out665.map ([[1, 3], [0], [5, 7], [2], [4], [6]] :: ·) ++
  out666.map ([[1], [3], [0, 5, 7], [2], [4], [6]] :: ·) ++
  out667.map ([[1, 3], [0], [5], [7], [2, 4], [6]] :: ·) ++
  out668.map ([[1], [3], [0, 5], [7], [2, 4], [6]] :: ·) ++
  out669.map ([[1], [3], [0], [5, 7], [2, 4], [6]] :: ·) ++
  out670.map ([[1, 3], [0, 5, 7], [2, 4], [6]] :: ·) ++
  out671.map ([[1], [3], [0, 5, 7], [2], [4, 6]] :: ·) ++
  out672.map ([[1, 3], [0, 5], [7], [2, 4, 6]] :: ·) ++
  out673.map ([[1, 3], [0], [5, 7], [2, 4, 6]] :: ·) ++
  out674.map ([[1], [3], [0, 5, 7], [2, 4, 6]] :: ·) ++
  out675.map ([[1, 3], [0, 5, 7], [2, 4, 6]] :: ·) ++ [])

theorem checked676 : fastSearch 6 11 [1, 3, 0, 5, 7, 2, 4, 6] = out676 :=
  (fastSearch_step 6 10 [1, 3, 0, 5, 7, 2, 4, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 3, 0, 5, 7, 2, 4, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 10 (afterEvent e)).map (e :: ·)) next676).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0, 5], [7], [2], [4], [6]] :: ·)) checked645)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0], [5, 7], [2], [4], [6]] :: ·)) checked665)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0, 5, 7], [2], [4], [6]] :: ·)) checked666)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0], [5], [7], [2, 4], [6]] :: ·)) checked667)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0, 5], [7], [2, 4], [6]] :: ·)) checked668)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0], [5, 7], [2, 4], [6]] :: ·)) checked669)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0, 5, 7], [2, 4], [6]] :: ·)) checked670)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0, 5, 7], [2], [4, 6]] :: ·)) checked671)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0, 5], [7], [2, 4, 6]] :: ·)) checked672)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0], [5, 7], [2, 4, 6]] :: ·)) checked673)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0, 5, 7], [2, 4, 6]] :: ·)) checked674)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0, 5, 7], [2, 4, 6]] :: ·)) checked675)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out678 : List Schedule := [] ++ (out664.map ([[1], [0, 3, 5], [2], [7], [4], [6]] :: ·) ++
  out676.map ([[1], [0, 3], [5], [2, 7], [4], [6]] :: ·) ++
  out677.map ([[1], [0], [3, 5], [2, 7], [4], [6]] :: ·) ++
  out425.map ([[1], [0, 3, 5], [2], [7], [4, 6]] :: ·) ++ [])

theorem checked678 : fastSearch 6 12 [1, 0, 3, 5, 2, 7, 4, 6] = out678 :=
  (fastSearch_step 6 11 [1, 0, 3, 5, 2, 7, 4, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 3, 5, 2, 7, 4, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 11 (afterEvent e)).map (e :: ·)) next678).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3, 5], [2], [7], [4], [6]] :: ·)) checked664)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3], [5], [2, 7], [4], [6]] :: ·)) checked676)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [3, 5], [2, 7], [4], [6]] :: ·)) checked677)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3, 5], [2], [7], [4, 6]] :: ·)) checked425)
      (rfl : ([] : List Schedule) = [])))))))

def out679 : List Schedule := [] ++ (out654.map ([[1], [0, 3], [2, 5], [4], [7], [6]] :: ·) ++
  out663.map ([[1], [0, 3], [2], [5], [4, 7], [6]] :: ·) ++
  out678.map ([[1], [0], [3], [2, 5], [4, 7], [6]] :: ·) ++ [])

theorem checked679 : fastSearch 6 13 [1, 0, 3, 2, 5, 4, 7, 6] = out679 :=
  (fastSearch_step 6 12 [1, 0, 3, 2, 5, 4, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 3, 2, 5, 4, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 12 (afterEvent e)).map (e :: ·)) next679).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3], [2, 5], [4], [7], [6]] :: ·)) checked654)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3], [2], [5], [4, 7], [6]] :: ·)) checked663)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [3], [2, 5], [4, 7], [6]] :: ·)) checked678)
      (rfl : ([] : List Schedule) = []))))))

def out688 : List Schedule := [] ++ (out681.map ([[1, 5], [0, 4], [2], [3], [7], [6]] :: ·) ++
  out682.map ([[1, 5], [0], [4], [2, 3], [7], [6]] :: ·) ++
  out683.map ([[1], [5], [0, 4], [2, 3], [7], [6]] :: ·) ++
  out684.map ([[1, 5], [0], [4], [2], [3, 7], [6]] :: ·) ++
  out685.map ([[1], [5], [0, 4], [2], [3, 7], [6]] :: ·) ++
  out686.map ([[1], [5], [0], [4], [2, 3, 7], [6]] :: ·) ++
  out687.map ([[1, 5], [0, 4], [2, 3, 7], [6]] :: ·) ++ [])

theorem checked688 : fastSearch 6 11 [1, 5, 0, 4, 2, 3, 7, 6] = out688 :=
  (fastSearch_step 6 10 [1, 5, 0, 4, 2, 3, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 5, 0, 4, 2, 3, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 10 (afterEvent e)).map (e :: ·)) next688).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1, 5], [0, 4], [2], [3], [7], [6]] :: ·)) checked681)
      (congrArg₂ List.append (congrArg (List.map ([[1, 5], [0], [4], [2, 3], [7], [6]] :: ·)) checked682)
      (congrArg₂ List.append (congrArg (List.map ([[1], [5], [0, 4], [2, 3], [7], [6]] :: ·)) checked683)
      (congrArg₂ List.append (congrArg (List.map ([[1, 5], [0], [4], [2], [3, 7], [6]] :: ·)) checked684)
      (congrArg₂ List.append (congrArg (List.map ([[1], [5], [0, 4], [2], [3, 7], [6]] :: ·)) checked685)
      (congrArg₂ List.append (congrArg (List.map ([[1], [5], [0], [4], [2, 3, 7], [6]] :: ·)) checked686)
      (congrArg₂ List.append (congrArg (List.map ([[1, 5], [0, 4], [2, 3, 7], [6]] :: ·)) checked687)
      (rfl : ([] : List Schedule) = []))))))))))

def out691 : List Schedule := [] ++ (out688.map ([[1], [0, 5], [2, 4], [3], [7], [6]] :: ·) ++
  out689.map ([[1], [0, 5], [2], [4], [3, 7], [6]] :: ·) ++
  out690.map ([[1], [0], [5], [2, 4], [3, 7], [6]] :: ·) ++ [])

theorem checked691 : fastSearch 6 12 [1, 0, 5, 2, 4, 3, 7, 6] = out691 :=
  (fastSearch_step 6 11 [1, 0, 5, 2, 4, 3, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 5, 2, 4, 3, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 11 (afterEvent e)).map (e :: ·)) next691).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 5], [2, 4], [3], [7], [6]] :: ·)) checked688)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 5], [2], [4], [3, 7], [6]] :: ·)) checked689)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [5], [2, 4], [3, 7], [6]] :: ·)) checked690)
      (rfl : ([] : List Schedule) = []))))))

def out696 : List Schedule := [] ++ (out692.map ([[1], [0, 2, 5], [4], [7], [3], [6]] :: ·) ++
  out693.map ([[1], [0, 2], [5], [4, 7], [3], [6]] :: ·) ++
  out694.map ([[1], [0], [2, 5], [4, 7], [3], [6]] :: ·) ++
  out695.map ([[1], [0, 2, 5], [4], [7], [3, 6]] :: ·) ++ [])

theorem checked696 : fastSearch 6 12 [1, 0, 2, 5, 4, 7, 3, 6] = out696 :=
  (fastSearch_step 6 11 [1, 0, 2, 5, 4, 7, 3, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 2, 5, 4, 7, 3, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 11 (afterEvent e)).map (e :: ·)) next696).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2, 5], [4], [7], [3], [6]] :: ·)) checked692)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2], [5], [4, 7], [3], [6]] :: ·)) checked693)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [2, 5], [4, 7], [3], [6]] :: ·)) checked694)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2, 5], [4], [7], [3, 6]] :: ·)) checked695)
      (rfl : ([] : List Schedule) = [])))))))

def out701 : List Schedule := [] ++ (out697.map ([[0, 2], [1, 5], [4], [7], [3], [6]] :: ·) ++
  out698.map ([[0, 2], [1], [5], [4, 7], [3], [6]] :: ·) ++
  out699.map ([[0], [2], [1, 5], [4, 7], [3], [6]] :: ·) ++
  out700.map ([[0, 2], [1, 5], [4, 7], [3, 6]] :: ·) ++ [])

theorem checked701 : fastSearch 6 12 [0, 2, 1, 5, 4, 7, 3, 6] = out701 :=
  (fastSearch_step 6 11 [0, 2, 1, 5, 4, 7, 3, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 1, 5, 4, 7, 3, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 11 (afterEvent e)).map (e :: ·)) next701).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1, 5], [4], [7], [3], [6]] :: ·)) checked697)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1], [5], [4, 7], [3], [6]] :: ·)) checked698)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 5], [4, 7], [3], [6]] :: ·)) checked699)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1, 5], [4, 7], [3, 6]] :: ·)) checked700)
      (rfl : ([] : List Schedule) = [])))))))

def out707 : List Schedule := [] ++ (out703.map ([[0, 5], [1, 4], [2], [7], [3], [6]] :: ·) ++
  out704.map ([[0, 5], [1], [4], [2, 7], [3], [6]] :: ·) ++
  out705.map ([[0], [5], [1, 4], [2, 7], [3], [6]] :: ·) ++
  out706.map ([[0, 5], [1, 4], [2, 7], [3, 6]] :: ·) ++ [])

theorem checked707 : fastSearch 6 11 [0, 5, 1, 4, 2, 7, 3, 6] = out707 :=
  (fastSearch_step 6 10 [0, 5, 1, 4, 2, 7, 3, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 5, 1, 4, 2, 7, 3, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 10 (afterEvent e)).map (e :: ·)) next707).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 5], [1, 4], [2], [7], [3], [6]] :: ·)) checked703)
      (congrArg₂ List.append (congrArg (List.map ([[0, 5], [1], [4], [2, 7], [3], [6]] :: ·)) checked704)
      (congrArg₂ List.append (congrArg (List.map ([[0], [5], [1, 4], [2, 7], [3], [6]] :: ·)) checked705)
      (congrArg₂ List.append (congrArg (List.map ([[0, 5], [1, 4], [2, 7], [3, 6]] :: ·)) checked706)
      (rfl : ([] : List Schedule) = [])))))))

def out714 : List Schedule := [] ++ (out702.map ([[0, 1, 5], [2], [4], [7], [3], [6]] :: ·) ++
  out690.map ([[0, 1], [5], [2, 4], [7], [3], [6]] :: ·) ++
  out707.map ([[0], [1, 5], [2, 4], [7], [3], [6]] :: ·) ++
  out694.map ([[0, 1], [5], [2], [4, 7], [3], [6]] :: ·) ++
  out708.map ([[0], [1, 5], [2], [4, 7], [3], [6]] :: ·) ++
  out709.map ([[0], [1], [5], [2, 4, 7], [3], [6]] :: ·) ++
  out710.map ([[0, 1, 5], [2, 4, 7], [3], [6]] :: ·) ++
  out711.map ([[0, 1, 5], [2], [4], [7], [3, 6]] :: ·) ++
  out712.map ([[0], [1], [5], [2, 4, 7], [3, 6]] :: ·) ++
  out713.map ([[0, 1, 5], [2, 4, 7], [3, 6]] :: ·) ++ [])

theorem checked714 : fastSearch 6 12 [0, 1, 5, 2, 4, 7, 3, 6] = out714 :=
  (fastSearch_step 6 11 [0, 1, 5, 2, 4, 7, 3, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 5, 2, 4, 7, 3, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 11 (afterEvent e)).map (e :: ·)) next714).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 5], [2], [4], [7], [3], [6]] :: ·)) checked702)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [5], [2, 4], [7], [3], [6]] :: ·)) checked690)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 5], [2, 4], [7], [3], [6]] :: ·)) checked707)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [5], [2], [4, 7], [3], [6]] :: ·)) checked694)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 5], [2], [4, 7], [3], [6]] :: ·)) checked708)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [5], [2, 4, 7], [3], [6]] :: ·)) checked709)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 5], [2, 4, 7], [3], [6]] :: ·)) checked710)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 5], [2], [4], [7], [3, 6]] :: ·)) checked711)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [5], [2, 4, 7], [3, 6]] :: ·)) checked712)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 5], [2, 4, 7], [3, 6]] :: ·)) checked713)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out715 : List Schedule := [] ++ (out9.map ([[0, 1, 2], [5], [4], [3], [7], [6]] :: ·) ++
  out691.map ([[0, 1], [2, 5], [4], [3], [7], [6]] :: ·) ++
  out487.map ([[0], [1, 2, 5], [4], [3], [7], [6]] :: ·) ++
  out696.map ([[0, 1], [2], [5], [4], [3, 7], [6]] :: ·) ++
  out701.map ([[0], [1, 2], [5], [4], [3, 7], [6]] :: ·) ++
  out714.map ([[0], [1], [2, 5], [4], [3, 7], [6]] :: ·) ++ [])

theorem checked715 : fastSearch 6 13 [0, 1, 2, 5, 4, 3, 7, 6] = out715 :=
  (fastSearch_step 6 12 [0, 1, 2, 5, 4, 3, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 2, 5, 4, 3, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 12 (afterEvent e)).map (e :: ·)) next715).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [5], [4], [3], [7], [6]] :: ·)) checked9)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2, 5], [4], [3], [7], [6]] :: ·)) checked691)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 5], [4], [3], [7], [6]] :: ·)) checked487)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2], [5], [4], [3, 7], [6]] :: ·)) checked696)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2], [5], [4], [3, 7], [6]] :: ·)) checked701)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 5], [4], [3, 7], [6]] :: ·)) checked714)
      (rfl : ([] : List Schedule) = [])))))))))

end MarkedDeterminantCoverage6
