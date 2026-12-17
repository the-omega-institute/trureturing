/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/TermPaths/Part03
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/TermPaths/Part03.checked501
   digest: Combine exact sweep branches for mark 1. -/
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.TermPaths.Part02

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage1

set_option maxRecDepth 200000
set_option maxHeartbeats 0

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

def out501 : List Schedule := [] ++ (out497.map ([[1], [3], [0, 7], [2, 5], [4], [6]] :: ·) ++
  out498.map ([[1], [3], [0, 7], [2], [5], [4, 6]] :: ·) ++
  out499.map ([[1], [3], [0], [7], [2, 5], [4, 6]] :: ·) ++
  out500.map ([[1, 3], [0, 7], [2, 5], [4, 6]] :: ·) ++ [])

theorem checked501 : fastSearch 1 11 [1, 3, 0, 7, 2, 5, 4, 6] = out501 :=
  (fastSearch_step 1 10 [1, 3, 0, 7, 2, 5, 4, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 3, 0, 7, 2, 5, 4, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 10 (afterEvent e)).map (e :: ·)) next501).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0, 7], [2, 5], [4], [6]] :: ·)) checked497)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0, 7], [2], [5], [4, 6]] :: ·)) checked498)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0], [7], [2, 5], [4, 6]] :: ·)) checked499)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0, 7], [2, 5], [4, 6]] :: ·)) checked500)
      (rfl : ([] : List Schedule) = [])))))))

def out503 : List Schedule := [] ++ (out501.map ([[1], [0, 3], [2, 7], [5], [4], [6]] :: ·) ++
  out125.map ([[1], [0, 3], [2], [7], [5], [4, 6]] :: ·) ++
  out502.map ([[1], [0], [3], [2, 7], [5], [4, 6]] :: ·) ++ [])

theorem checked503 : fastSearch 1 12 [1, 0, 3, 2, 7, 5, 4, 6] = out503 :=
  (fastSearch_step 1 11 [1, 0, 3, 2, 7, 5, 4, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 3, 2, 7, 5, 4, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 11 (afterEvent e)).map (e :: ·)) next503).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3], [2, 7], [5], [4], [6]] :: ·)) checked501)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3], [2], [7], [5], [4, 6]] :: ·)) checked125)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [3], [2, 7], [5], [4, 6]] :: ·)) checked502)
      (rfl : ([] : List Schedule) = []))))))

def out509 : List Schedule := [] ++ (out464.map ([[0, 1, 3], [2], [4], [5], [7], [6]] :: ·) ++
  out465.map ([[0], [1], [3], [2, 4, 5], [7], [6]] :: ·) ++
  out473.map ([[0, 1], [3], [2, 4, 5], [7], [6]] :: ·) ++
  out474.map ([[0], [1, 3], [2, 4, 5], [7], [6]] :: ·) ++
  out475.map ([[0, 1, 3], [2, 4, 5], [7], [6]] :: ·) ++
  out494.map ([[0], [1], [3], [2, 4], [5, 7], [6]] :: ·) ++
  out495.map ([[0, 1, 3], [2, 4], [5, 7], [6]] :: ·) ++
  out496.map ([[0], [1], [3], [2], [4, 5, 7], [6]] :: ·) ++
  out503.map ([[0, 1], [3], [2], [4, 5, 7], [6]] :: ·) ++
  out504.map ([[0], [1, 3], [2], [4, 5, 7], [6]] :: ·) ++
  out505.map ([[0, 1, 3], [2], [4, 5, 7], [6]] :: ·) ++
  out506.map ([[0, 1], [3], [2, 4, 5, 7], [6]] :: ·) ++
  out507.map ([[0], [1, 3], [2, 4, 5, 7], [6]] :: ·) ++
  out508.map ([[0, 1, 3], [2, 4, 5, 7], [6]] :: ·) ++ [])

theorem checked509 : fastSearch 1 13 [0, 1, 3, 2, 4, 5, 7, 6] = out509 :=
  (fastSearch_step 1 12 [0, 1, 3, 2, 4, 5, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 3, 2, 4, 5, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 12 (afterEvent e)).map (e :: ·)) next509).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [2], [4], [5], [7], [6]] :: ·)) checked464)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3], [2, 4, 5], [7], [6]] :: ·)) checked465)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [3], [2, 4, 5], [7], [6]] :: ·)) checked473)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3], [2, 4, 5], [7], [6]] :: ·)) checked474)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [2, 4, 5], [7], [6]] :: ·)) checked475)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3], [2, 4], [5, 7], [6]] :: ·)) checked494)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [2, 4], [5, 7], [6]] :: ·)) checked495)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3], [2], [4, 5, 7], [6]] :: ·)) checked496)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [3], [2], [4, 5, 7], [6]] :: ·)) checked503)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3], [2], [4, 5, 7], [6]] :: ·)) checked504)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [2], [4, 5, 7], [6]] :: ·)) checked505)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [3], [2, 4, 5, 7], [6]] :: ·)) checked506)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3], [2, 4, 5, 7], [6]] :: ·)) checked507)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [2, 4, 5, 7], [6]] :: ·)) checked508)
      (rfl : ([] : List Schedule) = [])))))))))))))))))

def out521 : List Schedule := [] ++ (out512.map ([[0, 1, 4], [5], [2], [7], [3], [6]] :: ·) ++
  out513.map ([[0], [1], [4, 5], [2, 7], [3], [6]] :: ·) ++
  out514.map ([[0, 1, 4, 5], [2, 7], [3], [6]] :: ·) ++
  out515.map ([[0], [1], [4, 5], [2], [7], [3, 6]] :: ·) ++
  out516.map ([[0, 1, 4, 5], [2], [7], [3, 6]] :: ·) ++
  out517.map ([[0], [1], [4], [5], [2, 7], [3, 6]] :: ·) ++
  out518.map ([[0, 1, 4], [5], [2, 7], [3, 6]] :: ·) ++
  out200.map ([[0, 1], [4, 5], [2, 7], [3, 6]] :: ·) ++
  out519.map ([[0], [1, 4, 5], [2, 7], [3, 6]] :: ·) ++
  out520.map ([[0, 1, 4, 5], [2, 7], [3, 6]] :: ·) ++ [])

theorem checked521 : fastSearch 1 11 [0, 1, 4, 5, 2, 7, 3, 6] = out521 :=
  (fastSearch_step 1 10 [0, 1, 4, 5, 2, 7, 3, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 4, 5, 2, 7, 3, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 10 (afterEvent e)).map (e :: ·)) next521).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [5], [2], [7], [3], [6]] :: ·)) checked512)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4, 5], [2, 7], [3], [6]] :: ·)) checked513)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4, 5], [2, 7], [3], [6]] :: ·)) checked514)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4, 5], [2], [7], [3, 6]] :: ·)) checked515)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4, 5], [2], [7], [3, 6]] :: ·)) checked516)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4], [5], [2, 7], [3, 6]] :: ·)) checked517)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [5], [2, 7], [3, 6]] :: ·)) checked518)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [4, 5], [2, 7], [3, 6]] :: ·)) checked200)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4, 5], [2, 7], [3, 6]] :: ·)) checked519)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4, 5], [2, 7], [3, 6]] :: ·)) checked520)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out523 : List Schedule := [] ++ (out511.map ([[0, 1, 4], [2], [5], [3], [7], [6]] :: ·) ++
  out521.map ([[0], [1], [4], [2, 5], [3, 7], [6]] :: ·) ++
  out522.map ([[0, 1, 4], [2, 5], [3, 7], [6]] :: ·) ++ [])

theorem checked523 : fastSearch 1 12 [0, 1, 4, 2, 5, 3, 7, 6] = out523 :=
  (fastSearch_step 1 11 [0, 1, 4, 2, 5, 3, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 4, 2, 5, 3, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 11 (afterEvent e)).map (e :: ·)) next523).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [2], [5], [3], [7], [6]] :: ·)) checked511)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4], [2, 5], [3, 7], [6]] :: ·)) checked521)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [2, 5], [3, 7], [6]] :: ·)) checked522)
      (rfl : ([] : List Schedule) = []))))))

def out534 : List Schedule := [] ++ (out527.map ([[1], [0, 4, 7], [3], [2], [5], [6]] :: ·) ++
  out528.map ([[1], [0, 4], [7], [3], [2, 5], [6]] :: ·) ++
  out529.map ([[1], [0], [4, 7], [3], [2, 5], [6]] :: ·) ++
  out530.map ([[1], [0, 4], [7], [3], [2], [5, 6]] :: ·) ++
  out531.map ([[1], [0], [4, 7], [3], [2], [5, 6]] :: ·) ++
  out532.map ([[1], [0], [4], [7], [3], [2, 5, 6]] :: ·) ++
  out533.map ([[1], [0, 4, 7], [3], [2, 5, 6]] :: ·) ++ [])

theorem checked534 : fastSearch 1 11 [1, 0, 4, 7, 3, 2, 5, 6] = out534 :=
  (fastSearch_step 1 10 [1, 0, 4, 7, 3, 2, 5, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 4, 7, 3, 2, 5, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 10 (afterEvent e)).map (e :: ·)) next534).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 4, 7], [3], [2], [5], [6]] :: ·)) checked527)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 4], [7], [3], [2, 5], [6]] :: ·)) checked528)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [4, 7], [3], [2, 5], [6]] :: ·)) checked529)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 4], [7], [3], [2], [5, 6]] :: ·)) checked530)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [4, 7], [3], [2], [5, 6]] :: ·)) checked531)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [4], [7], [3], [2, 5, 6]] :: ·)) checked532)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 4, 7], [3], [2, 5, 6]] :: ·)) checked533)
      (rfl : ([] : List Schedule) = []))))))))))

def out540 : List Schedule := [] ++ (out525.map ([[0, 1, 4], [2], [3], [7], [5], [6]] :: ·) ++
  out526.map ([[0], [1], [4], [2, 3, 7], [5], [6]] :: ·) ++
  out534.map ([[0, 1], [4], [2, 3, 7], [5], [6]] :: ·) ++
  out535.map ([[0], [1, 4], [2, 3, 7], [5], [6]] :: ·) ++
  out536.map ([[0, 1, 4], [2, 3, 7], [5], [6]] :: ·) ++
  out235.map ([[0], [1], [4], [2, 3], [7], [5, 6]] :: ·) ++
  out301.map ([[0, 1, 4], [2, 3], [7], [5, 6]] :: ·) ++
  out537.map ([[0], [1], [4], [2], [3, 7], [5, 6]] :: ·) ++
  out538.map ([[0, 1, 4], [2], [3, 7], [5, 6]] :: ·) ++
  out539.map ([[0, 1, 4], [2, 3, 7], [5, 6]] :: ·) ++ [])

theorem checked540 : fastSearch 1 12 [0, 1, 4, 2, 3, 7, 5, 6] = out540 :=
  (fastSearch_step 1 11 [0, 1, 4, 2, 3, 7, 5, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 4, 2, 3, 7, 5, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 11 (afterEvent e)).map (e :: ·)) next540).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [2], [3], [7], [5], [6]] :: ·)) checked525)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4], [2, 3, 7], [5], [6]] :: ·)) checked526)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [4], [2, 3, 7], [5], [6]] :: ·)) checked534)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4], [2, 3, 7], [5], [6]] :: ·)) checked535)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [2, 3, 7], [5], [6]] :: ·)) checked536)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4], [2, 3], [7], [5, 6]] :: ·)) checked235)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [2, 3], [7], [5, 6]] :: ·)) checked301)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4], [2], [3, 7], [5, 6]] :: ·)) checked537)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [2], [3, 7], [5, 6]] :: ·)) checked538)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [2, 3, 7], [5, 6]] :: ·)) checked539)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out552 : List Schedule := [] ++ (out542.map ([[0, 1, 2], [4], [7], [5], [3], [6]] :: ·) ++
  out543.map ([[0], [1], [2, 4, 7], [5], [3], [6]] :: ·) ++
  out544.map ([[0, 1], [2, 4, 7], [5], [3], [6]] :: ·) ++
  out545.map ([[0, 1, 2, 4, 7], [5], [3], [6]] :: ·) ++
  out546.map ([[0], [1], [2, 4], [7], [5], [3, 6]] :: ·) ++
  out547.map ([[0, 1, 2, 4], [7], [5], [3, 6]] :: ·) ++
  out548.map ([[0], [1], [2], [4, 7], [5], [3, 6]] :: ·) ++
  out549.map ([[0, 1, 2], [4, 7], [5], [3, 6]] :: ·) ++
  out550.map ([[0], [1, 2, 4, 7], [5], [3, 6]] :: ·) ++
  out551.map ([[0, 1, 2, 4, 7], [5], [3, 6]] :: ·) ++ [])

theorem checked552 : fastSearch 1 12 [0, 1, 2, 4, 7, 5, 3, 6] = out552 :=
  (fastSearch_step 1 11 [0, 1, 2, 4, 7, 5, 3, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 2, 4, 7, 5, 3, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 11 (afterEvent e)).map (e :: ·)) next552).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [4], [7], [5], [3], [6]] :: ·)) checked542)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 4, 7], [5], [3], [6]] :: ·)) checked543)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2, 4, 7], [5], [3], [6]] :: ·)) checked544)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 4, 7], [5], [3], [6]] :: ·)) checked545)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 4], [7], [5], [3, 6]] :: ·)) checked546)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 4], [7], [5], [3, 6]] :: ·)) checked547)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2], [4, 7], [5], [3, 6]] :: ·)) checked548)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [4, 7], [5], [3, 6]] :: ·)) checked549)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 4, 7], [5], [3, 6]] :: ·)) checked550)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 4, 7], [5], [3, 6]] :: ·)) checked551)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out558 : List Schedule := [] ++ (out553.map ([[1], [0, 2, 4], [7], [5], [3], [6]] :: ·) ++
  out554.map ([[1], [0, 2], [4, 7], [5], [3], [6]] :: ·) ++
  out544.map ([[1], [0], [2, 4, 7], [5], [3], [6]] :: ·) ++
  out555.map ([[1], [0, 2], [4], [7], [5], [3, 6]] :: ·) ++
  out556.map ([[1], [0], [2, 4], [7], [5], [3, 6]] :: ·) ++
  out557.map ([[1], [0], [2], [4, 7], [5], [3, 6]] :: ·) ++ [])

theorem checked558 : fastSearch 1 12 [1, 0, 2, 4, 7, 5, 3, 6] = out558 :=
  (fastSearch_step 1 11 [1, 0, 2, 4, 7, 5, 3, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 2, 4, 7, 5, 3, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 11 (afterEvent e)).map (e :: ·)) next558).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2, 4], [7], [5], [3], [6]] :: ·)) checked553)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2], [4, 7], [5], [3], [6]] :: ·)) checked554)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [2, 4, 7], [5], [3], [6]] :: ·)) checked544)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2], [4], [7], [5], [3, 6]] :: ·)) checked555)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [2, 4], [7], [5], [3, 6]] :: ·)) checked556)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [2], [4, 7], [5], [3, 6]] :: ·)) checked557)
      (rfl : ([] : List Schedule) = [])))))))))

def out563 : List Schedule := [] ++ (out8.map ([[0, 1, 2], [4], [3], [5], [7], [6]] :: ·) ++
  out523.map ([[0], [1], [2, 4], [3, 5], [7], [6]] :: ·) ++
  out524.map ([[0, 1, 2, 4], [3, 5], [7], [6]] :: ·) ++
  out540.map ([[0], [1], [2, 4], [3], [5, 7], [6]] :: ·) ++
  out541.map ([[0, 1, 2, 4], [3], [5, 7], [6]] :: ·) ++
  out552.map ([[0], [1], [2], [4], [3, 5, 7], [6]] :: ·) ++
  out558.map ([[0, 1], [2], [4], [3, 5, 7], [6]] :: ·) ++
  out559.map ([[0], [1, 2], [4], [3, 5, 7], [6]] :: ·) ++
  out560.map ([[0, 1, 2], [4], [3, 5, 7], [6]] :: ·) ++
  out561.map ([[0], [1, 2, 4], [3, 5, 7], [6]] :: ·) ++
  out562.map ([[0, 1, 2, 4], [3, 5, 7], [6]] :: ·) ++ [])

theorem checked563 : fastSearch 1 13 [0, 1, 2, 4, 3, 5, 7, 6] = out563 :=
  (fastSearch_step 1 12 [0, 1, 2, 4, 3, 5, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 2, 4, 3, 5, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 12 (afterEvent e)).map (e :: ·)) next563).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [4], [3], [5], [7], [6]] :: ·)) checked8)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 4], [3, 5], [7], [6]] :: ·)) checked523)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 4], [3, 5], [7], [6]] :: ·)) checked524)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 4], [3], [5, 7], [6]] :: ·)) checked540)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 4], [3], [5, 7], [6]] :: ·)) checked541)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2], [4], [3, 5, 7], [6]] :: ·)) checked552)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2], [4], [3, 5, 7], [6]] :: ·)) checked558)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2], [4], [3, 5, 7], [6]] :: ·)) checked559)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [4], [3, 5, 7], [6]] :: ·)) checked560)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 4], [3, 5, 7], [6]] :: ·)) checked561)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 4], [3, 5, 7], [6]] :: ·)) checked562)
      (rfl : ([] : List Schedule) = []))))))))))))))

def out572 : List Schedule := [] ++ (out567.map ([[0, 1, 5], [3], [2], [4], [7], [6]] :: ·) ++
  out568.map ([[0], [1], [5], [3], [2, 4, 7], [6]] :: ·) ++
  out569.map ([[0, 1], [5], [3], [2, 4, 7], [6]] :: ·) ++
  out570.map ([[0], [1, 5], [3], [2, 4, 7], [6]] :: ·) ++
  out571.map ([[0, 1, 5], [3], [2, 4, 7], [6]] :: ·) ++ [])

theorem checked572 : fastSearch 1 12 [0, 1, 5, 3, 2, 4, 7, 6] = out572 :=
  (fastSearch_step 1 11 [0, 1, 5, 3, 2, 4, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 5, 3, 2, 4, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 11 (afterEvent e)).map (e :: ·)) next572).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 5], [3], [2], [4], [7], [6]] :: ·)) checked567)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [5], [3], [2, 4, 7], [6]] :: ·)) checked568)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [5], [3], [2, 4, 7], [6]] :: ·)) checked569)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 5], [3], [2, 4, 7], [6]] :: ·)) checked570)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 5], [3], [2, 4, 7], [6]] :: ·)) checked571)
      (rfl : ([] : List Schedule) = []))))))))

def out575 : List Schedule := [] ++ (out573.map ([[1], [0, 5], [3], [2, 4], [7], [6]] :: ·) ++
  out574.map ([[1], [0, 5], [3], [2], [4, 7], [6]] :: ·) ++
  out569.map ([[1], [0], [5], [3], [2, 4, 7], [6]] :: ·) ++ [])

theorem checked575 : fastSearch 1 12 [1, 0, 5, 3, 2, 4, 7, 6] = out575 :=
  (fastSearch_step 1 11 [1, 0, 5, 3, 2, 4, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 5, 3, 2, 4, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 11 (afterEvent e)).map (e :: ·)) next575).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 5], [3], [2, 4], [7], [6]] :: ·)) checked573)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 5], [3], [2], [4, 7], [6]] :: ·)) checked574)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [5], [3], [2, 4, 7], [6]] :: ·)) checked569)
      (rfl : ([] : List Schedule) = []))))))

def out585 : List Schedule := [] ++ (out579.map ([[1], [0, 3, 7], [5], [2], [4], [6]] :: ·) ++
  out580.map ([[1], [0, 3], [7], [5], [2, 4], [6]] :: ·) ++
  out581.map ([[1], [0], [3, 7], [5], [2, 4], [6]] :: ·) ++
  out499.map ([[1], [0, 3], [7], [5], [2], [4, 6]] :: ·) ++
  out582.map ([[1], [0], [3, 7], [5], [2], [4, 6]] :: ·) ++
  out583.map ([[1], [0], [3], [7], [5], [2, 4, 6]] :: ·) ++
  out584.map ([[1], [0, 3, 7], [5], [2, 4, 6]] :: ·) ++ [])

theorem checked585 : fastSearch 1 11 [1, 0, 3, 7, 5, 2, 4, 6] = out585 :=
  (fastSearch_step 1 10 [1, 0, 3, 7, 5, 2, 4, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 3, 7, 5, 2, 4, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 10 (afterEvent e)).map (e :: ·)) next585).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3, 7], [5], [2], [4], [6]] :: ·)) checked579)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3], [7], [5], [2, 4], [6]] :: ·)) checked580)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [3, 7], [5], [2, 4], [6]] :: ·)) checked581)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3], [7], [5], [2], [4, 6]] :: ·)) checked499)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [3, 7], [5], [2], [4, 6]] :: ·)) checked582)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [3], [7], [5], [2, 4, 6]] :: ·)) checked583)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3, 7], [5], [2, 4, 6]] :: ·)) checked584)
      (rfl : ([] : List Schedule) = []))))))))))

def out593 : List Schedule := [] ++ (out577.map ([[0, 1, 3], [2], [5], [7], [4], [6]] :: ·) ++
  out578.map ([[0], [1], [3], [2, 5, 7], [4], [6]] :: ·) ++
  out585.map ([[0, 1], [3], [2, 5, 7], [4], [6]] :: ·) ++
  out586.map ([[0], [1, 3], [2, 5, 7], [4], [6]] :: ·) ++
  out587.map ([[0, 1, 3], [2, 5, 7], [4], [6]] :: ·) ++
  out588.map ([[0], [1], [3], [2, 5], [7], [4, 6]] :: ·) ++
  out589.map ([[0, 1, 3], [2, 5], [7], [4, 6]] :: ·) ++
  out590.map ([[0], [1], [3], [2], [5, 7], [4, 6]] :: ·) ++
  out591.map ([[0, 1, 3], [2], [5, 7], [4, 6]] :: ·) ++
  out592.map ([[0, 1, 3], [2, 5, 7], [4, 6]] :: ·) ++ [])

theorem checked593 : fastSearch 1 12 [0, 1, 3, 2, 5, 7, 4, 6] = out593 :=
  (fastSearch_step 1 11 [0, 1, 3, 2, 5, 7, 4, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 3, 2, 5, 7, 4, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 11 (afterEvent e)).map (e :: ·)) next593).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [2], [5], [7], [4], [6]] :: ·)) checked577)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3], [2, 5, 7], [4], [6]] :: ·)) checked578)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [3], [2, 5, 7], [4], [6]] :: ·)) checked585)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3], [2, 5, 7], [4], [6]] :: ·)) checked586)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [2, 5, 7], [4], [6]] :: ·)) checked587)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3], [2, 5], [7], [4, 6]] :: ·)) checked588)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [2, 5], [7], [4, 6]] :: ·)) checked589)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3], [2], [5, 7], [4, 6]] :: ·)) checked590)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [2], [5, 7], [4, 6]] :: ·)) checked591)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [2, 5, 7], [4, 6]] :: ·)) checked592)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out606 : List Schedule := [] ++ (out596.map ([[0, 1, 5], [2], [7], [3], [4], [6]] :: ·) ++
  out597.map ([[0], [1], [5], [2, 7], [3, 4], [6]] :: ·) ++
  out598.map ([[0, 1, 5], [2, 7], [3, 4], [6]] :: ·) ++
  out599.map ([[0], [1], [5], [2, 7], [3], [4, 6]] :: ·) ++
  out600.map ([[0, 1, 5], [2, 7], [3], [4, 6]] :: ·) ++
  out601.map ([[0], [1], [5], [2], [7], [3, 4, 6]] :: ·) ++
  out602.map ([[0, 1], [5], [2], [7], [3, 4, 6]] :: ·) ++
  out603.map ([[0], [1, 5], [2], [7], [3, 4, 6]] :: ·) ++
  out604.map ([[0, 1, 5], [2], [7], [3, 4, 6]] :: ·) ++
  out605.map ([[0, 1, 5], [2, 7], [3, 4, 6]] :: ·) ++ [])

theorem checked606 : fastSearch 1 11 [0, 1, 5, 2, 7, 3, 4, 6] = out606 :=
  (fastSearch_step 1 10 [0, 1, 5, 2, 7, 3, 4, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 5, 2, 7, 3, 4, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 10 (afterEvent e)).map (e :: ·)) next606).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 5], [2], [7], [3], [4], [6]] :: ·)) checked596)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [5], [2, 7], [3, 4], [6]] :: ·)) checked597)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 5], [2, 7], [3, 4], [6]] :: ·)) checked598)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [5], [2, 7], [3], [4, 6]] :: ·)) checked599)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 5], [2, 7], [3], [4, 6]] :: ·)) checked600)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [5], [2], [7], [3, 4, 6]] :: ·)) checked601)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [5], [2], [7], [3, 4, 6]] :: ·)) checked602)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 5], [2], [7], [3, 4, 6]] :: ·)) checked603)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 5], [2], [7], [3, 4, 6]] :: ·)) checked604)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 5], [2, 7], [3, 4, 6]] :: ·)) checked605)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out620 : List Schedule := [] ++ (out610.map ([[0, 1, 2], [5], [7], [3], [6], [4]] :: ·) ++
  out611.map ([[0], [1], [2, 5, 7], [3], [6], [4]] :: ·) ++
  out612.map ([[0, 1], [2, 5, 7], [3], [6], [4]] :: ·) ++
  out613.map ([[0, 1, 2, 5, 7], [3], [6], [4]] :: ·) ++
  out614.map ([[0], [1], [2, 5], [7], [3, 6], [4]] :: ·) ++
  out615.map ([[0, 1, 2, 5], [7], [3, 6], [4]] :: ·) ++
  out616.map ([[0], [1], [2], [5, 7], [3, 6], [4]] :: ·) ++
  out617.map ([[0, 1, 2], [5, 7], [3, 6], [4]] :: ·) ++
  out618.map ([[0], [1, 2, 5, 7], [3, 6], [4]] :: ·) ++
  out619.map ([[0, 1, 2, 5, 7], [3, 6], [4]] :: ·) ++ [])

theorem checked620 : fastSearch 1 11 [0, 1, 2, 5, 7, 3, 6, 4] = out620 :=
  (fastSearch_step 1 10 [0, 1, 2, 5, 7, 3, 6, 4]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 2, 5, 7, 3, 6, 4] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 10 (afterEvent e)).map (e :: ·)) next620).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [5], [7], [3], [6], [4]] :: ·)) checked610)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 5, 7], [3], [6], [4]] :: ·)) checked611)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2, 5, 7], [3], [6], [4]] :: ·)) checked612)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 5, 7], [3], [6], [4]] :: ·)) checked613)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 5], [7], [3, 6], [4]] :: ·)) checked614)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 5], [7], [3, 6], [4]] :: ·)) checked615)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2], [5, 7], [3, 6], [4]] :: ·)) checked616)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [5, 7], [3, 6], [4]] :: ·)) checked617)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 5, 7], [3, 6], [4]] :: ·)) checked618)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 5, 7], [3, 6], [4]] :: ·)) checked619)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out625 : List Schedule := [] ++ (out622.map ([[1], [0, 5], [2, 7], [3], [6], [4]] :: ·) ++
  out623.map ([[1], [0, 5], [2], [7], [3, 6], [4]] :: ·) ++
  out624.map ([[1], [0], [5], [2, 7], [3, 6], [4]] :: ·) ++ [])

theorem checked625 : fastSearch 1 11 [1, 0, 5, 2, 7, 3, 6, 4] = out625 :=
  (fastSearch_step 1 10 [1, 0, 5, 2, 7, 3, 6, 4]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 5, 2, 7, 3, 6, 4] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 10 (afterEvent e)).map (e :: ·)) next625).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 5], [2, 7], [3], [6], [4]] :: ·)) checked622)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 5], [2], [7], [3, 6], [4]] :: ·)) checked623)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [5], [2, 7], [3, 6], [4]] :: ·)) checked624)
      (rfl : ([] : List Schedule) = []))))))

def out628 : List Schedule := [] ++ (out595.map ([[0, 1, 2], [5], [3], [7], [4], [6]] :: ·) ++
  out606.map ([[0], [1], [2, 5], [3, 7], [4], [6]] :: ·) ++
  out607.map ([[0, 1, 2, 5], [3, 7], [4], [6]] :: ·) ++
  out608.map ([[0], [1], [2, 5], [3], [7], [4, 6]] :: ·) ++
  out609.map ([[0, 1, 2, 5], [3], [7], [4, 6]] :: ·) ++
  out620.map ([[0], [1], [2], [5], [3, 7], [4, 6]] :: ·) ++
  out621.map ([[0, 1, 2], [5], [3, 7], [4, 6]] :: ·) ++
  out625.map ([[0, 1], [2, 5], [3, 7], [4, 6]] :: ·) ++
  out626.map ([[0], [1, 2, 5], [3, 7], [4, 6]] :: ·) ++
  out627.map ([[0, 1, 2, 5], [3, 7], [4, 6]] :: ·) ++ [])

theorem checked628 : fastSearch 1 12 [0, 1, 2, 5, 3, 7, 4, 6] = out628 :=
  (fastSearch_step 1 11 [0, 1, 2, 5, 3, 7, 4, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 2, 5, 3, 7, 4, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 11 (afterEvent e)).map (e :: ·)) next628).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [5], [3], [7], [4], [6]] :: ·)) checked595)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 5], [3, 7], [4], [6]] :: ·)) checked606)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 5], [3, 7], [4], [6]] :: ·)) checked607)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 5], [3], [7], [4, 6]] :: ·)) checked608)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 5], [3], [7], [4, 6]] :: ·)) checked609)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2], [5], [3, 7], [4, 6]] :: ·)) checked620)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [5], [3, 7], [4, 6]] :: ·)) checked621)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2, 5], [3, 7], [4, 6]] :: ·)) checked625)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 5], [3, 7], [4, 6]] :: ·)) checked626)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 5], [3, 7], [4, 6]] :: ·)) checked627)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out632 : List Schedule := [] ++ (out9.map ([[0, 1, 2], [3], [5], [4], [7], [6]] :: ·) ++
  out572.map ([[0], [1], [2, 3, 5], [4], [7], [6]] :: ·) ++
  out575.map ([[0, 1], [2, 3, 5], [4], [7], [6]] :: ·) ++
  out576.map ([[0, 1, 2, 3, 5], [4], [7], [6]] :: ·) ++
  out593.map ([[0], [1], [2, 3], [5], [4, 7], [6]] :: ·) ++
  out594.map ([[0, 1, 2, 3], [5], [4, 7], [6]] :: ·) ++
  out628.map ([[0], [1], [2], [3, 5], [4, 7], [6]] :: ·) ++
  out629.map ([[0, 1, 2], [3, 5], [4, 7], [6]] :: ·) ++
  out630.map ([[0], [1, 2, 3, 5], [4, 7], [6]] :: ·) ++
  out631.map ([[0, 1, 2, 3, 5], [4, 7], [6]] :: ·) ++ [])

theorem checked632 : fastSearch 1 13 [0, 1, 2, 3, 5, 4, 7, 6] = out632 :=
  (fastSearch_step 1 12 [0, 1, 2, 3, 5, 4, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 2, 3, 5, 4, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 12 (afterEvent e)).map (e :: ·)) next632).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [3], [5], [4], [7], [6]] :: ·)) checked9)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 3, 5], [4], [7], [6]] :: ·)) checked572)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2, 3, 5], [4], [7], [6]] :: ·)) checked575)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3, 5], [4], [7], [6]] :: ·)) checked576)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 3], [5], [4, 7], [6]] :: ·)) checked593)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3], [5], [4, 7], [6]] :: ·)) checked594)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2], [3, 5], [4, 7], [6]] :: ·)) checked628)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [3, 5], [4, 7], [6]] :: ·)) checked629)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 3, 5], [4, 7], [6]] :: ·)) checked630)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3, 5], [4, 7], [6]] :: ·)) checked631)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out647 : List Schedule := [] ++ (out635.map ([[1], [3, 5], [0, 2], [7], [4], [6]] :: ·) ++
  out636.map ([[1], [3, 5], [0], [2, 7], [4], [6]] :: ·) ++
  out637.map ([[1], [3], [5], [0, 2, 7], [4], [6]] :: ·) ++
  out638.map ([[1, 3], [5], [0, 2, 7], [4], [6]] :: ·) ++
  out639.map ([[1, 3, 5], [0, 2, 7], [4], [6]] :: ·) ++
  out640.map ([[1], [3, 5], [0], [2], [7], [4, 6]] :: ·) ++
  out641.map ([[1], [3], [5], [0, 2], [7], [4, 6]] :: ·) ++
  out642.map ([[1, 3, 5], [0, 2], [7], [4, 6]] :: ·) ++
  out643.map ([[1], [3], [5], [0], [2, 7], [4, 6]] :: ·) ++
  out644.map ([[1, 3, 5], [0], [2, 7], [4, 6]] :: ·) ++
  out645.map ([[1], [3, 5], [0, 2, 7], [4, 6]] :: ·) ++
  out646.map ([[1, 3, 5], [0, 2, 7], [4, 6]] :: ·) ++ [])

theorem checked647 : fastSearch 1 11 [1, 3, 5, 0, 2, 7, 4, 6] = out647 :=
  (fastSearch_step 1 10 [1, 3, 5, 0, 2, 7, 4, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 3, 5, 0, 2, 7, 4, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 10 (afterEvent e)).map (e :: ·)) next647).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3, 5], [0, 2], [7], [4], [6]] :: ·)) checked635)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3, 5], [0], [2, 7], [4], [6]] :: ·)) checked636)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [5], [0, 2, 7], [4], [6]] :: ·)) checked637)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [5], [0, 2, 7], [4], [6]] :: ·)) checked638)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3, 5], [0, 2, 7], [4], [6]] :: ·)) checked639)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3, 5], [0], [2], [7], [4, 6]] :: ·)) checked640)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [5], [0, 2], [7], [4, 6]] :: ·)) checked641)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3, 5], [0, 2], [7], [4, 6]] :: ·)) checked642)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [5], [0], [2, 7], [4, 6]] :: ·)) checked643)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3, 5], [0], [2, 7], [4, 6]] :: ·)) checked644)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3, 5], [0, 2, 7], [4, 6]] :: ·)) checked645)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3, 5], [0, 2, 7], [4, 6]] :: ·)) checked646)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out649 : List Schedule := [] ++ (out634.map ([[1], [3], [0, 5], [2, 4], [7], [6]] :: ·) ++
  out647.map ([[1], [3], [0, 5], [2], [4, 7], [6]] :: ·) ++
  out648.map ([[1], [3], [0], [5], [2, 4, 7], [6]] :: ·) ++
  out118.map ([[1, 3], [0], [5], [2, 4, 7], [6]] :: ·) ++ [])

theorem checked649 : fastSearch 1 12 [1, 3, 0, 5, 2, 4, 7, 6] = out649 :=
  (fastSearch_step 1 11 [1, 3, 0, 5, 2, 4, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 3, 0, 5, 2, 4, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 11 (afterEvent e)).map (e :: ·)) next649).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0, 5], [2, 4], [7], [6]] :: ·)) checked634)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0, 5], [2], [4, 7], [6]] :: ·)) checked647)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0], [5], [2, 4, 7], [6]] :: ·)) checked648)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0], [5], [2, 4, 7], [6]] :: ·)) checked118)
      (rfl : ([] : List Schedule) = [])))))))

def out658 : List Schedule := [] ++ (out650.map ([[1], [3], [0, 2, 5], [7], [4], [6]] :: ·) ++
  out651.map ([[1, 3], [0, 2, 5], [7], [4], [6]] :: ·) ++
  out652.map ([[1], [3], [0, 2], [5, 7], [4], [6]] :: ·) ++
  out653.map ([[1], [3], [0], [2, 5, 7], [4], [6]] :: ·) ++
  out587.map ([[1, 3], [0], [2, 5, 7], [4], [6]] :: ·) ++
  out654.map ([[1, 3], [0, 2, 5, 7], [4], [6]] :: ·) ++
  out655.map ([[1], [3], [0, 2], [5], [7], [4, 6]] :: ·) ++
  out124.map ([[1], [3], [0], [2, 5], [7], [4, 6]] :: ·) ++
  out125.map ([[1], [3], [0], [2], [5, 7], [4, 6]] :: ·) ++
  out656.map ([[1, 3], [0, 2], [5, 7], [4, 6]] :: ·) ++
  out657.map ([[1, 3], [0, 2, 5, 7], [4, 6]] :: ·) ++ [])

theorem checked658 : fastSearch 1 12 [1, 3, 0, 2, 5, 7, 4, 6] = out658 :=
  (fastSearch_step 1 11 [1, 3, 0, 2, 5, 7, 4, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 3, 0, 2, 5, 7, 4, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 11 (afterEvent e)).map (e :: ·)) next658).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0, 2, 5], [7], [4], [6]] :: ·)) checked650)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0, 2, 5], [7], [4], [6]] :: ·)) checked651)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0, 2], [5, 7], [4], [6]] :: ·)) checked652)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0], [2, 5, 7], [4], [6]] :: ·)) checked653)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0], [2, 5, 7], [4], [6]] :: ·)) checked587)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0, 2, 5, 7], [4], [6]] :: ·)) checked654)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0, 2], [5], [7], [4, 6]] :: ·)) checked655)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0], [2, 5], [7], [4, 6]] :: ·)) checked124)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0], [2], [5, 7], [4, 6]] :: ·)) checked125)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0, 2], [5, 7], [4, 6]] :: ·)) checked656)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0, 2, 5, 7], [4, 6]] :: ·)) checked657)
      (rfl : ([] : List Schedule) = []))))))))))))))

def out666 : List Schedule := [] ++ (out660.map ([[1], [3], [0, 5, 7], [2], [4], [6]] :: ·) ++
  out661.map ([[1, 3], [0, 5, 7], [2], [4], [6]] :: ·) ++
  out467.map ([[1], [3], [0, 5], [7], [2, 4], [6]] :: ·) ++
  out580.map ([[1], [3], [0], [5, 7], [2, 4], [6]] :: ·) ++
  out643.map ([[1], [3], [0, 5], [7], [2], [4, 6]] :: ·) ++
  out499.map ([[1], [3], [0], [5, 7], [2], [4, 6]] :: ·) ++
  out662.map ([[1], [3], [0], [5], [7], [2, 4, 6]] :: ·) ++
  out663.map ([[1, 3], [0], [5], [7], [2, 4, 6]] :: ·) ++
  out664.map ([[1], [3], [0, 5, 7], [2, 4, 6]] :: ·) ++
  out665.map ([[1, 3], [0, 5, 7], [2, 4, 6]] :: ·) ++ [])

theorem checked666 : fastSearch 1 11 [1, 3, 0, 5, 7, 2, 4, 6] = out666 :=
  (fastSearch_step 1 10 [1, 3, 0, 5, 7, 2, 4, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 3, 0, 5, 7, 2, 4, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 10 (afterEvent e)).map (e :: ·)) next666).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0, 5, 7], [2], [4], [6]] :: ·)) checked660)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0, 5, 7], [2], [4], [6]] :: ·)) checked661)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0, 5], [7], [2, 4], [6]] :: ·)) checked467)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0], [5, 7], [2, 4], [6]] :: ·)) checked580)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0, 5], [7], [2], [4, 6]] :: ·)) checked643)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0], [5, 7], [2], [4, 6]] :: ·)) checked499)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0], [5], [7], [2, 4, 6]] :: ·)) checked662)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0], [5], [7], [2, 4, 6]] :: ·)) checked663)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0, 5, 7], [2, 4, 6]] :: ·)) checked664)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0, 5, 7], [2, 4, 6]] :: ·)) checked665)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out674 : List Schedule := [] ++ (out667.map ([[1], [0, 5], [3, 7], [2], [4], [6]] :: ·) ++
  out668.map ([[1], [0, 5], [3], [7], [2, 4], [6]] :: ·) ++
  out669.map ([[1], [0], [5], [3, 7], [2, 4], [6]] :: ·) ++
  out670.map ([[1], [0, 5], [3], [7], [2], [4, 6]] :: ·) ++
  out671.map ([[1], [0], [5], [3, 7], [2], [4, 6]] :: ·) ++
  out672.map ([[1], [0], [5], [3], [7], [2, 4, 6]] :: ·) ++
  out673.map ([[1], [0, 5], [3, 7], [2, 4, 6]] :: ·) ++ [])

theorem checked674 : fastSearch 1 11 [1, 0, 5, 3, 7, 2, 4, 6] = out674 :=
  (fastSearch_step 1 10 [1, 0, 5, 3, 7, 2, 4, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 5, 3, 7, 2, 4, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 10 (afterEvent e)).map (e :: ·)) next674).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 5], [3, 7], [2], [4], [6]] :: ·)) checked667)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 5], [3], [7], [2, 4], [6]] :: ·)) checked668)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [5], [3, 7], [2, 4], [6]] :: ·)) checked669)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 5], [3], [7], [2], [4, 6]] :: ·)) checked670)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [5], [3, 7], [2], [4, 6]] :: ·)) checked671)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [5], [3], [7], [2, 4, 6]] :: ·)) checked672)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 5], [3, 7], [2, 4, 6]] :: ·)) checked673)
      (rfl : ([] : List Schedule) = []))))))))))

def out681 : List Schedule := [] ++ (out676.map ([[1], [0, 3, 5], [7], [2], [6], [4]] :: ·) ++
  out499.map ([[1], [0, 3], [5, 7], [2], [6], [4]] :: ·) ++
  out677.map ([[1], [0], [3, 5, 7], [2], [6], [4]] :: ·) ++
  out678.map ([[1], [0, 3], [5], [7], [2, 6], [4]] :: ·) ++
  out679.map ([[1], [0], [3, 5], [7], [2, 6], [4]] :: ·) ++
  out680.map ([[1], [0], [3], [5, 7], [2, 6], [4]] :: ·) ++ [])

theorem checked681 : fastSearch 1 11 [1, 0, 3, 5, 7, 2, 6, 4] = out681 :=
  (fastSearch_step 1 10 [1, 0, 3, 5, 7, 2, 6, 4]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 3, 5, 7, 2, 6, 4] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 10 (afterEvent e)).map (e :: ·)) next681).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3, 5], [7], [2], [6], [4]] :: ·)) checked676)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3], [5, 7], [2], [6], [4]] :: ·)) checked499)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [3, 5, 7], [2], [6], [4]] :: ·)) checked677)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3], [5], [7], [2, 6], [4]] :: ·)) checked678)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [3, 5], [7], [2, 6], [4]] :: ·)) checked679)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [3], [5, 7], [2, 6], [4]] :: ·)) checked680)
      (rfl : ([] : List Schedule) = [])))))))))

def out683 : List Schedule := [] ++ (out659.map ([[1], [0, 3, 5], [2], [7], [4], [6]] :: ·) ++
  out666.map ([[1], [0, 3], [5], [2, 7], [4], [6]] :: ·) ++
  out674.map ([[1], [0], [3, 5], [2, 7], [4], [6]] :: ·) ++
  out124.map ([[1], [0, 3], [5], [2], [7], [4, 6]] :: ·) ++
  out675.map ([[1], [0], [3, 5], [2], [7], [4, 6]] :: ·) ++
  out681.map ([[1], [0], [3], [5], [2, 7], [4, 6]] :: ·) ++
  out682.map ([[1], [0, 3, 5], [2, 7], [4, 6]] :: ·) ++ [])

theorem checked683 : fastSearch 1 12 [1, 0, 3, 5, 2, 7, 4, 6] = out683 :=
  (fastSearch_step 1 11 [1, 0, 3, 5, 2, 7, 4, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 3, 5, 2, 7, 4, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 11 (afterEvent e)).map (e :: ·)) next683).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3, 5], [2], [7], [4], [6]] :: ·)) checked659)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3], [5], [2, 7], [4], [6]] :: ·)) checked666)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [3, 5], [2, 7], [4], [6]] :: ·)) checked674)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3], [5], [2], [7], [4, 6]] :: ·)) checked124)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [3, 5], [2], [7], [4, 6]] :: ·)) checked675)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [3], [5], [2, 7], [4, 6]] :: ·)) checked681)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3, 5], [2, 7], [4, 6]] :: ·)) checked682)
      (rfl : ([] : List Schedule) = []))))))))))

def out684 : List Schedule := [] ++ (out649.map ([[1], [0, 3], [2, 5], [4], [7], [6]] :: ·) ++
  out658.map ([[1], [0, 3], [2], [5], [4, 7], [6]] :: ·) ++
  out683.map ([[1], [0], [3], [2, 5], [4, 7], [6]] :: ·) ++ [])

theorem checked684 : fastSearch 1 13 [1, 0, 3, 2, 5, 4, 7, 6] = out684 :=
  (fastSearch_step 1 12 [1, 0, 3, 2, 5, 4, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 3, 2, 5, 4, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 12 (afterEvent e)).map (e :: ·)) next684).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3], [2, 5], [4], [7], [6]] :: ·)) checked649)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3], [2], [5], [4, 7], [6]] :: ·)) checked658)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [3], [2, 5], [4, 7], [6]] :: ·)) checked683)
      (rfl : ([] : List Schedule) = []))))))

def out698 : List Schedule := [] ++ (out695.map ([[1], [0, 2, 7], [4], [3], [6], [5]] :: ·) ++
  out696.map ([[1], [0, 2], [7], [4], [3, 6], [5]] :: ·) ++
  out697.map ([[1], [0], [2, 7], [4], [3, 6], [5]] :: ·) ++ [])

theorem checked698 : fastSearch 1 12 [1, 0, 2, 7, 4, 3, 6, 5] = out698 :=
  (fastSearch_step 1 11 [1, 0, 2, 7, 4, 3, 6, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 2, 7, 4, 3, 6, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 11 (afterEvent e)).map (e :: ·)) next698).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2, 7], [4], [3], [6], [5]] :: ·)) checked695)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2], [7], [4], [3, 6], [5]] :: ·)) checked696)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [2, 7], [4], [3, 6], [5]] :: ·)) checked697)
      (rfl : ([] : List Schedule) = []))))))

def out704 : List Schedule := [] ++ (out10.map ([[0, 1, 2], [3], [4], [7], [6], [5]] :: ·) ++
  out25.map ([[0], [1], [2, 3, 4], [7], [6], [5]] :: ·) ++
  out26.map ([[0, 1], [2, 3, 4], [7], [6], [5]] :: ·) ++
  out691.map ([[0, 1, 2, 3, 4], [7], [6], [5]] :: ·) ++
  out692.map ([[0], [1], [2, 3], [4, 7], [6], [5]] :: ·) ++
  out693.map ([[0, 1, 2, 3], [4, 7], [6], [5]] :: ·) ++
  out694.map ([[0], [1], [2], [3, 4, 7], [6], [5]] :: ·) ++
  out698.map ([[0, 1], [2], [3, 4, 7], [6], [5]] :: ·) ++
  out699.map ([[0], [1, 2], [3, 4, 7], [6], [5]] :: ·) ++
  out700.map ([[0, 1, 2], [3, 4, 7], [6], [5]] :: ·) ++
  out701.map ([[0, 1], [2, 3, 4, 7], [6], [5]] :: ·) ++
  out702.map ([[0], [1, 2, 3, 4, 7], [6], [5]] :: ·) ++
  out703.map ([[0, 1, 2, 3, 4, 7], [6], [5]] :: ·) ++ [])

theorem checked704 : fastSearch 1 13 [0, 1, 2, 3, 4, 7, 6, 5] = out704 :=
  (fastSearch_step 1 12 [0, 1, 2, 3, 4, 7, 6, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 2, 3, 4, 7, 6, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 12 (afterEvent e)).map (e :: ·)) next704).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [3], [4], [7], [6], [5]] :: ·)) checked10)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 3, 4], [7], [6], [5]] :: ·)) checked25)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2, 3, 4], [7], [6], [5]] :: ·)) checked26)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3, 4], [7], [6], [5]] :: ·)) checked691)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 3], [4, 7], [6], [5]] :: ·)) checked692)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3], [4, 7], [6], [5]] :: ·)) checked693)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2], [3, 4, 7], [6], [5]] :: ·)) checked694)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2], [3, 4, 7], [6], [5]] :: ·)) checked698)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2], [3, 4, 7], [6], [5]] :: ·)) checked699)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [3, 4, 7], [6], [5]] :: ·)) checked700)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2, 3, 4, 7], [6], [5]] :: ·)) checked701)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 3, 4, 7], [6], [5]] :: ·)) checked702)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3, 4, 7], [6], [5]] :: ·)) checked703)
      (rfl : ([] : List Schedule) = []))))))))))))))))

def out709 : List Schedule := [] ++ (out706.map ([[1], [2, 4], [0, 7], [3], [6], [5]] :: ·) ++
  out361.map ([[1], [2, 4], [0], [7], [3, 6], [5]] :: ·) ++
  out707.map ([[1], [2], [4], [0, 7], [3, 6], [5]] :: ·) ++
  out708.map ([[1, 2, 4], [0, 7], [3, 6], [5]] :: ·) ++ [])

theorem checked709 : fastSearch 1 11 [1, 2, 4, 0, 7, 3, 6, 5] = out709 :=
  (fastSearch_step 1 10 [1, 2, 4, 0, 7, 3, 6, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 2, 4, 0, 7, 3, 6, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 10 (afterEvent e)).map (e :: ·)) next709).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2, 4], [0, 7], [3], [6], [5]] :: ·)) checked706)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2, 4], [0], [7], [3, 6], [5]] :: ·)) checked361)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [4], [0, 7], [3, 6], [5]] :: ·)) checked707)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2, 4], [0, 7], [3, 6], [5]] :: ·)) checked708)
      (rfl : ([] : List Schedule) = [])))))))

def out710 : List Schedule := [] ++ (out709.map ([[1], [2], [0, 4], [3, 7], [6], [5]] :: ·) ++ [])

theorem checked710 : fastSearch 1 12 [1, 2, 0, 4, 3, 7, 6, 5] = out710 :=
  (fastSearch_step 1 11 [1, 2, 0, 4, 3, 7, 6, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 2, 0, 4, 3, 7, 6, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 11 (afterEvent e)).map (e :: ·)) next710).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [0, 4], [3, 7], [6], [5]] :: ·)) checked709)
      (rfl : ([] : List Schedule) = []))))

def out715 : List Schedule := [] ++ (out711.map ([[1], [2], [0, 3, 7], [4], [6], [5]] :: ·) ++
  out712.map ([[1, 2], [0, 3, 7], [4], [6], [5]] :: ·) ++
  out713.map ([[1], [2], [0, 3], [7], [4, 6], [5]] :: ·) ++
  out714.map ([[1], [2], [0], [3, 7], [4, 6], [5]] :: ·) ++ [])

theorem checked715 : fastSearch 1 12 [1, 2, 0, 3, 7, 4, 6, 5] = out715 :=
  (fastSearch_step 1 11 [1, 2, 0, 3, 7, 4, 6, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 2, 0, 3, 7, 4, 6, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 11 (afterEvent e)).map (e :: ·)) next715).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [0, 3, 7], [4], [6], [5]] :: ·)) checked711)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [0, 3, 7], [4], [6], [5]] :: ·)) checked712)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [0, 3], [7], [4, 6], [5]] :: ·)) checked713)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [0], [3, 7], [4, 6], [5]] :: ·)) checked714)
      (rfl : ([] : List Schedule) = [])))))))

def out720 : List Schedule := [] ++ (out716.map ([[1], [3], [0, 7], [2, 4], [6], [5]] :: ·) ++
  out717.map ([[1], [3], [0, 7], [2], [4, 6], [5]] :: ·) ++
  out718.map ([[1], [3], [0], [7], [2, 4, 6], [5]] :: ·) ++
  out719.map ([[1, 3], [0], [7], [2, 4, 6], [5]] :: ·) ++ [])

theorem checked720 : fastSearch 1 11 [1, 3, 0, 7, 2, 4, 6, 5] = out720 :=
  (fastSearch_step 1 10 [1, 3, 0, 7, 2, 4, 6, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 3, 0, 7, 2, 4, 6, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 10 (afterEvent e)).map (e :: ·)) next720).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0, 7], [2, 4], [6], [5]] :: ·)) checked716)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0, 7], [2], [4, 6], [5]] :: ·)) checked717)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0], [7], [2, 4, 6], [5]] :: ·)) checked718)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0], [7], [2, 4, 6], [5]] :: ·)) checked719)
      (rfl : ([] : List Schedule) = [])))))))

end MarkedDeterminantCoverage1
