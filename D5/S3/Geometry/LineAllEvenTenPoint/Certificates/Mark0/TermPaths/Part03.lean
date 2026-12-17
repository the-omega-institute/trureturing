/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/TermPaths/Part03
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/TermPaths/Part03.checked486
   digest: Combine exact sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.TermPaths.Part02

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

def out486 : List Schedule := [] ++ (out459.map ([[0], [3, 5], [1, 2], [6], [4], [7]] :: ·) ++
  out460.map ([[0], [3, 5], [1], [2, 6], [4], [7]] :: ·) ++
  out461.map ([[0], [3], [5], [1, 2, 6], [4], [7]] :: ·) ++
  out462.map ([[0, 3], [5], [1, 2, 6], [4], [7]] :: ·) ++
  out463.map ([[0, 3, 5], [1, 2, 6], [4], [7]] :: ·) ++
  out464.map ([[0], [3, 5], [1], [2], [6], [4, 7]] :: ·) ++
  out287.map ([[0], [3], [5], [1, 2], [6], [4, 7]] :: ·) ++
  out465.map ([[0, 3, 5], [1, 2], [6], [4, 7]] :: ·) ++
  out482.map ([[0], [3], [5], [1], [2, 6], [4, 7]] :: ·) ++
  out483.map ([[0, 3, 5], [1], [2, 6], [4, 7]] :: ·) ++
  out484.map ([[0], [3, 5], [1, 2, 6], [4, 7]] :: ·) ++
  out485.map ([[0, 3, 5], [1, 2, 6], [4, 7]] :: ·) ++ [])

theorem checked486 : fastSearch 0 11 [0, 3, 5, 1, 2, 6, 4, 7] = out486 :=
  (fastSearch_step 0 10 [0, 3, 5, 1, 2, 6, 4, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 3, 5, 1, 2, 6, 4, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next486).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 5], [1, 2], [6], [4], [7]] :: ·)) checked459)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 5], [1], [2, 6], [4], [7]] :: ·)) checked460)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [5], [1, 2, 6], [4], [7]] :: ·)) checked461)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [5], [1, 2, 6], [4], [7]] :: ·)) checked462)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 5], [1, 2, 6], [4], [7]] :: ·)) checked463)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 5], [1], [2], [6], [4, 7]] :: ·)) checked464)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [5], [1, 2], [6], [4, 7]] :: ·)) checked287)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 5], [1, 2], [6], [4, 7]] :: ·)) checked465)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [5], [1], [2, 6], [4, 7]] :: ·)) checked482)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 5], [1], [2, 6], [4, 7]] :: ·)) checked483)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 5], [1, 2, 6], [4, 7]] :: ·)) checked484)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 5], [1, 2, 6], [4, 7]] :: ·)) checked485)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out500 : List Schedule := [] ++ (out489.map ([[0], [3, 5], [1, 2], [4], [7], [6]] :: ·) ++
  out450.map ([[0], [3, 5], [1], [2, 4], [7], [6]] :: ·) ++
  out490.map ([[0], [3], [5], [1, 2, 4], [7], [6]] :: ·) ++
  out491.map ([[0, 3], [5], [1, 2, 4], [7], [6]] :: ·) ++
  out492.map ([[0, 3, 5], [1, 2, 4], [7], [6]] :: ·) ++
  out493.map ([[0], [3, 5], [1], [2], [4, 7], [6]] :: ·) ++
  out395.map ([[0], [3], [5], [1, 2], [4, 7], [6]] :: ·) ++
  out494.map ([[0, 3, 5], [1, 2], [4, 7], [6]] :: ·) ++
  out495.map ([[0], [3], [5], [1], [2, 4, 7], [6]] :: ·) ++
  out496.map ([[0, 3], [5], [1], [2, 4, 7], [6]] :: ·) ++
  out497.map ([[0, 3, 5], [1], [2, 4, 7], [6]] :: ·) ++
  out498.map ([[0, 3], [5], [1, 2, 4, 7], [6]] :: ·) ++
  out499.map ([[0, 3, 5], [1, 2, 4, 7], [6]] :: ·) ++ [])

theorem checked500 : fastSearch 0 11 [0, 3, 5, 1, 2, 4, 7, 6] = out500 :=
  (fastSearch_step 0 10 [0, 3, 5, 1, 2, 4, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 3, 5, 1, 2, 4, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next500).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 5], [1, 2], [4], [7], [6]] :: ·)) checked489)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 5], [1], [2, 4], [7], [6]] :: ·)) checked450)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [5], [1, 2, 4], [7], [6]] :: ·)) checked490)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [5], [1, 2, 4], [7], [6]] :: ·)) checked491)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 5], [1, 2, 4], [7], [6]] :: ·)) checked492)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 5], [1], [2], [4, 7], [6]] :: ·)) checked493)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [5], [1, 2], [4, 7], [6]] :: ·)) checked395)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 5], [1, 2], [4, 7], [6]] :: ·)) checked494)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [5], [1], [2, 4, 7], [6]] :: ·)) checked495)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [5], [1], [2, 4, 7], [6]] :: ·)) checked496)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 5], [1], [2, 4, 7], [6]] :: ·)) checked497)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [5], [1, 2, 4, 7], [6]] :: ·)) checked498)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 5], [1, 2, 4, 7], [6]] :: ·)) checked499)
      (rfl : ([] : List Schedule) = []))))))))))))))))

def out513 : List Schedule := [] ++ (out501.map ([[0], [3, 5], [1, 4], [7], [2], [6]] :: ·) ++
  out502.map ([[0], [3, 5], [1], [4, 7], [2], [6]] :: ·) ++
  out503.map ([[0], [3], [5], [1, 4, 7], [2], [6]] :: ·) ++
  out504.map ([[0, 3], [5], [1, 4, 7], [2], [6]] :: ·) ++
  out505.map ([[0, 3, 5], [1, 4, 7], [2], [6]] :: ·) ++
  out506.map ([[0], [3, 5], [1], [4], [7], [2, 6]] :: ·) ++
  out507.map ([[0], [3], [5], [1, 4], [7], [2, 6]] :: ·) ++
  out508.map ([[0, 3, 5], [1, 4], [7], [2, 6]] :: ·) ++
  out509.map ([[0], [3], [5], [1], [4, 7], [2, 6]] :: ·) ++
  out510.map ([[0, 3, 5], [1], [4, 7], [2, 6]] :: ·) ++
  out511.map ([[0], [3, 5], [1, 4, 7], [2, 6]] :: ·) ++
  out512.map ([[0, 3, 5], [1, 4, 7], [2, 6]] :: ·) ++ [])

theorem checked513 : fastSearch 0 10 [0, 3, 5, 1, 4, 7, 2, 6] = out513 :=
  (fastSearch_step 0 9 [0, 3, 5, 1, 4, 7, 2, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 3, 5, 1, 4, 7, 2, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 9 (afterEvent e)).map (e :: ·)) next513).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 5], [1, 4], [7], [2], [6]] :: ·)) checked501)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 5], [1], [4, 7], [2], [6]] :: ·)) checked502)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [5], [1, 4, 7], [2], [6]] :: ·)) checked503)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [5], [1, 4, 7], [2], [6]] :: ·)) checked504)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 5], [1, 4, 7], [2], [6]] :: ·)) checked505)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 5], [1], [4], [7], [2, 6]] :: ·)) checked506)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [5], [1, 4], [7], [2, 6]] :: ·)) checked507)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 5], [1, 4], [7], [2, 6]] :: ·)) checked508)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [5], [1], [4, 7], [2, 6]] :: ·)) checked509)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 5], [1], [4, 7], [2, 6]] :: ·)) checked510)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 5], [1, 4, 7], [2, 6]] :: ·)) checked511)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 5], [1, 4, 7], [2, 6]] :: ·)) checked512)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out514 : List Schedule := [] ++ (out513.map ([[0], [3], [1, 5], [4], [2, 7], [6]] :: ·) ++ [])

theorem checked514 : fastSearch 0 11 [0, 3, 1, 5, 4, 2, 7, 6] = out514 :=
  (fastSearch_step 0 10 [0, 3, 1, 5, 4, 2, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 3, 1, 5, 4, 2, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next514).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1, 5], [4], [2, 7], [6]] :: ·)) checked513)
      (rfl : ([] : List Schedule) = []))))

def out520 : List Schedule := [] ++ (out458.map ([[0], [3], [1, 5], [2, 4], [6], [7]] :: ·) ++
  out486.map ([[0], [3], [1, 5], [2], [4, 6], [7]] :: ·) ++
  out487.map ([[0], [3], [1], [5], [2, 4, 6], [7]] :: ·) ++
  out488.map ([[0, 3], [1], [5], [2, 4, 6], [7]] :: ·) ++
  out500.map ([[0], [3], [1, 5], [2], [4], [6, 7]] :: ·) ++
  out514.map ([[0], [3], [1], [5], [2, 4], [6, 7]] :: ·) ++
  out515.map ([[0, 3], [1, 5], [2, 4], [6, 7]] :: ·) ++
  out516.map ([[0], [3], [1], [5], [2], [4, 6, 7]] :: ·) ++
  out517.map ([[0, 3], [1], [5], [2], [4, 6, 7]] :: ·) ++
  out518.map ([[0, 3], [1], [5], [2, 4, 6, 7]] :: ·) ++
  out519.map ([[0, 3], [1, 5], [2, 4, 6, 7]] :: ·) ++ [])

theorem checked520 : fastSearch 0 12 [0, 3, 1, 5, 2, 4, 6, 7] = out520 :=
  (fastSearch_step 0 11 [0, 3, 1, 5, 2, 4, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 3, 1, 5, 2, 4, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 11 (afterEvent e)).map (e :: ·)) next520).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1, 5], [2, 4], [6], [7]] :: ·)) checked458)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1, 5], [2], [4, 6], [7]] :: ·)) checked486)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1], [5], [2, 4, 6], [7]] :: ·)) checked487)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1], [5], [2, 4, 6], [7]] :: ·)) checked488)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1, 5], [2], [4], [6, 7]] :: ·)) checked500)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1], [5], [2, 4], [6, 7]] :: ·)) checked514)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1, 5], [2, 4], [6, 7]] :: ·)) checked515)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1], [5], [2], [4, 6, 7]] :: ·)) checked516)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1], [5], [2], [4, 6, 7]] :: ·)) checked517)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1], [5], [2, 4, 6, 7]] :: ·)) checked518)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1, 5], [2, 4, 6, 7]] :: ·)) checked519)
      (rfl : ([] : List Schedule) = []))))))))))))))

def out529 : List Schedule := [] ++ (out482.map ([[0], [3], [1, 5], [2, 6], [7], [4]] :: ·) ++
  out526.map ([[0], [3], [1, 5], [2], [6, 7], [4]] :: ·) ++
  out527.map ([[0], [3], [1], [5], [2, 6, 7], [4]] :: ·) ++
  out528.map ([[0, 3], [1], [5], [2, 6, 7], [4]] :: ·) ++ [])

theorem checked529 : fastSearch 0 11 [0, 3, 1, 5, 2, 6, 7, 4] = out529 :=
  (fastSearch_step 0 10 [0, 3, 1, 5, 2, 6, 7, 4]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 3, 1, 5, 2, 6, 7, 4] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next529).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1, 5], [2, 6], [7], [4]] :: ·)) checked482)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1, 5], [2], [6, 7], [4]] :: ·)) checked526)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1], [5], [2, 6, 7], [4]] :: ·)) checked527)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1], [5], [2, 6, 7], [4]] :: ·)) checked528)
      (rfl : ([] : List Schedule) = [])))))))

def out533 : List Schedule := [] ++ (out521.map ([[0], [3], [1, 2, 5], [6], [4], [7]] :: ·) ++
  out522.map ([[0, 3], [1, 2, 5], [6], [4], [7]] :: ·) ++
  out291.map ([[0], [3], [1, 2], [5, 6], [4], [7]] :: ·) ++
  out523.map ([[0], [3], [1], [2, 5, 6], [4], [7]] :: ·) ++
  out524.map ([[0, 3], [1], [2, 5, 6], [4], [7]] :: ·) ++
  out525.map ([[0, 3], [1, 2, 5, 6], [4], [7]] :: ·) ++
  out307.map ([[0], [3], [1, 2], [5], [6], [4, 7]] :: ·) ++
  out529.map ([[0], [3], [1], [2, 5], [6], [4, 7]] :: ·) ++
  out530.map ([[0], [3], [1], [2], [5, 6], [4, 7]] :: ·) ++
  out531.map ([[0, 3], [1, 2], [5, 6], [4, 7]] :: ·) ++
  out532.map ([[0, 3], [1, 2, 5, 6], [4, 7]] :: ·) ++ [])

theorem checked533 : fastSearch 0 12 [0, 3, 1, 2, 5, 6, 4, 7] = out533 :=
  (fastSearch_step 0 11 [0, 3, 1, 2, 5, 6, 4, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 3, 1, 2, 5, 6, 4, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 11 (afterEvent e)).map (e :: ·)) next533).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1, 2, 5], [6], [4], [7]] :: ·)) checked521)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1, 2, 5], [6], [4], [7]] :: ·)) checked522)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1, 2], [5, 6], [4], [7]] :: ·)) checked291)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1], [2, 5, 6], [4], [7]] :: ·)) checked523)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1], [2, 5, 6], [4], [7]] :: ·)) checked524)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1, 2, 5, 6], [4], [7]] :: ·)) checked525)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1, 2], [5], [6], [4, 7]] :: ·)) checked307)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1], [2, 5], [6], [4, 7]] :: ·)) checked529)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1], [2], [5, 6], [4, 7]] :: ·)) checked530)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1, 2], [5, 6], [4, 7]] :: ·)) checked531)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1, 2, 5, 6], [4, 7]] :: ·)) checked532)
      (rfl : ([] : List Schedule) = []))))))))))))))

def out544 : List Schedule := [] ++ (out535.map ([[0], [3], [1, 5, 6], [2], [4], [7]] :: ·) ++
  out536.map ([[0, 3], [1, 5, 6], [2], [4], [7]] :: ·) ++
  out537.map ([[0], [3], [1, 5], [6], [2, 4], [7]] :: ·) ++
  out538.map ([[0], [3], [1], [5, 6], [2, 4], [7]] :: ·) ++
  out482.map ([[0], [3], [1, 5], [6], [2], [4, 7]] :: ·) ++
  out539.map ([[0], [3], [1], [5, 6], [2], [4, 7]] :: ·) ++
  out540.map ([[0], [3], [1], [5], [6], [2, 4, 7]] :: ·) ++
  out541.map ([[0, 3], [1], [5], [6], [2, 4, 7]] :: ·) ++
  out542.map ([[0], [3], [1, 5, 6], [2, 4, 7]] :: ·) ++
  out543.map ([[0, 3], [1, 5, 6], [2, 4, 7]] :: ·) ++ [])

theorem checked544 : fastSearch 0 11 [0, 3, 1, 5, 6, 2, 4, 7] = out544 :=
  (fastSearch_step 0 10 [0, 3, 1, 5, 6, 2, 4, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 3, 1, 5, 6, 2, 4, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next544).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1, 5, 6], [2], [4], [7]] :: ·)) checked535)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1, 5, 6], [2], [4], [7]] :: ·)) checked536)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1, 5], [6], [2, 4], [7]] :: ·)) checked537)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1], [5, 6], [2, 4], [7]] :: ·)) checked538)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1, 5], [6], [2], [4, 7]] :: ·)) checked482)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1], [5, 6], [2], [4, 7]] :: ·)) checked539)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1], [5], [6], [2, 4, 7]] :: ·)) checked540)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1], [5], [6], [2, 4, 7]] :: ·)) checked541)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1, 5, 6], [2, 4, 7]] :: ·)) checked542)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1, 5, 6], [2, 4, 7]] :: ·)) checked543)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out557 : List Schedule := [] ++ (out545.map ([[0], [1, 5], [3, 6], [2], [4], [7]] :: ·) ++
  out546.map ([[0], [1, 5], [3], [6], [2, 4], [7]] :: ·) ++
  out547.map ([[0], [1], [5], [3, 6], [2, 4], [7]] :: ·) ++
  out548.map ([[0, 1, 5], [3, 6], [2, 4], [7]] :: ·) ++
  out549.map ([[0], [1, 5], [3], [6], [2], [4, 7]] :: ·) ++
  out550.map ([[0], [1], [5], [3, 6], [2], [4, 7]] :: ·) ++
  out551.map ([[0, 1, 5], [3, 6], [2], [4, 7]] :: ·) ++
  out552.map ([[0], [1], [5], [3], [6], [2, 4, 7]] :: ·) ++
  out553.map ([[0, 1], [5], [3], [6], [2, 4, 7]] :: ·) ++
  out554.map ([[0, 1, 5], [3], [6], [2, 4, 7]] :: ·) ++
  out555.map ([[0], [1, 5], [3, 6], [2, 4, 7]] :: ·) ++
  out556.map ([[0, 1, 5], [3, 6], [2, 4, 7]] :: ·) ++ [])

theorem checked557 : fastSearch 0 11 [0, 1, 5, 3, 6, 2, 4, 7] = out557 :=
  (fastSearch_step 0 10 [0, 1, 5, 3, 6, 2, 4, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 5, 3, 6, 2, 4, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next557).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 5], [3, 6], [2], [4], [7]] :: ·)) checked545)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 5], [3], [6], [2, 4], [7]] :: ·)) checked546)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [5], [3, 6], [2, 4], [7]] :: ·)) checked547)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 5], [3, 6], [2, 4], [7]] :: ·)) checked548)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 5], [3], [6], [2], [4, 7]] :: ·)) checked549)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [5], [3, 6], [2], [4, 7]] :: ·)) checked550)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 5], [3, 6], [2], [4, 7]] :: ·)) checked551)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [5], [3], [6], [2, 4, 7]] :: ·)) checked552)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [5], [3], [6], [2, 4, 7]] :: ·)) checked553)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 5], [3], [6], [2, 4, 7]] :: ·)) checked554)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 5], [3, 6], [2, 4, 7]] :: ·)) checked555)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 5], [3, 6], [2, 4, 7]] :: ·)) checked556)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out563 : List Schedule := [] ++ (out549.map ([[0], [1, 5], [3], [2, 6], [7], [4]] :: ·) ++
  out559.map ([[0], [1, 5], [3], [2], [6, 7], [4]] :: ·) ++
  out560.map ([[0], [1], [5], [3], [2, 6, 7], [4]] :: ·) ++
  out561.map ([[0, 1], [5], [3], [2, 6, 7], [4]] :: ·) ++
  out562.map ([[0, 1, 5], [3], [2, 6, 7], [4]] :: ·) ++ [])

theorem checked563 : fastSearch 0 11 [0, 1, 5, 3, 2, 6, 7, 4] = out563 :=
  (fastSearch_step 0 10 [0, 1, 5, 3, 2, 6, 7, 4]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 5, 3, 2, 6, 7, 4] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next563).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 5], [3], [2, 6], [7], [4]] :: ·)) checked549)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 5], [3], [2], [6, 7], [4]] :: ·)) checked559)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [5], [3], [2, 6, 7], [4]] :: ·)) checked560)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [5], [3], [2, 6, 7], [4]] :: ·)) checked561)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 5], [3], [2, 6, 7], [4]] :: ·)) checked562)
      (rfl : ([] : List Schedule) = []))))))))

def out575 : List Schedule := [] ++ (out565.map ([[0], [1, 3, 5], [6], [2], [7], [4]] :: ·) ++
  out539.map ([[0], [1, 3], [5, 6], [2], [7], [4]] :: ·) ++
  out566.map ([[0], [1], [3, 5, 6], [2], [7], [4]] :: ·) ++
  out567.map ([[0, 1], [3, 5, 6], [2], [7], [4]] :: ·) ++
  out568.map ([[0, 1, 3, 5, 6], [2], [7], [4]] :: ·) ++
  out569.map ([[0], [1, 3], [5], [6], [2, 7], [4]] :: ·) ++
  out570.map ([[0], [1], [3, 5], [6], [2, 7], [4]] :: ·) ++
  out571.map ([[0, 1, 3, 5], [6], [2, 7], [4]] :: ·) ++
  out572.map ([[0], [1], [3], [5, 6], [2, 7], [4]] :: ·) ++
  out573.map ([[0, 1, 3], [5, 6], [2, 7], [4]] :: ·) ++
  out574.map ([[0, 1, 3, 5, 6], [2, 7], [4]] :: ·) ++ [])

theorem checked575 : fastSearch 0 11 [0, 1, 3, 5, 6, 2, 7, 4] = out575 :=
  (fastSearch_step 0 10 [0, 1, 3, 5, 6, 2, 7, 4]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 3, 5, 6, 2, 7, 4] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next575).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3, 5], [6], [2], [7], [4]] :: ·)) checked565)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3], [5, 6], [2], [7], [4]] :: ·)) checked539)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3, 5, 6], [2], [7], [4]] :: ·)) checked566)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [3, 5, 6], [2], [7], [4]] :: ·)) checked567)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3, 5, 6], [2], [7], [4]] :: ·)) checked568)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3], [5], [6], [2, 7], [4]] :: ·)) checked569)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3, 5], [6], [2, 7], [4]] :: ·)) checked570)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3, 5], [6], [2, 7], [4]] :: ·)) checked571)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3], [5, 6], [2, 7], [4]] :: ·)) checked572)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [5, 6], [2, 7], [4]] :: ·)) checked573)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3, 5, 6], [2, 7], [4]] :: ·)) checked574)
      (rfl : ([] : List Schedule) = []))))))))))))))

def out580 : List Schedule := [] ++ (out534.map ([[0], [1, 3, 5], [2], [6], [4], [7]] :: ·) ++
  out544.map ([[0], [1, 3], [5], [2, 6], [4], [7]] :: ·) ++
  out557.map ([[0], [1], [3, 5], [2, 6], [4], [7]] :: ·) ++
  out558.map ([[0, 1, 3, 5], [2, 6], [4], [7]] :: ·) ++
  out529.map ([[0], [1, 3], [5], [2], [6], [4, 7]] :: ·) ++
  out563.map ([[0], [1], [3, 5], [2], [6], [4, 7]] :: ·) ++
  out564.map ([[0, 1, 3, 5], [2], [6], [4, 7]] :: ·) ++
  out575.map ([[0], [1], [3], [5], [2, 6], [4, 7]] :: ·) ++
  out576.map ([[0, 1, 3], [5], [2, 6], [4, 7]] :: ·) ++
  out577.map ([[0, 1], [3, 5], [2, 6], [4, 7]] :: ·) ++
  out578.map ([[0], [1, 3, 5], [2, 6], [4, 7]] :: ·) ++
  out579.map ([[0, 1, 3, 5], [2, 6], [4, 7]] :: ·) ++ [])

theorem checked580 : fastSearch 0 12 [0, 1, 3, 5, 2, 6, 4, 7] = out580 :=
  (fastSearch_step 0 11 [0, 1, 3, 5, 2, 6, 4, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 3, 5, 2, 6, 4, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 11 (afterEvent e)).map (e :: ·)) next580).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3, 5], [2], [6], [4], [7]] :: ·)) checked534)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3], [5], [2, 6], [4], [7]] :: ·)) checked544)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3, 5], [2, 6], [4], [7]] :: ·)) checked557)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3, 5], [2, 6], [4], [7]] :: ·)) checked558)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3], [5], [2], [6], [4, 7]] :: ·)) checked529)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3, 5], [2], [6], [4, 7]] :: ·)) checked563)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3, 5], [2], [6], [4, 7]] :: ·)) checked564)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3], [5], [2, 6], [4, 7]] :: ·)) checked575)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [5], [2, 6], [4, 7]] :: ·)) checked576)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [3, 5], [2, 6], [4, 7]] :: ·)) checked577)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3, 5], [2, 6], [4, 7]] :: ·)) checked578)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3, 5], [2, 6], [4, 7]] :: ·)) checked579)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out595 : List Schedule := [] ++ (out584.map ([[0], [3, 5], [1, 7], [2], [4], [6]] :: ·) ++
  out502.map ([[0], [3, 5], [1], [7], [2, 4], [6]] :: ·) ++
  out585.map ([[0], [3], [5], [1, 7], [2, 4], [6]] :: ·) ++
  out586.map ([[0, 3, 5], [1, 7], [2, 4], [6]] :: ·) ++
  out587.map ([[0], [3, 5], [1], [7], [2], [4, 6]] :: ·) ++
  out588.map ([[0], [3], [5], [1, 7], [2], [4, 6]] :: ·) ++
  out589.map ([[0, 3, 5], [1, 7], [2], [4, 6]] :: ·) ++
  out590.map ([[0], [3], [5], [1], [7], [2, 4, 6]] :: ·) ++
  out591.map ([[0, 3], [5], [1], [7], [2, 4, 6]] :: ·) ++
  out592.map ([[0, 3, 5], [1], [7], [2, 4, 6]] :: ·) ++
  out593.map ([[0], [3, 5], [1, 7], [2, 4, 6]] :: ·) ++
  out594.map ([[0, 3, 5], [1, 7], [2, 4, 6]] :: ·) ++ [])

theorem checked595 : fastSearch 0 10 [0, 3, 5, 1, 7, 2, 4, 6] = out595 :=
  (fastSearch_step 0 9 [0, 3, 5, 1, 7, 2, 4, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 3, 5, 1, 7, 2, 4, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 9 (afterEvent e)).map (e :: ·)) next595).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 5], [1, 7], [2], [4], [6]] :: ·)) checked584)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 5], [1], [7], [2, 4], [6]] :: ·)) checked502)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [5], [1, 7], [2, 4], [6]] :: ·)) checked585)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 5], [1, 7], [2, 4], [6]] :: ·)) checked586)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 5], [1], [7], [2], [4, 6]] :: ·)) checked587)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [5], [1, 7], [2], [4, 6]] :: ·)) checked588)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 5], [1, 7], [2], [4, 6]] :: ·)) checked589)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [5], [1], [7], [2, 4, 6]] :: ·)) checked590)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [5], [1], [7], [2, 4, 6]] :: ·)) checked591)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 5], [1], [7], [2, 4, 6]] :: ·)) checked592)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 5], [1, 7], [2, 4, 6]] :: ·)) checked593)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 5], [1, 7], [2, 4, 6]] :: ·)) checked594)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out598 : List Schedule := [] ++ (out595.map ([[0], [3], [1, 5], [2, 7], [4], [6]] :: ·) ++
  out526.map ([[0], [3], [1, 5], [2], [7], [4, 6]] :: ·) ++
  out596.map ([[0], [3], [1], [5], [2, 7], [4, 6]] :: ·) ++
  out597.map ([[0, 3], [1, 5], [2, 7], [4, 6]] :: ·) ++ [])

theorem checked598 : fastSearch 0 11 [0, 3, 1, 5, 2, 7, 4, 6] = out598 :=
  (fastSearch_step 0 10 [0, 3, 1, 5, 2, 7, 4, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 3, 1, 5, 2, 7, 4, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next598).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1, 5], [2, 7], [4], [6]] :: ·)) checked595)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1, 5], [2], [7], [4, 6]] :: ·)) checked526)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1], [5], [2, 7], [4, 6]] :: ·)) checked596)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1, 5], [2, 7], [4, 6]] :: ·)) checked597)
      (rfl : ([] : List Schedule) = [])))))))

def out599 : List Schedule := [] ++ (out582.map ([[0], [3], [1, 2, 5], [4], [7], [6]] :: ·) ++
  out583.map ([[0, 3], [1, 2, 5], [4], [7], [6]] :: ·) ++
  out399.map ([[0], [3], [1, 2], [5], [4, 7], [6]] :: ·) ++
  out598.map ([[0], [3], [1], [2, 5], [4, 7], [6]] :: ·) ++ [])

theorem checked599 : fastSearch 0 12 [0, 3, 1, 2, 5, 4, 7, 6] = out599 :=
  (fastSearch_step 0 11 [0, 3, 1, 2, 5, 4, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 3, 1, 2, 5, 4, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 11 (afterEvent e)).map (e :: ·)) next599).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1, 2, 5], [4], [7], [6]] :: ·)) checked582)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1, 2, 5], [4], [7], [6]] :: ·)) checked583)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1, 2], [5], [4, 7], [6]] :: ·)) checked399)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1], [2, 5], [4, 7], [6]] :: ·)) checked598)
      (rfl : ([] : List Schedule) = [])))))))

def out611 : List Schedule := [] ++ (out603.map ([[0], [5], [1, 3, 7], [2], [4], [6]] :: ·) ++
  out604.map ([[0, 5], [1, 3, 7], [2], [4], [6]] :: ·) ++
  out502.map ([[0], [5], [1, 3], [7], [2, 4], [6]] :: ·) ++
  out605.map ([[0], [5], [1], [3, 7], [2, 4], [6]] :: ·) ++
  out587.map ([[0], [5], [1, 3], [7], [2], [4, 6]] :: ·) ++
  out606.map ([[0], [5], [1], [3, 7], [2], [4, 6]] :: ·) ++
  out607.map ([[0], [5], [1], [3], [7], [2, 4, 6]] :: ·) ++
  out608.map ([[0, 5], [1], [3], [7], [2, 4, 6]] :: ·) ++
  out609.map ([[0], [5], [1, 3, 7], [2, 4, 6]] :: ·) ++
  out610.map ([[0, 5], [1, 3, 7], [2, 4, 6]] :: ·) ++ [])

theorem checked611 : fastSearch 0 10 [0, 5, 1, 3, 7, 2, 4, 6] = out611 :=
  (fastSearch_step 0 9 [0, 5, 1, 3, 7, 2, 4, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 5, 1, 3, 7, 2, 4, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 9 (afterEvent e)).map (e :: ·)) next611).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [5], [1, 3, 7], [2], [4], [6]] :: ·)) checked603)
      (congrArg₂ List.append (congrArg (List.map ([[0, 5], [1, 3, 7], [2], [4], [6]] :: ·)) checked604)
      (congrArg₂ List.append (congrArg (List.map ([[0], [5], [1, 3], [7], [2, 4], [6]] :: ·)) checked502)
      (congrArg₂ List.append (congrArg (List.map ([[0], [5], [1], [3, 7], [2, 4], [6]] :: ·)) checked605)
      (congrArg₂ List.append (congrArg (List.map ([[0], [5], [1, 3], [7], [2], [4, 6]] :: ·)) checked587)
      (congrArg₂ List.append (congrArg (List.map ([[0], [5], [1], [3, 7], [2], [4, 6]] :: ·)) checked606)
      (congrArg₂ List.append (congrArg (List.map ([[0], [5], [1], [3], [7], [2, 4, 6]] :: ·)) checked607)
      (congrArg₂ List.append (congrArg (List.map ([[0, 5], [1], [3], [7], [2, 4, 6]] :: ·)) checked608)
      (congrArg₂ List.append (congrArg (List.map ([[0], [5], [1, 3, 7], [2, 4, 6]] :: ·)) checked609)
      (congrArg₂ List.append (congrArg (List.map ([[0, 5], [1, 3, 7], [2, 4, 6]] :: ·)) checked610)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out614 : List Schedule := [] ++ (out611.map ([[0], [1, 5], [3], [2, 7], [4], [6]] :: ·) ++
  out559.map ([[0], [1, 5], [3], [2], [7], [4, 6]] :: ·) ++
  out612.map ([[0], [1], [5], [3], [2, 7], [4, 6]] :: ·) ++
  out613.map ([[0, 1, 5], [3], [2, 7], [4, 6]] :: ·) ++ [])

theorem checked614 : fastSearch 0 11 [0, 1, 5, 3, 2, 7, 4, 6] = out614 :=
  (fastSearch_step 0 10 [0, 1, 5, 3, 2, 7, 4, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 5, 3, 2, 7, 4, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next614).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 5], [3], [2, 7], [4], [6]] :: ·)) checked611)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 5], [3], [2], [7], [4, 6]] :: ·)) checked559)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [5], [3], [2, 7], [4, 6]] :: ·)) checked612)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 5], [3], [2, 7], [4, 6]] :: ·)) checked613)
      (rfl : ([] : List Schedule) = [])))))))

def out621 : List Schedule := [] ++ (out600.map ([[0], [1, 3, 5], [2], [4], [7], [6]] :: ·) ++
  out514.map ([[0], [1, 3], [5], [2, 4], [7], [6]] :: ·) ++
  out601.map ([[0], [1], [3, 5], [2, 4], [7], [6]] :: ·) ++
  out602.map ([[0, 1, 3, 5], [2, 4], [7], [6]] :: ·) ++
  out598.map ([[0], [1, 3], [5], [2], [4, 7], [6]] :: ·) ++
  out614.map ([[0], [1], [3, 5], [2], [4, 7], [6]] :: ·) ++
  out615.map ([[0, 1, 3, 5], [2], [4, 7], [6]] :: ·) ++
  out616.map ([[0], [1], [3], [5], [2, 4, 7], [6]] :: ·) ++
  out617.map ([[0, 1], [3], [5], [2, 4, 7], [6]] :: ·) ++
  out618.map ([[0, 1, 3], [5], [2, 4, 7], [6]] :: ·) ++
  out619.map ([[0], [1, 3, 5], [2, 4, 7], [6]] :: ·) ++
  out620.map ([[0, 1, 3, 5], [2, 4, 7], [6]] :: ·) ++ [])

theorem checked621 : fastSearch 0 12 [0, 1, 3, 5, 2, 4, 7, 6] = out621 :=
  (fastSearch_step 0 11 [0, 1, 3, 5, 2, 4, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 3, 5, 2, 4, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 11 (afterEvent e)).map (e :: ·)) next621).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3, 5], [2], [4], [7], [6]] :: ·)) checked600)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3], [5], [2, 4], [7], [6]] :: ·)) checked514)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3, 5], [2, 4], [7], [6]] :: ·)) checked601)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3, 5], [2, 4], [7], [6]] :: ·)) checked602)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3], [5], [2], [4, 7], [6]] :: ·)) checked598)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3, 5], [2], [4, 7], [6]] :: ·)) checked614)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3, 5], [2], [4, 7], [6]] :: ·)) checked615)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3], [5], [2, 4, 7], [6]] :: ·)) checked616)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [3], [5], [2, 4, 7], [6]] :: ·)) checked617)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [5], [2, 4, 7], [6]] :: ·)) checked618)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3, 5], [2, 4, 7], [6]] :: ·)) checked619)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3, 5], [2, 4, 7], [6]] :: ·)) checked620)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out627 : List Schedule := [] ++ (out516.map ([[0], [1, 3], [2, 5], [7], [6], [4]] :: ·) ++
  out623.map ([[0], [1, 3], [2], [5, 7], [6], [4]] :: ·) ++
  out624.map ([[0], [1], [3], [2, 5, 7], [6], [4]] :: ·) ++
  out625.map ([[0, 1], [3], [2, 5, 7], [6], [4]] :: ·) ++
  out626.map ([[0, 1, 3], [2, 5, 7], [6], [4]] :: ·) ++ [])

theorem checked627 : fastSearch 0 12 [0, 1, 3, 2, 5, 7, 6, 4] = out627 :=
  (fastSearch_step 0 11 [0, 1, 3, 2, 5, 7, 6, 4]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 3, 2, 5, 7, 6, 4] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 11 (afterEvent e)).map (e :: ·)) next627).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3], [2, 5], [7], [6], [4]] :: ·)) checked516)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3], [2], [5, 7], [6], [4]] :: ·)) checked623)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3], [2, 5, 7], [6], [4]] :: ·)) checked624)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [3], [2, 5, 7], [6], [4]] :: ·)) checked625)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [2, 5, 7], [6], [4]] :: ·)) checked626)
      (rfl : ([] : List Schedule) = []))))))))

def out632 : List Schedule := [] ++ (out520.map ([[0], [1, 3], [2, 5], [4], [6], [7]] :: ·) ++
  out533.map ([[0], [1, 3], [2], [5], [4, 6], [7]] :: ·) ++
  out580.map ([[0], [1], [3], [2, 5], [4, 6], [7]] :: ·) ++
  out581.map ([[0, 1, 3], [2, 5], [4, 6], [7]] :: ·) ++
  out599.map ([[0], [1, 3], [2], [5], [4], [6, 7]] :: ·) ++
  out621.map ([[0], [1], [3], [2, 5], [4], [6, 7]] :: ·) ++
  out622.map ([[0, 1, 3], [2, 5], [4], [6, 7]] :: ·) ++
  out627.map ([[0], [1], [3], [2], [5], [4, 6, 7]] :: ·) ++
  out628.map ([[0, 1], [3], [2], [5], [4, 6, 7]] :: ·) ++
  out629.map ([[0, 1, 3], [2], [5], [4, 6, 7]] :: ·) ++
  out630.map ([[0], [1, 3], [2, 5], [4, 6, 7]] :: ·) ++
  out631.map ([[0, 1, 3], [2, 5], [4, 6, 7]] :: ·) ++ [])

theorem checked632 : fastSearch 0 13 [0, 1, 3, 2, 5, 4, 6, 7] = out632 :=
  (fastSearch_step 0 12 [0, 1, 3, 2, 5, 4, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 3, 2, 5, 4, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 12 (afterEvent e)).map (e :: ·)) next632).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3], [2, 5], [4], [6], [7]] :: ·)) checked520)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3], [2], [5], [4, 6], [7]] :: ·)) checked533)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3], [2, 5], [4, 6], [7]] :: ·)) checked580)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [2, 5], [4, 6], [7]] :: ·)) checked581)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3], [2], [5], [4], [6, 7]] :: ·)) checked599)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3], [2, 5], [4], [6, 7]] :: ·)) checked621)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [2, 5], [4], [6, 7]] :: ·)) checked622)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3], [2], [5], [4, 6, 7]] :: ·)) checked627)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [3], [2], [5], [4, 6, 7]] :: ·)) checked628)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [2], [5], [4, 6, 7]] :: ·)) checked629)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3], [2, 5], [4, 6, 7]] :: ·)) checked630)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [2, 5], [4, 6, 7]] :: ·)) checked631)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out639 : List Schedule := [] ++ (out635.map ([[0], [2, 5], [1, 6], [4], [3], [7]] :: ·) ++
  out636.map ([[0], [2, 5], [1], [6], [4], [3, 7]] :: ·) ++
  out637.map ([[0], [2], [5], [1, 6], [4], [3, 7]] :: ·) ++
  out638.map ([[0, 2, 5], [1, 6], [4], [3, 7]] :: ·) ++ [])

theorem checked639 : fastSearch 0 11 [0, 2, 5, 1, 6, 4, 3, 7] = out639 :=
  (fastSearch_step 0 10 [0, 2, 5, 1, 6, 4, 3, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 5, 1, 6, 4, 3, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next639).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 5], [1, 6], [4], [3], [7]] :: ·)) checked635)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 5], [1], [6], [4], [3, 7]] :: ·)) checked636)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [5], [1, 6], [4], [3, 7]] :: ·)) checked637)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 5], [1, 6], [4], [3, 7]] :: ·)) checked638)
      (rfl : ([] : List Schedule) = [])))))))

def out643 : List Schedule := [] ++ (out639.map ([[0], [2], [1, 5], [4, 6], [3], [7]] :: ·) ++
  out640.map ([[0], [2], [1, 5], [4], [6], [3, 7]] :: ·) ++
  out641.map ([[0], [2], [1], [5], [4, 6], [3, 7]] :: ·) ++
  out642.map ([[0, 2], [1, 5], [4, 6], [3, 7]] :: ·) ++ [])

theorem checked643 : fastSearch 0 12 [0, 2, 1, 5, 4, 6, 3, 7] = out643 :=
  (fastSearch_step 0 11 [0, 2, 1, 5, 4, 6, 3, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 1, 5, 4, 6, 3, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 11 (afterEvent e)).map (e :: ·)) next643).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 5], [4, 6], [3], [7]] :: ·)) checked639)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 5], [4], [6], [3, 7]] :: ·)) checked640)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1], [5], [4, 6], [3, 7]] :: ·)) checked641)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1, 5], [4, 6], [3, 7]] :: ·)) checked642)
      (rfl : ([] : List Schedule) = [])))))))

def out656 : List Schedule := [] ++ (out644.map ([[0], [1, 5], [2, 4], [6], [3], [7]] :: ·) ++
  out645.map ([[0], [1, 5], [2], [4, 6], [3], [7]] :: ·) ++
  out646.map ([[0], [1], [5], [2, 4, 6], [3], [7]] :: ·) ++
  out647.map ([[0, 1], [5], [2, 4, 6], [3], [7]] :: ·) ++
  out648.map ([[0, 1, 5], [2, 4, 6], [3], [7]] :: ·) ++
  out649.map ([[0], [1, 5], [2], [4], [6], [3, 7]] :: ·) ++
  out650.map ([[0], [1], [5], [2, 4], [6], [3, 7]] :: ·) ++
  out651.map ([[0, 1, 5], [2, 4], [6], [3, 7]] :: ·) ++
  out652.map ([[0], [1], [5], [2], [4, 6], [3, 7]] :: ·) ++
  out653.map ([[0, 1, 5], [2], [4, 6], [3, 7]] :: ·) ++
  out654.map ([[0], [1, 5], [2, 4, 6], [3, 7]] :: ·) ++
  out655.map ([[0, 1, 5], [2, 4, 6], [3, 7]] :: ·) ++ [])

theorem checked656 : fastSearch 0 12 [0, 1, 5, 2, 4, 6, 3, 7] = out656 :=
  (fastSearch_step 0 11 [0, 1, 5, 2, 4, 6, 3, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 5, 2, 4, 6, 3, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 11 (afterEvent e)).map (e :: ·)) next656).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 5], [2, 4], [6], [3], [7]] :: ·)) checked644)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 5], [2], [4, 6], [3], [7]] :: ·)) checked645)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [5], [2, 4, 6], [3], [7]] :: ·)) checked646)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [5], [2, 4, 6], [3], [7]] :: ·)) checked647)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 5], [2, 4, 6], [3], [7]] :: ·)) checked648)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 5], [2], [4], [6], [3, 7]] :: ·)) checked649)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [5], [2, 4], [6], [3, 7]] :: ·)) checked650)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 5], [2, 4], [6], [3, 7]] :: ·)) checked651)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [5], [2], [4, 6], [3, 7]] :: ·)) checked652)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 5], [2], [4, 6], [3, 7]] :: ·)) checked653)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 5], [2, 4, 6], [3, 7]] :: ·)) checked654)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 5], [2, 4, 6], [3, 7]] :: ·)) checked655)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out670 : List Schedule := [] ++ (out658.map ([[0], [2, 5], [1, 4], [7], [3], [6]] :: ·) ++
  out659.map ([[0], [2, 5], [1], [4, 7], [3], [6]] :: ·) ++
  out660.map ([[0], [2], [5], [1, 4, 7], [3], [6]] :: ·) ++
  out661.map ([[0, 2], [5], [1, 4, 7], [3], [6]] :: ·) ++
  out662.map ([[0, 2, 5], [1, 4, 7], [3], [6]] :: ·) ++
  out663.map ([[0], [2, 5], [1], [4], [7], [3, 6]] :: ·) ++
  out664.map ([[0], [2], [5], [1, 4], [7], [3, 6]] :: ·) ++
  out665.map ([[0, 2, 5], [1, 4], [7], [3, 6]] :: ·) ++
  out666.map ([[0], [2], [5], [1], [4, 7], [3, 6]] :: ·) ++
  out667.map ([[0, 2, 5], [1], [4, 7], [3, 6]] :: ·) ++
  out668.map ([[0], [2, 5], [1, 4, 7], [3, 6]] :: ·) ++
  out669.map ([[0, 2, 5], [1, 4, 7], [3, 6]] :: ·) ++ [])

theorem checked670 : fastSearch 0 11 [0, 2, 5, 1, 4, 7, 3, 6] = out670 :=
  (fastSearch_step 0 10 [0, 2, 5, 1, 4, 7, 3, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 5, 1, 4, 7, 3, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next670).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 5], [1, 4], [7], [3], [6]] :: ·)) checked658)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 5], [1], [4, 7], [3], [6]] :: ·)) checked659)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [5], [1, 4, 7], [3], [6]] :: ·)) checked660)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [5], [1, 4, 7], [3], [6]] :: ·)) checked661)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 5], [1, 4, 7], [3], [6]] :: ·)) checked662)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 5], [1], [4], [7], [3, 6]] :: ·)) checked663)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [5], [1, 4], [7], [3, 6]] :: ·)) checked664)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 5], [1, 4], [7], [3, 6]] :: ·)) checked665)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [5], [1], [4, 7], [3, 6]] :: ·)) checked666)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 5], [1], [4, 7], [3, 6]] :: ·)) checked667)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 5], [1, 4, 7], [3, 6]] :: ·)) checked668)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 5], [1, 4, 7], [3, 6]] :: ·)) checked669)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out671 : List Schedule := [] ++ (out670.map ([[0], [2], [1, 5], [4], [3, 7], [6]] :: ·) ++ [])

theorem checked671 : fastSearch 0 12 [0, 2, 1, 5, 4, 3, 7, 6] = out671 :=
  (fastSearch_step 0 11 [0, 2, 1, 5, 4, 3, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 1, 5, 4, 3, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 11 (afterEvent e)).map (e :: ·)) next671).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 5], [4], [3, 7], [6]] :: ·)) checked670)
      (rfl : ([] : List Schedule) = []))))

def out682 : List Schedule := [] ++ (out673.map ([[0], [5], [1, 2, 4], [7], [3], [6]] :: ·) ++
  out674.map ([[0, 5], [1, 2, 4], [7], [3], [6]] :: ·) ++
  out659.map ([[0], [5], [1, 2], [4, 7], [3], [6]] :: ·) ++
  out675.map ([[0], [5], [1], [2, 4, 7], [3], [6]] :: ·) ++
  out676.map ([[0, 5], [1], [2, 4, 7], [3], [6]] :: ·) ++
  out677.map ([[0, 5], [1, 2, 4, 7], [3], [6]] :: ·) ++
  out663.map ([[0], [5], [1, 2], [4], [7], [3, 6]] :: ·) ++
  out678.map ([[0], [5], [1], [2, 4], [7], [3, 6]] :: ·) ++
  out679.map ([[0], [5], [1], [2], [4, 7], [3, 6]] :: ·) ++
  out680.map ([[0, 5], [1, 2], [4, 7], [3, 6]] :: ·) ++
  out681.map ([[0, 5], [1, 2, 4, 7], [3, 6]] :: ·) ++ [])

theorem checked682 : fastSearch 0 11 [0, 5, 1, 2, 4, 7, 3, 6] = out682 :=
  (fastSearch_step 0 10 [0, 5, 1, 2, 4, 7, 3, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 5, 1, 2, 4, 7, 3, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next682).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [5], [1, 2, 4], [7], [3], [6]] :: ·)) checked673)
      (congrArg₂ List.append (congrArg (List.map ([[0, 5], [1, 2, 4], [7], [3], [6]] :: ·)) checked674)
      (congrArg₂ List.append (congrArg (List.map ([[0], [5], [1, 2], [4, 7], [3], [6]] :: ·)) checked659)
      (congrArg₂ List.append (congrArg (List.map ([[0], [5], [1], [2, 4, 7], [3], [6]] :: ·)) checked675)
      (congrArg₂ List.append (congrArg (List.map ([[0, 5], [1], [2, 4, 7], [3], [6]] :: ·)) checked676)
      (congrArg₂ List.append (congrArg (List.map ([[0, 5], [1, 2, 4, 7], [3], [6]] :: ·)) checked677)
      (congrArg₂ List.append (congrArg (List.map ([[0], [5], [1, 2], [4], [7], [3, 6]] :: ·)) checked663)
      (congrArg₂ List.append (congrArg (List.map ([[0], [5], [1], [2, 4], [7], [3, 6]] :: ·)) checked678)
      (congrArg₂ List.append (congrArg (List.map ([[0], [5], [1], [2], [4, 7], [3, 6]] :: ·)) checked679)
      (congrArg₂ List.append (congrArg (List.map ([[0, 5], [1, 2], [4, 7], [3, 6]] :: ·)) checked680)
      (congrArg₂ List.append (congrArg (List.map ([[0, 5], [1, 2, 4, 7], [3, 6]] :: ·)) checked681)
      (rfl : ([] : List Schedule) = []))))))))))))))

def out686 : List Schedule := [] ++ (out683.map ([[0], [1, 5], [4], [2, 7], [3], [6]] :: ·) ++
  out678.map ([[0], [1, 5], [4], [2], [7], [3, 6]] :: ·) ++
  out684.map ([[0], [1], [5], [4], [2, 7], [3, 6]] :: ·) ++
  out685.map ([[0, 1, 5], [4], [2, 7], [3, 6]] :: ·) ++ [])

theorem checked686 : fastSearch 0 11 [0, 1, 5, 4, 2, 7, 3, 6] = out686 :=
  (fastSearch_step 0 10 [0, 1, 5, 4, 2, 7, 3, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 5, 4, 2, 7, 3, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next686).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 5], [4], [2, 7], [3], [6]] :: ·)) checked683)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 5], [4], [2], [7], [3, 6]] :: ·)) checked678)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [5], [4], [2, 7], [3, 6]] :: ·)) checked684)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 5], [4], [2, 7], [3, 6]] :: ·)) checked685)
      (rfl : ([] : List Schedule) = [])))))))

def out688 : List Schedule := [] ++ (out672.map ([[0], [1, 5], [2, 4], [3], [7], [6]] :: ·) ++
  out682.map ([[0], [1, 5], [2], [4], [3, 7], [6]] :: ·) ++
  out686.map ([[0], [1], [5], [2, 4], [3, 7], [6]] :: ·) ++
  out687.map ([[0, 1, 5], [2, 4], [3, 7], [6]] :: ·) ++ [])

theorem checked688 : fastSearch 0 12 [0, 1, 5, 2, 4, 3, 7, 6] = out688 :=
  (fastSearch_step 0 11 [0, 1, 5, 2, 4, 3, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 5, 2, 4, 3, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 11 (afterEvent e)).map (e :: ·)) next688).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 5], [2, 4], [3], [7], [6]] :: ·)) checked672)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 5], [2], [4], [3, 7], [6]] :: ·)) checked682)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [5], [2, 4], [3, 7], [6]] :: ·)) checked686)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 5], [2, 4], [3, 7], [6]] :: ·)) checked687)
      (rfl : ([] : List Schedule) = [])))))))

def out695 : List Schedule := [] ++ (out634.map ([[0], [1, 2, 5], [4], [3], [6], [7]] :: ·) ++
  out643.map ([[0], [1, 2], [5], [4], [3, 6], [7]] :: ·) ++
  out656.map ([[0], [1], [2, 5], [4], [3, 6], [7]] :: ·) ++
  out657.map ([[0, 1, 2, 5], [4], [3, 6], [7]] :: ·) ++
  out671.map ([[0], [1, 2], [5], [4], [3], [6, 7]] :: ·) ++
  out688.map ([[0], [1], [2, 5], [4], [3], [6, 7]] :: ·) ++
  out689.map ([[0, 1, 2, 5], [4], [3], [6, 7]] :: ·) ++
  out690.map ([[0], [1], [2], [5], [4], [3, 6, 7]] :: ·) ++
  out691.map ([[0, 1], [2], [5], [4], [3, 6, 7]] :: ·) ++
  out692.map ([[0, 1, 2], [5], [4], [3, 6, 7]] :: ·) ++
  out693.map ([[0], [1, 2, 5], [4], [3, 6, 7]] :: ·) ++
  out694.map ([[0, 1, 2, 5], [4], [3, 6, 7]] :: ·) ++ [])

theorem checked695 : fastSearch 0 13 [0, 1, 2, 5, 4, 3, 6, 7] = out695 :=
  (fastSearch_step 0 12 [0, 1, 2, 5, 4, 3, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 2, 5, 4, 3, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 12 (afterEvent e)).map (e :: ·)) next695).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 5], [4], [3], [6], [7]] :: ·)) checked634)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2], [5], [4], [3, 6], [7]] :: ·)) checked643)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 5], [4], [3, 6], [7]] :: ·)) checked656)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 5], [4], [3, 6], [7]] :: ·)) checked657)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2], [5], [4], [3], [6, 7]] :: ·)) checked671)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 5], [4], [3], [6, 7]] :: ·)) checked688)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 5], [4], [3], [6, 7]] :: ·)) checked689)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2], [5], [4], [3, 6, 7]] :: ·)) checked690)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2], [5], [4], [3, 6, 7]] :: ·)) checked691)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [5], [4], [3, 6, 7]] :: ·)) checked692)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 5], [4], [3, 6, 7]] :: ·)) checked693)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 5], [4], [3, 6, 7]] :: ·)) checked694)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out706 : List Schedule := [] ++ (out123.map ([[0], [2, 4], [3, 6], [1], [7], [5]] :: ·) ++
  out703.map ([[0], [2, 4], [3], [6], [1, 7], [5]] :: ·) ++
  out704.map ([[0], [2], [4], [3, 6], [1, 7], [5]] :: ·) ++
  out705.map ([[0, 2, 4], [3, 6], [1, 7], [5]] :: ·) ++ [])

theorem checked706 : fastSearch 0 11 [0, 2, 4, 3, 6, 1, 7, 5] = out706 :=
  (fastSearch_step 0 10 [0, 2, 4, 3, 6, 1, 7, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 4, 3, 6, 1, 7, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next706).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 4], [3, 6], [1], [7], [5]] :: ·)) checked123)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 4], [3], [6], [1, 7], [5]] :: ·)) checked703)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [4], [3, 6], [1, 7], [5]] :: ·)) checked704)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 4], [3, 6], [1, 7], [5]] :: ·)) checked705)
      (rfl : ([] : List Schedule) = [])))))))

end MarkedDeterminantCoverage0
