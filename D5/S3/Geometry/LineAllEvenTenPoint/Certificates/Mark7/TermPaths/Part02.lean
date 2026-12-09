/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/TermPaths/Part02
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/TermPaths/Part02.checked241
   digest: Combine exact sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark7.TermPaths.Part01

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

def out241 : List Schedule := [] ++ (out237.map ([[3], [0, 2], [1, 5], [4], [6], [7]] :: ·) ++
  out238.map ([[3], [0, 2], [1], [5], [4, 6], [7]] :: ·) ++
  out239.map ([[3], [0], [2], [1, 5], [4, 6], [7]] :: ·) ++
  out240.map ([[3], [0, 2], [1, 5], [4, 6, 7]] :: ·) ++ [])

theorem checked241 : fastSearch 7 12 [3, 0, 2, 1, 5, 4, 6, 7] = out241 :=
  (fastSearch_step 7 11 [3, 0, 2, 1, 5, 4, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [3, 0, 2, 1, 5, 4, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 11 (afterEvent e)).map (e :: ·)) next241).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 2], [1, 5], [4], [6], [7]] :: ·)) checked237)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 2], [1], [5], [4, 6], [7]] :: ·)) checked238)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0], [2], [1, 5], [4, 6], [7]] :: ·)) checked239)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 2], [1, 5], [4, 6, 7]] :: ·)) checked240)
      (rfl : ([] : List Schedule) = [])))))))

def out246 : List Schedule := [] ++ (out242.map ([[0, 3], [2, 5], [4], [1], [6], [7]] :: ·) ++
  out243.map ([[0, 3], [2], [5], [4], [1, 6], [7]] :: ·) ++
  out244.map ([[0], [3], [2, 5], [4], [1, 6], [7]] :: ·) ++
  out245.map ([[0, 3], [2, 5], [4], [1, 6, 7]] :: ·) ++ [])

theorem checked246 : fastSearch 7 12 [0, 3, 2, 5, 4, 1, 6, 7] = out246 :=
  (fastSearch_step 7 11 [0, 3, 2, 5, 4, 1, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 3, 2, 5, 4, 1, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 11 (afterEvent e)).map (e :: ·)) next246).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [2, 5], [4], [1], [6], [7]] :: ·)) checked242)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [2], [5], [4], [1, 6], [7]] :: ·)) checked243)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [2, 5], [4], [1, 6], [7]] :: ·)) checked244)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [2, 5], [4], [1, 6, 7]] :: ·)) checked245)
      (rfl : ([] : List Schedule) = [])))))))

def out250 : List Schedule := [] ++ (out227.map ([[3], [0, 2], [1, 4], [6], [5], [7]] :: ·) ++
  out247.map ([[3], [0, 2], [1], [4, 6], [5], [7]] :: ·) ++
  out248.map ([[3], [0], [2], [1, 4, 6], [5], [7]] :: ·) ++
  out249.map ([[3], [0], [2], [1, 4, 6], [5, 7]] :: ·) ++ [])

theorem checked250 : fastSearch 7 12 [3, 0, 2, 1, 4, 6, 5, 7] = out250 :=
  (fastSearch_step 7 11 [3, 0, 2, 1, 4, 6, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [3, 0, 2, 1, 4, 6, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 11 (afterEvent e)).map (e :: ·)) next250).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 2], [1, 4], [6], [5], [7]] :: ·)) checked227)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 2], [1], [4, 6], [5], [7]] :: ·)) checked247)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0], [2], [1, 4, 6], [5], [7]] :: ·)) checked248)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0], [2], [1, 4, 6], [5, 7]] :: ·)) checked249)
      (rfl : ([] : List Schedule) = [])))))))

def out264 : List Schedule := [] ++ (out252.map ([[0, 3, 4], [2], [6], [1], [5], [7]] :: ·) ++
  out253.map ([[0, 3], [4], [2, 6], [1], [5], [7]] :: ·) ++
  out254.map ([[0], [3, 4], [2, 6], [1], [5], [7]] :: ·) ++
  out255.map ([[0, 3], [4], [2], [6], [1, 5], [7]] :: ·) ++
  out256.map ([[0], [3, 4], [2], [6], [1, 5], [7]] :: ·) ++
  out257.map ([[0], [3], [4], [2, 6], [1, 5], [7]] :: ·) ++
  out258.map ([[0, 3, 4], [2, 6], [1, 5], [7]] :: ·) ++
  out259.map ([[0, 3, 4], [2], [6], [1], [5, 7]] :: ·) ++
  out260.map ([[0, 3, 4], [2], [6], [1, 5, 7]] :: ·) ++
  out261.map ([[0, 3], [4], [2, 6], [1, 5, 7]] :: ·) ++
  out262.map ([[0], [3, 4], [2, 6], [1, 5, 7]] :: ·) ++
  out263.map ([[0, 3, 4], [2, 6], [1, 5, 7]] :: ·) ++ [])

theorem checked264 : fastSearch 7 11 [0, 3, 4, 2, 6, 1, 5, 7] = out264 :=
  (fastSearch_step 7 10 [0, 3, 4, 2, 6, 1, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 3, 4, 2, 6, 1, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next264).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 4], [2], [6], [1], [5], [7]] :: ·)) checked252)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [4], [2, 6], [1], [5], [7]] :: ·)) checked253)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 4], [2, 6], [1], [5], [7]] :: ·)) checked254)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [4], [2], [6], [1, 5], [7]] :: ·)) checked255)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 4], [2], [6], [1, 5], [7]] :: ·)) checked256)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [4], [2, 6], [1, 5], [7]] :: ·)) checked257)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 4], [2, 6], [1, 5], [7]] :: ·)) checked258)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 4], [2], [6], [1], [5, 7]] :: ·)) checked259)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 4], [2], [6], [1, 5, 7]] :: ·)) checked260)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [4], [2, 6], [1, 5, 7]] :: ·)) checked261)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 4], [2, 6], [1, 5, 7]] :: ·)) checked262)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 4], [2, 6], [1, 5, 7]] :: ·)) checked263)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out266 : List Schedule := [] ++ (out228.map ([[0, 3], [2, 4], [1], [6], [5], [7]] :: ·) ++
  out251.map ([[0, 3], [2], [4], [1, 6], [5], [7]] :: ·) ++
  out264.map ([[0], [3], [2, 4], [1, 6], [5], [7]] :: ·) ++
  out265.map ([[0, 3], [2, 4], [1, 6], [5, 7]] :: ·) ++ [])

theorem checked266 : fastSearch 7 12 [0, 3, 2, 4, 1, 6, 5, 7] = out266 :=
  (fastSearch_step 7 11 [0, 3, 2, 4, 1, 6, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 3, 2, 4, 1, 6, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 11 (afterEvent e)).map (e :: ·)) next266).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [2, 4], [1], [6], [5], [7]] :: ·)) checked228)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [2], [4], [1, 6], [5], [7]] :: ·)) checked251)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [2, 4], [1, 6], [5], [7]] :: ·)) checked264)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [2, 4], [1, 6], [5, 7]] :: ·)) checked265)
      (rfl : ([] : List Schedule) = [])))))))

def out273 : List Schedule := [] ++ (out236.map ([[0, 3], [2], [1, 4], [5], [6], [7]] :: ·) ++
  out241.map ([[0, 3], [2], [1], [4, 5], [6], [7]] :: ·) ++
  out246.map ([[0], [3], [2], [1, 4, 5], [6], [7]] :: ·) ++
  out250.map ([[0, 3], [2], [1], [4], [5, 6], [7]] :: ·) ++
  out266.map ([[0], [3], [2], [1, 4], [5, 6], [7]] :: ·) ++
  out267.map ([[0], [3], [2], [1], [4, 5, 6], [7]] :: ·) ++
  out268.map ([[0], [3], [2], [1, 4, 5], [6, 7]] :: ·) ++
  out269.map ([[0, 3], [2], [1, 4], [5, 6, 7]] :: ·) ++
  out270.map ([[0, 3], [2], [1], [4, 5, 6, 7]] :: ·) ++
  out271.map ([[0], [3], [2], [1, 4, 5, 6, 7]] :: ·) ++
  out272.map ([[0, 3], [2], [1, 4, 5, 6, 7]] :: ·) ++ [])

theorem checked273 : fastSearch 7 13 [0, 3, 2, 1, 4, 5, 6, 7] = out273 :=
  (fastSearch_step 7 12 [0, 3, 2, 1, 4, 5, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 3, 2, 1, 4, 5, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 12 (afterEvent e)).map (e :: ·)) next273).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [2], [1, 4], [5], [6], [7]] :: ·)) checked236)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [2], [1], [4, 5], [6], [7]] :: ·)) checked241)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [2], [1, 4, 5], [6], [7]] :: ·)) checked246)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [2], [1], [4], [5, 6], [7]] :: ·)) checked250)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [2], [1, 4], [5, 6], [7]] :: ·)) checked266)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [2], [1], [4, 5, 6], [7]] :: ·)) checked267)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [2], [1, 4, 5], [6, 7]] :: ·)) checked268)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [2], [1, 4], [5, 6, 7]] :: ·)) checked269)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [2], [1], [4, 5, 6, 7]] :: ·)) checked270)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [2], [1, 4, 5, 6, 7]] :: ·)) checked271)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [2], [1, 4, 5, 6, 7]] :: ·)) checked272)
      (rfl : ([] : List Schedule) = []))))))))))))))

def out285 : List Schedule := [] ++ (out274.map ([[1, 4], [2], [0, 3], [5], [6], [7]] :: ·) ++
  out275.map ([[1, 4], [2], [0], [3, 5], [6], [7]] :: ·) ++
  out276.map ([[1], [4], [2], [0, 3, 5], [6], [7]] :: ·) ++
  out277.map ([[1, 4], [2], [0], [3], [5, 6], [7]] :: ·) ++
  out278.map ([[1], [4], [2], [0, 3], [5, 6], [7]] :: ·) ++
  out279.map ([[1], [4], [2], [0], [3, 5, 6], [7]] :: ·) ++
  out280.map ([[1], [4], [2], [0, 3, 5], [6, 7]] :: ·) ++
  out281.map ([[1, 4], [2], [0, 3], [5, 6, 7]] :: ·) ++
  out282.map ([[1, 4], [2], [0], [3, 5, 6, 7]] :: ·) ++
  out283.map ([[1], [4], [2], [0, 3, 5, 6, 7]] :: ·) ++
  out284.map ([[1, 4], [2], [0, 3, 5, 6, 7]] :: ·) ++ [])

theorem checked285 : fastSearch 7 12 [1, 4, 2, 0, 3, 5, 6, 7] = out285 :=
  (fastSearch_step 7 11 [1, 4, 2, 0, 3, 5, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 4, 2, 0, 3, 5, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 11 (afterEvent e)).map (e :: ·)) next285).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [2], [0, 3], [5], [6], [7]] :: ·)) checked274)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [2], [0], [3, 5], [6], [7]] :: ·)) checked275)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [2], [0, 3, 5], [6], [7]] :: ·)) checked276)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [2], [0], [3], [5, 6], [7]] :: ·)) checked277)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [2], [0, 3], [5, 6], [7]] :: ·)) checked278)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [2], [0], [3, 5, 6], [7]] :: ·)) checked279)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [2], [0, 3, 5], [6, 7]] :: ·)) checked280)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [2], [0, 3], [5, 6, 7]] :: ·)) checked281)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [2], [0], [3, 5, 6, 7]] :: ·)) checked282)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [2], [0, 3, 5, 6, 7]] :: ·)) checked283)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [2], [0, 3, 5, 6, 7]] :: ·)) checked284)
      (rfl : ([] : List Schedule) = []))))))))))))))

def out298 : List Schedule := [] ++ (out286.map ([[2, 4], [1, 5], [0], [3], [6], [7]] :: ·) ++
  out287.map ([[2, 4], [1], [5], [0, 3], [6], [7]] :: ·) ++
  out288.map ([[2], [4], [1, 5], [0, 3], [6], [7]] :: ·) ++
  out289.map ([[2, 4], [1], [5], [0], [3, 6], [7]] :: ·) ++
  out290.map ([[2], [4], [1, 5], [0], [3, 6], [7]] :: ·) ++
  out291.map ([[2], [4], [1], [5], [0, 3, 6], [7]] :: ·) ++
  out292.map ([[2, 4], [1, 5], [0, 3, 6], [7]] :: ·) ++
  out293.map ([[2, 4], [1, 5], [0, 3], [6, 7]] :: ·) ++
  out294.map ([[2, 4], [1, 5], [0], [3, 6, 7]] :: ·) ++
  out295.map ([[2, 4], [1], [5], [0, 3, 6, 7]] :: ·) ++
  out296.map ([[2], [4], [1, 5], [0, 3, 6, 7]] :: ·) ++
  out297.map ([[2, 4], [1, 5], [0, 3, 6, 7]] :: ·) ++ [])

theorem checked298 : fastSearch 7 10 [2, 4, 1, 5, 0, 3, 6, 7] = out298 :=
  (fastSearch_step 7 9 [2, 4, 1, 5, 0, 3, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [2, 4, 1, 5, 0, 3, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 9 (afterEvent e)).map (e :: ·)) next298).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [1, 5], [0], [3], [6], [7]] :: ·)) checked286)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [1], [5], [0, 3], [6], [7]] :: ·)) checked287)
      (congrArg₂ List.append (congrArg (List.map ([[2], [4], [1, 5], [0, 3], [6], [7]] :: ·)) checked288)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [1], [5], [0], [3, 6], [7]] :: ·)) checked289)
      (congrArg₂ List.append (congrArg (List.map ([[2], [4], [1, 5], [0], [3, 6], [7]] :: ·)) checked290)
      (congrArg₂ List.append (congrArg (List.map ([[2], [4], [1], [5], [0, 3, 6], [7]] :: ·)) checked291)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [1, 5], [0, 3, 6], [7]] :: ·)) checked292)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [1, 5], [0, 3], [6, 7]] :: ·)) checked293)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [1, 5], [0], [3, 6, 7]] :: ·)) checked294)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [1], [5], [0, 3, 6, 7]] :: ·)) checked295)
      (congrArg₂ List.append (congrArg (List.map ([[2], [4], [1, 5], [0, 3, 6, 7]] :: ·)) checked296)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [1, 5], [0, 3, 6, 7]] :: ·)) checked297)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out302 : List Schedule := [] ++ (out298.map ([[2], [1, 4], [0, 5], [3], [6], [7]] :: ·) ++
  out299.map ([[2], [1, 4], [0], [5], [3, 6], [7]] :: ·) ++
  out300.map ([[2], [1], [4], [0, 5], [3, 6], [7]] :: ·) ++
  out301.map ([[2], [1, 4], [0, 5], [3, 6, 7]] :: ·) ++ [])

theorem checked302 : fastSearch 7 11 [2, 1, 4, 0, 5, 3, 6, 7] = out302 :=
  (fastSearch_step 7 10 [2, 1, 4, 0, 5, 3, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [2, 1, 4, 0, 5, 3, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next302).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1, 4], [0, 5], [3], [6], [7]] :: ·)) checked298)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1, 4], [0], [5], [3, 6], [7]] :: ·)) checked299)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1], [4], [0, 5], [3, 6], [7]] :: ·)) checked300)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1, 4], [0, 5], [3, 6, 7]] :: ·)) checked301)
      (rfl : ([] : List Schedule) = [])))))))

def out316 : List Schedule := [] ++ (out304.map ([[1, 2, 5], [4], [0], [3], [6], [7]] :: ·) ++
  out305.map ([[1, 2], [5], [4], [0, 3], [6], [7]] :: ·) ++
  out306.map ([[1], [2, 5], [4], [0, 3], [6], [7]] :: ·) ++
  out307.map ([[1, 2], [5], [4], [0], [3, 6], [7]] :: ·) ++
  out308.map ([[1], [2, 5], [4], [0], [3, 6], [7]] :: ·) ++
  out309.map ([[1], [2], [5], [4], [0, 3, 6], [7]] :: ·) ++
  out310.map ([[1, 2, 5], [4], [0, 3, 6], [7]] :: ·) ++
  out311.map ([[1, 2, 5], [4], [0], [3], [6, 7]] :: ·) ++
  out312.map ([[1, 2, 5], [4], [0], [3, 6, 7]] :: ·) ++
  out313.map ([[1, 2], [5], [4], [0, 3, 6, 7]] :: ·) ++
  out314.map ([[1], [2, 5], [4], [0, 3, 6, 7]] :: ·) ++
  out315.map ([[1, 2, 5], [4], [0, 3, 6, 7]] :: ·) ++ [])

theorem checked316 : fastSearch 7 11 [1, 2, 5, 4, 0, 3, 6, 7] = out316 :=
  (fastSearch_step 7 10 [1, 2, 5, 4, 0, 3, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 2, 5, 4, 0, 3, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next316).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2, 5], [4], [0], [3], [6], [7]] :: ·)) checked304)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [5], [4], [0, 3], [6], [7]] :: ·)) checked305)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2, 5], [4], [0, 3], [6], [7]] :: ·)) checked306)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [5], [4], [0], [3, 6], [7]] :: ·)) checked307)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2, 5], [4], [0], [3, 6], [7]] :: ·)) checked308)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [5], [4], [0, 3, 6], [7]] :: ·)) checked309)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2, 5], [4], [0, 3, 6], [7]] :: ·)) checked310)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2, 5], [4], [0], [3], [6, 7]] :: ·)) checked311)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2, 5], [4], [0], [3, 6, 7]] :: ·)) checked312)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [5], [4], [0, 3, 6, 7]] :: ·)) checked313)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2, 5], [4], [0, 3, 6, 7]] :: ·)) checked314)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2, 5], [4], [0, 3, 6, 7]] :: ·)) checked315)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out323 : List Schedule := [] ++ (out319.map ([[1, 4], [2, 5], [0], [6], [3], [7]] :: ·) ++
  out320.map ([[1, 4], [2], [5], [0, 6], [3], [7]] :: ·) ++
  out321.map ([[1], [4], [2, 5], [0, 6], [3], [7]] :: ·) ++
  out322.map ([[1, 4], [2, 5], [0, 6], [3, 7]] :: ·) ++ [])

theorem checked323 : fastSearch 7 10 [1, 4, 2, 5, 0, 6, 3, 7] = out323 :=
  (fastSearch_step 7 9 [1, 4, 2, 5, 0, 6, 3, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 4, 2, 5, 0, 6, 3, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 9 (afterEvent e)).map (e :: ·)) next323).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [2, 5], [0], [6], [3], [7]] :: ·)) checked319)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [2], [5], [0, 6], [3], [7]] :: ·)) checked320)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [2, 5], [0, 6], [3], [7]] :: ·)) checked321)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [2, 5], [0, 6], [3, 7]] :: ·)) checked322)
      (rfl : ([] : List Schedule) = [])))))))

def out331 : List Schedule := [] ++ (out318.map ([[1, 2, 4], [0], [5], [6], [3], [7]] :: ·) ++
  out300.map ([[1, 2], [4], [0, 5], [6], [3], [7]] :: ·) ++
  out323.map ([[1], [2, 4], [0, 5], [6], [3], [7]] :: ·) ++
  out324.map ([[1, 2], [4], [0], [5, 6], [3], [7]] :: ·) ++
  out325.map ([[1], [2, 4], [0], [5, 6], [3], [7]] :: ·) ++
  out326.map ([[1], [2], [4], [0, 5, 6], [3], [7]] :: ·) ++
  out327.map ([[1, 2, 4], [0, 5, 6], [3], [7]] :: ·) ++
  out328.map ([[1, 2, 4], [0], [5], [6], [3, 7]] :: ·) ++
  out329.map ([[1], [2], [4], [0, 5, 6], [3, 7]] :: ·) ++
  out330.map ([[1, 2, 4], [0, 5, 6], [3, 7]] :: ·) ++ [])

theorem checked331 : fastSearch 7 11 [1, 2, 4, 0, 5, 6, 3, 7] = out331 :=
  (fastSearch_step 7 10 [1, 2, 4, 0, 5, 6, 3, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 2, 4, 0, 5, 6, 3, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next331).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2, 4], [0], [5], [6], [3], [7]] :: ·)) checked318)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [4], [0, 5], [6], [3], [7]] :: ·)) checked300)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2, 4], [0, 5], [6], [3], [7]] :: ·)) checked323)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [4], [0], [5, 6], [3], [7]] :: ·)) checked324)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2, 4], [0], [5, 6], [3], [7]] :: ·)) checked325)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [4], [0, 5, 6], [3], [7]] :: ·)) checked326)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2, 4], [0, 5, 6], [3], [7]] :: ·)) checked327)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2, 4], [0], [5], [6], [3, 7]] :: ·)) checked328)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [4], [0, 5, 6], [3, 7]] :: ·)) checked329)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2, 4], [0, 5, 6], [3, 7]] :: ·)) checked330)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out336 : List Schedule := [] ++ (out332.map ([[1, 2], [0, 5], [4], [6], [3], [7]] :: ·) ++
  out333.map ([[1, 2], [0], [5], [4, 6], [3], [7]] :: ·) ++
  out334.map ([[1], [2], [0, 5], [4, 6], [3], [7]] :: ·) ++
  out335.map ([[1, 2], [0, 5], [4, 6], [3, 7]] :: ·) ++ [])

theorem checked336 : fastSearch 7 11 [1, 2, 0, 5, 4, 6, 3, 7] = out336 :=
  (fastSearch_step 7 10 [1, 2, 0, 5, 4, 6, 3, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 2, 0, 5, 4, 6, 3, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next336).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [0, 5], [4], [6], [3], [7]] :: ·)) checked332)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [0], [5], [4, 6], [3], [7]] :: ·)) checked333)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [0, 5], [4, 6], [3], [7]] :: ·)) checked334)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [0, 5], [4, 6], [3, 7]] :: ·)) checked335)
      (rfl : ([] : List Schedule) = [])))))))

def out343 : List Schedule := [] ++ (out302.map ([[1, 2], [0, 4], [5], [3], [6], [7]] :: ·) ++
  out303.map ([[1, 2], [0], [4, 5], [3], [6], [7]] :: ·) ++
  out316.map ([[1], [2], [0, 4, 5], [3], [6], [7]] :: ·) ++
  out317.map ([[1, 2], [0], [4], [5], [3, 6], [7]] :: ·) ++
  out331.map ([[1], [2], [0, 4], [5], [3, 6], [7]] :: ·) ++
  out336.map ([[1], [2], [0], [4, 5], [3, 6], [7]] :: ·) ++
  out337.map ([[1, 2], [0, 4, 5], [3, 6], [7]] :: ·) ++
  out338.map ([[1], [2], [0, 4, 5], [3], [6, 7]] :: ·) ++
  out339.map ([[1, 2], [0, 4], [5], [3, 6, 7]] :: ·) ++
  out340.map ([[1, 2], [0], [4, 5], [3, 6, 7]] :: ·) ++
  out341.map ([[1], [2], [0, 4, 5], [3, 6, 7]] :: ·) ++
  out342.map ([[1, 2], [0, 4, 5], [3, 6, 7]] :: ·) ++ [])

theorem checked343 : fastSearch 7 12 [1, 2, 0, 4, 5, 3, 6, 7] = out343 :=
  (fastSearch_step 7 11 [1, 2, 0, 4, 5, 3, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 2, 0, 4, 5, 3, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 11 (afterEvent e)).map (e :: ·)) next343).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [0, 4], [5], [3], [6], [7]] :: ·)) checked302)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [0], [4, 5], [3], [6], [7]] :: ·)) checked303)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [0, 4, 5], [3], [6], [7]] :: ·)) checked316)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [0], [4], [5], [3, 6], [7]] :: ·)) checked317)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [0, 4], [5], [3, 6], [7]] :: ·)) checked331)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [0], [4, 5], [3, 6], [7]] :: ·)) checked336)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [0, 4, 5], [3, 6], [7]] :: ·)) checked337)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [0, 4, 5], [3], [6, 7]] :: ·)) checked338)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [0, 4], [5], [3, 6, 7]] :: ·)) checked339)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [0], [4, 5], [3, 6, 7]] :: ·)) checked340)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [0, 4, 5], [3, 6, 7]] :: ·)) checked341)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [0, 4, 5], [3, 6, 7]] :: ·)) checked342)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out354 : List Schedule := [] ++ (out344.map ([[4], [1, 5], [0, 2], [3], [6], [7]] :: ·) ++
  out345.map ([[4], [1, 5], [0], [2, 3], [6], [7]] :: ·) ++
  out346.map ([[4], [1], [5], [0, 2, 3], [6], [7]] :: ·) ++
  out347.map ([[4], [1, 5], [0], [2], [3, 6], [7]] :: ·) ++
  out319.map ([[4], [1], [5], [0, 2], [3, 6], [7]] :: ·) ++
  out348.map ([[4], [1], [5], [0], [2, 3, 6], [7]] :: ·) ++
  out349.map ([[4], [1], [5], [0, 2, 3], [6, 7]] :: ·) ++
  out350.map ([[4], [1, 5], [0, 2], [3, 6, 7]] :: ·) ++
  out351.map ([[4], [1, 5], [0], [2, 3, 6, 7]] :: ·) ++
  out352.map ([[4], [1], [5], [0, 2, 3, 6, 7]] :: ·) ++
  out353.map ([[4], [1, 5], [0, 2, 3, 6, 7]] :: ·) ++ [])

theorem checked354 : fastSearch 7 10 [4, 1, 5, 0, 2, 3, 6, 7] = out354 :=
  (fastSearch_step 7 9 [4, 1, 5, 0, 2, 3, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [4, 1, 5, 0, 2, 3, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 9 (afterEvent e)).map (e :: ·)) next354).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[4], [1, 5], [0, 2], [3], [6], [7]] :: ·)) checked344)
      (congrArg₂ List.append (congrArg (List.map ([[4], [1, 5], [0], [2, 3], [6], [7]] :: ·)) checked345)
      (congrArg₂ List.append (congrArg (List.map ([[4], [1], [5], [0, 2, 3], [6], [7]] :: ·)) checked346)
      (congrArg₂ List.append (congrArg (List.map ([[4], [1, 5], [0], [2], [3, 6], [7]] :: ·)) checked347)
      (congrArg₂ List.append (congrArg (List.map ([[4], [1], [5], [0, 2], [3, 6], [7]] :: ·)) checked319)
      (congrArg₂ List.append (congrArg (List.map ([[4], [1], [5], [0], [2, 3, 6], [7]] :: ·)) checked348)
      (congrArg₂ List.append (congrArg (List.map ([[4], [1], [5], [0, 2, 3], [6, 7]] :: ·)) checked349)
      (congrArg₂ List.append (congrArg (List.map ([[4], [1, 5], [0, 2], [3, 6, 7]] :: ·)) checked350)
      (congrArg₂ List.append (congrArg (List.map ([[4], [1, 5], [0], [2, 3, 6, 7]] :: ·)) checked351)
      (congrArg₂ List.append (congrArg (List.map ([[4], [1], [5], [0, 2, 3, 6, 7]] :: ·)) checked352)
      (congrArg₂ List.append (congrArg (List.map ([[4], [1, 5], [0, 2, 3, 6, 7]] :: ·)) checked353)
      (rfl : ([] : List Schedule) = []))))))))))))))

def out367 : List Schedule := [] ++ (out358.map ([[1, 4, 5], [0], [2], [6], [3], [7]] :: ·) ++
  out319.map ([[1, 4], [5], [0, 2], [6], [3], [7]] :: ·) ++
  out359.map ([[1], [4, 5], [0, 2], [6], [3], [7]] :: ·) ++
  out360.map ([[1, 4], [5], [0], [2, 6], [3], [7]] :: ·) ++
  out361.map ([[1], [4, 5], [0], [2, 6], [3], [7]] :: ·) ++
  out362.map ([[1], [4], [5], [0, 2, 6], [3], [7]] :: ·) ++
  out363.map ([[1, 4, 5], [0, 2, 6], [3], [7]] :: ·) ++
  out364.map ([[1, 4, 5], [0], [2], [6], [3, 7]] :: ·) ++
  out365.map ([[1], [4], [5], [0, 2, 6], [3, 7]] :: ·) ++
  out366.map ([[1, 4, 5], [0, 2, 6], [3, 7]] :: ·) ++ [])

theorem checked367 : fastSearch 7 10 [1, 4, 5, 0, 2, 6, 3, 7] = out367 :=
  (fastSearch_step 7 9 [1, 4, 5, 0, 2, 6, 3, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 4, 5, 0, 2, 6, 3, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 9 (afterEvent e)).map (e :: ·)) next367).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4, 5], [0], [2], [6], [3], [7]] :: ·)) checked358)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [5], [0, 2], [6], [3], [7]] :: ·)) checked319)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4, 5], [0, 2], [6], [3], [7]] :: ·)) checked359)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [5], [0], [2, 6], [3], [7]] :: ·)) checked360)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4, 5], [0], [2, 6], [3], [7]] :: ·)) checked361)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [5], [0, 2, 6], [3], [7]] :: ·)) checked362)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4, 5], [0, 2, 6], [3], [7]] :: ·)) checked363)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4, 5], [0], [2], [6], [3, 7]] :: ·)) checked364)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [5], [0, 2, 6], [3, 7]] :: ·)) checked365)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4, 5], [0, 2, 6], [3, 7]] :: ·)) checked366)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out375 : List Schedule := [] ++ (out354.map ([[1, 4], [0, 5], [2], [3], [6], [7]] :: ·) ++
  out355.map ([[1, 4], [0], [5], [2, 3], [6], [7]] :: ·) ++
  out356.map ([[1], [4], [0, 5], [2, 3], [6], [7]] :: ·) ++
  out357.map ([[1, 4], [0], [5], [2], [3, 6], [7]] :: ·) ++
  out367.map ([[1], [4], [0, 5], [2], [3, 6], [7]] :: ·) ++
  out368.map ([[1], [4], [0], [5], [2, 3, 6], [7]] :: ·) ++
  out369.map ([[1, 4], [0, 5], [2, 3, 6], [7]] :: ·) ++
  out370.map ([[1, 4], [0, 5], [2, 3], [6, 7]] :: ·) ++
  out371.map ([[1, 4], [0, 5], [2], [3, 6, 7]] :: ·) ++
  out372.map ([[1, 4], [0], [5], [2, 3, 6, 7]] :: ·) ++
  out373.map ([[1], [4], [0, 5], [2, 3, 6, 7]] :: ·) ++
  out374.map ([[1, 4], [0, 5], [2, 3, 6, 7]] :: ·) ++ [])

theorem checked375 : fastSearch 7 11 [1, 4, 0, 5, 2, 3, 6, 7] = out375 :=
  (fastSearch_step 7 10 [1, 4, 0, 5, 2, 3, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 4, 0, 5, 2, 3, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next375).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0, 5], [2], [3], [6], [7]] :: ·)) checked354)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0], [5], [2, 3], [6], [7]] :: ·)) checked355)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0, 5], [2, 3], [6], [7]] :: ·)) checked356)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0], [5], [2], [3, 6], [7]] :: ·)) checked357)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0, 5], [2], [3, 6], [7]] :: ·)) checked367)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0], [5], [2, 3, 6], [7]] :: ·)) checked368)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0, 5], [2, 3, 6], [7]] :: ·)) checked369)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0, 5], [2, 3], [6, 7]] :: ·)) checked370)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0, 5], [2], [3, 6, 7]] :: ·)) checked371)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0], [5], [2, 3, 6, 7]] :: ·)) checked372)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0, 5], [2, 3, 6, 7]] :: ·)) checked373)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0, 5], [2, 3, 6, 7]] :: ·)) checked374)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out385 : List Schedule := [] ++ (out376.map ([[1, 4], [0, 2], [5], [6], [3], [7]] :: ·) ++
  out357.map ([[1, 4], [0], [2, 5], [6], [3], [7]] :: ·) ++
  out377.map ([[1], [4], [0, 2, 5], [6], [3], [7]] :: ·) ++
  out378.map ([[1, 4], [0], [2], [5, 6], [3], [7]] :: ·) ++
  out325.map ([[1], [4], [0, 2], [5, 6], [3], [7]] :: ·) ++
  out379.map ([[1], [4], [0], [2, 5, 6], [3], [7]] :: ·) ++
  out380.map ([[1], [4], [0, 2, 5], [6], [3, 7]] :: ·) ++
  out381.map ([[1, 4], [0, 2], [5, 6], [3, 7]] :: ·) ++
  out382.map ([[1], [4], [0], [2, 5, 6], [3, 7]] :: ·) ++
  out383.map ([[1], [4], [0, 2, 5, 6], [3, 7]] :: ·) ++
  out384.map ([[1, 4], [0, 2, 5, 6], [3, 7]] :: ·) ++ [])

theorem checked385 : fastSearch 7 11 [1, 4, 0, 2, 5, 6, 3, 7] = out385 :=
  (fastSearch_step 7 10 [1, 4, 0, 2, 5, 6, 3, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 4, 0, 2, 5, 6, 3, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next385).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0, 2], [5], [6], [3], [7]] :: ·)) checked376)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0], [2, 5], [6], [3], [7]] :: ·)) checked357)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0, 2, 5], [6], [3], [7]] :: ·)) checked377)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0], [2], [5, 6], [3], [7]] :: ·)) checked378)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0, 2], [5, 6], [3], [7]] :: ·)) checked325)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0], [2, 5, 6], [3], [7]] :: ·)) checked379)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0, 2, 5], [6], [3, 7]] :: ·)) checked380)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0, 2], [5, 6], [3, 7]] :: ·)) checked381)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0], [2, 5, 6], [3, 7]] :: ·)) checked382)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0, 2, 5, 6], [3, 7]] :: ·)) checked383)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0, 2, 5, 6], [3, 7]] :: ·)) checked384)
      (rfl : ([] : List Schedule) = []))))))))))))))

def out398 : List Schedule := [] ++ (out360.map ([[1, 4], [0, 5], [6], [2], [3], [7]] :: ·) ++
  out387.map ([[1, 4], [0], [5, 6], [2], [3], [7]] :: ·) ++
  out388.map ([[1], [4], [0, 5, 6], [2], [3], [7]] :: ·) ++
  out389.map ([[1, 4], [0], [5], [6], [2, 3], [7]] :: ·) ++
  out390.map ([[1], [4], [0, 5], [6], [2, 3], [7]] :: ·) ++
  out391.map ([[1], [4], [0], [5, 6], [2, 3], [7]] :: ·) ++
  out392.map ([[1, 4], [0, 5, 6], [2, 3], [7]] :: ·) ++
  out393.map ([[1], [4], [0, 5, 6], [2], [3, 7]] :: ·) ++
  out394.map ([[1, 4], [0, 5], [6], [2, 3, 7]] :: ·) ++
  out395.map ([[1, 4], [0], [5, 6], [2, 3, 7]] :: ·) ++
  out396.map ([[1], [4], [0, 5, 6], [2, 3, 7]] :: ·) ++
  out397.map ([[1, 4], [0, 5, 6], [2, 3, 7]] :: ·) ++ [])

theorem checked398 : fastSearch 7 10 [1, 4, 0, 5, 6, 2, 3, 7] = out398 :=
  (fastSearch_step 7 9 [1, 4, 0, 5, 6, 2, 3, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 4, 0, 5, 6, 2, 3, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 9 (afterEvent e)).map (e :: ·)) next398).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0, 5], [6], [2], [3], [7]] :: ·)) checked360)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0], [5, 6], [2], [3], [7]] :: ·)) checked387)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0, 5, 6], [2], [3], [7]] :: ·)) checked388)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0], [5], [6], [2, 3], [7]] :: ·)) checked389)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0, 5], [6], [2, 3], [7]] :: ·)) checked390)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0], [5, 6], [2, 3], [7]] :: ·)) checked391)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0, 5, 6], [2, 3], [7]] :: ·)) checked392)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0, 5, 6], [2], [3, 7]] :: ·)) checked393)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0, 5], [6], [2, 3, 7]] :: ·)) checked394)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0], [5, 6], [2, 3, 7]] :: ·)) checked395)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0, 5, 6], [2, 3, 7]] :: ·)) checked396)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0, 5, 6], [2, 3, 7]] :: ·)) checked397)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out401 : List Schedule := [] ++ (out386.map ([[1], [0, 4, 5], [2], [6], [3], [7]] :: ·) ++
  out398.map ([[1], [0, 4], [5], [2, 6], [3], [7]] :: ·) ++
  out399.map ([[1], [0], [4, 5], [2, 6], [3], [7]] :: ·) ++
  out400.map ([[1], [0, 4, 5], [2], [6], [3, 7]] :: ·) ++ [])

theorem checked401 : fastSearch 7 11 [1, 0, 4, 5, 2, 6, 3, 7] = out401 :=
  (fastSearch_step 7 10 [1, 0, 4, 5, 2, 6, 3, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 4, 5, 2, 6, 3, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next401).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 4, 5], [2], [6], [3], [7]] :: ·)) checked386)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 4], [5], [2, 6], [3], [7]] :: ·)) checked398)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [4, 5], [2, 6], [3], [7]] :: ·)) checked399)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 4, 5], [2], [6], [3, 7]] :: ·)) checked400)
      (rfl : ([] : List Schedule) = [])))))))

def out403 : List Schedule := [] ++ (out375.map ([[1], [0, 4], [2, 5], [3], [6], [7]] :: ·) ++
  out385.map ([[1], [0, 4], [2], [5], [3, 6], [7]] :: ·) ++
  out401.map ([[1], [0], [4], [2, 5], [3, 6], [7]] :: ·) ++
  out402.map ([[1], [0, 4], [2, 5], [3, 6, 7]] :: ·) ++ [])

theorem checked403 : fastSearch 7 12 [1, 0, 4, 2, 5, 3, 6, 7] = out403 :=
  (fastSearch_step 7 11 [1, 0, 4, 2, 5, 3, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 4, 2, 5, 3, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 11 (afterEvent e)).map (e :: ·)) next403).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 4], [2, 5], [3], [6], [7]] :: ·)) checked375)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 4], [2], [5], [3, 6], [7]] :: ·)) checked385)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [4], [2, 5], [3, 6], [7]] :: ·)) checked401)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 4], [2, 5], [3, 6, 7]] :: ·)) checked402)
      (rfl : ([] : List Schedule) = [])))))))

def out408 : List Schedule := [] ++ (out404.map ([[2], [1, 4], [0, 3], [6], [5], [7]] :: ·) ++
  out405.map ([[2], [1, 4], [0], [3, 6], [5], [7]] :: ·) ++
  out406.map ([[2], [1], [4], [0, 3, 6], [5], [7]] :: ·) ++
  out407.map ([[2], [1], [4], [0, 3, 6], [5, 7]] :: ·) ++ [])

theorem checked408 : fastSearch 7 11 [2, 1, 4, 0, 3, 6, 5, 7] = out408 :=
  (fastSearch_step 7 10 [2, 1, 4, 0, 3, 6, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [2, 1, 4, 0, 3, 6, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next408).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1, 4], [0, 3], [6], [5], [7]] :: ·)) checked404)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1, 4], [0], [3, 6], [5], [7]] :: ·)) checked405)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1], [4], [0, 3, 6], [5], [7]] :: ·)) checked406)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1], [4], [0, 3, 6], [5, 7]] :: ·)) checked407)
      (rfl : ([] : List Schedule) = [])))))))

def out424 : List Schedule := [] ++ (out412.map ([[1, 4], [2, 6], [0], [3], [5], [7]] :: ·) ++
  out413.map ([[1, 4], [2], [6], [0, 3], [5], [7]] :: ·) ++
  out414.map ([[1], [4], [2, 6], [0, 3], [5], [7]] :: ·) ++
  out415.map ([[1, 4], [2], [6], [0], [3, 5], [7]] :: ·) ++
  out416.map ([[1], [4], [2, 6], [0], [3, 5], [7]] :: ·) ++
  out417.map ([[1], [4], [2], [6], [0, 3, 5], [7]] :: ·) ++
  out418.map ([[1, 4], [2, 6], [0, 3, 5], [7]] :: ·) ++
  out419.map ([[1, 4], [2, 6], [0, 3], [5, 7]] :: ·) ++
  out420.map ([[1, 4], [2, 6], [0], [3, 5, 7]] :: ·) ++
  out421.map ([[1, 4], [2], [6], [0, 3, 5, 7]] :: ·) ++
  out422.map ([[1], [4], [2, 6], [0, 3, 5, 7]] :: ·) ++
  out423.map ([[1, 4], [2, 6], [0, 3, 5, 7]] :: ·) ++ [])

theorem checked424 : fastSearch 7 10 [1, 4, 2, 6, 0, 3, 5, 7] = out424 :=
  (fastSearch_step 7 9 [1, 4, 2, 6, 0, 3, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 4, 2, 6, 0, 3, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 9 (afterEvent e)).map (e :: ·)) next424).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [2, 6], [0], [3], [5], [7]] :: ·)) checked412)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [2], [6], [0, 3], [5], [7]] :: ·)) checked413)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [2, 6], [0, 3], [5], [7]] :: ·)) checked414)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [2], [6], [0], [3, 5], [7]] :: ·)) checked415)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [2, 6], [0], [3, 5], [7]] :: ·)) checked416)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [2], [6], [0, 3, 5], [7]] :: ·)) checked417)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [2, 6], [0, 3, 5], [7]] :: ·)) checked418)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [2, 6], [0, 3], [5, 7]] :: ·)) checked419)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [2, 6], [0], [3, 5, 7]] :: ·)) checked420)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [2], [6], [0, 3, 5, 7]] :: ·)) checked421)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [2, 6], [0, 3, 5, 7]] :: ·)) checked422)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [2, 6], [0, 3, 5, 7]] :: ·)) checked423)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out436 : List Schedule := [] ++ (out425.map ([[1, 2, 4], [6], [0], [5], [3], [7]] :: ·) ++
  out426.map ([[1, 2], [4, 6], [0], [5], [3], [7]] :: ·) ++
  out427.map ([[1], [2, 4, 6], [0], [5], [3], [7]] :: ·) ++
  out428.map ([[1, 2], [4], [6], [0, 5], [3], [7]] :: ·) ++
  out429.map ([[1], [2, 4], [6], [0, 5], [3], [7]] :: ·) ++
  out430.map ([[1], [2], [4, 6], [0, 5], [3], [7]] :: ·) ++
  out431.map ([[1, 2, 4], [6], [0], [5], [3, 7]] :: ·) ++
  out432.map ([[1], [2, 4, 6], [0], [5], [3, 7]] :: ·) ++
  out433.map ([[1, 2, 4, 6], [0], [5], [3, 7]] :: ·) ++
  out434.map ([[1, 2], [4, 6], [0, 5], [3, 7]] :: ·) ++
  out435.map ([[1, 2, 4, 6], [0, 5], [3, 7]] :: ·) ++ [])

theorem checked436 : fastSearch 7 10 [1, 2, 4, 6, 0, 5, 3, 7] = out436 :=
  (fastSearch_step 7 9 [1, 2, 4, 6, 0, 5, 3, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 2, 4, 6, 0, 5, 3, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 9 (afterEvent e)).map (e :: ·)) next436).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2, 4], [6], [0], [5], [3], [7]] :: ·)) checked425)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [4, 6], [0], [5], [3], [7]] :: ·)) checked426)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2, 4, 6], [0], [5], [3], [7]] :: ·)) checked427)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [4], [6], [0, 5], [3], [7]] :: ·)) checked428)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2, 4], [6], [0, 5], [3], [7]] :: ·)) checked429)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [4, 6], [0, 5], [3], [7]] :: ·)) checked430)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2, 4], [6], [0], [5], [3, 7]] :: ·)) checked431)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2, 4, 6], [0], [5], [3, 7]] :: ·)) checked432)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2, 4, 6], [0], [5], [3, 7]] :: ·)) checked433)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [4, 6], [0, 5], [3, 7]] :: ·)) checked434)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2, 4, 6], [0, 5], [3, 7]] :: ·)) checked435)
      (rfl : ([] : List Schedule) = []))))))))))))))

def out443 : List Schedule := [] ++ (out410.map ([[1, 2, 4], [0], [6], [3], [5], [7]] :: ·) ++
  out411.map ([[1, 2], [4], [0, 6], [3], [5], [7]] :: ·) ++
  out424.map ([[1], [2, 4], [0, 6], [3], [5], [7]] :: ·) ++
  out324.map ([[1, 2], [4], [0], [6], [3, 5], [7]] :: ·) ++
  out325.map ([[1], [2, 4], [0], [6], [3, 5], [7]] :: ·) ++
  out436.map ([[1], [2], [4], [0, 6], [3, 5], [7]] :: ·) ++
  out437.map ([[1, 2, 4], [0, 6], [3, 5], [7]] :: ·) ++
  out438.map ([[1, 2, 4], [0], [6], [3], [5, 7]] :: ·) ++
  out439.map ([[1, 2, 4], [0], [6], [3, 5, 7]] :: ·) ++
  out440.map ([[1, 2], [4], [0, 6], [3, 5, 7]] :: ·) ++
  out441.map ([[1], [2, 4], [0, 6], [3, 5, 7]] :: ·) ++
  out442.map ([[1, 2, 4], [0, 6], [3, 5, 7]] :: ·) ++ [])

theorem checked443 : fastSearch 7 11 [1, 2, 4, 0, 6, 3, 5, 7] = out443 :=
  (fastSearch_step 7 10 [1, 2, 4, 0, 6, 3, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 2, 4, 0, 6, 3, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next443).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2, 4], [0], [6], [3], [5], [7]] :: ·)) checked410)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [4], [0, 6], [3], [5], [7]] :: ·)) checked411)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2, 4], [0, 6], [3], [5], [7]] :: ·)) checked424)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [4], [0], [6], [3, 5], [7]] :: ·)) checked324)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2, 4], [0], [6], [3, 5], [7]] :: ·)) checked325)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [4], [0, 6], [3, 5], [7]] :: ·)) checked436)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2, 4], [0, 6], [3, 5], [7]] :: ·)) checked437)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2, 4], [0], [6], [3], [5, 7]] :: ·)) checked438)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2, 4], [0], [6], [3, 5, 7]] :: ·)) checked439)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [4], [0, 6], [3, 5, 7]] :: ·)) checked440)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2, 4], [0, 6], [3, 5, 7]] :: ·)) checked441)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2, 4], [0, 6], [3, 5, 7]] :: ·)) checked442)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out445 : List Schedule := [] ++ (out408.map ([[1, 2], [0, 4], [3], [6], [5], [7]] :: ·) ++
  out409.map ([[1, 2], [0], [4], [3, 6], [5], [7]] :: ·) ++
  out443.map ([[1], [2], [0, 4], [3, 6], [5], [7]] :: ·) ++
  out444.map ([[1, 2], [0, 4], [3, 6], [5, 7]] :: ·) ++ [])

theorem checked445 : fastSearch 7 12 [1, 2, 0, 4, 3, 6, 5, 7] = out445 :=
  (fastSearch_step 7 11 [1, 2, 0, 4, 3, 6, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 2, 0, 4, 3, 6, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 11 (afterEvent e)).map (e :: ·)) next445).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [0, 4], [3], [6], [5], [7]] :: ·)) checked408)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [0], [4], [3, 6], [5], [7]] :: ·)) checked409)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [0, 4], [3, 6], [5], [7]] :: ·)) checked443)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [0, 4], [3, 6], [5, 7]] :: ·)) checked444)
      (rfl : ([] : List Schedule) = [])))))))

def out449 : List Schedule := [] ++ (out446.map ([[1, 4], [0, 3], [2], [6], [5], [7]] :: ·) ++
  out447.map ([[1, 4], [0], [3], [2, 6], [5], [7]] :: ·) ++
  out104.map ([[1], [4], [0, 3], [2, 6], [5], [7]] :: ·) ++
  out448.map ([[1, 4], [0, 3], [2, 6], [5, 7]] :: ·) ++ [])

theorem checked449 : fastSearch 7 11 [1, 4, 0, 3, 2, 6, 5, 7] = out449 :=
  (fastSearch_step 7 10 [1, 4, 0, 3, 2, 6, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 4, 0, 3, 2, 6, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next449).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0, 3], [2], [6], [5], [7]] :: ·)) checked446)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0], [3], [2, 6], [5], [7]] :: ·)) checked447)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0, 3], [2, 6], [5], [7]] :: ·)) checked104)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0, 3], [2, 6], [5, 7]] :: ·)) checked448)
      (rfl : ([] : List Schedule) = [])))))))

def out460 : List Schedule := [] ++ (out450.map ([[1, 4], [0, 2], [6], [3], [5], [7]] :: ·) ++
  out451.map ([[1, 4], [0], [2, 6], [3], [5], [7]] :: ·) ++
  out452.map ([[1], [4], [0, 2, 6], [3], [5], [7]] :: ·) ++
  out378.map ([[1, 4], [0], [2], [6], [3, 5], [7]] :: ·) ++
  out325.map ([[1], [4], [0, 2], [6], [3, 5], [7]] :: ·) ++
  out453.map ([[1], [4], [0], [2, 6], [3, 5], [7]] :: ·) ++
  out454.map ([[1, 4], [0, 2, 6], [3, 5], [7]] :: ·) ++
  out455.map ([[1], [4], [0, 2, 6], [3], [5, 7]] :: ·) ++
  out456.map ([[1, 4], [0, 2], [6], [3, 5, 7]] :: ·) ++
  out457.map ([[1, 4], [0], [2, 6], [3, 5, 7]] :: ·) ++
  out458.map ([[1], [4], [0, 2, 6], [3, 5, 7]] :: ·) ++
  out459.map ([[1, 4], [0, 2, 6], [3, 5, 7]] :: ·) ++ [])

theorem checked460 : fastSearch 7 11 [1, 4, 0, 2, 6, 3, 5, 7] = out460 :=
  (fastSearch_step 7 10 [1, 4, 0, 2, 6, 3, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 4, 0, 2, 6, 3, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next460).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0, 2], [6], [3], [5], [7]] :: ·)) checked450)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0], [2, 6], [3], [5], [7]] :: ·)) checked451)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0, 2, 6], [3], [5], [7]] :: ·)) checked452)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0], [2], [6], [3, 5], [7]] :: ·)) checked378)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0, 2], [6], [3, 5], [7]] :: ·)) checked325)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0], [2, 6], [3, 5], [7]] :: ·)) checked453)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0, 2, 6], [3, 5], [7]] :: ·)) checked454)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0, 2, 6], [3], [5, 7]] :: ·)) checked455)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0, 2], [6], [3, 5, 7]] :: ·)) checked456)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0], [2, 6], [3, 5, 7]] :: ·)) checked457)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0, 2, 6], [3, 5, 7]] :: ·)) checked458)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0, 2, 6], [3, 5, 7]] :: ·)) checked459)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out463 : List Schedule := [] ++ (out449.map ([[1], [0, 4], [2, 3], [6], [5], [7]] :: ·) ++
  out460.map ([[1], [0, 4], [2], [3, 6], [5], [7]] :: ·) ++
  out461.map ([[1], [0], [4], [2, 3, 6], [5], [7]] :: ·) ++
  out462.map ([[1], [0], [4], [2, 3, 6], [5, 7]] :: ·) ++ [])

theorem checked463 : fastSearch 7 12 [1, 0, 4, 2, 3, 6, 5, 7] = out463 :=
  (fastSearch_step 7 11 [1, 0, 4, 2, 3, 6, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 4, 2, 3, 6, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 11 (afterEvent e)).map (e :: ·)) next463).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 4], [2, 3], [6], [5], [7]] :: ·)) checked449)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 4], [2], [3, 6], [5], [7]] :: ·)) checked460)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [4], [2, 3, 6], [5], [7]] :: ·)) checked461)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [4], [2, 3, 6], [5, 7]] :: ·)) checked462)
      (rfl : ([] : List Schedule) = [])))))))

def out471 : List Schedule := [] ++ (out285.map ([[1], [0, 2, 4], [3], [5], [6], [7]] :: ·) ++
  out343.map ([[1], [0, 2], [4], [3, 5], [6], [7]] :: ·) ++
  out403.map ([[1], [0], [2, 4], [3, 5], [6], [7]] :: ·) ++
  out445.map ([[1], [0, 2], [4], [3], [5, 6], [7]] :: ·) ++
  out463.map ([[1], [0], [2, 4], [3], [5, 6], [7]] :: ·) ++
  out464.map ([[1], [0], [2], [4], [3, 5, 6], [7]] :: ·) ++
  out465.map ([[1], [0, 2, 4], [3, 5, 6], [7]] :: ·) ++
  out466.map ([[1], [0, 2, 4], [3], [5], [6, 7]] :: ·) ++
  out467.map ([[1], [0, 2, 4], [3], [5, 6, 7]] :: ·) ++
  out468.map ([[1], [0, 2], [4], [3, 5, 6, 7]] :: ·) ++
  out469.map ([[1], [0], [2, 4], [3, 5, 6, 7]] :: ·) ++
  out470.map ([[1], [0, 2, 4], [3, 5, 6, 7]] :: ·) ++ [])

theorem checked471 : fastSearch 7 13 [1, 0, 2, 4, 3, 5, 6, 7] = out471 :=
  (fastSearch_step 7 12 [1, 0, 2, 4, 3, 5, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 2, 4, 3, 5, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 12 (afterEvent e)).map (e :: ·)) next471).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2, 4], [3], [5], [6], [7]] :: ·)) checked285)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2], [4], [3, 5], [6], [7]] :: ·)) checked343)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [2, 4], [3, 5], [6], [7]] :: ·)) checked403)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2], [4], [3], [5, 6], [7]] :: ·)) checked445)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [2, 4], [3], [5, 6], [7]] :: ·)) checked463)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [2], [4], [3, 5, 6], [7]] :: ·)) checked464)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2, 4], [3, 5, 6], [7]] :: ·)) checked465)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2, 4], [3], [5], [6, 7]] :: ·)) checked466)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2, 4], [3], [5, 6, 7]] :: ·)) checked467)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2], [4], [3, 5, 6, 7]] :: ·)) checked468)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [2, 4], [3, 5, 6, 7]] :: ·)) checked469)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2, 4], [3, 5, 6, 7]] :: ·)) checked470)
      (rfl : ([] : List Schedule) = [])))))))))))))))

end MarkedDeterminantCoverage7
