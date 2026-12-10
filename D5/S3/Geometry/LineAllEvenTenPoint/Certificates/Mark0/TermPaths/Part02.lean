/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/TermPaths/Part02
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/TermPaths/Part02.checked239
   digest: Combine exact sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.TermPaths.Part01

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

def out239 : List Schedule := [] ++ (out235.map ([[0], [1, 4], [3, 6], [5], [2], [7]] :: ·) ++
  out236.map ([[0], [1, 4], [3], [6], [5], [2, 7]] :: ·) ++
  out237.map ([[0], [1], [4], [3, 6], [5], [2, 7]] :: ·) ++
  out238.map ([[0, 1, 4], [3, 6], [5], [2, 7]] :: ·) ++ [])

theorem checked239 : fastSearch 0 12 [0, 1, 4, 3, 6, 5, 2, 7] = out239 :=
  (fastSearch_step 0 11 [0, 1, 4, 3, 6, 5, 2, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 4, 3, 6, 5, 2, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 11 (afterEvent e)).map (e :: ·)) next239).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4], [3, 6], [5], [2], [7]] :: ·)) checked235)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4], [3], [6], [5], [2, 7]] :: ·)) checked236)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4], [3, 6], [5], [2, 7]] :: ·)) checked237)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [3, 6], [5], [2, 7]] :: ·)) checked238)
      (rfl : ([] : List Schedule) = [])))))))

def out245 : List Schedule := [] ++ (out223.map ([[0], [4], [1, 3], [2, 5], [7], [6]] :: ·) ++
  out242.map ([[0], [4], [1, 3], [2], [5, 7], [6]] :: ·) ++
  out243.map ([[0], [4], [1], [3], [2, 5, 7], [6]] :: ·) ++
  out244.map ([[0, 4], [1], [3], [2, 5, 7], [6]] :: ·) ++ [])

theorem checked245 : fastSearch 0 12 [0, 4, 1, 3, 2, 5, 7, 6] = out245 :=
  (fastSearch_step 0 11 [0, 4, 1, 3, 2, 5, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 4, 1, 3, 2, 5, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 11 (afterEvent e)).map (e :: ·)) next245).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [1, 3], [2, 5], [7], [6]] :: ·)) checked223)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [1, 3], [2], [5, 7], [6]] :: ·)) checked242)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [1], [3], [2, 5, 7], [6]] :: ·)) checked243)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [1], [3], [2, 5, 7], [6]] :: ·)) checked244)
      (rfl : ([] : List Schedule) = [])))))))

def out259 : List Schedule := [] ++ (out247.map ([[0], [1, 4, 5], [3], [7], [2], [6]] :: ·) ++
  out248.map ([[0], [1, 4], [5], [3, 7], [2], [6]] :: ·) ++
  out249.map ([[0], [1], [4, 5], [3, 7], [2], [6]] :: ·) ++
  out250.map ([[0, 1, 4, 5], [3, 7], [2], [6]] :: ·) ++
  out251.map ([[0], [1, 4], [5], [3], [7], [2, 6]] :: ·) ++
  out252.map ([[0], [1], [4, 5], [3], [7], [2, 6]] :: ·) ++
  out253.map ([[0, 1, 4, 5], [3], [7], [2, 6]] :: ·) ++
  out254.map ([[0], [1], [4], [5], [3, 7], [2, 6]] :: ·) ++
  out255.map ([[0, 1, 4], [5], [3, 7], [2, 6]] :: ·) ++
  out256.map ([[0, 1], [4, 5], [3, 7], [2, 6]] :: ·) ++
  out257.map ([[0], [1, 4, 5], [3, 7], [2, 6]] :: ·) ++
  out258.map ([[0, 1, 4, 5], [3, 7], [2, 6]] :: ·) ++ [])

theorem checked259 : fastSearch 0 11 [0, 1, 4, 5, 3, 7, 2, 6] = out259 :=
  (fastSearch_step 0 10 [0, 1, 4, 5, 3, 7, 2, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 4, 5, 3, 7, 2, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next259).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4, 5], [3], [7], [2], [6]] :: ·)) checked247)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4], [5], [3, 7], [2], [6]] :: ·)) checked248)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4, 5], [3, 7], [2], [6]] :: ·)) checked249)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4, 5], [3, 7], [2], [6]] :: ·)) checked250)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4], [5], [3], [7], [2, 6]] :: ·)) checked251)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4, 5], [3], [7], [2, 6]] :: ·)) checked252)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4, 5], [3], [7], [2, 6]] :: ·)) checked253)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4], [5], [3, 7], [2, 6]] :: ·)) checked254)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [5], [3, 7], [2, 6]] :: ·)) checked255)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [4, 5], [3, 7], [2, 6]] :: ·)) checked256)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4, 5], [3, 7], [2, 6]] :: ·)) checked257)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4, 5], [3, 7], [2, 6]] :: ·)) checked258)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out261 : List Schedule := [] ++ (out224.map ([[0], [1, 4], [3, 5], [2], [7], [6]] :: ·) ++
  out246.map ([[0], [1, 4], [3], [5], [2, 7], [6]] :: ·) ++
  out259.map ([[0], [1], [4], [3, 5], [2, 7], [6]] :: ·) ++
  out260.map ([[0, 1, 4], [3, 5], [2, 7], [6]] :: ·) ++ [])

theorem checked261 : fastSearch 0 12 [0, 1, 4, 3, 5, 2, 7, 6] = out261 :=
  (fastSearch_step 0 11 [0, 1, 4, 3, 5, 2, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 4, 3, 5, 2, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 11 (afterEvent e)).map (e :: ·)) next261).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4], [3, 5], [2], [7], [6]] :: ·)) checked224)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4], [3], [5], [2, 7], [6]] :: ·)) checked246)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4], [3, 5], [2, 7], [6]] :: ·)) checked259)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [3, 5], [2, 7], [6]] :: ·)) checked260)
      (rfl : ([] : List Schedule) = [])))))))

def out268 : List Schedule := [] ++ (out229.map ([[0], [1, 4], [3], [2, 5], [6], [7]] :: ·) ++
  out234.map ([[0], [1, 4], [3], [2], [5, 6], [7]] :: ·) ++
  out239.map ([[0], [1], [4], [3], [2, 5, 6], [7]] :: ·) ++
  out240.map ([[0, 1], [4], [3], [2, 5, 6], [7]] :: ·) ++
  out241.map ([[0, 1, 4], [3], [2, 5, 6], [7]] :: ·) ++
  out245.map ([[0], [1, 4], [3], [2], [5], [6, 7]] :: ·) ++
  out261.map ([[0], [1], [4], [3], [2, 5], [6, 7]] :: ·) ++
  out262.map ([[0, 1, 4], [3], [2, 5], [6, 7]] :: ·) ++
  out263.map ([[0], [1], [4], [3], [2], [5, 6, 7]] :: ·) ++
  out264.map ([[0, 1], [4], [3], [2], [5, 6, 7]] :: ·) ++
  out265.map ([[0, 1, 4], [3], [2], [5, 6, 7]] :: ·) ++
  out266.map ([[0, 1], [4], [3], [2, 5, 6, 7]] :: ·) ++
  out267.map ([[0, 1, 4], [3], [2, 5, 6, 7]] :: ·) ++ [])

theorem checked268 : fastSearch 0 13 [0, 1, 4, 3, 2, 5, 6, 7] = out268 :=
  (fastSearch_step 0 12 [0, 1, 4, 3, 2, 5, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 4, 3, 2, 5, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 12 (afterEvent e)).map (e :: ·)) next268).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4], [3], [2, 5], [6], [7]] :: ·)) checked229)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4], [3], [2], [5, 6], [7]] :: ·)) checked234)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4], [3], [2, 5, 6], [7]] :: ·)) checked239)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [4], [3], [2, 5, 6], [7]] :: ·)) checked240)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [3], [2, 5, 6], [7]] :: ·)) checked241)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4], [3], [2], [5], [6, 7]] :: ·)) checked245)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4], [3], [2, 5], [6, 7]] :: ·)) checked261)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [3], [2, 5], [6, 7]] :: ·)) checked262)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4], [3], [2], [5, 6, 7]] :: ·)) checked263)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [4], [3], [2], [5, 6, 7]] :: ·)) checked264)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [3], [2], [5, 6, 7]] :: ·)) checked265)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [4], [3], [2, 5, 6, 7]] :: ·)) checked266)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [3], [2, 5, 6, 7]] :: ·)) checked267)
      (rfl : ([] : List Schedule) = []))))))))))))))))

def out284 : List Schedule := [] ++ (out271.map ([[0], [2, 5], [3], [1, 4], [6], [7]] :: ·) ++
  out272.map ([[0], [2, 5], [3], [1], [4, 6], [7]] :: ·) ++
  out273.map ([[0], [2], [5], [3], [1, 4, 6], [7]] :: ·) ++
  out274.map ([[0, 2], [5], [3], [1, 4, 6], [7]] :: ·) ++
  out275.map ([[0, 2, 5], [3], [1, 4, 6], [7]] :: ·) ++
  out276.map ([[0], [2, 5], [3], [1], [4], [6, 7]] :: ·) ++
  out277.map ([[0], [2], [5], [3], [1, 4], [6, 7]] :: ·) ++
  out278.map ([[0, 2, 5], [3], [1, 4], [6, 7]] :: ·) ++
  out279.map ([[0], [2], [5], [3], [1], [4, 6, 7]] :: ·) ++
  out280.map ([[0, 2], [5], [3], [1], [4, 6, 7]] :: ·) ++
  out281.map ([[0, 2, 5], [3], [1], [4, 6, 7]] :: ·) ++
  out282.map ([[0, 2], [5], [3], [1, 4, 6, 7]] :: ·) ++
  out283.map ([[0, 2, 5], [3], [1, 4, 6, 7]] :: ·) ++ [])

theorem checked284 : fastSearch 0 12 [0, 2, 5, 3, 1, 4, 6, 7] = out284 :=
  (fastSearch_step 0 11 [0, 2, 5, 3, 1, 4, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 5, 3, 1, 4, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 11 (afterEvent e)).map (e :: ·)) next284).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 5], [3], [1, 4], [6], [7]] :: ·)) checked271)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 5], [3], [1], [4, 6], [7]] :: ·)) checked272)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [5], [3], [1, 4, 6], [7]] :: ·)) checked273)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [5], [3], [1, 4, 6], [7]] :: ·)) checked274)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 5], [3], [1, 4, 6], [7]] :: ·)) checked275)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 5], [3], [1], [4], [6, 7]] :: ·)) checked276)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [5], [3], [1, 4], [6, 7]] :: ·)) checked277)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 5], [3], [1, 4], [6, 7]] :: ·)) checked278)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [5], [3], [1], [4, 6, 7]] :: ·)) checked279)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [5], [3], [1], [4, 6, 7]] :: ·)) checked280)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 5], [3], [1], [4, 6, 7]] :: ·)) checked281)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [5], [3], [1, 4, 6, 7]] :: ·)) checked282)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 5], [3], [1, 4, 6, 7]] :: ·)) checked283)
      (rfl : ([] : List Schedule) = []))))))))))))))))

def out290 : List Schedule := [] ++ (out286.map ([[0], [3], [2, 5], [1, 6], [4], [7]] :: ·) ++
  out287.map ([[0], [3], [2, 5], [1], [6], [4, 7]] :: ·) ++
  out288.map ([[0], [3], [2], [5], [1, 6], [4, 7]] :: ·) ++
  out289.map ([[0, 3], [2, 5], [1, 6], [4, 7]] :: ·) ++ [])

theorem checked290 : fastSearch 0 11 [0, 3, 2, 5, 1, 6, 4, 7] = out290 :=
  (fastSearch_step 0 10 [0, 3, 2, 5, 1, 6, 4, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 3, 2, 5, 1, 6, 4, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next290).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [2, 5], [1, 6], [4], [7]] :: ·)) checked286)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [2, 5], [1], [6], [4, 7]] :: ·)) checked287)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [2], [5], [1, 6], [4, 7]] :: ·)) checked288)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [2, 5], [1, 6], [4, 7]] :: ·)) checked289)
      (rfl : ([] : List Schedule) = [])))))))

def out304 : List Schedule := [] ++ (out292.map ([[0], [2, 3, 6], [5], [1], [4], [7]] :: ·) ++
  out293.map ([[0], [2, 3], [6], [5], [1, 4], [7]] :: ·) ++
  out294.map ([[0], [2], [3, 6], [5], [1, 4], [7]] :: ·) ++
  out295.map ([[0, 2, 3, 6], [5], [1, 4], [7]] :: ·) ++
  out296.map ([[0], [2, 3], [6], [5], [1], [4, 7]] :: ·) ++
  out297.map ([[0], [2], [3, 6], [5], [1], [4, 7]] :: ·) ++
  out298.map ([[0, 2, 3, 6], [5], [1], [4, 7]] :: ·) ++
  out299.map ([[0], [2], [3], [6], [5], [1, 4, 7]] :: ·) ++
  out300.map ([[0, 2], [3], [6], [5], [1, 4, 7]] :: ·) ++
  out301.map ([[0, 2, 3], [6], [5], [1, 4, 7]] :: ·) ++
  out302.map ([[0], [2, 3, 6], [5], [1, 4, 7]] :: ·) ++
  out303.map ([[0, 2, 3, 6], [5], [1, 4, 7]] :: ·) ++ [])

theorem checked304 : fastSearch 0 11 [0, 2, 3, 6, 5, 1, 4, 7] = out304 :=
  (fastSearch_step 0 10 [0, 2, 3, 6, 5, 1, 4, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 3, 6, 5, 1, 4, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next304).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 3, 6], [5], [1], [4], [7]] :: ·)) checked292)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 3], [6], [5], [1, 4], [7]] :: ·)) checked293)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [3, 6], [5], [1, 4], [7]] :: ·)) checked294)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 3, 6], [5], [1, 4], [7]] :: ·)) checked295)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 3], [6], [5], [1], [4, 7]] :: ·)) checked296)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [3, 6], [5], [1], [4, 7]] :: ·)) checked297)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 3, 6], [5], [1], [4, 7]] :: ·)) checked298)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [3], [6], [5], [1, 4, 7]] :: ·)) checked299)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [3], [6], [5], [1, 4, 7]] :: ·)) checked300)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 3], [6], [5], [1, 4, 7]] :: ·)) checked301)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 3, 6], [5], [1, 4, 7]] :: ·)) checked302)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 3, 6], [5], [1, 4, 7]] :: ·)) checked303)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out313 : List Schedule := [] ++ (out309.map ([[0], [2, 5], [3, 6], [1], [7], [4]] :: ·) ++
  out310.map ([[0], [2, 5], [3], [6], [1, 7], [4]] :: ·) ++
  out311.map ([[0], [2], [5], [3, 6], [1, 7], [4]] :: ·) ++
  out312.map ([[0, 2, 5], [3, 6], [1, 7], [4]] :: ·) ++ [])

theorem checked313 : fastSearch 0 10 [0, 2, 5, 3, 6, 1, 7, 4] = out313 :=
  (fastSearch_step 0 9 [0, 2, 5, 3, 6, 1, 7, 4]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 5, 3, 6, 1, 7, 4] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 9 (afterEvent e)).map (e :: ·)) next313).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 5], [3, 6], [1], [7], [4]] :: ·)) checked309)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 5], [3], [6], [1, 7], [4]] :: ·)) checked310)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [5], [3, 6], [1, 7], [4]] :: ·)) checked311)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 5], [3, 6], [1, 7], [4]] :: ·)) checked312)
      (rfl : ([] : List Schedule) = [])))))))

def out323 : List Schedule := [] ++ (out308.map ([[0], [2, 3, 5], [1], [6], [7], [4]] :: ·) ++
  out288.map ([[0], [2, 3], [5], [1, 6], [7], [4]] :: ·) ++
  out313.map ([[0], [2], [3, 5], [1, 6], [7], [4]] :: ·) ++
  out314.map ([[0, 2, 3, 5], [1, 6], [7], [4]] :: ·) ++
  out315.map ([[0], [2, 3], [5], [1], [6, 7], [4]] :: ·) ++
  out316.map ([[0], [2], [3, 5], [1], [6, 7], [4]] :: ·) ++
  out317.map ([[0, 2, 3, 5], [1], [6, 7], [4]] :: ·) ++
  out318.map ([[0], [2], [3], [5], [1, 6, 7], [4]] :: ·) ++
  out319.map ([[0, 2], [3], [5], [1, 6, 7], [4]] :: ·) ++
  out320.map ([[0, 2, 3], [5], [1, 6, 7], [4]] :: ·) ++
  out321.map ([[0], [2, 3, 5], [1, 6, 7], [4]] :: ·) ++
  out322.map ([[0, 2, 3, 5], [1, 6, 7], [4]] :: ·) ++ [])

theorem checked323 : fastSearch 0 11 [0, 2, 3, 5, 1, 6, 7, 4] = out323 :=
  (fastSearch_step 0 10 [0, 2, 3, 5, 1, 6, 7, 4]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 3, 5, 1, 6, 7, 4] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next323).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 3, 5], [1], [6], [7], [4]] :: ·)) checked308)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 3], [5], [1, 6], [7], [4]] :: ·)) checked288)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [3, 5], [1, 6], [7], [4]] :: ·)) checked313)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 3, 5], [1, 6], [7], [4]] :: ·)) checked314)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 3], [5], [1], [6, 7], [4]] :: ·)) checked315)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [3, 5], [1], [6, 7], [4]] :: ·)) checked316)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 3, 5], [1], [6, 7], [4]] :: ·)) checked317)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [3], [5], [1, 6, 7], [4]] :: ·)) checked318)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [3], [5], [1, 6, 7], [4]] :: ·)) checked319)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 3], [5], [1, 6, 7], [4]] :: ·)) checked320)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 3, 5], [1, 6, 7], [4]] :: ·)) checked321)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 3, 5], [1, 6, 7], [4]] :: ·)) checked322)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out329 : List Schedule := [] ++ (out290.map ([[0], [2, 3], [1, 5], [6], [4], [7]] :: ·) ++
  out291.map ([[0], [2, 3], [1], [5, 6], [4], [7]] :: ·) ++
  out304.map ([[0], [2], [3], [1, 5, 6], [4], [7]] :: ·) ++
  out305.map ([[0, 2], [3], [1, 5, 6], [4], [7]] :: ·) ++
  out306.map ([[0, 2, 3], [1, 5, 6], [4], [7]] :: ·) ++
  out307.map ([[0], [2, 3], [1], [5], [6], [4, 7]] :: ·) ++
  out323.map ([[0], [2], [3], [1, 5], [6], [4, 7]] :: ·) ++
  out324.map ([[0, 2, 3], [1, 5], [6], [4, 7]] :: ·) ++
  out325.map ([[0], [2], [3], [1], [5, 6], [4, 7]] :: ·) ++
  out326.map ([[0, 2, 3], [1], [5, 6], [4, 7]] :: ·) ++
  out327.map ([[0], [2, 3], [1, 5, 6], [4, 7]] :: ·) ++
  out328.map ([[0, 2, 3], [1, 5, 6], [4, 7]] :: ·) ++ [])

theorem checked329 : fastSearch 0 12 [0, 2, 3, 1, 5, 6, 4, 7] = out329 :=
  (fastSearch_step 0 11 [0, 2, 3, 1, 5, 6, 4, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 3, 1, 5, 6, 4, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 11 (afterEvent e)).map (e :: ·)) next329).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 3], [1, 5], [6], [4], [7]] :: ·)) checked290)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 3], [1], [5, 6], [4], [7]] :: ·)) checked291)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [3], [1, 5, 6], [4], [7]] :: ·)) checked304)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [3], [1, 5, 6], [4], [7]] :: ·)) checked305)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 3], [1, 5, 6], [4], [7]] :: ·)) checked306)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 3], [1], [5], [6], [4, 7]] :: ·)) checked307)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [3], [1, 5], [6], [4, 7]] :: ·)) checked323)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 3], [1, 5], [6], [4, 7]] :: ·)) checked324)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [3], [1], [5, 6], [4, 7]] :: ·)) checked325)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 3], [1], [5, 6], [4, 7]] :: ·)) checked326)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 3], [1, 5, 6], [4, 7]] :: ·)) checked327)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 3], [1, 5, 6], [4, 7]] :: ·)) checked328)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out340 : List Schedule := [] ++ (out330.map ([[0], [5], [2, 6], [1, 3], [4], [7]] :: ·) ++
  out331.map ([[0], [5], [2, 6], [1], [3, 4], [7]] :: ·) ++
  out332.map ([[0], [5], [2], [6], [1, 3, 4], [7]] :: ·) ++
  out333.map ([[0, 5], [2], [6], [1, 3, 4], [7]] :: ·) ++
  out334.map ([[0], [5], [2, 6], [1], [3], [4, 7]] :: ·) ++
  out309.map ([[0], [5], [2], [6], [1, 3], [4, 7]] :: ·) ++
  out335.map ([[0, 5], [2, 6], [1, 3], [4, 7]] :: ·) ++
  out336.map ([[0], [5], [2], [6], [1], [3, 4, 7]] :: ·) ++
  out337.map ([[0, 5], [2], [6], [1], [3, 4, 7]] :: ·) ++
  out338.map ([[0, 5], [2], [6], [1, 3, 4, 7]] :: ·) ++
  out339.map ([[0, 5], [2, 6], [1, 3, 4, 7]] :: ·) ++ [])

theorem checked340 : fastSearch 0 10 [0, 5, 2, 6, 1, 3, 4, 7] = out340 :=
  (fastSearch_step 0 9 [0, 5, 2, 6, 1, 3, 4, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 5, 2, 6, 1, 3, 4, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 9 (afterEvent e)).map (e :: ·)) next340).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [5], [2, 6], [1, 3], [4], [7]] :: ·)) checked330)
      (congrArg₂ List.append (congrArg (List.map ([[0], [5], [2, 6], [1], [3, 4], [7]] :: ·)) checked331)
      (congrArg₂ List.append (congrArg (List.map ([[0], [5], [2], [6], [1, 3, 4], [7]] :: ·)) checked332)
      (congrArg₂ List.append (congrArg (List.map ([[0, 5], [2], [6], [1, 3, 4], [7]] :: ·)) checked333)
      (congrArg₂ List.append (congrArg (List.map ([[0], [5], [2, 6], [1], [3], [4, 7]] :: ·)) checked334)
      (congrArg₂ List.append (congrArg (List.map ([[0], [5], [2], [6], [1, 3], [4, 7]] :: ·)) checked309)
      (congrArg₂ List.append (congrArg (List.map ([[0, 5], [2, 6], [1, 3], [4, 7]] :: ·)) checked335)
      (congrArg₂ List.append (congrArg (List.map ([[0], [5], [2], [6], [1], [3, 4, 7]] :: ·)) checked336)
      (congrArg₂ List.append (congrArg (List.map ([[0, 5], [2], [6], [1], [3, 4, 7]] :: ·)) checked337)
      (congrArg₂ List.append (congrArg (List.map ([[0, 5], [2], [6], [1, 3, 4, 7]] :: ·)) checked338)
      (congrArg₂ List.append (congrArg (List.map ([[0, 5], [2, 6], [1, 3, 4, 7]] :: ·)) checked339)
      (rfl : ([] : List Schedule) = []))))))))))))))

def out356 : List Schedule := [] ++ (out345.map ([[0], [2, 5, 6], [1], [3], [7], [4]] :: ·) ++
  out309.map ([[0], [2, 5], [6], [1, 3], [7], [4]] :: ·) ++
  out346.map ([[0], [2], [5, 6], [1, 3], [7], [4]] :: ·) ++
  out347.map ([[0, 2, 5, 6], [1, 3], [7], [4]] :: ·) ++
  out348.map ([[0], [2, 5], [6], [1], [3, 7], [4]] :: ·) ++
  out349.map ([[0], [2], [5, 6], [1], [3, 7], [4]] :: ·) ++
  out350.map ([[0, 2, 5, 6], [1], [3, 7], [4]] :: ·) ++
  out351.map ([[0], [2], [5], [6], [1, 3, 7], [4]] :: ·) ++
  out352.map ([[0, 2], [5], [6], [1, 3, 7], [4]] :: ·) ++
  out353.map ([[0, 2, 5], [6], [1, 3, 7], [4]] :: ·) ++
  out354.map ([[0], [2, 5, 6], [1, 3, 7], [4]] :: ·) ++
  out355.map ([[0, 2, 5, 6], [1, 3, 7], [4]] :: ·) ++ [])

theorem checked356 : fastSearch 0 10 [0, 2, 5, 6, 1, 3, 7, 4] = out356 :=
  (fastSearch_step 0 9 [0, 2, 5, 6, 1, 3, 7, 4]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 5, 6, 1, 3, 7, 4] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 9 (afterEvent e)).map (e :: ·)) next356).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 5, 6], [1], [3], [7], [4]] :: ·)) checked345)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 5], [6], [1, 3], [7], [4]] :: ·)) checked309)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [5, 6], [1, 3], [7], [4]] :: ·)) checked346)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 5, 6], [1, 3], [7], [4]] :: ·)) checked347)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 5], [6], [1], [3, 7], [4]] :: ·)) checked348)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [5, 6], [1], [3, 7], [4]] :: ·)) checked349)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 5, 6], [1], [3, 7], [4]] :: ·)) checked350)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [5], [6], [1, 3, 7], [4]] :: ·)) checked351)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [5], [6], [1, 3, 7], [4]] :: ·)) checked352)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 5], [6], [1, 3, 7], [4]] :: ·)) checked353)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 5, 6], [1, 3, 7], [4]] :: ·)) checked354)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 5, 6], [1, 3, 7], [4]] :: ·)) checked355)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out363 : List Schedule := [] ++ (out340.map ([[0], [2, 5], [1, 6], [3], [4], [7]] :: ·) ++
  out341.map ([[0], [2, 5], [1], [6], [3, 4], [7]] :: ·) ++
  out342.map ([[0], [2], [5], [1, 6], [3, 4], [7]] :: ·) ++
  out343.map ([[0, 2, 5], [1, 6], [3, 4], [7]] :: ·) ++
  out344.map ([[0], [2, 5], [1], [6], [3], [4, 7]] :: ·) ++
  out356.map ([[0], [2], [5], [1, 6], [3], [4, 7]] :: ·) ++
  out357.map ([[0, 2, 5], [1, 6], [3], [4, 7]] :: ·) ++
  out358.map ([[0], [2], [5], [1], [6], [3, 4, 7]] :: ·) ++
  out359.map ([[0, 2], [5], [1], [6], [3, 4, 7]] :: ·) ++
  out360.map ([[0, 2, 5], [1], [6], [3, 4, 7]] :: ·) ++
  out361.map ([[0], [2, 5], [1, 6], [3, 4, 7]] :: ·) ++
  out362.map ([[0, 2, 5], [1, 6], [3, 4, 7]] :: ·) ++ [])

theorem checked363 : fastSearch 0 11 [0, 2, 5, 1, 6, 3, 4, 7] = out363 :=
  (fastSearch_step 0 10 [0, 2, 5, 1, 6, 3, 4, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 5, 1, 6, 3, 4, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next363).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 5], [1, 6], [3], [4], [7]] :: ·)) checked340)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 5], [1], [6], [3, 4], [7]] :: ·)) checked341)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [5], [1, 6], [3, 4], [7]] :: ·)) checked342)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 5], [1, 6], [3, 4], [7]] :: ·)) checked343)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 5], [1], [6], [3], [4, 7]] :: ·)) checked344)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [5], [1, 6], [3], [4, 7]] :: ·)) checked356)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 5], [1, 6], [3], [4, 7]] :: ·)) checked357)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [5], [1], [6], [3, 4, 7]] :: ·)) checked358)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [5], [1], [6], [3, 4, 7]] :: ·)) checked359)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 5], [1], [6], [3, 4, 7]] :: ·)) checked360)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 5], [1, 6], [3, 4, 7]] :: ·)) checked361)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 5], [1, 6], [3, 4, 7]] :: ·)) checked362)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out375 : List Schedule := [] ++ (out364.map ([[0], [2, 5], [1, 3], [6], [7], [4]] :: ·) ++
  out344.map ([[0], [2, 5], [1], [3, 6], [7], [4]] :: ·) ++
  out365.map ([[0], [2], [5], [1, 3, 6], [7], [4]] :: ·) ++
  out366.map ([[0, 2], [5], [1, 3, 6], [7], [4]] :: ·) ++
  out367.map ([[0, 2, 5], [1, 3, 6], [7], [4]] :: ·) ++
  out368.map ([[0], [2, 5], [1], [3], [6, 7], [4]] :: ·) ++
  out316.map ([[0], [2], [5], [1, 3], [6, 7], [4]] :: ·) ++
  out369.map ([[0, 2, 5], [1, 3], [6, 7], [4]] :: ·) ++
  out370.map ([[0], [2], [5], [1], [3, 6, 7], [4]] :: ·) ++
  out371.map ([[0, 2], [5], [1], [3, 6, 7], [4]] :: ·) ++
  out372.map ([[0, 2, 5], [1], [3, 6, 7], [4]] :: ·) ++
  out373.map ([[0, 2], [5], [1, 3, 6, 7], [4]] :: ·) ++
  out374.map ([[0, 2, 5], [1, 3, 6, 7], [4]] :: ·) ++ [])

theorem checked375 : fastSearch 0 11 [0, 2, 5, 1, 3, 6, 7, 4] = out375 :=
  (fastSearch_step 0 10 [0, 2, 5, 1, 3, 6, 7, 4]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 5, 1, 3, 6, 7, 4] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next375).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 5], [1, 3], [6], [7], [4]] :: ·)) checked364)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 5], [1], [3, 6], [7], [4]] :: ·)) checked344)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [5], [1, 3, 6], [7], [4]] :: ·)) checked365)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [5], [1, 3, 6], [7], [4]] :: ·)) checked366)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 5], [1, 3, 6], [7], [4]] :: ·)) checked367)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 5], [1], [3], [6, 7], [4]] :: ·)) checked368)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [5], [1, 3], [6, 7], [4]] :: ·)) checked316)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 5], [1, 3], [6, 7], [4]] :: ·)) checked369)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [5], [1], [3, 6, 7], [4]] :: ·)) checked370)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [5], [1], [3, 6, 7], [4]] :: ·)) checked371)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 5], [1], [3, 6, 7], [4]] :: ·)) checked372)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [5], [1, 3, 6, 7], [4]] :: ·)) checked373)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 5], [1, 3, 6, 7], [4]] :: ·)) checked374)
      (rfl : ([] : List Schedule) = []))))))))))))))))

def out389 : List Schedule := [] ++ (out348.map ([[0], [2, 5], [1, 6], [7], [3], [4]] :: ·) ++
  out378.map ([[0], [2, 5], [1], [6, 7], [3], [4]] :: ·) ++
  out379.map ([[0], [2], [5], [1, 6, 7], [3], [4]] :: ·) ++
  out380.map ([[0, 2], [5], [1, 6, 7], [3], [4]] :: ·) ++
  out381.map ([[0, 2, 5], [1, 6, 7], [3], [4]] :: ·) ++
  out382.map ([[0], [2, 5], [1], [6], [7], [3, 4]] :: ·) ++
  out383.map ([[0], [2], [5], [1, 6], [7], [3, 4]] :: ·) ++
  out384.map ([[0, 2, 5], [1, 6], [7], [3, 4]] :: ·) ++
  out385.map ([[0], [2], [5], [1], [6, 7], [3, 4]] :: ·) ++
  out386.map ([[0, 2, 5], [1], [6, 7], [3, 4]] :: ·) ++
  out387.map ([[0], [2, 5], [1, 6, 7], [3, 4]] :: ·) ++
  out388.map ([[0, 2, 5], [1, 6, 7], [3, 4]] :: ·) ++ [])

theorem checked389 : fastSearch 0 10 [0, 2, 5, 1, 6, 7, 3, 4] = out389 :=
  (fastSearch_step 0 9 [0, 2, 5, 1, 6, 7, 3, 4]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 5, 1, 6, 7, 3, 4] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 9 (afterEvent e)).map (e :: ·)) next389).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 5], [1, 6], [7], [3], [4]] :: ·)) checked348)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 5], [1], [6, 7], [3], [4]] :: ·)) checked378)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [5], [1, 6, 7], [3], [4]] :: ·)) checked379)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [5], [1, 6, 7], [3], [4]] :: ·)) checked380)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 5], [1, 6, 7], [3], [4]] :: ·)) checked381)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 5], [1], [6], [7], [3, 4]] :: ·)) checked382)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [5], [1, 6], [7], [3, 4]] :: ·)) checked383)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 5], [1, 6], [7], [3, 4]] :: ·)) checked384)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [5], [1], [6, 7], [3, 4]] :: ·)) checked385)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 5], [1], [6, 7], [3, 4]] :: ·)) checked386)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 5], [1, 6, 7], [3, 4]] :: ·)) checked387)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 5], [1, 6, 7], [3, 4]] :: ·)) checked388)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out391 : List Schedule := [] ++ (out376.map ([[0], [2], [1, 5, 6], [3], [7], [4]] :: ·) ++
  out377.map ([[0, 2], [1, 5, 6], [3], [7], [4]] :: ·) ++
  out389.map ([[0], [2], [1, 5], [6], [3, 7], [4]] :: ·) ++
  out390.map ([[0], [2], [1], [5, 6], [3, 7], [4]] :: ·) ++ [])

theorem checked391 : fastSearch 0 11 [0, 2, 1, 5, 6, 3, 7, 4] = out391 :=
  (fastSearch_step 0 10 [0, 2, 1, 5, 6, 3, 7, 4]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 1, 5, 6, 3, 7, 4] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next391).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 5, 6], [3], [7], [4]] :: ·)) checked376)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1, 5, 6], [3], [7], [4]] :: ·)) checked377)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 5], [6], [3, 7], [4]] :: ·)) checked389)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1], [5, 6], [3, 7], [4]] :: ·)) checked390)
      (rfl : ([] : List Schedule) = [])))))))

def out393 : List Schedule := [] ++ (out363.map ([[0], [2], [1, 5], [3, 6], [4], [7]] :: ·) ++
  out375.map ([[0], [2], [1, 5], [3], [6], [4, 7]] :: ·) ++
  out391.map ([[0], [2], [1], [5], [3, 6], [4, 7]] :: ·) ++
  out392.map ([[0, 2], [1, 5], [3, 6], [4, 7]] :: ·) ++ [])

theorem checked393 : fastSearch 0 12 [0, 2, 1, 5, 3, 6, 4, 7] = out393 :=
  (fastSearch_step 0 11 [0, 2, 1, 5, 3, 6, 4, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 1, 5, 3, 6, 4, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 11 (afterEvent e)).map (e :: ·)) next393).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 5], [3, 6], [4], [7]] :: ·)) checked363)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 5], [3], [6], [4, 7]] :: ·)) checked375)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1], [5], [3, 6], [4, 7]] :: ·)) checked391)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1, 5], [3, 6], [4, 7]] :: ·)) checked392)
      (rfl : ([] : List Schedule) = [])))))))

def out398 : List Schedule := [] ++ (out394.map ([[0], [3], [2, 5], [1, 4], [7], [6]] :: ·) ++
  out395.map ([[0], [3], [2, 5], [1], [4, 7], [6]] :: ·) ++
  out396.map ([[0], [3], [2], [5], [1, 4, 7], [6]] :: ·) ++
  out397.map ([[0, 3], [2], [5], [1, 4, 7], [6]] :: ·) ++ [])

theorem checked398 : fastSearch 0 11 [0, 3, 2, 5, 1, 4, 7, 6] = out398 :=
  (fastSearch_step 0 10 [0, 3, 2, 5, 1, 4, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 3, 2, 5, 1, 4, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next398).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [2, 5], [1, 4], [7], [6]] :: ·)) checked394)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [2, 5], [1], [4, 7], [6]] :: ·)) checked395)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [2], [5], [1, 4, 7], [6]] :: ·)) checked396)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [2], [5], [1, 4, 7], [6]] :: ·)) checked397)
      (rfl : ([] : List Schedule) = [])))))))

def out414 : List Schedule := [] ++ (out402.map ([[0], [2, 5], [3, 7], [1], [4], [6]] :: ·) ++
  out403.map ([[0], [2, 5], [3], [7], [1, 4], [6]] :: ·) ++
  out404.map ([[0], [2], [5], [3, 7], [1, 4], [6]] :: ·) ++
  out405.map ([[0, 2, 5], [3, 7], [1, 4], [6]] :: ·) ++
  out406.map ([[0], [2, 5], [3], [7], [1], [4, 6]] :: ·) ++
  out407.map ([[0], [2], [5], [3, 7], [1], [4, 6]] :: ·) ++
  out408.map ([[0, 2, 5], [3, 7], [1], [4, 6]] :: ·) ++
  out409.map ([[0], [2], [5], [3], [7], [1, 4, 6]] :: ·) ++
  out410.map ([[0, 2], [5], [3], [7], [1, 4, 6]] :: ·) ++
  out411.map ([[0, 2, 5], [3], [7], [1, 4, 6]] :: ·) ++
  out412.map ([[0], [2, 5], [3, 7], [1, 4, 6]] :: ·) ++
  out413.map ([[0, 2, 5], [3, 7], [1, 4, 6]] :: ·) ++ [])

theorem checked414 : fastSearch 0 10 [0, 2, 5, 3, 7, 1, 4, 6] = out414 :=
  (fastSearch_step 0 9 [0, 2, 5, 3, 7, 1, 4, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 5, 3, 7, 1, 4, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 9 (afterEvent e)).map (e :: ·)) next414).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 5], [3, 7], [1], [4], [6]] :: ·)) checked402)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 5], [3], [7], [1, 4], [6]] :: ·)) checked403)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [5], [3, 7], [1, 4], [6]] :: ·)) checked404)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 5], [3, 7], [1, 4], [6]] :: ·)) checked405)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 5], [3], [7], [1], [4, 6]] :: ·)) checked406)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [5], [3, 7], [1], [4, 6]] :: ·)) checked407)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 5], [3, 7], [1], [4, 6]] :: ·)) checked408)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [5], [3], [7], [1, 4, 6]] :: ·)) checked409)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [5], [3], [7], [1, 4, 6]] :: ·)) checked410)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 5], [3], [7], [1, 4, 6]] :: ·)) checked411)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 5], [3, 7], [1, 4, 6]] :: ·)) checked412)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 5], [3, 7], [1, 4, 6]] :: ·)) checked413)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out421 : List Schedule := [] ++ (out400.map ([[0], [2, 3, 5], [1], [7], [4], [6]] :: ·) ++
  out401.map ([[0], [2, 3], [5], [1, 7], [4], [6]] :: ·) ++
  out414.map ([[0], [2], [3, 5], [1, 7], [4], [6]] :: ·) ++
  out415.map ([[0, 2, 3, 5], [1, 7], [4], [6]] :: ·) ++
  out315.map ([[0], [2, 3], [5], [1], [7], [4, 6]] :: ·) ++
  out316.map ([[0], [2], [3, 5], [1], [7], [4, 6]] :: ·) ++
  out317.map ([[0, 2, 3, 5], [1], [7], [4, 6]] :: ·) ++
  out416.map ([[0], [2], [3], [5], [1, 7], [4, 6]] :: ·) ++
  out417.map ([[0, 2, 3], [5], [1, 7], [4, 6]] :: ·) ++
  out418.map ([[0, 2], [3, 5], [1, 7], [4, 6]] :: ·) ++
  out419.map ([[0], [2, 3, 5], [1, 7], [4, 6]] :: ·) ++
  out420.map ([[0, 2, 3, 5], [1, 7], [4, 6]] :: ·) ++ [])

theorem checked421 : fastSearch 0 11 [0, 2, 3, 5, 1, 7, 4, 6] = out421 :=
  (fastSearch_step 0 10 [0, 2, 3, 5, 1, 7, 4, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 3, 5, 1, 7, 4, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next421).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 3, 5], [1], [7], [4], [6]] :: ·)) checked400)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 3], [5], [1, 7], [4], [6]] :: ·)) checked401)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [3, 5], [1, 7], [4], [6]] :: ·)) checked414)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 3, 5], [1, 7], [4], [6]] :: ·)) checked415)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 3], [5], [1], [7], [4, 6]] :: ·)) checked315)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [3, 5], [1], [7], [4, 6]] :: ·)) checked316)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 3, 5], [1], [7], [4, 6]] :: ·)) checked317)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [3], [5], [1, 7], [4, 6]] :: ·)) checked416)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 3], [5], [1, 7], [4, 6]] :: ·)) checked417)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [3, 5], [1, 7], [4, 6]] :: ·)) checked418)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 3, 5], [1, 7], [4, 6]] :: ·)) checked419)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 3, 5], [1, 7], [4, 6]] :: ·)) checked420)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out423 : List Schedule := [] ++ (out398.map ([[0], [2, 3], [1, 5], [4], [7], [6]] :: ·) ++
  out399.map ([[0], [2, 3], [1], [5], [4, 7], [6]] :: ·) ++
  out421.map ([[0], [2], [3], [1, 5], [4, 7], [6]] :: ·) ++
  out422.map ([[0, 2, 3], [1, 5], [4, 7], [6]] :: ·) ++ [])

theorem checked423 : fastSearch 0 12 [0, 2, 3, 1, 5, 4, 7, 6] = out423 :=
  (fastSearch_step 0 11 [0, 2, 3, 1, 5, 4, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 3, 1, 5, 4, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 11 (afterEvent e)).map (e :: ·)) next423).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 3], [1, 5], [4], [7], [6]] :: ·)) checked398)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 3], [1], [5], [4, 7], [6]] :: ·)) checked399)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [3], [1, 5], [4, 7], [6]] :: ·)) checked421)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 3], [1, 5], [4, 7], [6]] :: ·)) checked422)
      (rfl : ([] : List Schedule) = [])))))))

def out427 : List Schedule := [] ++ (out424.map ([[0], [2, 5], [1, 4], [3], [7], [6]] :: ·) ++
  out425.map ([[0], [2, 5], [1], [4], [3, 7], [6]] :: ·) ++
  out98.map ([[0], [2], [5], [1, 4], [3, 7], [6]] :: ·) ++
  out426.map ([[0, 2, 5], [1, 4], [3, 7], [6]] :: ·) ++ [])

theorem checked427 : fastSearch 0 11 [0, 2, 5, 1, 4, 3, 7, 6] = out427 :=
  (fastSearch_step 0 10 [0, 2, 5, 1, 4, 3, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 5, 1, 4, 3, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next427).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 5], [1, 4], [3], [7], [6]] :: ·)) checked424)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 5], [1], [4], [3, 7], [6]] :: ·)) checked425)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [5], [1, 4], [3, 7], [6]] :: ·)) checked98)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 5], [1, 4], [3, 7], [6]] :: ·)) checked426)
      (rfl : ([] : List Schedule) = [])))))))

def out437 : List Schedule := [] ++ (out428.map ([[0], [2, 5], [1, 3], [7], [4], [6]] :: ·) ++
  out429.map ([[0], [2, 5], [1], [3, 7], [4], [6]] :: ·) ++
  out430.map ([[0], [2], [5], [1, 3, 7], [4], [6]] :: ·) ++
  out431.map ([[0, 2], [5], [1, 3, 7], [4], [6]] :: ·) ++
  out432.map ([[0, 2, 5], [1, 3, 7], [4], [6]] :: ·) ++
  out368.map ([[0], [2, 5], [1], [3], [7], [4, 6]] :: ·) ++
  out316.map ([[0], [2], [5], [1, 3], [7], [4, 6]] :: ·) ++
  out369.map ([[0, 2, 5], [1, 3], [7], [4, 6]] :: ·) ++
  out433.map ([[0], [2], [5], [1], [3, 7], [4, 6]] :: ·) ++
  out434.map ([[0, 2, 5], [1], [3, 7], [4, 6]] :: ·) ++
  out435.map ([[0], [2, 5], [1, 3, 7], [4, 6]] :: ·) ++
  out436.map ([[0, 2, 5], [1, 3, 7], [4, 6]] :: ·) ++ [])

theorem checked437 : fastSearch 0 11 [0, 2, 5, 1, 3, 7, 4, 6] = out437 :=
  (fastSearch_step 0 10 [0, 2, 5, 1, 3, 7, 4, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 5, 1, 3, 7, 4, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next437).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 5], [1, 3], [7], [4], [6]] :: ·)) checked428)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 5], [1], [3, 7], [4], [6]] :: ·)) checked429)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [5], [1, 3, 7], [4], [6]] :: ·)) checked430)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [5], [1, 3, 7], [4], [6]] :: ·)) checked431)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 5], [1, 3, 7], [4], [6]] :: ·)) checked432)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 5], [1], [3], [7], [4, 6]] :: ·)) checked368)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [5], [1, 3], [7], [4, 6]] :: ·)) checked316)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 5], [1, 3], [7], [4, 6]] :: ·)) checked369)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [5], [1], [3, 7], [4, 6]] :: ·)) checked433)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 5], [1], [3, 7], [4, 6]] :: ·)) checked434)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 5], [1, 3, 7], [4, 6]] :: ·)) checked435)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 5], [1, 3, 7], [4, 6]] :: ·)) checked436)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out440 : List Schedule := [] ++ (out427.map ([[0], [2], [1, 5], [3, 4], [7], [6]] :: ·) ++
  out437.map ([[0], [2], [1, 5], [3], [4, 7], [6]] :: ·) ++
  out438.map ([[0], [2], [1], [5], [3, 4, 7], [6]] :: ·) ++
  out439.map ([[0, 2], [1], [5], [3, 4, 7], [6]] :: ·) ++ [])

theorem checked440 : fastSearch 0 12 [0, 2, 1, 5, 3, 4, 7, 6] = out440 :=
  (fastSearch_step 0 11 [0, 2, 1, 5, 3, 4, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 1, 5, 3, 4, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 11 (afterEvent e)).map (e :: ·)) next440).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 5], [3, 4], [7], [6]] :: ·)) checked427)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 5], [3], [4, 7], [6]] :: ·)) checked437)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1], [5], [3, 4, 7], [6]] :: ·)) checked438)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1], [5], [3, 4, 7], [6]] :: ·)) checked439)
      (rfl : ([] : List Schedule) = [])))))))

def out445 : List Schedule := [] ++ (out284.map ([[0], [2], [1, 3, 5], [4], [6], [7]] :: ·) ++
  out285.map ([[0, 2], [1, 3, 5], [4], [6], [7]] :: ·) ++
  out329.map ([[0], [2], [1, 3], [5], [4, 6], [7]] :: ·) ++
  out393.map ([[0], [2], [1], [3, 5], [4, 6], [7]] :: ·) ++
  out423.map ([[0], [2], [1, 3], [5], [4], [6, 7]] :: ·) ++
  out440.map ([[0], [2], [1], [3, 5], [4], [6, 7]] :: ·) ++
  out441.map ([[0], [2], [1], [3], [5], [4, 6, 7]] :: ·) ++
  out442.map ([[0, 2], [1], [3], [5], [4, 6, 7]] :: ·) ++
  out443.map ([[0], [2], [1, 3, 5], [4, 6, 7]] :: ·) ++
  out444.map ([[0, 2], [1, 3, 5], [4, 6, 7]] :: ·) ++ [])

theorem checked445 : fastSearch 0 13 [0, 2, 1, 3, 5, 4, 6, 7] = out445 :=
  (fastSearch_step 0 12 [0, 2, 1, 3, 5, 4, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 1, 3, 5, 4, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 12 (afterEvent e)).map (e :: ·)) next445).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 3, 5], [4], [6], [7]] :: ·)) checked284)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1, 3, 5], [4], [6], [7]] :: ·)) checked285)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 3], [5], [4, 6], [7]] :: ·)) checked329)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1], [3, 5], [4, 6], [7]] :: ·)) checked393)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 3], [5], [4], [6, 7]] :: ·)) checked423)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1], [3, 5], [4], [6, 7]] :: ·)) checked440)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1], [3], [5], [4, 6, 7]] :: ·)) checked441)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1], [3], [5], [4, 6, 7]] :: ·)) checked442)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 3, 5], [4, 6, 7]] :: ·)) checked443)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1, 3, 5], [4, 6, 7]] :: ·)) checked444)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out458 : List Schedule := [] ++ (out446.map ([[0], [3, 5], [1, 4], [2], [6], [7]] :: ·) ++
  out447.map ([[0], [3, 5], [1], [4], [2, 6], [7]] :: ·) ++
  out448.map ([[0], [3], [5], [1, 4], [2, 6], [7]] :: ·) ++
  out449.map ([[0, 3, 5], [1, 4], [2, 6], [7]] :: ·) ++
  out450.map ([[0], [3, 5], [1], [4], [2], [6, 7]] :: ·) ++
  out451.map ([[0], [3], [5], [1, 4], [2], [6, 7]] :: ·) ++
  out452.map ([[0, 3, 5], [1, 4], [2], [6, 7]] :: ·) ++
  out453.map ([[0], [3], [5], [1], [4], [2, 6, 7]] :: ·) ++
  out454.map ([[0, 3], [5], [1], [4], [2, 6, 7]] :: ·) ++
  out455.map ([[0, 3, 5], [1], [4], [2, 6, 7]] :: ·) ++
  out456.map ([[0], [3, 5], [1, 4], [2, 6, 7]] :: ·) ++
  out457.map ([[0, 3, 5], [1, 4], [2, 6, 7]] :: ·) ++ [])

theorem checked458 : fastSearch 0 11 [0, 3, 5, 1, 4, 2, 6, 7] = out458 :=
  (fastSearch_step 0 10 [0, 3, 5, 1, 4, 2, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 3, 5, 1, 4, 2, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next458).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 5], [1, 4], [2], [6], [7]] :: ·)) checked446)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 5], [1], [4], [2, 6], [7]] :: ·)) checked447)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [5], [1, 4], [2, 6], [7]] :: ·)) checked448)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 5], [1, 4], [2, 6], [7]] :: ·)) checked449)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 5], [1], [4], [2], [6, 7]] :: ·)) checked450)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [5], [1, 4], [2], [6, 7]] :: ·)) checked451)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 5], [1, 4], [2], [6, 7]] :: ·)) checked452)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [5], [1], [4], [2, 6, 7]] :: ·)) checked453)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [5], [1], [4], [2, 6, 7]] :: ·)) checked454)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 5], [1], [4], [2, 6, 7]] :: ·)) checked455)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 5], [1, 4], [2, 6, 7]] :: ·)) checked456)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 5], [1, 4], [2, 6, 7]] :: ·)) checked457)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out480 : List Schedule := [] ++ (out468.map ([[0], [3, 5, 6], [1], [7], [2], [4]] :: ·) ++
  out469.map ([[0], [3, 5], [6], [1, 7], [2], [4]] :: ·) ++
  out470.map ([[0], [3], [5, 6], [1, 7], [2], [4]] :: ·) ++
  out471.map ([[0, 3, 5, 6], [1, 7], [2], [4]] :: ·) ++
  out472.map ([[0], [3, 5], [6], [1], [7], [2, 4]] :: ·) ++
  out473.map ([[0], [3], [5, 6], [1], [7], [2, 4]] :: ·) ++
  out474.map ([[0, 3, 5, 6], [1], [7], [2, 4]] :: ·) ++
  out475.map ([[0], [3], [5], [6], [1, 7], [2, 4]] :: ·) ++
  out476.map ([[0, 3, 5], [6], [1, 7], [2, 4]] :: ·) ++
  out477.map ([[0, 3], [5, 6], [1, 7], [2, 4]] :: ·) ++
  out478.map ([[0], [3, 5, 6], [1, 7], [2, 4]] :: ·) ++
  out479.map ([[0, 3, 5, 6], [1, 7], [2, 4]] :: ·) ++ [])

theorem checked480 : fastSearch 0 9 [0, 3, 5, 6, 1, 7, 2, 4] = out480 :=
  (fastSearch_step 0 8 [0, 3, 5, 6, 1, 7, 2, 4]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 3, 5, 6, 1, 7, 2, 4] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 8 (afterEvent e)).map (e :: ·)) next480).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 5, 6], [1], [7], [2], [4]] :: ·)) checked468)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 5], [6], [1, 7], [2], [4]] :: ·)) checked469)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [5, 6], [1, 7], [2], [4]] :: ·)) checked470)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 5, 6], [1, 7], [2], [4]] :: ·)) checked471)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 5], [6], [1], [7], [2, 4]] :: ·)) checked472)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [5, 6], [1], [7], [2, 4]] :: ·)) checked473)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 5, 6], [1], [7], [2, 4]] :: ·)) checked474)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [5], [6], [1, 7], [2, 4]] :: ·)) checked475)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 5], [6], [1, 7], [2, 4]] :: ·)) checked476)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [5, 6], [1, 7], [2, 4]] :: ·)) checked477)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 5, 6], [1, 7], [2, 4]] :: ·)) checked478)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 5, 6], [1, 7], [2, 4]] :: ·)) checked479)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out482 : List Schedule := [] ++ (out466.map ([[0], [3, 5], [1, 6], [2], [7], [4]] :: ·) ++
  out467.map ([[0], [3, 5], [1], [6], [2, 7], [4]] :: ·) ++
  out480.map ([[0], [3], [5], [1, 6], [2, 7], [4]] :: ·) ++
  out481.map ([[0, 3, 5], [1, 6], [2, 7], [4]] :: ·) ++ [])

theorem checked482 : fastSearch 0 10 [0, 3, 5, 1, 6, 2, 7, 4] = out482 :=
  (fastSearch_step 0 9 [0, 3, 5, 1, 6, 2, 7, 4]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 3, 5, 1, 6, 2, 7, 4] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 9 (afterEvent e)).map (e :: ·)) next482).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 5], [1, 6], [2], [7], [4]] :: ·)) checked466)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 5], [1], [6], [2, 7], [4]] :: ·)) checked467)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [5], [1, 6], [2, 7], [4]] :: ·)) checked480)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 5], [1, 6], [2, 7], [4]] :: ·)) checked481)
      (rfl : ([] : List Schedule) = [])))))))

end MarkedDeterminantCoverage0
