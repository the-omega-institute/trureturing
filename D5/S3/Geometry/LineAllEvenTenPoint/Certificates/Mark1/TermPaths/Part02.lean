/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/TermPaths/Part02
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/TermPaths/Part02.checked256
   digest: Combine exact sweep branches for mark 1. -/
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.TermPaths.Part01

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage1

set_option maxRecDepth 200000
set_option maxHeartbeats 0

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

def out256 : List Schedule := [] ++ (out246.map ([[0, 1, 3], [6], [2], [7], [4], [5]] :: ·) ++
  out247.map ([[0], [1], [3, 6], [2, 7], [4], [5]] :: ·) ++
  out248.map ([[0, 1, 3, 6], [2, 7], [4], [5]] :: ·) ++
  out249.map ([[0], [1], [3, 6], [2], [7], [4, 5]] :: ·) ++
  out250.map ([[0, 1, 3, 6], [2], [7], [4, 5]] :: ·) ++
  out251.map ([[0], [1], [3], [6], [2, 7], [4, 5]] :: ·) ++
  out252.map ([[0, 1, 3], [6], [2, 7], [4, 5]] :: ·) ++
  out253.map ([[0, 1], [3, 6], [2, 7], [4, 5]] :: ·) ++
  out254.map ([[0], [1, 3, 6], [2, 7], [4, 5]] :: ·) ++
  out255.map ([[0, 1, 3, 6], [2, 7], [4, 5]] :: ·) ++ [])

theorem checked256 : fastSearch 1 11 [0, 1, 3, 6, 2, 7, 4, 5] = out256 :=
  (fastSearch_step 1 10 [0, 1, 3, 6, 2, 7, 4, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 3, 6, 2, 7, 4, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 10 (afterEvent e)).map (e :: ·)) next256).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [6], [2], [7], [4], [5]] :: ·)) checked246)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3, 6], [2, 7], [4], [5]] :: ·)) checked247)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3, 6], [2, 7], [4], [5]] :: ·)) checked248)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3, 6], [2], [7], [4, 5]] :: ·)) checked249)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3, 6], [2], [7], [4, 5]] :: ·)) checked250)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3], [6], [2, 7], [4, 5]] :: ·)) checked251)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [6], [2, 7], [4, 5]] :: ·)) checked252)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [3, 6], [2, 7], [4, 5]] :: ·)) checked253)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3, 6], [2, 7], [4, 5]] :: ·)) checked254)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3, 6], [2, 7], [4, 5]] :: ·)) checked255)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out258 : List Schedule := [] ++ (out245.map ([[0, 1, 3], [2], [6], [4], [7], [5]] :: ·) ++
  out256.map ([[0], [1], [3], [2, 6], [4, 7], [5]] :: ·) ++
  out257.map ([[0, 1, 3], [2, 6], [4, 7], [5]] :: ·) ++ [])

theorem checked258 : fastSearch 1 12 [0, 1, 3, 2, 6, 4, 7, 5] = out258 :=
  (fastSearch_step 1 11 [0, 1, 3, 2, 6, 4, 7, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 3, 2, 6, 4, 7, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 11 (afterEvent e)).map (e :: ·)) next258).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [2], [6], [4], [7], [5]] :: ·)) checked245)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3], [2, 6], [4, 7], [5]] :: ·)) checked256)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [2, 6], [4, 7], [5]] :: ·)) checked257)
      (rfl : ([] : List Schedule) = []))))))

def out261 : List Schedule := [] ++ (out210.map ([[0, 1, 3], [2], [4], [6], [5], [7]] :: ·) ++
  out222.map ([[0], [1], [3], [2, 4, 6], [5], [7]] :: ·) ++
  out229.map ([[0, 1], [3], [2, 4, 6], [5], [7]] :: ·) ++
  out230.map ([[0], [1, 3], [2, 4, 6], [5], [7]] :: ·) ++
  out231.map ([[0, 1, 3], [2, 4, 6], [5], [7]] :: ·) ++
  out243.map ([[0], [1], [3], [2, 4], [6], [5, 7]] :: ·) ++
  out244.map ([[0, 1, 3], [2, 4], [6], [5, 7]] :: ·) ++
  out258.map ([[0], [1], [3], [2], [4, 6], [5, 7]] :: ·) ++
  out259.map ([[0, 1, 3], [2], [4, 6], [5, 7]] :: ·) ++
  out260.map ([[0, 1, 3], [2, 4, 6], [5, 7]] :: ·) ++ [])

theorem checked261 : fastSearch 1 13 [0, 1, 3, 2, 4, 6, 5, 7] = out261 :=
  (fastSearch_step 1 12 [0, 1, 3, 2, 4, 6, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 3, 2, 4, 6, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 12 (afterEvent e)).map (e :: ·)) next261).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [2], [4], [6], [5], [7]] :: ·)) checked210)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3], [2, 4, 6], [5], [7]] :: ·)) checked222)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [3], [2, 4, 6], [5], [7]] :: ·)) checked229)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3], [2, 4, 6], [5], [7]] :: ·)) checked230)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [2, 4, 6], [5], [7]] :: ·)) checked231)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3], [2, 4], [6], [5, 7]] :: ·)) checked243)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [2, 4], [6], [5, 7]] :: ·)) checked244)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3], [2], [4, 6], [5, 7]] :: ·)) checked258)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [2], [4, 6], [5, 7]] :: ·)) checked259)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [2, 4, 6], [5, 7]] :: ·)) checked260)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out274 : List Schedule := [] ++ (out264.map ([[0, 1, 4], [6], [2], [5], [3], [7]] :: ·) ++
  out265.map ([[0], [1], [4, 6], [2, 5], [3], [7]] :: ·) ++
  out266.map ([[0, 1, 4, 6], [2, 5], [3], [7]] :: ·) ++
  out267.map ([[0], [1], [4, 6], [2], [5], [3, 7]] :: ·) ++
  out268.map ([[0, 1, 4, 6], [2], [5], [3, 7]] :: ·) ++
  out269.map ([[0], [1], [4], [6], [2, 5], [3, 7]] :: ·) ++
  out270.map ([[0, 1, 4], [6], [2, 5], [3, 7]] :: ·) ++
  out271.map ([[0, 1], [4, 6], [2, 5], [3, 7]] :: ·) ++
  out272.map ([[0], [1, 4, 6], [2, 5], [3, 7]] :: ·) ++
  out273.map ([[0, 1, 4, 6], [2, 5], [3, 7]] :: ·) ++ [])

theorem checked274 : fastSearch 1 11 [0, 1, 4, 6, 2, 5, 3, 7] = out274 :=
  (fastSearch_step 1 10 [0, 1, 4, 6, 2, 5, 3, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 4, 6, 2, 5, 3, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 10 (afterEvent e)).map (e :: ·)) next274).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [6], [2], [5], [3], [7]] :: ·)) checked264)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4, 6], [2, 5], [3], [7]] :: ·)) checked265)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4, 6], [2, 5], [3], [7]] :: ·)) checked266)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4, 6], [2], [5], [3, 7]] :: ·)) checked267)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4, 6], [2], [5], [3, 7]] :: ·)) checked268)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4], [6], [2, 5], [3, 7]] :: ·)) checked269)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [6], [2, 5], [3, 7]] :: ·)) checked270)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [4, 6], [2, 5], [3, 7]] :: ·)) checked271)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4, 6], [2, 5], [3, 7]] :: ·)) checked272)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4, 6], [2, 5], [3, 7]] :: ·)) checked273)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out287 : List Schedule := [] ++ (out276.map ([[0, 1, 4], [6], [2], [3], [7], [5]] :: ·) ++
  out277.map ([[0], [1], [4, 6], [2, 3], [7], [5]] :: ·) ++
  out278.map ([[0, 1, 4, 6], [2, 3], [7], [5]] :: ·) ++
  out279.map ([[0], [1], [4, 6], [2], [3, 7], [5]] :: ·) ++
  out280.map ([[0, 1, 4, 6], [2], [3, 7], [5]] :: ·) ++
  out281.map ([[0], [1], [4], [6], [2, 3, 7], [5]] :: ·) ++
  out282.map ([[0, 1], [4], [6], [2, 3, 7], [5]] :: ·) ++
  out283.map ([[0], [1, 4], [6], [2, 3, 7], [5]] :: ·) ++
  out284.map ([[0, 1, 4], [6], [2, 3, 7], [5]] :: ·) ++
  out285.map ([[0], [1, 4, 6], [2, 3, 7], [5]] :: ·) ++
  out286.map ([[0, 1, 4, 6], [2, 3, 7], [5]] :: ·) ++ [])

theorem checked287 : fastSearch 1 11 [0, 1, 4, 6, 2, 3, 7, 5] = out287 :=
  (fastSearch_step 1 10 [0, 1, 4, 6, 2, 3, 7, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 4, 6, 2, 3, 7, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 10 (afterEvent e)).map (e :: ·)) next287).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [6], [2], [3], [7], [5]] :: ·)) checked276)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4, 6], [2, 3], [7], [5]] :: ·)) checked277)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4, 6], [2, 3], [7], [5]] :: ·)) checked278)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4, 6], [2], [3, 7], [5]] :: ·)) checked279)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4, 6], [2], [3, 7], [5]] :: ·)) checked280)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4], [6], [2, 3, 7], [5]] :: ·)) checked281)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [4], [6], [2, 3, 7], [5]] :: ·)) checked282)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4], [6], [2, 3, 7], [5]] :: ·)) checked283)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [6], [2, 3, 7], [5]] :: ·)) checked284)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4, 6], [2, 3, 7], [5]] :: ·)) checked285)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4, 6], [2, 3, 7], [5]] :: ·)) checked286)
      (rfl : ([] : List Schedule) = []))))))))))))))

def out294 : List Schedule := [] ++ (out263.map ([[0, 1, 4], [2], [6], [3], [5], [7]] :: ·) ++
  out274.map ([[0], [1], [4], [2, 6], [3, 5], [7]] :: ·) ++
  out275.map ([[0, 1, 4], [2, 6], [3, 5], [7]] :: ·) ++
  out287.map ([[0], [1], [4], [2, 6], [3], [5, 7]] :: ·) ++
  out288.map ([[0, 1, 4], [2, 6], [3], [5, 7]] :: ·) ++
  out289.map ([[0], [1], [4], [2], [6], [3, 5, 7]] :: ·) ++
  out290.map ([[0, 1], [4], [2], [6], [3, 5, 7]] :: ·) ++
  out291.map ([[0], [1, 4], [2], [6], [3, 5, 7]] :: ·) ++
  out292.map ([[0, 1, 4], [2], [6], [3, 5, 7]] :: ·) ++
  out293.map ([[0, 1, 4], [2, 6], [3, 5, 7]] :: ·) ++ [])

theorem checked294 : fastSearch 1 12 [0, 1, 4, 2, 6, 3, 5, 7] = out294 :=
  (fastSearch_step 1 11 [0, 1, 4, 2, 6, 3, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 4, 2, 6, 3, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 11 (afterEvent e)).map (e :: ·)) next294).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [2], [6], [3], [5], [7]] :: ·)) checked263)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4], [2, 6], [3, 5], [7]] :: ·)) checked274)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [2, 6], [3, 5], [7]] :: ·)) checked275)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4], [2, 6], [3], [5, 7]] :: ·)) checked287)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [2, 6], [3], [5, 7]] :: ·)) checked288)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4], [2], [6], [3, 5, 7]] :: ·)) checked289)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [4], [2], [6], [3, 5, 7]] :: ·)) checked290)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4], [2], [6], [3, 5, 7]] :: ·)) checked291)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [2], [6], [3, 5, 7]] :: ·)) checked292)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [2, 6], [3, 5, 7]] :: ·)) checked293)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out309 : List Schedule := [] ++ (out296.map ([[0, 1, 4], [2], [3], [6], [7], [5]] :: ·) ++
  out297.map ([[0], [1], [4], [2, 3, 6], [7], [5]] :: ·) ++
  out298.map ([[0, 1], [4], [2, 3, 6], [7], [5]] :: ·) ++
  out299.map ([[0], [1, 4], [2, 3, 6], [7], [5]] :: ·) ++
  out300.map ([[0, 1, 4], [2, 3, 6], [7], [5]] :: ·) ++
  out235.map ([[0], [1], [4], [2, 3], [6, 7], [5]] :: ·) ++
  out301.map ([[0, 1, 4], [2, 3], [6, 7], [5]] :: ·) ++
  out302.map ([[0], [1], [4], [2], [3, 6, 7], [5]] :: ·) ++
  out303.map ([[0, 1], [4], [2], [3, 6, 7], [5]] :: ·) ++
  out304.map ([[0], [1, 4], [2], [3, 6, 7], [5]] :: ·) ++
  out305.map ([[0, 1, 4], [2], [3, 6, 7], [5]] :: ·) ++
  out306.map ([[0, 1], [4], [2, 3, 6, 7], [5]] :: ·) ++
  out307.map ([[0], [1, 4], [2, 3, 6, 7], [5]] :: ·) ++
  out308.map ([[0, 1, 4], [2, 3, 6, 7], [5]] :: ·) ++ [])

theorem checked309 : fastSearch 1 12 [0, 1, 4, 2, 3, 6, 7, 5] = out309 :=
  (fastSearch_step 1 11 [0, 1, 4, 2, 3, 6, 7, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 4, 2, 3, 6, 7, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 11 (afterEvent e)).map (e :: ·)) next309).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [2], [3], [6], [7], [5]] :: ·)) checked296)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4], [2, 3, 6], [7], [5]] :: ·)) checked297)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [4], [2, 3, 6], [7], [5]] :: ·)) checked298)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4], [2, 3, 6], [7], [5]] :: ·)) checked299)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [2, 3, 6], [7], [5]] :: ·)) checked300)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4], [2, 3], [6, 7], [5]] :: ·)) checked235)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [2, 3], [6, 7], [5]] :: ·)) checked301)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4], [2], [3, 6, 7], [5]] :: ·)) checked302)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [4], [2], [3, 6, 7], [5]] :: ·)) checked303)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4], [2], [3, 6, 7], [5]] :: ·)) checked304)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [2], [3, 6, 7], [5]] :: ·)) checked305)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [4], [2, 3, 6, 7], [5]] :: ·)) checked306)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4], [2, 3, 6, 7], [5]] :: ·)) checked307)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [2, 3, 6, 7], [5]] :: ·)) checked308)
      (rfl : ([] : List Schedule) = [])))))))))))))))))

def out325 : List Schedule := [] ++ (out315.map ([[0, 1, 4], [2], [6], [7], [3], [5]] :: ·) ++
  out316.map ([[0], [1], [4], [2, 6, 7], [3], [5]] :: ·) ++
  out317.map ([[0, 1], [4], [2, 6, 7], [3], [5]] :: ·) ++
  out318.map ([[0], [1, 4], [2, 6, 7], [3], [5]] :: ·) ++
  out319.map ([[0, 1, 4], [2, 6, 7], [3], [5]] :: ·) ++
  out320.map ([[0], [1], [4], [2, 6], [7], [3, 5]] :: ·) ++
  out321.map ([[0, 1, 4], [2, 6], [7], [3, 5]] :: ·) ++
  out322.map ([[0], [1], [4], [2], [6, 7], [3, 5]] :: ·) ++
  out323.map ([[0, 1, 4], [2], [6, 7], [3, 5]] :: ·) ++
  out324.map ([[0, 1, 4], [2, 6, 7], [3, 5]] :: ·) ++ [])

theorem checked325 : fastSearch 1 11 [0, 1, 4, 2, 6, 7, 3, 5] = out325 :=
  (fastSearch_step 1 10 [0, 1, 4, 2, 6, 7, 3, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 4, 2, 6, 7, 3, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 10 (afterEvent e)).map (e :: ·)) next325).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [2], [6], [7], [3], [5]] :: ·)) checked315)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4], [2, 6, 7], [3], [5]] :: ·)) checked316)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [4], [2, 6, 7], [3], [5]] :: ·)) checked317)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4], [2, 6, 7], [3], [5]] :: ·)) checked318)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [2, 6, 7], [3], [5]] :: ·)) checked319)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4], [2, 6], [7], [3, 5]] :: ·)) checked320)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [2, 6], [7], [3, 5]] :: ·)) checked321)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4], [2], [6, 7], [3, 5]] :: ·)) checked322)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [2], [6, 7], [3, 5]] :: ·)) checked323)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [2, 6, 7], [3, 5]] :: ·)) checked324)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out337 : List Schedule := [] ++ (out327.map ([[0, 1, 2], [6], [4], [7], [3], [5]] :: ·) ++
  out328.map ([[0], [1], [2, 6], [4, 7], [3], [5]] :: ·) ++
  out329.map ([[0, 1, 2, 6], [4, 7], [3], [5]] :: ·) ++
  out330.map ([[0], [1], [2, 6], [4], [7], [3, 5]] :: ·) ++
  out331.map ([[0, 1, 2, 6], [4], [7], [3, 5]] :: ·) ++
  out332.map ([[0], [1], [2], [6], [4, 7], [3, 5]] :: ·) ++
  out333.map ([[0, 1, 2], [6], [4, 7], [3, 5]] :: ·) ++
  out334.map ([[0, 1], [2, 6], [4, 7], [3, 5]] :: ·) ++
  out335.map ([[0], [1, 2, 6], [4, 7], [3, 5]] :: ·) ++
  out336.map ([[0, 1, 2, 6], [4, 7], [3, 5]] :: ·) ++ [])

theorem checked337 : fastSearch 1 11 [0, 1, 2, 6, 4, 7, 3, 5] = out337 :=
  (fastSearch_step 1 10 [0, 1, 2, 6, 4, 7, 3, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 2, 6, 4, 7, 3, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 10 (afterEvent e)).map (e :: ·)) next337).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [6], [4], [7], [3], [5]] :: ·)) checked327)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 6], [4, 7], [3], [5]] :: ·)) checked328)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 6], [4, 7], [3], [5]] :: ·)) checked329)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 6], [4], [7], [3, 5]] :: ·)) checked330)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 6], [4], [7], [3, 5]] :: ·)) checked331)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2], [6], [4, 7], [3, 5]] :: ·)) checked332)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [6], [4, 7], [3, 5]] :: ·)) checked333)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2, 6], [4, 7], [3, 5]] :: ·)) checked334)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 6], [4, 7], [3, 5]] :: ·)) checked335)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 6], [4, 7], [3, 5]] :: ·)) checked336)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out341 : List Schedule := [] ++ (out311.map ([[0, 1, 2], [4], [6], [3], [7], [5]] :: ·) ++
  out312.map ([[0], [1], [2, 4, 6], [3], [7], [5]] :: ·) ++
  out313.map ([[0, 1], [2, 4, 6], [3], [7], [5]] :: ·) ++
  out314.map ([[0, 1, 2, 4, 6], [3], [7], [5]] :: ·) ++
  out325.map ([[0], [1], [2, 4], [6], [3, 7], [5]] :: ·) ++
  out326.map ([[0, 1, 2, 4], [6], [3, 7], [5]] :: ·) ++
  out337.map ([[0], [1], [2], [4, 6], [3, 7], [5]] :: ·) ++
  out338.map ([[0, 1, 2], [4, 6], [3, 7], [5]] :: ·) ++
  out339.map ([[0], [1, 2, 4, 6], [3, 7], [5]] :: ·) ++
  out340.map ([[0, 1, 2, 4, 6], [3, 7], [5]] :: ·) ++ [])

theorem checked341 : fastSearch 1 12 [0, 1, 2, 4, 6, 3, 7, 5] = out341 :=
  (fastSearch_step 1 11 [0, 1, 2, 4, 6, 3, 7, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 2, 4, 6, 3, 7, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 11 (afterEvent e)).map (e :: ·)) next341).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [4], [6], [3], [7], [5]] :: ·)) checked311)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 4, 6], [3], [7], [5]] :: ·)) checked312)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2, 4, 6], [3], [7], [5]] :: ·)) checked313)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 4, 6], [3], [7], [5]] :: ·)) checked314)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 4], [6], [3, 7], [5]] :: ·)) checked325)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 4], [6], [3, 7], [5]] :: ·)) checked326)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2], [4, 6], [3, 7], [5]] :: ·)) checked337)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [4, 6], [3, 7], [5]] :: ·)) checked338)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 4, 6], [3, 7], [5]] :: ·)) checked339)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 4, 6], [3, 7], [5]] :: ·)) checked340)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out356 : List Schedule := [] ++ (out344.map ([[1], [4, 6], [0, 2], [7], [3], [5]] :: ·) ++
  out345.map ([[1], [4, 6], [0], [2, 7], [3], [5]] :: ·) ++
  out346.map ([[1], [4], [6], [0, 2, 7], [3], [5]] :: ·) ++
  out347.map ([[1, 4], [6], [0, 2, 7], [3], [5]] :: ·) ++
  out348.map ([[1, 4, 6], [0, 2, 7], [3], [5]] :: ·) ++
  out349.map ([[1], [4, 6], [0], [2], [7], [3, 5]] :: ·) ++
  out350.map ([[1], [4], [6], [0, 2], [7], [3, 5]] :: ·) ++
  out351.map ([[1, 4, 6], [0, 2], [7], [3, 5]] :: ·) ++
  out352.map ([[1], [4], [6], [0], [2, 7], [3, 5]] :: ·) ++
  out353.map ([[1, 4, 6], [0], [2, 7], [3, 5]] :: ·) ++
  out354.map ([[1], [4, 6], [0, 2, 7], [3, 5]] :: ·) ++
  out355.map ([[1, 4, 6], [0, 2, 7], [3, 5]] :: ·) ++ [])

theorem checked356 : fastSearch 1 10 [1, 4, 6, 0, 2, 7, 3, 5] = out356 :=
  (fastSearch_step 1 9 [1, 4, 6, 0, 2, 7, 3, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 4, 6, 0, 2, 7, 3, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 9 (afterEvent e)).map (e :: ·)) next356).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4, 6], [0, 2], [7], [3], [5]] :: ·)) checked344)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4, 6], [0], [2, 7], [3], [5]] :: ·)) checked345)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [6], [0, 2, 7], [3], [5]] :: ·)) checked346)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [6], [0, 2, 7], [3], [5]] :: ·)) checked347)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4, 6], [0, 2, 7], [3], [5]] :: ·)) checked348)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4, 6], [0], [2], [7], [3, 5]] :: ·)) checked349)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [6], [0, 2], [7], [3, 5]] :: ·)) checked350)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4, 6], [0, 2], [7], [3, 5]] :: ·)) checked351)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [6], [0], [2, 7], [3, 5]] :: ·)) checked352)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4, 6], [0], [2, 7], [3, 5]] :: ·)) checked353)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4, 6], [0, 2, 7], [3, 5]] :: ·)) checked354)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4, 6], [0, 2, 7], [3, 5]] :: ·)) checked355)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out358 : List Schedule := [] ++ (out343.map ([[1], [4], [0, 6], [2, 3], [7], [5]] :: ·) ++
  out356.map ([[1], [4], [0, 6], [2], [3, 7], [5]] :: ·) ++
  out357.map ([[1], [4], [0], [6], [2, 3, 7], [5]] :: ·) ++
  out284.map ([[1, 4], [0], [6], [2, 3, 7], [5]] :: ·) ++ [])

theorem checked358 : fastSearch 1 11 [1, 4, 0, 6, 2, 3, 7, 5] = out358 :=
  (fastSearch_step 1 10 [1, 4, 0, 6, 2, 3, 7, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 4, 0, 6, 2, 3, 7, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 10 (afterEvent e)).map (e :: ·)) next358).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0, 6], [2, 3], [7], [5]] :: ·)) checked343)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0, 6], [2], [3, 7], [5]] :: ·)) checked356)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0], [6], [2, 3, 7], [5]] :: ·)) checked357)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0], [6], [2, 3, 7], [5]] :: ·)) checked284)
      (rfl : ([] : List Schedule) = [])))))))

def out369 : List Schedule := [] ++ (out359.map ([[1], [4], [0, 2, 6], [7], [3], [5]] :: ·) ++
  out360.map ([[1, 4], [0, 2, 6], [7], [3], [5]] :: ·) ++
  out361.map ([[1], [4], [0, 2], [6, 7], [3], [5]] :: ·) ++
  out362.map ([[1], [4], [0], [2, 6, 7], [3], [5]] :: ·) ++
  out319.map ([[1, 4], [0], [2, 6, 7], [3], [5]] :: ·) ++
  out363.map ([[1, 4], [0, 2, 6, 7], [3], [5]] :: ·) ++
  out364.map ([[1], [4], [0, 2], [6], [7], [3, 5]] :: ·) ++
  out365.map ([[1], [4], [0], [2, 6], [7], [3, 5]] :: ·) ++
  out366.map ([[1], [4], [0], [2], [6, 7], [3, 5]] :: ·) ++
  out367.map ([[1, 4], [0, 2], [6, 7], [3, 5]] :: ·) ++
  out368.map ([[1, 4], [0, 2, 6, 7], [3, 5]] :: ·) ++ [])

theorem checked369 : fastSearch 1 11 [1, 4, 0, 2, 6, 7, 3, 5] = out369 :=
  (fastSearch_step 1 10 [1, 4, 0, 2, 6, 7, 3, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 4, 0, 2, 6, 7, 3, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 10 (afterEvent e)).map (e :: ·)) next369).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0, 2, 6], [7], [3], [5]] :: ·)) checked359)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0, 2, 6], [7], [3], [5]] :: ·)) checked360)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0, 2], [6, 7], [3], [5]] :: ·)) checked361)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0], [2, 6, 7], [3], [5]] :: ·)) checked362)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0], [2, 6, 7], [3], [5]] :: ·)) checked319)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0, 2, 6, 7], [3], [5]] :: ·)) checked363)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0, 2], [6], [7], [3, 5]] :: ·)) checked364)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0], [2, 6], [7], [3, 5]] :: ·)) checked365)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0], [2], [6, 7], [3, 5]] :: ·)) checked366)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0, 2], [6, 7], [3, 5]] :: ·)) checked367)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0, 2, 6, 7], [3, 5]] :: ·)) checked368)
      (rfl : ([] : List Schedule) = []))))))))))))))

def out380 : List Schedule := [] ++ (out371.map ([[1], [4], [0, 6, 7], [2], [3], [5]] :: ·) ++
  out372.map ([[1, 4], [0, 6, 7], [2], [3], [5]] :: ·) ++
  out373.map ([[1], [4], [0, 6], [7], [2, 3], [5]] :: ·) ++
  out374.map ([[1], [4], [0], [6, 7], [2, 3], [5]] :: ·) ++
  out352.map ([[1], [4], [0, 6], [7], [2], [3, 5]] :: ·) ++
  out375.map ([[1], [4], [0], [6, 7], [2], [3, 5]] :: ·) ++
  out376.map ([[1], [4], [0], [6], [7], [2, 3, 5]] :: ·) ++
  out377.map ([[1, 4], [0], [6], [7], [2, 3, 5]] :: ·) ++
  out378.map ([[1], [4], [0, 6, 7], [2, 3, 5]] :: ·) ++
  out379.map ([[1, 4], [0, 6, 7], [2, 3, 5]] :: ·) ++ [])

theorem checked380 : fastSearch 1 10 [1, 4, 0, 6, 7, 2, 3, 5] = out380 :=
  (fastSearch_step 1 9 [1, 4, 0, 6, 7, 2, 3, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 4, 0, 6, 7, 2, 3, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 9 (afterEvent e)).map (e :: ·)) next380).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0, 6, 7], [2], [3], [5]] :: ·)) checked371)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0, 6, 7], [2], [3], [5]] :: ·)) checked372)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0, 6], [7], [2, 3], [5]] :: ·)) checked373)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0], [6, 7], [2, 3], [5]] :: ·)) checked374)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0, 6], [7], [2], [3, 5]] :: ·)) checked352)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0], [6, 7], [2], [3, 5]] :: ·)) checked375)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0], [6], [7], [2, 3, 5]] :: ·)) checked376)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0], [6], [7], [2, 3, 5]] :: ·)) checked377)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0, 6, 7], [2, 3, 5]] :: ·)) checked378)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0, 6, 7], [2, 3, 5]] :: ·)) checked379)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out385 : List Schedule := [] ++ (out370.map ([[1], [0, 4, 6], [2], [7], [3], [5]] :: ·) ++
  out380.map ([[1], [0, 4], [6], [2, 7], [3], [5]] :: ·) ++
  out381.map ([[1], [0], [4, 6], [2, 7], [3], [5]] :: ·) ++
  out365.map ([[1], [0, 4], [6], [2], [7], [3, 5]] :: ·) ++
  out382.map ([[1], [0], [4, 6], [2], [7], [3, 5]] :: ·) ++
  out383.map ([[1], [0], [4], [6], [2, 7], [3, 5]] :: ·) ++
  out384.map ([[1], [0, 4, 6], [2, 7], [3, 5]] :: ·) ++ [])

theorem checked385 : fastSearch 1 11 [1, 0, 4, 6, 2, 7, 3, 5] = out385 :=
  (fastSearch_step 1 10 [1, 0, 4, 6, 2, 7, 3, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 4, 6, 2, 7, 3, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 10 (afterEvent e)).map (e :: ·)) next385).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 4, 6], [2], [7], [3], [5]] :: ·)) checked370)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 4], [6], [2, 7], [3], [5]] :: ·)) checked380)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [4, 6], [2, 7], [3], [5]] :: ·)) checked381)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 4], [6], [2], [7], [3, 5]] :: ·)) checked365)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [4, 6], [2], [7], [3, 5]] :: ·)) checked382)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [4], [6], [2, 7], [3, 5]] :: ·)) checked383)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 4, 6], [2, 7], [3, 5]] :: ·)) checked384)
      (rfl : ([] : List Schedule) = []))))))))))

def out386 : List Schedule := [] ++ (out358.map ([[1], [0, 4], [2, 6], [3], [7], [5]] :: ·) ++
  out369.map ([[1], [0, 4], [2], [6], [3, 7], [5]] :: ·) ++
  out385.map ([[1], [0], [4], [2, 6], [3, 7], [5]] :: ·) ++ [])

theorem checked386 : fastSearch 1 12 [1, 0, 4, 2, 6, 3, 7, 5] = out386 :=
  (fastSearch_step 1 11 [1, 0, 4, 2, 6, 3, 7, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 4, 2, 6, 3, 7, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 11 (afterEvent e)).map (e :: ·)) next386).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 4], [2, 6], [3], [7], [5]] :: ·)) checked358)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 4], [2], [6], [3, 7], [5]] :: ·)) checked369)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [4], [2, 6], [3, 7], [5]] :: ·)) checked385)
      (rfl : ([] : List Schedule) = []))))))

def out389 : List Schedule := [] ++ (out4.map ([[0, 1, 2], [4], [3], [6], [5], [7]] :: ·) ++
  out294.map ([[0], [1], [2, 4], [3, 6], [5], [7]] :: ·) ++
  out295.map ([[0, 1, 2, 4], [3, 6], [5], [7]] :: ·) ++
  out309.map ([[0], [1], [2, 4], [3], [6], [5, 7]] :: ·) ++
  out310.map ([[0, 1, 2, 4], [3], [6], [5, 7]] :: ·) ++
  out341.map ([[0], [1], [2], [4], [3, 6], [5, 7]] :: ·) ++
  out342.map ([[0, 1, 2], [4], [3, 6], [5, 7]] :: ·) ++
  out386.map ([[0, 1], [2, 4], [3, 6], [5, 7]] :: ·) ++
  out387.map ([[0], [1, 2, 4], [3, 6], [5, 7]] :: ·) ++
  out388.map ([[0, 1, 2, 4], [3, 6], [5, 7]] :: ·) ++ [])

theorem checked389 : fastSearch 1 13 [0, 1, 2, 4, 3, 6, 5, 7] = out389 :=
  (fastSearch_step 1 12 [0, 1, 2, 4, 3, 6, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 2, 4, 3, 6, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 12 (afterEvent e)).map (e :: ·)) next389).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [4], [3], [6], [5], [7]] :: ·)) checked4)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 4], [3, 6], [5], [7]] :: ·)) checked294)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 4], [3, 6], [5], [7]] :: ·)) checked295)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 4], [3], [6], [5, 7]] :: ·)) checked309)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 4], [3], [6], [5, 7]] :: ·)) checked310)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2], [4], [3, 6], [5, 7]] :: ·)) checked341)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [4], [3, 6], [5, 7]] :: ·)) checked342)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2, 4], [3, 6], [5, 7]] :: ·)) checked386)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 4], [3, 6], [5, 7]] :: ·)) checked387)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 4], [3, 6], [5, 7]] :: ·)) checked388)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out397 : List Schedule := [] ++ (out394.map ([[1], [0, 6], [3], [2, 5], [4], [7]] :: ·) ++
  out395.map ([[1], [0, 6], [3], [2], [5], [4, 7]] :: ·) ++
  out396.map ([[1], [0], [6], [3], [2, 5], [4, 7]] :: ·) ++ [])

theorem checked397 : fastSearch 1 12 [1, 0, 6, 3, 2, 5, 4, 7] = out397 :=
  (fastSearch_step 1 11 [1, 0, 6, 3, 2, 5, 4, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 6, 3, 2, 5, 4, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 11 (afterEvent e)).map (e :: ·)) next397).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 6], [3], [2, 5], [4], [7]] :: ·)) checked394)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 6], [3], [2], [5], [4, 7]] :: ·)) checked395)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [6], [3], [2, 5], [4, 7]] :: ·)) checked396)
      (rfl : ([] : List Schedule) = []))))))

def out412 : List Schedule := [] ++ (out401.map ([[0, 1, 2], [6], [3], [5], [7], [4]] :: ·) ++
  out402.map ([[0], [1], [2, 6], [3, 5], [7], [4]] :: ·) ++
  out403.map ([[0, 1, 2, 6], [3, 5], [7], [4]] :: ·) ++
  out404.map ([[0], [1], [2, 6], [3], [5, 7], [4]] :: ·) ++
  out405.map ([[0, 1, 2, 6], [3], [5, 7], [4]] :: ·) ++
  out406.map ([[0], [1], [2], [6], [3, 5, 7], [4]] :: ·) ++
  out407.map ([[0, 1], [2], [6], [3, 5, 7], [4]] :: ·) ++
  out408.map ([[0], [1, 2], [6], [3, 5, 7], [4]] :: ·) ++
  out409.map ([[0, 1, 2], [6], [3, 5, 7], [4]] :: ·) ++
  out410.map ([[0], [1, 2, 6], [3, 5, 7], [4]] :: ·) ++
  out411.map ([[0, 1, 2, 6], [3, 5, 7], [4]] :: ·) ++ [])

theorem checked412 : fastSearch 1 12 [0, 1, 2, 6, 3, 5, 7, 4] = out412 :=
  (fastSearch_step 1 11 [0, 1, 2, 6, 3, 5, 7, 4]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 2, 6, 3, 5, 7, 4] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 11 (afterEvent e)).map (e :: ·)) next412).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [6], [3], [5], [7], [4]] :: ·)) checked401)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 6], [3, 5], [7], [4]] :: ·)) checked402)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 6], [3, 5], [7], [4]] :: ·)) checked403)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 6], [3], [5, 7], [4]] :: ·)) checked404)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 6], [3], [5, 7], [4]] :: ·)) checked405)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2], [6], [3, 5, 7], [4]] :: ·)) checked406)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2], [6], [3, 5, 7], [4]] :: ·)) checked407)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2], [6], [3, 5, 7], [4]] :: ·)) checked408)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [6], [3, 5, 7], [4]] :: ·)) checked409)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 6], [3, 5, 7], [4]] :: ·)) checked410)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 6], [3, 5, 7], [4]] :: ·)) checked411)
      (rfl : ([] : List Schedule) = []))))))))))))))

def out416 : List Schedule := [] ++ (out5.map ([[0, 1, 2], [3], [6], [5], [4], [7]] :: ·) ++
  out393.map ([[0], [1], [2, 3, 6], [5], [4], [7]] :: ·) ++
  out397.map ([[0, 1], [2, 3, 6], [5], [4], [7]] :: ·) ++
  out398.map ([[0, 1, 2, 3, 6], [5], [4], [7]] :: ·) ++
  out399.map ([[0], [1], [2, 3], [6], [5], [4, 7]] :: ·) ++
  out400.map ([[0, 1, 2, 3], [6], [5], [4, 7]] :: ·) ++
  out412.map ([[0], [1], [2], [3, 6], [5], [4, 7]] :: ·) ++
  out413.map ([[0, 1, 2], [3, 6], [5], [4, 7]] :: ·) ++
  out414.map ([[0], [1, 2, 3, 6], [5], [4, 7]] :: ·) ++
  out415.map ([[0, 1, 2, 3, 6], [5], [4, 7]] :: ·) ++ [])

theorem checked416 : fastSearch 1 13 [0, 1, 2, 3, 6, 5, 4, 7] = out416 :=
  (fastSearch_step 1 12 [0, 1, 2, 3, 6, 5, 4, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 2, 3, 6, 5, 4, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 12 (afterEvent e)).map (e :: ·)) next416).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [3], [6], [5], [4], [7]] :: ·)) checked5)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 3, 6], [5], [4], [7]] :: ·)) checked393)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2, 3, 6], [5], [4], [7]] :: ·)) checked397)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3, 6], [5], [4], [7]] :: ·)) checked398)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 3], [6], [5], [4, 7]] :: ·)) checked399)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3], [6], [5], [4, 7]] :: ·)) checked400)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2], [3, 6], [5], [4, 7]] :: ·)) checked412)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [3, 6], [5], [4, 7]] :: ·)) checked413)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 3, 6], [5], [4, 7]] :: ·)) checked414)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3, 6], [5], [4, 7]] :: ·)) checked415)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out430 : List Schedule := [] ++ (out418.map ([[1], [2, 6], [0, 5], [3], [4], [7]] :: ·) ++
  out419.map ([[1], [2, 6], [0], [5], [3, 4], [7]] :: ·) ++
  out420.map ([[1], [2], [6], [0, 5], [3, 4], [7]] :: ·) ++
  out421.map ([[1, 2, 6], [0, 5], [3, 4], [7]] :: ·) ++
  out422.map ([[1], [2, 6], [0], [5], [3], [4, 7]] :: ·) ++
  out423.map ([[1], [2], [6], [0, 5], [3], [4, 7]] :: ·) ++
  out424.map ([[1, 2, 6], [0, 5], [3], [4, 7]] :: ·) ++
  out425.map ([[1], [2], [6], [0], [5], [3, 4, 7]] :: ·) ++
  out426.map ([[1, 2], [6], [0], [5], [3, 4, 7]] :: ·) ++
  out427.map ([[1, 2, 6], [0], [5], [3, 4, 7]] :: ·) ++
  out428.map ([[1], [2, 6], [0, 5], [3, 4, 7]] :: ·) ++
  out429.map ([[1, 2, 6], [0, 5], [3, 4, 7]] :: ·) ++ [])

theorem checked430 : fastSearch 1 11 [1, 2, 6, 0, 5, 3, 4, 7] = out430 :=
  (fastSearch_step 1 10 [1, 2, 6, 0, 5, 3, 4, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 2, 6, 0, 5, 3, 4, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 10 (afterEvent e)).map (e :: ·)) next430).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2, 6], [0, 5], [3], [4], [7]] :: ·)) checked418)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2, 6], [0], [5], [3, 4], [7]] :: ·)) checked419)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [6], [0, 5], [3, 4], [7]] :: ·)) checked420)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2, 6], [0, 5], [3, 4], [7]] :: ·)) checked421)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2, 6], [0], [5], [3], [4, 7]] :: ·)) checked422)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [6], [0, 5], [3], [4, 7]] :: ·)) checked423)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2, 6], [0, 5], [3], [4, 7]] :: ·)) checked424)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [6], [0], [5], [3, 4, 7]] :: ·)) checked425)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [6], [0], [5], [3, 4, 7]] :: ·)) checked426)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2, 6], [0], [5], [3, 4, 7]] :: ·)) checked427)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2, 6], [0, 5], [3, 4, 7]] :: ·)) checked428)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2, 6], [0, 5], [3, 4, 7]] :: ·)) checked429)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out434 : List Schedule := [] ++ (out430.map ([[1], [2], [0, 6], [3, 5], [4], [7]] :: ·) ++
  out431.map ([[1], [2], [0, 6], [3], [5], [4, 7]] :: ·) ++
  out432.map ([[1], [2], [0], [6], [3, 5], [4, 7]] :: ·) ++
  out433.map ([[1, 2], [0, 6], [3, 5], [4, 7]] :: ·) ++ [])

theorem checked434 : fastSearch 1 12 [1, 2, 0, 6, 3, 5, 4, 7] = out434 :=
  (fastSearch_step 1 11 [1, 2, 0, 6, 3, 5, 4, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 2, 0, 6, 3, 5, 4, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 11 (afterEvent e)).map (e :: ·)) next434).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [0, 6], [3, 5], [4], [7]] :: ·)) checked430)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [0, 6], [3], [5], [4, 7]] :: ·)) checked431)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [0], [6], [3, 5], [4, 7]] :: ·)) checked432)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [0, 6], [3, 5], [4, 7]] :: ·)) checked433)
      (rfl : ([] : List Schedule) = [])))))))

def out439 : List Schedule := [] ++ (out435.map ([[1], [2], [0, 3, 6], [5], [7], [4]] :: ·) ++
  out436.map ([[1, 2], [0, 3, 6], [5], [7], [4]] :: ·) ++
  out437.map ([[1], [2], [0, 3], [6], [5, 7], [4]] :: ·) ++
  out438.map ([[1], [2], [0], [3, 6], [5, 7], [4]] :: ·) ++ [])

theorem checked439 : fastSearch 1 12 [1, 2, 0, 3, 6, 5, 7, 4] = out439 :=
  (fastSearch_step 1 11 [1, 2, 0, 3, 6, 5, 7, 4]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 2, 0, 3, 6, 5, 7, 4] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 11 (afterEvent e)).map (e :: ·)) next439).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [0, 3, 6], [5], [7], [4]] :: ·)) checked435)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [0, 3, 6], [5], [7], [4]] :: ·)) checked436)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [0, 3], [6], [5, 7], [4]] :: ·)) checked437)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [0], [3, 6], [5, 7], [4]] :: ·)) checked438)
      (rfl : ([] : List Schedule) = [])))))))

def out443 : List Schedule := [] ++ (out440.map ([[1], [0, 3], [2, 6], [5], [7], [4]] :: ·) ++
  out441.map ([[1], [0, 3], [2], [6], [5, 7], [4]] :: ·) ++
  out442.map ([[1], [0], [3], [2, 6], [5, 7], [4]] :: ·) ++ [])

theorem checked443 : fastSearch 1 12 [1, 0, 3, 2, 6, 5, 7, 4] = out443 :=
  (fastSearch_step 1 11 [1, 0, 3, 2, 6, 5, 7, 4]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 3, 2, 6, 5, 7, 4] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 11 (afterEvent e)).map (e :: ·)) next443).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3], [2, 6], [5], [7], [4]] :: ·)) checked440)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3], [2], [6], [5, 7], [4]] :: ·)) checked441)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [3], [2, 6], [5, 7], [4]] :: ·)) checked442)
      (rfl : ([] : List Schedule) = []))))))

def out448 : List Schedule := [] ++ (out445.map ([[1], [0, 6], [2, 5], [3], [7], [4]] :: ·) ++
  out446.map ([[1], [0, 6], [2], [5], [3, 7], [4]] :: ·) ++
  out447.map ([[1], [0], [6], [2, 5], [3, 7], [4]] :: ·) ++ [])

theorem checked448 : fastSearch 1 11 [1, 0, 6, 2, 5, 3, 7, 4] = out448 :=
  (fastSearch_step 1 10 [1, 0, 6, 2, 5, 3, 7, 4]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 6, 2, 5, 3, 7, 4] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 10 (afterEvent e)).map (e :: ·)) next448).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 6], [2, 5], [3], [7], [4]] :: ·)) checked445)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 6], [2], [5], [3, 7], [4]] :: ·)) checked446)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [6], [2, 5], [3, 7], [4]] :: ·)) checked447)
      (rfl : ([] : List Schedule) = []))))))

def out451 : List Schedule := [] ++ (out444.map ([[1], [0, 2, 6], [3], [5], [7], [4]] :: ·) ++
  out432.map ([[1], [0, 2], [6], [3, 5], [7], [4]] :: ·) ++
  out448.map ([[1], [0], [2, 6], [3, 5], [7], [4]] :: ·) ++
  out438.map ([[1], [0, 2], [6], [3], [5, 7], [4]] :: ·) ++
  out449.map ([[1], [0], [2, 6], [3], [5, 7], [4]] :: ·) ++
  out407.map ([[1], [0], [2], [6], [3, 5, 7], [4]] :: ·) ++
  out450.map ([[1], [0, 2, 6], [3, 5, 7], [4]] :: ·) ++ [])

theorem checked451 : fastSearch 1 12 [1, 0, 2, 6, 3, 5, 7, 4] = out451 :=
  (fastSearch_step 1 11 [1, 0, 2, 6, 3, 5, 7, 4]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 2, 6, 3, 5, 7, 4] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 11 (afterEvent e)).map (e :: ·)) next451).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2, 6], [3], [5], [7], [4]] :: ·)) checked444)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2], [6], [3, 5], [7], [4]] :: ·)) checked432)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [2, 6], [3, 5], [7], [4]] :: ·)) checked448)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2], [6], [3], [5, 7], [4]] :: ·)) checked438)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [2, 6], [3], [5, 7], [4]] :: ·)) checked449)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [2], [6], [3, 5, 7], [4]] :: ·)) checked407)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2, 6], [3, 5, 7], [4]] :: ·)) checked450)
      (rfl : ([] : List Schedule) = []))))))))))

def out452 : List Schedule := [] ++ (out417.map ([[1], [0, 2, 3], [6], [5], [4], [7]] :: ·) ++
  out434.map ([[1], [0, 2], [3, 6], [5], [4], [7]] :: ·) ++
  out397.map ([[1], [0], [2, 3, 6], [5], [4], [7]] :: ·) ++
  out439.map ([[1], [0, 2], [3], [6], [5], [4, 7]] :: ·) ++
  out443.map ([[1], [0], [2, 3], [6], [5], [4, 7]] :: ·) ++
  out451.map ([[1], [0], [2], [3, 6], [5], [4, 7]] :: ·) ++ [])

theorem checked452 : fastSearch 1 13 [1, 0, 2, 3, 6, 5, 4, 7] = out452 :=
  (fastSearch_step 1 12 [1, 0, 2, 3, 6, 5, 4, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 2, 3, 6, 5, 4, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 12 (afterEvent e)).map (e :: ·)) next452).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2, 3], [6], [5], [4], [7]] :: ·)) checked417)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2], [3, 6], [5], [4], [7]] :: ·)) checked434)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [2, 3, 6], [5], [4], [7]] :: ·)) checked397)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2], [3], [6], [5], [4, 7]] :: ·)) checked439)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [2, 3], [6], [5], [4, 7]] :: ·)) checked443)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [2], [3, 6], [5], [4, 7]] :: ·)) checked451)
      (rfl : ([] : List Schedule) = [])))))))))

def out471 : List Schedule := [] ++ (out467.map ([[1], [3], [0, 5], [4, 7], [2], [6]] :: ·) ++
  out468.map ([[1], [3], [0, 5], [4], [7], [2, 6]] :: ·) ++
  out469.map ([[1], [3], [0], [5], [4, 7], [2, 6]] :: ·) ++
  out470.map ([[1, 3], [0, 5], [4, 7], [2, 6]] :: ·) ++ [])

theorem checked471 : fastSearch 1 11 [1, 3, 0, 5, 4, 7, 2, 6] = out471 :=
  (fastSearch_step 1 10 [1, 3, 0, 5, 4, 7, 2, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 3, 0, 5, 4, 7, 2, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 10 (afterEvent e)).map (e :: ·)) next471).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0, 5], [4, 7], [2], [6]] :: ·)) checked467)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0, 5], [4], [7], [2, 6]] :: ·)) checked468)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0], [5], [4, 7], [2, 6]] :: ·)) checked469)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0, 5], [4, 7], [2, 6]] :: ·)) checked470)
      (rfl : ([] : List Schedule) = [])))))))

def out473 : List Schedule := [] ++ (out466.map ([[1], [0, 3, 5], [4], [2], [7], [6]] :: ·) ++
  out471.map ([[1], [0, 3], [5], [4], [2, 7], [6]] :: ·) ++
  out472.map ([[1], [0], [3, 5], [4], [2, 7], [6]] :: ·) ++ [])

theorem checked473 : fastSearch 1 12 [1, 0, 3, 5, 4, 2, 7, 6] = out473 :=
  (fastSearch_step 1 11 [1, 0, 3, 5, 4, 2, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 3, 5, 4, 2, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 11 (afterEvent e)).map (e :: ·)) next473).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3, 5], [4], [2], [7], [6]] :: ·)) checked466)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3], [5], [4], [2, 7], [6]] :: ·)) checked471)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [3, 5], [4], [2, 7], [6]] :: ·)) checked472)
      (rfl : ([] : List Schedule) = []))))))

def out487 : List Schedule := [] ++ (out477.map ([[0, 1, 4], [3], [7], [2], [5], [6]] :: ·) ++
  out478.map ([[0], [1], [4], [3, 7], [2, 5], [6]] :: ·) ++
  out479.map ([[0, 1, 4], [3, 7], [2, 5], [6]] :: ·) ++
  out480.map ([[0], [1], [4], [3, 7], [2], [5, 6]] :: ·) ++
  out481.map ([[0, 1, 4], [3, 7], [2], [5, 6]] :: ·) ++
  out482.map ([[0], [1], [4], [3], [7], [2, 5, 6]] :: ·) ++
  out483.map ([[0, 1], [4], [3], [7], [2, 5, 6]] :: ·) ++
  out484.map ([[0], [1, 4], [3], [7], [2, 5, 6]] :: ·) ++
  out485.map ([[0, 1, 4], [3], [7], [2, 5, 6]] :: ·) ++
  out486.map ([[0, 1, 4], [3, 7], [2, 5, 6]] :: ·) ++ [])

theorem checked487 : fastSearch 1 11 [0, 1, 4, 3, 7, 2, 5, 6] = out487 :=
  (fastSearch_step 1 10 [0, 1, 4, 3, 7, 2, 5, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 4, 3, 7, 2, 5, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 10 (afterEvent e)).map (e :: ·)) next487).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [3], [7], [2], [5], [6]] :: ·)) checked477)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4], [3, 7], [2, 5], [6]] :: ·)) checked478)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [3, 7], [2, 5], [6]] :: ·)) checked479)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4], [3, 7], [2], [5, 6]] :: ·)) checked480)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [3, 7], [2], [5, 6]] :: ·)) checked481)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4], [3], [7], [2, 5, 6]] :: ·)) checked482)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [4], [3], [7], [2, 5, 6]] :: ·)) checked483)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4], [3], [7], [2, 5, 6]] :: ·)) checked484)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [3], [7], [2, 5, 6]] :: ·)) checked485)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [3, 7], [2, 5, 6]] :: ·)) checked486)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out494 : List Schedule := [] ++ (out476.map ([[0, 1, 3], [4], [2], [7], [5], [6]] :: ·) ++
  out487.map ([[0], [1], [3, 4], [2, 7], [5], [6]] :: ·) ++
  out488.map ([[0, 1, 3, 4], [2, 7], [5], [6]] :: ·) ++
  out235.map ([[0], [1], [3, 4], [2], [7], [5, 6]] :: ·) ++
  out236.map ([[0, 1, 3, 4], [2], [7], [5, 6]] :: ·) ++
  out489.map ([[0], [1], [3], [4], [2, 7], [5, 6]] :: ·) ++
  out490.map ([[0, 1, 3], [4], [2, 7], [5, 6]] :: ·) ++
  out491.map ([[0, 1], [3, 4], [2, 7], [5, 6]] :: ·) ++
  out492.map ([[0], [1, 3, 4], [2, 7], [5, 6]] :: ·) ++
  out493.map ([[0, 1, 3, 4], [2, 7], [5, 6]] :: ·) ++ [])

theorem checked494 : fastSearch 1 12 [0, 1, 3, 4, 2, 7, 5, 6] = out494 :=
  (fastSearch_step 1 11 [0, 1, 3, 4, 2, 7, 5, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 3, 4, 2, 7, 5, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 11 (afterEvent e)).map (e :: ·)) next494).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [4], [2], [7], [5], [6]] :: ·)) checked476)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3, 4], [2, 7], [5], [6]] :: ·)) checked487)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3, 4], [2, 7], [5], [6]] :: ·)) checked488)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3, 4], [2], [7], [5, 6]] :: ·)) checked235)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3, 4], [2], [7], [5, 6]] :: ·)) checked236)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3], [4], [2, 7], [5, 6]] :: ·)) checked489)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [4], [2, 7], [5, 6]] :: ·)) checked490)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [3, 4], [2, 7], [5, 6]] :: ·)) checked491)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3, 4], [2, 7], [5, 6]] :: ·)) checked492)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3, 4], [2, 7], [5, 6]] :: ·)) checked493)
      (rfl : ([] : List Schedule) = [])))))))))))))

end MarkedDeterminantCoverage1
