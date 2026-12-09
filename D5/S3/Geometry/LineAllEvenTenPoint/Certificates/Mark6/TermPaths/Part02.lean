/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/TermPaths/Part02
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/TermPaths/Part02.checked261
   digest: Combine exact sweep branches for mark 6. -/
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark6.TermPaths.Part01

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage6

set_option maxRecDepth 200000
set_option maxHeartbeats 0

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

def out261 : List Schedule := [] ++ (out244.map ([[2, 4], [0, 5], [1], [3], [7], [6]] :: ·) ++
  out245.map ([[2, 4], [0], [5], [1, 3], [7], [6]] :: ·) ++
  out246.map ([[2], [4], [0, 5], [1, 3], [7], [6]] :: ·) ++
  out247.map ([[2, 4], [0], [5], [1], [3, 7], [6]] :: ·) ++
  out258.map ([[2], [4], [0, 5], [1], [3, 7], [6]] :: ·) ++
  out259.map ([[2], [4], [0], [5], [1, 3, 7], [6]] :: ·) ++
  out260.map ([[2, 4], [0, 5], [1, 3, 7], [6]] :: ·) ++ [])

theorem checked261 : fastSearch 6 11 [2, 4, 0, 5, 1, 3, 7, 6] = out261 :=
  (fastSearch_step 6 10 [2, 4, 0, 5, 1, 3, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [2, 4, 0, 5, 1, 3, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 10 (afterEvent e)).map (e :: ·)) next261).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [0, 5], [1], [3], [7], [6]] :: ·)) checked244)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [0], [5], [1, 3], [7], [6]] :: ·)) checked245)
      (congrArg₂ List.append (congrArg (List.map ([[2], [4], [0, 5], [1, 3], [7], [6]] :: ·)) checked246)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [0], [5], [1], [3, 7], [6]] :: ·)) checked247)
      (congrArg₂ List.append (congrArg (List.map ([[2], [4], [0, 5], [1], [3, 7], [6]] :: ·)) checked258)
      (congrArg₂ List.append (congrArg (List.map ([[2], [4], [0], [5], [1, 3, 7], [6]] :: ·)) checked259)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [0, 5], [1, 3, 7], [6]] :: ·)) checked260)
      (rfl : ([] : List Schedule) = []))))))))))

def out271 : List Schedule := [] ++ (out262.map ([[2, 4], [0, 1], [5], [7], [3], [6]] :: ·) ++
  out247.map ([[2, 4], [0], [1, 5], [7], [3], [6]] :: ·) ++
  out263.map ([[2], [4], [0, 1, 5], [7], [3], [6]] :: ·) ++
  out264.map ([[2, 4], [0], [1], [5, 7], [3], [6]] :: ·) ++
  out265.map ([[2], [4], [0, 1], [5, 7], [3], [6]] :: ·) ++
  out266.map ([[2], [4], [0], [1, 5, 7], [3], [6]] :: ·) ++
  out186.map ([[2], [4], [0, 1, 5], [7], [3, 6]] :: ·) ++
  out267.map ([[2, 4], [0, 1], [5, 7], [3, 6]] :: ·) ++
  out268.map ([[2], [4], [0], [1, 5, 7], [3, 6]] :: ·) ++
  out269.map ([[2], [4], [0, 1, 5, 7], [3, 6]] :: ·) ++
  out270.map ([[2, 4], [0, 1, 5, 7], [3, 6]] :: ·) ++ [])

theorem checked271 : fastSearch 6 11 [2, 4, 0, 1, 5, 7, 3, 6] = out271 :=
  (fastSearch_step 6 10 [2, 4, 0, 1, 5, 7, 3, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [2, 4, 0, 1, 5, 7, 3, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 10 (afterEvent e)).map (e :: ·)) next271).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [0, 1], [5], [7], [3], [6]] :: ·)) checked262)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [0], [1, 5], [7], [3], [6]] :: ·)) checked247)
      (congrArg₂ List.append (congrArg (List.map ([[2], [4], [0, 1, 5], [7], [3], [6]] :: ·)) checked263)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [0], [1], [5, 7], [3], [6]] :: ·)) checked264)
      (congrArg₂ List.append (congrArg (List.map ([[2], [4], [0, 1], [5, 7], [3], [6]] :: ·)) checked265)
      (congrArg₂ List.append (congrArg (List.map ([[2], [4], [0], [1, 5, 7], [3], [6]] :: ·)) checked266)
      (congrArg₂ List.append (congrArg (List.map ([[2], [4], [0, 1, 5], [7], [3, 6]] :: ·)) checked186)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [0, 1], [5, 7], [3, 6]] :: ·)) checked267)
      (congrArg₂ List.append (congrArg (List.map ([[2], [4], [0], [1, 5, 7], [3, 6]] :: ·)) checked268)
      (congrArg₂ List.append (congrArg (List.map ([[2], [4], [0, 1, 5, 7], [3, 6]] :: ·)) checked269)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [0, 1, 5, 7], [3, 6]] :: ·)) checked270)
      (rfl : ([] : List Schedule) = []))))))))))))))

def out284 : List Schedule := [] ++ (out251.map ([[2, 4], [0, 5], [7], [1], [3], [6]] :: ·) ++
  out273.map ([[2, 4], [0], [5, 7], [1], [3], [6]] :: ·) ++
  out274.map ([[2], [4], [0, 5, 7], [1], [3], [6]] :: ·) ++
  out275.map ([[2, 4], [0], [5], [7], [1, 3], [6]] :: ·) ++
  out276.map ([[2], [4], [0, 5], [7], [1, 3], [6]] :: ·) ++
  out277.map ([[2], [4], [0], [5, 7], [1, 3], [6]] :: ·) ++
  out278.map ([[2, 4], [0, 5, 7], [1, 3], [6]] :: ·) ++
  out279.map ([[2], [4], [0, 5, 7], [1], [3, 6]] :: ·) ++
  out280.map ([[2, 4], [0, 5], [7], [1, 3, 6]] :: ·) ++
  out281.map ([[2, 4], [0], [5, 7], [1, 3, 6]] :: ·) ++
  out282.map ([[2], [4], [0, 5, 7], [1, 3, 6]] :: ·) ++
  out283.map ([[2, 4], [0, 5, 7], [1, 3, 6]] :: ·) ++ [])

theorem checked284 : fastSearch 6 10 [2, 4, 0, 5, 7, 1, 3, 6] = out284 :=
  (fastSearch_step 6 9 [2, 4, 0, 5, 7, 1, 3, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [2, 4, 0, 5, 7, 1, 3, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 9 (afterEvent e)).map (e :: ·)) next284).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [0, 5], [7], [1], [3], [6]] :: ·)) checked251)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [0], [5, 7], [1], [3], [6]] :: ·)) checked273)
      (congrArg₂ List.append (congrArg (List.map ([[2], [4], [0, 5, 7], [1], [3], [6]] :: ·)) checked274)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [0], [5], [7], [1, 3], [6]] :: ·)) checked275)
      (congrArg₂ List.append (congrArg (List.map ([[2], [4], [0, 5], [7], [1, 3], [6]] :: ·)) checked276)
      (congrArg₂ List.append (congrArg (List.map ([[2], [4], [0], [5, 7], [1, 3], [6]] :: ·)) checked277)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [0, 5, 7], [1, 3], [6]] :: ·)) checked278)
      (congrArg₂ List.append (congrArg (List.map ([[2], [4], [0, 5, 7], [1], [3, 6]] :: ·)) checked279)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [0, 5], [7], [1, 3, 6]] :: ·)) checked280)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [0], [5, 7], [1, 3, 6]] :: ·)) checked281)
      (congrArg₂ List.append (congrArg (List.map ([[2], [4], [0, 5, 7], [1, 3, 6]] :: ·)) checked282)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [0, 5, 7], [1, 3, 6]] :: ·)) checked283)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out286 : List Schedule := [] ++ (out272.map ([[2], [0, 4, 5], [1], [7], [3], [6]] :: ·) ++
  out284.map ([[2], [0, 4], [5], [1, 7], [3], [6]] :: ·) ++
  out285.map ([[2], [0], [4, 5], [1, 7], [3], [6]] :: ·) ++
  out219.map ([[2], [0, 4, 5], [1], [7], [3, 6]] :: ·) ++ [])

theorem checked286 : fastSearch 6 11 [2, 0, 4, 5, 1, 7, 3, 6] = out286 :=
  (fastSearch_step 6 10 [2, 0, 4, 5, 1, 7, 3, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [2, 0, 4, 5, 1, 7, 3, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 10 (afterEvent e)).map (e :: ·)) next286).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 4, 5], [1], [7], [3], [6]] :: ·)) checked272)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 4], [5], [1, 7], [3], [6]] :: ·)) checked284)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [4, 5], [1, 7], [3], [6]] :: ·)) checked285)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 4, 5], [1], [7], [3, 6]] :: ·)) checked219)
      (rfl : ([] : List Schedule) = [])))))))

def out287 : List Schedule := [] ++ (out261.map ([[2], [0, 4], [1, 5], [3], [7], [6]] :: ·) ++
  out271.map ([[2], [0, 4], [1], [5], [3, 7], [6]] :: ·) ++
  out286.map ([[2], [0], [4], [1, 5], [3, 7], [6]] :: ·) ++ [])

theorem checked287 : fastSearch 6 12 [2, 0, 4, 1, 5, 3, 7, 6] = out287 :=
  (fastSearch_step 6 11 [2, 0, 4, 1, 5, 3, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [2, 0, 4, 1, 5, 3, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 11 (afterEvent e)).map (e :: ·)) next287).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 4], [1, 5], [3], [7], [6]] :: ·)) checked261)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 4], [1], [5], [3, 7], [6]] :: ·)) checked271)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [4], [1, 5], [3, 7], [6]] :: ·)) checked286)
      (rfl : ([] : List Schedule) = []))))))

def out293 : List Schedule := [] ++ (out197.map ([[0, 2], [1, 4], [3], [5], [6], [7]] :: ·) ++
  out210.map ([[0, 2], [1], [4], [3, 5], [6], [7]] :: ·) ++
  out242.map ([[0], [2], [1, 4], [3, 5], [6], [7]] :: ·) ++
  out243.map ([[0, 2], [1, 4], [3, 5, 6], [7]] :: ·) ++
  out287.map ([[0, 2], [1, 4], [3, 5], [6, 7]] :: ·) ++
  out288.map ([[0], [2], [1], [4], [3], [5, 6, 7]] :: ·) ++
  out289.map ([[0, 2], [1, 4], [3], [5, 6, 7]] :: ·) ++
  out290.map ([[0, 2], [1], [4], [3, 5, 6, 7]] :: ·) ++
  out291.map ([[0], [2], [1, 4], [3, 5, 6, 7]] :: ·) ++
  out292.map ([[0, 2], [1, 4], [3, 5, 6, 7]] :: ·) ++ [])

theorem checked293 : fastSearch 6 13 [0, 2, 1, 4, 3, 5, 6, 7] = out293 :=
  (fastSearch_step 6 12 [0, 2, 1, 4, 3, 5, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 1, 4, 3, 5, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 12 (afterEvent e)).map (e :: ·)) next293).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1, 4], [3], [5], [6], [7]] :: ·)) checked197)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1], [4], [3, 5], [6], [7]] :: ·)) checked210)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 4], [3, 5], [6], [7]] :: ·)) checked242)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1, 4], [3, 5, 6], [7]] :: ·)) checked243)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1, 4], [3, 5], [6, 7]] :: ·)) checked287)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1], [4], [3], [5, 6, 7]] :: ·)) checked288)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1, 4], [3], [5, 6, 7]] :: ·)) checked289)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1], [4], [3, 5, 6, 7]] :: ·)) checked290)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 4], [3, 5, 6, 7]] :: ·)) checked291)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1, 4], [3, 5, 6, 7]] :: ·)) checked292)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out298 : List Schedule := [] ++ (out295.map ([[1], [0, 4], [3, 5], [2], [6], [7]] :: ·) ++
  out296.map ([[1], [0], [4], [3], [5], [2, 6, 7]] :: ·) ++
  out297.map ([[1], [0, 4], [3, 5], [2, 6, 7]] :: ·) ++ [])

theorem checked298 : fastSearch 6 12 [1, 0, 4, 3, 5, 2, 6, 7] = out298 :=
  (fastSearch_step 6 11 [1, 0, 4, 3, 5, 2, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 4, 3, 5, 2, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 11 (afterEvent e)).map (e :: ·)) next298).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 4], [3, 5], [2], [6], [7]] :: ·)) checked295)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [4], [3], [5], [2, 6, 7]] :: ·)) checked296)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 4], [3, 5], [2, 6, 7]] :: ·)) checked297)
      (rfl : ([] : List Schedule) = []))))))

def out309 : List Schedule := [] ++ (out299.map ([[0, 4], [1, 3], [5], [2], [6], [7]] :: ·) ++
  out300.map ([[0, 4], [1], [3, 5], [2], [6], [7]] :: ·) ++
  out301.map ([[0], [4], [1, 3, 5], [2], [6], [7]] :: ·) ++
  out302.map ([[0], [4], [1, 3, 5], [2, 6], [7]] :: ·) ++
  out303.map ([[0], [4], [1, 3, 5], [2], [6, 7]] :: ·) ++
  out304.map ([[0], [4], [1], [3], [5], [2, 6, 7]] :: ·) ++
  out305.map ([[0, 4], [1, 3], [5], [2, 6, 7]] :: ·) ++
  out306.map ([[0, 4], [1], [3, 5], [2, 6, 7]] :: ·) ++
  out307.map ([[0], [4], [1, 3, 5], [2, 6, 7]] :: ·) ++
  out308.map ([[0, 4], [1, 3, 5], [2, 6, 7]] :: ·) ++ [])

theorem checked309 : fastSearch 6 12 [0, 4, 1, 3, 5, 2, 6, 7] = out309 :=
  (fastSearch_step 6 11 [0, 4, 1, 3, 5, 2, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 4, 1, 3, 5, 2, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 11 (afterEvent e)).map (e :: ·)) next309).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [1, 3], [5], [2], [6], [7]] :: ·)) checked299)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [1], [3, 5], [2], [6], [7]] :: ·)) checked300)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [1, 3, 5], [2], [6], [7]] :: ·)) checked301)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [1, 3, 5], [2, 6], [7]] :: ·)) checked302)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [1, 3, 5], [2], [6, 7]] :: ·)) checked303)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [1], [3], [5], [2, 6, 7]] :: ·)) checked304)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [1, 3], [5], [2, 6, 7]] :: ·)) checked305)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [1], [3, 5], [2, 6, 7]] :: ·)) checked306)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [1, 3, 5], [2, 6, 7]] :: ·)) checked307)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [1, 3, 5], [2, 6, 7]] :: ·)) checked308)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out318 : List Schedule := [] ++ (out294.map ([[0, 1, 4], [3], [2], [5], [6], [7]] :: ·) ++
  out298.map ([[0, 1], [4], [3], [2, 5], [6], [7]] :: ·) ++
  out309.map ([[0], [1, 4], [3], [2, 5], [6], [7]] :: ·) ++
  out310.map ([[0, 1, 4], [3], [2], [5, 6], [7]] :: ·) ++
  out311.map ([[0, 1, 4], [3], [2, 5, 6], [7]] :: ·) ++
  out312.map ([[0, 1, 4], [3], [2], [5], [6, 7]] :: ·) ++
  out313.map ([[0], [1], [4], [3], [2], [5, 6, 7]] :: ·) ++
  out314.map ([[0, 1, 4], [3], [2], [5, 6, 7]] :: ·) ++
  out315.map ([[0, 1], [4], [3], [2, 5, 6, 7]] :: ·) ++
  out316.map ([[0], [1, 4], [3], [2, 5, 6, 7]] :: ·) ++
  out317.map ([[0, 1, 4], [3], [2, 5, 6, 7]] :: ·) ++ [])

theorem checked318 : fastSearch 6 13 [0, 1, 4, 3, 2, 5, 6, 7] = out318 :=
  (fastSearch_step 6 12 [0, 1, 4, 3, 2, 5, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 4, 3, 2, 5, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 12 (afterEvent e)).map (e :: ·)) next318).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [3], [2], [5], [6], [7]] :: ·)) checked294)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [4], [3], [2, 5], [6], [7]] :: ·)) checked298)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4], [3], [2, 5], [6], [7]] :: ·)) checked309)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [3], [2], [5, 6], [7]] :: ·)) checked310)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [3], [2, 5, 6], [7]] :: ·)) checked311)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [3], [2], [5], [6, 7]] :: ·)) checked312)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4], [3], [2], [5, 6, 7]] :: ·)) checked313)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [3], [2], [5, 6, 7]] :: ·)) checked314)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [4], [3], [2, 5, 6, 7]] :: ·)) checked315)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4], [3], [2, 5, 6, 7]] :: ·)) checked316)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [3], [2, 5, 6, 7]] :: ·)) checked317)
      (rfl : ([] : List Schedule) = []))))))))))))))

def out332 : List Schedule := [] ++ (out322.map ([[1, 2, 5], [0], [4], [3], [6], [7]] :: ·) ++
  out323.map ([[1, 2], [5], [0, 4], [3], [6], [7]] :: ·) ++
  out324.map ([[1], [2, 5], [0, 4], [3], [6], [7]] :: ·) ++
  out325.map ([[1, 2, 5], [0], [4], [3, 6], [7]] :: ·) ++
  out326.map ([[1, 2, 5], [0], [4], [3], [6, 7]] :: ·) ++
  out327.map ([[1], [2], [5], [0], [4], [3, 6, 7]] :: ·) ++
  out328.map ([[1, 2, 5], [0], [4], [3, 6, 7]] :: ·) ++
  out329.map ([[1, 2], [5], [0, 4], [3, 6, 7]] :: ·) ++
  out330.map ([[1], [2, 5], [0, 4], [3, 6, 7]] :: ·) ++
  out331.map ([[1, 2, 5], [0, 4], [3, 6, 7]] :: ·) ++ [])

theorem checked332 : fastSearch 6 11 [1, 2, 5, 0, 4, 3, 6, 7] = out332 :=
  (fastSearch_step 6 10 [1, 2, 5, 0, 4, 3, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 2, 5, 0, 4, 3, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 10 (afterEvent e)).map (e :: ·)) next332).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2, 5], [0], [4], [3], [6], [7]] :: ·)) checked322)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [5], [0, 4], [3], [6], [7]] :: ·)) checked323)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2, 5], [0, 4], [3], [6], [7]] :: ·)) checked324)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2, 5], [0], [4], [3, 6], [7]] :: ·)) checked325)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2, 5], [0], [4], [3], [6, 7]] :: ·)) checked326)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [5], [0], [4], [3, 6, 7]] :: ·)) checked327)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2, 5], [0], [4], [3, 6, 7]] :: ·)) checked328)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [5], [0, 4], [3, 6, 7]] :: ·)) checked329)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2, 5], [0, 4], [3, 6, 7]] :: ·)) checked330)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2, 5], [0, 4], [3, 6, 7]] :: ·)) checked331)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out340 : List Schedule := [] ++ (out321.map ([[1, 2], [0, 5], [3], [4], [6], [7]] :: ·) ++
  out122.map ([[1, 2], [0], [5], [3, 4], [6], [7]] :: ·) ++
  out332.map ([[1], [2], [0, 5], [3, 4], [6], [7]] :: ·) ++
  out333.map ([[1, 2], [0, 5], [3, 4, 6], [7]] :: ·) ++
  out334.map ([[1, 2], [0, 5], [3, 4], [6, 7]] :: ·) ++
  out335.map ([[1], [2], [0], [5], [3], [4, 6, 7]] :: ·) ++
  out336.map ([[1, 2], [0, 5], [3], [4, 6, 7]] :: ·) ++
  out337.map ([[1, 2], [0], [5], [3, 4, 6, 7]] :: ·) ++
  out338.map ([[1], [2], [0, 5], [3, 4, 6, 7]] :: ·) ++
  out339.map ([[1, 2], [0, 5], [3, 4, 6, 7]] :: ·) ++ [])

theorem checked340 : fastSearch 6 12 [1, 2, 0, 5, 3, 4, 6, 7] = out340 :=
  (fastSearch_step 6 11 [1, 2, 0, 5, 3, 4, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 2, 0, 5, 3, 4, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 11 (afterEvent e)).map (e :: ·)) next340).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [0, 5], [3], [4], [6], [7]] :: ·)) checked321)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [0], [5], [3, 4], [6], [7]] :: ·)) checked122)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [0, 5], [3, 4], [6], [7]] :: ·)) checked332)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [0, 5], [3, 4, 6], [7]] :: ·)) checked333)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [0, 5], [3, 4], [6, 7]] :: ·)) checked334)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [0], [5], [3], [4, 6, 7]] :: ·)) checked335)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [0, 5], [3], [4, 6, 7]] :: ·)) checked336)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [0], [5], [3, 4, 6, 7]] :: ·)) checked337)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [0, 5], [3, 4, 6, 7]] :: ·)) checked338)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [0, 5], [3, 4, 6, 7]] :: ·)) checked339)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out350 : List Schedule := [] ++ (out58.map ([[1, 3], [2, 5], [0], [7], [4], [6]] :: ·) ++
  out347.map ([[1, 3], [2], [5], [0, 7], [4], [6]] :: ·) ++
  out348.map ([[1], [3], [2, 5], [0, 7], [4], [6]] :: ·) ++
  out349.map ([[1, 3], [2, 5], [0, 7], [4, 6]] :: ·) ++ [])

theorem checked350 : fastSearch 6 11 [1, 3, 2, 5, 0, 7, 4, 6] = out350 :=
  (fastSearch_step 6 10 [1, 3, 2, 5, 0, 7, 4, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 3, 2, 5, 0, 7, 4, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 10 (afterEvent e)).map (e :: ·)) next350).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [2, 5], [0], [7], [4], [6]] :: ·)) checked58)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [2], [5], [0, 7], [4], [6]] :: ·)) checked347)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [2, 5], [0, 7], [4], [6]] :: ·)) checked348)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [2, 5], [0, 7], [4, 6]] :: ·)) checked349)
      (rfl : ([] : List Schedule) = [])))))))

def out351 : List Schedule := [] ++ (out345.map ([[1, 3], [2], [0, 5], [4], [7], [6]] :: ·) ++
  out346.map ([[1, 3], [2], [0], [5], [4, 7], [6]] :: ·) ++
  out350.map ([[1], [3], [2], [0, 5], [4, 7], [6]] :: ·) ++ [])

theorem checked351 : fastSearch 6 12 [1, 3, 2, 0, 5, 4, 7, 6] = out351 :=
  (fastSearch_step 6 11 [1, 3, 2, 0, 5, 4, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 3, 2, 0, 5, 4, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 11 (afterEvent e)).map (e :: ·)) next351).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [2], [0, 5], [4], [7], [6]] :: ·)) checked345)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [2], [0], [5], [4, 7], [6]] :: ·)) checked346)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [2], [0, 5], [4, 7], [6]] :: ·)) checked350)
      (rfl : ([] : List Schedule) = []))))))

def out357 : List Schedule := [] ++ (out353.map ([[1, 5], [0, 3], [2], [7], [4], [6]] :: ·) ++
  out354.map ([[1, 5], [0], [3], [2, 7], [4], [6]] :: ·) ++
  out355.map ([[1], [5], [0, 3], [2, 7], [4], [6]] :: ·) ++
  out356.map ([[1, 5], [0, 3], [2, 7], [4, 6]] :: ·) ++ [])

theorem checked357 : fastSearch 6 11 [1, 5, 0, 3, 2, 7, 4, 6] = out357 :=
  (fastSearch_step 6 10 [1, 5, 0, 3, 2, 7, 4, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 5, 0, 3, 2, 7, 4, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 10 (afterEvent e)).map (e :: ·)) next357).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1, 5], [0, 3], [2], [7], [4], [6]] :: ·)) checked353)
      (congrArg₂ List.append (congrArg (List.map ([[1, 5], [0], [3], [2, 7], [4], [6]] :: ·)) checked354)
      (congrArg₂ List.append (congrArg (List.map ([[1], [5], [0, 3], [2, 7], [4], [6]] :: ·)) checked355)
      (congrArg₂ List.append (congrArg (List.map ([[1, 5], [0, 3], [2, 7], [4, 6]] :: ·)) checked356)
      (rfl : ([] : List Schedule) = [])))))))

def out359 : List Schedule := [] ++ (out352.map ([[1], [0, 5], [3], [2, 4], [7], [6]] :: ·) ++
  out357.map ([[1], [0, 5], [3], [2], [4, 7], [6]] :: ·) ++
  out358.map ([[1], [0], [5], [3], [2, 4, 7], [6]] :: ·) ++ [])

theorem checked359 : fastSearch 6 12 [1, 0, 5, 3, 2, 4, 7, 6] = out359 :=
  (fastSearch_step 6 11 [1, 0, 5, 3, 2, 4, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 5, 3, 2, 4, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 11 (afterEvent e)).map (e :: ·)) next359).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 5], [3], [2, 4], [7], [6]] :: ·)) checked352)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 5], [3], [2], [4, 7], [6]] :: ·)) checked357)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [5], [3], [2, 4, 7], [6]] :: ·)) checked358)
      (rfl : ([] : List Schedule) = []))))))

def out366 : List Schedule := [] ++ (out320.map ([[1], [0, 2, 3], [5], [4], [6], [7]] :: ·) ++
  out340.map ([[1], [0, 2], [3, 5], [4], [6], [7]] :: ·) ++
  out341.map ([[1], [0], [2, 3, 5], [4], [6], [7]] :: ·) ++
  out342.map ([[1], [0, 2, 3], [5], [4, 6], [7]] :: ·) ++
  out343.map ([[1], [0], [2, 3, 5], [4, 6], [7]] :: ·) ++
  out344.map ([[1], [0, 2, 3, 5], [4, 6], [7]] :: ·) ++
  out351.map ([[1], [0, 2, 3], [5], [4], [6, 7]] :: ·) ++
  out359.map ([[1], [0], [2, 3, 5], [4], [6, 7]] :: ·) ++
  out360.map ([[1], [0, 2, 3, 5], [4], [6, 7]] :: ·) ++
  out361.map ([[1], [0], [2], [3], [5], [4, 6, 7]] :: ·) ++
  out362.map ([[1], [0, 2, 3], [5], [4, 6, 7]] :: ·) ++
  out363.map ([[1], [0, 2], [3, 5], [4, 6, 7]] :: ·) ++
  out364.map ([[1], [0], [2, 3, 5], [4, 6, 7]] :: ·) ++
  out365.map ([[1], [0, 2, 3, 5], [4, 6, 7]] :: ·) ++ [])

theorem checked366 : fastSearch 6 13 [1, 0, 2, 3, 5, 4, 6, 7] = out366 :=
  (fastSearch_step 6 12 [1, 0, 2, 3, 5, 4, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 2, 3, 5, 4, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 12 (afterEvent e)).map (e :: ·)) next366).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2, 3], [5], [4], [6], [7]] :: ·)) checked320)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2], [3, 5], [4], [6], [7]] :: ·)) checked340)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [2, 3, 5], [4], [6], [7]] :: ·)) checked341)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2, 3], [5], [4, 6], [7]] :: ·)) checked342)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [2, 3, 5], [4, 6], [7]] :: ·)) checked343)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2, 3, 5], [4, 6], [7]] :: ·)) checked344)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2, 3], [5], [4], [6, 7]] :: ·)) checked351)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [2, 3, 5], [4], [6, 7]] :: ·)) checked359)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2, 3, 5], [4], [6, 7]] :: ·)) checked360)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [2], [3], [5], [4, 6, 7]] :: ·)) checked361)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2, 3], [5], [4, 6, 7]] :: ·)) checked362)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2], [3, 5], [4, 6, 7]] :: ·)) checked363)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [2, 3, 5], [4, 6, 7]] :: ·)) checked364)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2, 3, 5], [4, 6, 7]] :: ·)) checked365)
      (rfl : ([] : List Schedule) = [])))))))))))))))))

def out377 : List Schedule := [] ++ (out367.map ([[2, 3], [0, 5], [1], [4], [6], [7]] :: ·) ++
  out368.map ([[2, 3], [0], [5], [1, 4], [6], [7]] :: ·) ++
  out369.map ([[2], [3], [0, 5], [1, 4], [6], [7]] :: ·) ++
  out370.map ([[2, 3], [0, 5], [1, 4, 6], [7]] :: ·) ++
  out371.map ([[2, 3], [0, 5], [1, 4], [6, 7]] :: ·) ++
  out372.map ([[2], [3], [0], [5], [1], [4, 6, 7]] :: ·) ++
  out373.map ([[2, 3], [0, 5], [1], [4, 6, 7]] :: ·) ++
  out374.map ([[2, 3], [0], [5], [1, 4, 6, 7]] :: ·) ++
  out375.map ([[2], [3], [0, 5], [1, 4, 6, 7]] :: ·) ++
  out376.map ([[2, 3], [0, 5], [1, 4, 6, 7]] :: ·) ++ [])

theorem checked377 : fastSearch 6 11 [2, 3, 0, 5, 1, 4, 6, 7] = out377 :=
  (fastSearch_step 6 10 [2, 3, 0, 5, 1, 4, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [2, 3, 0, 5, 1, 4, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 10 (afterEvent e)).map (e :: ·)) next377).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[2, 3], [0, 5], [1], [4], [6], [7]] :: ·)) checked367)
      (congrArg₂ List.append (congrArg (List.map ([[2, 3], [0], [5], [1, 4], [6], [7]] :: ·)) checked368)
      (congrArg₂ List.append (congrArg (List.map ([[2], [3], [0, 5], [1, 4], [6], [7]] :: ·)) checked369)
      (congrArg₂ List.append (congrArg (List.map ([[2, 3], [0, 5], [1, 4, 6], [7]] :: ·)) checked370)
      (congrArg₂ List.append (congrArg (List.map ([[2, 3], [0, 5], [1, 4], [6, 7]] :: ·)) checked371)
      (congrArg₂ List.append (congrArg (List.map ([[2], [3], [0], [5], [1], [4, 6, 7]] :: ·)) checked372)
      (congrArg₂ List.append (congrArg (List.map ([[2, 3], [0, 5], [1], [4, 6, 7]] :: ·)) checked373)
      (congrArg₂ List.append (congrArg (List.map ([[2, 3], [0], [5], [1, 4, 6, 7]] :: ·)) checked374)
      (congrArg₂ List.append (congrArg (List.map ([[2], [3], [0, 5], [1, 4, 6, 7]] :: ·)) checked375)
      (congrArg₂ List.append (congrArg (List.map ([[2, 3], [0, 5], [1, 4, 6, 7]] :: ·)) checked376)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out380 : List Schedule := [] ++ (out377.map ([[2], [0, 3], [1, 5], [4], [6], [7]] :: ·) ++
  out378.map ([[2], [0], [3], [1], [5], [4, 6, 7]] :: ·) ++
  out379.map ([[2], [0, 3], [1, 5], [4, 6, 7]] :: ·) ++ [])

theorem checked380 : fastSearch 6 12 [2, 0, 3, 1, 5, 4, 6, 7] = out380 :=
  (fastSearch_step 6 11 [2, 0, 3, 1, 5, 4, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [2, 0, 3, 1, 5, 4, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 11 (afterEvent e)).map (e :: ·)) next380).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 3], [1, 5], [4], [6], [7]] :: ·)) checked377)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [3], [1], [5], [4, 6, 7]] :: ·)) checked378)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 3], [1, 5], [4, 6, 7]] :: ·)) checked379)
      (rfl : ([] : List Schedule) = []))))))

def out390 : List Schedule := [] ++ (out381.map ([[2], [0, 1, 5], [3], [4], [6], [7]] :: ·) ++
  out122.map ([[2], [0, 1], [5], [3, 4], [6], [7]] :: ·) ++
  out382.map ([[2], [0], [1, 5], [3, 4], [6], [7]] :: ·) ++
  out383.map ([[2], [0, 1, 5], [3], [4, 6], [7]] :: ·) ++
  out384.map ([[2], [0, 1, 5], [3, 4, 6], [7]] :: ·) ++
  out385.map ([[2], [0, 1, 5], [3], [4], [6, 7]] :: ·) ++
  out386.map ([[2], [0], [1], [5], [3], [4, 6, 7]] :: ·) ++
  out387.map ([[2], [0, 1, 5], [3], [4, 6, 7]] :: ·) ++
  out337.map ([[2], [0, 1], [5], [3, 4, 6, 7]] :: ·) ++
  out388.map ([[2], [0], [1, 5], [3, 4, 6, 7]] :: ·) ++
  out389.map ([[2], [0, 1, 5], [3, 4, 6, 7]] :: ·) ++ [])

theorem checked390 : fastSearch 6 12 [2, 0, 1, 5, 3, 4, 6, 7] = out390 :=
  (fastSearch_step 6 11 [2, 0, 1, 5, 3, 4, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [2, 0, 1, 5, 3, 4, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 11 (afterEvent e)).map (e :: ·)) next390).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 1, 5], [3], [4], [6], [7]] :: ·)) checked381)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 1], [5], [3, 4], [6], [7]] :: ·)) checked122)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [1, 5], [3, 4], [6], [7]] :: ·)) checked382)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 1, 5], [3], [4, 6], [7]] :: ·)) checked383)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 1, 5], [3, 4, 6], [7]] :: ·)) checked384)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 1, 5], [3], [4], [6, 7]] :: ·)) checked385)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [1], [5], [3], [4, 6, 7]] :: ·)) checked386)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 1, 5], [3], [4, 6, 7]] :: ·)) checked387)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 1], [5], [3, 4, 6, 7]] :: ·)) checked337)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [1, 5], [3, 4, 6, 7]] :: ·)) checked388)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 1, 5], [3, 4, 6, 7]] :: ·)) checked389)
      (rfl : ([] : List Schedule) = []))))))))))))))

def out402 : List Schedule := [] ++ (out391.map ([[0, 2, 5], [3], [1], [4], [6], [7]] :: ·) ++
  out392.map ([[0, 2], [5], [3], [1, 4], [6], [7]] :: ·) ++
  out393.map ([[0], [2, 5], [3], [1, 4], [6], [7]] :: ·) ++
  out394.map ([[0, 2, 5], [3], [1], [4, 6], [7]] :: ·) ++
  out395.map ([[0, 2, 5], [3], [1, 4, 6], [7]] :: ·) ++
  out396.map ([[0, 2, 5], [3], [1], [4], [6, 7]] :: ·) ++
  out397.map ([[0], [2], [5], [3], [1], [4, 6, 7]] :: ·) ++
  out398.map ([[0, 2, 5], [3], [1], [4, 6, 7]] :: ·) ++
  out399.map ([[0, 2], [5], [3], [1, 4, 6, 7]] :: ·) ++
  out400.map ([[0], [2, 5], [3], [1, 4, 6, 7]] :: ·) ++
  out401.map ([[0, 2, 5], [3], [1, 4, 6, 7]] :: ·) ++ [])

theorem checked402 : fastSearch 6 12 [0, 2, 5, 3, 1, 4, 6, 7] = out402 :=
  (fastSearch_step 6 11 [0, 2, 5, 3, 1, 4, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 5, 3, 1, 4, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 11 (afterEvent e)).map (e :: ·)) next402).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 5], [3], [1], [4], [6], [7]] :: ·)) checked391)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [5], [3], [1, 4], [6], [7]] :: ·)) checked392)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 5], [3], [1, 4], [6], [7]] :: ·)) checked393)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 5], [3], [1], [4, 6], [7]] :: ·)) checked394)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 5], [3], [1, 4, 6], [7]] :: ·)) checked395)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 5], [3], [1], [4], [6, 7]] :: ·)) checked396)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [5], [3], [1], [4, 6, 7]] :: ·)) checked397)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 5], [3], [1], [4, 6, 7]] :: ·)) checked398)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [5], [3], [1, 4, 6, 7]] :: ·)) checked399)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 5], [3], [1, 4, 6, 7]] :: ·)) checked400)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 5], [3], [1, 4, 6, 7]] :: ·)) checked401)
      (rfl : ([] : List Schedule) = []))))))))))))))

def out410 : List Schedule := [] ++ (out396.map ([[0, 2, 5], [3], [1], [4], [7], [6]] :: ·) ++
  out404.map ([[0, 2], [5], [3], [1, 4], [7], [6]] :: ·) ++
  out405.map ([[0], [2, 5], [3], [1, 4], [7], [6]] :: ·) ++
  out406.map ([[0, 2], [5], [3], [1], [4, 7], [6]] :: ·) ++
  out407.map ([[0], [2, 5], [3], [1], [4, 7], [6]] :: ·) ++
  out408.map ([[0], [2], [5], [3], [1, 4, 7], [6]] :: ·) ++
  out409.map ([[0, 2, 5], [3], [1, 4, 7], [6]] :: ·) ++ [])

theorem checked410 : fastSearch 6 12 [0, 2, 5, 3, 1, 4, 7, 6] = out410 :=
  (fastSearch_step 6 11 [0, 2, 5, 3, 1, 4, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 5, 3, 1, 4, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 11 (afterEvent e)).map (e :: ·)) next410).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 5], [3], [1], [4], [7], [6]] :: ·)) checked396)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [5], [3], [1, 4], [7], [6]] :: ·)) checked404)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 5], [3], [1, 4], [7], [6]] :: ·)) checked405)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [5], [3], [1], [4, 7], [6]] :: ·)) checked406)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 5], [3], [1], [4, 7], [6]] :: ·)) checked407)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [5], [3], [1, 4, 7], [6]] :: ·)) checked408)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 5], [3], [1, 4, 7], [6]] :: ·)) checked409)
      (rfl : ([] : List Schedule) = []))))))))))

def out416 : List Schedule := [] ++ (out380.map ([[0, 2], [1, 3], [5], [4], [6], [7]] :: ·) ++
  out390.map ([[0, 2], [1], [3, 5], [4], [6], [7]] :: ·) ++
  out402.map ([[0], [2], [1, 3, 5], [4], [6], [7]] :: ·) ++
  out403.map ([[0], [2], [1, 3, 5], [4, 6], [7]] :: ·) ++
  out410.map ([[0], [2], [1, 3, 5], [4], [6, 7]] :: ·) ++
  out411.map ([[0], [2], [1], [3], [5], [4, 6, 7]] :: ·) ++
  out412.map ([[0, 2], [1, 3], [5], [4, 6, 7]] :: ·) ++
  out413.map ([[0, 2], [1], [3, 5], [4, 6, 7]] :: ·) ++
  out414.map ([[0], [2], [1, 3, 5], [4, 6, 7]] :: ·) ++
  out415.map ([[0, 2], [1, 3, 5], [4, 6, 7]] :: ·) ++ [])

theorem checked416 : fastSearch 6 13 [0, 2, 1, 3, 5, 4, 6, 7] = out416 :=
  (fastSearch_step 6 12 [0, 2, 1, 3, 5, 4, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 1, 3, 5, 4, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 12 (afterEvent e)).map (e :: ·)) next416).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1, 3], [5], [4], [6], [7]] :: ·)) checked380)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1], [3, 5], [4], [6], [7]] :: ·)) checked390)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 3, 5], [4], [6], [7]] :: ·)) checked402)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 3, 5], [4, 6], [7]] :: ·)) checked403)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 3, 5], [4], [6, 7]] :: ·)) checked410)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1], [3], [5], [4, 6, 7]] :: ·)) checked411)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1, 3], [5], [4, 6, 7]] :: ·)) checked412)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1], [3, 5], [4, 6, 7]] :: ·)) checked413)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 3, 5], [4, 6, 7]] :: ·)) checked414)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1, 3, 5], [4, 6, 7]] :: ·)) checked415)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out429 : List Schedule := [] ++ (out418.map ([[1], [0, 3, 5], [2], [4], [6], [7]] :: ·) ++
  out419.map ([[1], [0, 3], [5], [2, 4], [6], [7]] :: ·) ++
  out420.map ([[1], [0], [3, 5], [2, 4], [6], [7]] :: ·) ++
  out421.map ([[1], [0, 3, 5], [2], [4, 6], [7]] :: ·) ++
  out422.map ([[1], [0, 3, 5], [2, 4, 6], [7]] :: ·) ++
  out423.map ([[1], [0, 3, 5], [2], [4], [6, 7]] :: ·) ++
  out424.map ([[1], [0], [3], [5], [2], [4, 6, 7]] :: ·) ++
  out425.map ([[1], [0, 3, 5], [2], [4, 6, 7]] :: ·) ++
  out426.map ([[1], [0, 3], [5], [2, 4, 6, 7]] :: ·) ++
  out427.map ([[1], [0], [3, 5], [2, 4, 6, 7]] :: ·) ++
  out428.map ([[1], [0, 3, 5], [2, 4, 6, 7]] :: ·) ++ [])

theorem checked429 : fastSearch 6 12 [1, 0, 3, 5, 2, 4, 6, 7] = out429 :=
  (fastSearch_step 6 11 [1, 0, 3, 5, 2, 4, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 3, 5, 2, 4, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 11 (afterEvent e)).map (e :: ·)) next429).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3, 5], [2], [4], [6], [7]] :: ·)) checked418)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3], [5], [2, 4], [6], [7]] :: ·)) checked419)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [3, 5], [2, 4], [6], [7]] :: ·)) checked420)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3, 5], [2], [4, 6], [7]] :: ·)) checked421)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3, 5], [2, 4, 6], [7]] :: ·)) checked422)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3, 5], [2], [4], [6, 7]] :: ·)) checked423)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [3], [5], [2], [4, 6, 7]] :: ·)) checked424)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3, 5], [2], [4, 6, 7]] :: ·)) checked425)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3], [5], [2, 4, 6, 7]] :: ·)) checked426)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [3, 5], [2, 4, 6, 7]] :: ·)) checked427)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3, 5], [2, 4, 6, 7]] :: ·)) checked428)
      (rfl : ([] : List Schedule) = []))))))))))))))

def out440 : List Schedule := [] ++ (out430.map ([[3], [0, 5], [1, 2], [4], [6], [7]] :: ·) ++
  out431.map ([[3], [0, 5], [1], [2, 4], [6], [7]] :: ·) ++
  out432.map ([[3], [0], [5], [1, 2, 4], [6], [7]] :: ·) ++
  out433.map ([[3], [0, 5], [1, 2, 4, 6], [7]] :: ·) ++
  out434.map ([[3], [0], [5], [1, 2, 4], [6, 7]] :: ·) ++
  out435.map ([[3], [0], [5], [1], [2], [4, 6, 7]] :: ·) ++
  out436.map ([[3], [0, 5], [1, 2], [4, 6, 7]] :: ·) ++
  out437.map ([[3], [0, 5], [1], [2, 4, 6, 7]] :: ·) ++
  out438.map ([[3], [0], [5], [1, 2, 4, 6, 7]] :: ·) ++
  out439.map ([[3], [0, 5], [1, 2, 4, 6, 7]] :: ·) ++ [])

theorem checked440 : fastSearch 6 11 [3, 0, 5, 1, 2, 4, 6, 7] = out440 :=
  (fastSearch_step 6 10 [3, 0, 5, 1, 2, 4, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [3, 0, 5, 1, 2, 4, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 10 (afterEvent e)).map (e :: ·)) next440).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 5], [1, 2], [4], [6], [7]] :: ·)) checked430)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 5], [1], [2, 4], [6], [7]] :: ·)) checked431)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0], [5], [1, 2, 4], [6], [7]] :: ·)) checked432)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 5], [1, 2, 4, 6], [7]] :: ·)) checked433)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0], [5], [1, 2, 4], [6, 7]] :: ·)) checked434)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0], [5], [1], [2], [4, 6, 7]] :: ·)) checked435)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 5], [1, 2], [4, 6, 7]] :: ·)) checked436)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 5], [1], [2, 4, 6, 7]] :: ·)) checked437)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0], [5], [1, 2, 4, 6, 7]] :: ·)) checked438)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 5], [1, 2, 4, 6, 7]] :: ·)) checked439)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out452 : List Schedule := [] ++ (out442.map ([[0, 3, 5], [1], [4], [2], [6], [7]] :: ·) ++
  out443.map ([[0, 3], [5], [1, 4], [2], [6], [7]] :: ·) ++
  out444.map ([[0], [3, 5], [1, 4], [2], [6], [7]] :: ·) ++
  out445.map ([[0, 3, 5], [1], [4], [2, 6], [7]] :: ·) ++
  out446.map ([[0, 3, 5], [1], [4], [2], [6, 7]] :: ·) ++
  out447.map ([[0], [3], [5], [1], [4], [2, 6, 7]] :: ·) ++
  out448.map ([[0, 3, 5], [1], [4], [2, 6, 7]] :: ·) ++
  out449.map ([[0, 3], [5], [1, 4], [2, 6, 7]] :: ·) ++
  out450.map ([[0], [3, 5], [1, 4], [2, 6, 7]] :: ·) ++
  out451.map ([[0, 3, 5], [1, 4], [2, 6, 7]] :: ·) ++ [])

theorem checked452 : fastSearch 6 11 [0, 3, 5, 1, 4, 2, 6, 7] = out452 :=
  (fastSearch_step 6 10 [0, 3, 5, 1, 4, 2, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 3, 5, 1, 4, 2, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 10 (afterEvent e)).map (e :: ·)) next452).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 5], [1], [4], [2], [6], [7]] :: ·)) checked442)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [5], [1, 4], [2], [6], [7]] :: ·)) checked443)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 5], [1, 4], [2], [6], [7]] :: ·)) checked444)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 5], [1], [4], [2, 6], [7]] :: ·)) checked445)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 5], [1], [4], [2], [6, 7]] :: ·)) checked446)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [5], [1], [4], [2, 6, 7]] :: ·)) checked447)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 5], [1], [4], [2, 6, 7]] :: ·)) checked448)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [5], [1, 4], [2, 6, 7]] :: ·)) checked449)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 5], [1, 4], [2, 6, 7]] :: ·)) checked450)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 5], [1, 4], [2, 6, 7]] :: ·)) checked451)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out457 : List Schedule := [] ++ (out454.map ([[3], [0, 5], [1, 4], [2], [7], [6]] :: ·) ++
  out455.map ([[3], [0, 5], [1], [4], [2, 7], [6]] :: ·) ++
  out456.map ([[3], [0], [5], [1, 4], [2, 7], [6]] :: ·) ++ [])

theorem checked457 : fastSearch 6 11 [3, 0, 5, 1, 4, 2, 7, 6] = out457 :=
  (fastSearch_step 6 10 [3, 0, 5, 1, 4, 2, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [3, 0, 5, 1, 4, 2, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 10 (afterEvent e)).map (e :: ·)) next457).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 5], [1, 4], [2], [7], [6]] :: ·)) checked454)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 5], [1], [4], [2, 7], [6]] :: ·)) checked455)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0], [5], [1, 4], [2, 7], [6]] :: ·)) checked456)
      (rfl : ([] : List Schedule) = []))))))

def out463 : List Schedule := [] ++ (out440.map ([[0, 3], [1, 5], [2], [4], [6], [7]] :: ·) ++
  out441.map ([[0, 3], [1], [5], [2, 4], [6], [7]] :: ·) ++
  out452.map ([[0], [3], [1, 5], [2, 4], [6], [7]] :: ·) ++
  out453.map ([[0, 3], [1, 5], [2, 4, 6], [7]] :: ·) ++
  out457.map ([[0, 3], [1, 5], [2, 4], [6, 7]] :: ·) ++
  out458.map ([[0], [3], [1], [5], [2], [4, 6, 7]] :: ·) ++
  out459.map ([[0, 3], [1, 5], [2], [4, 6, 7]] :: ·) ++
  out460.map ([[0, 3], [1], [5], [2, 4, 6, 7]] :: ·) ++
  out461.map ([[0], [3], [1, 5], [2, 4, 6, 7]] :: ·) ++
  out462.map ([[0, 3], [1, 5], [2, 4, 6, 7]] :: ·) ++ [])

theorem checked463 : fastSearch 6 12 [0, 3, 1, 5, 2, 4, 6, 7] = out463 :=
  (fastSearch_step 6 11 [0, 3, 1, 5, 2, 4, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 3, 1, 5, 2, 4, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 11 (afterEvent e)).map (e :: ·)) next463).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1, 5], [2], [4], [6], [7]] :: ·)) checked440)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1], [5], [2, 4], [6], [7]] :: ·)) checked441)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1, 5], [2, 4], [6], [7]] :: ·)) checked452)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1, 5], [2, 4, 6], [7]] :: ·)) checked453)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1, 5], [2, 4], [6, 7]] :: ·)) checked457)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1], [5], [2], [4, 6, 7]] :: ·)) checked458)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1, 5], [2], [4, 6, 7]] :: ·)) checked459)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1], [5], [2, 4, 6, 7]] :: ·)) checked460)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1, 5], [2, 4, 6, 7]] :: ·)) checked461)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1, 5], [2, 4, 6, 7]] :: ·)) checked462)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out467 : List Schedule := [] ++ (out465.map ([[3], [1], [0, 2, 5], [4], [7], [6]] :: ·) ++
  out346.map ([[3], [1], [0, 2], [5], [4, 7], [6]] :: ·) ++
  out466.map ([[3], [1], [0], [2, 5], [4, 7], [6]] :: ·) ++ [])

theorem checked467 : fastSearch 6 12 [3, 1, 0, 2, 5, 4, 7, 6] = out467 :=
  (fastSearch_step 6 11 [3, 1, 0, 2, 5, 4, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [3, 1, 0, 2, 5, 4, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 11 (afterEvent e)).map (e :: ·)) next467).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[3], [1], [0, 2, 5], [4], [7], [6]] :: ·)) checked465)
      (congrArg₂ List.append (congrArg (List.map ([[3], [1], [0, 2], [5], [4, 7], [6]] :: ·)) checked346)
      (congrArg₂ List.append (congrArg (List.map ([[3], [1], [0], [2, 5], [4, 7], [6]] :: ·)) checked466)
      (rfl : ([] : List Schedule) = []))))))

def out473 : List Schedule := [] ++ (out468.map ([[0, 1, 3], [2], [5], [7], [6], [4]] :: ·) ++
  out424.map ([[0, 1], [3], [2, 5], [7], [6], [4]] :: ·) ++
  out458.map ([[0], [1, 3], [2, 5], [7], [6], [4]] :: ·) ++
  out469.map ([[0, 1], [3], [2], [5, 7], [6], [4]] :: ·) ++
  out470.map ([[0], [1, 3], [2], [5, 7], [6], [4]] :: ·) ++
  out471.map ([[0], [1], [3], [2, 5, 7], [6], [4]] :: ·) ++
  out472.map ([[0, 1, 3], [2, 5, 7], [6], [4]] :: ·) ++ [])

theorem checked473 : fastSearch 6 12 [0, 1, 3, 2, 5, 7, 6, 4] = out473 :=
  (fastSearch_step 6 11 [0, 1, 3, 2, 5, 7, 6, 4]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 3, 2, 5, 7, 6, 4] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 11 (afterEvent e)).map (e :: ·)) next473).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [2], [5], [7], [6], [4]] :: ·)) checked468)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [3], [2, 5], [7], [6], [4]] :: ·)) checked424)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3], [2, 5], [7], [6], [4]] :: ·)) checked458)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [3], [2], [5, 7], [6], [4]] :: ·)) checked469)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3], [2], [5, 7], [6], [4]] :: ·)) checked470)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3], [2, 5, 7], [6], [4]] :: ·)) checked471)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [2, 5, 7], [6], [4]] :: ·)) checked472)
      (rfl : ([] : List Schedule) = []))))))))))

def out478 : List Schedule := [] ++ (out417.map ([[0, 1, 3], [2], [5], [4], [6], [7]] :: ·) ++
  out429.map ([[0, 1], [3], [2, 5], [4], [6], [7]] :: ·) ++
  out463.map ([[0], [1, 3], [2, 5], [4], [6], [7]] :: ·) ++
  out464.map ([[0, 1, 3], [2], [5], [4, 6], [7]] :: ·) ++
  out467.map ([[0, 1, 3], [2], [5], [4], [6, 7]] :: ·) ++
  out473.map ([[0], [1], [3], [2], [5], [4, 6, 7]] :: ·) ++
  out474.map ([[0, 1, 3], [2], [5], [4, 6, 7]] :: ·) ++
  out475.map ([[0, 1], [3], [2, 5], [4, 6, 7]] :: ·) ++
  out476.map ([[0], [1, 3], [2, 5], [4, 6, 7]] :: ·) ++
  out477.map ([[0, 1, 3], [2, 5], [4, 6, 7]] :: ·) ++ [])

theorem checked478 : fastSearch 6 13 [0, 1, 3, 2, 5, 4, 6, 7] = out478 :=
  (fastSearch_step 6 12 [0, 1, 3, 2, 5, 4, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 3, 2, 5, 4, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 12 (afterEvent e)).map (e :: ·)) next478).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [2], [5], [4], [6], [7]] :: ·)) checked417)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [3], [2, 5], [4], [6], [7]] :: ·)) checked429)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3], [2, 5], [4], [6], [7]] :: ·)) checked463)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [2], [5], [4, 6], [7]] :: ·)) checked464)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [2], [5], [4], [6, 7]] :: ·)) checked467)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3], [2], [5], [4, 6, 7]] :: ·)) checked473)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [2], [5], [4, 6, 7]] :: ·)) checked474)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [3], [2, 5], [4, 6, 7]] :: ·)) checked475)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3], [2, 5], [4, 6, 7]] :: ·)) checked476)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [2, 5], [4, 6, 7]] :: ·)) checked477)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out487 : List Schedule := [] ++ (out484.map ([[0, 5], [2], [1, 4], [3], [7], [6]] :: ·) ++
  out485.map ([[0, 5], [2], [1], [4], [3, 7], [6]] :: ·) ++
  out486.map ([[0], [5], [2], [1, 4], [3, 7], [6]] :: ·) ++ [])

theorem checked487 : fastSearch 6 12 [0, 5, 2, 1, 4, 3, 7, 6] = out487 :=
  (fastSearch_step 6 11 [0, 5, 2, 1, 4, 3, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 5, 2, 1, 4, 3, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 11 (afterEvent e)).map (e :: ·)) next487).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 5], [2], [1, 4], [3], [7], [6]] :: ·)) checked484)
      (congrArg₂ List.append (congrArg (List.map ([[0, 5], [2], [1], [4], [3, 7], [6]] :: ·)) checked485)
      (congrArg₂ List.append (congrArg (List.map ([[0], [5], [2], [1, 4], [3, 7], [6]] :: ·)) checked486)
      (rfl : ([] : List Schedule) = []))))))

def out494 : List Schedule := [] ++ (out2.map ([[0, 1, 2], [5], [4], [3], [6], [7]] :: ·) ++
  out479.map ([[0, 1], [2, 5], [4], [3], [6], [7]] :: ·) ++
  out480.map ([[0], [1, 2, 5], [4], [3], [6], [7]] :: ·) ++
  out481.map ([[0, 1, 2], [5], [4], [3, 6], [7]] :: ·) ++
  out482.map ([[0], [1, 2, 5], [4], [3, 6], [7]] :: ·) ++
  out483.map ([[0, 1, 2, 5], [4], [3, 6], [7]] :: ·) ++
  out9.map ([[0, 1, 2], [5], [4], [3], [6, 7]] :: ·) ++
  out487.map ([[0], [1, 2, 5], [4], [3], [6, 7]] :: ·) ++
  out488.map ([[0, 1, 2, 5], [4], [3], [6, 7]] :: ·) ++
  out489.map ([[0], [1], [2], [5], [4], [3, 6, 7]] :: ·) ++
  out490.map ([[0, 1, 2], [5], [4], [3, 6, 7]] :: ·) ++
  out491.map ([[0, 1], [2, 5], [4], [3, 6, 7]] :: ·) ++
  out492.map ([[0], [1, 2, 5], [4], [3, 6, 7]] :: ·) ++
  out493.map ([[0, 1, 2, 5], [4], [3, 6, 7]] :: ·) ++ [])

theorem checked494 : fastSearch 6 13 [0, 1, 2, 5, 4, 3, 6, 7] = out494 :=
  (fastSearch_step 6 12 [0, 1, 2, 5, 4, 3, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 2, 5, 4, 3, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 12 (afterEvent e)).map (e :: ·)) next494).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [5], [4], [3], [6], [7]] :: ·)) checked2)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2, 5], [4], [3], [6], [7]] :: ·)) checked479)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 5], [4], [3], [6], [7]] :: ·)) checked480)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [5], [4], [3, 6], [7]] :: ·)) checked481)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 5], [4], [3, 6], [7]] :: ·)) checked482)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 5], [4], [3, 6], [7]] :: ·)) checked483)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [5], [4], [3], [6, 7]] :: ·)) checked9)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 5], [4], [3], [6, 7]] :: ·)) checked487)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 5], [4], [3], [6, 7]] :: ·)) checked488)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2], [5], [4], [3, 6, 7]] :: ·)) checked489)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [5], [4], [3, 6, 7]] :: ·)) checked490)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2, 5], [4], [3, 6, 7]] :: ·)) checked491)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 5], [4], [3, 6, 7]] :: ·)) checked492)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 5], [4], [3, 6, 7]] :: ·)) checked493)
      (rfl : ([] : List Schedule) = [])))))))))))))))))

end MarkedDeterminantCoverage6
