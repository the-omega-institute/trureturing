/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/TermPaths/Part04
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/TermPaths/Part04.checked708
   digest: Combine exact sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.TermPaths.Part03

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

def out708 : List Schedule := [] ++ (out701.map ([[0], [2, 4], [3], [1, 6], [5], [7]] :: ·) ++
  out702.map ([[0], [2, 4], [3], [1], [6], [5, 7]] :: ·) ++
  out706.map ([[0], [2], [4], [3], [1, 6], [5, 7]] :: ·) ++
  out707.map ([[0, 2, 4], [3], [1, 6], [5, 7]] :: ·) ++ [])

theorem checked708 : fastSearch 0 12 [0, 2, 4, 3, 1, 6, 5, 7] = out708 :=
  (fastSearch_step 0 11 [0, 2, 4, 3, 1, 6, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 4, 3, 1, 6, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 11 (afterEvent e)).map (e :: ·)) next708).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 4], [3], [1, 6], [5], [7]] :: ·)) checked701)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 4], [3], [1], [6], [5, 7]] :: ·)) checked702)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [4], [3], [1, 6], [5, 7]] :: ·)) checked706)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 4], [3], [1, 6], [5, 7]] :: ·)) checked707)
      (rfl : ([] : List Schedule) = [])))))))

def out720 : List Schedule := [] ++ (out710.map ([[0], [3], [2, 6], [1, 4], [5], [7]] :: ·) ++
  out711.map ([[0], [3], [2, 6], [1], [4, 5], [7]] :: ·) ++
  out293.map ([[0], [3], [2], [6], [1, 4, 5], [7]] :: ·) ++
  out712.map ([[0, 3], [2], [6], [1, 4, 5], [7]] :: ·) ++
  out713.map ([[0], [3], [2, 6], [1], [4], [5, 7]] :: ·) ++
  out714.map ([[0], [3], [2], [6], [1, 4], [5, 7]] :: ·) ++
  out715.map ([[0, 3], [2, 6], [1, 4], [5, 7]] :: ·) ++
  out716.map ([[0], [3], [2], [6], [1], [4, 5, 7]] :: ·) ++
  out717.map ([[0, 3], [2], [6], [1], [4, 5, 7]] :: ·) ++
  out718.map ([[0, 3], [2], [6], [1, 4, 5, 7]] :: ·) ++
  out719.map ([[0, 3], [2, 6], [1, 4, 5, 7]] :: ·) ++ [])

theorem checked720 : fastSearch 0 11 [0, 3, 2, 6, 1, 4, 5, 7] = out720 :=
  (fastSearch_step 0 10 [0, 3, 2, 6, 1, 4, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 3, 2, 6, 1, 4, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next720).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [2, 6], [1, 4], [5], [7]] :: ·)) checked710)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [2, 6], [1], [4, 5], [7]] :: ·)) checked711)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [2], [6], [1, 4, 5], [7]] :: ·)) checked293)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [2], [6], [1, 4, 5], [7]] :: ·)) checked712)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [2, 6], [1], [4], [5, 7]] :: ·)) checked713)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [2], [6], [1, 4], [5, 7]] :: ·)) checked714)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [2, 6], [1, 4], [5, 7]] :: ·)) checked715)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [2], [6], [1], [4, 5, 7]] :: ·)) checked716)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [2], [6], [1], [4, 5, 7]] :: ·)) checked717)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [2], [6], [1, 4, 5, 7]] :: ·)) checked718)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [2, 6], [1, 4, 5, 7]] :: ·)) checked719)
      (rfl : ([] : List Schedule) = []))))))))))))))

def out732 : List Schedule := [] ++ (out721.map ([[0], [2, 3, 6], [1], [5], [4], [7]] :: ·) ++
  out722.map ([[0], [2, 3], [6], [1, 5], [4], [7]] :: ·) ++
  out723.map ([[0], [2], [3, 6], [1, 5], [4], [7]] :: ·) ++
  out724.map ([[0, 2, 3, 6], [1, 5], [4], [7]] :: ·) ++
  out725.map ([[0], [2, 3], [6], [1], [5], [4, 7]] :: ·) ++
  out726.map ([[0], [2], [3, 6], [1], [5], [4, 7]] :: ·) ++
  out727.map ([[0, 2, 3, 6], [1], [5], [4, 7]] :: ·) ++
  out728.map ([[0], [2], [3], [6], [1, 5], [4, 7]] :: ·) ++
  out729.map ([[0, 2, 3], [6], [1, 5], [4, 7]] :: ·) ++
  out730.map ([[0, 2], [3, 6], [1, 5], [4, 7]] :: ·) ++
  out731.map ([[0], [2, 3, 6], [1, 5], [4, 7]] :: ·) ++
  out298.map ([[0, 2, 3, 6], [1, 5], [4, 7]] :: ·) ++ [])

theorem checked732 : fastSearch 0 11 [0, 2, 3, 6, 1, 5, 4, 7] = out732 :=
  (fastSearch_step 0 10 [0, 2, 3, 6, 1, 5, 4, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 3, 6, 1, 5, 4, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next732).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 3, 6], [1], [5], [4], [7]] :: ·)) checked721)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 3], [6], [1, 5], [4], [7]] :: ·)) checked722)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [3, 6], [1, 5], [4], [7]] :: ·)) checked723)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 3, 6], [1, 5], [4], [7]] :: ·)) checked724)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 3], [6], [1], [5], [4, 7]] :: ·)) checked725)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [3, 6], [1], [5], [4, 7]] :: ·)) checked726)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 3, 6], [1], [5], [4, 7]] :: ·)) checked727)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [3], [6], [1, 5], [4, 7]] :: ·)) checked728)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 3], [6], [1, 5], [4, 7]] :: ·)) checked729)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [3, 6], [1, 5], [4, 7]] :: ·)) checked730)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 3, 6], [1, 5], [4, 7]] :: ·)) checked731)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 3, 6], [1, 5], [4, 7]] :: ·)) checked298)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out746 : List Schedule := [] ++ (out735.map ([[0], [2, 3, 6], [1], [4], [7], [5]] :: ·) ++
  out714.map ([[0], [2, 3], [6], [1, 4], [7], [5]] :: ·) ++
  out736.map ([[0], [2], [3, 6], [1, 4], [7], [5]] :: ·) ++
  out737.map ([[0, 2, 3, 6], [1, 4], [7], [5]] :: ·) ++
  out738.map ([[0], [2, 3], [6], [1], [4, 7], [5]] :: ·) ++
  out739.map ([[0], [2], [3, 6], [1], [4, 7], [5]] :: ·) ++
  out740.map ([[0, 2, 3, 6], [1], [4, 7], [5]] :: ·) ++
  out741.map ([[0], [2], [3], [6], [1, 4, 7], [5]] :: ·) ++
  out742.map ([[0, 2], [3], [6], [1, 4, 7], [5]] :: ·) ++
  out743.map ([[0, 2, 3], [6], [1, 4, 7], [5]] :: ·) ++
  out744.map ([[0], [2, 3, 6], [1, 4, 7], [5]] :: ·) ++
  out745.map ([[0, 2, 3, 6], [1, 4, 7], [5]] :: ·) ++ [])

theorem checked746 : fastSearch 0 11 [0, 2, 3, 6, 1, 4, 7, 5] = out746 :=
  (fastSearch_step 0 10 [0, 2, 3, 6, 1, 4, 7, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 3, 6, 1, 4, 7, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next746).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 3, 6], [1], [4], [7], [5]] :: ·)) checked735)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 3], [6], [1, 4], [7], [5]] :: ·)) checked714)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [3, 6], [1, 4], [7], [5]] :: ·)) checked736)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 3, 6], [1, 4], [7], [5]] :: ·)) checked737)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 3], [6], [1], [4, 7], [5]] :: ·)) checked738)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [3, 6], [1], [4, 7], [5]] :: ·)) checked739)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 3, 6], [1], [4, 7], [5]] :: ·)) checked740)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [3], [6], [1, 4, 7], [5]] :: ·)) checked741)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [3], [6], [1, 4, 7], [5]] :: ·)) checked742)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 3], [6], [1, 4, 7], [5]] :: ·)) checked743)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 3, 6], [1, 4, 7], [5]] :: ·)) checked744)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 3, 6], [1, 4, 7], [5]] :: ·)) checked745)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out753 : List Schedule := [] ++ (out720.map ([[0], [2, 3], [1, 6], [4], [5], [7]] :: ·) ++
  out291.map ([[0], [2, 3], [1], [6], [4, 5], [7]] :: ·) ++
  out732.map ([[0], [2], [3], [1, 6], [4, 5], [7]] :: ·) ++
  out733.map ([[0, 2, 3], [1, 6], [4, 5], [7]] :: ·) ++
  out734.map ([[0], [2, 3], [1], [6], [4], [5, 7]] :: ·) ++
  out746.map ([[0], [2], [3], [1, 6], [4], [5, 7]] :: ·) ++
  out747.map ([[0, 2, 3], [1, 6], [4], [5, 7]] :: ·) ++
  out748.map ([[0], [2], [3], [1], [6], [4, 5, 7]] :: ·) ++
  out749.map ([[0, 2], [3], [1], [6], [4, 5, 7]] :: ·) ++
  out750.map ([[0, 2, 3], [1], [6], [4, 5, 7]] :: ·) ++
  out751.map ([[0], [2, 3], [1, 6], [4, 5, 7]] :: ·) ++
  out752.map ([[0, 2, 3], [1, 6], [4, 5, 7]] :: ·) ++ [])

theorem checked753 : fastSearch 0 12 [0, 2, 3, 1, 6, 4, 5, 7] = out753 :=
  (fastSearch_step 0 11 [0, 2, 3, 1, 6, 4, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 3, 1, 6, 4, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 11 (afterEvent e)).map (e :: ·)) next753).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 3], [1, 6], [4], [5], [7]] :: ·)) checked720)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 3], [1], [6], [4, 5], [7]] :: ·)) checked291)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [3], [1, 6], [4, 5], [7]] :: ·)) checked732)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 3], [1, 6], [4, 5], [7]] :: ·)) checked733)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 3], [1], [6], [4], [5, 7]] :: ·)) checked734)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [3], [1, 6], [4], [5, 7]] :: ·)) checked746)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 3], [1, 6], [4], [5, 7]] :: ·)) checked747)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [3], [1], [6], [4, 5, 7]] :: ·)) checked748)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [3], [1], [6], [4, 5, 7]] :: ·)) checked749)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 3], [1], [6], [4, 5, 7]] :: ·)) checked750)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 3], [1, 6], [4, 5, 7]] :: ·)) checked751)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 3], [1, 6], [4, 5, 7]] :: ·)) checked752)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out766 : List Schedule := [] ++ (out754.map ([[0], [2, 6], [1, 4], [5], [3], [7]] :: ·) ++
  out755.map ([[0], [2, 6], [1], [4, 5], [3], [7]] :: ·) ++
  out756.map ([[0], [2], [6], [1, 4, 5], [3], [7]] :: ·) ++
  out757.map ([[0, 2], [6], [1, 4, 5], [3], [7]] :: ·) ++
  out758.map ([[0, 2, 6], [1, 4, 5], [3], [7]] :: ·) ++
  out759.map ([[0], [2, 6], [1], [4], [5], [3, 7]] :: ·) ++
  out760.map ([[0], [2], [6], [1, 4], [5], [3, 7]] :: ·) ++
  out761.map ([[0, 2, 6], [1, 4], [5], [3, 7]] :: ·) ++
  out762.map ([[0], [2], [6], [1], [4, 5], [3, 7]] :: ·) ++
  out763.map ([[0, 2, 6], [1], [4, 5], [3, 7]] :: ·) ++
  out764.map ([[0], [2, 6], [1, 4, 5], [3, 7]] :: ·) ++
  out765.map ([[0, 2, 6], [1, 4, 5], [3, 7]] :: ·) ++ [])

theorem checked766 : fastSearch 0 11 [0, 2, 6, 1, 4, 5, 3, 7] = out766 :=
  (fastSearch_step 0 10 [0, 2, 6, 1, 4, 5, 3, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 6, 1, 4, 5, 3, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next766).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 6], [1, 4], [5], [3], [7]] :: ·)) checked754)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 6], [1], [4, 5], [3], [7]] :: ·)) checked755)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [6], [1, 4, 5], [3], [7]] :: ·)) checked756)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [6], [1, 4, 5], [3], [7]] :: ·)) checked757)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 6], [1, 4, 5], [3], [7]] :: ·)) checked758)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 6], [1], [4], [5], [3, 7]] :: ·)) checked759)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [6], [1, 4], [5], [3, 7]] :: ·)) checked760)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 6], [1, 4], [5], [3, 7]] :: ·)) checked761)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [6], [1], [4, 5], [3, 7]] :: ·)) checked762)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 6], [1], [4, 5], [3, 7]] :: ·)) checked763)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 6], [1, 4, 5], [3, 7]] :: ·)) checked764)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 6], [1, 4, 5], [3, 7]] :: ·)) checked765)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out771 : List Schedule := [] ++ (out767.map ([[0], [2, 6], [1, 4], [3], [7], [5]] :: ·) ++
  out768.map ([[0], [2, 6], [1], [4], [3, 7], [5]] :: ·) ++
  out769.map ([[0], [2], [6], [1, 4], [3, 7], [5]] :: ·) ++
  out770.map ([[0, 2, 6], [1, 4], [3, 7], [5]] :: ·) ++ [])

theorem checked771 : fastSearch 0 11 [0, 2, 6, 1, 4, 3, 7, 5] = out771 :=
  (fastSearch_step 0 10 [0, 2, 6, 1, 4, 3, 7, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 6, 1, 4, 3, 7, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next771).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 6], [1, 4], [3], [7], [5]] :: ·)) checked767)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 6], [1], [4], [3, 7], [5]] :: ·)) checked768)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [6], [1, 4], [3, 7], [5]] :: ·)) checked769)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 6], [1, 4], [3, 7], [5]] :: ·)) checked770)
      (rfl : ([] : List Schedule) = [])))))))

def out774 : List Schedule := [] ++ (out766.map ([[0], [2], [1, 6], [4], [3, 5], [7]] :: ·) ++
  out771.map ([[0], [2], [1, 6], [4], [3], [5, 7]] :: ·) ++
  out772.map ([[0], [2], [1], [6], [4], [3, 5, 7]] :: ·) ++
  out773.map ([[0, 2], [1], [6], [4], [3, 5, 7]] :: ·) ++ [])

theorem checked774 : fastSearch 0 12 [0, 2, 1, 6, 4, 3, 5, 7] = out774 :=
  (fastSearch_step 0 11 [0, 2, 1, 6, 4, 3, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 1, 6, 4, 3, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 11 (afterEvent e)).map (e :: ·)) next774).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 6], [4], [3, 5], [7]] :: ·)) checked766)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 6], [4], [3], [5, 7]] :: ·)) checked771)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1], [6], [4], [3, 5, 7]] :: ·)) checked772)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1], [6], [4], [3, 5, 7]] :: ·)) checked773)
      (rfl : ([] : List Schedule) = [])))))))

def out782 : List Schedule := [] ++ (out778.map ([[0], [2, 3, 6], [4], [1], [7], [5]] :: ·) ++
  out779.map ([[0], [2, 3], [6], [4], [1, 7], [5]] :: ·) ++
  out780.map ([[0], [2], [3, 6], [4], [1, 7], [5]] :: ·) ++
  out781.map ([[0, 2, 3, 6], [4], [1, 7], [5]] :: ·) ++ [])

theorem checked782 : fastSearch 0 11 [0, 2, 3, 6, 4, 1, 7, 5] = out782 :=
  (fastSearch_step 0 10 [0, 2, 3, 6, 4, 1, 7, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 3, 6, 4, 1, 7, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next782).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 3, 6], [4], [1], [7], [5]] :: ·)) checked778)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 3], [6], [4], [1, 7], [5]] :: ·)) checked779)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [3, 6], [4], [1, 7], [5]] :: ·)) checked780)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 3, 6], [4], [1, 7], [5]] :: ·)) checked781)
      (rfl : ([] : List Schedule) = [])))))))

def out793 : List Schedule := [] ++ (out777.map ([[0], [2, 3], [1, 4], [6], [7], [5]] :: ·) ++
  out734.map ([[0], [2, 3], [1], [4, 6], [7], [5]] :: ·) ++
  out782.map ([[0], [2], [3], [1, 4, 6], [7], [5]] :: ·) ++
  out783.map ([[0, 2], [3], [1, 4, 6], [7], [5]] :: ·) ++
  out784.map ([[0, 2, 3], [1, 4, 6], [7], [5]] :: ·) ++
  out785.map ([[0], [2, 3], [1], [4], [6, 7], [5]] :: ·) ++
  out786.map ([[0], [2], [3], [1, 4], [6, 7], [5]] :: ·) ++
  out787.map ([[0, 2, 3], [1, 4], [6, 7], [5]] :: ·) ++
  out788.map ([[0], [2], [3], [1], [4, 6, 7], [5]] :: ·) ++
  out789.map ([[0, 2], [3], [1], [4, 6, 7], [5]] :: ·) ++
  out790.map ([[0, 2, 3], [1], [4, 6, 7], [5]] :: ·) ++
  out791.map ([[0, 2], [3], [1, 4, 6, 7], [5]] :: ·) ++
  out792.map ([[0, 2, 3], [1, 4, 6, 7], [5]] :: ·) ++ [])

theorem checked793 : fastSearch 0 12 [0, 2, 3, 1, 4, 6, 7, 5] = out793 :=
  (fastSearch_step 0 11 [0, 2, 3, 1, 4, 6, 7, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 3, 1, 4, 6, 7, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 11 (afterEvent e)).map (e :: ·)) next793).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 3], [1, 4], [6], [7], [5]] :: ·)) checked777)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 3], [1], [4, 6], [7], [5]] :: ·)) checked734)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [3], [1, 4, 6], [7], [5]] :: ·)) checked782)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [3], [1, 4, 6], [7], [5]] :: ·)) checked783)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 3], [1, 4, 6], [7], [5]] :: ·)) checked784)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 3], [1], [4], [6, 7], [5]] :: ·)) checked785)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [3], [1, 4], [6, 7], [5]] :: ·)) checked786)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 3], [1, 4], [6, 7], [5]] :: ·)) checked787)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [3], [1], [4, 6, 7], [5]] :: ·)) checked788)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [3], [1], [4, 6, 7], [5]] :: ·)) checked789)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 3], [1], [4, 6, 7], [5]] :: ·)) checked790)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [3], [1, 4, 6, 7], [5]] :: ·)) checked791)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 3], [1, 4, 6, 7], [5]] :: ·)) checked792)
      (rfl : ([] : List Schedule) = []))))))))))))))))

def out797 : List Schedule := [] ++ (out152.map ([[0], [2], [1, 4], [3, 6], [7], [5]] :: ·) ++
  out794.map ([[0], [2], [1, 4], [3], [6, 7], [5]] :: ·) ++
  out795.map ([[0], [2], [1], [4], [3, 6, 7], [5]] :: ·) ++
  out796.map ([[0, 2], [1], [4], [3, 6, 7], [5]] :: ·) ++ [])

theorem checked797 : fastSearch 0 12 [0, 2, 1, 4, 3, 6, 7, 5] = out797 :=
  (fastSearch_step 0 11 [0, 2, 1, 4, 3, 6, 7, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 1, 4, 3, 6, 7, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 11 (afterEvent e)).map (e :: ·)) next797).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 4], [3, 6], [7], [5]] :: ·)) checked152)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 4], [3], [6, 7], [5]] :: ·)) checked794)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1], [4], [3, 6, 7], [5]] :: ·)) checked795)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1], [4], [3, 6, 7], [5]] :: ·)) checked796)
      (rfl : ([] : List Schedule) = [])))))))

def out811 : List Schedule := [] ++ (out738.map ([[0], [2, 3], [1, 6], [7], [4], [5]] :: ·) ++
  out800.map ([[0], [2, 3], [1], [6, 7], [4], [5]] :: ·) ++
  out801.map ([[0], [2], [3], [1, 6, 7], [4], [5]] :: ·) ++
  out802.map ([[0, 2], [3], [1, 6, 7], [4], [5]] :: ·) ++
  out803.map ([[0, 2, 3], [1, 6, 7], [4], [5]] :: ·) ++
  out804.map ([[0], [2, 3], [1], [6], [7], [4, 5]] :: ·) ++
  out805.map ([[0], [2], [3], [1, 6], [7], [4, 5]] :: ·) ++
  out806.map ([[0, 2, 3], [1, 6], [7], [4, 5]] :: ·) ++
  out807.map ([[0], [2], [3], [1], [6, 7], [4, 5]] :: ·) ++
  out808.map ([[0, 2, 3], [1], [6, 7], [4, 5]] :: ·) ++
  out809.map ([[0], [2, 3], [1, 6, 7], [4, 5]] :: ·) ++
  out810.map ([[0, 2, 3], [1, 6, 7], [4, 5]] :: ·) ++ [])

theorem checked811 : fastSearch 0 11 [0, 2, 3, 1, 6, 7, 4, 5] = out811 :=
  (fastSearch_step 0 10 [0, 2, 3, 1, 6, 7, 4, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 3, 1, 6, 7, 4, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next811).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 3], [1, 6], [7], [4], [5]] :: ·)) checked738)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 3], [1], [6, 7], [4], [5]] :: ·)) checked800)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [3], [1, 6, 7], [4], [5]] :: ·)) checked801)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [3], [1, 6, 7], [4], [5]] :: ·)) checked802)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 3], [1, 6, 7], [4], [5]] :: ·)) checked803)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 3], [1], [6], [7], [4, 5]] :: ·)) checked804)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [3], [1, 6], [7], [4, 5]] :: ·)) checked805)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 3], [1, 6], [7], [4, 5]] :: ·)) checked806)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [3], [1], [6, 7], [4, 5]] :: ·)) checked807)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 3], [1], [6, 7], [4, 5]] :: ·)) checked808)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 3], [1, 6, 7], [4, 5]] :: ·)) checked809)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 3], [1, 6, 7], [4, 5]] :: ·)) checked810)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out824 : List Schedule := [] ++ (out812.map ([[0], [2, 6], [1, 7], [3], [4], [5]] :: ·) ++
  out813.map ([[0], [2, 6], [1], [7], [3, 4], [5]] :: ·) ++
  out814.map ([[0], [2], [6], [1, 7], [3, 4], [5]] :: ·) ++
  out815.map ([[0, 2, 6], [1, 7], [3, 4], [5]] :: ·) ++
  out816.map ([[0], [2, 6], [1], [7], [3], [4, 5]] :: ·) ++
  out817.map ([[0], [2], [6], [1, 7], [3], [4, 5]] :: ·) ++
  out818.map ([[0, 2, 6], [1, 7], [3], [4, 5]] :: ·) ++
  out819.map ([[0], [2], [6], [1], [7], [3, 4, 5]] :: ·) ++
  out820.map ([[0, 2], [6], [1], [7], [3, 4, 5]] :: ·) ++
  out821.map ([[0, 2, 6], [1], [7], [3, 4, 5]] :: ·) ++
  out822.map ([[0], [2, 6], [1, 7], [3, 4, 5]] :: ·) ++
  out823.map ([[0, 2, 6], [1, 7], [3, 4, 5]] :: ·) ++ [])

theorem checked824 : fastSearch 0 10 [0, 2, 6, 1, 7, 3, 4, 5] = out824 :=
  (fastSearch_step 0 9 [0, 2, 6, 1, 7, 3, 4, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 6, 1, 7, 3, 4, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 9 (afterEvent e)).map (e :: ·)) next824).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 6], [1, 7], [3], [4], [5]] :: ·)) checked812)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 6], [1], [7], [3, 4], [5]] :: ·)) checked813)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [6], [1, 7], [3, 4], [5]] :: ·)) checked814)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 6], [1, 7], [3, 4], [5]] :: ·)) checked815)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 6], [1], [7], [3], [4, 5]] :: ·)) checked816)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [6], [1, 7], [3], [4, 5]] :: ·)) checked817)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 6], [1, 7], [3], [4, 5]] :: ·)) checked818)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [6], [1], [7], [3, 4, 5]] :: ·)) checked819)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [6], [1], [7], [3, 4, 5]] :: ·)) checked820)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 6], [1], [7], [3, 4, 5]] :: ·)) checked821)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 6], [1, 7], [3, 4, 5]] :: ·)) checked822)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 6], [1, 7], [3, 4, 5]] :: ·)) checked823)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out828 : List Schedule := [] ++ (out824.map ([[0], [2], [1, 6], [3, 7], [4], [5]] :: ·) ++
  out825.map ([[0], [2], [1, 6], [3], [7], [4, 5]] :: ·) ++
  out826.map ([[0], [2], [1], [6], [3, 7], [4, 5]] :: ·) ++
  out827.map ([[0, 2], [1, 6], [3, 7], [4, 5]] :: ·) ++ [])

theorem checked828 : fastSearch 0 11 [0, 2, 1, 6, 3, 7, 4, 5] = out828 :=
  (fastSearch_step 0 10 [0, 2, 1, 6, 3, 7, 4, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 1, 6, 3, 7, 4, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next828).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 6], [3, 7], [4], [5]] :: ·)) checked824)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 6], [3], [7], [4, 5]] :: ·)) checked825)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1], [6], [3, 7], [4, 5]] :: ·)) checked826)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1, 6], [3, 7], [4, 5]] :: ·)) checked827)
      (rfl : ([] : List Schedule) = [])))))))

def out829 : List Schedule := [] ++ (out798.map ([[0], [2], [1, 3, 6], [4], [7], [5]] :: ·) ++
  out799.map ([[0, 2], [1, 3, 6], [4], [7], [5]] :: ·) ++
  out811.map ([[0], [2], [1, 3], [6], [4, 7], [5]] :: ·) ++
  out828.map ([[0], [2], [1], [3, 6], [4, 7], [5]] :: ·) ++ [])

theorem checked829 : fastSearch 0 12 [0, 2, 1, 3, 6, 4, 7, 5] = out829 :=
  (fastSearch_step 0 11 [0, 2, 1, 3, 6, 4, 7, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 1, 3, 6, 4, 7, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 11 (afterEvent e)).map (e :: ·)) next829).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 3, 6], [4], [7], [5]] :: ·)) checked798)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1, 3, 6], [4], [7], [5]] :: ·)) checked799)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 3], [6], [4, 7], [5]] :: ·)) checked811)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1], [3, 6], [4, 7], [5]] :: ·)) checked828)
      (rfl : ([] : List Schedule) = [])))))))

def out832 : List Schedule := [] ++ (out708.map ([[0], [2], [1, 3, 4], [6], [5], [7]] :: ·) ++
  out709.map ([[0, 2], [1, 3, 4], [6], [5], [7]] :: ·) ++
  out753.map ([[0], [2], [1, 3], [4, 6], [5], [7]] :: ·) ++
  out774.map ([[0], [2], [1], [3, 4, 6], [5], [7]] :: ·) ++
  out775.map ([[0, 2], [1], [3, 4, 6], [5], [7]] :: ·) ++
  out776.map ([[0, 2], [1, 3, 4, 6], [5], [7]] :: ·) ++
  out793.map ([[0], [2], [1, 3], [4], [6], [5, 7]] :: ·) ++
  out797.map ([[0], [2], [1], [3, 4], [6], [5, 7]] :: ·) ++
  out829.map ([[0], [2], [1], [3], [4, 6], [5, 7]] :: ·) ++
  out830.map ([[0, 2], [1, 3], [4, 6], [5, 7]] :: ·) ++
  out831.map ([[0, 2], [1, 3, 4, 6], [5, 7]] :: ·) ++ [])

theorem checked832 : fastSearch 0 13 [0, 2, 1, 3, 4, 6, 5, 7] = out832 :=
  (fastSearch_step 0 12 [0, 2, 1, 3, 4, 6, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 1, 3, 4, 6, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 12 (afterEvent e)).map (e :: ·)) next832).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 3, 4], [6], [5], [7]] :: ·)) checked708)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1, 3, 4], [6], [5], [7]] :: ·)) checked709)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 3], [4, 6], [5], [7]] :: ·)) checked753)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1], [3, 4, 6], [5], [7]] :: ·)) checked774)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1], [3, 4, 6], [5], [7]] :: ·)) checked775)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1, 3, 4, 6], [5], [7]] :: ·)) checked776)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 3], [4], [6], [5, 7]] :: ·)) checked793)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1], [3, 4], [6], [5, 7]] :: ·)) checked797)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1], [3], [4, 6], [5, 7]] :: ·)) checked829)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1, 3], [4, 6], [5, 7]] :: ·)) checked830)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1, 3, 4, 6], [5, 7]] :: ·)) checked831)
      (rfl : ([] : List Schedule) = []))))))))))))))

def out847 : List Schedule := [] ++ (out835.map ([[0], [3, 4, 6], [1], [5], [2], [7]] :: ·) ++
  out836.map ([[0], [3, 4], [6], [1, 5], [2], [7]] :: ·) ++
  out837.map ([[0], [3], [4, 6], [1, 5], [2], [7]] :: ·) ++
  out838.map ([[0, 3, 4, 6], [1, 5], [2], [7]] :: ·) ++
  out839.map ([[0], [3, 4], [6], [1], [5], [2, 7]] :: ·) ++
  out840.map ([[0], [3], [4, 6], [1], [5], [2, 7]] :: ·) ++
  out841.map ([[0, 3, 4, 6], [1], [5], [2, 7]] :: ·) ++
  out842.map ([[0], [3], [4], [6], [1, 5], [2, 7]] :: ·) ++
  out843.map ([[0, 3, 4], [6], [1, 5], [2, 7]] :: ·) ++
  out844.map ([[0, 3], [4, 6], [1, 5], [2, 7]] :: ·) ++
  out845.map ([[0], [3, 4, 6], [1, 5], [2, 7]] :: ·) ++
  out846.map ([[0, 3, 4, 6], [1, 5], [2, 7]] :: ·) ++ [])

theorem checked847 : fastSearch 0 10 [0, 3, 4, 6, 1, 5, 2, 7] = out847 :=
  (fastSearch_step 0 9 [0, 3, 4, 6, 1, 5, 2, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 3, 4, 6, 1, 5, 2, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 9 (afterEvent e)).map (e :: ·)) next847).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 4, 6], [1], [5], [2], [7]] :: ·)) checked835)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 4], [6], [1, 5], [2], [7]] :: ·)) checked836)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [4, 6], [1, 5], [2], [7]] :: ·)) checked837)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 4, 6], [1, 5], [2], [7]] :: ·)) checked838)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 4], [6], [1], [5], [2, 7]] :: ·)) checked839)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [4, 6], [1], [5], [2, 7]] :: ·)) checked840)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 4, 6], [1], [5], [2, 7]] :: ·)) checked841)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [4], [6], [1, 5], [2, 7]] :: ·)) checked842)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 4], [6], [1, 5], [2, 7]] :: ·)) checked843)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [4, 6], [1, 5], [2, 7]] :: ·)) checked844)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 4, 6], [1, 5], [2, 7]] :: ·)) checked845)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 4, 6], [1, 5], [2, 7]] :: ·)) checked846)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out862 : List Schedule := [] ++ (out850.map ([[0], [3, 4, 6], [1], [2], [7], [5]] :: ·) ++
  out851.map ([[0], [3, 4], [6], [1, 2], [7], [5]] :: ·) ++
  out852.map ([[0], [3], [4, 6], [1, 2], [7], [5]] :: ·) ++
  out853.map ([[0, 3, 4, 6], [1, 2], [7], [5]] :: ·) ++
  out854.map ([[0], [3, 4], [6], [1], [2, 7], [5]] :: ·) ++
  out855.map ([[0], [3], [4, 6], [1], [2, 7], [5]] :: ·) ++
  out856.map ([[0, 3, 4, 6], [1], [2, 7], [5]] :: ·) ++
  out857.map ([[0], [3], [4], [6], [1, 2, 7], [5]] :: ·) ++
  out858.map ([[0, 3], [4], [6], [1, 2, 7], [5]] :: ·) ++
  out859.map ([[0, 3, 4], [6], [1, 2, 7], [5]] :: ·) ++
  out860.map ([[0], [3, 4, 6], [1, 2, 7], [5]] :: ·) ++
  out861.map ([[0, 3, 4, 6], [1, 2, 7], [5]] :: ·) ++ [])

theorem checked862 : fastSearch 0 10 [0, 3, 4, 6, 1, 2, 7, 5] = out862 :=
  (fastSearch_step 0 9 [0, 3, 4, 6, 1, 2, 7, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 3, 4, 6, 1, 2, 7, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 9 (afterEvent e)).map (e :: ·)) next862).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 4, 6], [1], [2], [7], [5]] :: ·)) checked850)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 4], [6], [1, 2], [7], [5]] :: ·)) checked851)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [4, 6], [1, 2], [7], [5]] :: ·)) checked852)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 4, 6], [1, 2], [7], [5]] :: ·)) checked853)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 4], [6], [1], [2, 7], [5]] :: ·)) checked854)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [4, 6], [1], [2, 7], [5]] :: ·)) checked855)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 4, 6], [1], [2, 7], [5]] :: ·)) checked856)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [4], [6], [1, 2, 7], [5]] :: ·)) checked857)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [4], [6], [1, 2, 7], [5]] :: ·)) checked858)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 4], [6], [1, 2, 7], [5]] :: ·)) checked859)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 4, 6], [1, 2, 7], [5]] :: ·)) checked860)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 4, 6], [1, 2, 7], [5]] :: ·)) checked861)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out869 : List Schedule := [] ++ (out833.map ([[0], [3, 4], [1, 6], [2], [5], [7]] :: ·) ++
  out834.map ([[0], [3, 4], [1], [6], [2, 5], [7]] :: ·) ++
  out847.map ([[0], [3], [4], [1, 6], [2, 5], [7]] :: ·) ++
  out848.map ([[0, 3, 4], [1, 6], [2, 5], [7]] :: ·) ++
  out849.map ([[0], [3, 4], [1], [6], [2], [5, 7]] :: ·) ++
  out862.map ([[0], [3], [4], [1, 6], [2], [5, 7]] :: ·) ++
  out863.map ([[0, 3, 4], [1, 6], [2], [5, 7]] :: ·) ++
  out864.map ([[0], [3], [4], [1], [6], [2, 5, 7]] :: ·) ++
  out865.map ([[0, 3], [4], [1], [6], [2, 5, 7]] :: ·) ++
  out866.map ([[0, 3, 4], [1], [6], [2, 5, 7]] :: ·) ++
  out867.map ([[0], [3, 4], [1, 6], [2, 5, 7]] :: ·) ++
  out868.map ([[0, 3, 4], [1, 6], [2, 5, 7]] :: ·) ++ [])

theorem checked869 : fastSearch 0 11 [0, 3, 4, 1, 6, 2, 5, 7] = out869 :=
  (fastSearch_step 0 10 [0, 3, 4, 1, 6, 2, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 3, 4, 1, 6, 2, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next869).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 4], [1, 6], [2], [5], [7]] :: ·)) checked833)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 4], [1], [6], [2, 5], [7]] :: ·)) checked834)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [4], [1, 6], [2, 5], [7]] :: ·)) checked847)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 4], [1, 6], [2, 5], [7]] :: ·)) checked848)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 4], [1], [6], [2], [5, 7]] :: ·)) checked849)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [4], [1, 6], [2], [5, 7]] :: ·)) checked862)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 4], [1, 6], [2], [5, 7]] :: ·)) checked863)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [4], [1], [6], [2, 5, 7]] :: ·)) checked864)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [4], [1], [6], [2, 5, 7]] :: ·)) checked865)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 4], [1], [6], [2, 5, 7]] :: ·)) checked866)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 4], [1, 6], [2, 5, 7]] :: ·)) checked867)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 4], [1, 6], [2, 5, 7]] :: ·)) checked868)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out880 : List Schedule := [] ++ (out870.map ([[0], [3, 4], [1, 2], [6], [7], [5]] :: ·) ++
  out849.map ([[0], [3, 4], [1], [2, 6], [7], [5]] :: ·) ++
  out11.map ([[0], [3], [4], [1, 2, 6], [7], [5]] :: ·) ++
  out871.map ([[0, 3], [4], [1, 2, 6], [7], [5]] :: ·) ++
  out12.map ([[0, 3, 4], [1, 2, 6], [7], [5]] :: ·) ++
  out872.map ([[0], [3, 4], [1], [2], [6, 7], [5]] :: ·) ++
  out873.map ([[0], [3], [4], [1, 2], [6, 7], [5]] :: ·) ++
  out874.map ([[0, 3, 4], [1, 2], [6, 7], [5]] :: ·) ++
  out875.map ([[0], [3], [4], [1], [2, 6, 7], [5]] :: ·) ++
  out876.map ([[0, 3], [4], [1], [2, 6, 7], [5]] :: ·) ++
  out877.map ([[0, 3, 4], [1], [2, 6, 7], [5]] :: ·) ++
  out878.map ([[0, 3], [4], [1, 2, 6, 7], [5]] :: ·) ++
  out879.map ([[0, 3, 4], [1, 2, 6, 7], [5]] :: ·) ++ [])

theorem checked880 : fastSearch 0 11 [0, 3, 4, 1, 2, 6, 7, 5] = out880 :=
  (fastSearch_step 0 10 [0, 3, 4, 1, 2, 6, 7, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 3, 4, 1, 2, 6, 7, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next880).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 4], [1, 2], [6], [7], [5]] :: ·)) checked870)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 4], [1], [2, 6], [7], [5]] :: ·)) checked849)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [4], [1, 2, 6], [7], [5]] :: ·)) checked11)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [4], [1, 2, 6], [7], [5]] :: ·)) checked871)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 4], [1, 2, 6], [7], [5]] :: ·)) checked12)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 4], [1], [2], [6, 7], [5]] :: ·)) checked872)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [4], [1, 2], [6, 7], [5]] :: ·)) checked873)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 4], [1, 2], [6, 7], [5]] :: ·)) checked874)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [4], [1], [2, 6, 7], [5]] :: ·)) checked875)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [4], [1], [2, 6, 7], [5]] :: ·)) checked876)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 4], [1], [2, 6, 7], [5]] :: ·)) checked877)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [4], [1, 2, 6, 7], [5]] :: ·)) checked878)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 4], [1, 2, 6, 7], [5]] :: ·)) checked879)
      (rfl : ([] : List Schedule) = []))))))))))))))))

def out894 : List Schedule := [] ++ (out854.map ([[0], [3, 4], [1, 6], [7], [2], [5]] :: ·) ++
  out883.map ([[0], [3, 4], [1], [6, 7], [2], [5]] :: ·) ++
  out884.map ([[0], [3], [4], [1, 6, 7], [2], [5]] :: ·) ++
  out885.map ([[0, 3], [4], [1, 6, 7], [2], [5]] :: ·) ++
  out886.map ([[0, 3, 4], [1, 6, 7], [2], [5]] :: ·) ++
  out887.map ([[0], [3, 4], [1], [6], [7], [2, 5]] :: ·) ++
  out888.map ([[0], [3], [4], [1, 6], [7], [2, 5]] :: ·) ++
  out889.map ([[0, 3, 4], [1, 6], [7], [2, 5]] :: ·) ++
  out890.map ([[0], [3], [4], [1], [6, 7], [2, 5]] :: ·) ++
  out891.map ([[0, 3, 4], [1], [6, 7], [2, 5]] :: ·) ++
  out892.map ([[0], [3, 4], [1, 6, 7], [2, 5]] :: ·) ++
  out893.map ([[0, 3, 4], [1, 6, 7], [2, 5]] :: ·) ++ [])

theorem checked894 : fastSearch 0 10 [0, 3, 4, 1, 6, 7, 2, 5] = out894 :=
  (fastSearch_step 0 9 [0, 3, 4, 1, 6, 7, 2, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 3, 4, 1, 6, 7, 2, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 9 (afterEvent e)).map (e :: ·)) next894).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 4], [1, 6], [7], [2], [5]] :: ·)) checked854)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 4], [1], [6, 7], [2], [5]] :: ·)) checked883)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [4], [1, 6, 7], [2], [5]] :: ·)) checked884)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [4], [1, 6, 7], [2], [5]] :: ·)) checked885)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 4], [1, 6, 7], [2], [5]] :: ·)) checked886)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 4], [1], [6], [7], [2, 5]] :: ·)) checked887)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [4], [1, 6], [7], [2, 5]] :: ·)) checked888)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 4], [1, 6], [7], [2, 5]] :: ·)) checked889)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [4], [1], [6, 7], [2, 5]] :: ·)) checked890)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 4], [1], [6, 7], [2, 5]] :: ·)) checked891)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 4], [1, 6, 7], [2, 5]] :: ·)) checked892)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 4], [1, 6, 7], [2, 5]] :: ·)) checked893)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out896 : List Schedule := [] ++ (out881.map ([[0], [3], [1, 4, 6], [2], [7], [5]] :: ·) ++
  out882.map ([[0, 3], [1, 4, 6], [2], [7], [5]] :: ·) ++
  out894.map ([[0], [3], [1, 4], [6], [2, 7], [5]] :: ·) ++
  out895.map ([[0], [3], [1], [4, 6], [2, 7], [5]] :: ·) ++ [])

theorem checked896 : fastSearch 0 11 [0, 3, 1, 4, 6, 2, 7, 5] = out896 :=
  (fastSearch_step 0 10 [0, 3, 1, 4, 6, 2, 7, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 3, 1, 4, 6, 2, 7, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next896).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1, 4, 6], [2], [7], [5]] :: ·)) checked881)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1, 4, 6], [2], [7], [5]] :: ·)) checked882)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1, 4], [6], [2, 7], [5]] :: ·)) checked894)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1], [4, 6], [2, 7], [5]] :: ·)) checked895)
      (rfl : ([] : List Schedule) = [])))))))

def out898 : List Schedule := [] ++ (out869.map ([[0], [3], [1, 4], [2, 6], [5], [7]] :: ·) ++
  out880.map ([[0], [3], [1, 4], [2], [6], [5, 7]] :: ·) ++
  out896.map ([[0], [3], [1], [4], [2, 6], [5, 7]] :: ·) ++
  out897.map ([[0, 3], [1, 4], [2, 6], [5, 7]] :: ·) ++ [])

theorem checked898 : fastSearch 0 12 [0, 3, 1, 4, 2, 6, 5, 7] = out898 :=
  (fastSearch_step 0 11 [0, 3, 1, 4, 2, 6, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 3, 1, 4, 2, 6, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 11 (afterEvent e)).map (e :: ·)) next898).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1, 4], [2, 6], [5], [7]] :: ·)) checked869)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1, 4], [2], [6], [5, 7]] :: ·)) checked880)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1], [4], [2, 6], [5, 7]] :: ·)) checked896)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1, 4], [2, 6], [5, 7]] :: ·)) checked897)
      (rfl : ([] : List Schedule) = [])))))))

def out904 : List Schedule := [] ++ (out901.map ([[0], [3], [1, 6], [2, 5], [4], [7]] :: ·) ++
  out902.map ([[0], [3], [1, 6], [2], [5], [4, 7]] :: ·) ++
  out539.map ([[0], [3], [1], [6], [2, 5], [4, 7]] :: ·) ++
  out903.map ([[0, 3], [1, 6], [2, 5], [4, 7]] :: ·) ++ [])

theorem checked904 : fastSearch 0 11 [0, 3, 1, 6, 2, 5, 4, 7] = out904 :=
  (fastSearch_step 0 10 [0, 3, 1, 6, 2, 5, 4, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 3, 1, 6, 2, 5, 4, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next904).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1, 6], [2, 5], [4], [7]] :: ·)) checked901)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1, 6], [2], [5], [4, 7]] :: ·)) checked902)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1], [6], [2, 5], [4, 7]] :: ·)) checked539)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1, 6], [2, 5], [4, 7]] :: ·)) checked903)
      (rfl : ([] : List Schedule) = [])))))))

def out918 : List Schedule := [] ++ (out906.map ([[0], [3, 6], [1, 2], [7], [4], [5]] :: ·) ++
  out907.map ([[0], [3, 6], [1], [2, 7], [4], [5]] :: ·) ++
  out908.map ([[0], [3], [6], [1, 2, 7], [4], [5]] :: ·) ++
  out909.map ([[0, 3], [6], [1, 2, 7], [4], [5]] :: ·) ++
  out910.map ([[0, 3, 6], [1, 2, 7], [4], [5]] :: ·) ++
  out911.map ([[0], [3, 6], [1], [2], [7], [4, 5]] :: ·) ++
  out912.map ([[0], [3], [6], [1, 2], [7], [4, 5]] :: ·) ++
  out913.map ([[0, 3, 6], [1, 2], [7], [4, 5]] :: ·) ++
  out914.map ([[0], [3], [6], [1], [2, 7], [4, 5]] :: ·) ++
  out915.map ([[0, 3, 6], [1], [2, 7], [4, 5]] :: ·) ++
  out916.map ([[0], [3, 6], [1, 2, 7], [4, 5]] :: ·) ++
  out917.map ([[0, 3, 6], [1, 2, 7], [4, 5]] :: ·) ++ [])

theorem checked918 : fastSearch 0 10 [0, 3, 6, 1, 2, 7, 4, 5] = out918 :=
  (fastSearch_step 0 9 [0, 3, 6, 1, 2, 7, 4, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 3, 6, 1, 2, 7, 4, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 9 (afterEvent e)).map (e :: ·)) next918).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 6], [1, 2], [7], [4], [5]] :: ·)) checked906)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 6], [1], [2, 7], [4], [5]] :: ·)) checked907)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [6], [1, 2, 7], [4], [5]] :: ·)) checked908)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [6], [1, 2, 7], [4], [5]] :: ·)) checked909)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 6], [1, 2, 7], [4], [5]] :: ·)) checked910)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 6], [1], [2], [7], [4, 5]] :: ·)) checked911)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [6], [1, 2], [7], [4, 5]] :: ·)) checked912)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 6], [1, 2], [7], [4, 5]] :: ·)) checked913)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [6], [1], [2, 7], [4, 5]] :: ·)) checked914)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 6], [1], [2, 7], [4, 5]] :: ·)) checked915)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 6], [1, 2, 7], [4, 5]] :: ·)) checked916)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 6], [1, 2, 7], [4, 5]] :: ·)) checked917)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out921 : List Schedule := [] ++ (out905.map ([[0], [3], [1, 6], [2, 4], [7], [5]] :: ·) ++
  out918.map ([[0], [3], [1, 6], [2], [4, 7], [5]] :: ·) ++
  out919.map ([[0], [3], [1], [6], [2, 4, 7], [5]] :: ·) ++
  out920.map ([[0, 3], [1], [6], [2, 4, 7], [5]] :: ·) ++ [])

theorem checked921 : fastSearch 0 11 [0, 3, 1, 6, 2, 4, 7, 5] = out921 :=
  (fastSearch_step 0 10 [0, 3, 1, 6, 2, 4, 7, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 3, 1, 6, 2, 4, 7, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next921).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1, 6], [2, 4], [7], [5]] :: ·)) checked905)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1, 6], [2], [4, 7], [5]] :: ·)) checked918)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1], [6], [2, 4, 7], [5]] :: ·)) checked919)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1], [6], [2, 4, 7], [5]] :: ·)) checked920)
      (rfl : ([] : List Schedule) = [])))))))

def out926 : List Schedule := [] ++ (out899.map ([[0], [3], [1, 2, 6], [4], [5], [7]] :: ·) ++
  out900.map ([[0, 3], [1, 2, 6], [4], [5], [7]] :: ·) ++
  out291.map ([[0], [3], [1, 2], [6], [4, 5], [7]] :: ·) ++
  out904.map ([[0], [3], [1], [2, 6], [4, 5], [7]] :: ·) ++
  out734.map ([[0], [3], [1, 2], [6], [4], [5, 7]] :: ·) ++
  out921.map ([[0], [3], [1], [2, 6], [4], [5, 7]] :: ·) ++
  out922.map ([[0], [3], [1], [2], [6], [4, 5, 7]] :: ·) ++
  out923.map ([[0, 3], [1], [2], [6], [4, 5, 7]] :: ·) ++
  out924.map ([[0], [3], [1, 2, 6], [4, 5, 7]] :: ·) ++
  out925.map ([[0, 3], [1, 2, 6], [4, 5, 7]] :: ·) ++ [])

theorem checked926 : fastSearch 0 12 [0, 3, 1, 2, 6, 4, 5, 7] = out926 :=
  (fastSearch_step 0 11 [0, 3, 1, 2, 6, 4, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 3, 1, 2, 6, 4, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 11 (afterEvent e)).map (e :: ·)) next926).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1, 2, 6], [4], [5], [7]] :: ·)) checked899)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1, 2, 6], [4], [5], [7]] :: ·)) checked900)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1, 2], [6], [4, 5], [7]] :: ·)) checked291)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1], [2, 6], [4, 5], [7]] :: ·)) checked904)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1, 2], [6], [4], [5, 7]] :: ·)) checked734)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1], [2, 6], [4], [5, 7]] :: ·)) checked921)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1], [2], [6], [4, 5, 7]] :: ·)) checked922)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1], [2], [6], [4, 5, 7]] :: ·)) checked923)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1, 2, 6], [4, 5, 7]] :: ·)) checked924)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1, 2, 6], [4, 5, 7]] :: ·)) checked925)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out939 : List Schedule := [] ++ (out927.map ([[0], [1, 3, 6], [4], [2], [5], [7]] :: ·) ++
  out928.map ([[0], [1, 3], [6], [4], [2, 5], [7]] :: ·) ++
  out929.map ([[0], [1], [3, 6], [4], [2, 5], [7]] :: ·) ++
  out930.map ([[0, 1, 3, 6], [4], [2, 5], [7]] :: ·) ++
  out931.map ([[0], [1, 3], [6], [4], [2], [5, 7]] :: ·) ++
  out932.map ([[0], [1], [3, 6], [4], [2], [5, 7]] :: ·) ++
  out933.map ([[0, 1, 3, 6], [4], [2], [5, 7]] :: ·) ++
  out934.map ([[0], [1], [3], [6], [4], [2, 5, 7]] :: ·) ++
  out935.map ([[0, 1], [3], [6], [4], [2, 5, 7]] :: ·) ++
  out936.map ([[0, 1, 3], [6], [4], [2, 5, 7]] :: ·) ++
  out937.map ([[0], [1, 3, 6], [4], [2, 5, 7]] :: ·) ++
  out938.map ([[0, 1, 3, 6], [4], [2, 5, 7]] :: ·) ++ [])

theorem checked939 : fastSearch 0 12 [0, 1, 3, 6, 4, 2, 5, 7] = out939 :=
  (fastSearch_step 0 11 [0, 1, 3, 6, 4, 2, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 3, 6, 4, 2, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 11 (afterEvent e)).map (e :: ·)) next939).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3, 6], [4], [2], [5], [7]] :: ·)) checked927)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3], [6], [4], [2, 5], [7]] :: ·)) checked928)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3, 6], [4], [2, 5], [7]] :: ·)) checked929)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3, 6], [4], [2, 5], [7]] :: ·)) checked930)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3], [6], [4], [2], [5, 7]] :: ·)) checked931)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3, 6], [4], [2], [5, 7]] :: ·)) checked932)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3, 6], [4], [2], [5, 7]] :: ·)) checked933)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3], [6], [4], [2, 5, 7]] :: ·)) checked934)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [3], [6], [4], [2, 5, 7]] :: ·)) checked935)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [6], [4], [2, 5, 7]] :: ·)) checked936)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3, 6], [4], [2, 5, 7]] :: ·)) checked937)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3, 6], [4], [2, 5, 7]] :: ·)) checked938)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out951 : List Schedule := [] ++ (out19.map ([[0], [3], [1, 2, 4], [6], [7], [5]] :: ·) ++
  out942.map ([[0, 3], [1, 2, 4], [6], [7], [5]] :: ·) ++
  out734.map ([[0], [3], [1, 2], [4, 6], [7], [5]] :: ·) ++
  out931.map ([[0], [3], [1], [2, 4, 6], [7], [5]] :: ·) ++
  out943.map ([[0, 3], [1], [2, 4, 6], [7], [5]] :: ·) ++
  out944.map ([[0, 3], [1, 2, 4, 6], [7], [5]] :: ·) ++
  out785.map ([[0], [3], [1, 2], [4], [6, 7], [5]] :: ·) ++
  out945.map ([[0], [3], [1], [2, 4], [6, 7], [5]] :: ·) ++
  out946.map ([[0], [3], [1], [2], [4, 6, 7], [5]] :: ·) ++
  out947.map ([[0, 3], [1], [2], [4, 6, 7], [5]] :: ·) ++
  out948.map ([[0, 3], [1], [2, 4, 6, 7], [5]] :: ·) ++
  out949.map ([[0], [3], [1, 2, 4, 6, 7], [5]] :: ·) ++
  out950.map ([[0, 3], [1, 2, 4, 6, 7], [5]] :: ·) ++ [])

theorem checked951 : fastSearch 0 12 [0, 3, 1, 2, 4, 6, 7, 5] = out951 :=
  (fastSearch_step 0 11 [0, 3, 1, 2, 4, 6, 7, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 3, 1, 2, 4, 6, 7, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 11 (afterEvent e)).map (e :: ·)) next951).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1, 2, 4], [6], [7], [5]] :: ·)) checked19)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1, 2, 4], [6], [7], [5]] :: ·)) checked942)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1, 2], [4, 6], [7], [5]] :: ·)) checked734)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1], [2, 4, 6], [7], [5]] :: ·)) checked931)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1], [2, 4, 6], [7], [5]] :: ·)) checked943)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1, 2, 4, 6], [7], [5]] :: ·)) checked944)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1, 2], [4], [6, 7], [5]] :: ·)) checked785)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1], [2, 4], [6, 7], [5]] :: ·)) checked945)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1], [2], [4, 6, 7], [5]] :: ·)) checked946)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1], [2], [4, 6, 7], [5]] :: ·)) checked947)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1], [2, 4, 6, 7], [5]] :: ·)) checked948)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1, 2, 4, 6, 7], [5]] :: ·)) checked949)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1, 2, 4, 6, 7], [5]] :: ·)) checked950)
      (rfl : ([] : List Schedule) = []))))))))))))))))

end MarkedDeterminantCoverage0
