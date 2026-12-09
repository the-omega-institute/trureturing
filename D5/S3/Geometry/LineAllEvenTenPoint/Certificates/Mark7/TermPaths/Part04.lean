/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/TermPaths/Part04
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/TermPaths/Part04.checked716
   digest: Combine exact sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark7.TermPaths.Part03

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

def out716 : List Schedule := [] ++ (out715.map ([[1], [0, 4], [3], [2, 6], [5], [7]] :: ·) ++ [])

theorem checked716 : fastSearch 7 12 [1, 0, 4, 3, 2, 6, 5, 7] = out716 :=
  (fastSearch_step 7 11 [1, 0, 4, 3, 2, 6, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 4, 3, 2, 6, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 11 (afterEvent e)).map (e :: ·)) next716).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 4], [3], [2, 6], [5], [7]] :: ·)) checked715)
      (rfl : ([] : List Schedule) = []))))

def out723 : List Schedule := [] ++ (out719.map ([[0, 4], [3], [1, 6], [2], [5], [7]] :: ·) ++
  out720.map ([[0, 4], [3], [1], [6], [2, 5], [7]] :: ·) ++
  out721.map ([[0], [4], [3], [1, 6], [2, 5], [7]] :: ·) ++
  out722.map ([[0, 4], [3], [1, 6], [2, 5, 7]] :: ·) ++ [])

theorem checked723 : fastSearch 7 11 [0, 4, 3, 1, 6, 2, 5, 7] = out723 :=
  (fastSearch_step 7 10 [0, 4, 3, 1, 6, 2, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 4, 3, 1, 6, 2, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next723).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [3], [1, 6], [2], [5], [7]] :: ·)) checked719)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [3], [1], [6], [2, 5], [7]] :: ·)) checked720)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [3], [1, 6], [2, 5], [7]] :: ·)) checked721)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [3], [1, 6], [2, 5, 7]] :: ·)) checked722)
      (rfl : ([] : List Schedule) = [])))))))

def out725 : List Schedule := [] ++ (out717.map ([[0, 4], [1, 3], [2], [6], [5], [7]] :: ·) ++
  out718.map ([[0, 4], [1], [3], [2, 6], [5], [7]] :: ·) ++
  out723.map ([[0], [4], [1, 3], [2, 6], [5], [7]] :: ·) ++
  out724.map ([[0, 4], [1, 3], [2, 6], [5, 7]] :: ·) ++ [])

theorem checked725 : fastSearch 7 12 [0, 4, 1, 3, 2, 6, 5, 7] = out725 :=
  (fastSearch_step 7 11 [0, 4, 1, 3, 2, 6, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 4, 1, 3, 2, 6, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 11 (afterEvent e)).map (e :: ·)) next725).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [1, 3], [2], [6], [5], [7]] :: ·)) checked717)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [1], [3], [2, 6], [5], [7]] :: ·)) checked718)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [1, 3], [2, 6], [5], [7]] :: ·)) checked723)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [1, 3], [2, 6], [5, 7]] :: ·)) checked724)
      (rfl : ([] : List Schedule) = [])))))))

def out733 : List Schedule := [] ++ (out672.map ([[0, 1, 4], [3], [2], [5], [6], [7]] :: ·) ++
  out691.map ([[0, 1], [4], [3], [2, 5], [6], [7]] :: ·) ++
  out704.map ([[0], [1, 4], [3], [2, 5], [6], [7]] :: ·) ++
  out716.map ([[0, 1], [4], [3], [2], [5, 6], [7]] :: ·) ++
  out725.map ([[0], [1, 4], [3], [2], [5, 6], [7]] :: ·) ++
  out726.map ([[0], [1], [4], [3], [2, 5, 6], [7]] :: ·) ++
  out727.map ([[0, 1, 4], [3], [2, 5, 6], [7]] :: ·) ++
  out728.map ([[0, 1, 4], [3], [2], [5], [6, 7]] :: ·) ++
  out729.map ([[0, 1, 4], [3], [2], [5, 6, 7]] :: ·) ++
  out730.map ([[0, 1], [4], [3], [2, 5, 6, 7]] :: ·) ++
  out731.map ([[0], [1, 4], [3], [2, 5, 6, 7]] :: ·) ++
  out732.map ([[0, 1, 4], [3], [2, 5, 6, 7]] :: ·) ++ [])

theorem checked733 : fastSearch 7 13 [0, 1, 4, 3, 2, 5, 6, 7] = out733 :=
  (fastSearch_step 7 12 [0, 1, 4, 3, 2, 5, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 4, 3, 2, 5, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 12 (afterEvent e)).map (e :: ·)) next733).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [3], [2], [5], [6], [7]] :: ·)) checked672)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [4], [3], [2, 5], [6], [7]] :: ·)) checked691)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4], [3], [2, 5], [6], [7]] :: ·)) checked704)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [4], [3], [2], [5, 6], [7]] :: ·)) checked716)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4], [3], [2], [5, 6], [7]] :: ·)) checked725)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4], [3], [2, 5, 6], [7]] :: ·)) checked726)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [3], [2, 5, 6], [7]] :: ·)) checked727)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [3], [2], [5], [6, 7]] :: ·)) checked728)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [3], [2], [5, 6, 7]] :: ·)) checked729)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [4], [3], [2, 5, 6, 7]] :: ·)) checked730)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4], [3], [2, 5, 6, 7]] :: ·)) checked731)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [3], [2, 5, 6, 7]] :: ·)) checked732)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out740 : List Schedule := [] ++ (out128.map ([[1, 3], [2, 5], [0], [6], [4], [7]] :: ·) ++
  out737.map ([[1, 3], [2], [5], [0, 6], [4], [7]] :: ·) ++
  out738.map ([[1], [3], [2, 5], [0, 6], [4], [7]] :: ·) ++
  out739.map ([[1, 3], [2, 5], [0, 6], [4, 7]] :: ·) ++ [])

theorem checked740 : fastSearch 7 11 [1, 3, 2, 5, 0, 6, 4, 7] = out740 :=
  (fastSearch_step 7 10 [1, 3, 2, 5, 0, 6, 4, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 3, 2, 5, 0, 6, 4, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next740).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [2, 5], [0], [6], [4], [7]] :: ·)) checked128)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [2], [5], [0, 6], [4], [7]] :: ·)) checked737)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [2, 5], [0, 6], [4], [7]] :: ·)) checked738)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [2, 5], [0, 6], [4, 7]] :: ·)) checked739)
      (rfl : ([] : List Schedule) = [])))))))

def out742 : List Schedule := [] ++ (out735.map ([[1, 3], [2], [0, 5], [4], [6], [7]] :: ·) ++
  out736.map ([[1, 3], [2], [0], [5], [4, 6], [7]] :: ·) ++
  out740.map ([[1], [3], [2], [0, 5], [4, 6], [7]] :: ·) ++
  out741.map ([[1, 3], [2], [0, 5], [4, 6, 7]] :: ·) ++ [])

theorem checked742 : fastSearch 7 12 [1, 3, 2, 0, 5, 4, 6, 7] = out742 :=
  (fastSearch_step 7 11 [1, 3, 2, 0, 5, 4, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 3, 2, 0, 5, 4, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 11 (afterEvent e)).map (e :: ·)) next742).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [2], [0, 5], [4], [6], [7]] :: ·)) checked735)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [2], [0], [5], [4, 6], [7]] :: ·)) checked736)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [2], [0, 5], [4, 6], [7]] :: ·)) checked740)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [2], [0, 5], [4, 6, 7]] :: ·)) checked741)
      (rfl : ([] : List Schedule) = [])))))))

def out753 : List Schedule := [] ++ (out743.map ([[2], [1, 5], [0, 3], [4], [6], [7]] :: ·) ++
  out744.map ([[2], [1, 5], [0], [3, 4], [6], [7]] :: ·) ++
  out305.map ([[2], [1], [5], [0, 3, 4], [6], [7]] :: ·) ++
  out745.map ([[2], [1, 5], [0], [3], [4, 6], [7]] :: ·) ++
  out746.map ([[2], [1], [5], [0, 3], [4, 6], [7]] :: ·) ++
  out747.map ([[2], [1], [5], [0], [3, 4, 6], [7]] :: ·) ++
  out748.map ([[2], [1], [5], [0, 3, 4], [6, 7]] :: ·) ++
  out749.map ([[2], [1, 5], [0, 3], [4, 6, 7]] :: ·) ++
  out750.map ([[2], [1, 5], [0], [3, 4, 6, 7]] :: ·) ++
  out751.map ([[2], [1], [5], [0, 3, 4, 6, 7]] :: ·) ++
  out752.map ([[2], [1, 5], [0, 3, 4, 6, 7]] :: ·) ++ [])

theorem checked753 : fastSearch 7 11 [2, 1, 5, 0, 3, 4, 6, 7] = out753 :=
  (fastSearch_step 7 10 [2, 1, 5, 0, 3, 4, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [2, 1, 5, 0, 3, 4, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next753).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1, 5], [0, 3], [4], [6], [7]] :: ·)) checked743)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1, 5], [0], [3, 4], [6], [7]] :: ·)) checked744)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1], [5], [0, 3, 4], [6], [7]] :: ·)) checked305)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1, 5], [0], [3], [4, 6], [7]] :: ·)) checked745)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1], [5], [0, 3], [4, 6], [7]] :: ·)) checked746)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1], [5], [0], [3, 4, 6], [7]] :: ·)) checked747)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1], [5], [0, 3, 4], [6, 7]] :: ·)) checked748)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1, 5], [0, 3], [4, 6, 7]] :: ·)) checked749)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1, 5], [0], [3, 4, 6, 7]] :: ·)) checked750)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1], [5], [0, 3, 4, 6, 7]] :: ·)) checked751)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1, 5], [0, 3, 4, 6, 7]] :: ·)) checked752)
      (rfl : ([] : List Schedule) = []))))))))))))))

def out764 : List Schedule := [] ++ (out754.map ([[1, 2, 5], [0], [4], [3], [6], [7]] :: ·) ++
  out755.map ([[1, 2], [5], [0, 4], [3], [6], [7]] :: ·) ++
  out756.map ([[1], [2, 5], [0, 4], [3], [6], [7]] :: ·) ++
  out332.map ([[1, 2], [5], [0], [4], [3, 6], [7]] :: ·) ++
  out757.map ([[1], [2, 5], [0], [4], [3, 6], [7]] :: ·) ++
  out758.map ([[1], [2], [5], [0, 4], [3, 6], [7]] :: ·) ++
  out759.map ([[1, 2, 5], [0, 4], [3, 6], [7]] :: ·) ++
  out760.map ([[1, 2, 5], [0], [4], [3], [6, 7]] :: ·) ++
  out761.map ([[1, 2, 5], [0], [4], [3, 6, 7]] :: ·) ++
  out762.map ([[1, 2], [5], [0, 4], [3, 6, 7]] :: ·) ++
  out763.map ([[1], [2, 5], [0, 4], [3, 6, 7]] :: ·) ++
  out312.map ([[1, 2, 5], [0, 4], [3, 6, 7]] :: ·) ++ [])

theorem checked764 : fastSearch 7 11 [1, 2, 5, 0, 4, 3, 6, 7] = out764 :=
  (fastSearch_step 7 10 [1, 2, 5, 0, 4, 3, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 2, 5, 0, 4, 3, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next764).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2, 5], [0], [4], [3], [6], [7]] :: ·)) checked754)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [5], [0, 4], [3], [6], [7]] :: ·)) checked755)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2, 5], [0, 4], [3], [6], [7]] :: ·)) checked756)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [5], [0], [4], [3, 6], [7]] :: ·)) checked332)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2, 5], [0], [4], [3, 6], [7]] :: ·)) checked757)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [5], [0, 4], [3, 6], [7]] :: ·)) checked758)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2, 5], [0, 4], [3, 6], [7]] :: ·)) checked759)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2, 5], [0], [4], [3], [6, 7]] :: ·)) checked760)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2, 5], [0], [4], [3, 6, 7]] :: ·)) checked761)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [5], [0, 4], [3, 6, 7]] :: ·)) checked762)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2, 5], [0, 4], [3, 6, 7]] :: ·)) checked763)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2, 5], [0, 4], [3, 6, 7]] :: ·)) checked312)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out775 : List Schedule := [] ++ (out766.map ([[1, 2, 5], [0], [3], [6], [4], [7]] :: ·) ++
  out746.map ([[1, 2], [5], [0, 3], [6], [4], [7]] :: ·) ++
  out767.map ([[1], [2, 5], [0, 3], [6], [4], [7]] :: ·) ++
  out768.map ([[1, 2], [5], [0], [3, 6], [4], [7]] :: ·) ++
  out769.map ([[1], [2, 5], [0], [3, 6], [4], [7]] :: ·) ++
  out770.map ([[1], [2], [5], [0, 3, 6], [4], [7]] :: ·) ++
  out771.map ([[1, 2, 5], [0, 3, 6], [4], [7]] :: ·) ++
  out772.map ([[1, 2, 5], [0], [3], [6], [4, 7]] :: ·) ++
  out773.map ([[1], [2], [5], [0, 3, 6], [4, 7]] :: ·) ++
  out774.map ([[1, 2, 5], [0, 3, 6], [4, 7]] :: ·) ++ [])

theorem checked775 : fastSearch 7 11 [1, 2, 5, 0, 3, 6, 4, 7] = out775 :=
  (fastSearch_step 7 10 [1, 2, 5, 0, 3, 6, 4, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 2, 5, 0, 3, 6, 4, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next775).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2, 5], [0], [3], [6], [4], [7]] :: ·)) checked766)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [5], [0, 3], [6], [4], [7]] :: ·)) checked746)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2, 5], [0, 3], [6], [4], [7]] :: ·)) checked767)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [5], [0], [3, 6], [4], [7]] :: ·)) checked768)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2, 5], [0], [3, 6], [4], [7]] :: ·)) checked769)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [5], [0, 3, 6], [4], [7]] :: ·)) checked770)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2, 5], [0, 3, 6], [4], [7]] :: ·)) checked771)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2, 5], [0], [3], [6], [4, 7]] :: ·)) checked772)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [5], [0, 3, 6], [4, 7]] :: ·)) checked773)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2, 5], [0, 3, 6], [4, 7]] :: ·)) checked774)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out783 : List Schedule := [] ++ (out753.map ([[1, 2], [0, 5], [3], [4], [6], [7]] :: ·) ++
  out303.map ([[1, 2], [0], [5], [3, 4], [6], [7]] :: ·) ++
  out764.map ([[1], [2], [0, 5], [3, 4], [6], [7]] :: ·) ++
  out765.map ([[1, 2], [0], [5], [3], [4, 6], [7]] :: ·) ++
  out775.map ([[1], [2], [0, 5], [3], [4, 6], [7]] :: ·) ++
  out776.map ([[1], [2], [0], [5], [3, 4, 6], [7]] :: ·) ++
  out777.map ([[1, 2], [0, 5], [3, 4, 6], [7]] :: ·) ++
  out778.map ([[1, 2], [0, 5], [3, 4], [6, 7]] :: ·) ++
  out779.map ([[1, 2], [0, 5], [3], [4, 6, 7]] :: ·) ++
  out780.map ([[1, 2], [0], [5], [3, 4, 6, 7]] :: ·) ++
  out781.map ([[1], [2], [0, 5], [3, 4, 6, 7]] :: ·) ++
  out782.map ([[1, 2], [0, 5], [3, 4, 6, 7]] :: ·) ++ [])

theorem checked783 : fastSearch 7 12 [1, 2, 0, 5, 3, 4, 6, 7] = out783 :=
  (fastSearch_step 7 11 [1, 2, 0, 5, 3, 4, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 2, 0, 5, 3, 4, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 11 (afterEvent e)).map (e :: ·)) next783).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [0, 5], [3], [4], [6], [7]] :: ·)) checked753)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [0], [5], [3, 4], [6], [7]] :: ·)) checked303)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [0, 5], [3, 4], [6], [7]] :: ·)) checked764)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [0], [5], [3], [4, 6], [7]] :: ·)) checked765)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [0, 5], [3], [4, 6], [7]] :: ·)) checked775)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [0], [5], [3, 4, 6], [7]] :: ·)) checked776)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [0, 5], [3, 4, 6], [7]] :: ·)) checked777)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [0, 5], [3, 4], [6, 7]] :: ·)) checked778)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [0, 5], [3], [4, 6, 7]] :: ·)) checked779)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [0], [5], [3, 4, 6, 7]] :: ·)) checked780)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [0, 5], [3, 4, 6, 7]] :: ·)) checked781)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [0, 5], [3, 4, 6, 7]] :: ·)) checked782)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out796 : List Schedule := [] ++ (out784.map ([[1, 5], [0, 3], [4], [2], [6], [7]] :: ·) ++
  out785.map ([[1, 5], [0], [3, 4], [2], [6], [7]] :: ·) ++
  out786.map ([[1], [5], [0, 3, 4], [2], [6], [7]] :: ·) ++
  out787.map ([[1, 5], [0], [3], [4], [2, 6], [7]] :: ·) ++
  out788.map ([[1], [5], [0, 3], [4], [2, 6], [7]] :: ·) ++
  out789.map ([[1], [5], [0], [3, 4], [2, 6], [7]] :: ·) ++
  out790.map ([[1, 5], [0, 3, 4], [2, 6], [7]] :: ·) ++
  out791.map ([[1], [5], [0, 3, 4], [2], [6, 7]] :: ·) ++
  out792.map ([[1, 5], [0, 3], [4], [2, 6, 7]] :: ·) ++
  out793.map ([[1, 5], [0], [3, 4], [2, 6, 7]] :: ·) ++
  out794.map ([[1], [5], [0, 3, 4], [2, 6, 7]] :: ·) ++
  out795.map ([[1, 5], [0, 3, 4], [2, 6, 7]] :: ·) ++ [])

theorem checked796 : fastSearch 7 11 [1, 5, 0, 3, 4, 2, 6, 7] = out796 :=
  (fastSearch_step 7 10 [1, 5, 0, 3, 4, 2, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 5, 0, 3, 4, 2, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next796).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1, 5], [0, 3], [4], [2], [6], [7]] :: ·)) checked784)
      (congrArg₂ List.append (congrArg (List.map ([[1, 5], [0], [3, 4], [2], [6], [7]] :: ·)) checked785)
      (congrArg₂ List.append (congrArg (List.map ([[1], [5], [0, 3, 4], [2], [6], [7]] :: ·)) checked786)
      (congrArg₂ List.append (congrArg (List.map ([[1, 5], [0], [3], [4], [2, 6], [7]] :: ·)) checked787)
      (congrArg₂ List.append (congrArg (List.map ([[1], [5], [0, 3], [4], [2, 6], [7]] :: ·)) checked788)
      (congrArg₂ List.append (congrArg (List.map ([[1], [5], [0], [3, 4], [2, 6], [7]] :: ·)) checked789)
      (congrArg₂ List.append (congrArg (List.map ([[1, 5], [0, 3, 4], [2, 6], [7]] :: ·)) checked790)
      (congrArg₂ List.append (congrArg (List.map ([[1], [5], [0, 3, 4], [2], [6, 7]] :: ·)) checked791)
      (congrArg₂ List.append (congrArg (List.map ([[1, 5], [0, 3], [4], [2, 6, 7]] :: ·)) checked792)
      (congrArg₂ List.append (congrArg (List.map ([[1, 5], [0], [3, 4], [2, 6, 7]] :: ·)) checked793)
      (congrArg₂ List.append (congrArg (List.map ([[1], [5], [0, 3, 4], [2, 6, 7]] :: ·)) checked794)
      (congrArg₂ List.append (congrArg (List.map ([[1, 5], [0, 3, 4], [2, 6, 7]] :: ·)) checked795)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out801 : List Schedule := [] ++ (out797.map ([[1, 5], [0, 3], [2], [6], [4], [7]] :: ·) ++
  out798.map ([[1, 5], [0], [3], [2, 6], [4], [7]] :: ·) ++
  out799.map ([[1], [5], [0, 3], [2, 6], [4], [7]] :: ·) ++
  out800.map ([[1, 5], [0, 3], [2, 6], [4, 7]] :: ·) ++ [])

theorem checked801 : fastSearch 7 11 [1, 5, 0, 3, 2, 6, 4, 7] = out801 :=
  (fastSearch_step 7 10 [1, 5, 0, 3, 2, 6, 4, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 5, 0, 3, 2, 6, 4, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next801).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1, 5], [0, 3], [2], [6], [4], [7]] :: ·)) checked797)
      (congrArg₂ List.append (congrArg (List.map ([[1, 5], [0], [3], [2, 6], [4], [7]] :: ·)) checked798)
      (congrArg₂ List.append (congrArg (List.map ([[1], [5], [0, 3], [2, 6], [4], [7]] :: ·)) checked799)
      (congrArg₂ List.append (congrArg (List.map ([[1, 5], [0, 3], [2, 6], [4, 7]] :: ·)) checked800)
      (rfl : ([] : List Schedule) = [])))))))

def out804 : List Schedule := [] ++ (out796.map ([[1], [0, 5], [3], [2, 4], [6], [7]] :: ·) ++
  out801.map ([[1], [0, 5], [3], [2], [4, 6], [7]] :: ·) ++
  out802.map ([[1], [0], [5], [3], [2, 4, 6], [7]] :: ·) ++
  out803.map ([[1], [0, 5], [3], [2, 4, 6, 7]] :: ·) ++ [])

theorem checked804 : fastSearch 7 12 [1, 0, 5, 3, 2, 4, 6, 7] = out804 :=
  (fastSearch_step 7 11 [1, 0, 5, 3, 2, 4, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 5, 3, 2, 4, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 11 (afterEvent e)).map (e :: ·)) next804).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 5], [3], [2, 4], [6], [7]] :: ·)) checked796)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 5], [3], [2], [4, 6], [7]] :: ·)) checked801)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [5], [3], [2, 4, 6], [7]] :: ·)) checked802)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 5], [3], [2, 4, 6, 7]] :: ·)) checked803)
      (rfl : ([] : List Schedule) = [])))))))

def out809 : List Schedule := [] ++ (out806.map ([[1, 2, 5], [3], [0], [6], [4], [7]] :: ·) ++
  out21.map ([[1, 2], [5], [3], [0, 6], [4], [7]] :: ·) ++
  out807.map ([[1], [2, 5], [3], [0, 6], [4], [7]] :: ·) ++
  out808.map ([[1, 2, 5], [3], [0], [6], [4, 7]] :: ·) ++ [])

theorem checked809 : fastSearch 7 11 [1, 2, 5, 3, 0, 6, 4, 7] = out809 :=
  (fastSearch_step 7 10 [1, 2, 5, 3, 0, 6, 4, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 2, 5, 3, 0, 6, 4, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next809).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2, 5], [3], [0], [6], [4], [7]] :: ·)) checked806)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [5], [3], [0, 6], [4], [7]] :: ·)) checked21)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2, 5], [3], [0, 6], [4], [7]] :: ·)) checked807)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2, 5], [3], [0], [6], [4, 7]] :: ·)) checked808)
      (rfl : ([] : List Schedule) = [])))))))

def out814 : List Schedule := [] ++ (out811.map ([[1, 2, 3], [0], [6], [5], [4], [7]] :: ·) ++
  out812.map ([[1, 2], [3], [0, 6], [5], [4], [7]] :: ·) ++
  out174.map ([[1], [2, 3], [0, 6], [5], [4], [7]] :: ·) ++
  out813.map ([[1, 2, 3], [0], [6], [5], [4, 7]] :: ·) ++ [])

theorem checked814 : fastSearch 7 11 [1, 2, 3, 0, 6, 5, 4, 7] = out814 :=
  (fastSearch_step 7 10 [1, 2, 3, 0, 6, 5, 4, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 2, 3, 0, 6, 5, 4, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next814).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2, 3], [0], [6], [5], [4], [7]] :: ·)) checked811)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [3], [0, 6], [5], [4], [7]] :: ·)) checked812)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2, 3], [0, 6], [5], [4], [7]] :: ·)) checked174)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2, 3], [0], [6], [5], [4, 7]] :: ·)) checked813)
      (rfl : ([] : List Schedule) = [])))))))

def out821 : List Schedule := [] ++ (out805.map ([[1, 2], [0, 3], [5], [6], [4], [7]] :: ·) ++
  out765.map ([[1, 2], [0], [3, 5], [6], [4], [7]] :: ·) ++
  out809.map ([[1], [2], [0, 3, 5], [6], [4], [7]] :: ·) ++
  out810.map ([[1, 2], [0], [3], [5, 6], [4], [7]] :: ·) ++
  out814.map ([[1], [2], [0, 3], [5, 6], [4], [7]] :: ·) ++
  out815.map ([[1], [2], [0], [3, 5, 6], [4], [7]] :: ·) ++
  out816.map ([[1], [2], [0, 3, 5], [6], [4, 7]] :: ·) ++
  out817.map ([[1, 2], [0, 3], [5, 6], [4, 7]] :: ·) ++
  out818.map ([[1], [2], [0], [3, 5, 6], [4, 7]] :: ·) ++
  out819.map ([[1], [2], [0, 3, 5, 6], [4, 7]] :: ·) ++
  out820.map ([[1, 2], [0, 3, 5, 6], [4, 7]] :: ·) ++ [])

theorem checked821 : fastSearch 7 12 [1, 2, 0, 3, 5, 6, 4, 7] = out821 :=
  (fastSearch_step 7 11 [1, 2, 0, 3, 5, 6, 4, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 2, 0, 3, 5, 6, 4, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 11 (afterEvent e)).map (e :: ·)) next821).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [0, 3], [5], [6], [4], [7]] :: ·)) checked805)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [0], [3, 5], [6], [4], [7]] :: ·)) checked765)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [0, 3, 5], [6], [4], [7]] :: ·)) checked809)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [0], [3], [5, 6], [4], [7]] :: ·)) checked810)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [0, 3], [5, 6], [4], [7]] :: ·)) checked814)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [0], [3, 5, 6], [4], [7]] :: ·)) checked815)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [0, 3, 5], [6], [4, 7]] :: ·)) checked816)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [0, 3], [5, 6], [4, 7]] :: ·)) checked817)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [0], [3, 5, 6], [4, 7]] :: ·)) checked818)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [0, 3, 5, 6], [4, 7]] :: ·)) checked819)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [0, 3, 5, 6], [4, 7]] :: ·)) checked820)
      (rfl : ([] : List Schedule) = []))))))))))))))

def out825 : List Schedule := [] ++ (out155.map ([[1], [0, 3], [2, 5], [6], [4], [7]] :: ·) ++
  out822.map ([[1], [0, 3], [2], [5, 6], [4], [7]] :: ·) ++
  out823.map ([[1], [0], [3], [2, 5, 6], [4], [7]] :: ·) ++
  out824.map ([[1], [0], [3], [2, 5, 6], [4, 7]] :: ·) ++ [])

theorem checked825 : fastSearch 7 12 [1, 0, 3, 2, 5, 6, 4, 7] = out825 :=
  (fastSearch_step 7 11 [1, 0, 3, 2, 5, 6, 4, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 3, 2, 5, 6, 4, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 11 (afterEvent e)).map (e :: ·)) next825).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3], [2, 5], [6], [4], [7]] :: ·)) checked155)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3], [2], [5, 6], [4], [7]] :: ·)) checked822)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [3], [2, 5, 6], [4], [7]] :: ·)) checked823)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [3], [2, 5, 6], [4, 7]] :: ·)) checked824)
      (rfl : ([] : List Schedule) = [])))))))

def out836 : List Schedule := [] ++ (out768.map ([[1, 2], [0, 5], [6], [3], [4], [7]] :: ·) ++
  out827.map ([[1, 2], [0], [5, 6], [3], [4], [7]] :: ·) ++
  out828.map ([[1], [2], [0, 5, 6], [3], [4], [7]] :: ·) ++
  out333.map ([[1, 2], [0], [5], [6], [3, 4], [7]] :: ·) ++
  out334.map ([[1], [2], [0, 5], [6], [3, 4], [7]] :: ·) ++
  out829.map ([[1], [2], [0], [5, 6], [3, 4], [7]] :: ·) ++
  out830.map ([[1, 2], [0, 5, 6], [3, 4], [7]] :: ·) ++
  out831.map ([[1], [2], [0, 5, 6], [3], [4, 7]] :: ·) ++
  out832.map ([[1, 2], [0, 5], [6], [3, 4, 7]] :: ·) ++
  out833.map ([[1, 2], [0], [5, 6], [3, 4, 7]] :: ·) ++
  out834.map ([[1], [2], [0, 5, 6], [3, 4, 7]] :: ·) ++
  out835.map ([[1, 2], [0, 5, 6], [3, 4, 7]] :: ·) ++ [])

theorem checked836 : fastSearch 7 11 [1, 2, 0, 5, 6, 3, 4, 7] = out836 :=
  (fastSearch_step 7 10 [1, 2, 0, 5, 6, 3, 4, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 2, 0, 5, 6, 3, 4, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next836).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [0, 5], [6], [3], [4], [7]] :: ·)) checked768)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [0], [5, 6], [3], [4], [7]] :: ·)) checked827)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [0, 5, 6], [3], [4], [7]] :: ·)) checked828)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [0], [5], [6], [3, 4], [7]] :: ·)) checked333)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [0, 5], [6], [3, 4], [7]] :: ·)) checked334)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [0], [5, 6], [3, 4], [7]] :: ·)) checked829)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [0, 5, 6], [3, 4], [7]] :: ·)) checked830)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [0, 5, 6], [3], [4, 7]] :: ·)) checked831)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [0, 5], [6], [3, 4, 7]] :: ·)) checked832)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [0], [5, 6], [3, 4, 7]] :: ·)) checked833)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [0, 5, 6], [3, 4, 7]] :: ·)) checked834)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [0, 5, 6], [3, 4, 7]] :: ·)) checked835)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out849 : List Schedule := [] ++ (out837.map ([[1, 5], [0, 6], [2], [3], [4], [7]] :: ·) ++
  out838.map ([[1, 5], [0], [6], [2, 3], [4], [7]] :: ·) ++
  out839.map ([[1], [5], [0, 6], [2, 3], [4], [7]] :: ·) ++
  out840.map ([[1, 5], [0], [6], [2], [3, 4], [7]] :: ·) ++
  out841.map ([[1], [5], [0, 6], [2], [3, 4], [7]] :: ·) ++
  out842.map ([[1], [5], [0], [6], [2, 3, 4], [7]] :: ·) ++
  out843.map ([[1, 5], [0, 6], [2, 3, 4], [7]] :: ·) ++
  out844.map ([[1, 5], [0, 6], [2, 3], [4, 7]] :: ·) ++
  out845.map ([[1, 5], [0, 6], [2], [3, 4, 7]] :: ·) ++
  out846.map ([[1, 5], [0], [6], [2, 3, 4, 7]] :: ·) ++
  out847.map ([[1], [5], [0, 6], [2, 3, 4, 7]] :: ·) ++
  out848.map ([[1, 5], [0, 6], [2, 3, 4, 7]] :: ·) ++ [])

theorem checked849 : fastSearch 7 10 [1, 5, 0, 6, 2, 3, 4, 7] = out849 :=
  (fastSearch_step 7 9 [1, 5, 0, 6, 2, 3, 4, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 5, 0, 6, 2, 3, 4, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 9 (afterEvent e)).map (e :: ·)) next849).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1, 5], [0, 6], [2], [3], [4], [7]] :: ·)) checked837)
      (congrArg₂ List.append (congrArg (List.map ([[1, 5], [0], [6], [2, 3], [4], [7]] :: ·)) checked838)
      (congrArg₂ List.append (congrArg (List.map ([[1], [5], [0, 6], [2, 3], [4], [7]] :: ·)) checked839)
      (congrArg₂ List.append (congrArg (List.map ([[1, 5], [0], [6], [2], [3, 4], [7]] :: ·)) checked840)
      (congrArg₂ List.append (congrArg (List.map ([[1], [5], [0, 6], [2], [3, 4], [7]] :: ·)) checked841)
      (congrArg₂ List.append (congrArg (List.map ([[1], [5], [0], [6], [2, 3, 4], [7]] :: ·)) checked842)
      (congrArg₂ List.append (congrArg (List.map ([[1, 5], [0, 6], [2, 3, 4], [7]] :: ·)) checked843)
      (congrArg₂ List.append (congrArg (List.map ([[1, 5], [0, 6], [2, 3], [4, 7]] :: ·)) checked844)
      (congrArg₂ List.append (congrArg (List.map ([[1, 5], [0, 6], [2], [3, 4, 7]] :: ·)) checked845)
      (congrArg₂ List.append (congrArg (List.map ([[1, 5], [0], [6], [2, 3, 4, 7]] :: ·)) checked846)
      (congrArg₂ List.append (congrArg (List.map ([[1], [5], [0, 6], [2, 3, 4, 7]] :: ·)) checked847)
      (congrArg₂ List.append (congrArg (List.map ([[1, 5], [0, 6], [2, 3, 4, 7]] :: ·)) checked848)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out853 : List Schedule := [] ++ (out849.map ([[1], [0, 5], [2, 6], [3], [4], [7]] :: ·) ++
  out850.map ([[1], [0, 5], [2], [6], [3, 4], [7]] :: ·) ++
  out851.map ([[1], [0], [5], [2, 6], [3, 4], [7]] :: ·) ++
  out852.map ([[1], [0, 5], [2, 6], [3, 4, 7]] :: ·) ++ [])

theorem checked853 : fastSearch 7 11 [1, 0, 5, 2, 6, 3, 4, 7] = out853 :=
  (fastSearch_step 7 10 [1, 0, 5, 2, 6, 3, 4, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 5, 2, 6, 3, 4, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next853).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 5], [2, 6], [3], [4], [7]] :: ·)) checked849)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 5], [2], [6], [3, 4], [7]] :: ·)) checked850)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [5], [2, 6], [3, 4], [7]] :: ·)) checked851)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 5], [2, 6], [3, 4, 7]] :: ·)) checked852)
      (rfl : ([] : List Schedule) = [])))))))

def out855 : List Schedule := [] ++ (out826.map ([[1], [0, 2, 5], [3], [6], [4], [7]] :: ·) ++
  out836.map ([[1], [0, 2], [5], [3, 6], [4], [7]] :: ·) ++
  out853.map ([[1], [0], [2, 5], [3, 6], [4], [7]] :: ·) ++
  out854.map ([[1], [0, 2, 5], [3], [6], [4, 7]] :: ·) ++ [])

theorem checked855 : fastSearch 7 12 [1, 0, 2, 5, 3, 6, 4, 7] = out855 :=
  (fastSearch_step 7 11 [1, 0, 2, 5, 3, 6, 4, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 2, 5, 3, 6, 4, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 11 (afterEvent e)).map (e :: ·)) next855).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2, 5], [3], [6], [4], [7]] :: ·)) checked826)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2], [5], [3, 6], [4], [7]] :: ·)) checked836)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [2, 5], [3, 6], [4], [7]] :: ·)) checked853)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2, 5], [3], [6], [4, 7]] :: ·)) checked854)
      (rfl : ([] : List Schedule) = [])))))))

def out863 : List Schedule := [] ++ (out742.map ([[1], [0, 2, 3], [5], [4], [6], [7]] :: ·) ++
  out783.map ([[1], [0, 2], [3, 5], [4], [6], [7]] :: ·) ++
  out804.map ([[1], [0], [2, 3, 5], [4], [6], [7]] :: ·) ++
  out821.map ([[1], [0, 2], [3], [5], [4, 6], [7]] :: ·) ++
  out825.map ([[1], [0], [2, 3], [5], [4, 6], [7]] :: ·) ++
  out855.map ([[1], [0], [2], [3, 5], [4, 6], [7]] :: ·) ++
  out856.map ([[1], [0, 2, 3], [5], [4], [6, 7]] :: ·) ++
  out857.map ([[1], [0], [2, 3, 5], [4], [6, 7]] :: ·) ++
  out858.map ([[1], [0, 2, 3, 5], [4], [6, 7]] :: ·) ++
  out859.map ([[1], [0, 2, 3], [5], [4, 6, 7]] :: ·) ++
  out860.map ([[1], [0, 2], [3, 5], [4, 6, 7]] :: ·) ++
  out861.map ([[1], [0], [2, 3, 5], [4, 6, 7]] :: ·) ++
  out862.map ([[1], [0, 2, 3, 5], [4, 6, 7]] :: ·) ++ [])

theorem checked863 : fastSearch 7 13 [1, 0, 2, 3, 5, 4, 6, 7] = out863 :=
  (fastSearch_step 7 12 [1, 0, 2, 3, 5, 4, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 2, 3, 5, 4, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 12 (afterEvent e)).map (e :: ·)) next863).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2, 3], [5], [4], [6], [7]] :: ·)) checked742)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2], [3, 5], [4], [6], [7]] :: ·)) checked783)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [2, 3, 5], [4], [6], [7]] :: ·)) checked804)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2], [3], [5], [4, 6], [7]] :: ·)) checked821)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [2, 3], [5], [4, 6], [7]] :: ·)) checked825)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [2], [3, 5], [4, 6], [7]] :: ·)) checked855)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2, 3], [5], [4], [6, 7]] :: ·)) checked856)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [2, 3, 5], [4], [6, 7]] :: ·)) checked857)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2, 3, 5], [4], [6, 7]] :: ·)) checked858)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2, 3], [5], [4, 6, 7]] :: ·)) checked859)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2], [3, 5], [4, 6, 7]] :: ·)) checked860)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [2, 3, 5], [4, 6, 7]] :: ·)) checked861)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2, 3, 5], [4, 6, 7]] :: ·)) checked862)
      (rfl : ([] : List Schedule) = []))))))))))))))))

def out878 : List Schedule := [] ++ (out866.map ([[2, 3, 5], [0], [4], [1], [6], [7]] :: ·) ++
  out867.map ([[2, 3], [5], [0, 4], [1], [6], [7]] :: ·) ++
  out868.map ([[2], [3, 5], [0, 4], [1], [6], [7]] :: ·) ++
  out869.map ([[2, 3], [5], [0], [4], [1, 6], [7]] :: ·) ++
  out870.map ([[2], [3, 5], [0], [4], [1, 6], [7]] :: ·) ++
  out871.map ([[2], [3], [5], [0, 4], [1, 6], [7]] :: ·) ++
  out872.map ([[2, 3, 5], [0, 4], [1, 6], [7]] :: ·) ++
  out873.map ([[2, 3, 5], [0], [4], [1], [6, 7]] :: ·) ++
  out874.map ([[2, 3, 5], [0], [4], [1, 6, 7]] :: ·) ++
  out875.map ([[2, 3], [5], [0, 4], [1, 6, 7]] :: ·) ++
  out876.map ([[2], [3, 5], [0, 4], [1, 6, 7]] :: ·) ++
  out877.map ([[2, 3, 5], [0, 4], [1, 6, 7]] :: ·) ++ [])

theorem checked878 : fastSearch 7 10 [2, 3, 5, 0, 4, 1, 6, 7] = out878 :=
  (fastSearch_step 7 9 [2, 3, 5, 0, 4, 1, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [2, 3, 5, 0, 4, 1, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 9 (afterEvent e)).map (e :: ·)) next878).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[2, 3, 5], [0], [4], [1], [6], [7]] :: ·)) checked866)
      (congrArg₂ List.append (congrArg (List.map ([[2, 3], [5], [0, 4], [1], [6], [7]] :: ·)) checked867)
      (congrArg₂ List.append (congrArg (List.map ([[2], [3, 5], [0, 4], [1], [6], [7]] :: ·)) checked868)
      (congrArg₂ List.append (congrArg (List.map ([[2, 3], [5], [0], [4], [1, 6], [7]] :: ·)) checked869)
      (congrArg₂ List.append (congrArg (List.map ([[2], [3, 5], [0], [4], [1, 6], [7]] :: ·)) checked870)
      (congrArg₂ List.append (congrArg (List.map ([[2], [3], [5], [0, 4], [1, 6], [7]] :: ·)) checked871)
      (congrArg₂ List.append (congrArg (List.map ([[2, 3, 5], [0, 4], [1, 6], [7]] :: ·)) checked872)
      (congrArg₂ List.append (congrArg (List.map ([[2, 3, 5], [0], [4], [1], [6, 7]] :: ·)) checked873)
      (congrArg₂ List.append (congrArg (List.map ([[2, 3, 5], [0], [4], [1, 6, 7]] :: ·)) checked874)
      (congrArg₂ List.append (congrArg (List.map ([[2, 3], [5], [0, 4], [1, 6, 7]] :: ·)) checked875)
      (congrArg₂ List.append (congrArg (List.map ([[2], [3, 5], [0, 4], [1, 6, 7]] :: ·)) checked876)
      (congrArg₂ List.append (congrArg (List.map ([[2, 3, 5], [0, 4], [1, 6, 7]] :: ·)) checked877)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out890 : List Schedule := [] ++ (out880.map ([[2, 3, 5], [0], [1], [6], [4], [7]] :: ·) ++
  out881.map ([[2, 3], [5], [0, 1], [6], [4], [7]] :: ·) ++
  out882.map ([[2], [3, 5], [0, 1], [6], [4], [7]] :: ·) ++
  out883.map ([[2, 3], [5], [0], [1, 6], [4], [7]] :: ·) ++
  out884.map ([[2], [3, 5], [0], [1, 6], [4], [7]] :: ·) ++
  out885.map ([[2], [3], [5], [0, 1, 6], [4], [7]] :: ·) ++
  out886.map ([[2, 3, 5], [0, 1, 6], [4], [7]] :: ·) ++
  out887.map ([[2, 3, 5], [0], [1], [6], [4, 7]] :: ·) ++
  out888.map ([[2], [3], [5], [0, 1, 6], [4, 7]] :: ·) ++
  out889.map ([[2, 3, 5], [0, 1, 6], [4, 7]] :: ·) ++ [])

theorem checked890 : fastSearch 7 10 [2, 3, 5, 0, 1, 6, 4, 7] = out890 :=
  (fastSearch_step 7 9 [2, 3, 5, 0, 1, 6, 4, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [2, 3, 5, 0, 1, 6, 4, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 9 (afterEvent e)).map (e :: ·)) next890).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[2, 3, 5], [0], [1], [6], [4], [7]] :: ·)) checked880)
      (congrArg₂ List.append (congrArg (List.map ([[2, 3], [5], [0, 1], [6], [4], [7]] :: ·)) checked881)
      (congrArg₂ List.append (congrArg (List.map ([[2], [3, 5], [0, 1], [6], [4], [7]] :: ·)) checked882)
      (congrArg₂ List.append (congrArg (List.map ([[2, 3], [5], [0], [1, 6], [4], [7]] :: ·)) checked883)
      (congrArg₂ List.append (congrArg (List.map ([[2], [3, 5], [0], [1, 6], [4], [7]] :: ·)) checked884)
      (congrArg₂ List.append (congrArg (List.map ([[2], [3], [5], [0, 1, 6], [4], [7]] :: ·)) checked885)
      (congrArg₂ List.append (congrArg (List.map ([[2, 3, 5], [0, 1, 6], [4], [7]] :: ·)) checked886)
      (congrArg₂ List.append (congrArg (List.map ([[2, 3, 5], [0], [1], [6], [4, 7]] :: ·)) checked887)
      (congrArg₂ List.append (congrArg (List.map ([[2], [3], [5], [0, 1, 6], [4, 7]] :: ·)) checked888)
      (congrArg₂ List.append (congrArg (List.map ([[2, 3, 5], [0, 1, 6], [4, 7]] :: ·)) checked889)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out898 : List Schedule := [] ++ (out864.map ([[2, 3], [0, 5], [1], [4], [6], [7]] :: ·) ++
  out865.map ([[2, 3], [0], [5], [1, 4], [6], [7]] :: ·) ++
  out878.map ([[2], [3], [0, 5], [1, 4], [6], [7]] :: ·) ++
  out879.map ([[2, 3], [0], [5], [1], [4, 6], [7]] :: ·) ++
  out890.map ([[2], [3], [0, 5], [1], [4, 6], [7]] :: ·) ++
  out891.map ([[2], [3], [0], [5], [1, 4, 6], [7]] :: ·) ++
  out892.map ([[2, 3], [0, 5], [1, 4, 6], [7]] :: ·) ++
  out893.map ([[2, 3], [0, 5], [1, 4], [6, 7]] :: ·) ++
  out894.map ([[2, 3], [0, 5], [1], [4, 6, 7]] :: ·) ++
  out895.map ([[2, 3], [0], [5], [1, 4, 6, 7]] :: ·) ++
  out896.map ([[2], [3], [0, 5], [1, 4, 6, 7]] :: ·) ++
  out897.map ([[2, 3], [0, 5], [1, 4, 6, 7]] :: ·) ++ [])

theorem checked898 : fastSearch 7 11 [2, 3, 0, 5, 1, 4, 6, 7] = out898 :=
  (fastSearch_step 7 10 [2, 3, 0, 5, 1, 4, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [2, 3, 0, 5, 1, 4, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next898).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[2, 3], [0, 5], [1], [4], [6], [7]] :: ·)) checked864)
      (congrArg₂ List.append (congrArg (List.map ([[2, 3], [0], [5], [1, 4], [6], [7]] :: ·)) checked865)
      (congrArg₂ List.append (congrArg (List.map ([[2], [3], [0, 5], [1, 4], [6], [7]] :: ·)) checked878)
      (congrArg₂ List.append (congrArg (List.map ([[2, 3], [0], [5], [1], [4, 6], [7]] :: ·)) checked879)
      (congrArg₂ List.append (congrArg (List.map ([[2], [3], [0, 5], [1], [4, 6], [7]] :: ·)) checked890)
      (congrArg₂ List.append (congrArg (List.map ([[2], [3], [0], [5], [1, 4, 6], [7]] :: ·)) checked891)
      (congrArg₂ List.append (congrArg (List.map ([[2, 3], [0, 5], [1, 4, 6], [7]] :: ·)) checked892)
      (congrArg₂ List.append (congrArg (List.map ([[2, 3], [0, 5], [1, 4], [6, 7]] :: ·)) checked893)
      (congrArg₂ List.append (congrArg (List.map ([[2, 3], [0, 5], [1], [4, 6, 7]] :: ·)) checked894)
      (congrArg₂ List.append (congrArg (List.map ([[2, 3], [0], [5], [1, 4, 6, 7]] :: ·)) checked895)
      (congrArg₂ List.append (congrArg (List.map ([[2], [3], [0, 5], [1, 4, 6, 7]] :: ·)) checked896)
      (congrArg₂ List.append (congrArg (List.map ([[2, 3], [0, 5], [1, 4, 6, 7]] :: ·)) checked897)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out907 : List Schedule := [] ++ (out899.map ([[2, 3], [0, 1], [5], [6], [4], [7]] :: ·) ++
  out879.map ([[2, 3], [0], [1, 5], [6], [4], [7]] :: ·) ++
  out9.map ([[2], [3], [0, 1, 5], [6], [4], [7]] :: ·) ++
  out900.map ([[2, 3], [0], [1], [5, 6], [4], [7]] :: ·) ++
  out901.map ([[2], [3], [0, 1], [5, 6], [4], [7]] :: ·) ++
  out902.map ([[2], [3], [0], [1, 5, 6], [4], [7]] :: ·) ++
  out903.map ([[2], [3], [0, 1, 5], [6], [4, 7]] :: ·) ++
  out813.map ([[2, 3], [0, 1], [5, 6], [4, 7]] :: ·) ++
  out904.map ([[2], [3], [0], [1, 5, 6], [4, 7]] :: ·) ++
  out905.map ([[2], [3], [0, 1, 5, 6], [4, 7]] :: ·) ++
  out906.map ([[2, 3], [0, 1, 5, 6], [4, 7]] :: ·) ++ [])

theorem checked907 : fastSearch 7 11 [2, 3, 0, 1, 5, 6, 4, 7] = out907 :=
  (fastSearch_step 7 10 [2, 3, 0, 1, 5, 6, 4, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [2, 3, 0, 1, 5, 6, 4, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next907).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[2, 3], [0, 1], [5], [6], [4], [7]] :: ·)) checked899)
      (congrArg₂ List.append (congrArg (List.map ([[2, 3], [0], [1, 5], [6], [4], [7]] :: ·)) checked879)
      (congrArg₂ List.append (congrArg (List.map ([[2], [3], [0, 1, 5], [6], [4], [7]] :: ·)) checked9)
      (congrArg₂ List.append (congrArg (List.map ([[2, 3], [0], [1], [5, 6], [4], [7]] :: ·)) checked900)
      (congrArg₂ List.append (congrArg (List.map ([[2], [3], [0, 1], [5, 6], [4], [7]] :: ·)) checked901)
      (congrArg₂ List.append (congrArg (List.map ([[2], [3], [0], [1, 5, 6], [4], [7]] :: ·)) checked902)
      (congrArg₂ List.append (congrArg (List.map ([[2], [3], [0, 1, 5], [6], [4, 7]] :: ·)) checked903)
      (congrArg₂ List.append (congrArg (List.map ([[2, 3], [0, 1], [5, 6], [4, 7]] :: ·)) checked813)
      (congrArg₂ List.append (congrArg (List.map ([[2], [3], [0], [1, 5, 6], [4, 7]] :: ·)) checked904)
      (congrArg₂ List.append (congrArg (List.map ([[2], [3], [0, 1, 5, 6], [4, 7]] :: ·)) checked905)
      (congrArg₂ List.append (congrArg (List.map ([[2, 3], [0, 1, 5, 6], [4, 7]] :: ·)) checked906)
      (rfl : ([] : List Schedule) = []))))))))))))))

def out920 : List Schedule := [] ++ (out883.map ([[2, 3], [0, 5], [6], [1], [4], [7]] :: ·) ++
  out909.map ([[2, 3], [0], [5, 6], [1], [4], [7]] :: ·) ++
  out910.map ([[2], [3], [0, 5, 6], [1], [4], [7]] :: ·) ++
  out911.map ([[2, 3], [0], [5], [6], [1, 4], [7]] :: ·) ++
  out912.map ([[2], [3], [0, 5], [6], [1, 4], [7]] :: ·) ++
  out913.map ([[2], [3], [0], [5, 6], [1, 4], [7]] :: ·) ++
  out914.map ([[2, 3], [0, 5, 6], [1, 4], [7]] :: ·) ++
  out915.map ([[2], [3], [0, 5, 6], [1], [4, 7]] :: ·) ++
  out916.map ([[2, 3], [0, 5], [6], [1, 4, 7]] :: ·) ++
  out917.map ([[2, 3], [0], [5, 6], [1, 4, 7]] :: ·) ++
  out918.map ([[2], [3], [0, 5, 6], [1, 4, 7]] :: ·) ++
  out919.map ([[2, 3], [0, 5, 6], [1, 4, 7]] :: ·) ++ [])

theorem checked920 : fastSearch 7 10 [2, 3, 0, 5, 6, 1, 4, 7] = out920 :=
  (fastSearch_step 7 9 [2, 3, 0, 5, 6, 1, 4, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [2, 3, 0, 5, 6, 1, 4, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 9 (afterEvent e)).map (e :: ·)) next920).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[2, 3], [0, 5], [6], [1], [4], [7]] :: ·)) checked883)
      (congrArg₂ List.append (congrArg (List.map ([[2, 3], [0], [5, 6], [1], [4], [7]] :: ·)) checked909)
      (congrArg₂ List.append (congrArg (List.map ([[2], [3], [0, 5, 6], [1], [4], [7]] :: ·)) checked910)
      (congrArg₂ List.append (congrArg (List.map ([[2, 3], [0], [5], [6], [1, 4], [7]] :: ·)) checked911)
      (congrArg₂ List.append (congrArg (List.map ([[2], [3], [0, 5], [6], [1, 4], [7]] :: ·)) checked912)
      (congrArg₂ List.append (congrArg (List.map ([[2], [3], [0], [5, 6], [1, 4], [7]] :: ·)) checked913)
      (congrArg₂ List.append (congrArg (List.map ([[2, 3], [0, 5, 6], [1, 4], [7]] :: ·)) checked914)
      (congrArg₂ List.append (congrArg (List.map ([[2], [3], [0, 5, 6], [1], [4, 7]] :: ·)) checked915)
      (congrArg₂ List.append (congrArg (List.map ([[2, 3], [0, 5], [6], [1, 4, 7]] :: ·)) checked916)
      (congrArg₂ List.append (congrArg (List.map ([[2, 3], [0], [5, 6], [1, 4, 7]] :: ·)) checked917)
      (congrArg₂ List.append (congrArg (List.map ([[2], [3], [0, 5, 6], [1, 4, 7]] :: ·)) checked918)
      (congrArg₂ List.append (congrArg (List.map ([[2, 3], [0, 5, 6], [1, 4, 7]] :: ·)) checked919)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out923 : List Schedule := [] ++ (out908.map ([[2], [0, 3, 5], [1], [6], [4], [7]] :: ·) ++
  out920.map ([[2], [0, 3], [5], [1, 6], [4], [7]] :: ·) ++
  out921.map ([[2], [0], [3, 5], [1, 6], [4], [7]] :: ·) ++
  out922.map ([[2], [0, 3, 5], [1], [6], [4, 7]] :: ·) ++ [])

theorem checked923 : fastSearch 7 11 [2, 0, 3, 5, 1, 6, 4, 7] = out923 :=
  (fastSearch_step 7 10 [2, 0, 3, 5, 1, 6, 4, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [2, 0, 3, 5, 1, 6, 4, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next923).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 3, 5], [1], [6], [4], [7]] :: ·)) checked908)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 3], [5], [1, 6], [4], [7]] :: ·)) checked920)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [3, 5], [1, 6], [4], [7]] :: ·)) checked921)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 3, 5], [1], [6], [4, 7]] :: ·)) checked922)
      (rfl : ([] : List Schedule) = [])))))))

def out925 : List Schedule := [] ++ (out898.map ([[2], [0, 3], [1, 5], [4], [6], [7]] :: ·) ++
  out907.map ([[2], [0, 3], [1], [5], [4, 6], [7]] :: ·) ++
  out923.map ([[2], [0], [3], [1, 5], [4, 6], [7]] :: ·) ++
  out924.map ([[2], [0, 3], [1, 5], [4, 6, 7]] :: ·) ++ [])

theorem checked925 : fastSearch 7 12 [2, 0, 3, 1, 5, 4, 6, 7] = out925 :=
  (fastSearch_step 7 11 [2, 0, 3, 1, 5, 4, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [2, 0, 3, 1, 5, 4, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 11 (afterEvent e)).map (e :: ·)) next925).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 3], [1, 5], [4], [6], [7]] :: ·)) checked898)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 3], [1], [5], [4, 6], [7]] :: ·)) checked907)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [3], [1, 5], [4, 6], [7]] :: ·)) checked923)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 3], [1, 5], [4, 6, 7]] :: ·)) checked924)
      (rfl : ([] : List Schedule) = [])))))))

def out930 : List Schedule := [] ++ (out927.map ([[2], [0, 5], [1, 4], [3], [6], [7]] :: ·) ++
  out928.map ([[2], [0, 5], [1], [4], [3, 6], [7]] :: ·) ++
  out562.map ([[2], [0], [5], [1, 4], [3, 6], [7]] :: ·) ++
  out929.map ([[2], [0, 5], [1, 4], [3, 6, 7]] :: ·) ++ [])

theorem checked930 : fastSearch 7 11 [2, 0, 5, 1, 4, 3, 6, 7] = out930 :=
  (fastSearch_step 7 10 [2, 0, 5, 1, 4, 3, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [2, 0, 5, 1, 4, 3, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next930).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 5], [1, 4], [3], [6], [7]] :: ·)) checked927)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 5], [1], [4], [3, 6], [7]] :: ·)) checked928)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [5], [1, 4], [3, 6], [7]] :: ·)) checked562)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 5], [1, 4], [3, 6, 7]] :: ·)) checked929)
      (rfl : ([] : List Schedule) = [])))))))

def out944 : List Schedule := [] ++ (out932.map ([[2, 5], [0, 1], [6], [3], [4], [7]] :: ·) ++
  out933.map ([[2, 5], [0], [1, 6], [3], [4], [7]] :: ·) ++
  out934.map ([[2], [5], [0, 1, 6], [3], [4], [7]] :: ·) ++
  out935.map ([[2, 5], [0], [1], [6], [3, 4], [7]] :: ·) ++
  out936.map ([[2], [5], [0, 1], [6], [3, 4], [7]] :: ·) ++
  out937.map ([[2], [5], [0], [1, 6], [3, 4], [7]] :: ·) ++
  out938.map ([[2, 5], [0, 1, 6], [3, 4], [7]] :: ·) ++
  out939.map ([[2], [5], [0, 1, 6], [3], [4, 7]] :: ·) ++
  out940.map ([[2, 5], [0, 1], [6], [3, 4, 7]] :: ·) ++
  out941.map ([[2, 5], [0], [1, 6], [3, 4, 7]] :: ·) ++
  out942.map ([[2], [5], [0, 1, 6], [3, 4, 7]] :: ·) ++
  out943.map ([[2, 5], [0, 1, 6], [3, 4, 7]] :: ·) ++ [])

theorem checked944 : fastSearch 7 10 [2, 5, 0, 1, 6, 3, 4, 7] = out944 :=
  (fastSearch_step 7 9 [2, 5, 0, 1, 6, 3, 4, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [2, 5, 0, 1, 6, 3, 4, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 9 (afterEvent e)).map (e :: ·)) next944).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[2, 5], [0, 1], [6], [3], [4], [7]] :: ·)) checked932)
      (congrArg₂ List.append (congrArg (List.map ([[2, 5], [0], [1, 6], [3], [4], [7]] :: ·)) checked933)
      (congrArg₂ List.append (congrArg (List.map ([[2], [5], [0, 1, 6], [3], [4], [7]] :: ·)) checked934)
      (congrArg₂ List.append (congrArg (List.map ([[2, 5], [0], [1], [6], [3, 4], [7]] :: ·)) checked935)
      (congrArg₂ List.append (congrArg (List.map ([[2], [5], [0, 1], [6], [3, 4], [7]] :: ·)) checked936)
      (congrArg₂ List.append (congrArg (List.map ([[2], [5], [0], [1, 6], [3, 4], [7]] :: ·)) checked937)
      (congrArg₂ List.append (congrArg (List.map ([[2, 5], [0, 1, 6], [3, 4], [7]] :: ·)) checked938)
      (congrArg₂ List.append (congrArg (List.map ([[2], [5], [0, 1, 6], [3], [4, 7]] :: ·)) checked939)
      (congrArg₂ List.append (congrArg (List.map ([[2, 5], [0, 1], [6], [3, 4, 7]] :: ·)) checked940)
      (congrArg₂ List.append (congrArg (List.map ([[2, 5], [0], [1, 6], [3, 4, 7]] :: ·)) checked941)
      (congrArg₂ List.append (congrArg (List.map ([[2], [5], [0, 1, 6], [3, 4, 7]] :: ·)) checked942)
      (congrArg₂ List.append (congrArg (List.map ([[2, 5], [0, 1, 6], [3, 4, 7]] :: ·)) checked943)
      (rfl : ([] : List Schedule) = [])))))))))))))))

end MarkedDeterminantCoverage7
