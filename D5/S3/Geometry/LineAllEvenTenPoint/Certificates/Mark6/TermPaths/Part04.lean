/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/TermPaths/Part04
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/TermPaths/Part04.checked729
   digest: Combine exact sweep branches for mark 6. -/
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark6.TermPaths.Part03

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage6

set_option maxRecDepth 200000
set_option maxHeartbeats 0

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

def out729 : List Schedule := [] ++ (out11.map ([[0, 1, 2], [3], [4], [7], [6], [5]] :: ·) ++
  out79.map ([[0, 1], [2, 3], [4], [7], [6], [5]] :: ·) ++
  out104.map ([[0], [1, 2, 3], [4], [7], [6], [5]] :: ·) ++
  out161.map ([[0, 1], [2], [3, 4], [7], [6], [5]] :: ·) ++
  out288.map ([[0], [1, 2], [3, 4], [7], [6], [5]] :: ·) ++
  out313.map ([[0], [1], [2, 3, 4], [7], [6], [5]] :: ·) ++
  out721.map ([[0, 1, 2, 3, 4], [7], [6], [5]] :: ·) ++
  out722.map ([[0, 1], [2], [3], [4, 7], [6], [5]] :: ·) ++
  out723.map ([[0], [1, 2], [3], [4, 7], [6], [5]] :: ·) ++
  out724.map ([[0], [1], [2, 3], [4, 7], [6], [5]] :: ·) ++
  out725.map ([[0], [1], [2], [3, 4, 7], [6], [5]] :: ·) ++
  out726.map ([[0, 1, 2], [3, 4, 7], [6], [5]] :: ·) ++
  out727.map ([[0], [1, 2, 3, 4, 7], [6], [5]] :: ·) ++
  out728.map ([[0, 1, 2, 3, 4, 7], [6], [5]] :: ·) ++ [])

theorem checked729 : fastSearch 6 13 [0, 1, 2, 3, 4, 7, 6, 5] = out729 :=
  (fastSearch_step 6 12 [0, 1, 2, 3, 4, 7, 6, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 2, 3, 4, 7, 6, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 12 (afterEvent e)).map (e :: ·)) next729).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [3], [4], [7], [6], [5]] :: ·)) checked11)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2, 3], [4], [7], [6], [5]] :: ·)) checked79)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 3], [4], [7], [6], [5]] :: ·)) checked104)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2], [3, 4], [7], [6], [5]] :: ·)) checked161)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2], [3, 4], [7], [6], [5]] :: ·)) checked288)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 3, 4], [7], [6], [5]] :: ·)) checked313)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3, 4], [7], [6], [5]] :: ·)) checked721)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2], [3], [4, 7], [6], [5]] :: ·)) checked722)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2], [3], [4, 7], [6], [5]] :: ·)) checked723)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 3], [4, 7], [6], [5]] :: ·)) checked724)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2], [3, 4, 7], [6], [5]] :: ·)) checked725)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [3, 4, 7], [6], [5]] :: ·)) checked726)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 3, 4, 7], [6], [5]] :: ·)) checked727)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3, 4, 7], [6], [5]] :: ·)) checked728)
      (rfl : ([] : List Schedule) = [])))))))))))))))))

def out755 : List Schedule := [] ++ (out16.map ([[0, 1, 2], [3], [4], [5], [6], [7]] :: ·) ++
  out84.map ([[0, 1], [2, 3], [4], [5], [6], [7]] :: ·) ++
  out109.map ([[0], [1, 2, 3], [4], [5], [6], [7]] :: ·) ++
  out166.map ([[0, 1], [2], [3, 4], [5], [6], [7]] :: ·) ++
  out293.map ([[0], [1, 2], [3, 4], [5], [6], [7]] :: ·) ++
  out318.map ([[0], [1], [2, 3, 4], [5], [6], [7]] :: ·) ++
  out319.map ([[0, 1, 2, 3, 4], [5], [6], [7]] :: ·) ++
  out366.map ([[0, 1], [2], [3], [4, 5], [6], [7]] :: ·) ++
  out416.map ([[0], [1, 2], [3], [4, 5], [6], [7]] :: ·) ++
  out478.map ([[0], [1], [2, 3], [4, 5], [6], [7]] :: ·) ++
  out494.map ([[0], [1], [2], [3, 4, 5], [6], [7]] :: ·) ++
  out495.map ([[0, 1, 2], [3, 4, 5], [6], [7]] :: ·) ++
  out496.map ([[0], [1, 2, 3, 4, 5], [6], [7]] :: ·) ++
  out497.map ([[0, 1, 2, 3, 4, 5], [6], [7]] :: ·) ++
  out498.map ([[0, 1, 2], [3], [4], [5, 6], [7]] :: ·) ++
  out499.map ([[0], [1, 2, 3], [4], [5, 6], [7]] :: ·) ++
  out500.map ([[0, 1, 2, 3], [4], [5, 6], [7]] :: ·) ++
  out501.map ([[0], [1], [2, 3, 4], [5, 6], [7]] :: ·) ++
  out502.map ([[0], [1, 2, 3, 4], [5, 6], [7]] :: ·) ++
  out503.map ([[0, 1, 2, 3, 4], [5, 6], [7]] :: ·) ++
  out504.map ([[0, 1, 2], [3], [4, 5, 6], [7]] :: ·) ++
  out505.map ([[0, 1], [2, 3], [4, 5, 6], [7]] :: ·) ++
  out506.map ([[0], [1, 2, 3], [4, 5, 6], [7]] :: ·) ++
  out507.map ([[0, 1, 2, 3], [4, 5, 6], [7]] :: ·) ++
  out508.map ([[0, 1], [2], [3, 4, 5, 6], [7]] :: ·) ++
  out509.map ([[0], [1, 2], [3, 4, 5, 6], [7]] :: ·) ++
  out510.map ([[0, 1, 2], [3, 4, 5, 6], [7]] :: ·) ++
  out511.map ([[0], [1], [2, 3, 4, 5, 6], [7]] :: ·) ++
  out512.map ([[0, 1], [2, 3, 4, 5, 6], [7]] :: ·) ++
  out513.map ([[0], [1, 2, 3, 4, 5, 6], [7]] :: ·) ++
  out514.map ([[0, 1, 2, 3, 4, 5, 6], [7]] :: ·) ++
  out542.map ([[0, 1, 2], [3], [4], [5], [6, 7]] :: ·) ++
  out578.map ([[0], [1, 2, 3], [4], [5], [6, 7]] :: ·) ++
  out579.map ([[0, 1, 2, 3], [4], [5], [6, 7]] :: ·) ++
  out626.map ([[0], [1], [2, 3, 4], [5], [6, 7]] :: ·) ++
  out627.map ([[0], [1, 2, 3, 4], [5], [6, 7]] :: ·) ++
  out628.map ([[0, 1, 2, 3, 4], [5], [6, 7]] :: ·) ++
  out679.map ([[0, 1], [2, 3], [4, 5], [6, 7]] :: ·) ++
  out680.map ([[0, 1, 2, 3], [4, 5], [6, 7]] :: ·) ++
  out715.map ([[0], [1], [2], [3, 4, 5], [6, 7]] :: ·) ++
  out716.map ([[0, 1, 2], [3, 4, 5], [6, 7]] :: ·) ++
  out717.map ([[0], [1], [2, 3, 4, 5], [6, 7]] :: ·) ++
  out718.map ([[0, 1], [2, 3, 4, 5], [6, 7]] :: ·) ++
  out719.map ([[0], [1, 2, 3, 4, 5], [6, 7]] :: ·) ++
  out720.map ([[0, 1, 2, 3, 4, 5], [6, 7]] :: ·) ++
  out729.map ([[0], [1], [2], [3], [4], [5, 6, 7]] :: ·) ++
  out730.map ([[0, 1, 2], [3], [4], [5, 6, 7]] :: ·) ++
  out731.map ([[0, 1], [2, 3], [4], [5, 6, 7]] :: ·) ++
  out732.map ([[0], [1, 2, 3], [4], [5, 6, 7]] :: ·) ++
  out733.map ([[0, 1, 2, 3], [4], [5, 6, 7]] :: ·) ++
  out734.map ([[0, 1], [2], [3, 4], [5, 6, 7]] :: ·) ++
  out735.map ([[0], [1, 2], [3, 4], [5, 6, 7]] :: ·) ++
  out736.map ([[0, 1, 2], [3, 4], [5, 6, 7]] :: ·) ++
  out737.map ([[0], [1], [2, 3, 4], [5, 6, 7]] :: ·) ++
  out738.map ([[0, 1], [2, 3, 4], [5, 6, 7]] :: ·) ++
  out739.map ([[0], [1, 2, 3, 4], [5, 6, 7]] :: ·) ++
  out740.map ([[0, 1, 2, 3, 4], [5, 6, 7]] :: ·) ++
  out741.map ([[0, 1], [2], [3], [4, 5, 6, 7]] :: ·) ++
  out742.map ([[0], [1, 2], [3], [4, 5, 6, 7]] :: ·) ++
  out743.map ([[0, 1, 2], [3], [4, 5, 6, 7]] :: ·) ++
  out744.map ([[0], [1], [2, 3], [4, 5, 6, 7]] :: ·) ++
  out745.map ([[0, 1], [2, 3], [4, 5, 6, 7]] :: ·) ++
  out746.map ([[0], [1, 2, 3], [4, 5, 6, 7]] :: ·) ++
  out747.map ([[0, 1, 2, 3], [4, 5, 6, 7]] :: ·) ++
  out748.map ([[0], [1], [2], [3, 4, 5, 6, 7]] :: ·) ++
  out749.map ([[0, 1], [2], [3, 4, 5, 6, 7]] :: ·) ++
  out750.map ([[0], [1, 2], [3, 4, 5, 6, 7]] :: ·) ++
  out751.map ([[0, 1, 2], [3, 4, 5, 6, 7]] :: ·) ++
  out752.map ([[0], [1], [2, 3, 4, 5, 6, 7]] :: ·) ++
  out753.map ([[0, 1], [2, 3, 4, 5, 6, 7]] :: ·) ++
  out754.map ([[0], [1, 2, 3, 4, 5, 6, 7]] :: ·) ++ [])

theorem checked755 : fastSearch 6 14 (List.range 8) = out755 :=
  (fastSearch_step 6 13 (List.range 8)).trans (
    (congrArg (fun evs : List Event =>
      (if (List.range 8) = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 13 (afterEvent e)).map (e :: ·)) next755).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [3], [4], [5], [6], [7]] :: ·)) checked16)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2, 3], [4], [5], [6], [7]] :: ·)) checked84)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 3], [4], [5], [6], [7]] :: ·)) checked109)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2], [3, 4], [5], [6], [7]] :: ·)) checked166)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2], [3, 4], [5], [6], [7]] :: ·)) checked293)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 3, 4], [5], [6], [7]] :: ·)) checked318)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3, 4], [5], [6], [7]] :: ·)) checked319)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2], [3], [4, 5], [6], [7]] :: ·)) checked366)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2], [3], [4, 5], [6], [7]] :: ·)) checked416)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 3], [4, 5], [6], [7]] :: ·)) checked478)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2], [3, 4, 5], [6], [7]] :: ·)) checked494)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [3, 4, 5], [6], [7]] :: ·)) checked495)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 3, 4, 5], [6], [7]] :: ·)) checked496)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3, 4, 5], [6], [7]] :: ·)) checked497)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [3], [4], [5, 6], [7]] :: ·)) checked498)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 3], [4], [5, 6], [7]] :: ·)) checked499)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3], [4], [5, 6], [7]] :: ·)) checked500)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 3, 4], [5, 6], [7]] :: ·)) checked501)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 3, 4], [5, 6], [7]] :: ·)) checked502)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3, 4], [5, 6], [7]] :: ·)) checked503)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [3], [4, 5, 6], [7]] :: ·)) checked504)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2, 3], [4, 5, 6], [7]] :: ·)) checked505)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 3], [4, 5, 6], [7]] :: ·)) checked506)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3], [4, 5, 6], [7]] :: ·)) checked507)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2], [3, 4, 5, 6], [7]] :: ·)) checked508)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2], [3, 4, 5, 6], [7]] :: ·)) checked509)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [3, 4, 5, 6], [7]] :: ·)) checked510)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 3, 4, 5, 6], [7]] :: ·)) checked511)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2, 3, 4, 5, 6], [7]] :: ·)) checked512)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 3, 4, 5, 6], [7]] :: ·)) checked513)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3, 4, 5, 6], [7]] :: ·)) checked514)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [3], [4], [5], [6, 7]] :: ·)) checked542)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 3], [4], [5], [6, 7]] :: ·)) checked578)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3], [4], [5], [6, 7]] :: ·)) checked579)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 3, 4], [5], [6, 7]] :: ·)) checked626)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 3, 4], [5], [6, 7]] :: ·)) checked627)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3, 4], [5], [6, 7]] :: ·)) checked628)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2, 3], [4, 5], [6, 7]] :: ·)) checked679)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3], [4, 5], [6, 7]] :: ·)) checked680)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2], [3, 4, 5], [6, 7]] :: ·)) checked715)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [3, 4, 5], [6, 7]] :: ·)) checked716)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 3, 4, 5], [6, 7]] :: ·)) checked717)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2, 3, 4, 5], [6, 7]] :: ·)) checked718)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 3, 4, 5], [6, 7]] :: ·)) checked719)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3, 4, 5], [6, 7]] :: ·)) checked720)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2], [3], [4], [5, 6, 7]] :: ·)) checked729)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [3], [4], [5, 6, 7]] :: ·)) checked730)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2, 3], [4], [5, 6, 7]] :: ·)) checked731)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 3], [4], [5, 6, 7]] :: ·)) checked732)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3], [4], [5, 6, 7]] :: ·)) checked733)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2], [3, 4], [5, 6, 7]] :: ·)) checked734)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2], [3, 4], [5, 6, 7]] :: ·)) checked735)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [3, 4], [5, 6, 7]] :: ·)) checked736)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 3, 4], [5, 6, 7]] :: ·)) checked737)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2, 3, 4], [5, 6, 7]] :: ·)) checked738)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 3, 4], [5, 6, 7]] :: ·)) checked739)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3, 4], [5, 6, 7]] :: ·)) checked740)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2], [3], [4, 5, 6, 7]] :: ·)) checked741)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2], [3], [4, 5, 6, 7]] :: ·)) checked742)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [3], [4, 5, 6, 7]] :: ·)) checked743)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 3], [4, 5, 6, 7]] :: ·)) checked744)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2, 3], [4, 5, 6, 7]] :: ·)) checked745)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 3], [4, 5, 6, 7]] :: ·)) checked746)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3], [4, 5, 6, 7]] :: ·)) checked747)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2], [3, 4, 5, 6, 7]] :: ·)) checked748)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2], [3, 4, 5, 6, 7]] :: ·)) checked749)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2], [3, 4, 5, 6, 7]] :: ·)) checked750)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [3, 4, 5, 6, 7]] :: ·)) checked751)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 3, 4, 5, 6, 7]] :: ·)) checked752)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2, 3, 4, 5, 6, 7]] :: ·)) checked753)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 3, 4, 5, 6, 7]] :: ·)) checked754)
      (rfl : ([] : List Schedule) = []))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end MarkedDeterminantCoverage6
