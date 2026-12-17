/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/TermPaths/Part04
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/TermPaths/Part04.checked729
   digest: Combine exact sweep branches for mark 1. -/
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.TermPaths.Part03

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage1

set_option maxRecDepth 200000
set_option maxHeartbeats 0

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

def out729 : List Schedule := [] ++ (out722.map ([[1], [0, 3, 7], [2], [6], [4], [5]] :: ·) ++
  out723.map ([[1], [0, 3], [7], [2, 6], [4], [5]] :: ·) ++
  out724.map ([[1], [0], [3, 7], [2, 6], [4], [5]] :: ·) ++
  out725.map ([[1], [0, 3], [7], [2], [6], [4, 5]] :: ·) ++
  out726.map ([[1], [0], [3, 7], [2], [6], [4, 5]] :: ·) ++
  out727.map ([[1], [0], [3], [7], [2, 6], [4, 5]] :: ·) ++
  out728.map ([[1], [0, 3, 7], [2, 6], [4, 5]] :: ·) ++ [])

theorem checked729 : fastSearch 1 11 [1, 0, 3, 7, 2, 6, 4, 5] = out729 :=
  (fastSearch_step 1 10 [1, 0, 3, 7, 2, 6, 4, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 3, 7, 2, 6, 4, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 10 (afterEvent e)).map (e :: ·)) next729).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3, 7], [2], [6], [4], [5]] :: ·)) checked722)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3], [7], [2, 6], [4], [5]] :: ·)) checked723)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [3, 7], [2, 6], [4], [5]] :: ·)) checked724)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3], [7], [2], [6], [4, 5]] :: ·)) checked725)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [3, 7], [2], [6], [4, 5]] :: ·)) checked726)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [3], [7], [2, 6], [4, 5]] :: ·)) checked727)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3, 7], [2, 6], [4, 5]] :: ·)) checked728)
      (rfl : ([] : List Schedule) = []))))))))))

def out730 : List Schedule := [] ++ (out720.map ([[1], [0, 3], [2, 7], [4], [6], [5]] :: ·) ++
  out721.map ([[1], [0, 3], [2], [7], [4, 6], [5]] :: ·) ++
  out729.map ([[1], [0], [3], [2, 7], [4, 6], [5]] :: ·) ++ [])

theorem checked730 : fastSearch 1 12 [1, 0, 3, 2, 7, 4, 6, 5] = out730 :=
  (fastSearch_step 1 11 [1, 0, 3, 2, 7, 4, 6, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 3, 2, 7, 4, 6, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 11 (afterEvent e)).map (e :: ·)) next730).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3], [2, 7], [4], [6], [5]] :: ·)) checked720)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3], [2], [7], [4, 6], [5]] :: ·)) checked721)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [3], [2, 7], [4, 6], [5]] :: ·)) checked729)
      (rfl : ([] : List Schedule) = []))))))

def out732 : List Schedule := [] ++ (out705.map ([[1], [0, 2, 3], [4], [7], [6], [5]] :: ·) ++
  out710.map ([[1], [0, 2], [3, 4], [7], [6], [5]] :: ·) ++
  out26.map ([[1], [0], [2, 3, 4], [7], [6], [5]] :: ·) ++
  out715.map ([[1], [0, 2], [3], [4, 7], [6], [5]] :: ·) ++
  out730.map ([[1], [0], [2, 3], [4, 7], [6], [5]] :: ·) ++
  out698.map ([[1], [0], [2], [3, 4, 7], [6], [5]] :: ·) ++
  out731.map ([[1], [0, 2, 3, 4, 7], [6], [5]] :: ·) ++ [])

theorem checked732 : fastSearch 1 13 [1, 0, 2, 3, 4, 7, 6, 5] = out732 :=
  (fastSearch_step 1 12 [1, 0, 2, 3, 4, 7, 6, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 2, 3, 4, 7, 6, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 12 (afterEvent e)).map (e :: ·)) next732).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2, 3], [4], [7], [6], [5]] :: ·)) checked705)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2], [3, 4], [7], [6], [5]] :: ·)) checked710)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [2, 3, 4], [7], [6], [5]] :: ·)) checked26)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2], [3], [4, 7], [6], [5]] :: ·)) checked715)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [2, 3], [4, 7], [6], [5]] :: ·)) checked730)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [2], [3, 4, 7], [6], [5]] :: ·)) checked698)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2, 3, 4, 7], [6], [5]] :: ·)) checked731)
      (rfl : ([] : List Schedule) = []))))))))))

def out755 : List Schedule := [] ++ (out14.map ([[0, 1, 2], [3], [4], [5], [6], [7]] :: ·) ++
  out32.map ([[0], [1], [2, 3, 4], [5], [6], [7]] :: ·) ++
  out67.map ([[0, 1], [2, 3, 4], [5], [6], [7]] :: ·) ++
  out68.map ([[0, 1, 2, 3, 4], [5], [6], [7]] :: ·) ++
  out131.map ([[0], [1], [2, 3], [4, 5], [6], [7]] :: ·) ++
  out132.map ([[0, 1, 2, 3], [4, 5], [6], [7]] :: ·) ++
  out156.map ([[0], [1], [2], [3, 4, 5], [6], [7]] :: ·) ++
  out204.map ([[0, 1], [2], [3, 4, 5], [6], [7]] :: ·) ++
  out205.map ([[0], [1, 2], [3, 4, 5], [6], [7]] :: ·) ++
  out206.map ([[0, 1, 2], [3, 4, 5], [6], [7]] :: ·) ++
  out207.map ([[0, 1], [2, 3, 4, 5], [6], [7]] :: ·) ++
  out208.map ([[0], [1, 2, 3, 4, 5], [6], [7]] :: ·) ++
  out209.map ([[0, 1, 2, 3, 4, 5], [6], [7]] :: ·) ++
  out261.map ([[0], [1], [2, 3], [4], [5, 6], [7]] :: ·) ++
  out262.map ([[0, 1, 2, 3], [4], [5, 6], [7]] :: ·) ++
  out389.map ([[0], [1], [2], [3, 4], [5, 6], [7]] :: ·) ++
  out390.map ([[0, 1, 2], [3, 4], [5, 6], [7]] :: ·) ++
  out391.map ([[0], [1, 2, 3, 4], [5, 6], [7]] :: ·) ++
  out392.map ([[0, 1, 2, 3, 4], [5, 6], [7]] :: ·) ++
  out416.map ([[0], [1], [2], [3], [4, 5, 6], [7]] :: ·) ++
  out452.map ([[0, 1], [2], [3], [4, 5, 6], [7]] :: ·) ++
  out453.map ([[0], [1, 2], [3], [4, 5, 6], [7]] :: ·) ++
  out454.map ([[0, 1, 2], [3], [4, 5, 6], [7]] :: ·) ++
  out455.map ([[0], [1, 2, 3], [4, 5, 6], [7]] :: ·) ++
  out456.map ([[0, 1, 2, 3], [4, 5, 6], [7]] :: ·) ++
  out457.map ([[0, 1], [2], [3, 4, 5, 6], [7]] :: ·) ++
  out458.map ([[0], [1, 2], [3, 4, 5, 6], [7]] :: ·) ++
  out459.map ([[0, 1, 2], [3, 4, 5, 6], [7]] :: ·) ++
  out460.map ([[0], [1], [2, 3, 4, 5, 6], [7]] :: ·) ++
  out461.map ([[0, 1], [2, 3, 4, 5, 6], [7]] :: ·) ++
  out462.map ([[0], [1, 2, 3, 4, 5, 6], [7]] :: ·) ++
  out463.map ([[0, 1, 2, 3, 4, 5, 6], [7]] :: ·) ++
  out509.map ([[0], [1], [2, 3], [4], [5], [6, 7]] :: ·) ++
  out510.map ([[0, 1, 2, 3], [4], [5], [6, 7]] :: ·) ++
  out563.map ([[0], [1], [2], [3, 4], [5], [6, 7]] :: ·) ++
  out564.map ([[0, 1, 2], [3, 4], [5], [6, 7]] :: ·) ++
  out565.map ([[0], [1, 2, 3, 4], [5], [6, 7]] :: ·) ++
  out566.map ([[0, 1, 2, 3, 4], [5], [6, 7]] :: ·) ++
  out632.map ([[0], [1], [2], [3], [4, 5], [6, 7]] :: ·) ++
  out633.map ([[0, 1, 2], [3], [4, 5], [6, 7]] :: ·) ++
  out684.map ([[0, 1], [2, 3], [4, 5], [6, 7]] :: ·) ++
  out685.map ([[0], [1, 2, 3], [4, 5], [6, 7]] :: ·) ++
  out686.map ([[0, 1, 2, 3], [4, 5], [6, 7]] :: ·) ++
  out687.map ([[0, 1, 2], [3, 4, 5], [6, 7]] :: ·) ++
  out688.map ([[0, 1], [2, 3, 4, 5], [6, 7]] :: ·) ++
  out689.map ([[0], [1, 2, 3, 4, 5], [6, 7]] :: ·) ++
  out690.map ([[0, 1, 2, 3, 4, 5], [6, 7]] :: ·) ++
  out704.map ([[0], [1], [2], [3], [4], [5, 6, 7]] :: ·) ++
  out732.map ([[0, 1], [2], [3], [4], [5, 6, 7]] :: ·) ++
  out733.map ([[0], [1, 2], [3], [4], [5, 6, 7]] :: ·) ++
  out734.map ([[0, 1, 2], [3], [4], [5, 6, 7]] :: ·) ++
  out735.map ([[0], [1, 2, 3], [4], [5, 6, 7]] :: ·) ++
  out736.map ([[0, 1, 2, 3], [4], [5, 6, 7]] :: ·) ++
  out737.map ([[0, 1, 2], [3, 4], [5, 6, 7]] :: ·) ++
  out738.map ([[0], [1], [2, 3, 4], [5, 6, 7]] :: ·) ++
  out739.map ([[0, 1], [2, 3, 4], [5, 6, 7]] :: ·) ++
  out740.map ([[0], [1, 2, 3, 4], [5, 6, 7]] :: ·) ++
  out741.map ([[0, 1, 2, 3, 4], [5, 6, 7]] :: ·) ++
  out742.map ([[0, 1], [2], [3], [4, 5, 6, 7]] :: ·) ++
  out743.map ([[0], [1, 2], [3], [4, 5, 6, 7]] :: ·) ++
  out744.map ([[0, 1, 2], [3], [4, 5, 6, 7]] :: ·) ++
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

theorem checked755 : fastSearch 1 14 (List.range 8) = out755 :=
  (fastSearch_step 1 13 (List.range 8)).trans (
    (congrArg (fun evs : List Event =>
      (if (List.range 8) = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 13 (afterEvent e)).map (e :: ·)) next755).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [3], [4], [5], [6], [7]] :: ·)) checked14)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 3, 4], [5], [6], [7]] :: ·)) checked32)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2, 3, 4], [5], [6], [7]] :: ·)) checked67)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3, 4], [5], [6], [7]] :: ·)) checked68)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 3], [4, 5], [6], [7]] :: ·)) checked131)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3], [4, 5], [6], [7]] :: ·)) checked132)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2], [3, 4, 5], [6], [7]] :: ·)) checked156)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2], [3, 4, 5], [6], [7]] :: ·)) checked204)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2], [3, 4, 5], [6], [7]] :: ·)) checked205)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [3, 4, 5], [6], [7]] :: ·)) checked206)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2, 3, 4, 5], [6], [7]] :: ·)) checked207)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 3, 4, 5], [6], [7]] :: ·)) checked208)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3, 4, 5], [6], [7]] :: ·)) checked209)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 3], [4], [5, 6], [7]] :: ·)) checked261)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3], [4], [5, 6], [7]] :: ·)) checked262)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2], [3, 4], [5, 6], [7]] :: ·)) checked389)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [3, 4], [5, 6], [7]] :: ·)) checked390)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 3, 4], [5, 6], [7]] :: ·)) checked391)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3, 4], [5, 6], [7]] :: ·)) checked392)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2], [3], [4, 5, 6], [7]] :: ·)) checked416)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2], [3], [4, 5, 6], [7]] :: ·)) checked452)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2], [3], [4, 5, 6], [7]] :: ·)) checked453)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [3], [4, 5, 6], [7]] :: ·)) checked454)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 3], [4, 5, 6], [7]] :: ·)) checked455)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3], [4, 5, 6], [7]] :: ·)) checked456)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2], [3, 4, 5, 6], [7]] :: ·)) checked457)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2], [3, 4, 5, 6], [7]] :: ·)) checked458)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [3, 4, 5, 6], [7]] :: ·)) checked459)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 3, 4, 5, 6], [7]] :: ·)) checked460)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2, 3, 4, 5, 6], [7]] :: ·)) checked461)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 3, 4, 5, 6], [7]] :: ·)) checked462)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3, 4, 5, 6], [7]] :: ·)) checked463)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 3], [4], [5], [6, 7]] :: ·)) checked509)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3], [4], [5], [6, 7]] :: ·)) checked510)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2], [3, 4], [5], [6, 7]] :: ·)) checked563)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [3, 4], [5], [6, 7]] :: ·)) checked564)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 3, 4], [5], [6, 7]] :: ·)) checked565)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3, 4], [5], [6, 7]] :: ·)) checked566)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2], [3], [4, 5], [6, 7]] :: ·)) checked632)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [3], [4, 5], [6, 7]] :: ·)) checked633)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2, 3], [4, 5], [6, 7]] :: ·)) checked684)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 3], [4, 5], [6, 7]] :: ·)) checked685)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3], [4, 5], [6, 7]] :: ·)) checked686)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [3, 4, 5], [6, 7]] :: ·)) checked687)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2, 3, 4, 5], [6, 7]] :: ·)) checked688)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 3, 4, 5], [6, 7]] :: ·)) checked689)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3, 4, 5], [6, 7]] :: ·)) checked690)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2], [3], [4], [5, 6, 7]] :: ·)) checked704)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2], [3], [4], [5, 6, 7]] :: ·)) checked732)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2], [3], [4], [5, 6, 7]] :: ·)) checked733)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [3], [4], [5, 6, 7]] :: ·)) checked734)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 3], [4], [5, 6, 7]] :: ·)) checked735)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3], [4], [5, 6, 7]] :: ·)) checked736)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [3, 4], [5, 6, 7]] :: ·)) checked737)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 3, 4], [5, 6, 7]] :: ·)) checked738)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2, 3, 4], [5, 6, 7]] :: ·)) checked739)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 3, 4], [5, 6, 7]] :: ·)) checked740)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3, 4], [5, 6, 7]] :: ·)) checked741)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2], [3], [4, 5, 6, 7]] :: ·)) checked742)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2], [3], [4, 5, 6, 7]] :: ·)) checked743)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [3], [4, 5, 6, 7]] :: ·)) checked744)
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

end MarkedDeterminantCoverage1
