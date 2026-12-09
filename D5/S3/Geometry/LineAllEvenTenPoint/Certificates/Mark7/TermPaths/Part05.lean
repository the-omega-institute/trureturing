/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/TermPaths/Part05
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/TermPaths/Part05.checked947
   digest: Combine exact sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark7.TermPaths.Part04

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

def out947 : List Schedule := [] ++ (out931.map ([[2], [0, 5], [1, 3], [6], [4], [7]] :: ·) ++
  out944.map ([[2], [0, 5], [1], [3, 6], [4], [7]] :: ·) ++
  out945.map ([[2], [0], [5], [1, 3, 6], [4], [7]] :: ·) ++
  out946.map ([[2], [0], [5], [1, 3, 6], [4, 7]] :: ·) ++ [])

theorem checked947 : fastSearch 7 11 [2, 0, 5, 1, 3, 6, 4, 7] = out947 :=
  (fastSearch_step 7 10 [2, 0, 5, 1, 3, 6, 4, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [2, 0, 5, 1, 3, 6, 4, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next947).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 5], [1, 3], [6], [4], [7]] :: ·)) checked931)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 5], [1], [3, 6], [4], [7]] :: ·)) checked944)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [5], [1, 3, 6], [4], [7]] :: ·)) checked945)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [5], [1, 3, 6], [4, 7]] :: ·)) checked946)
      (rfl : ([] : List Schedule) = [])))))))

def out954 : List Schedule := [] ++ (out926.map ([[2], [0, 1, 5], [3], [4], [6], [7]] :: ·) ++
  out303.map ([[2], [0, 1], [5], [3, 4], [6], [7]] :: ·) ++
  out930.map ([[2], [0], [1, 5], [3, 4], [6], [7]] :: ·) ++
  out765.map ([[2], [0, 1], [5], [3], [4, 6], [7]] :: ·) ++
  out947.map ([[2], [0], [1, 5], [3], [4, 6], [7]] :: ·) ++
  out948.map ([[2], [0], [1], [5], [3, 4, 6], [7]] :: ·) ++
  out949.map ([[2], [0, 1, 5], [3, 4, 6], [7]] :: ·) ++
  out950.map ([[2], [0, 1, 5], [3], [4], [6, 7]] :: ·) ++
  out951.map ([[2], [0, 1, 5], [3], [4, 6, 7]] :: ·) ++
  out780.map ([[2], [0, 1], [5], [3, 4, 6, 7]] :: ·) ++
  out952.map ([[2], [0], [1, 5], [3, 4, 6, 7]] :: ·) ++
  out953.map ([[2], [0, 1, 5], [3, 4, 6, 7]] :: ·) ++ [])

theorem checked954 : fastSearch 7 12 [2, 0, 1, 5, 3, 4, 6, 7] = out954 :=
  (fastSearch_step 7 11 [2, 0, 1, 5, 3, 4, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [2, 0, 1, 5, 3, 4, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 11 (afterEvent e)).map (e :: ·)) next954).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 1, 5], [3], [4], [6], [7]] :: ·)) checked926)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 1], [5], [3, 4], [6], [7]] :: ·)) checked303)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [1, 5], [3, 4], [6], [7]] :: ·)) checked930)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 1], [5], [3], [4, 6], [7]] :: ·)) checked765)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [1, 5], [3], [4, 6], [7]] :: ·)) checked947)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [1], [5], [3, 4, 6], [7]] :: ·)) checked948)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 1, 5], [3, 4, 6], [7]] :: ·)) checked949)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 1, 5], [3], [4], [6, 7]] :: ·)) checked950)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 1, 5], [3], [4, 6, 7]] :: ·)) checked951)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 1], [5], [3, 4, 6, 7]] :: ·)) checked780)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [1, 5], [3, 4, 6, 7]] :: ·)) checked952)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 1, 5], [3, 4, 6, 7]] :: ·)) checked953)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out967 : List Schedule := [] ++ (out955.map ([[0, 2, 5], [3], [1], [4], [6], [7]] :: ·) ++
  out956.map ([[0, 2], [5], [3], [1, 4], [6], [7]] :: ·) ++
  out957.map ([[0], [2, 5], [3], [1, 4], [6], [7]] :: ·) ++
  out958.map ([[0, 2], [5], [3], [1], [4, 6], [7]] :: ·) ++
  out959.map ([[0], [2, 5], [3], [1], [4, 6], [7]] :: ·) ++
  out960.map ([[0], [2], [5], [3], [1, 4, 6], [7]] :: ·) ++
  out961.map ([[0, 2, 5], [3], [1, 4, 6], [7]] :: ·) ++
  out962.map ([[0, 2, 5], [3], [1], [4], [6, 7]] :: ·) ++
  out963.map ([[0, 2, 5], [3], [1], [4, 6, 7]] :: ·) ++
  out964.map ([[0, 2], [5], [3], [1, 4, 6, 7]] :: ·) ++
  out965.map ([[0], [2, 5], [3], [1, 4, 6, 7]] :: ·) ++
  out966.map ([[0, 2, 5], [3], [1, 4, 6, 7]] :: ·) ++ [])

theorem checked967 : fastSearch 7 12 [0, 2, 5, 3, 1, 4, 6, 7] = out967 :=
  (fastSearch_step 7 11 [0, 2, 5, 3, 1, 4, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 5, 3, 1, 4, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 11 (afterEvent e)).map (e :: ·)) next967).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 5], [3], [1], [4], [6], [7]] :: ·)) checked955)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [5], [3], [1, 4], [6], [7]] :: ·)) checked956)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 5], [3], [1, 4], [6], [7]] :: ·)) checked957)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [5], [3], [1], [4, 6], [7]] :: ·)) checked958)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 5], [3], [1], [4, 6], [7]] :: ·)) checked959)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [5], [3], [1, 4, 6], [7]] :: ·)) checked960)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 5], [3], [1, 4, 6], [7]] :: ·)) checked961)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 5], [3], [1], [4], [6, 7]] :: ·)) checked962)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 5], [3], [1], [4, 6, 7]] :: ·)) checked963)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [5], [3], [1, 4, 6, 7]] :: ·)) checked964)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 5], [3], [1, 4, 6, 7]] :: ·)) checked965)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 5], [3], [1, 4, 6, 7]] :: ·)) checked966)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out977 : List Schedule := [] ++ (out18.map ([[2], [0, 1, 3], [5], [6], [4], [7]] :: ·) ++
  out765.map ([[2], [0, 1], [3, 5], [6], [4], [7]] :: ·) ++
  out958.map ([[2], [0], [1, 3, 5], [6], [4], [7]] :: ·) ++
  out810.map ([[2], [0, 1], [3], [5, 6], [4], [7]] :: ·) ++
  out968.map ([[2], [0], [1, 3], [5, 6], [4], [7]] :: ·) ++
  out969.map ([[2], [0], [1], [3, 5, 6], [4], [7]] :: ·) ++
  out970.map ([[2], [0, 1, 3, 5, 6], [4], [7]] :: ·) ++
  out971.map ([[2], [0, 1, 3], [5], [6], [4, 7]] :: ·) ++
  out972.map ([[2], [0], [1, 3, 5], [6], [4, 7]] :: ·) ++
  out973.map ([[2], [0, 1, 3, 5], [6], [4, 7]] :: ·) ++
  out974.map ([[2], [0], [1], [3, 5, 6], [4, 7]] :: ·) ++
  out975.map ([[2], [0], [1, 3, 5, 6], [4, 7]] :: ·) ++
  out976.map ([[2], [0, 1, 3, 5, 6], [4, 7]] :: ·) ++ [])

theorem checked977 : fastSearch 7 12 [2, 0, 1, 3, 5, 6, 4, 7] = out977 :=
  (fastSearch_step 7 11 [2, 0, 1, 3, 5, 6, 4, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [2, 0, 1, 3, 5, 6, 4, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 11 (afterEvent e)).map (e :: ·)) next977).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 1, 3], [5], [6], [4], [7]] :: ·)) checked18)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 1], [3, 5], [6], [4], [7]] :: ·)) checked765)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [1, 3, 5], [6], [4], [7]] :: ·)) checked958)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 1], [3], [5, 6], [4], [7]] :: ·)) checked810)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [1, 3], [5, 6], [4], [7]] :: ·)) checked968)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [1], [3, 5, 6], [4], [7]] :: ·)) checked969)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 1, 3, 5, 6], [4], [7]] :: ·)) checked970)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 1, 3], [5], [6], [4, 7]] :: ·)) checked971)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [1, 3, 5], [6], [4, 7]] :: ·)) checked972)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 1, 3, 5], [6], [4, 7]] :: ·)) checked973)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [1], [3, 5, 6], [4, 7]] :: ·)) checked974)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [1, 3, 5, 6], [4, 7]] :: ·)) checked975)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 1, 3, 5, 6], [4, 7]] :: ·)) checked976)
      (rfl : ([] : List Schedule) = []))))))))))))))))

def out982 : List Schedule := [] ++ (out978.map ([[0, 3], [2, 5], [1], [6], [4], [7]] :: ·) ++
  out979.map ([[0, 3], [2], [5], [1, 6], [4], [7]] :: ·) ++
  out980.map ([[0], [3], [2, 5], [1, 6], [4], [7]] :: ·) ++
  out981.map ([[0, 3], [2, 5], [1, 6], [4, 7]] :: ·) ++ [])

theorem checked982 : fastSearch 7 11 [0, 3, 2, 5, 1, 6, 4, 7] = out982 :=
  (fastSearch_step 7 10 [0, 3, 2, 5, 1, 6, 4, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 3, 2, 5, 1, 6, 4, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next982).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [2, 5], [1], [6], [4], [7]] :: ·)) checked978)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [2], [5], [1, 6], [4], [7]] :: ·)) checked979)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [2, 5], [1, 6], [4], [7]] :: ·)) checked980)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [2, 5], [1, 6], [4, 7]] :: ·)) checked981)
      (rfl : ([] : List Schedule) = [])))))))

def out989 : List Schedule := [] ++ (out238.map ([[0, 2, 3], [1], [5], [6], [4], [7]] :: ·) ++
  out923.map ([[0, 2], [3], [1, 5], [6], [4], [7]] :: ·) ++
  out982.map ([[0], [2, 3], [1, 5], [6], [4], [7]] :: ·) ++
  out968.map ([[0, 2], [3], [1], [5, 6], [4], [7]] :: ·) ++
  out983.map ([[0], [2, 3], [1], [5, 6], [4], [7]] :: ·) ++
  out984.map ([[0], [2], [3], [1, 5, 6], [4], [7]] :: ·) ++
  out985.map ([[0, 2, 3], [1, 5, 6], [4], [7]] :: ·) ++
  out986.map ([[0, 2, 3], [1], [5], [6], [4, 7]] :: ·) ++
  out987.map ([[0], [2], [3], [1, 5, 6], [4, 7]] :: ·) ++
  out988.map ([[0, 2, 3], [1, 5, 6], [4, 7]] :: ·) ++ [])

theorem checked989 : fastSearch 7 12 [0, 2, 3, 1, 5, 6, 4, 7] = out989 :=
  (fastSearch_step 7 11 [0, 2, 3, 1, 5, 6, 4, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 3, 1, 5, 6, 4, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 11 (afterEvent e)).map (e :: ·)) next989).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 3], [1], [5], [6], [4], [7]] :: ·)) checked238)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [3], [1, 5], [6], [4], [7]] :: ·)) checked923)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 3], [1, 5], [6], [4], [7]] :: ·)) checked982)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [3], [1], [5, 6], [4], [7]] :: ·)) checked968)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 3], [1], [5, 6], [4], [7]] :: ·)) checked983)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [3], [1, 5, 6], [4], [7]] :: ·)) checked984)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 3], [1, 5, 6], [4], [7]] :: ·)) checked985)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 3], [1], [5], [6], [4, 7]] :: ·)) checked986)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [3], [1, 5, 6], [4, 7]] :: ·)) checked987)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 3], [1, 5, 6], [4, 7]] :: ·)) checked988)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out1000 : List Schedule := [] ++ (out990.map ([[2], [0, 1, 5], [6], [3], [4], [7]] :: ·) ++
  out827.map ([[2], [0, 1], [5, 6], [3], [4], [7]] :: ·) ++
  out991.map ([[2], [0], [1, 5, 6], [3], [4], [7]] :: ·) ++
  out333.map ([[2], [0, 1], [5], [6], [3, 4], [7]] :: ·) ++
  out992.map ([[2], [0], [1, 5], [6], [3, 4], [7]] :: ·) ++
  out993.map ([[2], [0], [1], [5, 6], [3, 4], [7]] :: ·) ++
  out994.map ([[2], [0, 1, 5], [6], [3], [4, 7]] :: ·) ++
  out995.map ([[2], [0], [1, 5, 6], [3], [4, 7]] :: ·) ++
  out996.map ([[2], [0, 1, 5, 6], [3], [4, 7]] :: ·) ++
  out997.map ([[2], [0, 1, 5], [6], [3, 4, 7]] :: ·) ++
  out833.map ([[2], [0, 1], [5, 6], [3, 4, 7]] :: ·) ++
  out998.map ([[2], [0], [1, 5, 6], [3, 4, 7]] :: ·) ++
  out999.map ([[2], [0, 1, 5, 6], [3, 4, 7]] :: ·) ++ [])

theorem checked1000 : fastSearch 7 11 [2, 0, 1, 5, 6, 3, 4, 7] = out1000 :=
  (fastSearch_step 7 10 [2, 0, 1, 5, 6, 3, 4, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [2, 0, 1, 5, 6, 3, 4, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next1000).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 1, 5], [6], [3], [4], [7]] :: ·)) checked990)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 1], [5, 6], [3], [4], [7]] :: ·)) checked827)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [1, 5, 6], [3], [4], [7]] :: ·)) checked991)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 1], [5], [6], [3, 4], [7]] :: ·)) checked333)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [1, 5], [6], [3, 4], [7]] :: ·)) checked992)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [1], [5, 6], [3, 4], [7]] :: ·)) checked993)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 1, 5], [6], [3], [4, 7]] :: ·)) checked994)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [1, 5, 6], [3], [4, 7]] :: ·)) checked995)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 1, 5, 6], [3], [4, 7]] :: ·)) checked996)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 1, 5], [6], [3, 4, 7]] :: ·)) checked997)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 1], [5, 6], [3, 4, 7]] :: ·)) checked833)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [1, 5, 6], [3, 4, 7]] :: ·)) checked998)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 1, 5, 6], [3, 4, 7]] :: ·)) checked999)
      (rfl : ([] : List Schedule) = []))))))))))))))))

def out1013 : List Schedule := [] ++ (out1002.map ([[2], [0, 5, 6], [1], [3], [4], [7]] :: ·) ++
  out1003.map ([[2], [0, 5], [6], [1, 3], [4], [7]] :: ·) ++
  out1004.map ([[2], [0], [5, 6], [1, 3], [4], [7]] :: ·) ++
  out937.map ([[2], [0, 5], [6], [1], [3, 4], [7]] :: ·) ++
  out1005.map ([[2], [0], [5, 6], [1], [3, 4], [7]] :: ·) ++
  out1006.map ([[2], [0], [5], [6], [1, 3, 4], [7]] :: ·) ++
  out1007.map ([[2], [0, 5, 6], [1, 3, 4], [7]] :: ·) ++
  out1008.map ([[2], [0, 5, 6], [1], [3], [4, 7]] :: ·) ++
  out1009.map ([[2], [0, 5, 6], [1], [3, 4, 7]] :: ·) ++
  out1010.map ([[2], [0, 5], [6], [1, 3, 4, 7]] :: ·) ++
  out1011.map ([[2], [0], [5, 6], [1, 3, 4, 7]] :: ·) ++
  out1012.map ([[2], [0, 5, 6], [1, 3, 4, 7]] :: ·) ++ [])

theorem checked1013 : fastSearch 7 10 [2, 0, 5, 6, 1, 3, 4, 7] = out1013 :=
  (fastSearch_step 7 9 [2, 0, 5, 6, 1, 3, 4, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [2, 0, 5, 6, 1, 3, 4, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 9 (afterEvent e)).map (e :: ·)) next1013).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 5, 6], [1], [3], [4], [7]] :: ·)) checked1002)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 5], [6], [1, 3], [4], [7]] :: ·)) checked1003)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [5, 6], [1, 3], [4], [7]] :: ·)) checked1004)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 5], [6], [1], [3, 4], [7]] :: ·)) checked937)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [5, 6], [1], [3, 4], [7]] :: ·)) checked1005)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [5], [6], [1, 3, 4], [7]] :: ·)) checked1006)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 5, 6], [1, 3, 4], [7]] :: ·)) checked1007)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 5, 6], [1], [3], [4, 7]] :: ·)) checked1008)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 5, 6], [1], [3, 4, 7]] :: ·)) checked1009)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 5], [6], [1, 3, 4, 7]] :: ·)) checked1010)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [5, 6], [1, 3, 4, 7]] :: ·)) checked1011)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 5, 6], [1, 3, 4, 7]] :: ·)) checked1012)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out1026 : List Schedule := [] ++ (out1014.map ([[0, 5], [2, 6], [1], [3], [4], [7]] :: ·) ++
  out1015.map ([[0, 5], [2], [6], [1, 3], [4], [7]] :: ·) ++
  out1016.map ([[0], [5], [2, 6], [1, 3], [4], [7]] :: ·) ++
  out1017.map ([[0, 5], [2], [6], [1], [3, 4], [7]] :: ·) ++
  out1018.map ([[0], [5], [2, 6], [1], [3, 4], [7]] :: ·) ++
  out1019.map ([[0], [5], [2], [6], [1, 3, 4], [7]] :: ·) ++
  out1020.map ([[0, 5], [2, 6], [1, 3, 4], [7]] :: ·) ++
  out1021.map ([[0, 5], [2, 6], [1, 3], [4, 7]] :: ·) ++
  out1022.map ([[0, 5], [2, 6], [1], [3, 4, 7]] :: ·) ++
  out1023.map ([[0, 5], [2], [6], [1, 3, 4, 7]] :: ·) ++
  out1024.map ([[0], [5], [2, 6], [1, 3, 4, 7]] :: ·) ++
  out1025.map ([[0, 5], [2, 6], [1, 3, 4, 7]] :: ·) ++ [])

theorem checked1026 : fastSearch 7 10 [0, 5, 2, 6, 1, 3, 4, 7] = out1026 :=
  (fastSearch_step 7 9 [0, 5, 2, 6, 1, 3, 4, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 5, 2, 6, 1, 3, 4, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 9 (afterEvent e)).map (e :: ·)) next1026).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 5], [2, 6], [1], [3], [4], [7]] :: ·)) checked1014)
      (congrArg₂ List.append (congrArg (List.map ([[0, 5], [2], [6], [1, 3], [4], [7]] :: ·)) checked1015)
      (congrArg₂ List.append (congrArg (List.map ([[0], [5], [2, 6], [1, 3], [4], [7]] :: ·)) checked1016)
      (congrArg₂ List.append (congrArg (List.map ([[0, 5], [2], [6], [1], [3, 4], [7]] :: ·)) checked1017)
      (congrArg₂ List.append (congrArg (List.map ([[0], [5], [2, 6], [1], [3, 4], [7]] :: ·)) checked1018)
      (congrArg₂ List.append (congrArg (List.map ([[0], [5], [2], [6], [1, 3, 4], [7]] :: ·)) checked1019)
      (congrArg₂ List.append (congrArg (List.map ([[0, 5], [2, 6], [1, 3, 4], [7]] :: ·)) checked1020)
      (congrArg₂ List.append (congrArg (List.map ([[0, 5], [2, 6], [1, 3], [4, 7]] :: ·)) checked1021)
      (congrArg₂ List.append (congrArg (List.map ([[0, 5], [2, 6], [1], [3, 4, 7]] :: ·)) checked1022)
      (congrArg₂ List.append (congrArg (List.map ([[0, 5], [2], [6], [1, 3, 4, 7]] :: ·)) checked1023)
      (congrArg₂ List.append (congrArg (List.map ([[0], [5], [2, 6], [1, 3, 4, 7]] :: ·)) checked1024)
      (congrArg₂ List.append (congrArg (List.map ([[0, 5], [2, 6], [1, 3, 4, 7]] :: ·)) checked1025)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out1035 : List Schedule := [] ++ (out1001.map ([[0, 2, 5], [1], [6], [3], [4], [7]] :: ·) ++
  out1013.map ([[0, 2], [5], [1, 6], [3], [4], [7]] :: ·) ++
  out1026.map ([[0], [2, 5], [1, 6], [3], [4], [7]] :: ·) ++
  out992.map ([[0, 2], [5], [1], [6], [3, 4], [7]] :: ·) ++
  out1027.map ([[0], [2, 5], [1], [6], [3, 4], [7]] :: ·) ++
  out1028.map ([[0], [2], [5], [1, 6], [3, 4], [7]] :: ·) ++
  out1029.map ([[0, 2, 5], [1, 6], [3, 4], [7]] :: ·) ++
  out1030.map ([[0, 2, 5], [1], [6], [3], [4, 7]] :: ·) ++
  out1031.map ([[0, 2, 5], [1], [6], [3, 4, 7]] :: ·) ++
  out1032.map ([[0, 2], [5], [1, 6], [3, 4, 7]] :: ·) ++
  out1033.map ([[0], [2, 5], [1, 6], [3, 4, 7]] :: ·) ++
  out1034.map ([[0, 2, 5], [1, 6], [3, 4, 7]] :: ·) ++ [])

theorem checked1035 : fastSearch 7 11 [0, 2, 5, 1, 6, 3, 4, 7] = out1035 :=
  (fastSearch_step 7 10 [0, 2, 5, 1, 6, 3, 4, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 5, 1, 6, 3, 4, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next1035).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 5], [1], [6], [3], [4], [7]] :: ·)) checked1001)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [5], [1, 6], [3], [4], [7]] :: ·)) checked1013)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 5], [1, 6], [3], [4], [7]] :: ·)) checked1026)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [5], [1], [6], [3, 4], [7]] :: ·)) checked992)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 5], [1], [6], [3, 4], [7]] :: ·)) checked1027)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [5], [1, 6], [3, 4], [7]] :: ·)) checked1028)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 5], [1, 6], [3, 4], [7]] :: ·)) checked1029)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 5], [1], [6], [3], [4, 7]] :: ·)) checked1030)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 5], [1], [6], [3, 4, 7]] :: ·)) checked1031)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [5], [1, 6], [3, 4, 7]] :: ·)) checked1032)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 5], [1, 6], [3, 4, 7]] :: ·)) checked1033)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 5], [1, 6], [3, 4, 7]] :: ·)) checked1034)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out1037 : List Schedule := [] ++ (out947.map ([[0, 2], [1, 5], [3], [6], [4], [7]] :: ·) ++
  out1000.map ([[0, 2], [1], [5], [3, 6], [4], [7]] :: ·) ++
  out1035.map ([[0], [2], [1, 5], [3, 6], [4], [7]] :: ·) ++
  out1036.map ([[0, 2], [1, 5], [3, 6], [4, 7]] :: ·) ++ [])

theorem checked1037 : fastSearch 7 12 [0, 2, 1, 5, 3, 6, 4, 7] = out1037 :=
  (fastSearch_step 7 11 [0, 2, 1, 5, 3, 6, 4, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 1, 5, 3, 6, 4, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 11 (afterEvent e)).map (e :: ·)) next1037).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1, 5], [3], [6], [4], [7]] :: ·)) checked947)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1], [5], [3, 6], [4], [7]] :: ·)) checked1000)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 5], [3, 6], [4], [7]] :: ·)) checked1035)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1, 5], [3, 6], [4, 7]] :: ·)) checked1036)
      (rfl : ([] : List Schedule) = [])))))))

def out1044 : List Schedule := [] ++ (out925.map ([[0, 2], [1, 3], [5], [4], [6], [7]] :: ·) ++
  out954.map ([[0, 2], [1], [3, 5], [4], [6], [7]] :: ·) ++
  out967.map ([[0], [2], [1, 3, 5], [4], [6], [7]] :: ·) ++
  out977.map ([[0, 2], [1], [3], [5], [4, 6], [7]] :: ·) ++
  out989.map ([[0], [2], [1, 3], [5], [4, 6], [7]] :: ·) ++
  out1037.map ([[0], [2], [1], [3, 5], [4, 6], [7]] :: ·) ++
  out1038.map ([[0, 2], [1, 3, 5], [4, 6], [7]] :: ·) ++
  out1039.map ([[0], [2], [1, 3, 5], [4], [6, 7]] :: ·) ++
  out1040.map ([[0, 2], [1, 3], [5], [4, 6, 7]] :: ·) ++
  out1041.map ([[0, 2], [1], [3, 5], [4, 6, 7]] :: ·) ++
  out1042.map ([[0], [2], [1, 3, 5], [4, 6, 7]] :: ·) ++
  out1043.map ([[0, 2], [1, 3, 5], [4, 6, 7]] :: ·) ++ [])

theorem checked1044 : fastSearch 7 13 [0, 2, 1, 3, 5, 4, 6, 7] = out1044 :=
  (fastSearch_step 7 12 [0, 2, 1, 3, 5, 4, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 1, 3, 5, 4, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 12 (afterEvent e)).map (e :: ·)) next1044).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1, 3], [5], [4], [6], [7]] :: ·)) checked925)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1], [3, 5], [4], [6], [7]] :: ·)) checked954)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 3, 5], [4], [6], [7]] :: ·)) checked967)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1], [3], [5], [4, 6], [7]] :: ·)) checked977)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 3], [5], [4, 6], [7]] :: ·)) checked989)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1], [3, 5], [4, 6], [7]] :: ·)) checked1037)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1, 3, 5], [4, 6], [7]] :: ·)) checked1038)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 3, 5], [4], [6, 7]] :: ·)) checked1039)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1, 3], [5], [4, 6, 7]] :: ·)) checked1040)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1], [3, 5], [4, 6, 7]] :: ·)) checked1041)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 3, 5], [4, 6, 7]] :: ·)) checked1042)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1, 3, 5], [4, 6, 7]] :: ·)) checked1043)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out1048 : List Schedule := [] ++ (out1045.map ([[3], [1], [0, 2, 5], [4], [6], [7]] :: ·) ++
  out736.map ([[3], [1], [0, 2], [5], [4, 6], [7]] :: ·) ++
  out1046.map ([[3], [1], [0], [2, 5], [4, 6], [7]] :: ·) ++
  out1047.map ([[3], [1], [0, 2, 5], [4], [6, 7]] :: ·) ++
  out161.map ([[3], [1], [0, 2, 5], [4, 6, 7]] :: ·) ++ [])

theorem checked1048 : fastSearch 7 12 [3, 1, 0, 2, 5, 4, 6, 7] = out1048 :=
  (fastSearch_step 7 11 [3, 1, 0, 2, 5, 4, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [3, 1, 0, 2, 5, 4, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 11 (afterEvent e)).map (e :: ·)) next1048).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[3], [1], [0, 2, 5], [4], [6], [7]] :: ·)) checked1045)
      (congrArg₂ List.append (congrArg (List.map ([[3], [1], [0, 2], [5], [4, 6], [7]] :: ·)) checked736)
      (congrArg₂ List.append (congrArg (List.map ([[3], [1], [0], [2, 5], [4, 6], [7]] :: ·)) checked1046)
      (congrArg₂ List.append (congrArg (List.map ([[3], [1], [0, 2, 5], [4], [6, 7]] :: ·)) checked1047)
      (congrArg₂ List.append (congrArg (List.map ([[3], [1], [0, 2, 5], [4, 6, 7]] :: ·)) checked161)
      (rfl : ([] : List Schedule) = []))))))))

def out1057 : List Schedule := [] ++ (out1050.map ([[1, 3, 5], [0], [4], [6], [2], [7]] :: ·) ++
  out71.map ([[1, 3], [5], [0, 4], [6], [2], [7]] :: ·) ++
  out1051.map ([[1], [3, 5], [0, 4], [6], [2], [7]] :: ·) ++
  out144.map ([[1, 3], [5], [0], [4, 6], [2], [7]] :: ·) ++
  out145.map ([[1], [3, 5], [0], [4, 6], [2], [7]] :: ·) ++
  out1052.map ([[1], [3], [5], [0, 4, 6], [2], [7]] :: ·) ++
  out1053.map ([[1, 3, 5], [0, 4, 6], [2], [7]] :: ·) ++
  out1054.map ([[1, 3, 5], [0], [4], [6], [2, 7]] :: ·) ++
  out1055.map ([[1], [3], [5], [0, 4, 6], [2, 7]] :: ·) ++
  out1056.map ([[1, 3, 5], [0, 4, 6], [2, 7]] :: ·) ++ [])

theorem checked1057 : fastSearch 7 10 [1, 3, 5, 0, 4, 6, 2, 7] = out1057 :=
  (fastSearch_step 7 9 [1, 3, 5, 0, 4, 6, 2, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 3, 5, 0, 4, 6, 2, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 9 (afterEvent e)).map (e :: ·)) next1057).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3, 5], [0], [4], [6], [2], [7]] :: ·)) checked1050)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [5], [0, 4], [6], [2], [7]] :: ·)) checked71)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3, 5], [0, 4], [6], [2], [7]] :: ·)) checked1051)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [5], [0], [4, 6], [2], [7]] :: ·)) checked144)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3, 5], [0], [4, 6], [2], [7]] :: ·)) checked145)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [5], [0, 4, 6], [2], [7]] :: ·)) checked1052)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3, 5], [0, 4, 6], [2], [7]] :: ·)) checked1053)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3, 5], [0], [4], [6], [2, 7]] :: ·)) checked1054)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [5], [0, 4, 6], [2, 7]] :: ·)) checked1055)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3, 5], [0, 4, 6], [2, 7]] :: ·)) checked1056)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out1059 : List Schedule := [] ++ (out120.map ([[1, 3], [0, 5], [4], [2], [6], [7]] :: ·) ++
  out62.map ([[1, 3], [0], [5], [4], [2, 6], [7]] :: ·) ++
  out1057.map ([[1], [3], [0, 5], [4], [2, 6], [7]] :: ·) ++
  out1058.map ([[1, 3], [0, 5], [4], [2, 6, 7]] :: ·) ++ [])

theorem checked1059 : fastSearch 7 11 [1, 3, 0, 5, 4, 2, 6, 7] = out1059 :=
  (fastSearch_step 7 10 [1, 3, 0, 5, 4, 2, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 3, 0, 5, 4, 2, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next1059).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0, 5], [4], [2], [6], [7]] :: ·)) checked120)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0], [5], [4], [2, 6], [7]] :: ·)) checked62)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0, 5], [4], [2, 6], [7]] :: ·)) checked1057)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0, 5], [4], [2, 6, 7]] :: ·)) checked1058)
      (rfl : ([] : List Schedule) = [])))))))

def out1071 : List Schedule := [] ++ (out1061.map ([[1, 5], [0, 3], [6], [2], [4], [7]] :: ·) ++
  out838.map ([[1, 5], [0], [3, 6], [2], [4], [7]] :: ·) ++
  out1062.map ([[1], [5], [0, 3, 6], [2], [4], [7]] :: ·) ++
  out1063.map ([[1, 5], [0], [3], [6], [2, 4], [7]] :: ·) ++
  out145.map ([[1], [5], [0, 3], [6], [2, 4], [7]] :: ·) ++
  out1064.map ([[1], [5], [0], [3, 6], [2, 4], [7]] :: ·) ++
  out1065.map ([[1, 5], [0, 3, 6], [2, 4], [7]] :: ·) ++
  out1066.map ([[1], [5], [0, 3, 6], [2], [4, 7]] :: ·) ++
  out1067.map ([[1, 5], [0, 3], [6], [2, 4, 7]] :: ·) ++
  out1068.map ([[1, 5], [0], [3, 6], [2, 4, 7]] :: ·) ++
  out1069.map ([[1], [5], [0, 3, 6], [2, 4, 7]] :: ·) ++
  out1070.map ([[1, 5], [0, 3, 6], [2, 4, 7]] :: ·) ++ [])

theorem checked1071 : fastSearch 7 10 [1, 5, 0, 3, 6, 2, 4, 7] = out1071 :=
  (fastSearch_step 7 9 [1, 5, 0, 3, 6, 2, 4, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 5, 0, 3, 6, 2, 4, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 9 (afterEvent e)).map (e :: ·)) next1071).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1, 5], [0, 3], [6], [2], [4], [7]] :: ·)) checked1061)
      (congrArg₂ List.append (congrArg (List.map ([[1, 5], [0], [3, 6], [2], [4], [7]] :: ·)) checked838)
      (congrArg₂ List.append (congrArg (List.map ([[1], [5], [0, 3, 6], [2], [4], [7]] :: ·)) checked1062)
      (congrArg₂ List.append (congrArg (List.map ([[1, 5], [0], [3], [6], [2, 4], [7]] :: ·)) checked1063)
      (congrArg₂ List.append (congrArg (List.map ([[1], [5], [0, 3], [6], [2, 4], [7]] :: ·)) checked145)
      (congrArg₂ List.append (congrArg (List.map ([[1], [5], [0], [3, 6], [2, 4], [7]] :: ·)) checked1064)
      (congrArg₂ List.append (congrArg (List.map ([[1, 5], [0, 3, 6], [2, 4], [7]] :: ·)) checked1065)
      (congrArg₂ List.append (congrArg (List.map ([[1], [5], [0, 3, 6], [2], [4, 7]] :: ·)) checked1066)
      (congrArg₂ List.append (congrArg (List.map ([[1, 5], [0, 3], [6], [2, 4, 7]] :: ·)) checked1067)
      (congrArg₂ List.append (congrArg (List.map ([[1, 5], [0], [3, 6], [2, 4, 7]] :: ·)) checked1068)
      (congrArg₂ List.append (congrArg (List.map ([[1], [5], [0, 3, 6], [2, 4, 7]] :: ·)) checked1069)
      (congrArg₂ List.append (congrArg (List.map ([[1, 5], [0, 3, 6], [2, 4, 7]] :: ·)) checked1070)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out1072 : List Schedule := [] ++ (out1071.map ([[1], [0, 5], [3], [2, 6], [4], [7]] :: ·) ++ [])

theorem checked1072 : fastSearch 7 11 [1, 0, 5, 3, 2, 6, 4, 7] = out1072 :=
  (fastSearch_step 7 10 [1, 0, 5, 3, 2, 6, 4, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 5, 3, 2, 6, 4, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next1072).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 5], [3], [2, 6], [4], [7]] :: ·)) checked1071)
      (rfl : ([] : List Schedule) = []))))

def out1080 : List Schedule := [] ++ (out1049.map ([[1], [0, 3, 5], [2], [4], [6], [7]] :: ·) ++
  out1059.map ([[1], [0, 3], [5], [2, 4], [6], [7]] :: ·) ++
  out1060.map ([[1], [0], [3, 5], [2, 4], [6], [7]] :: ·) ++
  out155.map ([[1], [0, 3], [5], [2], [4, 6], [7]] :: ·) ++
  out1072.map ([[1], [0], [3, 5], [2], [4, 6], [7]] :: ·) ++
  out1073.map ([[1], [0], [3], [5], [2, 4, 6], [7]] :: ·) ++
  out1074.map ([[1], [0, 3, 5], [2, 4, 6], [7]] :: ·) ++
  out1075.map ([[1], [0, 3, 5], [2], [4], [6, 7]] :: ·) ++
  out1076.map ([[1], [0, 3, 5], [2], [4, 6, 7]] :: ·) ++
  out1077.map ([[1], [0, 3], [5], [2, 4, 6, 7]] :: ·) ++
  out1078.map ([[1], [0], [3, 5], [2, 4, 6, 7]] :: ·) ++
  out1079.map ([[1], [0, 3, 5], [2, 4, 6, 7]] :: ·) ++ [])

theorem checked1080 : fastSearch 7 12 [1, 0, 3, 5, 2, 4, 6, 7] = out1080 :=
  (fastSearch_step 7 11 [1, 0, 3, 5, 2, 4, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 3, 5, 2, 4, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 11 (afterEvent e)).map (e :: ·)) next1080).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3, 5], [2], [4], [6], [7]] :: ·)) checked1049)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3], [5], [2, 4], [6], [7]] :: ·)) checked1059)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [3, 5], [2, 4], [6], [7]] :: ·)) checked1060)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3], [5], [2], [4, 6], [7]] :: ·)) checked155)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [3, 5], [2], [4, 6], [7]] :: ·)) checked1072)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [3], [5], [2, 4, 6], [7]] :: ·)) checked1073)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3, 5], [2, 4, 6], [7]] :: ·)) checked1074)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3, 5], [2], [4], [6, 7]] :: ·)) checked1075)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3, 5], [2], [4, 6, 7]] :: ·)) checked1076)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3], [5], [2, 4, 6, 7]] :: ·)) checked1077)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [3, 5], [2, 4, 6, 7]] :: ·)) checked1078)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3, 5], [2, 4, 6, 7]] :: ·)) checked1079)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out1091 : List Schedule := [] ++ (out1081.map ([[3], [0, 5], [1, 2], [4], [6], [7]] :: ·) ++
  out1082.map ([[3], [0, 5], [1], [2, 4], [6], [7]] :: ·) ++
  out1083.map ([[3], [0], [5], [1, 2, 4], [6], [7]] :: ·) ++
  out1084.map ([[3], [0, 5], [1], [2], [4, 6], [7]] :: ·) ++
  out978.map ([[3], [0], [5], [1, 2], [4, 6], [7]] :: ·) ++
  out1085.map ([[3], [0], [5], [1], [2, 4, 6], [7]] :: ·) ++
  out1086.map ([[3], [0], [5], [1, 2, 4], [6, 7]] :: ·) ++
  out1087.map ([[3], [0, 5], [1, 2], [4, 6, 7]] :: ·) ++
  out1088.map ([[3], [0, 5], [1], [2, 4, 6, 7]] :: ·) ++
  out1089.map ([[3], [0], [5], [1, 2, 4, 6, 7]] :: ·) ++
  out1090.map ([[3], [0, 5], [1, 2, 4, 6, 7]] :: ·) ++ [])

theorem checked1091 : fastSearch 7 11 [3, 0, 5, 1, 2, 4, 6, 7] = out1091 :=
  (fastSearch_step 7 10 [3, 0, 5, 1, 2, 4, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [3, 0, 5, 1, 2, 4, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next1091).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 5], [1, 2], [4], [6], [7]] :: ·)) checked1081)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 5], [1], [2, 4], [6], [7]] :: ·)) checked1082)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0], [5], [1, 2, 4], [6], [7]] :: ·)) checked1083)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 5], [1], [2], [4, 6], [7]] :: ·)) checked1084)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0], [5], [1, 2], [4, 6], [7]] :: ·)) checked978)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0], [5], [1], [2, 4, 6], [7]] :: ·)) checked1085)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0], [5], [1, 2, 4], [6, 7]] :: ·)) checked1086)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 5], [1, 2], [4, 6, 7]] :: ·)) checked1087)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 5], [1], [2, 4, 6, 7]] :: ·)) checked1088)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0], [5], [1, 2, 4, 6, 7]] :: ·)) checked1089)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 5], [1, 2, 4, 6, 7]] :: ·)) checked1090)
      (rfl : ([] : List Schedule) = []))))))))))))))

def out1096 : List Schedule := [] ++ (out1092.map ([[3], [0, 1, 5], [4], [2], [6], [7]] :: ·) ++
  out62.map ([[3], [0, 1], [5], [4], [2, 6], [7]] :: ·) ++
  out1093.map ([[3], [0], [1, 5], [4], [2, 6], [7]] :: ·) ++
  out1094.map ([[3], [0, 1, 5], [4], [2], [6, 7]] :: ·) ++
  out1095.map ([[3], [0, 1, 5], [4], [2, 6, 7]] :: ·) ++ [])

theorem checked1096 : fastSearch 7 11 [3, 0, 1, 5, 4, 2, 6, 7] = out1096 :=
  (fastSearch_step 7 10 [3, 0, 1, 5, 4, 2, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [3, 0, 1, 5, 4, 2, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next1096).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 1, 5], [4], [2], [6], [7]] :: ·)) checked1092)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 1], [5], [4], [2, 6], [7]] :: ·)) checked62)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0], [1, 5], [4], [2, 6], [7]] :: ·)) checked1093)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 1, 5], [4], [2], [6, 7]] :: ·)) checked1094)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 1, 5], [4], [2, 6, 7]] :: ·)) checked1095)
      (rfl : ([] : List Schedule) = []))))))))

def out1108 : List Schedule := [] ++ (out1097.map ([[0, 3, 5], [1], [4], [2], [6], [7]] :: ·) ++
  out1098.map ([[0, 3], [5], [1, 4], [2], [6], [7]] :: ·) ++
  out1099.map ([[0], [3, 5], [1, 4], [2], [6], [7]] :: ·) ++
  out1093.map ([[0, 3], [5], [1], [4], [2, 6], [7]] :: ·) ++
  out1100.map ([[0], [3, 5], [1], [4], [2, 6], [7]] :: ·) ++
  out1101.map ([[0], [3], [5], [1, 4], [2, 6], [7]] :: ·) ++
  out1102.map ([[0, 3, 5], [1, 4], [2, 6], [7]] :: ·) ++
  out1103.map ([[0, 3, 5], [1], [4], [2], [6, 7]] :: ·) ++
  out1104.map ([[0, 3, 5], [1], [4], [2, 6, 7]] :: ·) ++
  out1105.map ([[0, 3], [5], [1, 4], [2, 6, 7]] :: ·) ++
  out1106.map ([[0], [3, 5], [1, 4], [2, 6, 7]] :: ·) ++
  out1107.map ([[0, 3, 5], [1, 4], [2, 6, 7]] :: ·) ++ [])

theorem checked1108 : fastSearch 7 11 [0, 3, 5, 1, 4, 2, 6, 7] = out1108 :=
  (fastSearch_step 7 10 [0, 3, 5, 1, 4, 2, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 3, 5, 1, 4, 2, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next1108).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 5], [1], [4], [2], [6], [7]] :: ·)) checked1097)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [5], [1, 4], [2], [6], [7]] :: ·)) checked1098)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 5], [1, 4], [2], [6], [7]] :: ·)) checked1099)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [5], [1], [4], [2, 6], [7]] :: ·)) checked1093)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 5], [1], [4], [2, 6], [7]] :: ·)) checked1100)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [5], [1, 4], [2, 6], [7]] :: ·)) checked1101)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 5], [1, 4], [2, 6], [7]] :: ·)) checked1102)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 5], [1], [4], [2], [6, 7]] :: ·)) checked1103)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 5], [1], [4], [2, 6, 7]] :: ·)) checked1104)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [5], [1, 4], [2, 6, 7]] :: ·)) checked1105)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 5], [1, 4], [2, 6, 7]] :: ·)) checked1106)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 5], [1, 4], [2, 6, 7]] :: ·)) checked1107)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out1122 : List Schedule := [] ++ (out1110.map ([[3, 5], [0, 6], [1], [2], [4], [7]] :: ·) ++
  out1111.map ([[3, 5], [0], [6], [1, 2], [4], [7]] :: ·) ++
  out1112.map ([[3], [5], [0, 6], [1, 2], [4], [7]] :: ·) ++
  out1113.map ([[3, 5], [0], [6], [1], [2, 4], [7]] :: ·) ++
  out1114.map ([[3], [5], [0, 6], [1], [2, 4], [7]] :: ·) ++
  out1115.map ([[3], [5], [0], [6], [1, 2, 4], [7]] :: ·) ++
  out1116.map ([[3, 5], [0, 6], [1, 2, 4], [7]] :: ·) ++
  out1117.map ([[3, 5], [0, 6], [1, 2], [4, 7]] :: ·) ++
  out1118.map ([[3, 5], [0, 6], [1], [2, 4, 7]] :: ·) ++
  out1119.map ([[3, 5], [0], [6], [1, 2, 4, 7]] :: ·) ++
  out1120.map ([[3], [5], [0, 6], [1, 2, 4, 7]] :: ·) ++
  out1121.map ([[3, 5], [0, 6], [1, 2, 4, 7]] :: ·) ++ [])

theorem checked1122 : fastSearch 7 9 [3, 5, 0, 6, 1, 2, 4, 7] = out1122 :=
  (fastSearch_step 7 8 [3, 5, 0, 6, 1, 2, 4, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [3, 5, 0, 6, 1, 2, 4, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 8 (afterEvent e)).map (e :: ·)) next1122).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[3, 5], [0, 6], [1], [2], [4], [7]] :: ·)) checked1110)
      (congrArg₂ List.append (congrArg (List.map ([[3, 5], [0], [6], [1, 2], [4], [7]] :: ·)) checked1111)
      (congrArg₂ List.append (congrArg (List.map ([[3], [5], [0, 6], [1, 2], [4], [7]] :: ·)) checked1112)
      (congrArg₂ List.append (congrArg (List.map ([[3, 5], [0], [6], [1], [2, 4], [7]] :: ·)) checked1113)
      (congrArg₂ List.append (congrArg (List.map ([[3], [5], [0, 6], [1], [2, 4], [7]] :: ·)) checked1114)
      (congrArg₂ List.append (congrArg (List.map ([[3], [5], [0], [6], [1, 2, 4], [7]] :: ·)) checked1115)
      (congrArg₂ List.append (congrArg (List.map ([[3, 5], [0, 6], [1, 2, 4], [7]] :: ·)) checked1116)
      (congrArg₂ List.append (congrArg (List.map ([[3, 5], [0, 6], [1, 2], [4, 7]] :: ·)) checked1117)
      (congrArg₂ List.append (congrArg (List.map ([[3, 5], [0, 6], [1], [2, 4, 7]] :: ·)) checked1118)
      (congrArg₂ List.append (congrArg (List.map ([[3, 5], [0], [6], [1, 2, 4, 7]] :: ·)) checked1119)
      (congrArg₂ List.append (congrArg (List.map ([[3], [5], [0, 6], [1, 2, 4, 7]] :: ·)) checked1120)
      (congrArg₂ List.append (congrArg (List.map ([[3, 5], [0, 6], [1, 2, 4, 7]] :: ·)) checked1121)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out1126 : List Schedule := [] ++ (out1122.map ([[3], [0, 5], [1, 6], [2], [4], [7]] :: ·) ++
  out1123.map ([[3], [0, 5], [1], [6], [2, 4], [7]] :: ·) ++
  out1124.map ([[3], [0], [5], [1, 6], [2, 4], [7]] :: ·) ++
  out1125.map ([[3], [0, 5], [1, 6], [2, 4, 7]] :: ·) ++ [])

theorem checked1126 : fastSearch 7 10 [3, 0, 5, 1, 6, 2, 4, 7] = out1126 :=
  (fastSearch_step 7 9 [3, 0, 5, 1, 6, 2, 4, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [3, 0, 5, 1, 6, 2, 4, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 9 (afterEvent e)).map (e :: ·)) next1126).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 5], [1, 6], [2], [4], [7]] :: ·)) checked1122)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 5], [1], [6], [2, 4], [7]] :: ·)) checked1123)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0], [5], [1, 6], [2, 4], [7]] :: ·)) checked1124)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 5], [1, 6], [2, 4, 7]] :: ·)) checked1125)
      (rfl : ([] : List Schedule) = [])))))))

def out1128 : List Schedule := [] ++ (out1109.map ([[3], [0, 1, 5], [2], [6], [4], [7]] :: ·) ++
  out140.map ([[3], [0, 1], [5], [2, 6], [4], [7]] :: ·) ++
  out1126.map ([[3], [0], [1, 5], [2, 6], [4], [7]] :: ·) ++
  out1127.map ([[3], [0, 1, 5], [2], [6], [4, 7]] :: ·) ++ [])

theorem checked1128 : fastSearch 7 11 [3, 0, 1, 5, 2, 6, 4, 7] = out1128 :=
  (fastSearch_step 7 10 [3, 0, 1, 5, 2, 6, 4, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [3, 0, 1, 5, 2, 6, 4, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next1128).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 1, 5], [2], [6], [4], [7]] :: ·)) checked1109)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 1], [5], [2, 6], [4], [7]] :: ·)) checked140)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0], [1, 5], [2, 6], [4], [7]] :: ·)) checked1126)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 1, 5], [2], [6], [4, 7]] :: ·)) checked1127)
      (rfl : ([] : List Schedule) = [])))))))

def out1137 : List Schedule := [] ++ (out1129.map ([[0, 3, 5], [1], [2], [6], [4], [7]] :: ·) ++
  out978.map ([[0, 3], [5], [1, 2], [6], [4], [7]] :: ·) ++
  out1130.map ([[0], [3, 5], [1, 2], [6], [4], [7]] :: ·) ++
  out1126.map ([[0, 3], [5], [1], [2, 6], [4], [7]] :: ·) ++
  out1131.map ([[0], [3, 5], [1], [2, 6], [4], [7]] :: ·) ++
  out1132.map ([[0], [3], [5], [1, 2, 6], [4], [7]] :: ·) ++
  out1133.map ([[0, 3, 5], [1, 2, 6], [4], [7]] :: ·) ++
  out1134.map ([[0, 3, 5], [1], [2], [6], [4, 7]] :: ·) ++
  out1135.map ([[0], [3], [5], [1, 2, 6], [4, 7]] :: ·) ++
  out1136.map ([[0, 3, 5], [1, 2, 6], [4, 7]] :: ·) ++ [])

theorem checked1137 : fastSearch 7 11 [0, 3, 5, 1, 2, 6, 4, 7] = out1137 :=
  (fastSearch_step 7 10 [0, 3, 5, 1, 2, 6, 4, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 3, 5, 1, 2, 6, 4, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next1137).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 5], [1], [2], [6], [4], [7]] :: ·)) checked1129)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [5], [1, 2], [6], [4], [7]] :: ·)) checked978)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 5], [1, 2], [6], [4], [7]] :: ·)) checked1130)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [5], [1], [2, 6], [4], [7]] :: ·)) checked1126)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 5], [1], [2, 6], [4], [7]] :: ·)) checked1131)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [5], [1, 2, 6], [4], [7]] :: ·)) checked1132)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 5], [1, 2, 6], [4], [7]] :: ·)) checked1133)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 5], [1], [2], [6], [4, 7]] :: ·)) checked1134)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [5], [1, 2, 6], [4, 7]] :: ·)) checked1135)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 5], [1, 2, 6], [4, 7]] :: ·)) checked1136)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out1145 : List Schedule := [] ++ (out1091.map ([[0, 3], [1, 5], [2], [4], [6], [7]] :: ·) ++
  out1096.map ([[0, 3], [1], [5], [2, 4], [6], [7]] :: ·) ++
  out1108.map ([[0], [3], [1, 5], [2, 4], [6], [7]] :: ·) ++
  out1128.map ([[0, 3], [1], [5], [2], [4, 6], [7]] :: ·) ++
  out1137.map ([[0], [3], [1, 5], [2], [4, 6], [7]] :: ·) ++
  out1138.map ([[0], [3], [1], [5], [2, 4, 6], [7]] :: ·) ++
  out1139.map ([[0, 3], [1, 5], [2, 4, 6], [7]] :: ·) ++
  out1140.map ([[0, 3], [1, 5], [2, 4], [6, 7]] :: ·) ++
  out1141.map ([[0, 3], [1, 5], [2], [4, 6, 7]] :: ·) ++
  out1142.map ([[0, 3], [1], [5], [2, 4, 6, 7]] :: ·) ++
  out1143.map ([[0], [3], [1, 5], [2, 4, 6, 7]] :: ·) ++
  out1144.map ([[0, 3], [1, 5], [2, 4, 6, 7]] :: ·) ++ [])

theorem checked1145 : fastSearch 7 12 [0, 3, 1, 5, 2, 4, 6, 7] = out1145 :=
  (fastSearch_step 7 11 [0, 3, 1, 5, 2, 4, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 3, 1, 5, 2, 4, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 11 (afterEvent e)).map (e :: ·)) next1145).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1, 5], [2], [4], [6], [7]] :: ·)) checked1091)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1], [5], [2, 4], [6], [7]] :: ·)) checked1096)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1, 5], [2, 4], [6], [7]] :: ·)) checked1108)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1], [5], [2], [4, 6], [7]] :: ·)) checked1128)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1, 5], [2], [4, 6], [7]] :: ·)) checked1137)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1], [5], [2, 4, 6], [7]] :: ·)) checked1138)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1, 5], [2, 4, 6], [7]] :: ·)) checked1139)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1, 5], [2, 4], [6, 7]] :: ·)) checked1140)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1, 5], [2], [4, 6, 7]] :: ·)) checked1141)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1], [5], [2, 4, 6, 7]] :: ·)) checked1142)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1, 5], [2, 4, 6, 7]] :: ·)) checked1143)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1, 5], [2, 4, 6, 7]] :: ·)) checked1144)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out1155 : List Schedule := [] ++ (out1146.map ([[0, 3], [1, 2], [5], [6], [4], [7]] :: ·) ++
  out1128.map ([[0, 3], [1], [2, 5], [6], [4], [7]] :: ·) ++
  out1147.map ([[0], [3], [1, 2, 5], [6], [4], [7]] :: ·) ++
  out1148.map ([[0, 3], [1], [2], [5, 6], [4], [7]] :: ·) ++
  out983.map ([[0], [3], [1, 2], [5, 6], [4], [7]] :: ·) ++
  out1149.map ([[0], [3], [1], [2, 5, 6], [4], [7]] :: ·) ++
  out1150.map ([[0], [3], [1, 2, 5], [6], [4, 7]] :: ·) ++
  out1151.map ([[0, 3], [1, 2], [5, 6], [4, 7]] :: ·) ++
  out1152.map ([[0], [3], [1], [2, 5, 6], [4, 7]] :: ·) ++
  out1153.map ([[0], [3], [1, 2, 5, 6], [4, 7]] :: ·) ++
  out1154.map ([[0, 3], [1, 2, 5, 6], [4, 7]] :: ·) ++ [])

theorem checked1155 : fastSearch 7 12 [0, 3, 1, 2, 5, 6, 4, 7] = out1155 :=
  (fastSearch_step 7 11 [0, 3, 1, 2, 5, 6, 4, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 3, 1, 2, 5, 6, 4, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 11 (afterEvent e)).map (e :: ·)) next1155).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1, 2], [5], [6], [4], [7]] :: ·)) checked1146)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1], [2, 5], [6], [4], [7]] :: ·)) checked1128)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1, 2, 5], [6], [4], [7]] :: ·)) checked1147)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1], [2], [5, 6], [4], [7]] :: ·)) checked1148)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1, 2], [5, 6], [4], [7]] :: ·)) checked983)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1], [2, 5, 6], [4], [7]] :: ·)) checked1149)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1, 2, 5], [6], [4, 7]] :: ·)) checked1150)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1, 2], [5, 6], [4, 7]] :: ·)) checked1151)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1], [2, 5, 6], [4, 7]] :: ·)) checked1152)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1, 2, 5, 6], [4, 7]] :: ·)) checked1153)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1, 2, 5, 6], [4, 7]] :: ·)) checked1154)
      (rfl : ([] : List Schedule) = []))))))))))))))

def out1169 : List Schedule := [] ++ (out799.map ([[1], [0, 3, 5], [6], [2], [4], [7]] :: ·) ++
  out1157.map ([[1], [0, 3], [5, 6], [2], [4], [7]] :: ·) ++
  out1158.map ([[1], [0], [3, 5, 6], [2], [4], [7]] :: ·) ++
  out1159.map ([[1], [0, 3], [5], [6], [2, 4], [7]] :: ·) ++
  out1160.map ([[1], [0], [3, 5], [6], [2, 4], [7]] :: ·) ++
  out1161.map ([[1], [0], [3], [5, 6], [2, 4], [7]] :: ·) ++
  out1162.map ([[1], [0, 3, 5], [6], [2], [4, 7]] :: ·) ++
  out1163.map ([[1], [0], [3, 5, 6], [2], [4, 7]] :: ·) ++
  out1164.map ([[1], [0, 3, 5, 6], [2], [4, 7]] :: ·) ++
  out1165.map ([[1], [0, 3, 5], [6], [2, 4, 7]] :: ·) ++
  out1166.map ([[1], [0, 3], [5, 6], [2, 4, 7]] :: ·) ++
  out1167.map ([[1], [0], [3, 5, 6], [2, 4, 7]] :: ·) ++
  out1168.map ([[1], [0, 3, 5, 6], [2, 4, 7]] :: ·) ++ [])

theorem checked1169 : fastSearch 7 11 [1, 0, 3, 5, 6, 2, 4, 7] = out1169 :=
  (fastSearch_step 7 10 [1, 0, 3, 5, 6, 2, 4, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 3, 5, 6, 2, 4, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next1169).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3, 5], [6], [2], [4], [7]] :: ·)) checked799)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3], [5, 6], [2], [4], [7]] :: ·)) checked1157)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [3, 5, 6], [2], [4], [7]] :: ·)) checked1158)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3], [5], [6], [2, 4], [7]] :: ·)) checked1159)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [3, 5], [6], [2, 4], [7]] :: ·)) checked1160)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [3], [5, 6], [2, 4], [7]] :: ·)) checked1161)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3, 5], [6], [2], [4, 7]] :: ·)) checked1162)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [3, 5, 6], [2], [4, 7]] :: ·)) checked1163)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3, 5, 6], [2], [4, 7]] :: ·)) checked1164)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3, 5], [6], [2, 4, 7]] :: ·)) checked1165)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3], [5, 6], [2, 4, 7]] :: ·)) checked1166)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [3, 5, 6], [2, 4, 7]] :: ·)) checked1167)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3, 5, 6], [2, 4, 7]] :: ·)) checked1168)
      (rfl : ([] : List Schedule) = []))))))))))))))))

end MarkedDeterminantCoverage7
