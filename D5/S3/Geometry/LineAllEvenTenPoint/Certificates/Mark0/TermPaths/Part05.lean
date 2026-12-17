/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/TermPaths/Part05
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/TermPaths/Part05.checked956
   digest: Combine exact sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.TermPaths.Part04

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

def out956 : List Schedule := [] ++ (out952.map ([[0], [1, 4], [3, 6], [2], [7], [5]] :: ·) ++
  out953.map ([[0], [1, 4], [3], [6], [2, 7], [5]] :: ·) ++
  out954.map ([[0], [1], [4], [3, 6], [2, 7], [5]] :: ·) ++
  out955.map ([[0, 1, 4], [3, 6], [2, 7], [5]] :: ·) ++ [])

theorem checked956 : fastSearch 0 11 [0, 1, 4, 3, 6, 2, 7, 5] = out956 :=
  (fastSearch_step 0 10 [0, 1, 4, 3, 6, 2, 7, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 4, 3, 6, 2, 7, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next956).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4], [3, 6], [2], [7], [5]] :: ·)) checked952)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4], [3], [6], [2, 7], [5]] :: ·)) checked953)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4], [3, 6], [2, 7], [5]] :: ·)) checked954)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [3, 6], [2, 7], [5]] :: ·)) checked955)
      (rfl : ([] : List Schedule) = [])))))))

def out965 : List Schedule := [] ++ (out231.map ([[0], [1, 3, 4], [2], [6], [7], [5]] :: ·) ++
  out896.map ([[0], [1, 3], [4], [2, 6], [7], [5]] :: ·) ++
  out956.map ([[0], [1], [3, 4], [2, 6], [7], [5]] :: ·) ++
  out957.map ([[0, 1, 3, 4], [2, 6], [7], [5]] :: ·) ++
  out945.map ([[0], [1, 3], [4], [2], [6, 7], [5]] :: ·) ++
  out958.map ([[0], [1], [3, 4], [2], [6, 7], [5]] :: ·) ++
  out959.map ([[0, 1, 3, 4], [2], [6, 7], [5]] :: ·) ++
  out960.map ([[0], [1], [3], [4], [2, 6, 7], [5]] :: ·) ++
  out961.map ([[0, 1], [3], [4], [2, 6, 7], [5]] :: ·) ++
  out962.map ([[0, 1, 3], [4], [2, 6, 7], [5]] :: ·) ++
  out963.map ([[0], [1, 3, 4], [2, 6, 7], [5]] :: ·) ++
  out964.map ([[0, 1, 3, 4], [2, 6, 7], [5]] :: ·) ++ [])

theorem checked965 : fastSearch 0 12 [0, 1, 3, 4, 2, 6, 7, 5] = out965 :=
  (fastSearch_step 0 11 [0, 1, 3, 4, 2, 6, 7, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 3, 4, 2, 6, 7, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 11 (afterEvent e)).map (e :: ·)) next965).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3, 4], [2], [6], [7], [5]] :: ·)) checked231)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3], [4], [2, 6], [7], [5]] :: ·)) checked896)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3, 4], [2, 6], [7], [5]] :: ·)) checked956)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3, 4], [2, 6], [7], [5]] :: ·)) checked957)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3], [4], [2], [6, 7], [5]] :: ·)) checked945)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3, 4], [2], [6, 7], [5]] :: ·)) checked958)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3, 4], [2], [6, 7], [5]] :: ·)) checked959)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3], [4], [2, 6, 7], [5]] :: ·)) checked960)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [3], [4], [2, 6, 7], [5]] :: ·)) checked961)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [4], [2, 6, 7], [5]] :: ·)) checked962)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3, 4], [2, 6, 7], [5]] :: ·)) checked963)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3, 4], [2, 6, 7], [5]] :: ·)) checked964)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out976 : List Schedule := [] ++ (out967.map ([[0], [3], [1, 2, 6], [7], [4], [5]] :: ·) ++
  out968.map ([[0, 3], [1, 2, 6], [7], [4], [5]] :: ·) ++
  out800.map ([[0], [3], [1, 2], [6, 7], [4], [5]] :: ·) ++
  out969.map ([[0], [3], [1], [2, 6, 7], [4], [5]] :: ·) ++
  out970.map ([[0, 3], [1], [2, 6, 7], [4], [5]] :: ·) ++
  out971.map ([[0, 3], [1, 2, 6, 7], [4], [5]] :: ·) ++
  out804.map ([[0], [3], [1, 2], [6], [7], [4, 5]] :: ·) ++
  out972.map ([[0], [3], [1], [2, 6], [7], [4, 5]] :: ·) ++
  out973.map ([[0], [3], [1], [2], [6, 7], [4, 5]] :: ·) ++
  out974.map ([[0, 3], [1, 2], [6, 7], [4, 5]] :: ·) ++
  out975.map ([[0, 3], [1, 2, 6, 7], [4, 5]] :: ·) ++ [])

theorem checked976 : fastSearch 0 11 [0, 3, 1, 2, 6, 7, 4, 5] = out976 :=
  (fastSearch_step 0 10 [0, 3, 1, 2, 6, 7, 4, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 3, 1, 2, 6, 7, 4, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next976).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1, 2, 6], [7], [4], [5]] :: ·)) checked967)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1, 2, 6], [7], [4], [5]] :: ·)) checked968)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1, 2], [6, 7], [4], [5]] :: ·)) checked800)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1], [2, 6, 7], [4], [5]] :: ·)) checked969)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1], [2, 6, 7], [4], [5]] :: ·)) checked970)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1, 2, 6, 7], [4], [5]] :: ·)) checked971)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1, 2], [6], [7], [4, 5]] :: ·)) checked804)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1], [2, 6], [7], [4, 5]] :: ·)) checked972)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1], [2], [6, 7], [4, 5]] :: ·)) checked973)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1, 2], [6, 7], [4, 5]] :: ·)) checked974)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1, 2, 6, 7], [4, 5]] :: ·)) checked975)
      (rfl : ([] : List Schedule) = []))))))))))))))

def out987 : List Schedule := [] ++ (out978.map ([[0], [3], [1, 6, 7], [2], [4], [5]] :: ·) ++
  out979.map ([[0, 3], [1, 6, 7], [2], [4], [5]] :: ·) ++
  out980.map ([[0], [3], [1, 6], [7], [2, 4], [5]] :: ·) ++
  out981.map ([[0], [3], [1], [6, 7], [2, 4], [5]] :: ·) ++
  out914.map ([[0], [3], [1, 6], [7], [2], [4, 5]] :: ·) ++
  out982.map ([[0], [3], [1], [6, 7], [2], [4, 5]] :: ·) ++
  out983.map ([[0], [3], [1], [6], [7], [2, 4, 5]] :: ·) ++
  out984.map ([[0, 3], [1], [6], [7], [2, 4, 5]] :: ·) ++
  out985.map ([[0], [3], [1, 6, 7], [2, 4, 5]] :: ·) ++
  out986.map ([[0, 3], [1, 6, 7], [2, 4, 5]] :: ·) ++ [])

theorem checked987 : fastSearch 0 10 [0, 3, 1, 6, 7, 2, 4, 5] = out987 :=
  (fastSearch_step 0 9 [0, 3, 1, 6, 7, 2, 4, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 3, 1, 6, 7, 2, 4, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 9 (afterEvent e)).map (e :: ·)) next987).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1, 6, 7], [2], [4], [5]] :: ·)) checked978)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1, 6, 7], [2], [4], [5]] :: ·)) checked979)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1, 6], [7], [2, 4], [5]] :: ·)) checked980)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1], [6, 7], [2, 4], [5]] :: ·)) checked981)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1, 6], [7], [2], [4, 5]] :: ·)) checked914)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1], [6, 7], [2], [4, 5]] :: ·)) checked982)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1], [6], [7], [2, 4, 5]] :: ·)) checked983)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1], [6], [7], [2, 4, 5]] :: ·)) checked984)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1, 6, 7], [2, 4, 5]] :: ·)) checked985)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1, 6, 7], [2, 4, 5]] :: ·)) checked986)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out1000 : List Schedule := [] ++ (out988.map ([[0], [1, 6], [3, 7], [2], [4], [5]] :: ·) ++
  out989.map ([[0], [1, 6], [3], [7], [2, 4], [5]] :: ·) ++
  out990.map ([[0], [1], [6], [3, 7], [2, 4], [5]] :: ·) ++
  out991.map ([[0, 1, 6], [3, 7], [2, 4], [5]] :: ·) ++
  out992.map ([[0], [1, 6], [3], [7], [2], [4, 5]] :: ·) ++
  out993.map ([[0], [1], [6], [3, 7], [2], [4, 5]] :: ·) ++
  out994.map ([[0, 1, 6], [3, 7], [2], [4, 5]] :: ·) ++
  out995.map ([[0], [1], [6], [3], [7], [2, 4, 5]] :: ·) ++
  out996.map ([[0, 1], [6], [3], [7], [2, 4, 5]] :: ·) ++
  out997.map ([[0, 1, 6], [3], [7], [2, 4, 5]] :: ·) ++
  out998.map ([[0], [1, 6], [3, 7], [2, 4, 5]] :: ·) ++
  out999.map ([[0, 1, 6], [3, 7], [2, 4, 5]] :: ·) ++ [])

theorem checked1000 : fastSearch 0 10 [0, 1, 6, 3, 7, 2, 4, 5] = out1000 :=
  (fastSearch_step 0 9 [0, 1, 6, 3, 7, 2, 4, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 6, 3, 7, 2, 4, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 9 (afterEvent e)).map (e :: ·)) next1000).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 6], [3, 7], [2], [4], [5]] :: ·)) checked988)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 6], [3], [7], [2, 4], [5]] :: ·)) checked989)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [6], [3, 7], [2, 4], [5]] :: ·)) checked990)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 6], [3, 7], [2, 4], [5]] :: ·)) checked991)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 6], [3], [7], [2], [4, 5]] :: ·)) checked992)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [6], [3, 7], [2], [4, 5]] :: ·)) checked993)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 6], [3, 7], [2], [4, 5]] :: ·)) checked994)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [6], [3], [7], [2, 4, 5]] :: ·)) checked995)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [6], [3], [7], [2, 4, 5]] :: ·)) checked996)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 6], [3], [7], [2, 4, 5]] :: ·)) checked997)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 6], [3, 7], [2, 4, 5]] :: ·)) checked998)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 6], [3, 7], [2, 4, 5]] :: ·)) checked999)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out1009 : List Schedule := [] ++ (out977.map ([[0], [1, 3, 6], [2], [7], [4], [5]] :: ·) ++
  out987.map ([[0], [1, 3], [6], [2, 7], [4], [5]] :: ·) ++
  out1000.map ([[0], [1], [3, 6], [2, 7], [4], [5]] :: ·) ++
  out1001.map ([[0, 1, 3, 6], [2, 7], [4], [5]] :: ·) ++
  out972.map ([[0], [1, 3], [6], [2], [7], [4, 5]] :: ·) ++
  out1002.map ([[0], [1], [3, 6], [2], [7], [4, 5]] :: ·) ++
  out1003.map ([[0, 1, 3, 6], [2], [7], [4, 5]] :: ·) ++
  out1004.map ([[0], [1], [3], [6], [2, 7], [4, 5]] :: ·) ++
  out1005.map ([[0, 1, 3], [6], [2, 7], [4, 5]] :: ·) ++
  out1006.map ([[0, 1], [3, 6], [2, 7], [4, 5]] :: ·) ++
  out1007.map ([[0], [1, 3, 6], [2, 7], [4, 5]] :: ·) ++
  out1008.map ([[0, 1, 3, 6], [2, 7], [4, 5]] :: ·) ++ [])

theorem checked1009 : fastSearch 0 11 [0, 1, 3, 6, 2, 7, 4, 5] = out1009 :=
  (fastSearch_step 0 10 [0, 1, 3, 6, 2, 7, 4, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 3, 6, 2, 7, 4, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next1009).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3, 6], [2], [7], [4], [5]] :: ·)) checked977)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3], [6], [2, 7], [4], [5]] :: ·)) checked987)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3, 6], [2, 7], [4], [5]] :: ·)) checked1000)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3, 6], [2, 7], [4], [5]] :: ·)) checked1001)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3], [6], [2], [7], [4, 5]] :: ·)) checked972)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3, 6], [2], [7], [4, 5]] :: ·)) checked1002)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3, 6], [2], [7], [4, 5]] :: ·)) checked1003)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3], [6], [2, 7], [4, 5]] :: ·)) checked1004)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [6], [2, 7], [4, 5]] :: ·)) checked1005)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [3, 6], [2, 7], [4, 5]] :: ·)) checked1006)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3, 6], [2, 7], [4, 5]] :: ·)) checked1007)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3, 6], [2, 7], [4, 5]] :: ·)) checked1008)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out1011 : List Schedule := [] ++ (out921.map ([[0], [1, 3], [2, 6], [4], [7], [5]] :: ·) ++
  out976.map ([[0], [1, 3], [2], [6], [4, 7], [5]] :: ·) ++
  out1009.map ([[0], [1], [3], [2, 6], [4, 7], [5]] :: ·) ++
  out1010.map ([[0, 1, 3], [2, 6], [4, 7], [5]] :: ·) ++ [])

theorem checked1011 : fastSearch 0 12 [0, 1, 3, 2, 6, 4, 7, 5] = out1011 :=
  (fastSearch_step 0 11 [0, 1, 3, 2, 6, 4, 7, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 3, 2, 6, 4, 7, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 11 (afterEvent e)).map (e :: ·)) next1011).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3], [2, 6], [4], [7], [5]] :: ·)) checked921)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3], [2], [6], [4, 7], [5]] :: ·)) checked976)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3], [2, 6], [4, 7], [5]] :: ·)) checked1009)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [2, 6], [4, 7], [5]] :: ·)) checked1010)
      (rfl : ([] : List Schedule) = [])))))))

def out1015 : List Schedule := [] ++ (out898.map ([[0], [1, 3], [2, 4], [6], [5], [7]] :: ·) ++
  out926.map ([[0], [1, 3], [2], [4, 6], [5], [7]] :: ·) ++
  out939.map ([[0], [1], [3], [2, 4, 6], [5], [7]] :: ·) ++
  out940.map ([[0, 1], [3], [2, 4, 6], [5], [7]] :: ·) ++
  out941.map ([[0, 1, 3], [2, 4, 6], [5], [7]] :: ·) ++
  out951.map ([[0], [1, 3], [2], [4], [6], [5, 7]] :: ·) ++
  out965.map ([[0], [1], [3], [2, 4], [6], [5, 7]] :: ·) ++
  out966.map ([[0, 1, 3], [2, 4], [6], [5, 7]] :: ·) ++
  out1011.map ([[0], [1], [3], [2], [4, 6], [5, 7]] :: ·) ++
  out1012.map ([[0, 1, 3], [2], [4, 6], [5, 7]] :: ·) ++
  out1013.map ([[0], [1, 3], [2, 4, 6], [5, 7]] :: ·) ++
  out1014.map ([[0, 1, 3], [2, 4, 6], [5, 7]] :: ·) ++ [])

theorem checked1015 : fastSearch 0 13 [0, 1, 3, 2, 4, 6, 5, 7] = out1015 :=
  (fastSearch_step 0 12 [0, 1, 3, 2, 4, 6, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 3, 2, 4, 6, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 12 (afterEvent e)).map (e :: ·)) next1015).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3], [2, 4], [6], [5], [7]] :: ·)) checked898)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3], [2], [4, 6], [5], [7]] :: ·)) checked926)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3], [2, 4, 6], [5], [7]] :: ·)) checked939)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [3], [2, 4, 6], [5], [7]] :: ·)) checked940)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [2, 4, 6], [5], [7]] :: ·)) checked941)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3], [2], [4], [6], [5, 7]] :: ·)) checked951)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3], [2, 4], [6], [5, 7]] :: ·)) checked965)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [2, 4], [6], [5, 7]] :: ·)) checked966)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3], [2], [4, 6], [5, 7]] :: ·)) checked1011)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [2], [4, 6], [5, 7]] :: ·)) checked1012)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3], [2, 4, 6], [5, 7]] :: ·)) checked1013)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [2, 4, 6], [5, 7]] :: ·)) checked1014)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out1020 : List Schedule := [] ++ (out1017.map ([[0], [4], [2], [1, 3, 6], [5], [7]] :: ·) ++
  out1018.map ([[0, 4], [2], [1, 3, 6], [5], [7]] :: ·) ++
  out702.map ([[0], [4], [2], [1, 3], [6], [5, 7]] :: ·) ++
  out1019.map ([[0], [4], [2], [1], [3, 6], [5, 7]] :: ·) ++ [])

theorem checked1020 : fastSearch 0 12 [0, 4, 2, 1, 3, 6, 5, 7] = out1020 :=
  (fastSearch_step 0 11 [0, 4, 2, 1, 3, 6, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 4, 2, 1, 3, 6, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 11 (afterEvent e)).map (e :: ·)) next1020).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [2], [1, 3, 6], [5], [7]] :: ·)) checked1017)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [2], [1, 3, 6], [5], [7]] :: ·)) checked1018)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [2], [1, 3], [6], [5, 7]] :: ·)) checked702)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [2], [1], [3, 6], [5, 7]] :: ·)) checked1019)
      (rfl : ([] : List Schedule) = [])))))))

def out1025 : List Schedule := [] ++ (out114.map ([[0], [2, 4], [1, 6], [5], [3], [7]] :: ·) ++
  out58.map ([[0], [2, 4], [1], [6], [5], [3, 7]] :: ·) ++
  out1023.map ([[0], [2], [4], [1, 6], [5], [3, 7]] :: ·) ++
  out1024.map ([[0, 2, 4], [1, 6], [5], [3, 7]] :: ·) ++ [])

theorem checked1025 : fastSearch 0 11 [0, 2, 4, 1, 6, 5, 3, 7] = out1025 :=
  (fastSearch_step 0 10 [0, 2, 4, 1, 6, 5, 3, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 4, 1, 6, 5, 3, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next1025).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 4], [1, 6], [5], [3], [7]] :: ·)) checked114)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 4], [1], [6], [5], [3, 7]] :: ·)) checked58)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [4], [1, 6], [5], [3, 7]] :: ·)) checked1023)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 4], [1, 6], [5], [3, 7]] :: ·)) checked1024)
      (rfl : ([] : List Schedule) = [])))))))

def out1037 : List Schedule := [] ++ (out1027.map ([[0], [2, 6], [1, 4], [7], [3], [5]] :: ·) ++
  out813.map ([[0], [2, 6], [1], [4, 7], [3], [5]] :: ·) ++
  out1028.map ([[0], [2], [6], [1, 4, 7], [3], [5]] :: ·) ++
  out1029.map ([[0, 2], [6], [1, 4, 7], [3], [5]] :: ·) ++
  out1030.map ([[0, 2, 6], [1, 4, 7], [3], [5]] :: ·) ++
  out1031.map ([[0], [2, 6], [1], [4], [7], [3, 5]] :: ·) ++
  out143.map ([[0], [2], [6], [1, 4], [7], [3, 5]] :: ·) ++
  out1032.map ([[0, 2, 6], [1, 4], [7], [3, 5]] :: ·) ++
  out1033.map ([[0], [2], [6], [1], [4, 7], [3, 5]] :: ·) ++
  out1034.map ([[0, 2, 6], [1], [4, 7], [3, 5]] :: ·) ++
  out1035.map ([[0], [2, 6], [1, 4, 7], [3, 5]] :: ·) ++
  out1036.map ([[0, 2, 6], [1, 4, 7], [3, 5]] :: ·) ++ [])

theorem checked1037 : fastSearch 0 10 [0, 2, 6, 1, 4, 7, 3, 5] = out1037 :=
  (fastSearch_step 0 9 [0, 2, 6, 1, 4, 7, 3, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 6, 1, 4, 7, 3, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 9 (afterEvent e)).map (e :: ·)) next1037).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 6], [1, 4], [7], [3], [5]] :: ·)) checked1027)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 6], [1], [4, 7], [3], [5]] :: ·)) checked813)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [6], [1, 4, 7], [3], [5]] :: ·)) checked1028)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [6], [1, 4, 7], [3], [5]] :: ·)) checked1029)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 6], [1, 4, 7], [3], [5]] :: ·)) checked1030)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 6], [1], [4], [7], [3, 5]] :: ·)) checked1031)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [6], [1, 4], [7], [3, 5]] :: ·)) checked143)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 6], [1, 4], [7], [3, 5]] :: ·)) checked1032)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [6], [1], [4, 7], [3, 5]] :: ·)) checked1033)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 6], [1], [4, 7], [3, 5]] :: ·)) checked1034)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 6], [1, 4, 7], [3, 5]] :: ·)) checked1035)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 6], [1, 4, 7], [3, 5]] :: ·)) checked1036)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out1038 : List Schedule := [] ++ (out1037.map ([[0], [2], [1, 6], [4], [3, 7], [5]] :: ·) ++ [])

theorem checked1038 : fastSearch 0 11 [0, 2, 1, 6, 4, 3, 7, 5] = out1038 :=
  (fastSearch_step 0 10 [0, 2, 1, 6, 4, 3, 7, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 1, 6, 4, 3, 7, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next1038).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 6], [4], [3, 7], [5]] :: ·)) checked1037)
      (rfl : ([] : List Schedule) = []))))

def out1043 : List Schedule := [] ++ (out1021.map ([[0], [2], [1, 4, 6], [3], [5], [7]] :: ·) ++
  out1022.map ([[0, 2], [1, 4, 6], [3], [5], [7]] :: ·) ++
  out1025.map ([[0], [2], [1, 4], [6], [3, 5], [7]] :: ·) ++
  out1026.map ([[0], [2], [1], [4, 6], [3, 5], [7]] :: ·) ++
  out152.map ([[0], [2], [1, 4], [6], [3], [5, 7]] :: ·) ++
  out1038.map ([[0], [2], [1], [4, 6], [3], [5, 7]] :: ·) ++
  out1039.map ([[0], [2], [1], [4], [6], [3, 5, 7]] :: ·) ++
  out1040.map ([[0, 2], [1], [4], [6], [3, 5, 7]] :: ·) ++
  out1041.map ([[0], [2], [1, 4, 6], [3, 5, 7]] :: ·) ++
  out1042.map ([[0, 2], [1, 4, 6], [3, 5, 7]] :: ·) ++ [])

theorem checked1043 : fastSearch 0 12 [0, 2, 1, 4, 6, 3, 5, 7] = out1043 :=
  (fastSearch_step 0 11 [0, 2, 1, 4, 6, 3, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 1, 4, 6, 3, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 11 (afterEvent e)).map (e :: ·)) next1043).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 4, 6], [3], [5], [7]] :: ·)) checked1021)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1, 4, 6], [3], [5], [7]] :: ·)) checked1022)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 4], [6], [3, 5], [7]] :: ·)) checked1025)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1], [4, 6], [3, 5], [7]] :: ·)) checked1026)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 4], [6], [3], [5, 7]] :: ·)) checked152)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1], [4, 6], [3], [5, 7]] :: ·)) checked1038)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1], [4], [6], [3, 5, 7]] :: ·)) checked1039)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1], [4], [6], [3, 5, 7]] :: ·)) checked1040)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 4, 6], [3, 5, 7]] :: ·)) checked1041)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1, 4, 6], [3, 5, 7]] :: ·)) checked1042)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out1055 : List Schedule := [] ++ (out1045.map ([[0], [4, 6], [1, 2], [5], [3], [7]] :: ·) ++
  out1046.map ([[0], [4, 6], [1], [2, 5], [3], [7]] :: ·) ++
  out61.map ([[0], [4], [6], [1, 2, 5], [3], [7]] :: ·) ++
  out62.map ([[0, 4], [6], [1, 2, 5], [3], [7]] :: ·) ++
  out1047.map ([[0, 4, 6], [1, 2, 5], [3], [7]] :: ·) ++
  out1048.map ([[0], [4, 6], [1], [2], [5], [3, 7]] :: ·) ++
  out1049.map ([[0], [4], [6], [1, 2], [5], [3, 7]] :: ·) ++
  out1050.map ([[0, 4, 6], [1, 2], [5], [3, 7]] :: ·) ++
  out1051.map ([[0], [4], [6], [1], [2, 5], [3, 7]] :: ·) ++
  out1052.map ([[0, 4, 6], [1], [2, 5], [3, 7]] :: ·) ++
  out1053.map ([[0], [4, 6], [1, 2, 5], [3, 7]] :: ·) ++
  out1054.map ([[0, 4, 6], [1, 2, 5], [3, 7]] :: ·) ++ [])

theorem checked1055 : fastSearch 0 10 [0, 4, 6, 1, 2, 5, 3, 7] = out1055 :=
  (fastSearch_step 0 9 [0, 4, 6, 1, 2, 5, 3, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 4, 6, 1, 2, 5, 3, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 9 (afterEvent e)).map (e :: ·)) next1055).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4, 6], [1, 2], [5], [3], [7]] :: ·)) checked1045)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4, 6], [1], [2, 5], [3], [7]] :: ·)) checked1046)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [6], [1, 2, 5], [3], [7]] :: ·)) checked61)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [6], [1, 2, 5], [3], [7]] :: ·)) checked62)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4, 6], [1, 2, 5], [3], [7]] :: ·)) checked1047)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4, 6], [1], [2], [5], [3, 7]] :: ·)) checked1048)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [6], [1, 2], [5], [3, 7]] :: ·)) checked1049)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4, 6], [1, 2], [5], [3, 7]] :: ·)) checked1050)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [6], [1], [2, 5], [3, 7]] :: ·)) checked1051)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4, 6], [1], [2, 5], [3, 7]] :: ·)) checked1052)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4, 6], [1, 2, 5], [3, 7]] :: ·)) checked1053)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4, 6], [1, 2, 5], [3, 7]] :: ·)) checked1054)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out1071 : List Schedule := [] ++ (out1058.map ([[0], [4, 6], [1, 2], [3], [7], [5]] :: ·) ++
  out1059.map ([[0], [4, 6], [1], [2, 3], [7], [5]] :: ·) ++
  out1060.map ([[0], [4], [6], [1, 2, 3], [7], [5]] :: ·) ++
  out1061.map ([[0, 4], [6], [1, 2, 3], [7], [5]] :: ·) ++
  out1062.map ([[0, 4, 6], [1, 2, 3], [7], [5]] :: ·) ++
  out1063.map ([[0], [4, 6], [1], [2], [3, 7], [5]] :: ·) ++
  out1064.map ([[0], [4], [6], [1, 2], [3, 7], [5]] :: ·) ++
  out1065.map ([[0, 4, 6], [1, 2], [3, 7], [5]] :: ·) ++
  out1066.map ([[0], [4], [6], [1], [2, 3, 7], [5]] :: ·) ++
  out1067.map ([[0, 4], [6], [1], [2, 3, 7], [5]] :: ·) ++
  out1068.map ([[0, 4, 6], [1], [2, 3, 7], [5]] :: ·) ++
  out1069.map ([[0, 4], [6], [1, 2, 3, 7], [5]] :: ·) ++
  out1070.map ([[0, 4, 6], [1, 2, 3, 7], [5]] :: ·) ++ [])

theorem checked1071 : fastSearch 0 10 [0, 4, 6, 1, 2, 3, 7, 5] = out1071 :=
  (fastSearch_step 0 9 [0, 4, 6, 1, 2, 3, 7, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 4, 6, 1, 2, 3, 7, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 9 (afterEvent e)).map (e :: ·)) next1071).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4, 6], [1, 2], [3], [7], [5]] :: ·)) checked1058)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4, 6], [1], [2, 3], [7], [5]] :: ·)) checked1059)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [6], [1, 2, 3], [7], [5]] :: ·)) checked1060)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [6], [1, 2, 3], [7], [5]] :: ·)) checked1061)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4, 6], [1, 2, 3], [7], [5]] :: ·)) checked1062)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4, 6], [1], [2], [3, 7], [5]] :: ·)) checked1063)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [6], [1, 2], [3, 7], [5]] :: ·)) checked1064)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4, 6], [1, 2], [3, 7], [5]] :: ·)) checked1065)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [6], [1], [2, 3, 7], [5]] :: ·)) checked1066)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [6], [1], [2, 3, 7], [5]] :: ·)) checked1067)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4, 6], [1], [2, 3, 7], [5]] :: ·)) checked1068)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [6], [1, 2, 3, 7], [5]] :: ·)) checked1069)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4, 6], [1, 2, 3, 7], [5]] :: ·)) checked1070)
      (rfl : ([] : List Schedule) = []))))))))))))))))

def out1077 : List Schedule := [] ++ (out1044.map ([[0], [4], [1, 6], [2, 3], [5], [7]] :: ·) ++
  out1055.map ([[0], [4], [1, 6], [2], [3, 5], [7]] :: ·) ++
  out1056.map ([[0], [4], [1], [6], [2, 3, 5], [7]] :: ·) ++
  out1057.map ([[0, 4], [1], [6], [2, 3, 5], [7]] :: ·) ++
  out1071.map ([[0], [4], [1, 6], [2], [3], [5, 7]] :: ·) ++
  out952.map ([[0], [4], [1], [6], [2, 3], [5, 7]] :: ·) ++
  out1072.map ([[0, 4], [1, 6], [2, 3], [5, 7]] :: ·) ++
  out1073.map ([[0], [4], [1], [6], [2], [3, 5, 7]] :: ·) ++
  out1074.map ([[0, 4], [1], [6], [2], [3, 5, 7]] :: ·) ++
  out1075.map ([[0, 4], [1], [6], [2, 3, 5, 7]] :: ·) ++
  out1076.map ([[0, 4], [1, 6], [2, 3, 5, 7]] :: ·) ++ [])

theorem checked1077 : fastSearch 0 11 [0, 4, 1, 6, 2, 3, 5, 7] = out1077 :=
  (fastSearch_step 0 10 [0, 4, 1, 6, 2, 3, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 4, 1, 6, 2, 3, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next1077).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [1, 6], [2, 3], [5], [7]] :: ·)) checked1044)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [1, 6], [2], [3, 5], [7]] :: ·)) checked1055)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [1], [6], [2, 3, 5], [7]] :: ·)) checked1056)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [1], [6], [2, 3, 5], [7]] :: ·)) checked1057)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [1, 6], [2], [3], [5, 7]] :: ·)) checked1071)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [1], [6], [2, 3], [5, 7]] :: ·)) checked952)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [1, 6], [2, 3], [5, 7]] :: ·)) checked1072)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [1], [6], [2], [3, 5, 7]] :: ·)) checked1073)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [1], [6], [2], [3, 5, 7]] :: ·)) checked1074)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [1], [6], [2, 3, 5, 7]] :: ·)) checked1075)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [1, 6], [2, 3, 5, 7]] :: ·)) checked1076)
      (rfl : ([] : List Schedule) = []))))))))))))))

def out1081 : List Schedule := [] ++ (out1078.map ([[0], [4], [1, 2, 6], [5], [3], [7]] :: ·) ++
  out1079.map ([[0, 4], [1, 2, 6], [5], [3], [7]] :: ·) ++
  out58.map ([[0], [4], [1, 2], [6], [5], [3, 7]] :: ·) ++
  out1080.map ([[0], [4], [1], [2, 6], [5], [3, 7]] :: ·) ++ [])

theorem checked1081 : fastSearch 0 11 [0, 4, 1, 2, 6, 5, 3, 7] = out1081 :=
  (fastSearch_step 0 10 [0, 4, 1, 2, 6, 5, 3, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 4, 1, 2, 6, 5, 3, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next1081).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [1, 2, 6], [5], [3], [7]] :: ·)) checked1078)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [1, 2, 6], [5], [3], [7]] :: ·)) checked1079)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [1, 2], [6], [5], [3, 7]] :: ·)) checked58)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [1], [2, 6], [5], [3, 7]] :: ·)) checked1080)
      (rfl : ([] : List Schedule) = [])))))))

def out1093 : List Schedule := [] ++ (out1082.map ([[0], [1, 4, 6], [2], [5], [3], [7]] :: ·) ++
  out1083.map ([[0], [1, 4], [6], [2, 5], [3], [7]] :: ·) ++
  out1084.map ([[0], [1], [4, 6], [2, 5], [3], [7]] :: ·) ++
  out1085.map ([[0, 1, 4, 6], [2, 5], [3], [7]] :: ·) ++
  out1080.map ([[0], [1, 4], [6], [2], [5], [3, 7]] :: ·) ++
  out1086.map ([[0], [1], [4, 6], [2], [5], [3, 7]] :: ·) ++
  out1087.map ([[0, 1, 4, 6], [2], [5], [3, 7]] :: ·) ++
  out1088.map ([[0], [1], [4], [6], [2, 5], [3, 7]] :: ·) ++
  out1089.map ([[0, 1, 4], [6], [2, 5], [3, 7]] :: ·) ++
  out1090.map ([[0, 1], [4, 6], [2, 5], [3, 7]] :: ·) ++
  out1091.map ([[0], [1, 4, 6], [2, 5], [3, 7]] :: ·) ++
  out1092.map ([[0, 1, 4, 6], [2, 5], [3, 7]] :: ·) ++ [])

theorem checked1093 : fastSearch 0 11 [0, 1, 4, 6, 2, 5, 3, 7] = out1093 :=
  (fastSearch_step 0 10 [0, 1, 4, 6, 2, 5, 3, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 4, 6, 2, 5, 3, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next1093).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4, 6], [2], [5], [3], [7]] :: ·)) checked1082)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4], [6], [2, 5], [3], [7]] :: ·)) checked1083)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4, 6], [2, 5], [3], [7]] :: ·)) checked1084)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4, 6], [2, 5], [3], [7]] :: ·)) checked1085)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4], [6], [2], [5], [3, 7]] :: ·)) checked1080)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4, 6], [2], [5], [3, 7]] :: ·)) checked1086)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4, 6], [2], [5], [3, 7]] :: ·)) checked1087)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4], [6], [2, 5], [3, 7]] :: ·)) checked1088)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [6], [2, 5], [3, 7]] :: ·)) checked1089)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [4, 6], [2, 5], [3, 7]] :: ·)) checked1090)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4, 6], [2, 5], [3, 7]] :: ·)) checked1091)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4, 6], [2, 5], [3, 7]] :: ·)) checked1092)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out1109 : List Schedule := [] ++ (out1097.map ([[0], [4, 6], [1, 7], [2], [3], [5]] :: ·) ++
  out1098.map ([[0], [4, 6], [1], [7], [2, 3], [5]] :: ·) ++
  out1099.map ([[0], [4], [6], [1, 7], [2, 3], [5]] :: ·) ++
  out1100.map ([[0, 4, 6], [1, 7], [2, 3], [5]] :: ·) ++
  out1101.map ([[0], [4, 6], [1], [7], [2], [3, 5]] :: ·) ++
  out1102.map ([[0], [4], [6], [1, 7], [2], [3, 5]] :: ·) ++
  out1103.map ([[0, 4, 6], [1, 7], [2], [3, 5]] :: ·) ++
  out1104.map ([[0], [4], [6], [1], [7], [2, 3, 5]] :: ·) ++
  out1105.map ([[0, 4], [6], [1], [7], [2, 3, 5]] :: ·) ++
  out1106.map ([[0, 4, 6], [1], [7], [2, 3, 5]] :: ·) ++
  out1107.map ([[0], [4, 6], [1, 7], [2, 3, 5]] :: ·) ++
  out1108.map ([[0, 4, 6], [1, 7], [2, 3, 5]] :: ·) ++ [])

theorem checked1109 : fastSearch 0 9 [0, 4, 6, 1, 7, 2, 3, 5] = out1109 :=
  (fastSearch_step 0 8 [0, 4, 6, 1, 7, 2, 3, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 4, 6, 1, 7, 2, 3, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 8 (afterEvent e)).map (e :: ·)) next1109).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4, 6], [1, 7], [2], [3], [5]] :: ·)) checked1097)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4, 6], [1], [7], [2, 3], [5]] :: ·)) checked1098)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [6], [1, 7], [2, 3], [5]] :: ·)) checked1099)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4, 6], [1, 7], [2, 3], [5]] :: ·)) checked1100)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4, 6], [1], [7], [2], [3, 5]] :: ·)) checked1101)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [6], [1, 7], [2], [3, 5]] :: ·)) checked1102)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4, 6], [1, 7], [2], [3, 5]] :: ·)) checked1103)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [6], [1], [7], [2, 3, 5]] :: ·)) checked1104)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [6], [1], [7], [2, 3, 5]] :: ·)) checked1105)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4, 6], [1], [7], [2, 3, 5]] :: ·)) checked1106)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4, 6], [1, 7], [2, 3, 5]] :: ·)) checked1107)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4, 6], [1, 7], [2, 3, 5]] :: ·)) checked1108)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out1113 : List Schedule := [] ++ (out1109.map ([[0], [4], [1, 6], [2, 7], [3], [5]] :: ·) ++
  out1110.map ([[0], [4], [1, 6], [2], [7], [3, 5]] :: ·) ++
  out1111.map ([[0], [4], [1], [6], [2, 7], [3, 5]] :: ·) ++
  out1112.map ([[0, 4], [1, 6], [2, 7], [3, 5]] :: ·) ++ [])

theorem checked1113 : fastSearch 0 10 [0, 4, 1, 6, 2, 7, 3, 5] = out1113 :=
  (fastSearch_step 0 9 [0, 4, 1, 6, 2, 7, 3, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 4, 1, 6, 2, 7, 3, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 9 (afterEvent e)).map (e :: ·)) next1113).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [1, 6], [2, 7], [3], [5]] :: ·)) checked1109)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [1, 6], [2], [7], [3, 5]] :: ·)) checked1110)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [1], [6], [2, 7], [3, 5]] :: ·)) checked1111)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [1, 6], [2, 7], [3, 5]] :: ·)) checked1112)
      (rfl : ([] : List Schedule) = [])))))))

def out1114 : List Schedule := [] ++ (out1095.map ([[0], [4], [1, 2, 6], [3], [7], [5]] :: ·) ++
  out1096.map ([[0, 4], [1, 2, 6], [3], [7], [5]] :: ·) ++
  out137.map ([[0], [4], [1, 2], [6], [3, 7], [5]] :: ·) ++
  out1113.map ([[0], [4], [1], [2, 6], [3, 7], [5]] :: ·) ++ [])

theorem checked1114 : fastSearch 0 11 [0, 4, 1, 2, 6, 3, 7, 5] = out1114 :=
  (fastSearch_step 0 10 [0, 4, 1, 2, 6, 3, 7, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 4, 1, 2, 6, 3, 7, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next1114).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [1, 2, 6], [3], [7], [5]] :: ·)) checked1095)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [1, 2, 6], [3], [7], [5]] :: ·)) checked1096)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [1, 2], [6], [3, 7], [5]] :: ·)) checked137)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [1], [2, 6], [3, 7], [5]] :: ·)) checked1113)
      (rfl : ([] : List Schedule) = [])))))))

def out1125 : List Schedule := [] ++ (out1115.map ([[0], [1, 4, 6], [2], [3], [7], [5]] :: ·) ++
  out952.map ([[0], [1, 4], [6], [2, 3], [7], [5]] :: ·) ++
  out1116.map ([[0], [1], [4, 6], [2, 3], [7], [5]] :: ·) ++
  out1117.map ([[0, 1, 4, 6], [2, 3], [7], [5]] :: ·) ++
  out1113.map ([[0], [1, 4], [6], [2], [3, 7], [5]] :: ·) ++
  out1118.map ([[0], [1], [4, 6], [2], [3, 7], [5]] :: ·) ++
  out1119.map ([[0, 1, 4, 6], [2], [3, 7], [5]] :: ·) ++
  out1120.map ([[0], [1], [4], [6], [2, 3, 7], [5]] :: ·) ++
  out1121.map ([[0, 1], [4], [6], [2, 3, 7], [5]] :: ·) ++
  out1122.map ([[0, 1, 4], [6], [2, 3, 7], [5]] :: ·) ++
  out1123.map ([[0], [1, 4, 6], [2, 3, 7], [5]] :: ·) ++
  out1124.map ([[0, 1, 4, 6], [2, 3, 7], [5]] :: ·) ++ [])

theorem checked1125 : fastSearch 0 11 [0, 1, 4, 6, 2, 3, 7, 5] = out1125 :=
  (fastSearch_step 0 10 [0, 1, 4, 6, 2, 3, 7, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 4, 6, 2, 3, 7, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next1125).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4, 6], [2], [3], [7], [5]] :: ·)) checked1115)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4], [6], [2, 3], [7], [5]] :: ·)) checked952)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4, 6], [2, 3], [7], [5]] :: ·)) checked1116)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4, 6], [2, 3], [7], [5]] :: ·)) checked1117)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4], [6], [2], [3, 7], [5]] :: ·)) checked1113)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4, 6], [2], [3, 7], [5]] :: ·)) checked1118)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4, 6], [2], [3, 7], [5]] :: ·)) checked1119)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4], [6], [2, 3, 7], [5]] :: ·)) checked1120)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [4], [6], [2, 3, 7], [5]] :: ·)) checked1121)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [6], [2, 3, 7], [5]] :: ·)) checked1122)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4, 6], [2, 3, 7], [5]] :: ·)) checked1123)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4, 6], [2, 3, 7], [5]] :: ·)) checked1124)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out1132 : List Schedule := [] ++ (out1077.map ([[0], [1, 4], [2, 6], [3], [5], [7]] :: ·) ++
  out1081.map ([[0], [1, 4], [2], [6], [3, 5], [7]] :: ·) ++
  out1093.map ([[0], [1], [4], [2, 6], [3, 5], [7]] :: ·) ++
  out1094.map ([[0, 1, 4], [2, 6], [3, 5], [7]] :: ·) ++
  out1114.map ([[0], [1, 4], [2], [6], [3], [5, 7]] :: ·) ++
  out1125.map ([[0], [1], [4], [2, 6], [3], [5, 7]] :: ·) ++
  out1126.map ([[0, 1, 4], [2, 6], [3], [5, 7]] :: ·) ++
  out1127.map ([[0], [1], [4], [2], [6], [3, 5, 7]] :: ·) ++
  out1128.map ([[0, 1], [4], [2], [6], [3, 5, 7]] :: ·) ++
  out1129.map ([[0, 1, 4], [2], [6], [3, 5, 7]] :: ·) ++
  out1130.map ([[0], [1, 4], [2, 6], [3, 5, 7]] :: ·) ++
  out1131.map ([[0, 1, 4], [2, 6], [3, 5, 7]] :: ·) ++ [])

theorem checked1132 : fastSearch 0 12 [0, 1, 4, 2, 6, 3, 5, 7] = out1132 :=
  (fastSearch_step 0 11 [0, 1, 4, 2, 6, 3, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 4, 2, 6, 3, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 11 (afterEvent e)).map (e :: ·)) next1132).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4], [2, 6], [3], [5], [7]] :: ·)) checked1077)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4], [2], [6], [3, 5], [7]] :: ·)) checked1081)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4], [2, 6], [3, 5], [7]] :: ·)) checked1093)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [2, 6], [3, 5], [7]] :: ·)) checked1094)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4], [2], [6], [3], [5, 7]] :: ·)) checked1114)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4], [2, 6], [3], [5, 7]] :: ·)) checked1125)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [2, 6], [3], [5, 7]] :: ·)) checked1126)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4], [2], [6], [3, 5, 7]] :: ·)) checked1127)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [4], [2], [6], [3, 5, 7]] :: ·)) checked1128)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [2], [6], [3, 5, 7]] :: ·)) checked1129)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4], [2, 6], [3, 5, 7]] :: ·)) checked1130)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [2, 6], [3, 5, 7]] :: ·)) checked1131)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out1145 : List Schedule := [] ++ (out1134.map ([[0], [1, 4], [2, 3], [6], [7], [5]] :: ·) ++
  out1114.map ([[0], [1, 4], [2], [3, 6], [7], [5]] :: ·) ++
  out1135.map ([[0], [1], [4], [2, 3, 6], [7], [5]] :: ·) ++
  out1136.map ([[0, 1], [4], [2, 3, 6], [7], [5]] :: ·) ++
  out1137.map ([[0, 1, 4], [2, 3, 6], [7], [5]] :: ·) ++
  out1138.map ([[0], [1, 4], [2], [3], [6, 7], [5]] :: ·) ++
  out958.map ([[0], [1], [4], [2, 3], [6, 7], [5]] :: ·) ++
  out1139.map ([[0, 1, 4], [2, 3], [6, 7], [5]] :: ·) ++
  out1140.map ([[0], [1], [4], [2], [3, 6, 7], [5]] :: ·) ++
  out1141.map ([[0, 1], [4], [2], [3, 6, 7], [5]] :: ·) ++
  out1142.map ([[0, 1, 4], [2], [3, 6, 7], [5]] :: ·) ++
  out1143.map ([[0, 1], [4], [2, 3, 6, 7], [5]] :: ·) ++
  out1144.map ([[0, 1, 4], [2, 3, 6, 7], [5]] :: ·) ++ [])

theorem checked1145 : fastSearch 0 12 [0, 1, 4, 2, 3, 6, 7, 5] = out1145 :=
  (fastSearch_step 0 11 [0, 1, 4, 2, 3, 6, 7, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 4, 2, 3, 6, 7, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 11 (afterEvent e)).map (e :: ·)) next1145).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4], [2, 3], [6], [7], [5]] :: ·)) checked1134)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4], [2], [3, 6], [7], [5]] :: ·)) checked1114)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4], [2, 3, 6], [7], [5]] :: ·)) checked1135)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [4], [2, 3, 6], [7], [5]] :: ·)) checked1136)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [2, 3, 6], [7], [5]] :: ·)) checked1137)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4], [2], [3], [6, 7], [5]] :: ·)) checked1138)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4], [2, 3], [6, 7], [5]] :: ·)) checked958)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [2, 3], [6, 7], [5]] :: ·)) checked1139)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4], [2], [3, 6, 7], [5]] :: ·)) checked1140)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [4], [2], [3, 6, 7], [5]] :: ·)) checked1141)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [2], [3, 6, 7], [5]] :: ·)) checked1142)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [4], [2, 3, 6, 7], [5]] :: ·)) checked1143)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [2, 3, 6, 7], [5]] :: ·)) checked1144)
      (rfl : ([] : List Schedule) = []))))))))))))))))

def out1160 : List Schedule := [] ++ (out769.map ([[0], [2], [1, 4, 6], [7], [3], [5]] :: ·) ++
  out1150.map ([[0, 2], [1, 4, 6], [7], [3], [5]] :: ·) ++
  out1151.map ([[0], [2], [1, 4], [6, 7], [3], [5]] :: ·) ++
  out1152.map ([[0], [2], [1], [4, 6, 7], [3], [5]] :: ·) ++
  out1153.map ([[0, 2], [1], [4, 6, 7], [3], [5]] :: ·) ++
  out1154.map ([[0, 2], [1, 4, 6, 7], [3], [5]] :: ·) ++
  out1155.map ([[0], [2], [1, 4], [6], [7], [3, 5]] :: ·) ++
  out1156.map ([[0], [2], [1], [4, 6], [7], [3, 5]] :: ·) ++
  out1157.map ([[0], [2], [1], [4], [6, 7], [3, 5]] :: ·) ++
  out1158.map ([[0, 2], [1, 4], [6, 7], [3, 5]] :: ·) ++
  out1159.map ([[0, 2], [1, 4, 6, 7], [3, 5]] :: ·) ++ [])

theorem checked1160 : fastSearch 0 11 [0, 2, 1, 4, 6, 7, 3, 5] = out1160 :=
  (fastSearch_step 0 10 [0, 2, 1, 4, 6, 7, 3, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 1, 4, 6, 7, 3, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next1160).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 4, 6], [7], [3], [5]] :: ·)) checked769)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1, 4, 6], [7], [3], [5]] :: ·)) checked1150)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 4], [6, 7], [3], [5]] :: ·)) checked1151)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1], [4, 6, 7], [3], [5]] :: ·)) checked1152)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1], [4, 6, 7], [3], [5]] :: ·)) checked1153)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1, 4, 6, 7], [3], [5]] :: ·)) checked1154)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 4], [6], [7], [3, 5]] :: ·)) checked1155)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1], [4, 6], [7], [3, 5]] :: ·)) checked1156)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1], [4], [6, 7], [3, 5]] :: ·)) checked1157)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1, 4], [6, 7], [3, 5]] :: ·)) checked1158)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1, 4, 6, 7], [3, 5]] :: ·)) checked1159)
      (rfl : ([] : List Schedule) = []))))))))))))))

def out1172 : List Schedule := [] ++ (out1113.map ([[0], [1, 4], [2, 6], [7], [3], [5]] :: ·) ++
  out1161.map ([[0], [1, 4], [2], [6, 7], [3], [5]] :: ·) ++
  out1162.map ([[0], [1], [4], [2, 6, 7], [3], [5]] :: ·) ++
  out1163.map ([[0, 1], [4], [2, 6, 7], [3], [5]] :: ·) ++
  out1164.map ([[0, 1, 4], [2, 6, 7], [3], [5]] :: ·) ++
  out1165.map ([[0], [1, 4], [2], [6], [7], [3, 5]] :: ·) ++
  out1166.map ([[0], [1], [4], [2, 6], [7], [3, 5]] :: ·) ++
  out1167.map ([[0, 1, 4], [2, 6], [7], [3, 5]] :: ·) ++
  out1168.map ([[0], [1], [4], [2], [6, 7], [3, 5]] :: ·) ++
  out1169.map ([[0, 1, 4], [2], [6, 7], [3, 5]] :: ·) ++
  out1170.map ([[0], [1, 4], [2, 6, 7], [3, 5]] :: ·) ++
  out1171.map ([[0, 1, 4], [2, 6, 7], [3, 5]] :: ·) ++ [])

theorem checked1172 : fastSearch 0 11 [0, 1, 4, 2, 6, 7, 3, 5] = out1172 :=
  (fastSearch_step 0 10 [0, 1, 4, 2, 6, 7, 3, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 4, 2, 6, 7, 3, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next1172).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4], [2, 6], [7], [3], [5]] :: ·)) checked1113)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4], [2], [6, 7], [3], [5]] :: ·)) checked1161)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4], [2, 6, 7], [3], [5]] :: ·)) checked1162)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [4], [2, 6, 7], [3], [5]] :: ·)) checked1163)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [2, 6, 7], [3], [5]] :: ·)) checked1164)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4], [2], [6], [7], [3, 5]] :: ·)) checked1165)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4], [2, 6], [7], [3, 5]] :: ·)) checked1166)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [2, 6], [7], [3, 5]] :: ·)) checked1167)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4], [2], [6, 7], [3, 5]] :: ·)) checked1168)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [2], [6, 7], [3, 5]] :: ·)) checked1169)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4], [2, 6, 7], [3, 5]] :: ·)) checked1170)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [2, 6, 7], [3, 5]] :: ·)) checked1171)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out1184 : List Schedule := [] ++ (out768.map ([[0], [1, 2, 6], [4], [7], [3], [5]] :: ·) ++
  out1174.map ([[0], [1, 2], [6], [4, 7], [3], [5]] :: ·) ++
  out1175.map ([[0], [1], [2, 6], [4, 7], [3], [5]] :: ·) ++
  out1176.map ([[0, 1, 2, 6], [4, 7], [3], [5]] :: ·) ++
  out1156.map ([[0], [1, 2], [6], [4], [7], [3, 5]] :: ·) ++
  out1177.map ([[0], [1], [2, 6], [4], [7], [3, 5]] :: ·) ++
  out1178.map ([[0, 1, 2, 6], [4], [7], [3, 5]] :: ·) ++
  out1179.map ([[0], [1], [2], [6], [4, 7], [3, 5]] :: ·) ++
  out1180.map ([[0, 1, 2], [6], [4, 7], [3, 5]] :: ·) ++
  out1181.map ([[0, 1], [2, 6], [4, 7], [3, 5]] :: ·) ++
  out1182.map ([[0], [1, 2, 6], [4, 7], [3, 5]] :: ·) ++
  out1183.map ([[0, 1, 2, 6], [4, 7], [3, 5]] :: ·) ++ [])

theorem checked1184 : fastSearch 0 11 [0, 1, 2, 6, 4, 7, 3, 5] = out1184 :=
  (fastSearch_step 0 10 [0, 1, 2, 6, 4, 7, 3, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 2, 6, 4, 7, 3, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next1184).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 6], [4], [7], [3], [5]] :: ·)) checked768)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2], [6], [4, 7], [3], [5]] :: ·)) checked1174)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 6], [4, 7], [3], [5]] :: ·)) checked1175)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 6], [4, 7], [3], [5]] :: ·)) checked1176)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2], [6], [4], [7], [3, 5]] :: ·)) checked1156)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 6], [4], [7], [3, 5]] :: ·)) checked1177)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 6], [4], [7], [3, 5]] :: ·)) checked1178)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2], [6], [4, 7], [3, 5]] :: ·)) checked1179)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [6], [4, 7], [3, 5]] :: ·)) checked1180)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2, 6], [4, 7], [3, 5]] :: ·)) checked1181)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 6], [4, 7], [3, 5]] :: ·)) checked1182)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 6], [4, 7], [3, 5]] :: ·)) checked1183)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out1187 : List Schedule := [] ++ (out1019.map ([[0], [1, 2, 4], [6], [3], [7], [5]] :: ·) ++
  out1038.map ([[0], [1, 2], [4, 6], [3], [7], [5]] :: ·) ++
  out1147.map ([[0], [1], [2, 4, 6], [3], [7], [5]] :: ·) ++
  out1148.map ([[0, 1], [2, 4, 6], [3], [7], [5]] :: ·) ++
  out1149.map ([[0, 1, 2, 4, 6], [3], [7], [5]] :: ·) ++
  out1160.map ([[0], [1, 2], [4], [6], [3, 7], [5]] :: ·) ++
  out1172.map ([[0], [1], [2, 4], [6], [3, 7], [5]] :: ·) ++
  out1173.map ([[0, 1, 2, 4], [6], [3, 7], [5]] :: ·) ++
  out1184.map ([[0], [1], [2], [4, 6], [3, 7], [5]] :: ·) ++
  out1185.map ([[0, 1, 2], [4, 6], [3, 7], [5]] :: ·) ++
  out1186.map ([[0, 1, 2, 4, 6], [3, 7], [5]] :: ·) ++ [])

theorem checked1187 : fastSearch 0 12 [0, 1, 2, 4, 6, 3, 7, 5] = out1187 :=
  (fastSearch_step 0 11 [0, 1, 2, 4, 6, 3, 7, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 2, 4, 6, 3, 7, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 11 (afterEvent e)).map (e :: ·)) next1187).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 4], [6], [3], [7], [5]] :: ·)) checked1019)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2], [4, 6], [3], [7], [5]] :: ·)) checked1038)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 4, 6], [3], [7], [5]] :: ·)) checked1147)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2, 4, 6], [3], [7], [5]] :: ·)) checked1148)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 4, 6], [3], [7], [5]] :: ·)) checked1149)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2], [4], [6], [3, 7], [5]] :: ·)) checked1160)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 4], [6], [3, 7], [5]] :: ·)) checked1172)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 4], [6], [3, 7], [5]] :: ·)) checked1173)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2], [4, 6], [3, 7], [5]] :: ·)) checked1184)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [4, 6], [3, 7], [5]] :: ·)) checked1185)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 4, 6], [3, 7], [5]] :: ·)) checked1186)
      (rfl : ([] : List Schedule) = []))))))))))))))

end MarkedDeterminantCoverage0
