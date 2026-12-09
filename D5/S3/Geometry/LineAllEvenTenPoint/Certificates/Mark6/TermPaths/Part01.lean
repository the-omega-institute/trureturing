/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/TermPaths/Part01
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/TermPaths/Part01.checked8
   digest: Combine exact sweep branches for mark 6. -/
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark6.FastReduction0
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark6.FastReduction1
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark6.FastReduction2
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark6.FastReduction3
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark6.FastReduction4
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark6.FastReduction5
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark6.FastReduction6
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark6.FastReduction7
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark6.FastReduction8
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark6.FastReduction9
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark6.FastReduction10
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark6.FastReduction11
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark6.FastReduction12
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark6.FastReduction13
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark6.FastReduction14
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark6.FastReduction15
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark6.FastReduction16
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark6.FastReduction17
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark6.FastReduction18
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark6.FastReduction19
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark6.FastReduction20
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark6.FastReduction21
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark6.FastReduction22
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark6.FastReduction23
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark6.FastReduction24
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark6.FastReduction25
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark6.FastReduction26
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark6.FastReduction27
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark6.FastReduction28
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark6.FastReduction29
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark6.FastReduction30
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark6.FastReduction31
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark6.FastReduction32
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark6.FastReduction33
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark6.FastReduction34
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark6.FastReduction35
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark6.FastReduction36
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark6.FastReduction37

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage6

set_option maxRecDepth 200000
set_option maxHeartbeats 0

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

def out8 : List Schedule := [] ++ (out5.map ([[2], [1, 4], [3], [0, 5], [7], [6]] :: ·) ++
  out6.map ([[2], [1, 4], [3], [0], [5, 7], [6]] :: ·) ++
  out7.map ([[2], [1], [4], [3], [0, 5, 7], [6]] :: ·) ++ [])

theorem checked8 : fastSearch 6 12 [2, 1, 4, 3, 0, 5, 7, 6] = out8 :=
  (fastSearch_step 6 11 [2, 1, 4, 3, 0, 5, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [2, 1, 4, 3, 0, 5, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 11 (afterEvent e)).map (e :: ·)) next8).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1, 4], [3], [0, 5], [7], [6]] :: ·)) checked5)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1, 4], [3], [0], [5, 7], [6]] :: ·)) checked6)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1], [4], [3], [0, 5, 7], [6]] :: ·)) checked7)
      (rfl : ([] : List Schedule) = []))))))

def out16 : List Schedule := [] ++ (out0.map ([[2], [1], [0, 3, 4], [5], [6], [7]] :: ·) ++
  out1.map ([[2], [1], [0, 3], [4, 5], [6], [7]] :: ·) ++
  out2.map ([[2], [1], [0], [3, 4, 5], [6], [7]] :: ·) ++
  out3.map ([[2], [1], [0, 3, 4], [5, 6], [7]] :: ·) ++
  out4.map ([[2], [1], [0, 3, 4, 5, 6], [7]] :: ·) ++
  out8.map ([[2], [1], [0, 3, 4], [5], [6, 7]] :: ·) ++
  out9.map ([[2], [1], [0], [3, 4, 5], [6, 7]] :: ·) ++
  out10.map ([[2], [1], [0, 3, 4, 5], [6, 7]] :: ·) ++
  out11.map ([[2], [1], [0], [3], [4], [5, 6, 7]] :: ·) ++
  out12.map ([[2], [1], [0, 3, 4], [5, 6, 7]] :: ·) ++
  out13.map ([[2], [1], [0, 3], [4, 5, 6, 7]] :: ·) ++
  out14.map ([[2], [1], [0], [3, 4, 5, 6, 7]] :: ·) ++
  out15.map ([[2], [1], [0, 3, 4, 5, 6, 7]] :: ·) ++ [])

theorem checked16 : fastSearch 6 13 [2, 1, 0, 3, 4, 5, 6, 7] = out16 :=
  (fastSearch_step 6 12 [2, 1, 0, 3, 4, 5, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [2, 1, 0, 3, 4, 5, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 12 (afterEvent e)).map (e :: ·)) next16).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1], [0, 3, 4], [5], [6], [7]] :: ·)) checked0)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1], [0, 3], [4, 5], [6], [7]] :: ·)) checked1)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1], [0], [3, 4, 5], [6], [7]] :: ·)) checked2)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1], [0, 3, 4], [5, 6], [7]] :: ·)) checked3)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1], [0, 3, 4, 5, 6], [7]] :: ·)) checked4)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1], [0, 3, 4], [5], [6, 7]] :: ·)) checked8)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1], [0], [3, 4, 5], [6, 7]] :: ·)) checked9)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1], [0, 3, 4, 5], [6, 7]] :: ·)) checked10)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1], [0], [3], [4], [5, 6, 7]] :: ·)) checked11)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1], [0, 3, 4], [5, 6, 7]] :: ·)) checked12)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1], [0, 3], [4, 5, 6, 7]] :: ·)) checked13)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1], [0], [3, 4, 5, 6, 7]] :: ·)) checked14)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1], [0, 3, 4, 5, 6, 7]] :: ·)) checked15)
      (rfl : ([] : List Schedule) = []))))))))))))))))

def out27 : List Schedule := [] ++ (out17.map ([[3], [1, 4], [0, 2], [5], [6], [7]] :: ·) ++
  out18.map ([[3], [1, 4], [0], [2, 5], [6], [7]] :: ·) ++
  out19.map ([[3], [1], [4], [0, 2, 5], [6], [7]] :: ·) ++
  out20.map ([[3], [1, 4], [0, 2, 5, 6], [7]] :: ·) ++
  out21.map ([[3], [1], [4], [0, 2, 5], [6, 7]] :: ·) ++
  out22.map ([[3], [1], [4], [0], [2], [5, 6, 7]] :: ·) ++
  out23.map ([[3], [1, 4], [0, 2], [5, 6, 7]] :: ·) ++
  out24.map ([[3], [1, 4], [0], [2, 5, 6, 7]] :: ·) ++
  out25.map ([[3], [1], [4], [0, 2, 5, 6, 7]] :: ·) ++
  out26.map ([[3], [1, 4], [0, 2, 5, 6, 7]] :: ·) ++ [])

theorem checked27 : fastSearch 6 11 [3, 1, 4, 0, 2, 5, 6, 7] = out27 :=
  (fastSearch_step 6 10 [3, 1, 4, 0, 2, 5, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [3, 1, 4, 0, 2, 5, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 10 (afterEvent e)).map (e :: ·)) next27).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[3], [1, 4], [0, 2], [5], [6], [7]] :: ·)) checked17)
      (congrArg₂ List.append (congrArg (List.map ([[3], [1, 4], [0], [2, 5], [6], [7]] :: ·)) checked18)
      (congrArg₂ List.append (congrArg (List.map ([[3], [1], [4], [0, 2, 5], [6], [7]] :: ·)) checked19)
      (congrArg₂ List.append (congrArg (List.map ([[3], [1, 4], [0, 2, 5, 6], [7]] :: ·)) checked20)
      (congrArg₂ List.append (congrArg (List.map ([[3], [1], [4], [0, 2, 5], [6, 7]] :: ·)) checked21)
      (congrArg₂ List.append (congrArg (List.map ([[3], [1], [4], [0], [2], [5, 6, 7]] :: ·)) checked22)
      (congrArg₂ List.append (congrArg (List.map ([[3], [1, 4], [0, 2], [5, 6, 7]] :: ·)) checked23)
      (congrArg₂ List.append (congrArg (List.map ([[3], [1, 4], [0], [2, 5, 6, 7]] :: ·)) checked24)
      (congrArg₂ List.append (congrArg (List.map ([[3], [1], [4], [0, 2, 5, 6, 7]] :: ·)) checked25)
      (congrArg₂ List.append (congrArg (List.map ([[3], [1, 4], [0, 2, 5, 6, 7]] :: ·)) checked26)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out39 : List Schedule := [] ++ (out29.map ([[1, 3, 4], [0], [5], [2], [6], [7]] :: ·) ++
  out30.map ([[1, 3], [4], [0, 5], [2], [6], [7]] :: ·) ++
  out31.map ([[1], [3, 4], [0, 5], [2], [6], [7]] :: ·) ++
  out32.map ([[1, 3, 4], [0], [5], [2, 6], [7]] :: ·) ++
  out33.map ([[1, 3, 4], [0], [5], [2], [6, 7]] :: ·) ++
  out34.map ([[1], [3], [4], [0], [5], [2, 6, 7]] :: ·) ++
  out35.map ([[1, 3, 4], [0], [5], [2, 6, 7]] :: ·) ++
  out36.map ([[1, 3], [4], [0, 5], [2, 6, 7]] :: ·) ++
  out37.map ([[1], [3, 4], [0, 5], [2, 6, 7]] :: ·) ++
  out38.map ([[1, 3, 4], [0, 5], [2, 6, 7]] :: ·) ++ [])

theorem checked39 : fastSearch 6 11 [1, 3, 4, 0, 5, 2, 6, 7] = out39 :=
  (fastSearch_step 6 10 [1, 3, 4, 0, 5, 2, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 3, 4, 0, 5, 2, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 10 (afterEvent e)).map (e :: ·)) next39).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3, 4], [0], [5], [2], [6], [7]] :: ·)) checked29)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [4], [0, 5], [2], [6], [7]] :: ·)) checked30)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3, 4], [0, 5], [2], [6], [7]] :: ·)) checked31)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3, 4], [0], [5], [2, 6], [7]] :: ·)) checked32)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3, 4], [0], [5], [2], [6, 7]] :: ·)) checked33)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [4], [0], [5], [2, 6, 7]] :: ·)) checked34)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3, 4], [0], [5], [2, 6, 7]] :: ·)) checked35)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [4], [0, 5], [2, 6, 7]] :: ·)) checked36)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3, 4], [0, 5], [2, 6, 7]] :: ·)) checked37)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3, 4], [0, 5], [2, 6, 7]] :: ·)) checked38)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out44 : List Schedule := [] ++ (out41.map ([[3], [1, 4], [0, 5], [2], [7], [6]] :: ·) ++
  out42.map ([[3], [1, 4], [0], [5], [2, 7], [6]] :: ·) ++
  out43.map ([[3], [1], [4], [0, 5], [2, 7], [6]] :: ·) ++ [])

theorem checked44 : fastSearch 6 11 [3, 1, 4, 0, 5, 2, 7, 6] = out44 :=
  (fastSearch_step 6 10 [3, 1, 4, 0, 5, 2, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [3, 1, 4, 0, 5, 2, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 10 (afterEvent e)).map (e :: ·)) next44).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[3], [1, 4], [0, 5], [2], [7], [6]] :: ·)) checked41)
      (congrArg₂ List.append (congrArg (List.map ([[3], [1, 4], [0], [5], [2, 7], [6]] :: ·)) checked42)
      (congrArg₂ List.append (congrArg (List.map ([[3], [1], [4], [0, 5], [2, 7], [6]] :: ·)) checked43)
      (rfl : ([] : List Schedule) = []))))))

def out50 : List Schedule := [] ++ (out27.map ([[1, 3], [0, 4], [2], [5], [6], [7]] :: ·) ++
  out28.map ([[1, 3], [0], [4], [2, 5], [6], [7]] :: ·) ++
  out39.map ([[1], [3], [0, 4], [2, 5], [6], [7]] :: ·) ++
  out40.map ([[1, 3], [0, 4], [2, 5, 6], [7]] :: ·) ++
  out44.map ([[1, 3], [0, 4], [2, 5], [6, 7]] :: ·) ++
  out45.map ([[1], [3], [0], [4], [2], [5, 6, 7]] :: ·) ++
  out46.map ([[1, 3], [0, 4], [2], [5, 6, 7]] :: ·) ++
  out47.map ([[1, 3], [0], [4], [2, 5, 6, 7]] :: ·) ++
  out48.map ([[1], [3], [0, 4], [2, 5, 6, 7]] :: ·) ++
  out49.map ([[1, 3], [0, 4], [2, 5, 6, 7]] :: ·) ++ [])

theorem checked50 : fastSearch 6 12 [1, 3, 0, 4, 2, 5, 6, 7] = out50 :=
  (fastSearch_step 6 11 [1, 3, 0, 4, 2, 5, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 3, 0, 4, 2, 5, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 11 (afterEvent e)).map (e :: ·)) next50).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0, 4], [2], [5], [6], [7]] :: ·)) checked27)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0], [4], [2, 5], [6], [7]] :: ·)) checked28)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0, 4], [2, 5], [6], [7]] :: ·)) checked39)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0, 4], [2, 5, 6], [7]] :: ·)) checked40)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0, 4], [2, 5], [6, 7]] :: ·)) checked44)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0], [4], [2], [5, 6, 7]] :: ·)) checked45)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0, 4], [2], [5, 6, 7]] :: ·)) checked46)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0], [4], [2, 5, 6, 7]] :: ·)) checked47)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0, 4], [2, 5, 6, 7]] :: ·)) checked48)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0, 4], [2, 5, 6, 7]] :: ·)) checked49)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out62 : List Schedule := [] ++ (out55.map ([[1, 3, 5], [2], [0], [4], [7], [6]] :: ·) ++
  out56.map ([[1, 3], [5], [2], [0, 4], [7], [6]] :: ·) ++
  out57.map ([[1], [3, 5], [2], [0, 4], [7], [6]] :: ·) ++
  out58.map ([[1, 3], [5], [2], [0], [4, 7], [6]] :: ·) ++
  out59.map ([[1], [3, 5], [2], [0], [4, 7], [6]] :: ·) ++
  out60.map ([[1], [3], [5], [2], [0, 4, 7], [6]] :: ·) ++
  out61.map ([[1, 3, 5], [2], [0, 4, 7], [6]] :: ·) ++ [])

theorem checked62 : fastSearch 6 11 [1, 3, 5, 2, 0, 4, 7, 6] = out62 :=
  (fastSearch_step 6 10 [1, 3, 5, 2, 0, 4, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 3, 5, 2, 0, 4, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 10 (afterEvent e)).map (e :: ·)) next62).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3, 5], [2], [0], [4], [7], [6]] :: ·)) checked55)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [5], [2], [0, 4], [7], [6]] :: ·)) checked56)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3, 5], [2], [0, 4], [7], [6]] :: ·)) checked57)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [5], [2], [0], [4, 7], [6]] :: ·)) checked58)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3, 5], [2], [0], [4, 7], [6]] :: ·)) checked59)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [5], [2], [0, 4, 7], [6]] :: ·)) checked60)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3, 5], [2], [0, 4, 7], [6]] :: ·)) checked61)
      (rfl : ([] : List Schedule) = []))))))))))

def out68 : List Schedule := [] ++ (out51.map ([[1, 3], [0, 2], [5], [4], [6], [7]] :: ·) ++
  out52.map ([[1, 3], [0], [2, 5], [4], [6], [7]] :: ·) ++
  out53.map ([[1], [3], [0, 2, 5], [4], [6], [7]] :: ·) ++
  out54.map ([[1], [3], [0, 2, 5], [4, 6], [7]] :: ·) ++
  out62.map ([[1], [3], [0, 2, 5], [4], [6, 7]] :: ·) ++
  out63.map ([[1], [3], [0], [2], [5], [4, 6, 7]] :: ·) ++
  out64.map ([[1, 3], [0, 2], [5], [4, 6, 7]] :: ·) ++
  out65.map ([[1, 3], [0], [2, 5], [4, 6, 7]] :: ·) ++
  out66.map ([[1], [3], [0, 2, 5], [4, 6, 7]] :: ·) ++
  out67.map ([[1, 3], [0, 2, 5], [4, 6, 7]] :: ·) ++ [])

theorem checked68 : fastSearch 6 12 [1, 3, 0, 2, 5, 4, 6, 7] = out68 :=
  (fastSearch_step 6 11 [1, 3, 0, 2, 5, 4, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 3, 0, 2, 5, 4, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 11 (afterEvent e)).map (e :: ·)) next68).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0, 2], [5], [4], [6], [7]] :: ·)) checked51)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0], [2, 5], [4], [6], [7]] :: ·)) checked52)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0, 2, 5], [4], [6], [7]] :: ·)) checked53)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0, 2, 5], [4, 6], [7]] :: ·)) checked54)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0, 2, 5], [4], [6, 7]] :: ·)) checked62)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0], [2], [5], [4, 6, 7]] :: ·)) checked63)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0, 2], [5], [4, 6, 7]] :: ·)) checked64)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0], [2, 5], [4, 6, 7]] :: ·)) checked65)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0, 2, 5], [4, 6, 7]] :: ·)) checked66)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0, 2, 5], [4, 6, 7]] :: ·)) checked67)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out74 : List Schedule := [] ++ (out69.map ([[1], [0, 3, 5], [4], [2], [6], [7]] :: ·) ++
  out70.map ([[1], [0, 3, 5], [4], [2, 6], [7]] :: ·) ++
  out71.map ([[1], [0, 3, 5], [4], [2], [6, 7]] :: ·) ++
  out72.map ([[1], [0], [3], [5], [4], [2, 6, 7]] :: ·) ++
  out73.map ([[1], [0, 3, 5], [4], [2, 6, 7]] :: ·) ++ [])

theorem checked74 : fastSearch 6 12 [1, 0, 3, 5, 4, 2, 6, 7] = out74 :=
  (fastSearch_step 6 11 [1, 0, 3, 5, 4, 2, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 3, 5, 4, 2, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 11 (afterEvent e)).map (e :: ·)) next74).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3, 5], [4], [2], [6], [7]] :: ·)) checked69)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3, 5], [4], [2, 6], [7]] :: ·)) checked70)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3, 5], [4], [2], [6, 7]] :: ·)) checked71)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [3], [5], [4], [2, 6, 7]] :: ·)) checked72)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3, 5], [4], [2, 6, 7]] :: ·)) checked73)
      (rfl : ([] : List Schedule) = []))))))))

def out78 : List Schedule := [] ++ (out71.map ([[1], [0, 3, 5], [4], [2], [7], [6]] :: ·) ++
  out76.map ([[1], [0, 3], [5], [4], [2, 7], [6]] :: ·) ++
  out77.map ([[1], [0], [3, 5], [4], [2, 7], [6]] :: ·) ++ [])

theorem checked78 : fastSearch 6 12 [1, 0, 3, 5, 4, 2, 7, 6] = out78 :=
  (fastSearch_step 6 11 [1, 0, 3, 5, 4, 2, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 3, 5, 4, 2, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 11 (afterEvent e)).map (e :: ·)) next78).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3, 5], [4], [2], [7], [6]] :: ·)) checked71)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3], [5], [4], [2, 7], [6]] :: ·)) checked76)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [3, 5], [4], [2, 7], [6]] :: ·)) checked77)
      (rfl : ([] : List Schedule) = []))))))

def out84 : List Schedule := [] ++ (out50.map ([[1], [0, 3], [2, 4], [5], [6], [7]] :: ·) ++
  out68.map ([[1], [0, 3], [2], [4, 5], [6], [7]] :: ·) ++
  out74.map ([[1], [0], [3], [2, 4, 5], [6], [7]] :: ·) ++
  out75.map ([[1], [0, 3], [2, 4, 5, 6], [7]] :: ·) ++
  out78.map ([[1], [0], [3], [2, 4, 5], [6, 7]] :: ·) ++
  out79.map ([[1], [0], [3], [2], [4], [5, 6, 7]] :: ·) ++
  out80.map ([[1], [0, 3], [2, 4], [5, 6, 7]] :: ·) ++
  out81.map ([[1], [0, 3], [2], [4, 5, 6, 7]] :: ·) ++
  out82.map ([[1], [0], [3], [2, 4, 5, 6, 7]] :: ·) ++
  out83.map ([[1], [0, 3], [2, 4, 5, 6, 7]] :: ·) ++ [])

theorem checked84 : fastSearch 6 13 [1, 0, 3, 2, 4, 5, 6, 7] = out84 :=
  (fastSearch_step 6 12 [1, 0, 3, 2, 4, 5, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 3, 2, 4, 5, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 12 (afterEvent e)).map (e :: ·)) next84).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3], [2, 4], [5], [6], [7]] :: ·)) checked50)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3], [2], [4, 5], [6], [7]] :: ·)) checked68)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [3], [2, 4, 5], [6], [7]] :: ·)) checked74)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3], [2, 4, 5, 6], [7]] :: ·)) checked75)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [3], [2, 4, 5], [6, 7]] :: ·)) checked78)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [3], [2], [4], [5, 6, 7]] :: ·)) checked79)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3], [2, 4], [5, 6, 7]] :: ·)) checked80)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3], [2], [4, 5, 6, 7]] :: ·)) checked81)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [3], [2, 4, 5, 6, 7]] :: ·)) checked82)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3], [2, 4, 5, 6, 7]] :: ·)) checked83)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out96 : List Schedule := [] ++ (out85.map ([[3], [0, 2, 4], [1], [5], [6], [7]] :: ·) ++
  out86.map ([[3], [0, 2], [4], [1, 5], [6], [7]] :: ·) ++
  out87.map ([[3], [0], [2, 4], [1, 5], [6], [7]] :: ·) ++
  out88.map ([[3], [0, 2, 4], [1], [5, 6], [7]] :: ·) ++
  out89.map ([[3], [0, 2, 4], [1, 5, 6], [7]] :: ·) ++
  out90.map ([[3], [0, 2, 4], [1], [5], [6, 7]] :: ·) ++
  out91.map ([[3], [0], [2], [4], [1], [5, 6, 7]] :: ·) ++
  out92.map ([[3], [0, 2, 4], [1], [5, 6, 7]] :: ·) ++
  out93.map ([[3], [0, 2], [4], [1, 5, 6, 7]] :: ·) ++
  out94.map ([[3], [0], [2, 4], [1, 5, 6, 7]] :: ·) ++
  out95.map ([[3], [0, 2, 4], [1, 5, 6, 7]] :: ·) ++ [])

theorem checked96 : fastSearch 6 12 [3, 0, 2, 4, 1, 5, 6, 7] = out96 :=
  (fastSearch_step 6 11 [3, 0, 2, 4, 1, 5, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [3, 0, 2, 4, 1, 5, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 11 (afterEvent e)).map (e :: ·)) next96).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 2, 4], [1], [5], [6], [7]] :: ·)) checked85)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 2], [4], [1, 5], [6], [7]] :: ·)) checked86)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0], [2, 4], [1, 5], [6], [7]] :: ·)) checked87)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 2, 4], [1], [5, 6], [7]] :: ·)) checked88)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 2, 4], [1, 5, 6], [7]] :: ·)) checked89)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 2, 4], [1], [5], [6, 7]] :: ·)) checked90)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0], [2], [4], [1], [5, 6, 7]] :: ·)) checked91)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 2, 4], [1], [5, 6, 7]] :: ·)) checked92)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 2], [4], [1, 5, 6, 7]] :: ·)) checked93)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0], [2, 4], [1, 5, 6, 7]] :: ·)) checked94)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 2, 4], [1, 5, 6, 7]] :: ·)) checked95)
      (rfl : ([] : List Schedule) = []))))))))))))))

def out103 : List Schedule := [] ++ (out100.map ([[0, 3], [2, 5], [4], [1], [7], [6]] :: ·) ++
  out101.map ([[0, 3], [2], [5], [4], [1, 7], [6]] :: ·) ++
  out102.map ([[0], [3], [2, 5], [4], [1, 7], [6]] :: ·) ++ [])

theorem checked103 : fastSearch 6 12 [0, 3, 2, 5, 4, 1, 7, 6] = out103 :=
  (fastSearch_step 6 11 [0, 3, 2, 5, 4, 1, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 3, 2, 5, 4, 1, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 11 (afterEvent e)).map (e :: ·)) next103).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [2, 5], [4], [1], [7], [6]] :: ·)) checked100)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [2], [5], [4], [1, 7], [6]] :: ·)) checked101)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [2, 5], [4], [1, 7], [6]] :: ·)) checked102)
      (rfl : ([] : List Schedule) = []))))))

def out109 : List Schedule := [] ++ (out96.map ([[0, 3], [2], [1, 4], [5], [6], [7]] :: ·) ++
  out97.map ([[0, 3], [2], [1], [4, 5], [6], [7]] :: ·) ++
  out98.map ([[0], [3], [2], [1, 4, 5], [6], [7]] :: ·) ++
  out99.map ([[0, 3], [2], [1, 4, 5, 6], [7]] :: ·) ++
  out103.map ([[0], [3], [2], [1, 4, 5], [6, 7]] :: ·) ++
  out104.map ([[0], [3], [2], [1], [4], [5, 6, 7]] :: ·) ++
  out105.map ([[0, 3], [2], [1, 4], [5, 6, 7]] :: ·) ++
  out106.map ([[0, 3], [2], [1], [4, 5, 6, 7]] :: ·) ++
  out107.map ([[0], [3], [2], [1, 4, 5, 6, 7]] :: ·) ++
  out108.map ([[0, 3], [2], [1, 4, 5, 6, 7]] :: ·) ++ [])

theorem checked109 : fastSearch 6 13 [0, 3, 2, 1, 4, 5, 6, 7] = out109 :=
  (fastSearch_step 6 12 [0, 3, 2, 1, 4, 5, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 3, 2, 1, 4, 5, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 12 (afterEvent e)).map (e :: ·)) next109).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [2], [1, 4], [5], [6], [7]] :: ·)) checked96)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [2], [1], [4, 5], [6], [7]] :: ·)) checked97)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [2], [1, 4, 5], [6], [7]] :: ·)) checked98)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [2], [1, 4, 5, 6], [7]] :: ·)) checked99)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [2], [1, 4, 5], [6, 7]] :: ·)) checked103)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [2], [1], [4], [5, 6, 7]] :: ·)) checked104)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [2], [1, 4], [5, 6, 7]] :: ·)) checked105)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [2], [1], [4, 5, 6, 7]] :: ·)) checked106)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [2], [1, 4, 5, 6, 7]] :: ·)) checked107)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [2], [1, 4, 5, 6, 7]] :: ·)) checked108)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out120 : List Schedule := [] ++ (out110.map ([[1, 4], [2], [0, 3], [5], [6], [7]] :: ·) ++
  out111.map ([[1, 4], [2], [0], [3, 5], [6], [7]] :: ·) ++
  out112.map ([[1], [4], [2], [0, 3, 5], [6], [7]] :: ·) ++
  out113.map ([[1, 4], [2], [0, 3, 5, 6], [7]] :: ·) ++
  out114.map ([[1], [4], [2], [0, 3, 5], [6, 7]] :: ·) ++
  out115.map ([[1], [4], [2], [0], [3], [5, 6, 7]] :: ·) ++
  out116.map ([[1, 4], [2], [0, 3], [5, 6, 7]] :: ·) ++
  out117.map ([[1, 4], [2], [0], [3, 5, 6, 7]] :: ·) ++
  out118.map ([[1], [4], [2], [0, 3, 5, 6, 7]] :: ·) ++
  out119.map ([[1, 4], [2], [0, 3, 5, 6, 7]] :: ·) ++ [])

theorem checked120 : fastSearch 6 12 [1, 4, 2, 0, 3, 5, 6, 7] = out120 :=
  (fastSearch_step 6 11 [1, 4, 2, 0, 3, 5, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 4, 2, 0, 3, 5, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 11 (afterEvent e)).map (e :: ·)) next120).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [2], [0, 3], [5], [6], [7]] :: ·)) checked110)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [2], [0], [3, 5], [6], [7]] :: ·)) checked111)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [2], [0, 3, 5], [6], [7]] :: ·)) checked112)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [2], [0, 3, 5, 6], [7]] :: ·)) checked113)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [2], [0, 3, 5], [6, 7]] :: ·)) checked114)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [2], [0], [3], [5, 6, 7]] :: ·)) checked115)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [2], [0, 3], [5, 6, 7]] :: ·)) checked116)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [2], [0], [3, 5, 6, 7]] :: ·)) checked117)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [2], [0, 3, 5, 6, 7]] :: ·)) checked118)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [2], [0, 3, 5, 6, 7]] :: ·)) checked119)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out132 : List Schedule := [] ++ (out125.map ([[1, 2, 5], [4], [0], [3], [7], [6]] :: ·) ++
  out126.map ([[1, 2], [5], [4], [0, 3], [7], [6]] :: ·) ++
  out127.map ([[1], [2, 5], [4], [0, 3], [7], [6]] :: ·) ++
  out128.map ([[1, 2], [5], [4], [0], [3, 7], [6]] :: ·) ++
  out129.map ([[1], [2, 5], [4], [0], [3, 7], [6]] :: ·) ++
  out130.map ([[1], [2], [5], [4], [0, 3, 7], [6]] :: ·) ++
  out131.map ([[1, 2, 5], [4], [0, 3, 7], [6]] :: ·) ++ [])

theorem checked132 : fastSearch 6 11 [1, 2, 5, 4, 0, 3, 7, 6] = out132 :=
  (fastSearch_step 6 10 [1, 2, 5, 4, 0, 3, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 2, 5, 4, 0, 3, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 10 (afterEvent e)).map (e :: ·)) next132).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2, 5], [4], [0], [3], [7], [6]] :: ·)) checked125)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [5], [4], [0, 3], [7], [6]] :: ·)) checked126)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2, 5], [4], [0, 3], [7], [6]] :: ·)) checked127)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [5], [4], [0], [3, 7], [6]] :: ·)) checked128)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2, 5], [4], [0], [3, 7], [6]] :: ·)) checked129)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [5], [4], [0, 3, 7], [6]] :: ·)) checked130)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2, 5], [4], [0, 3, 7], [6]] :: ·)) checked131)
      (rfl : ([] : List Schedule) = []))))))))))

def out138 : List Schedule := [] ++ (out121.map ([[1, 2], [0, 4], [5], [3], [6], [7]] :: ·) ++
  out122.map ([[1, 2], [0], [4, 5], [3], [6], [7]] :: ·) ++
  out123.map ([[1], [2], [0, 4, 5], [3], [6], [7]] :: ·) ++
  out124.map ([[1], [2], [0, 4, 5], [3, 6], [7]] :: ·) ++
  out132.map ([[1], [2], [0, 4, 5], [3], [6, 7]] :: ·) ++
  out133.map ([[1], [2], [0], [4], [5], [3, 6, 7]] :: ·) ++
  out134.map ([[1, 2], [0, 4], [5], [3, 6, 7]] :: ·) ++
  out135.map ([[1, 2], [0], [4, 5], [3, 6, 7]] :: ·) ++
  out136.map ([[1], [2], [0, 4, 5], [3, 6, 7]] :: ·) ++
  out137.map ([[1, 2], [0, 4, 5], [3, 6, 7]] :: ·) ++ [])

theorem checked138 : fastSearch 6 12 [1, 2, 0, 4, 5, 3, 6, 7] = out138 :=
  (fastSearch_step 6 11 [1, 2, 0, 4, 5, 3, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 2, 0, 4, 5, 3, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 11 (afterEvent e)).map (e :: ·)) next138).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [0, 4], [5], [3], [6], [7]] :: ·)) checked121)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [0], [4, 5], [3], [6], [7]] :: ·)) checked122)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [0, 4, 5], [3], [6], [7]] :: ·)) checked123)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [0, 4, 5], [3, 6], [7]] :: ·)) checked124)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [0, 4, 5], [3], [6, 7]] :: ·)) checked132)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [0], [4], [5], [3, 6, 7]] :: ·)) checked133)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [0, 4], [5], [3, 6, 7]] :: ·)) checked134)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [0], [4, 5], [3, 6, 7]] :: ·)) checked135)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [0, 4, 5], [3, 6, 7]] :: ·)) checked136)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [0, 4, 5], [3, 6, 7]] :: ·)) checked137)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out149 : List Schedule := [] ++ (out139.map ([[1, 4], [0, 5], [2], [3], [6], [7]] :: ·) ++
  out140.map ([[1, 4], [0], [5], [2, 3], [6], [7]] :: ·) ++
  out141.map ([[1], [4], [0, 5], [2, 3], [6], [7]] :: ·) ++
  out142.map ([[1, 4], [0, 5], [2, 3, 6], [7]] :: ·) ++
  out143.map ([[1, 4], [0, 5], [2, 3], [6, 7]] :: ·) ++
  out144.map ([[1], [4], [0], [5], [2], [3, 6, 7]] :: ·) ++
  out145.map ([[1, 4], [0, 5], [2], [3, 6, 7]] :: ·) ++
  out146.map ([[1, 4], [0], [5], [2, 3, 6, 7]] :: ·) ++
  out147.map ([[1], [4], [0, 5], [2, 3, 6, 7]] :: ·) ++
  out148.map ([[1, 4], [0, 5], [2, 3, 6, 7]] :: ·) ++ [])

theorem checked149 : fastSearch 6 11 [1, 4, 0, 5, 2, 3, 6, 7] = out149 :=
  (fastSearch_step 6 10 [1, 4, 0, 5, 2, 3, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 4, 0, 5, 2, 3, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 10 (afterEvent e)).map (e :: ·)) next149).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0, 5], [2], [3], [6], [7]] :: ·)) checked139)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0], [5], [2, 3], [6], [7]] :: ·)) checked140)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0, 5], [2, 3], [6], [7]] :: ·)) checked141)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0, 5], [2, 3, 6], [7]] :: ·)) checked142)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0, 5], [2, 3], [6, 7]] :: ·)) checked143)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0], [5], [2], [3, 6, 7]] :: ·)) checked144)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0, 5], [2], [3, 6, 7]] :: ·)) checked145)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0], [5], [2, 3, 6, 7]] :: ·)) checked146)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0, 5], [2, 3, 6, 7]] :: ·)) checked147)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0, 5], [2, 3, 6, 7]] :: ·)) checked148)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out152 : List Schedule := [] ++ (out149.map ([[1], [0, 4], [2, 5], [3], [6], [7]] :: ·) ++
  out150.map ([[1], [0], [4], [2], [5], [3, 6, 7]] :: ·) ++
  out151.map ([[1], [0, 4], [2, 5], [3, 6, 7]] :: ·) ++ [])

theorem checked152 : fastSearch 6 12 [1, 0, 4, 2, 5, 3, 6, 7] = out152 :=
  (fastSearch_step 6 11 [1, 0, 4, 2, 5, 3, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 4, 2, 5, 3, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 11 (afterEvent e)).map (e :: ·)) next152).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 4], [2, 5], [3], [6], [7]] :: ·)) checked149)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [4], [2], [5], [3, 6, 7]] :: ·)) checked150)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 4], [2, 5], [3, 6, 7]] :: ·)) checked151)
      (rfl : ([] : List Schedule) = []))))))

def out160 : List Schedule := [] ++ (out155.map ([[1, 4], [2], [0, 3], [5], [7], [6]] :: ·) ++
  out156.map ([[1, 4], [2], [0], [3, 5], [7], [6]] :: ·) ++
  out114.map ([[1], [4], [2], [0, 3, 5], [7], [6]] :: ·) ++
  out157.map ([[1, 4], [2], [0], [3], [5, 7], [6]] :: ·) ++
  out158.map ([[1], [4], [2], [0, 3], [5, 7], [6]] :: ·) ++
  out159.map ([[1], [4], [2], [0], [3, 5, 7], [6]] :: ·) ++ [])

theorem checked160 : fastSearch 6 12 [1, 4, 2, 0, 3, 5, 7, 6] = out160 :=
  (fastSearch_step 6 11 [1, 4, 2, 0, 3, 5, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 4, 2, 0, 3, 5, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 11 (afterEvent e)).map (e :: ·)) next160).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [2], [0, 3], [5], [7], [6]] :: ·)) checked155)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [2], [0], [3, 5], [7], [6]] :: ·)) checked156)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [2], [0, 3, 5], [7], [6]] :: ·)) checked114)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [2], [0], [3], [5, 7], [6]] :: ·)) checked157)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [2], [0, 3], [5, 7], [6]] :: ·)) checked158)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [2], [0], [3, 5, 7], [6]] :: ·)) checked159)
      (rfl : ([] : List Schedule) = [])))))))))

def out166 : List Schedule := [] ++ (out120.map ([[1], [0, 2, 4], [3], [5], [6], [7]] :: ·) ++
  out138.map ([[1], [0, 2], [4], [3, 5], [6], [7]] :: ·) ++
  out152.map ([[1], [0], [2, 4], [3, 5], [6], [7]] :: ·) ++
  out153.map ([[1], [0, 2, 4], [3], [5, 6], [7]] :: ·) ++
  out154.map ([[1], [0, 2, 4], [3, 5, 6], [7]] :: ·) ++
  out160.map ([[1], [0, 2, 4], [3], [5], [6, 7]] :: ·) ++
  out161.map ([[1], [0], [2], [4], [3], [5, 6, 7]] :: ·) ++
  out162.map ([[1], [0, 2, 4], [3], [5, 6, 7]] :: ·) ++
  out163.map ([[1], [0, 2], [4], [3, 5, 6, 7]] :: ·) ++
  out164.map ([[1], [0], [2, 4], [3, 5, 6, 7]] :: ·) ++
  out165.map ([[1], [0, 2, 4], [3, 5, 6, 7]] :: ·) ++ [])

theorem checked166 : fastSearch 6 13 [1, 0, 2, 4, 3, 5, 6, 7] = out166 :=
  (fastSearch_step 6 12 [1, 0, 2, 4, 3, 5, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 2, 4, 3, 5, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 12 (afterEvent e)).map (e :: ·)) next166).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2, 4], [3], [5], [6], [7]] :: ·)) checked120)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2], [4], [3, 5], [6], [7]] :: ·)) checked138)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [2, 4], [3, 5], [6], [7]] :: ·)) checked152)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2, 4], [3], [5, 6], [7]] :: ·)) checked153)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2, 4], [3, 5, 6], [7]] :: ·)) checked154)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2, 4], [3], [5], [6, 7]] :: ·)) checked160)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [2], [4], [3], [5, 6, 7]] :: ·)) checked161)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2, 4], [3], [5, 6, 7]] :: ·)) checked162)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2], [4], [3, 5, 6, 7]] :: ·)) checked163)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [2, 4], [3, 5, 6, 7]] :: ·)) checked164)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2, 4], [3, 5, 6, 7]] :: ·)) checked165)
      (rfl : ([] : List Schedule) = []))))))))))))))

def out177 : List Schedule := [] ++ (out167.map ([[2, 4], [0, 3], [1], [5], [6], [7]] :: ·) ++
  out168.map ([[2, 4], [0], [3], [1, 5], [6], [7]] :: ·) ++
  out169.map ([[2], [4], [0, 3], [1, 5], [6], [7]] :: ·) ++
  out170.map ([[2, 4], [0, 3], [1, 5, 6], [7]] :: ·) ++
  out171.map ([[2, 4], [0, 3], [1, 5], [6, 7]] :: ·) ++
  out172.map ([[2], [4], [0], [3], [1], [5, 6, 7]] :: ·) ++
  out173.map ([[2, 4], [0, 3], [1], [5, 6, 7]] :: ·) ++
  out174.map ([[2, 4], [0], [3], [1, 5, 6, 7]] :: ·) ++
  out175.map ([[2], [4], [0, 3], [1, 5, 6, 7]] :: ·) ++
  out176.map ([[2, 4], [0, 3], [1, 5, 6, 7]] :: ·) ++ [])

theorem checked177 : fastSearch 6 11 [2, 4, 0, 3, 1, 5, 6, 7] = out177 :=
  (fastSearch_step 6 10 [2, 4, 0, 3, 1, 5, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [2, 4, 0, 3, 1, 5, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 10 (afterEvent e)).map (e :: ·)) next177).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [0, 3], [1], [5], [6], [7]] :: ·)) checked167)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [0], [3], [1, 5], [6], [7]] :: ·)) checked168)
      (congrArg₂ List.append (congrArg (List.map ([[2], [4], [0, 3], [1, 5], [6], [7]] :: ·)) checked169)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [0, 3], [1, 5, 6], [7]] :: ·)) checked170)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [0, 3], [1, 5], [6, 7]] :: ·)) checked171)
      (congrArg₂ List.append (congrArg (List.map ([[2], [4], [0], [3], [1], [5, 6, 7]] :: ·)) checked172)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [0, 3], [1], [5, 6, 7]] :: ·)) checked173)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [0], [3], [1, 5, 6, 7]] :: ·)) checked174)
      (congrArg₂ List.append (congrArg (List.map ([[2], [4], [0, 3], [1, 5, 6, 7]] :: ·)) checked175)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [0, 3], [1, 5, 6, 7]] :: ·)) checked176)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out188 : List Schedule := [] ++ (out178.map ([[2, 4], [0, 1], [5], [3], [6], [7]] :: ·) ++
  out179.map ([[2, 4], [0], [1, 5], [3], [6], [7]] :: ·) ++
  out180.map ([[2], [4], [0, 1, 5], [3], [6], [7]] :: ·) ++
  out181.map ([[2], [4], [0, 1, 5], [3, 6], [7]] :: ·) ++
  out182.map ([[2], [4], [0, 1, 5], [3], [6, 7]] :: ·) ++
  out183.map ([[2], [4], [0], [1], [5], [3, 6, 7]] :: ·) ++
  out184.map ([[2, 4], [0, 1], [5], [3, 6, 7]] :: ·) ++
  out185.map ([[2, 4], [0], [1, 5], [3, 6, 7]] :: ·) ++
  out186.map ([[2], [4], [0, 1, 5], [3, 6, 7]] :: ·) ++
  out187.map ([[2, 4], [0, 1, 5], [3, 6, 7]] :: ·) ++ [])

theorem checked188 : fastSearch 6 11 [2, 4, 0, 1, 5, 3, 6, 7] = out188 :=
  (fastSearch_step 6 10 [2, 4, 0, 1, 5, 3, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [2, 4, 0, 1, 5, 3, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 10 (afterEvent e)).map (e :: ·)) next188).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [0, 1], [5], [3], [6], [7]] :: ·)) checked178)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [0], [1, 5], [3], [6], [7]] :: ·)) checked179)
      (congrArg₂ List.append (congrArg (List.map ([[2], [4], [0, 1, 5], [3], [6], [7]] :: ·)) checked180)
      (congrArg₂ List.append (congrArg (List.map ([[2], [4], [0, 1, 5], [3, 6], [7]] :: ·)) checked181)
      (congrArg₂ List.append (congrArg (List.map ([[2], [4], [0, 1, 5], [3], [6, 7]] :: ·)) checked182)
      (congrArg₂ List.append (congrArg (List.map ([[2], [4], [0], [1], [5], [3, 6, 7]] :: ·)) checked183)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [0, 1], [5], [3, 6, 7]] :: ·)) checked184)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [0], [1, 5], [3, 6, 7]] :: ·)) checked185)
      (congrArg₂ List.append (congrArg (List.map ([[2], [4], [0, 1, 5], [3, 6, 7]] :: ·)) checked186)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [0, 1, 5], [3, 6, 7]] :: ·)) checked187)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out197 : List Schedule := [] ++ (out177.map ([[2], [0, 4], [1, 3], [5], [6], [7]] :: ·) ++
  out188.map ([[2], [0, 4], [1], [3, 5], [6], [7]] :: ·) ++
  out189.map ([[2], [0], [4], [1, 3, 5], [6], [7]] :: ·) ++
  out190.map ([[2], [0, 4], [1, 3, 5, 6], [7]] :: ·) ++
  out191.map ([[2], [0], [4], [1, 3, 5], [6, 7]] :: ·) ++
  out192.map ([[2], [0], [4], [1], [3], [5, 6, 7]] :: ·) ++
  out193.map ([[2], [0, 4], [1, 3], [5, 6, 7]] :: ·) ++
  out194.map ([[2], [0, 4], [1], [3, 5, 6, 7]] :: ·) ++
  out195.map ([[2], [0], [4], [1, 3, 5, 6, 7]] :: ·) ++
  out196.map ([[2], [0, 4], [1, 3, 5, 6, 7]] :: ·) ++ [])

theorem checked197 : fastSearch 6 12 [2, 0, 4, 1, 3, 5, 6, 7] = out197 :=
  (fastSearch_step 6 11 [2, 0, 4, 1, 3, 5, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [2, 0, 4, 1, 3, 5, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 11 (afterEvent e)).map (e :: ·)) next197).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 4], [1, 3], [5], [6], [7]] :: ·)) checked177)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 4], [1], [3, 5], [6], [7]] :: ·)) checked188)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [4], [1, 3, 5], [6], [7]] :: ·)) checked189)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 4], [1, 3, 5, 6], [7]] :: ·)) checked190)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [4], [1, 3, 5], [6, 7]] :: ·)) checked191)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [4], [1], [3], [5, 6, 7]] :: ·)) checked192)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 4], [1, 3], [5, 6, 7]] :: ·)) checked193)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 4], [1], [3, 5, 6, 7]] :: ·)) checked194)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [4], [1, 3, 5, 6, 7]] :: ·)) checked195)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 4], [1, 3, 5, 6, 7]] :: ·)) checked196)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out210 : List Schedule := [] ++ (out198.map ([[2], [0, 1, 4], [5], [3], [6], [7]] :: ·) ++
  out122.map ([[2], [0, 1], [4, 5], [3], [6], [7]] :: ·) ++
  out199.map ([[2], [0], [1, 4, 5], [3], [6], [7]] :: ·) ++
  out200.map ([[2], [0, 1, 4], [5], [3, 6], [7]] :: ·) ++
  out201.map ([[2], [0], [1, 4, 5], [3, 6], [7]] :: ·) ++
  out202.map ([[2], [0, 1, 4, 5], [3, 6], [7]] :: ·) ++
  out203.map ([[2], [0, 1, 4], [5], [3], [6, 7]] :: ·) ++
  out204.map ([[2], [0], [1, 4, 5], [3], [6, 7]] :: ·) ++
  out205.map ([[2], [0, 1, 4, 5], [3], [6, 7]] :: ·) ++
  out206.map ([[2], [0], [1], [4], [5], [3, 6, 7]] :: ·) ++
  out207.map ([[2], [0, 1, 4], [5], [3, 6, 7]] :: ·) ++
  out135.map ([[2], [0, 1], [4, 5], [3, 6, 7]] :: ·) ++
  out208.map ([[2], [0], [1, 4, 5], [3, 6, 7]] :: ·) ++
  out209.map ([[2], [0, 1, 4, 5], [3, 6, 7]] :: ·) ++ [])

theorem checked210 : fastSearch 6 12 [2, 0, 1, 4, 5, 3, 6, 7] = out210 :=
  (fastSearch_step 6 11 [2, 0, 1, 4, 5, 3, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [2, 0, 1, 4, 5, 3, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 11 (afterEvent e)).map (e :: ·)) next210).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 1, 4], [5], [3], [6], [7]] :: ·)) checked198)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 1], [4, 5], [3], [6], [7]] :: ·)) checked122)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [1, 4, 5], [3], [6], [7]] :: ·)) checked199)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 1, 4], [5], [3, 6], [7]] :: ·)) checked200)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [1, 4, 5], [3, 6], [7]] :: ·)) checked201)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 1, 4, 5], [3, 6], [7]] :: ·)) checked202)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 1, 4], [5], [3], [6, 7]] :: ·)) checked203)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [1, 4, 5], [3], [6, 7]] :: ·)) checked204)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 1, 4, 5], [3], [6, 7]] :: ·)) checked205)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [1], [4], [5], [3, 6, 7]] :: ·)) checked206)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 1, 4], [5], [3, 6, 7]] :: ·)) checked207)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 1], [4, 5], [3, 6, 7]] :: ·)) checked135)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [1, 4, 5], [3, 6, 7]] :: ·)) checked208)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 1, 4, 5], [3, 6, 7]] :: ·)) checked209)
      (rfl : ([] : List Schedule) = [])))))))))))))))))

def out223 : List Schedule := [] ++ (out212.map ([[2], [0, 4, 5], [1], [3], [6], [7]] :: ·) ++
  out213.map ([[2], [0, 4], [5], [1, 3], [6], [7]] :: ·) ++
  out214.map ([[2], [0], [4, 5], [1, 3], [6], [7]] :: ·) ++
  out215.map ([[2], [0, 4, 5], [1], [3, 6], [7]] :: ·) ++
  out216.map ([[2], [0, 4, 5], [1, 3, 6], [7]] :: ·) ++
  out217.map ([[2], [0, 4, 5], [1], [3], [6, 7]] :: ·) ++
  out218.map ([[2], [0], [4], [5], [1], [3, 6, 7]] :: ·) ++
  out219.map ([[2], [0, 4, 5], [1], [3, 6, 7]] :: ·) ++
  out220.map ([[2], [0, 4], [5], [1, 3, 6, 7]] :: ·) ++
  out221.map ([[2], [0], [4, 5], [1, 3, 6, 7]] :: ·) ++
  out222.map ([[2], [0, 4, 5], [1, 3, 6, 7]] :: ·) ++ [])

theorem checked223 : fastSearch 6 11 [2, 0, 4, 5, 1, 3, 6, 7] = out223 :=
  (fastSearch_step 6 10 [2, 0, 4, 5, 1, 3, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [2, 0, 4, 5, 1, 3, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 10 (afterEvent e)).map (e :: ·)) next223).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 4, 5], [1], [3], [6], [7]] :: ·)) checked212)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 4], [5], [1, 3], [6], [7]] :: ·)) checked213)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [4, 5], [1, 3], [6], [7]] :: ·)) checked214)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 4, 5], [1], [3, 6], [7]] :: ·)) checked215)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 4, 5], [1, 3, 6], [7]] :: ·)) checked216)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 4, 5], [1], [3], [6, 7]] :: ·)) checked217)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [4], [5], [1], [3, 6, 7]] :: ·)) checked218)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 4, 5], [1], [3, 6, 7]] :: ·)) checked219)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 4], [5], [1, 3, 6, 7]] :: ·)) checked220)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [4, 5], [1, 3, 6, 7]] :: ·)) checked221)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 4, 5], [1, 3, 6, 7]] :: ·)) checked222)
      (rfl : ([] : List Schedule) = []))))))))))))))

def out234 : List Schedule := [] ++ (out224.map ([[0, 4], [2, 5], [1], [3], [6], [7]] :: ·) ++
  out225.map ([[0, 4], [2], [5], [1, 3], [6], [7]] :: ·) ++
  out226.map ([[0], [4], [2, 5], [1, 3], [6], [7]] :: ·) ++
  out227.map ([[0, 4], [2, 5], [1, 3, 6], [7]] :: ·) ++
  out228.map ([[0, 4], [2, 5], [1, 3], [6, 7]] :: ·) ++
  out229.map ([[0], [4], [2], [5], [1], [3, 6, 7]] :: ·) ++
  out230.map ([[0, 4], [2, 5], [1], [3, 6, 7]] :: ·) ++
  out231.map ([[0, 4], [2], [5], [1, 3, 6, 7]] :: ·) ++
  out232.map ([[0], [4], [2, 5], [1, 3, 6, 7]] :: ·) ++
  out233.map ([[0, 4], [2, 5], [1, 3, 6, 7]] :: ·) ++ [])

theorem checked234 : fastSearch 6 11 [0, 4, 2, 5, 1, 3, 6, 7] = out234 :=
  (fastSearch_step 6 10 [0, 4, 2, 5, 1, 3, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 4, 2, 5, 1, 3, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 10 (afterEvent e)).map (e :: ·)) next234).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [2, 5], [1], [3], [6], [7]] :: ·)) checked224)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [2], [5], [1, 3], [6], [7]] :: ·)) checked225)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [2, 5], [1, 3], [6], [7]] :: ·)) checked226)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [2, 5], [1, 3, 6], [7]] :: ·)) checked227)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [2, 5], [1, 3], [6, 7]] :: ·)) checked228)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [2], [5], [1], [3, 6, 7]] :: ·)) checked229)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [2, 5], [1], [3, 6, 7]] :: ·)) checked230)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [2], [5], [1, 3, 6, 7]] :: ·)) checked231)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [2, 5], [1, 3, 6, 7]] :: ·)) checked232)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [2, 5], [1, 3, 6, 7]] :: ·)) checked233)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out242 : List Schedule := [] ++ (out211.map ([[0, 2, 4], [1], [5], [3], [6], [7]] :: ·) ++
  out223.map ([[0, 2], [4], [1, 5], [3], [6], [7]] :: ·) ++
  out234.map ([[0], [2, 4], [1, 5], [3], [6], [7]] :: ·) ++
  out235.map ([[0, 2, 4], [1], [5], [3, 6], [7]] :: ·) ++
  out236.map ([[0, 2, 4], [1], [5], [3], [6, 7]] :: ·) ++
  out237.map ([[0], [2], [4], [1], [5], [3, 6, 7]] :: ·) ++
  out238.map ([[0, 2, 4], [1], [5], [3, 6, 7]] :: ·) ++
  out239.map ([[0, 2], [4], [1, 5], [3, 6, 7]] :: ·) ++
  out240.map ([[0], [2, 4], [1, 5], [3, 6, 7]] :: ·) ++
  out241.map ([[0, 2, 4], [1, 5], [3, 6, 7]] :: ·) ++ [])

theorem checked242 : fastSearch 6 12 [0, 2, 4, 1, 5, 3, 6, 7] = out242 :=
  (fastSearch_step 6 11 [0, 2, 4, 1, 5, 3, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 4, 1, 5, 3, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 11 (afterEvent e)).map (e :: ·)) next242).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 4], [1], [5], [3], [6], [7]] :: ·)) checked211)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [4], [1, 5], [3], [6], [7]] :: ·)) checked223)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 4], [1, 5], [3], [6], [7]] :: ·)) checked234)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 4], [1], [5], [3, 6], [7]] :: ·)) checked235)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 4], [1], [5], [3], [6, 7]] :: ·)) checked236)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [4], [1], [5], [3, 6, 7]] :: ·)) checked237)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 4], [1], [5], [3, 6, 7]] :: ·)) checked238)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [4], [1, 5], [3, 6, 7]] :: ·)) checked239)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 4], [1, 5], [3, 6, 7]] :: ·)) checked240)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 4], [1, 5], [3, 6, 7]] :: ·)) checked241)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out258 : List Schedule := [] ++ (out248.map ([[2, 4, 5], [0], [1], [7], [3], [6]] :: ·) ++
  out249.map ([[2, 4], [5], [0, 1], [7], [3], [6]] :: ·) ++
  out250.map ([[2], [4, 5], [0, 1], [7], [3], [6]] :: ·) ++
  out251.map ([[2, 4], [5], [0], [1, 7], [3], [6]] :: ·) ++
  out252.map ([[2], [4, 5], [0], [1, 7], [3], [6]] :: ·) ++
  out253.map ([[2], [4], [5], [0, 1, 7], [3], [6]] :: ·) ++
  out254.map ([[2, 4, 5], [0, 1, 7], [3], [6]] :: ·) ++
  out255.map ([[2, 4, 5], [0], [1], [7], [3, 6]] :: ·) ++
  out256.map ([[2], [4], [5], [0, 1, 7], [3, 6]] :: ·) ++
  out257.map ([[2, 4, 5], [0, 1, 7], [3, 6]] :: ·) ++ [])

theorem checked258 : fastSearch 6 10 [2, 4, 5, 0, 1, 7, 3, 6] = out258 :=
  (fastSearch_step 6 9 [2, 4, 5, 0, 1, 7, 3, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [2, 4, 5, 0, 1, 7, 3, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 9 (afterEvent e)).map (e :: ·)) next258).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4, 5], [0], [1], [7], [3], [6]] :: ·)) checked248)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [5], [0, 1], [7], [3], [6]] :: ·)) checked249)
      (congrArg₂ List.append (congrArg (List.map ([[2], [4, 5], [0, 1], [7], [3], [6]] :: ·)) checked250)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4], [5], [0], [1, 7], [3], [6]] :: ·)) checked251)
      (congrArg₂ List.append (congrArg (List.map ([[2], [4, 5], [0], [1, 7], [3], [6]] :: ·)) checked252)
      (congrArg₂ List.append (congrArg (List.map ([[2], [4], [5], [0, 1, 7], [3], [6]] :: ·)) checked253)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4, 5], [0, 1, 7], [3], [6]] :: ·)) checked254)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4, 5], [0], [1], [7], [3, 6]] :: ·)) checked255)
      (congrArg₂ List.append (congrArg (List.map ([[2], [4], [5], [0, 1, 7], [3, 6]] :: ·)) checked256)
      (congrArg₂ List.append (congrArg (List.map ([[2, 4, 5], [0, 1, 7], [3, 6]] :: ·)) checked257)
      (rfl : ([] : List Schedule) = [])))))))))))))

end MarkedDeterminantCoverage6
