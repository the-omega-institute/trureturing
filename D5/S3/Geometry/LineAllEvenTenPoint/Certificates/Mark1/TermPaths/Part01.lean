/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/TermPaths/Part01
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/TermPaths/Part01.checked14
   digest: Combine exact sweep branches for mark 1. -/
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.FastReduction0
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.FastReduction1
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.FastReduction2
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.FastReduction3
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.FastReduction4
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.FastReduction5
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.FastReduction6
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.FastReduction7
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.FastReduction8
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.FastReduction9
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.FastReduction10
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.FastReduction11
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.FastReduction12
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.FastReduction13
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.FastReduction14
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.FastReduction15
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.FastReduction16
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.FastReduction17
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.FastReduction18
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.FastReduction19
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.FastReduction20
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.FastReduction21
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.FastReduction22
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.FastReduction23
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.FastReduction24
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.FastReduction25
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.FastReduction26
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.FastReduction27
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.FastReduction28
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.FastReduction29
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.FastReduction30
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.FastReduction31
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.FastReduction32
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.FastReduction33
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.FastReduction34
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.FastReduction35
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.FastReduction36
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.FastReduction37

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage1

set_option maxRecDepth 200000
set_option maxHeartbeats 0

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

def out14 : List Schedule := [] ++ (out0.map ([[2], [1], [0, 3, 4], [5], [6], [7]] :: ·) ++
  out1.map ([[2], [1], [0, 3], [4, 5], [6], [7]] :: ·) ++
  out2.map ([[2], [1], [0], [3, 4, 5], [6], [7]] :: ·) ++
  out3.map ([[2], [1], [0, 3], [4], [5, 6], [7]] :: ·) ++
  out4.map ([[2], [1], [0], [3, 4], [5, 6], [7]] :: ·) ++
  out5.map ([[2], [1], [0], [3], [4, 5, 6], [7]] :: ·) ++
  out6.map ([[2], [1], [0, 3, 4, 5, 6], [7]] :: ·) ++
  out7.map ([[2], [1], [0, 3], [4], [5], [6, 7]] :: ·) ++
  out8.map ([[2], [1], [0], [3, 4], [5], [6, 7]] :: ·) ++
  out9.map ([[2], [1], [0], [3], [4, 5], [6, 7]] :: ·) ++
  out10.map ([[2], [1], [0], [3], [4], [5, 6, 7]] :: ·) ++
  out11.map ([[2], [1], [0, 3, 4], [5, 6, 7]] :: ·) ++
  out12.map ([[2], [1], [0], [3, 4, 5, 6, 7]] :: ·) ++
  out13.map ([[2], [1], [0, 3, 4, 5, 6, 7]] :: ·) ++ [])

theorem checked14 : fastSearch 1 13 [2, 1, 0, 3, 4, 5, 6, 7] = out14 :=
  (fastSearch_step 1 12 [2, 1, 0, 3, 4, 5, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [2, 1, 0, 3, 4, 5, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 12 (afterEvent e)).map (e :: ·)) next14).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1], [0, 3, 4], [5], [6], [7]] :: ·)) checked0)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1], [0, 3], [4, 5], [6], [7]] :: ·)) checked1)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1], [0], [3, 4, 5], [6], [7]] :: ·)) checked2)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1], [0, 3], [4], [5, 6], [7]] :: ·)) checked3)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1], [0], [3, 4], [5, 6], [7]] :: ·)) checked4)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1], [0], [3], [4, 5, 6], [7]] :: ·)) checked5)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1], [0, 3, 4, 5, 6], [7]] :: ·)) checked6)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1], [0, 3], [4], [5], [6, 7]] :: ·)) checked7)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1], [0], [3, 4], [5], [6, 7]] :: ·)) checked8)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1], [0], [3], [4, 5], [6, 7]] :: ·)) checked9)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1], [0], [3], [4], [5, 6, 7]] :: ·)) checked10)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1], [0, 3, 4], [5, 6, 7]] :: ·)) checked11)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1], [0], [3, 4, 5, 6, 7]] :: ·)) checked12)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1], [0, 3, 4, 5, 6, 7]] :: ·)) checked13)
      (rfl : ([] : List Schedule) = [])))))))))))))))))

def out20 : List Schedule := [] ++ (out17.map ([[1], [0, 4], [3, 6], [5], [2], [7]] :: ·) ++
  out18.map ([[1], [0, 4], [3], [6], [5], [2, 7]] :: ·) ++
  out19.map ([[1], [0], [4], [3, 6], [5], [2, 7]] :: ·) ++ [])

theorem checked20 : fastSearch 1 12 [1, 0, 4, 3, 6, 5, 2, 7] = out20 :=
  (fastSearch_step 1 11 [1, 0, 4, 3, 6, 5, 2, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 4, 3, 6, 5, 2, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 11 (afterEvent e)).map (e :: ·)) next20).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 4], [3, 6], [5], [2], [7]] :: ·)) checked17)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 4], [3], [6], [5], [2, 7]] :: ·)) checked18)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [4], [3, 6], [5], [2, 7]] :: ·)) checked19)
      (rfl : ([] : List Schedule) = []))))))

def out32 : List Schedule := [] ++ (out15.map ([[0, 1, 4], [3], [2], [5], [6], [7]] :: ·) ++
  out16.map ([[0], [1], [4], [3], [2, 5, 6], [7]] :: ·) ++
  out20.map ([[0, 1], [4], [3], [2, 5, 6], [7]] :: ·) ++
  out21.map ([[0], [1, 4], [3], [2, 5, 6], [7]] :: ·) ++
  out22.map ([[0, 1, 4], [3], [2, 5, 6], [7]] :: ·) ++
  out23.map ([[0], [1], [4], [3], [2, 5], [6, 7]] :: ·) ++
  out24.map ([[0, 1, 4], [3], [2, 5], [6, 7]] :: ·) ++
  out25.map ([[0], [1], [4], [3], [2], [5, 6, 7]] :: ·) ++
  out26.map ([[0, 1], [4], [3], [2], [5, 6, 7]] :: ·) ++
  out27.map ([[0], [1, 4], [3], [2], [5, 6, 7]] :: ·) ++
  out28.map ([[0, 1, 4], [3], [2], [5, 6, 7]] :: ·) ++
  out29.map ([[0, 1], [4], [3], [2, 5, 6, 7]] :: ·) ++
  out30.map ([[0], [1, 4], [3], [2, 5, 6, 7]] :: ·) ++
  out31.map ([[0, 1, 4], [3], [2, 5, 6, 7]] :: ·) ++ [])

theorem checked32 : fastSearch 1 13 [0, 1, 4, 3, 2, 5, 6, 7] = out32 :=
  (fastSearch_step 1 12 [0, 1, 4, 3, 2, 5, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 4, 3, 2, 5, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 12 (afterEvent e)).map (e :: ·)) next32).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [3], [2], [5], [6], [7]] :: ·)) checked15)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4], [3], [2, 5, 6], [7]] :: ·)) checked16)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [4], [3], [2, 5, 6], [7]] :: ·)) checked20)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4], [3], [2, 5, 6], [7]] :: ·)) checked21)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [3], [2, 5, 6], [7]] :: ·)) checked22)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4], [3], [2, 5], [6, 7]] :: ·)) checked23)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [3], [2, 5], [6, 7]] :: ·)) checked24)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4], [3], [2], [5, 6, 7]] :: ·)) checked25)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [4], [3], [2], [5, 6, 7]] :: ·)) checked26)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4], [3], [2], [5, 6, 7]] :: ·)) checked27)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [3], [2], [5, 6, 7]] :: ·)) checked28)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [4], [3], [2, 5, 6, 7]] :: ·)) checked29)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4], [3], [2, 5, 6, 7]] :: ·)) checked30)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [3], [2, 5, 6, 7]] :: ·)) checked31)
      (rfl : ([] : List Schedule) = [])))))))))))))))))

def out40 : List Schedule := [] ++ (out36.map ([[1], [4], [0, 5], [3, 6], [2], [7]] :: ·) ++
  out37.map ([[1], [4], [0, 5], [3], [6], [2, 7]] :: ·) ++
  out38.map ([[1], [4], [0], [5], [3, 6], [2, 7]] :: ·) ++
  out39.map ([[1, 4], [0, 5], [3, 6], [2, 7]] :: ·) ++ [])

theorem checked40 : fastSearch 1 11 [1, 4, 0, 5, 3, 6, 2, 7] = out40 :=
  (fastSearch_step 1 10 [1, 4, 0, 5, 3, 6, 2, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 4, 0, 5, 3, 6, 2, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 10 (afterEvent e)).map (e :: ·)) next40).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0, 5], [3, 6], [2], [7]] :: ·)) checked36)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0, 5], [3], [6], [2, 7]] :: ·)) checked37)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0], [5], [3, 6], [2, 7]] :: ·)) checked38)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0, 5], [3, 6], [2, 7]] :: ·)) checked39)
      (rfl : ([] : List Schedule) = [])))))))

def out47 : List Schedule := [] ++ (out33.map ([[1], [4], [0, 3, 5], [2], [6], [7]] :: ·) ++
  out34.map ([[1, 4], [0, 3, 5], [2], [6], [7]] :: ·) ++
  out35.map ([[1], [4], [0, 3], [5], [2, 6], [7]] :: ·) ++
  out40.map ([[1], [4], [0], [3, 5], [2, 6], [7]] :: ·) ++
  out41.map ([[1], [4], [0, 3], [5], [2], [6, 7]] :: ·) ++
  out42.map ([[1], [4], [0], [3, 5], [2], [6, 7]] :: ·) ++
  out43.map ([[1], [4], [0], [3], [5], [2, 6, 7]] :: ·) ++
  out44.map ([[1, 4], [0], [3], [5], [2, 6, 7]] :: ·) ++
  out45.map ([[1], [4], [0, 3, 5], [2, 6, 7]] :: ·) ++
  out46.map ([[1, 4], [0, 3, 5], [2, 6, 7]] :: ·) ++ [])

theorem checked47 : fastSearch 1 12 [1, 4, 0, 3, 5, 2, 6, 7] = out47 :=
  (fastSearch_step 1 11 [1, 4, 0, 3, 5, 2, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 4, 0, 3, 5, 2, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 11 (afterEvent e)).map (e :: ·)) next47).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0, 3, 5], [2], [6], [7]] :: ·)) checked33)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0, 3, 5], [2], [6], [7]] :: ·)) checked34)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0, 3], [5], [2, 6], [7]] :: ·)) checked35)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0], [3, 5], [2, 6], [7]] :: ·)) checked40)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0, 3], [5], [2], [6, 7]] :: ·)) checked41)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0], [3, 5], [2], [6, 7]] :: ·)) checked42)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0], [3], [5], [2, 6, 7]] :: ·)) checked43)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0], [3], [5], [2, 6, 7]] :: ·)) checked44)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0, 3, 5], [2, 6, 7]] :: ·)) checked45)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0, 3, 5], [2, 6, 7]] :: ·)) checked46)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out52 : List Schedule := [] ++ (out48.map ([[1], [4], [0, 3], [2, 6], [5], [7]] :: ·) ++
  out49.map ([[1], [4], [0, 3], [2], [6], [5, 7]] :: ·) ++
  out50.map ([[1], [4], [0], [3], [2, 6], [5, 7]] :: ·) ++
  out51.map ([[1, 4], [0, 3], [2, 6], [5, 7]] :: ·) ++ [])

theorem checked52 : fastSearch 1 12 [1, 4, 0, 3, 2, 6, 5, 7] = out52 :=
  (fastSearch_step 1 11 [1, 4, 0, 3, 2, 6, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 4, 0, 3, 2, 6, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 11 (afterEvent e)).map (e :: ·)) next52).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0, 3], [2, 6], [5], [7]] :: ·)) checked48)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0, 3], [2], [6], [5, 7]] :: ·)) checked49)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0], [3], [2, 6], [5, 7]] :: ·)) checked50)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0, 3], [2, 6], [5, 7]] :: ·)) checked51)
      (rfl : ([] : List Schedule) = [])))))))

def out56 : List Schedule := [] ++ (out41.map ([[1], [4], [0, 3], [2, 5], [7], [6]] :: ·) ++
  out53.map ([[1], [4], [0, 3], [2], [5, 7], [6]] :: ·) ++
  out54.map ([[1], [4], [0], [3], [2, 5, 7], [6]] :: ·) ++
  out55.map ([[1, 4], [0], [3], [2, 5, 7], [6]] :: ·) ++ [])

theorem checked56 : fastSearch 1 12 [1, 4, 0, 3, 2, 5, 7, 6] = out56 :=
  (fastSearch_step 1 11 [1, 4, 0, 3, 2, 5, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 4, 0, 3, 2, 5, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 11 (afterEvent e)).map (e :: ·)) next56).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0, 3], [2, 5], [7], [6]] :: ·)) checked41)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0, 3], [2], [5, 7], [6]] :: ·)) checked53)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0], [3], [2, 5, 7], [6]] :: ·)) checked54)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0], [3], [2, 5, 7], [6]] :: ·)) checked55)
      (rfl : ([] : List Schedule) = [])))))))

def out65 : List Schedule := [] ++ (out58.map ([[1], [0, 4, 5], [3], [7], [2], [6]] :: ·) ++
  out59.map ([[1], [0, 4], [5], [3, 7], [2], [6]] :: ·) ++
  out60.map ([[1], [0], [4, 5], [3, 7], [2], [6]] :: ·) ++
  out61.map ([[1], [0, 4], [5], [3], [7], [2, 6]] :: ·) ++
  out62.map ([[1], [0], [4, 5], [3], [7], [2, 6]] :: ·) ++
  out63.map ([[1], [0], [4], [5], [3, 7], [2, 6]] :: ·) ++
  out64.map ([[1], [0, 4, 5], [3, 7], [2, 6]] :: ·) ++ [])

theorem checked65 : fastSearch 1 11 [1, 0, 4, 5, 3, 7, 2, 6] = out65 :=
  (fastSearch_step 1 10 [1, 0, 4, 5, 3, 7, 2, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 4, 5, 3, 7, 2, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 10 (afterEvent e)).map (e :: ·)) next65).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 4, 5], [3], [7], [2], [6]] :: ·)) checked58)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 4], [5], [3, 7], [2], [6]] :: ·)) checked59)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [4, 5], [3, 7], [2], [6]] :: ·)) checked60)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 4], [5], [3], [7], [2, 6]] :: ·)) checked61)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [4, 5], [3], [7], [2, 6]] :: ·)) checked62)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [4], [5], [3, 7], [2, 6]] :: ·)) checked63)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 4, 5], [3, 7], [2, 6]] :: ·)) checked64)
      (rfl : ([] : List Schedule) = []))))))))))

def out66 : List Schedule := [] ++ (out42.map ([[1], [0, 4], [3, 5], [2], [7], [6]] :: ·) ++
  out57.map ([[1], [0, 4], [3], [5], [2, 7], [6]] :: ·) ++
  out65.map ([[1], [0], [4], [3, 5], [2, 7], [6]] :: ·) ++ [])

theorem checked66 : fastSearch 1 12 [1, 0, 4, 3, 5, 2, 7, 6] = out66 :=
  (fastSearch_step 1 11 [1, 0, 4, 3, 5, 2, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 4, 3, 5, 2, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 11 (afterEvent e)).map (e :: ·)) next66).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 4], [3, 5], [2], [7], [6]] :: ·)) checked42)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 4], [3], [5], [2, 7], [6]] :: ·)) checked57)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [4], [3, 5], [2, 7], [6]] :: ·)) checked65)
      (rfl : ([] : List Schedule) = []))))))

def out67 : List Schedule := [] ++ (out47.map ([[1], [0, 4], [3], [2, 5], [6], [7]] :: ·) ++
  out52.map ([[1], [0, 4], [3], [2], [5, 6], [7]] :: ·) ++
  out20.map ([[1], [0], [4], [3], [2, 5, 6], [7]] :: ·) ++
  out56.map ([[1], [0, 4], [3], [2], [5], [6, 7]] :: ·) ++
  out66.map ([[1], [0], [4], [3], [2, 5], [6, 7]] :: ·) ++
  out26.map ([[1], [0], [4], [3], [2], [5, 6, 7]] :: ·) ++ [])

theorem checked67 : fastSearch 1 13 [1, 0, 4, 3, 2, 5, 6, 7] = out67 :=
  (fastSearch_step 1 12 [1, 0, 4, 3, 2, 5, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 4, 3, 2, 5, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 12 (afterEvent e)).map (e :: ·)) next67).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 4], [3], [2, 5], [6], [7]] :: ·)) checked47)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 4], [3], [2], [5, 6], [7]] :: ·)) checked52)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [4], [3], [2, 5, 6], [7]] :: ·)) checked20)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 4], [3], [2], [5], [6, 7]] :: ·)) checked56)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [4], [3], [2, 5], [6, 7]] :: ·)) checked66)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [4], [3], [2], [5, 6, 7]] :: ·)) checked26)
      (rfl : ([] : List Schedule) = [])))))))))

def out76 : List Schedule := [] ++ (out69.map ([[3], [1], [0, 2, 5], [4], [6], [7]] :: ·) ++
  out70.map ([[3], [1], [0, 2], [5], [4, 6], [7]] :: ·) ++
  out71.map ([[3], [1], [0], [2, 5], [4, 6], [7]] :: ·) ++
  out72.map ([[3], [1], [0, 2], [5], [4], [6, 7]] :: ·) ++
  out73.map ([[3], [1], [0], [2, 5], [4], [6, 7]] :: ·) ++
  out74.map ([[3], [1], [0], [2], [5], [4, 6, 7]] :: ·) ++
  out75.map ([[3], [1], [0, 2, 5], [4, 6, 7]] :: ·) ++ [])

theorem checked76 : fastSearch 1 12 [3, 1, 0, 2, 5, 4, 6, 7] = out76 :=
  (fastSearch_step 1 11 [3, 1, 0, 2, 5, 4, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [3, 1, 0, 2, 5, 4, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 11 (afterEvent e)).map (e :: ·)) next76).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[3], [1], [0, 2, 5], [4], [6], [7]] :: ·)) checked69)
      (congrArg₂ List.append (congrArg (List.map ([[3], [1], [0, 2], [5], [4, 6], [7]] :: ·)) checked70)
      (congrArg₂ List.append (congrArg (List.map ([[3], [1], [0], [2, 5], [4, 6], [7]] :: ·)) checked71)
      (congrArg₂ List.append (congrArg (List.map ([[3], [1], [0, 2], [5], [4], [6, 7]] :: ·)) checked72)
      (congrArg₂ List.append (congrArg (List.map ([[3], [1], [0], [2, 5], [4], [6, 7]] :: ·)) checked73)
      (congrArg₂ List.append (congrArg (List.map ([[3], [1], [0], [2], [5], [4, 6, 7]] :: ·)) checked74)
      (congrArg₂ List.append (congrArg (List.map ([[3], [1], [0, 2, 5], [4, 6, 7]] :: ·)) checked75)
      (rfl : ([] : List Schedule) = []))))))))))

def out87 : List Schedule := [] ++ (out77.map ([[0, 1, 5], [3], [6], [2], [4], [7]] :: ·) ++
  out78.map ([[0], [1], [5], [3, 6], [2, 4], [7]] :: ·) ++
  out79.map ([[0, 1, 5], [3, 6], [2, 4], [7]] :: ·) ++
  out80.map ([[0], [1], [5], [3, 6], [2], [4, 7]] :: ·) ++
  out81.map ([[0, 1, 5], [3, 6], [2], [4, 7]] :: ·) ++
  out82.map ([[0], [1], [5], [3], [6], [2, 4, 7]] :: ·) ++
  out83.map ([[0, 1], [5], [3], [6], [2, 4, 7]] :: ·) ++
  out84.map ([[0], [1, 5], [3], [6], [2, 4, 7]] :: ·) ++
  out85.map ([[0, 1, 5], [3], [6], [2, 4, 7]] :: ·) ++
  out86.map ([[0, 1, 5], [3, 6], [2, 4, 7]] :: ·) ++ [])

theorem checked87 : fastSearch 1 11 [0, 1, 5, 3, 6, 2, 4, 7] = out87 :=
  (fastSearch_step 1 10 [0, 1, 5, 3, 6, 2, 4, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 5, 3, 6, 2, 4, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 10 (afterEvent e)).map (e :: ·)) next87).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 5], [3], [6], [2], [4], [7]] :: ·)) checked77)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [5], [3, 6], [2, 4], [7]] :: ·)) checked78)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 5], [3, 6], [2, 4], [7]] :: ·)) checked79)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [5], [3, 6], [2], [4, 7]] :: ·)) checked80)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 5], [3, 6], [2], [4, 7]] :: ·)) checked81)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [5], [3], [6], [2, 4, 7]] :: ·)) checked82)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [5], [3], [6], [2, 4, 7]] :: ·)) checked83)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 5], [3], [6], [2, 4, 7]] :: ·)) checked84)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 5], [3], [6], [2, 4, 7]] :: ·)) checked85)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 5], [3, 6], [2, 4, 7]] :: ·)) checked86)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out101 : List Schedule := [] ++ (out91.map ([[0, 1, 3], [5], [6], [2], [7], [4]] :: ·) ++
  out92.map ([[0], [1], [3, 5, 6], [2], [7], [4]] :: ·) ++
  out93.map ([[0, 1], [3, 5, 6], [2], [7], [4]] :: ·) ++
  out94.map ([[0, 1, 3, 5, 6], [2], [7], [4]] :: ·) ++
  out95.map ([[0], [1], [3, 5], [6], [2, 7], [4]] :: ·) ++
  out96.map ([[0, 1, 3, 5], [6], [2, 7], [4]] :: ·) ++
  out97.map ([[0], [1], [3], [5, 6], [2, 7], [4]] :: ·) ++
  out98.map ([[0, 1, 3], [5, 6], [2, 7], [4]] :: ·) ++
  out99.map ([[0], [1, 3, 5, 6], [2, 7], [4]] :: ·) ++
  out100.map ([[0, 1, 3, 5, 6], [2, 7], [4]] :: ·) ++ [])

theorem checked101 : fastSearch 1 11 [0, 1, 3, 5, 6, 2, 7, 4] = out101 :=
  (fastSearch_step 1 10 [0, 1, 3, 5, 6, 2, 7, 4]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 3, 5, 6, 2, 7, 4] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 10 (afterEvent e)).map (e :: ·)) next101).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [5], [6], [2], [7], [4]] :: ·)) checked91)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3, 5, 6], [2], [7], [4]] :: ·)) checked92)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [3, 5, 6], [2], [7], [4]] :: ·)) checked93)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3, 5, 6], [2], [7], [4]] :: ·)) checked94)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3, 5], [6], [2, 7], [4]] :: ·)) checked95)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3, 5], [6], [2, 7], [4]] :: ·)) checked96)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3], [5, 6], [2, 7], [4]] :: ·)) checked97)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [5, 6], [2, 7], [4]] :: ·)) checked98)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3, 5, 6], [2, 7], [4]] :: ·)) checked99)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3, 5, 6], [2, 7], [4]] :: ·)) checked100)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out106 : List Schedule := [] ++ (out103.map ([[1], [0, 5], [3, 6], [2], [7], [4]] :: ·) ++
  out104.map ([[1], [0, 5], [3], [6], [2, 7], [4]] :: ·) ++
  out105.map ([[1], [0], [5], [3, 6], [2, 7], [4]] :: ·) ++ [])

theorem checked106 : fastSearch 1 11 [1, 0, 5, 3, 6, 2, 7, 4] = out106 :=
  (fastSearch_step 1 10 [1, 0, 5, 3, 6, 2, 7, 4]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 5, 3, 6, 2, 7, 4] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 10 (afterEvent e)).map (e :: ·)) next106).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 5], [3, 6], [2], [7], [4]] :: ·)) checked103)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 5], [3], [6], [2, 7], [4]] :: ·)) checked104)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [5], [3, 6], [2, 7], [4]] :: ·)) checked105)
      (rfl : ([] : List Schedule) = []))))))

def out109 : List Schedule := [] ++ (out71.map ([[0, 1, 3], [5], [2], [6], [4], [7]] :: ·) ++
  out87.map ([[0], [1], [3, 5], [2, 6], [4], [7]] :: ·) ++
  out88.map ([[0, 1, 3, 5], [2, 6], [4], [7]] :: ·) ++
  out89.map ([[0], [1], [3, 5], [2], [6], [4, 7]] :: ·) ++
  out90.map ([[0, 1, 3, 5], [2], [6], [4, 7]] :: ·) ++
  out101.map ([[0], [1], [3], [5], [2, 6], [4, 7]] :: ·) ++
  out102.map ([[0, 1, 3], [5], [2, 6], [4, 7]] :: ·) ++
  out106.map ([[0, 1], [3, 5], [2, 6], [4, 7]] :: ·) ++
  out107.map ([[0], [1, 3, 5], [2, 6], [4, 7]] :: ·) ++
  out108.map ([[0, 1, 3, 5], [2, 6], [4, 7]] :: ·) ++ [])

theorem checked109 : fastSearch 1 12 [0, 1, 3, 5, 2, 6, 4, 7] = out109 :=
  (fastSearch_step 1 11 [0, 1, 3, 5, 2, 6, 4, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 3, 5, 2, 6, 4, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 11 (afterEvent e)).map (e :: ·)) next109).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [5], [2], [6], [4], [7]] :: ·)) checked71)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3, 5], [2, 6], [4], [7]] :: ·)) checked87)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3, 5], [2, 6], [4], [7]] :: ·)) checked88)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3, 5], [2], [6], [4, 7]] :: ·)) checked89)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3, 5], [2], [6], [4, 7]] :: ·)) checked90)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3], [5], [2, 6], [4, 7]] :: ·)) checked101)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [5], [2, 6], [4, 7]] :: ·)) checked102)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [3, 5], [2, 6], [4, 7]] :: ·)) checked106)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3, 5], [2, 6], [4, 7]] :: ·)) checked107)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3, 5], [2, 6], [4, 7]] :: ·)) checked108)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out121 : List Schedule := [] ++ (out73.map ([[0, 1, 3], [5], [2], [4], [7], [6]] :: ·) ++
  out111.map ([[0], [1], [3, 5], [2, 4], [7], [6]] :: ·) ++
  out112.map ([[0, 1, 3, 5], [2, 4], [7], [6]] :: ·) ++
  out113.map ([[0], [1], [3, 5], [2], [4, 7], [6]] :: ·) ++
  out114.map ([[0, 1, 3, 5], [2], [4, 7], [6]] :: ·) ++
  out115.map ([[0], [1], [3], [5], [2, 4, 7], [6]] :: ·) ++
  out116.map ([[0, 1], [3], [5], [2, 4, 7], [6]] :: ·) ++
  out117.map ([[0], [1, 3], [5], [2, 4, 7], [6]] :: ·) ++
  out118.map ([[0, 1, 3], [5], [2, 4, 7], [6]] :: ·) ++
  out119.map ([[0], [1, 3, 5], [2, 4, 7], [6]] :: ·) ++
  out120.map ([[0, 1, 3, 5], [2, 4, 7], [6]] :: ·) ++ [])

theorem checked121 : fastSearch 1 12 [0, 1, 3, 5, 2, 4, 7, 6] = out121 :=
  (fastSearch_step 1 11 [0, 1, 3, 5, 2, 4, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 3, 5, 2, 4, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 11 (afterEvent e)).map (e :: ·)) next121).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [5], [2], [4], [7], [6]] :: ·)) checked73)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3, 5], [2, 4], [7], [6]] :: ·)) checked111)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3, 5], [2, 4], [7], [6]] :: ·)) checked112)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3, 5], [2], [4, 7], [6]] :: ·)) checked113)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3, 5], [2], [4, 7], [6]] :: ·)) checked114)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3], [5], [2, 4, 7], [6]] :: ·)) checked115)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [3], [5], [2, 4, 7], [6]] :: ·)) checked116)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3], [5], [2, 4, 7], [6]] :: ·)) checked117)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [5], [2, 4, 7], [6]] :: ·)) checked118)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3, 5], [2, 4, 7], [6]] :: ·)) checked119)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3, 5], [2, 4, 7], [6]] :: ·)) checked120)
      (rfl : ([] : List Schedule) = []))))))))))))))

def out127 : List Schedule := [] ++ (out124.map ([[1], [0, 3], [2, 5], [7], [6], [4]] :: ·) ++
  out125.map ([[1], [0, 3], [2], [5, 7], [6], [4]] :: ·) ++
  out126.map ([[1], [0], [3], [2, 5, 7], [6], [4]] :: ·) ++ [])

theorem checked127 : fastSearch 1 12 [1, 0, 3, 2, 5, 7, 6, 4] = out127 :=
  (fastSearch_step 1 11 [1, 0, 3, 2, 5, 7, 6, 4]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 3, 2, 5, 7, 6, 4] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 11 (afterEvent e)).map (e :: ·)) next127).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3], [2, 5], [7], [6], [4]] :: ·)) checked124)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3], [2], [5, 7], [6], [4]] :: ·)) checked125)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [3], [2, 5, 7], [6], [4]] :: ·)) checked126)
      (rfl : ([] : List Schedule) = []))))))

def out131 : List Schedule := [] ++ (out76.map ([[0, 1, 3], [2], [5], [4], [6], [7]] :: ·) ++
  out109.map ([[0], [1], [3], [2, 5], [4, 6], [7]] :: ·) ++
  out110.map ([[0, 1, 3], [2, 5], [4, 6], [7]] :: ·) ++
  out121.map ([[0], [1], [3], [2, 5], [4], [6, 7]] :: ·) ++
  out122.map ([[0, 1, 3], [2, 5], [4], [6, 7]] :: ·) ++
  out123.map ([[0], [1], [3], [2], [5], [4, 6, 7]] :: ·) ++
  out127.map ([[0, 1], [3], [2], [5], [4, 6, 7]] :: ·) ++
  out128.map ([[0], [1, 3], [2], [5], [4, 6, 7]] :: ·) ++
  out129.map ([[0, 1, 3], [2], [5], [4, 6, 7]] :: ·) ++
  out130.map ([[0, 1, 3], [2, 5], [4, 6, 7]] :: ·) ++ [])

theorem checked131 : fastSearch 1 13 [0, 1, 3, 2, 5, 4, 6, 7] = out131 :=
  (fastSearch_step 1 12 [0, 1, 3, 2, 5, 4, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 3, 2, 5, 4, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 12 (afterEvent e)).map (e :: ·)) next131).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [2], [5], [4], [6], [7]] :: ·)) checked76)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3], [2, 5], [4, 6], [7]] :: ·)) checked109)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [2, 5], [4, 6], [7]] :: ·)) checked110)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3], [2, 5], [4], [6, 7]] :: ·)) checked121)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [2, 5], [4], [6, 7]] :: ·)) checked122)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3], [2], [5], [4, 6, 7]] :: ·)) checked123)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [3], [2], [5], [4, 6, 7]] :: ·)) checked127)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3], [2], [5], [4, 6, 7]] :: ·)) checked128)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [2], [5], [4, 6, 7]] :: ·)) checked129)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [2, 5], [4, 6, 7]] :: ·)) checked130)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out143 : List Schedule := [] ++ (out133.map ([[0, 1, 5], [2], [4], [6], [3], [7]] :: ·) ++
  out134.map ([[0], [1], [5], [2, 4, 6], [3], [7]] :: ·) ++
  out135.map ([[0, 1], [5], [2, 4, 6], [3], [7]] :: ·) ++
  out136.map ([[0], [1, 5], [2, 4, 6], [3], [7]] :: ·) ++
  out137.map ([[0, 1, 5], [2, 4, 6], [3], [7]] :: ·) ++
  out138.map ([[0], [1], [5], [2, 4], [6], [3, 7]] :: ·) ++
  out139.map ([[0, 1, 5], [2, 4], [6], [3, 7]] :: ·) ++
  out140.map ([[0], [1], [5], [2], [4, 6], [3, 7]] :: ·) ++
  out141.map ([[0, 1, 5], [2], [4, 6], [3, 7]] :: ·) ++
  out142.map ([[0, 1, 5], [2, 4, 6], [3, 7]] :: ·) ++ [])

theorem checked143 : fastSearch 1 12 [0, 1, 5, 2, 4, 6, 3, 7] = out143 :=
  (fastSearch_step 1 11 [0, 1, 5, 2, 4, 6, 3, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 5, 2, 4, 6, 3, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 11 (afterEvent e)).map (e :: ·)) next143).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 5], [2], [4], [6], [3], [7]] :: ·)) checked133)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [5], [2, 4, 6], [3], [7]] :: ·)) checked134)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [5], [2, 4, 6], [3], [7]] :: ·)) checked135)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 5], [2, 4, 6], [3], [7]] :: ·)) checked136)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 5], [2, 4, 6], [3], [7]] :: ·)) checked137)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [5], [2, 4], [6], [3, 7]] :: ·)) checked138)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 5], [2, 4], [6], [3, 7]] :: ·)) checked139)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [5], [2], [4, 6], [3, 7]] :: ·)) checked140)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 5], [2], [4, 6], [3, 7]] :: ·)) checked141)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 5], [2, 4, 6], [3, 7]] :: ·)) checked142)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out148 : List Schedule := [] ++ (out145.map ([[0, 1, 5], [2], [4], [3], [7], [6]] :: ·) ++
  out146.map ([[0], [1], [5], [2, 4], [3, 7], [6]] :: ·) ++
  out147.map ([[0, 1, 5], [2, 4], [3, 7], [6]] :: ·) ++ [])

theorem checked148 : fastSearch 1 12 [0, 1, 5, 2, 4, 3, 7, 6] = out148 :=
  (fastSearch_step 1 11 [0, 1, 5, 2, 4, 3, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 5, 2, 4, 3, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 11 (afterEvent e)).map (e :: ·)) next148).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 5], [2], [4], [3], [7], [6]] :: ·)) checked145)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [5], [2, 4], [3, 7], [6]] :: ·)) checked146)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 5], [2, 4], [3, 7], [6]] :: ·)) checked147)
      (rfl : ([] : List Schedule) = []))))))

def out156 : List Schedule := [] ++ (out2.map ([[0, 1, 2], [5], [4], [3], [6], [7]] :: ·) ++
  out143.map ([[0], [1], [2, 5], [4], [3, 6], [7]] :: ·) ++
  out144.map ([[0, 1, 2, 5], [4], [3, 6], [7]] :: ·) ++
  out148.map ([[0], [1], [2, 5], [4], [3], [6, 7]] :: ·) ++
  out149.map ([[0, 1, 2, 5], [4], [3], [6, 7]] :: ·) ++
  out150.map ([[0], [1], [2], [5], [4], [3, 6, 7]] :: ·) ++
  out151.map ([[0, 1], [2], [5], [4], [3, 6, 7]] :: ·) ++
  out152.map ([[0], [1, 2], [5], [4], [3, 6, 7]] :: ·) ++
  out153.map ([[0, 1, 2], [5], [4], [3, 6, 7]] :: ·) ++
  out154.map ([[0], [1, 2, 5], [4], [3, 6, 7]] :: ·) ++
  out155.map ([[0, 1, 2, 5], [4], [3, 6, 7]] :: ·) ++ [])

theorem checked156 : fastSearch 1 13 [0, 1, 2, 5, 4, 3, 6, 7] = out156 :=
  (fastSearch_step 1 12 [0, 1, 2, 5, 4, 3, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 2, 5, 4, 3, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 12 (afterEvent e)).map (e :: ·)) next156).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [5], [4], [3], [6], [7]] :: ·)) checked2)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 5], [4], [3, 6], [7]] :: ·)) checked143)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 5], [4], [3, 6], [7]] :: ·)) checked144)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 5], [4], [3], [6, 7]] :: ·)) checked148)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 5], [4], [3], [6, 7]] :: ·)) checked149)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2], [5], [4], [3, 6, 7]] :: ·)) checked150)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2], [5], [4], [3, 6, 7]] :: ·)) checked151)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2], [5], [4], [3, 6, 7]] :: ·)) checked152)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [5], [4], [3, 6, 7]] :: ·)) checked153)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 5], [4], [3, 6, 7]] :: ·)) checked154)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 5], [4], [3, 6, 7]] :: ·)) checked155)
      (rfl : ([] : List Schedule) = []))))))))))))))

def out162 : List Schedule := [] ++ (out158.map ([[1], [2, 5], [0, 6], [4], [3], [7]] :: ·) ++
  out159.map ([[1], [2, 5], [0], [6], [4], [3, 7]] :: ·) ++
  out160.map ([[1], [2], [5], [0, 6], [4], [3, 7]] :: ·) ++
  out161.map ([[1, 2, 5], [0, 6], [4], [3, 7]] :: ·) ++ [])

theorem checked162 : fastSearch 1 11 [1, 2, 5, 0, 6, 4, 3, 7] = out162 :=
  (fastSearch_step 1 10 [1, 2, 5, 0, 6, 4, 3, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 2, 5, 0, 6, 4, 3, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 10 (afterEvent e)).map (e :: ·)) next162).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2, 5], [0, 6], [4], [3], [7]] :: ·)) checked158)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2, 5], [0], [6], [4], [3, 7]] :: ·)) checked159)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [5], [0, 6], [4], [3, 7]] :: ·)) checked160)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2, 5], [0, 6], [4], [3, 7]] :: ·)) checked161)
      (rfl : ([] : List Schedule) = [])))))))

def out166 : List Schedule := [] ++ (out162.map ([[1], [2], [0, 5], [4, 6], [3], [7]] :: ·) ++
  out163.map ([[1], [2], [0, 5], [4], [6], [3, 7]] :: ·) ++
  out164.map ([[1], [2], [0], [5], [4, 6], [3, 7]] :: ·) ++
  out165.map ([[1, 2], [0, 5], [4, 6], [3, 7]] :: ·) ++ [])

theorem checked166 : fastSearch 1 12 [1, 2, 0, 5, 4, 6, 3, 7] = out166 :=
  (fastSearch_step 1 11 [1, 2, 0, 5, 4, 6, 3, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 2, 0, 5, 4, 6, 3, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 11 (afterEvent e)).map (e :: ·)) next166).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [0, 5], [4, 6], [3], [7]] :: ·)) checked162)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [0, 5], [4], [6], [3, 7]] :: ·)) checked163)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [0], [5], [4, 6], [3, 7]] :: ·)) checked164)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [0, 5], [4, 6], [3, 7]] :: ·)) checked165)
      (rfl : ([] : List Schedule) = [])))))))

def out173 : List Schedule := [] ++ (out167.map ([[1], [0, 5], [2, 4], [6], [3], [7]] :: ·) ++
  out168.map ([[1], [0, 5], [2], [4, 6], [3], [7]] :: ·) ++
  out135.map ([[1], [0], [5], [2, 4, 6], [3], [7]] :: ·) ++
  out169.map ([[1], [0, 5], [2], [4], [6], [3, 7]] :: ·) ++
  out170.map ([[1], [0], [5], [2, 4], [6], [3, 7]] :: ·) ++
  out171.map ([[1], [0], [5], [2], [4, 6], [3, 7]] :: ·) ++
  out172.map ([[1], [0, 5], [2, 4, 6], [3, 7]] :: ·) ++ [])

theorem checked173 : fastSearch 1 12 [1, 0, 5, 2, 4, 6, 3, 7] = out173 :=
  (fastSearch_step 1 11 [1, 0, 5, 2, 4, 6, 3, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 5, 2, 4, 6, 3, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 11 (afterEvent e)).map (e :: ·)) next173).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 5], [2, 4], [6], [3], [7]] :: ·)) checked167)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 5], [2], [4, 6], [3], [7]] :: ·)) checked168)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [5], [2, 4, 6], [3], [7]] :: ·)) checked135)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 5], [2], [4], [6], [3, 7]] :: ·)) checked169)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [5], [2, 4], [6], [3, 7]] :: ·)) checked170)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [5], [2], [4, 6], [3, 7]] :: ·)) checked171)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 5], [2, 4, 6], [3, 7]] :: ·)) checked172)
      (rfl : ([] : List Schedule) = []))))))))))

def out186 : List Schedule := [] ++ (out174.map ([[1], [2, 5], [0, 4], [7], [3], [6]] :: ·) ++
  out175.map ([[1], [2, 5], [0], [4, 7], [3], [6]] :: ·) ++
  out176.map ([[1], [2], [5], [0, 4, 7], [3], [6]] :: ·) ++
  out177.map ([[1, 2], [5], [0, 4, 7], [3], [6]] :: ·) ++
  out178.map ([[1, 2, 5], [0, 4, 7], [3], [6]] :: ·) ++
  out179.map ([[1], [2, 5], [0], [4], [7], [3, 6]] :: ·) ++
  out180.map ([[1], [2], [5], [0, 4], [7], [3, 6]] :: ·) ++
  out181.map ([[1, 2, 5], [0, 4], [7], [3, 6]] :: ·) ++
  out182.map ([[1], [2], [5], [0], [4, 7], [3, 6]] :: ·) ++
  out183.map ([[1, 2, 5], [0], [4, 7], [3, 6]] :: ·) ++
  out184.map ([[1], [2, 5], [0, 4, 7], [3, 6]] :: ·) ++
  out185.map ([[1, 2, 5], [0, 4, 7], [3, 6]] :: ·) ++ [])

theorem checked186 : fastSearch 1 11 [1, 2, 5, 0, 4, 7, 3, 6] = out186 :=
  (fastSearch_step 1 10 [1, 2, 5, 0, 4, 7, 3, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 2, 5, 0, 4, 7, 3, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 10 (afterEvent e)).map (e :: ·)) next186).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2, 5], [0, 4], [7], [3], [6]] :: ·)) checked174)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2, 5], [0], [4, 7], [3], [6]] :: ·)) checked175)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [5], [0, 4, 7], [3], [6]] :: ·)) checked176)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [5], [0, 4, 7], [3], [6]] :: ·)) checked177)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2, 5], [0, 4, 7], [3], [6]] :: ·)) checked178)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2, 5], [0], [4], [7], [3, 6]] :: ·)) checked179)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [5], [0, 4], [7], [3, 6]] :: ·)) checked180)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2, 5], [0, 4], [7], [3, 6]] :: ·)) checked181)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [5], [0], [4, 7], [3, 6]] :: ·)) checked182)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2, 5], [0], [4, 7], [3, 6]] :: ·)) checked183)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2, 5], [0, 4, 7], [3, 6]] :: ·)) checked184)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2, 5], [0, 4, 7], [3, 6]] :: ·)) checked185)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out187 : List Schedule := [] ++ (out186.map ([[1], [2], [0, 5], [4], [3, 7], [6]] :: ·) ++ [])

theorem checked187 : fastSearch 1 12 [1, 2, 0, 5, 4, 3, 7, 6] = out187 :=
  (fastSearch_step 1 11 [1, 2, 0, 5, 4, 3, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 2, 0, 5, 4, 3, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 11 (afterEvent e)).map (e :: ·)) next187).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [0, 5], [4], [3, 7], [6]] :: ·)) checked186)
      (rfl : ([] : List Schedule) = []))))

def out198 : List Schedule := [] ++ (out189.map ([[1], [5], [0, 2, 4], [7], [3], [6]] :: ·) ++
  out190.map ([[1, 5], [0, 2, 4], [7], [3], [6]] :: ·) ++
  out175.map ([[1], [5], [0, 2], [4, 7], [3], [6]] :: ·) ++
  out191.map ([[1], [5], [0], [2, 4, 7], [3], [6]] :: ·) ++
  out192.map ([[1, 5], [0], [2, 4, 7], [3], [6]] :: ·) ++
  out193.map ([[1, 5], [0, 2, 4, 7], [3], [6]] :: ·) ++
  out179.map ([[1], [5], [0, 2], [4], [7], [3, 6]] :: ·) ++
  out194.map ([[1], [5], [0], [2, 4], [7], [3, 6]] :: ·) ++
  out195.map ([[1], [5], [0], [2], [4, 7], [3, 6]] :: ·) ++
  out196.map ([[1, 5], [0, 2], [4, 7], [3, 6]] :: ·) ++
  out197.map ([[1, 5], [0, 2, 4, 7], [3, 6]] :: ·) ++ [])

theorem checked198 : fastSearch 1 11 [1, 5, 0, 2, 4, 7, 3, 6] = out198 :=
  (fastSearch_step 1 10 [1, 5, 0, 2, 4, 7, 3, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 5, 0, 2, 4, 7, 3, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 10 (afterEvent e)).map (e :: ·)) next198).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [5], [0, 2, 4], [7], [3], [6]] :: ·)) checked189)
      (congrArg₂ List.append (congrArg (List.map ([[1, 5], [0, 2, 4], [7], [3], [6]] :: ·)) checked190)
      (congrArg₂ List.append (congrArg (List.map ([[1], [5], [0, 2], [4, 7], [3], [6]] :: ·)) checked175)
      (congrArg₂ List.append (congrArg (List.map ([[1], [5], [0], [2, 4, 7], [3], [6]] :: ·)) checked191)
      (congrArg₂ List.append (congrArg (List.map ([[1, 5], [0], [2, 4, 7], [3], [6]] :: ·)) checked192)
      (congrArg₂ List.append (congrArg (List.map ([[1, 5], [0, 2, 4, 7], [3], [6]] :: ·)) checked193)
      (congrArg₂ List.append (congrArg (List.map ([[1], [5], [0, 2], [4], [7], [3, 6]] :: ·)) checked179)
      (congrArg₂ List.append (congrArg (List.map ([[1], [5], [0], [2, 4], [7], [3, 6]] :: ·)) checked194)
      (congrArg₂ List.append (congrArg (List.map ([[1], [5], [0], [2], [4, 7], [3, 6]] :: ·)) checked195)
      (congrArg₂ List.append (congrArg (List.map ([[1, 5], [0, 2], [4, 7], [3, 6]] :: ·)) checked196)
      (congrArg₂ List.append (congrArg (List.map ([[1, 5], [0, 2, 4, 7], [3, 6]] :: ·)) checked197)
      (rfl : ([] : List Schedule) = []))))))))))))))

def out201 : List Schedule := [] ++ (out199.map ([[1], [0, 5], [4], [2, 7], [3], [6]] :: ·) ++
  out194.map ([[1], [0, 5], [4], [2], [7], [3, 6]] :: ·) ++
  out200.map ([[1], [0], [5], [4], [2, 7], [3, 6]] :: ·) ++ [])

theorem checked201 : fastSearch 1 11 [1, 0, 5, 4, 2, 7, 3, 6] = out201 :=
  (fastSearch_step 1 10 [1, 0, 5, 4, 2, 7, 3, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 5, 4, 2, 7, 3, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 10 (afterEvent e)).map (e :: ·)) next201).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 5], [4], [2, 7], [3], [6]] :: ·)) checked199)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 5], [4], [2], [7], [3, 6]] :: ·)) checked194)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [5], [4], [2, 7], [3, 6]] :: ·)) checked200)
      (rfl : ([] : List Schedule) = []))))))

def out202 : List Schedule := [] ++ (out188.map ([[1], [0, 5], [2, 4], [3], [7], [6]] :: ·) ++
  out198.map ([[1], [0, 5], [2], [4], [3, 7], [6]] :: ·) ++
  out201.map ([[1], [0], [5], [2, 4], [3, 7], [6]] :: ·) ++ [])

theorem checked202 : fastSearch 1 12 [1, 0, 5, 2, 4, 3, 7, 6] = out202 :=
  (fastSearch_step 1 11 [1, 0, 5, 2, 4, 3, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 5, 2, 4, 3, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 11 (afterEvent e)).map (e :: ·)) next202).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 5], [2, 4], [3], [7], [6]] :: ·)) checked188)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 5], [2], [4], [3, 7], [6]] :: ·)) checked198)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [5], [2, 4], [3, 7], [6]] :: ·)) checked201)
      (rfl : ([] : List Schedule) = []))))))

def out204 : List Schedule := [] ++ (out157.map ([[1], [0, 2, 5], [4], [3], [6], [7]] :: ·) ++
  out166.map ([[1], [0, 2], [5], [4], [3, 6], [7]] :: ·) ++
  out173.map ([[1], [0], [2, 5], [4], [3, 6], [7]] :: ·) ++
  out187.map ([[1], [0, 2], [5], [4], [3], [6, 7]] :: ·) ++
  out202.map ([[1], [0], [2, 5], [4], [3], [6, 7]] :: ·) ++
  out151.map ([[1], [0], [2], [5], [4], [3, 6, 7]] :: ·) ++
  out203.map ([[1], [0, 2, 5], [4], [3, 6, 7]] :: ·) ++ [])

theorem checked204 : fastSearch 1 13 [1, 0, 2, 5, 4, 3, 6, 7] = out204 :=
  (fastSearch_step 1 12 [1, 0, 2, 5, 4, 3, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 2, 5, 4, 3, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 12 (afterEvent e)).map (e :: ·)) next204).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2, 5], [4], [3], [6], [7]] :: ·)) checked157)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2], [5], [4], [3, 6], [7]] :: ·)) checked166)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [2, 5], [4], [3, 6], [7]] :: ·)) checked173)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2], [5], [4], [3], [6, 7]] :: ·)) checked187)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [2, 5], [4], [3], [6, 7]] :: ·)) checked202)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [2], [5], [4], [3, 6, 7]] :: ·)) checked151)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2, 5], [4], [3, 6, 7]] :: ·)) checked203)
      (rfl : ([] : List Schedule) = []))))))))))

def out222 : List Schedule := [] ++ (out211.map ([[0, 1, 3], [6], [4], [2], [5], [7]] :: ·) ++
  out212.map ([[0], [1], [3, 6], [4], [2, 5], [7]] :: ·) ++
  out213.map ([[0, 1, 3, 6], [4], [2, 5], [7]] :: ·) ++
  out214.map ([[0], [1], [3, 6], [4], [2], [5, 7]] :: ·) ++
  out215.map ([[0, 1, 3, 6], [4], [2], [5, 7]] :: ·) ++
  out216.map ([[0], [1], [3], [6], [4], [2, 5, 7]] :: ·) ++
  out217.map ([[0, 1], [3], [6], [4], [2, 5, 7]] :: ·) ++
  out218.map ([[0], [1, 3], [6], [4], [2, 5, 7]] :: ·) ++
  out219.map ([[0, 1, 3], [6], [4], [2, 5, 7]] :: ·) ++
  out220.map ([[0], [1, 3, 6], [4], [2, 5, 7]] :: ·) ++
  out221.map ([[0, 1, 3, 6], [4], [2, 5, 7]] :: ·) ++ [])

theorem checked222 : fastSearch 1 12 [0, 1, 3, 6, 4, 2, 5, 7] = out222 :=
  (fastSearch_step 1 11 [0, 1, 3, 6, 4, 2, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 3, 6, 4, 2, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 11 (afterEvent e)).map (e :: ·)) next222).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [6], [4], [2], [5], [7]] :: ·)) checked211)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3, 6], [4], [2, 5], [7]] :: ·)) checked212)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3, 6], [4], [2, 5], [7]] :: ·)) checked213)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3, 6], [4], [2], [5, 7]] :: ·)) checked214)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3, 6], [4], [2], [5, 7]] :: ·)) checked215)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3], [6], [4], [2, 5, 7]] :: ·)) checked216)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [3], [6], [4], [2, 5, 7]] :: ·)) checked217)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3], [6], [4], [2, 5, 7]] :: ·)) checked218)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [6], [4], [2, 5, 7]] :: ·)) checked219)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3, 6], [4], [2, 5, 7]] :: ·)) checked220)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3, 6], [4], [2, 5, 7]] :: ·)) checked221)
      (rfl : ([] : List Schedule) = []))))))))))))))

def out229 : List Schedule := [] ++ (out223.map ([[1], [0, 3, 6], [4], [2], [5], [7]] :: ·) ++
  out224.map ([[1], [0, 3], [6], [4], [2, 5], [7]] :: ·) ++
  out225.map ([[1], [0], [3, 6], [4], [2, 5], [7]] :: ·) ++
  out226.map ([[1], [0, 3], [6], [4], [2], [5, 7]] :: ·) ++
  out227.map ([[1], [0], [3, 6], [4], [2], [5, 7]] :: ·) ++
  out217.map ([[1], [0], [3], [6], [4], [2, 5, 7]] :: ·) ++
  out228.map ([[1], [0, 3, 6], [4], [2, 5, 7]] :: ·) ++ [])

theorem checked229 : fastSearch 1 12 [1, 0, 3, 6, 4, 2, 5, 7] = out229 :=
  (fastSearch_step 1 11 [1, 0, 3, 6, 4, 2, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 3, 6, 4, 2, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 11 (afterEvent e)).map (e :: ·)) next229).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3, 6], [4], [2], [5], [7]] :: ·)) checked223)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3], [6], [4], [2, 5], [7]] :: ·)) checked224)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [3, 6], [4], [2, 5], [7]] :: ·)) checked225)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3], [6], [4], [2], [5, 7]] :: ·)) checked226)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [3, 6], [4], [2], [5, 7]] :: ·)) checked227)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [3], [6], [4], [2, 5, 7]] :: ·)) checked217)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3, 6], [4], [2, 5, 7]] :: ·)) checked228)
      (rfl : ([] : List Schedule) = []))))))))))

def out243 : List Schedule := [] ++ (out232.map ([[0, 1, 3], [4], [2], [6], [7], [5]] :: ·) ++
  out233.map ([[0], [1], [3, 4], [2, 6], [7], [5]] :: ·) ++
  out234.map ([[0, 1, 3, 4], [2, 6], [7], [5]] :: ·) ++
  out235.map ([[0], [1], [3, 4], [2], [6, 7], [5]] :: ·) ++
  out236.map ([[0, 1, 3, 4], [2], [6, 7], [5]] :: ·) ++
  out237.map ([[0], [1], [3], [4], [2, 6, 7], [5]] :: ·) ++
  out238.map ([[0, 1], [3], [4], [2, 6, 7], [5]] :: ·) ++
  out239.map ([[0], [1, 3], [4], [2, 6, 7], [5]] :: ·) ++
  out240.map ([[0, 1, 3], [4], [2, 6, 7], [5]] :: ·) ++
  out241.map ([[0], [1, 3, 4], [2, 6, 7], [5]] :: ·) ++
  out242.map ([[0, 1, 3, 4], [2, 6, 7], [5]] :: ·) ++ [])

theorem checked243 : fastSearch 1 12 [0, 1, 3, 4, 2, 6, 7, 5] = out243 :=
  (fastSearch_step 1 11 [0, 1, 3, 4, 2, 6, 7, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 3, 4, 2, 6, 7, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 11 (afterEvent e)).map (e :: ·)) next243).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [4], [2], [6], [7], [5]] :: ·)) checked232)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3, 4], [2, 6], [7], [5]] :: ·)) checked233)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3, 4], [2, 6], [7], [5]] :: ·)) checked234)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3, 4], [2], [6, 7], [5]] :: ·)) checked235)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3, 4], [2], [6, 7], [5]] :: ·)) checked236)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3], [4], [2, 6, 7], [5]] :: ·)) checked237)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [3], [4], [2, 6, 7], [5]] :: ·)) checked238)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3], [4], [2, 6, 7], [5]] :: ·)) checked239)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [4], [2, 6, 7], [5]] :: ·)) checked240)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3, 4], [2, 6, 7], [5]] :: ·)) checked241)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3, 4], [2, 6, 7], [5]] :: ·)) checked242)
      (rfl : ([] : List Schedule) = []))))))))))))))

end MarkedDeterminantCoverage1
