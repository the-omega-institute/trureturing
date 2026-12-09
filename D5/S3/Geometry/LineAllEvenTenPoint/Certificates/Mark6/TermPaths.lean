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

def out522 : List Schedule := [] ++ (out515.map ([[2, 3], [1, 5], [0], [4], [7], [6]] :: ·) ++
  out516.map ([[2, 3], [1], [5], [0, 4], [7], [6]] :: ·) ++
  out517.map ([[2], [3], [1, 5], [0, 4], [7], [6]] :: ·) ++
  out518.map ([[2, 3], [1], [5], [0], [4, 7], [6]] :: ·) ++
  out519.map ([[2], [3], [1, 5], [0], [4, 7], [6]] :: ·) ++
  out520.map ([[2], [3], [1], [5], [0, 4, 7], [6]] :: ·) ++
  out521.map ([[2, 3], [1, 5], [0, 4, 7], [6]] :: ·) ++ [])

theorem checked522 : fastSearch 6 11 [2, 3, 1, 5, 0, 4, 7, 6] = out522 :=
  (fastSearch_step 6 10 [2, 3, 1, 5, 0, 4, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [2, 3, 1, 5, 0, 4, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 10 (afterEvent e)).map (e :: ·)) next522).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[2, 3], [1, 5], [0], [4], [7], [6]] :: ·)) checked515)
      (congrArg₂ List.append (congrArg (List.map ([[2, 3], [1], [5], [0, 4], [7], [6]] :: ·)) checked516)
      (congrArg₂ List.append (congrArg (List.map ([[2], [3], [1, 5], [0, 4], [7], [6]] :: ·)) checked517)
      (congrArg₂ List.append (congrArg (List.map ([[2, 3], [1], [5], [0], [4, 7], [6]] :: ·)) checked518)
      (congrArg₂ List.append (congrArg (List.map ([[2], [3], [1, 5], [0], [4, 7], [6]] :: ·)) checked519)
      (congrArg₂ List.append (congrArg (List.map ([[2], [3], [1], [5], [0, 4, 7], [6]] :: ·)) checked520)
      (congrArg₂ List.append (congrArg (List.map ([[2, 3], [1, 5], [0, 4, 7], [6]] :: ·)) checked521)
      (rfl : ([] : List Schedule) = []))))))))))

def out528 : List Schedule := [] ++ (out524.map ([[2], [1, 3, 5], [0], [7], [4], [6]] :: ·) ++
  out525.map ([[2], [1, 3], [5], [0, 7], [4], [6]] :: ·) ++
  out526.map ([[2], [1], [3, 5], [0, 7], [4], [6]] :: ·) ++
  out527.map ([[2], [1, 3, 5], [0], [7], [4, 6]] :: ·) ++ [])

theorem checked528 : fastSearch 6 11 [2, 1, 3, 5, 0, 7, 4, 6] = out528 :=
  (fastSearch_step 6 10 [2, 1, 3, 5, 0, 7, 4, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [2, 1, 3, 5, 0, 7, 4, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 10 (afterEvent e)).map (e :: ·)) next528).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1, 3, 5], [0], [7], [4], [6]] :: ·)) checked524)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1, 3], [5], [0, 7], [4], [6]] :: ·)) checked525)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1], [3, 5], [0, 7], [4], [6]] :: ·)) checked526)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1, 3, 5], [0], [7], [4, 6]] :: ·)) checked527)
      (rfl : ([] : List Schedule) = [])))))))

def out529 : List Schedule := [] ++ (out522.map ([[2], [1, 3], [0, 5], [4], [7], [6]] :: ·) ++
  out523.map ([[2], [1, 3], [0], [5], [4, 7], [6]] :: ·) ++
  out528.map ([[2], [1], [3], [0, 5], [4, 7], [6]] :: ·) ++ [])

theorem checked529 : fastSearch 6 12 [2, 1, 3, 0, 5, 4, 7, 6] = out529 :=
  (fastSearch_step 6 11 [2, 1, 3, 0, 5, 4, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [2, 1, 3, 0, 5, 4, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 11 (afterEvent e)).map (e :: ·)) next529).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1, 3], [0, 5], [4], [7], [6]] :: ·)) checked522)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1, 3], [0], [5], [4, 7], [6]] :: ·)) checked523)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1], [3], [0, 5], [4, 7], [6]] :: ·)) checked528)
      (rfl : ([] : List Schedule) = []))))))

def out534 : List Schedule := [] ++ (out530.map ([[2], [1, 3], [0, 4], [7], [5], [6]] :: ·) ++
  out531.map ([[2], [1, 3], [0], [4, 7], [5], [6]] :: ·) ++
  out532.map ([[2], [1], [3], [0, 4, 7], [5], [6]] :: ·) ++
  out533.map ([[2], [1], [3], [0, 4, 7], [5, 6]] :: ·) ++ [])

theorem checked534 : fastSearch 6 12 [2, 1, 3, 0, 4, 7, 5, 6] = out534 :=
  (fastSearch_step 6 11 [2, 1, 3, 0, 4, 7, 5, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [2, 1, 3, 0, 4, 7, 5, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 11 (afterEvent e)).map (e :: ·)) next534).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1, 3], [0, 4], [7], [5], [6]] :: ·)) checked530)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1, 3], [0], [4, 7], [5], [6]] :: ·)) checked531)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1], [3], [0, 4, 7], [5], [6]] :: ·)) checked532)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1], [3], [0, 4, 7], [5, 6]] :: ·)) checked533)
      (rfl : ([] : List Schedule) = [])))))))

def out538 : List Schedule := [] ++ (out535.map ([[2], [1, 4], [0, 7], [3], [5], [6]] :: ·) ++
  out265.map ([[2], [1, 4], [0], [7], [3, 5], [6]] :: ·) ++
  out536.map ([[2], [1], [4], [0, 7], [3, 5], [6]] :: ·) ++
  out537.map ([[2], [1, 4], [0, 7], [3, 5, 6]] :: ·) ++ [])

theorem checked538 : fastSearch 6 11 [2, 1, 4, 0, 7, 3, 5, 6] = out538 :=
  (fastSearch_step 6 10 [2, 1, 4, 0, 7, 3, 5, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [2, 1, 4, 0, 7, 3, 5, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 10 (afterEvent e)).map (e :: ·)) next538).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1, 4], [0, 7], [3], [5], [6]] :: ·)) checked535)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1, 4], [0], [7], [3, 5], [6]] :: ·)) checked265)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1], [4], [0, 7], [3, 5], [6]] :: ·)) checked536)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1, 4], [0, 7], [3, 5, 6]] :: ·)) checked537)
      (rfl : ([] : List Schedule) = [])))))))

def out539 : List Schedule := [] ++ (out538.map ([[2], [1], [0, 4], [3, 7], [5], [6]] :: ·) ++ [])

theorem checked539 : fastSearch 6 12 [2, 1, 0, 4, 3, 7, 5, 6] = out539 :=
  (fastSearch_step 6 11 [2, 1, 0, 4, 3, 7, 5, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [2, 1, 0, 4, 3, 7, 5, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 11 (afterEvent e)).map (e :: ·)) next539).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1], [0, 4], [3, 7], [5], [6]] :: ·)) checked538)
      (rfl : ([] : List Schedule) = []))))

def out542 : List Schedule := [] ++ (out8.map ([[2], [1], [0, 3, 4], [5], [7], [6]] :: ·) ++
  out529.map ([[2], [1], [0, 3], [4, 5], [7], [6]] :: ·) ++
  out9.map ([[2], [1], [0], [3, 4, 5], [7], [6]] :: ·) ++
  out534.map ([[2], [1], [0, 3], [4], [5, 7], [6]] :: ·) ++
  out539.map ([[2], [1], [0], [3, 4], [5, 7], [6]] :: ·) ++
  out540.map ([[2], [1], [0], [3], [4, 5, 7], [6]] :: ·) ++
  out541.map ([[2], [1], [0, 3, 4, 5, 7], [6]] :: ·) ++ [])

theorem checked542 : fastSearch 6 13 [2, 1, 0, 3, 4, 5, 7, 6] = out542 :=
  (fastSearch_step 6 12 [2, 1, 0, 3, 4, 5, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [2, 1, 0, 3, 4, 5, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 12 (afterEvent e)).map (e :: ·)) next542).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1], [0, 3, 4], [5], [7], [6]] :: ·)) checked8)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1], [0, 3], [4, 5], [7], [6]] :: ·)) checked529)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1], [0], [3, 4, 5], [7], [6]] :: ·)) checked9)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1], [0, 3], [4], [5, 7], [6]] :: ·)) checked534)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1], [0], [3, 4], [5, 7], [6]] :: ·)) checked539)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1], [0], [3], [4, 5, 7], [6]] :: ·)) checked540)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1], [0, 3, 4, 5, 7], [6]] :: ·)) checked541)
      (rfl : ([] : List Schedule) = []))))))))))

def out547 : List Schedule := [] ++ (out544.map ([[3], [0, 4], [2, 5], [1], [7], [6]] :: ·) ++
  out545.map ([[3], [0, 4], [2], [5], [1, 7], [6]] :: ·) ++
  out546.map ([[3], [0], [4], [2, 5], [1, 7], [6]] :: ·) ++ [])

theorem checked547 : fastSearch 6 11 [3, 0, 4, 2, 5, 1, 7, 6] = out547 :=
  (fastSearch_step 6 10 [3, 0, 4, 2, 5, 1, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [3, 0, 4, 2, 5, 1, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 10 (afterEvent e)).map (e :: ·)) next547).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 4], [2, 5], [1], [7], [6]] :: ·)) checked544)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 4], [2], [5], [1, 7], [6]] :: ·)) checked545)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0], [4], [2, 5], [1, 7], [6]] :: ·)) checked546)
      (rfl : ([] : List Schedule) = []))))))

def out552 : List Schedule := [] ++ (out90.map ([[3], [0, 2, 4], [1], [5], [7], [6]] :: ·) ++
  out543.map ([[3], [0, 2], [4], [1, 5], [7], [6]] :: ·) ++
  out547.map ([[3], [0], [2, 4], [1, 5], [7], [6]] :: ·) ++
  out548.map ([[3], [0, 2], [4], [1], [5, 7], [6]] :: ·) ++
  out549.map ([[3], [0], [2, 4], [1], [5, 7], [6]] :: ·) ++
  out550.map ([[3], [0], [2], [4], [1, 5, 7], [6]] :: ·) ++
  out551.map ([[3], [0, 2, 4], [1, 5, 7], [6]] :: ·) ++ [])

theorem checked552 : fastSearch 6 12 [3, 0, 2, 4, 1, 5, 7, 6] = out552 :=
  (fastSearch_step 6 11 [3, 0, 2, 4, 1, 5, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [3, 0, 2, 4, 1, 5, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 11 (afterEvent e)).map (e :: ·)) next552).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 2, 4], [1], [5], [7], [6]] :: ·)) checked90)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 2], [4], [1, 5], [7], [6]] :: ·)) checked543)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0], [2, 4], [1, 5], [7], [6]] :: ·)) checked547)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 2], [4], [1], [5, 7], [6]] :: ·)) checked548)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0], [2, 4], [1], [5, 7], [6]] :: ·)) checked549)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0], [2], [4], [1, 5, 7], [6]] :: ·)) checked550)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 2, 4], [1, 5, 7], [6]] :: ·)) checked551)
      (rfl : ([] : List Schedule) = []))))))))))

def out556 : List Schedule := [] ++ (out553.map ([[3], [0, 2], [1, 5], [4], [7], [6]] :: ·) ++
  out554.map ([[3], [0, 2], [1], [5], [4, 7], [6]] :: ·) ++
  out555.map ([[3], [0], [2], [1, 5], [4, 7], [6]] :: ·) ++ [])

theorem checked556 : fastSearch 6 12 [3, 0, 2, 1, 5, 4, 7, 6] = out556 :=
  (fastSearch_step 6 11 [3, 0, 2, 1, 5, 4, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [3, 0, 2, 1, 5, 4, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 11 (afterEvent e)).map (e :: ·)) next556).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 2], [1, 5], [4], [7], [6]] :: ·)) checked553)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 2], [1], [5], [4, 7], [6]] :: ·)) checked554)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0], [2], [1, 5], [4, 7], [6]] :: ·)) checked555)
      (rfl : ([] : List Schedule) = []))))))

def out560 : List Schedule := [] ++ (out548.map ([[3], [0, 2], [1, 4], [7], [5], [6]] :: ·) ++
  out557.map ([[3], [0, 2], [1], [4, 7], [5], [6]] :: ·) ++
  out558.map ([[3], [0], [2], [1, 4, 7], [5], [6]] :: ·) ++
  out559.map ([[3], [0], [2], [1, 4, 7], [5, 6]] :: ·) ++ [])

theorem checked560 : fastSearch 6 12 [3, 0, 2, 1, 4, 7, 5, 6] = out560 :=
  (fastSearch_step 6 11 [3, 0, 2, 1, 4, 7, 5, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [3, 0, 2, 1, 4, 7, 5, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 11 (afterEvent e)).map (e :: ·)) next560).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 2], [1, 4], [7], [5], [6]] :: ·)) checked548)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0, 2], [1], [4, 7], [5], [6]] :: ·)) checked557)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0], [2], [1, 4, 7], [5], [6]] :: ·)) checked558)
      (congrArg₂ List.append (congrArg (List.map ([[3], [0], [2], [1, 4, 7], [5, 6]] :: ·)) checked559)
      (rfl : ([] : List Schedule) = [])))))))

def out574 : List Schedule := [] ++ (out562.map ([[0, 3, 4], [2], [7], [1], [5], [6]] :: ·) ++
  out563.map ([[0, 3], [4], [2, 7], [1], [5], [6]] :: ·) ++
  out564.map ([[0], [3, 4], [2, 7], [1], [5], [6]] :: ·) ++
  out565.map ([[0, 3], [4], [2], [7], [1, 5], [6]] :: ·) ++
  out566.map ([[0], [3, 4], [2], [7], [1, 5], [6]] :: ·) ++
  out567.map ([[0], [3], [4], [2, 7], [1, 5], [6]] :: ·) ++
  out568.map ([[0, 3, 4], [2, 7], [1, 5], [6]] :: ·) ++
  out569.map ([[0, 3, 4], [2], [7], [1], [5, 6]] :: ·) ++
  out570.map ([[0, 3, 4], [2], [7], [1, 5, 6]] :: ·) ++
  out571.map ([[0, 3], [4], [2, 7], [1, 5, 6]] :: ·) ++
  out572.map ([[0], [3, 4], [2, 7], [1, 5, 6]] :: ·) ++
  out573.map ([[0, 3, 4], [2, 7], [1, 5, 6]] :: ·) ++ [])

theorem checked574 : fastSearch 6 11 [0, 3, 4, 2, 7, 1, 5, 6] = out574 :=
  (fastSearch_step 6 10 [0, 3, 4, 2, 7, 1, 5, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 3, 4, 2, 7, 1, 5, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 10 (afterEvent e)).map (e :: ·)) next574).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 4], [2], [7], [1], [5], [6]] :: ·)) checked562)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [4], [2, 7], [1], [5], [6]] :: ·)) checked563)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 4], [2, 7], [1], [5], [6]] :: ·)) checked564)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [4], [2], [7], [1, 5], [6]] :: ·)) checked565)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 4], [2], [7], [1, 5], [6]] :: ·)) checked566)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [4], [2, 7], [1, 5], [6]] :: ·)) checked567)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 4], [2, 7], [1, 5], [6]] :: ·)) checked568)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 4], [2], [7], [1], [5, 6]] :: ·)) checked569)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 4], [2], [7], [1, 5, 6]] :: ·)) checked570)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [4], [2, 7], [1, 5, 6]] :: ·)) checked571)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 4], [2, 7], [1, 5, 6]] :: ·)) checked572)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 4], [2, 7], [1, 5, 6]] :: ·)) checked573)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out576 : List Schedule := [] ++ (out549.map ([[0, 3], [2, 4], [1], [7], [5], [6]] :: ·) ++
  out561.map ([[0, 3], [2], [4], [1, 7], [5], [6]] :: ·) ++
  out574.map ([[0], [3], [2, 4], [1, 7], [5], [6]] :: ·) ++
  out575.map ([[0, 3], [2, 4], [1, 7], [5, 6]] :: ·) ++ [])

theorem checked576 : fastSearch 6 12 [0, 3, 2, 4, 1, 7, 5, 6] = out576 :=
  (fastSearch_step 6 11 [0, 3, 2, 4, 1, 7, 5, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 3, 2, 4, 1, 7, 5, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 11 (afterEvent e)).map (e :: ·)) next576).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [2, 4], [1], [7], [5], [6]] :: ·)) checked549)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [2], [4], [1, 7], [5], [6]] :: ·)) checked561)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [2, 4], [1, 7], [5], [6]] :: ·)) checked574)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [2, 4], [1, 7], [5, 6]] :: ·)) checked575)
      (rfl : ([] : List Schedule) = [])))))))

def out578 : List Schedule := [] ++ (out552.map ([[0, 3], [2], [1, 4], [5], [7], [6]] :: ·) ++
  out556.map ([[0, 3], [2], [1], [4, 5], [7], [6]] :: ·) ++
  out103.map ([[0], [3], [2], [1, 4, 5], [7], [6]] :: ·) ++
  out560.map ([[0, 3], [2], [1], [4], [5, 7], [6]] :: ·) ++
  out576.map ([[0], [3], [2], [1, 4], [5, 7], [6]] :: ·) ++
  out577.map ([[0], [3], [2], [1], [4, 5, 7], [6]] :: ·) ++ [])

theorem checked578 : fastSearch 6 13 [0, 3, 2, 1, 4, 5, 7, 6] = out578 :=
  (fastSearch_step 6 12 [0, 3, 2, 1, 4, 5, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 3, 2, 1, 4, 5, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 12 (afterEvent e)).map (e :: ·)) next578).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [2], [1, 4], [5], [7], [6]] :: ·)) checked552)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [2], [1], [4, 5], [7], [6]] :: ·)) checked556)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [2], [1, 4, 5], [7], [6]] :: ·)) checked103)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [2], [1], [4], [5, 7], [6]] :: ·)) checked560)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [2], [1, 4], [5, 7], [6]] :: ·)) checked576)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [2], [1], [4, 5, 7], [6]] :: ·)) checked577)
      (rfl : ([] : List Schedule) = [])))))))))

def out582 : List Schedule := [] ++ (out143.map ([[1, 4], [0, 5], [3], [2], [7], [6]] :: ·) ++
  out580.map ([[1, 4], [0], [5], [3], [2, 7], [6]] :: ·) ++
  out581.map ([[1], [4], [0, 5], [3], [2, 7], [6]] :: ·) ++ [])

theorem checked582 : fastSearch 6 11 [1, 4, 0, 5, 3, 2, 7, 6] = out582 :=
  (fastSearch_step 6 10 [1, 4, 0, 5, 3, 2, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 4, 0, 5, 3, 2, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 10 (afterEvent e)).map (e :: ·)) next582).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0, 5], [3], [2], [7], [6]] :: ·)) checked143)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0], [5], [3], [2, 7], [6]] :: ·)) checked580)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0, 5], [3], [2, 7], [6]] :: ·)) checked581)
      (rfl : ([] : List Schedule) = []))))))

def out593 : List Schedule := [] ++ (out583.map ([[1, 4], [0, 3], [5], [7], [2], [6]] :: ·) ++
  out580.map ([[1, 4], [0], [3, 5], [7], [2], [6]] :: ·) ++
  out584.map ([[1], [4], [0, 3, 5], [7], [2], [6]] :: ·) ++
  out585.map ([[1, 4], [0], [3], [5, 7], [2], [6]] :: ·) ++
  out586.map ([[1], [4], [0, 3], [5, 7], [2], [6]] :: ·) ++
  out587.map ([[1], [4], [0], [3, 5, 7], [2], [6]] :: ·) ++
  out588.map ([[1], [4], [0, 3, 5], [7], [2, 6]] :: ·) ++
  out589.map ([[1, 4], [0, 3], [5, 7], [2, 6]] :: ·) ++
  out590.map ([[1], [4], [0], [3, 5, 7], [2, 6]] :: ·) ++
  out591.map ([[1], [4], [0, 3, 5, 7], [2, 6]] :: ·) ++
  out592.map ([[1, 4], [0, 3, 5, 7], [2, 6]] :: ·) ++ [])

theorem checked593 : fastSearch 6 11 [1, 4, 0, 3, 5, 7, 2, 6] = out593 :=
  (fastSearch_step 6 10 [1, 4, 0, 3, 5, 7, 2, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 4, 0, 3, 5, 7, 2, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 10 (afterEvent e)).map (e :: ·)) next593).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0, 3], [5], [7], [2], [6]] :: ·)) checked583)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0], [3, 5], [7], [2], [6]] :: ·)) checked580)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0, 3, 5], [7], [2], [6]] :: ·)) checked584)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0], [3], [5, 7], [2], [6]] :: ·)) checked585)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0, 3], [5, 7], [2], [6]] :: ·)) checked586)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0], [3, 5, 7], [2], [6]] :: ·)) checked587)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0, 3, 5], [7], [2, 6]] :: ·)) checked588)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0, 3], [5, 7], [2, 6]] :: ·)) checked589)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0], [3, 5, 7], [2, 6]] :: ·)) checked590)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0, 3, 5, 7], [2, 6]] :: ·)) checked591)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0, 3, 5, 7], [2, 6]] :: ·)) checked592)
      (rfl : ([] : List Schedule) = []))))))))))))))

def out595 : List Schedule := [] ++ (out582.map ([[1], [0, 4], [3, 5], [2], [7], [6]] :: ·) ++
  out593.map ([[1], [0, 4], [3], [5], [2, 7], [6]] :: ·) ++
  out594.map ([[1], [0], [4], [3, 5], [2, 7], [6]] :: ·) ++ [])

theorem checked595 : fastSearch 6 12 [1, 0, 4, 3, 5, 2, 7, 6] = out595 :=
  (fastSearch_step 6 11 [1, 0, 4, 3, 5, 2, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 4, 3, 5, 2, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 11 (afterEvent e)).map (e :: ·)) next595).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 4], [3, 5], [2], [7], [6]] :: ·)) checked582)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 4], [3], [5], [2, 7], [6]] :: ·)) checked593)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [4], [3, 5], [2, 7], [6]] :: ·)) checked594)
      (rfl : ([] : List Schedule) = []))))))

def out602 : List Schedule := [] ++ (out596.map ([[0, 4], [1, 3], [5], [2], [7], [6]] :: ·) ++
  out597.map ([[0, 4], [1], [3, 5], [2], [7], [6]] :: ·) ++
  out303.map ([[0], [4], [1, 3, 5], [2], [7], [6]] :: ·) ++
  out598.map ([[0, 4], [1], [3], [5], [2, 7], [6]] :: ·) ++
  out599.map ([[0], [4], [1, 3], [5], [2, 7], [6]] :: ·) ++
  out600.map ([[0], [4], [1], [3, 5], [2, 7], [6]] :: ·) ++
  out601.map ([[0, 4], [1, 3, 5], [2, 7], [6]] :: ·) ++ [])

theorem checked602 : fastSearch 6 12 [0, 4, 1, 3, 5, 2, 7, 6] = out602 :=
  (fastSearch_step 6 11 [0, 4, 1, 3, 5, 2, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 4, 1, 3, 5, 2, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 11 (afterEvent e)).map (e :: ·)) next602).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [1, 3], [5], [2], [7], [6]] :: ·)) checked596)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [1], [3, 5], [2], [7], [6]] :: ·)) checked597)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [1, 3, 5], [2], [7], [6]] :: ·)) checked303)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [1], [3], [5], [2, 7], [6]] :: ·)) checked598)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [1, 3], [5], [2, 7], [6]] :: ·)) checked599)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [1], [3, 5], [2, 7], [6]] :: ·)) checked600)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [1, 3, 5], [2, 7], [6]] :: ·)) checked601)
      (rfl : ([] : List Schedule) = []))))))))))

def out613 : List Schedule := [] ++ (out603.map ([[1, 4], [0, 3], [7], [2], [5], [6]] :: ·) ++
  out604.map ([[1, 4], [0], [3, 7], [2], [5], [6]] :: ·) ++
  out605.map ([[1], [4], [0, 3, 7], [2], [5], [6]] :: ·) ++
  out585.map ([[1, 4], [0], [3], [7], [2, 5], [6]] :: ·) ++
  out586.map ([[1], [4], [0, 3], [7], [2, 5], [6]] :: ·) ++
  out606.map ([[1], [4], [0], [3, 7], [2, 5], [6]] :: ·) ++
  out607.map ([[1, 4], [0, 3, 7], [2, 5], [6]] :: ·) ++
  out608.map ([[1], [4], [0, 3, 7], [2], [5, 6]] :: ·) ++
  out609.map ([[1, 4], [0, 3], [7], [2, 5, 6]] :: ·) ++
  out610.map ([[1, 4], [0], [3, 7], [2, 5, 6]] :: ·) ++
  out611.map ([[1], [4], [0, 3, 7], [2, 5, 6]] :: ·) ++
  out612.map ([[1, 4], [0, 3, 7], [2, 5, 6]] :: ·) ++ [])

theorem checked613 : fastSearch 6 11 [1, 4, 0, 3, 7, 2, 5, 6] = out613 :=
  (fastSearch_step 6 10 [1, 4, 0, 3, 7, 2, 5, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 4, 0, 3, 7, 2, 5, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 10 (afterEvent e)).map (e :: ·)) next613).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0, 3], [7], [2], [5], [6]] :: ·)) checked603)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0], [3, 7], [2], [5], [6]] :: ·)) checked604)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0, 3, 7], [2], [5], [6]] :: ·)) checked605)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0], [3], [7], [2, 5], [6]] :: ·)) checked585)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0, 3], [7], [2, 5], [6]] :: ·)) checked586)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0], [3, 7], [2, 5], [6]] :: ·)) checked606)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0, 3, 7], [2, 5], [6]] :: ·)) checked607)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0, 3, 7], [2], [5, 6]] :: ·)) checked608)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0, 3], [7], [2, 5, 6]] :: ·)) checked609)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0], [3, 7], [2, 5, 6]] :: ·)) checked610)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0, 3, 7], [2, 5, 6]] :: ·)) checked611)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0, 3, 7], [2, 5, 6]] :: ·)) checked612)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out614 : List Schedule := [] ++ (out613.map ([[1], [0, 4], [3], [2, 7], [5], [6]] :: ·) ++ [])

theorem checked614 : fastSearch 6 12 [1, 0, 4, 3, 2, 7, 5, 6] = out614 :=
  (fastSearch_step 6 11 [1, 0, 4, 3, 2, 7, 5, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 4, 3, 2, 7, 5, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 11 (afterEvent e)).map (e :: ·)) next614).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 4], [3], [2, 7], [5], [6]] :: ·)) checked613)
      (rfl : ([] : List Schedule) = []))))

def out621 : List Schedule := [] ++ (out617.map ([[0, 4], [3], [1, 7], [2], [5], [6]] :: ·) ++
  out618.map ([[0, 4], [3], [1], [7], [2, 5], [6]] :: ·) ++
  out619.map ([[0], [4], [3], [1, 7], [2, 5], [6]] :: ·) ++
  out620.map ([[0, 4], [3], [1, 7], [2, 5, 6]] :: ·) ++ [])

theorem checked621 : fastSearch 6 11 [0, 4, 3, 1, 7, 2, 5, 6] = out621 :=
  (fastSearch_step 6 10 [0, 4, 3, 1, 7, 2, 5, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 4, 3, 1, 7, 2, 5, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 10 (afterEvent e)).map (e :: ·)) next621).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [3], [1, 7], [2], [5], [6]] :: ·)) checked617)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [3], [1], [7], [2, 5], [6]] :: ·)) checked618)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [3], [1, 7], [2, 5], [6]] :: ·)) checked619)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [3], [1, 7], [2, 5, 6]] :: ·)) checked620)
      (rfl : ([] : List Schedule) = [])))))))

def out623 : List Schedule := [] ++ (out615.map ([[0, 4], [1, 3], [2], [7], [5], [6]] :: ·) ++
  out616.map ([[0, 4], [1], [3], [2, 7], [5], [6]] :: ·) ++
  out621.map ([[0], [4], [1, 3], [2, 7], [5], [6]] :: ·) ++
  out622.map ([[0, 4], [1, 3], [2, 7], [5, 6]] :: ·) ++ [])

theorem checked623 : fastSearch 6 12 [0, 4, 1, 3, 2, 7, 5, 6] = out623 :=
  (fastSearch_step 6 11 [0, 4, 1, 3, 2, 7, 5, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 4, 1, 3, 2, 7, 5, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 11 (afterEvent e)).map (e :: ·)) next623).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [1, 3], [2], [7], [5], [6]] :: ·)) checked615)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [1], [3], [2, 7], [5], [6]] :: ·)) checked616)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [1, 3], [2, 7], [5], [6]] :: ·)) checked621)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [1, 3], [2, 7], [5, 6]] :: ·)) checked622)
      (rfl : ([] : List Schedule) = [])))))))

def out626 : List Schedule := [] ++ (out312.map ([[0, 1, 4], [3], [2], [5], [7], [6]] :: ·) ++
  out595.map ([[0, 1], [4], [3], [2, 5], [7], [6]] :: ·) ++
  out602.map ([[0], [1, 4], [3], [2, 5], [7], [6]] :: ·) ++
  out614.map ([[0, 1], [4], [3], [2], [5, 7], [6]] :: ·) ++
  out623.map ([[0], [1, 4], [3], [2], [5, 7], [6]] :: ·) ++
  out624.map ([[0], [1], [4], [3], [2, 5, 7], [6]] :: ·) ++
  out625.map ([[0, 1, 4], [3], [2, 5, 7], [6]] :: ·) ++ [])

theorem checked626 : fastSearch 6 13 [0, 1, 4, 3, 2, 5, 7, 6] = out626 :=
  (fastSearch_step 6 12 [0, 1, 4, 3, 2, 5, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 4, 3, 2, 5, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 12 (afterEvent e)).map (e :: ·)) next626).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [3], [2], [5], [7], [6]] :: ·)) checked312)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [4], [3], [2, 5], [7], [6]] :: ·)) checked595)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4], [3], [2, 5], [7], [6]] :: ·)) checked602)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [4], [3], [2], [5, 7], [6]] :: ·)) checked614)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4], [3], [2], [5, 7], [6]] :: ·)) checked623)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4], [3], [2, 5, 7], [6]] :: ·)) checked624)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [3], [2, 5, 7], [6]] :: ·)) checked625)
      (rfl : ([] : List Schedule) = []))))))))))

def out634 : List Schedule := [] ++ (out629.map ([[3], [1, 5], [0, 2], [4], [7], [6]] :: ·) ++
  out630.map ([[3], [1, 5], [0], [2, 4], [7], [6]] :: ·) ++
  out631.map ([[3], [1], [5], [0, 2, 4], [7], [6]] :: ·) ++
  out632.map ([[3], [1, 5], [0], [2], [4, 7], [6]] :: ·) ++
  out58.map ([[3], [1], [5], [0, 2], [4, 7], [6]] :: ·) ++
  out633.map ([[3], [1], [5], [0], [2, 4, 7], [6]] :: ·) ++ [])

theorem checked634 : fastSearch 6 11 [3, 1, 5, 0, 2, 4, 7, 6] = out634 :=
  (fastSearch_step 6 10 [3, 1, 5, 0, 2, 4, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [3, 1, 5, 0, 2, 4, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 10 (afterEvent e)).map (e :: ·)) next634).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[3], [1, 5], [0, 2], [4], [7], [6]] :: ·)) checked629)
      (congrArg₂ List.append (congrArg (List.map ([[3], [1, 5], [0], [2, 4], [7], [6]] :: ·)) checked630)
      (congrArg₂ List.append (congrArg (List.map ([[3], [1], [5], [0, 2, 4], [7], [6]] :: ·)) checked631)
      (congrArg₂ List.append (congrArg (List.map ([[3], [1, 5], [0], [2], [4, 7], [6]] :: ·)) checked632)
      (congrArg₂ List.append (congrArg (List.map ([[3], [1], [5], [0, 2], [4, 7], [6]] :: ·)) checked58)
      (congrArg₂ List.append (congrArg (List.map ([[3], [1], [5], [0], [2, 4, 7], [6]] :: ·)) checked633)
      (rfl : ([] : List Schedule) = [])))))))))

def out643 : List Schedule := [] ++ (out636.map ([[1, 3, 5], [0], [4], [2], [7], [6]] :: ·) ++
  out637.map ([[1, 3], [5], [0, 4], [2], [7], [6]] :: ·) ++
  out638.map ([[1], [3, 5], [0, 4], [2], [7], [6]] :: ·) ++
  out639.map ([[1, 3], [5], [0], [4], [2, 7], [6]] :: ·) ++
  out640.map ([[1], [3, 5], [0], [4], [2, 7], [6]] :: ·) ++
  out641.map ([[1], [3], [5], [0, 4], [2, 7], [6]] :: ·) ++
  out642.map ([[1, 3, 5], [0, 4], [2, 7], [6]] :: ·) ++ [])

theorem checked643 : fastSearch 6 11 [1, 3, 5, 0, 4, 2, 7, 6] = out643 :=
  (fastSearch_step 6 10 [1, 3, 5, 0, 4, 2, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 3, 5, 0, 4, 2, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 10 (afterEvent e)).map (e :: ·)) next643).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3, 5], [0], [4], [2], [7], [6]] :: ·)) checked636)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [5], [0, 4], [2], [7], [6]] :: ·)) checked637)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3, 5], [0, 4], [2], [7], [6]] :: ·)) checked638)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [5], [0], [4], [2, 7], [6]] :: ·)) checked639)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3, 5], [0], [4], [2, 7], [6]] :: ·)) checked640)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [5], [0, 4], [2, 7], [6]] :: ·)) checked641)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3, 5], [0, 4], [2, 7], [6]] :: ·)) checked642)
      (rfl : ([] : List Schedule) = []))))))))))

def out651 : List Schedule := [] ++ (out644.map ([[1, 3, 5], [0], [2], [7], [4], [6]] :: ·) ++
  out58.map ([[1, 3], [5], [0, 2], [7], [4], [6]] :: ·) ++
  out59.map ([[1], [3, 5], [0, 2], [7], [4], [6]] :: ·) ++
  out645.map ([[1, 3], [5], [0], [2, 7], [4], [6]] :: ·) ++
  out355.map ([[1], [3, 5], [0], [2, 7], [4], [6]] :: ·) ++
  out646.map ([[1], [3], [5], [0, 2, 7], [4], [6]] :: ·) ++
  out647.map ([[1, 3, 5], [0, 2, 7], [4], [6]] :: ·) ++
  out648.map ([[1, 3, 5], [0], [2], [7], [4, 6]] :: ·) ++
  out649.map ([[1], [3], [5], [0, 2, 7], [4, 6]] :: ·) ++
  out650.map ([[1, 3, 5], [0, 2, 7], [4, 6]] :: ·) ++ [])

theorem checked651 : fastSearch 6 11 [1, 3, 5, 0, 2, 7, 4, 6] = out651 :=
  (fastSearch_step 6 10 [1, 3, 5, 0, 2, 7, 4, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 3, 5, 0, 2, 7, 4, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 10 (afterEvent e)).map (e :: ·)) next651).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3, 5], [0], [2], [7], [4], [6]] :: ·)) checked644)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [5], [0, 2], [7], [4], [6]] :: ·)) checked58)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3, 5], [0, 2], [7], [4], [6]] :: ·)) checked59)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [5], [0], [2, 7], [4], [6]] :: ·)) checked645)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3, 5], [0], [2, 7], [4], [6]] :: ·)) checked355)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [5], [0, 2, 7], [4], [6]] :: ·)) checked646)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3, 5], [0, 2, 7], [4], [6]] :: ·)) checked647)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3, 5], [0], [2], [7], [4, 6]] :: ·)) checked648)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [5], [0, 2, 7], [4, 6]] :: ·)) checked649)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3, 5], [0, 2, 7], [4, 6]] :: ·)) checked650)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out654 : List Schedule := [] ++ (out634.map ([[1, 3], [0, 5], [2], [4], [7], [6]] :: ·) ++
  out635.map ([[1, 3], [0], [5], [2, 4], [7], [6]] :: ·) ++
  out643.map ([[1], [3], [0, 5], [2, 4], [7], [6]] :: ·) ++
  out466.map ([[1, 3], [0], [5], [2], [4, 7], [6]] :: ·) ++
  out651.map ([[1], [3], [0, 5], [2], [4, 7], [6]] :: ·) ++
  out652.map ([[1], [3], [0], [5], [2, 4, 7], [6]] :: ·) ++
  out653.map ([[1, 3], [0, 5], [2, 4, 7], [6]] :: ·) ++ [])

theorem checked654 : fastSearch 6 12 [1, 3, 0, 5, 2, 4, 7, 6] = out654 :=
  (fastSearch_step 6 11 [1, 3, 0, 5, 2, 4, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 3, 0, 5, 2, 4, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 11 (afterEvent e)).map (e :: ·)) next654).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0, 5], [2], [4], [7], [6]] :: ·)) checked634)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0], [5], [2, 4], [7], [6]] :: ·)) checked635)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0, 5], [2, 4], [7], [6]] :: ·)) checked643)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0], [5], [2], [4, 7], [6]] :: ·)) checked466)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0, 5], [2], [4, 7], [6]] :: ·)) checked651)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0], [5], [2, 4, 7], [6]] :: ·)) checked652)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0, 5], [2, 4, 7], [6]] :: ·)) checked653)
      (rfl : ([] : List Schedule) = []))))))))))

def out663 : List Schedule := [] ++ (out346.map ([[1, 3], [0, 2], [5], [7], [4], [6]] :: ·) ++
  out466.map ([[1, 3], [0], [2, 5], [7], [4], [6]] :: ·) ++
  out655.map ([[1], [3], [0, 2, 5], [7], [4], [6]] :: ·) ++
  out656.map ([[1, 3], [0], [2], [5, 7], [4], [6]] :: ·) ++
  out657.map ([[1], [3], [0, 2], [5, 7], [4], [6]] :: ·) ++
  out658.map ([[1], [3], [0], [2, 5, 7], [4], [6]] :: ·) ++
  out66.map ([[1], [3], [0, 2, 5], [7], [4, 6]] :: ·) ++
  out659.map ([[1, 3], [0, 2], [5, 7], [4, 6]] :: ·) ++
  out660.map ([[1], [3], [0], [2, 5, 7], [4, 6]] :: ·) ++
  out661.map ([[1], [3], [0, 2, 5, 7], [4, 6]] :: ·) ++
  out662.map ([[1, 3], [0, 2, 5, 7], [4, 6]] :: ·) ++ [])

theorem checked663 : fastSearch 6 12 [1, 3, 0, 2, 5, 7, 4, 6] = out663 :=
  (fastSearch_step 6 11 [1, 3, 0, 2, 5, 7, 4, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 3, 0, 2, 5, 7, 4, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 11 (afterEvent e)).map (e :: ·)) next663).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0, 2], [5], [7], [4], [6]] :: ·)) checked346)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0], [2, 5], [7], [4], [6]] :: ·)) checked466)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0, 2, 5], [7], [4], [6]] :: ·)) checked655)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0], [2], [5, 7], [4], [6]] :: ·)) checked656)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0, 2], [5, 7], [4], [6]] :: ·)) checked657)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0], [2, 5, 7], [4], [6]] :: ·)) checked658)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0, 2, 5], [7], [4, 6]] :: ·)) checked66)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0, 2], [5, 7], [4, 6]] :: ·)) checked659)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0], [2, 5, 7], [4, 6]] :: ·)) checked660)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0, 2, 5, 7], [4, 6]] :: ·)) checked661)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0, 2, 5, 7], [4, 6]] :: ·)) checked662)
      (rfl : ([] : List Schedule) = []))))))))))))))

def out676 : List Schedule := [] ++ (out645.map ([[1, 3], [0, 5], [7], [2], [4], [6]] :: ·) ++
  out665.map ([[1, 3], [0], [5, 7], [2], [4], [6]] :: ·) ++
  out666.map ([[1], [3], [0, 5, 7], [2], [4], [6]] :: ·) ++
  out667.map ([[1, 3], [0], [5], [7], [2, 4], [6]] :: ·) ++
  out668.map ([[1], [3], [0, 5], [7], [2, 4], [6]] :: ·) ++
  out669.map ([[1], [3], [0], [5, 7], [2, 4], [6]] :: ·) ++
  out670.map ([[1, 3], [0, 5, 7], [2, 4], [6]] :: ·) ++
  out671.map ([[1], [3], [0, 5, 7], [2], [4, 6]] :: ·) ++
  out672.map ([[1, 3], [0, 5], [7], [2, 4, 6]] :: ·) ++
  out673.map ([[1, 3], [0], [5, 7], [2, 4, 6]] :: ·) ++
  out674.map ([[1], [3], [0, 5, 7], [2, 4, 6]] :: ·) ++
  out675.map ([[1, 3], [0, 5, 7], [2, 4, 6]] :: ·) ++ [])

theorem checked676 : fastSearch 6 11 [1, 3, 0, 5, 7, 2, 4, 6] = out676 :=
  (fastSearch_step 6 10 [1, 3, 0, 5, 7, 2, 4, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 3, 0, 5, 7, 2, 4, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 10 (afterEvent e)).map (e :: ·)) next676).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0, 5], [7], [2], [4], [6]] :: ·)) checked645)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0], [5, 7], [2], [4], [6]] :: ·)) checked665)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0, 5, 7], [2], [4], [6]] :: ·)) checked666)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0], [5], [7], [2, 4], [6]] :: ·)) checked667)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0, 5], [7], [2, 4], [6]] :: ·)) checked668)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0], [5, 7], [2, 4], [6]] :: ·)) checked669)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0, 5, 7], [2, 4], [6]] :: ·)) checked670)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0, 5, 7], [2], [4, 6]] :: ·)) checked671)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0, 5], [7], [2, 4, 6]] :: ·)) checked672)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0], [5, 7], [2, 4, 6]] :: ·)) checked673)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0, 5, 7], [2, 4, 6]] :: ·)) checked674)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0, 5, 7], [2, 4, 6]] :: ·)) checked675)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out678 : List Schedule := [] ++ (out664.map ([[1], [0, 3, 5], [2], [7], [4], [6]] :: ·) ++
  out676.map ([[1], [0, 3], [5], [2, 7], [4], [6]] :: ·) ++
  out677.map ([[1], [0], [3, 5], [2, 7], [4], [6]] :: ·) ++
  out425.map ([[1], [0, 3, 5], [2], [7], [4, 6]] :: ·) ++ [])

theorem checked678 : fastSearch 6 12 [1, 0, 3, 5, 2, 7, 4, 6] = out678 :=
  (fastSearch_step 6 11 [1, 0, 3, 5, 2, 7, 4, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 3, 5, 2, 7, 4, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 11 (afterEvent e)).map (e :: ·)) next678).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3, 5], [2], [7], [4], [6]] :: ·)) checked664)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3], [5], [2, 7], [4], [6]] :: ·)) checked676)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [3, 5], [2, 7], [4], [6]] :: ·)) checked677)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3, 5], [2], [7], [4, 6]] :: ·)) checked425)
      (rfl : ([] : List Schedule) = [])))))))

def out679 : List Schedule := [] ++ (out654.map ([[1], [0, 3], [2, 5], [4], [7], [6]] :: ·) ++
  out663.map ([[1], [0, 3], [2], [5], [4, 7], [6]] :: ·) ++
  out678.map ([[1], [0], [3], [2, 5], [4, 7], [6]] :: ·) ++ [])

theorem checked679 : fastSearch 6 13 [1, 0, 3, 2, 5, 4, 7, 6] = out679 :=
  (fastSearch_step 6 12 [1, 0, 3, 2, 5, 4, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 3, 2, 5, 4, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 12 (afterEvent e)).map (e :: ·)) next679).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3], [2, 5], [4], [7], [6]] :: ·)) checked654)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3], [2], [5], [4, 7], [6]] :: ·)) checked663)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [3], [2, 5], [4, 7], [6]] :: ·)) checked678)
      (rfl : ([] : List Schedule) = []))))))

def out688 : List Schedule := [] ++ (out681.map ([[1, 5], [0, 4], [2], [3], [7], [6]] :: ·) ++
  out682.map ([[1, 5], [0], [4], [2, 3], [7], [6]] :: ·) ++
  out683.map ([[1], [5], [0, 4], [2, 3], [7], [6]] :: ·) ++
  out684.map ([[1, 5], [0], [4], [2], [3, 7], [6]] :: ·) ++
  out685.map ([[1], [5], [0, 4], [2], [3, 7], [6]] :: ·) ++
  out686.map ([[1], [5], [0], [4], [2, 3, 7], [6]] :: ·) ++
  out687.map ([[1, 5], [0, 4], [2, 3, 7], [6]] :: ·) ++ [])

theorem checked688 : fastSearch 6 11 [1, 5, 0, 4, 2, 3, 7, 6] = out688 :=
  (fastSearch_step 6 10 [1, 5, 0, 4, 2, 3, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 5, 0, 4, 2, 3, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 10 (afterEvent e)).map (e :: ·)) next688).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1, 5], [0, 4], [2], [3], [7], [6]] :: ·)) checked681)
      (congrArg₂ List.append (congrArg (List.map ([[1, 5], [0], [4], [2, 3], [7], [6]] :: ·)) checked682)
      (congrArg₂ List.append (congrArg (List.map ([[1], [5], [0, 4], [2, 3], [7], [6]] :: ·)) checked683)
      (congrArg₂ List.append (congrArg (List.map ([[1, 5], [0], [4], [2], [3, 7], [6]] :: ·)) checked684)
      (congrArg₂ List.append (congrArg (List.map ([[1], [5], [0, 4], [2], [3, 7], [6]] :: ·)) checked685)
      (congrArg₂ List.append (congrArg (List.map ([[1], [5], [0], [4], [2, 3, 7], [6]] :: ·)) checked686)
      (congrArg₂ List.append (congrArg (List.map ([[1, 5], [0, 4], [2, 3, 7], [6]] :: ·)) checked687)
      (rfl : ([] : List Schedule) = []))))))))))

def out691 : List Schedule := [] ++ (out688.map ([[1], [0, 5], [2, 4], [3], [7], [6]] :: ·) ++
  out689.map ([[1], [0, 5], [2], [4], [3, 7], [6]] :: ·) ++
  out690.map ([[1], [0], [5], [2, 4], [3, 7], [6]] :: ·) ++ [])

theorem checked691 : fastSearch 6 12 [1, 0, 5, 2, 4, 3, 7, 6] = out691 :=
  (fastSearch_step 6 11 [1, 0, 5, 2, 4, 3, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 5, 2, 4, 3, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 11 (afterEvent e)).map (e :: ·)) next691).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 5], [2, 4], [3], [7], [6]] :: ·)) checked688)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 5], [2], [4], [3, 7], [6]] :: ·)) checked689)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [5], [2, 4], [3, 7], [6]] :: ·)) checked690)
      (rfl : ([] : List Schedule) = []))))))

def out696 : List Schedule := [] ++ (out692.map ([[1], [0, 2, 5], [4], [7], [3], [6]] :: ·) ++
  out693.map ([[1], [0, 2], [5], [4, 7], [3], [6]] :: ·) ++
  out694.map ([[1], [0], [2, 5], [4, 7], [3], [6]] :: ·) ++
  out695.map ([[1], [0, 2, 5], [4], [7], [3, 6]] :: ·) ++ [])

theorem checked696 : fastSearch 6 12 [1, 0, 2, 5, 4, 7, 3, 6] = out696 :=
  (fastSearch_step 6 11 [1, 0, 2, 5, 4, 7, 3, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 2, 5, 4, 7, 3, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 11 (afterEvent e)).map (e :: ·)) next696).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2, 5], [4], [7], [3], [6]] :: ·)) checked692)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2], [5], [4, 7], [3], [6]] :: ·)) checked693)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [2, 5], [4, 7], [3], [6]] :: ·)) checked694)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2, 5], [4], [7], [3, 6]] :: ·)) checked695)
      (rfl : ([] : List Schedule) = [])))))))

def out701 : List Schedule := [] ++ (out697.map ([[0, 2], [1, 5], [4], [7], [3], [6]] :: ·) ++
  out698.map ([[0, 2], [1], [5], [4, 7], [3], [6]] :: ·) ++
  out699.map ([[0], [2], [1, 5], [4, 7], [3], [6]] :: ·) ++
  out700.map ([[0, 2], [1, 5], [4, 7], [3, 6]] :: ·) ++ [])

theorem checked701 : fastSearch 6 12 [0, 2, 1, 5, 4, 7, 3, 6] = out701 :=
  (fastSearch_step 6 11 [0, 2, 1, 5, 4, 7, 3, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 1, 5, 4, 7, 3, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 11 (afterEvent e)).map (e :: ·)) next701).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1, 5], [4], [7], [3], [6]] :: ·)) checked697)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1], [5], [4, 7], [3], [6]] :: ·)) checked698)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 5], [4, 7], [3], [6]] :: ·)) checked699)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1, 5], [4, 7], [3, 6]] :: ·)) checked700)
      (rfl : ([] : List Schedule) = [])))))))

def out707 : List Schedule := [] ++ (out703.map ([[0, 5], [1, 4], [2], [7], [3], [6]] :: ·) ++
  out704.map ([[0, 5], [1], [4], [2, 7], [3], [6]] :: ·) ++
  out705.map ([[0], [5], [1, 4], [2, 7], [3], [6]] :: ·) ++
  out706.map ([[0, 5], [1, 4], [2, 7], [3, 6]] :: ·) ++ [])

theorem checked707 : fastSearch 6 11 [0, 5, 1, 4, 2, 7, 3, 6] = out707 :=
  (fastSearch_step 6 10 [0, 5, 1, 4, 2, 7, 3, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 5, 1, 4, 2, 7, 3, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 10 (afterEvent e)).map (e :: ·)) next707).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 5], [1, 4], [2], [7], [3], [6]] :: ·)) checked703)
      (congrArg₂ List.append (congrArg (List.map ([[0, 5], [1], [4], [2, 7], [3], [6]] :: ·)) checked704)
      (congrArg₂ List.append (congrArg (List.map ([[0], [5], [1, 4], [2, 7], [3], [6]] :: ·)) checked705)
      (congrArg₂ List.append (congrArg (List.map ([[0, 5], [1, 4], [2, 7], [3, 6]] :: ·)) checked706)
      (rfl : ([] : List Schedule) = [])))))))

def out714 : List Schedule := [] ++ (out702.map ([[0, 1, 5], [2], [4], [7], [3], [6]] :: ·) ++
  out690.map ([[0, 1], [5], [2, 4], [7], [3], [6]] :: ·) ++
  out707.map ([[0], [1, 5], [2, 4], [7], [3], [6]] :: ·) ++
  out694.map ([[0, 1], [5], [2], [4, 7], [3], [6]] :: ·) ++
  out708.map ([[0], [1, 5], [2], [4, 7], [3], [6]] :: ·) ++
  out709.map ([[0], [1], [5], [2, 4, 7], [3], [6]] :: ·) ++
  out710.map ([[0, 1, 5], [2, 4, 7], [3], [6]] :: ·) ++
  out711.map ([[0, 1, 5], [2], [4], [7], [3, 6]] :: ·) ++
  out712.map ([[0], [1], [5], [2, 4, 7], [3, 6]] :: ·) ++
  out713.map ([[0, 1, 5], [2, 4, 7], [3, 6]] :: ·) ++ [])

theorem checked714 : fastSearch 6 12 [0, 1, 5, 2, 4, 7, 3, 6] = out714 :=
  (fastSearch_step 6 11 [0, 1, 5, 2, 4, 7, 3, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 5, 2, 4, 7, 3, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 11 (afterEvent e)).map (e :: ·)) next714).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 5], [2], [4], [7], [3], [6]] :: ·)) checked702)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [5], [2, 4], [7], [3], [6]] :: ·)) checked690)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 5], [2, 4], [7], [3], [6]] :: ·)) checked707)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [5], [2], [4, 7], [3], [6]] :: ·)) checked694)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 5], [2], [4, 7], [3], [6]] :: ·)) checked708)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [5], [2, 4, 7], [3], [6]] :: ·)) checked709)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 5], [2, 4, 7], [3], [6]] :: ·)) checked710)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 5], [2], [4], [7], [3, 6]] :: ·)) checked711)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [5], [2, 4, 7], [3, 6]] :: ·)) checked712)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 5], [2, 4, 7], [3, 6]] :: ·)) checked713)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out715 : List Schedule := [] ++ (out9.map ([[0, 1, 2], [5], [4], [3], [7], [6]] :: ·) ++
  out691.map ([[0, 1], [2, 5], [4], [3], [7], [6]] :: ·) ++
  out487.map ([[0], [1, 2, 5], [4], [3], [7], [6]] :: ·) ++
  out696.map ([[0, 1], [2], [5], [4], [3, 7], [6]] :: ·) ++
  out701.map ([[0], [1, 2], [5], [4], [3, 7], [6]] :: ·) ++
  out714.map ([[0], [1], [2, 5], [4], [3, 7], [6]] :: ·) ++ [])

theorem checked715 : fastSearch 6 13 [0, 1, 2, 5, 4, 3, 7, 6] = out715 :=
  (fastSearch_step 6 12 [0, 1, 2, 5, 4, 3, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 2, 5, 4, 3, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 6 12 (afterEvent e)).map (e :: ·)) next715).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [5], [4], [3], [7], [6]] :: ·)) checked9)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2, 5], [4], [3], [7], [6]] :: ·)) checked691)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 5], [4], [3], [7], [6]] :: ·)) checked487)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2], [5], [4], [3, 7], [6]] :: ·)) checked696)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2], [5], [4], [3, 7], [6]] :: ·)) checked701)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 5], [4], [3, 7], [6]] :: ·)) checked714)
      (rfl : ([] : List Schedule) = [])))))))))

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

def paths : List Schedule := out755

theorem paths_eq : markedEightSchedulesWithoutFourAt 6 = paths := by
  exact (searchWithoutFour_eq 6).symm.trans ((fastSearch_eq 6 14 (List.range 8)).symm.trans checked755)

end MarkedDeterminantCoverage6
