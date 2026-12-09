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

def out256 : List Schedule := [] ++ (out246.map ([[0, 1, 3], [6], [2], [7], [4], [5]] :: ·) ++
  out247.map ([[0], [1], [3, 6], [2, 7], [4], [5]] :: ·) ++
  out248.map ([[0, 1, 3, 6], [2, 7], [4], [5]] :: ·) ++
  out249.map ([[0], [1], [3, 6], [2], [7], [4, 5]] :: ·) ++
  out250.map ([[0, 1, 3, 6], [2], [7], [4, 5]] :: ·) ++
  out251.map ([[0], [1], [3], [6], [2, 7], [4, 5]] :: ·) ++
  out252.map ([[0, 1, 3], [6], [2, 7], [4, 5]] :: ·) ++
  out253.map ([[0, 1], [3, 6], [2, 7], [4, 5]] :: ·) ++
  out254.map ([[0], [1, 3, 6], [2, 7], [4, 5]] :: ·) ++
  out255.map ([[0, 1, 3, 6], [2, 7], [4, 5]] :: ·) ++ [])

theorem checked256 : fastSearch 1 11 [0, 1, 3, 6, 2, 7, 4, 5] = out256 :=
  (fastSearch_step 1 10 [0, 1, 3, 6, 2, 7, 4, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 3, 6, 2, 7, 4, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 10 (afterEvent e)).map (e :: ·)) next256).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [6], [2], [7], [4], [5]] :: ·)) checked246)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3, 6], [2, 7], [4], [5]] :: ·)) checked247)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3, 6], [2, 7], [4], [5]] :: ·)) checked248)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3, 6], [2], [7], [4, 5]] :: ·)) checked249)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3, 6], [2], [7], [4, 5]] :: ·)) checked250)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3], [6], [2, 7], [4, 5]] :: ·)) checked251)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [6], [2, 7], [4, 5]] :: ·)) checked252)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [3, 6], [2, 7], [4, 5]] :: ·)) checked253)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3, 6], [2, 7], [4, 5]] :: ·)) checked254)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3, 6], [2, 7], [4, 5]] :: ·)) checked255)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out258 : List Schedule := [] ++ (out245.map ([[0, 1, 3], [2], [6], [4], [7], [5]] :: ·) ++
  out256.map ([[0], [1], [3], [2, 6], [4, 7], [5]] :: ·) ++
  out257.map ([[0, 1, 3], [2, 6], [4, 7], [5]] :: ·) ++ [])

theorem checked258 : fastSearch 1 12 [0, 1, 3, 2, 6, 4, 7, 5] = out258 :=
  (fastSearch_step 1 11 [0, 1, 3, 2, 6, 4, 7, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 3, 2, 6, 4, 7, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 11 (afterEvent e)).map (e :: ·)) next258).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [2], [6], [4], [7], [5]] :: ·)) checked245)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3], [2, 6], [4, 7], [5]] :: ·)) checked256)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [2, 6], [4, 7], [5]] :: ·)) checked257)
      (rfl : ([] : List Schedule) = []))))))

def out261 : List Schedule := [] ++ (out210.map ([[0, 1, 3], [2], [4], [6], [5], [7]] :: ·) ++
  out222.map ([[0], [1], [3], [2, 4, 6], [5], [7]] :: ·) ++
  out229.map ([[0, 1], [3], [2, 4, 6], [5], [7]] :: ·) ++
  out230.map ([[0], [1, 3], [2, 4, 6], [5], [7]] :: ·) ++
  out231.map ([[0, 1, 3], [2, 4, 6], [5], [7]] :: ·) ++
  out243.map ([[0], [1], [3], [2, 4], [6], [5, 7]] :: ·) ++
  out244.map ([[0, 1, 3], [2, 4], [6], [5, 7]] :: ·) ++
  out258.map ([[0], [1], [3], [2], [4, 6], [5, 7]] :: ·) ++
  out259.map ([[0, 1, 3], [2], [4, 6], [5, 7]] :: ·) ++
  out260.map ([[0, 1, 3], [2, 4, 6], [5, 7]] :: ·) ++ [])

theorem checked261 : fastSearch 1 13 [0, 1, 3, 2, 4, 6, 5, 7] = out261 :=
  (fastSearch_step 1 12 [0, 1, 3, 2, 4, 6, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 3, 2, 4, 6, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 12 (afterEvent e)).map (e :: ·)) next261).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [2], [4], [6], [5], [7]] :: ·)) checked210)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3], [2, 4, 6], [5], [7]] :: ·)) checked222)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [3], [2, 4, 6], [5], [7]] :: ·)) checked229)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3], [2, 4, 6], [5], [7]] :: ·)) checked230)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [2, 4, 6], [5], [7]] :: ·)) checked231)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3], [2, 4], [6], [5, 7]] :: ·)) checked243)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [2, 4], [6], [5, 7]] :: ·)) checked244)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3], [2], [4, 6], [5, 7]] :: ·)) checked258)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [2], [4, 6], [5, 7]] :: ·)) checked259)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [2, 4, 6], [5, 7]] :: ·)) checked260)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out274 : List Schedule := [] ++ (out264.map ([[0, 1, 4], [6], [2], [5], [3], [7]] :: ·) ++
  out265.map ([[0], [1], [4, 6], [2, 5], [3], [7]] :: ·) ++
  out266.map ([[0, 1, 4, 6], [2, 5], [3], [7]] :: ·) ++
  out267.map ([[0], [1], [4, 6], [2], [5], [3, 7]] :: ·) ++
  out268.map ([[0, 1, 4, 6], [2], [5], [3, 7]] :: ·) ++
  out269.map ([[0], [1], [4], [6], [2, 5], [3, 7]] :: ·) ++
  out270.map ([[0, 1, 4], [6], [2, 5], [3, 7]] :: ·) ++
  out271.map ([[0, 1], [4, 6], [2, 5], [3, 7]] :: ·) ++
  out272.map ([[0], [1, 4, 6], [2, 5], [3, 7]] :: ·) ++
  out273.map ([[0, 1, 4, 6], [2, 5], [3, 7]] :: ·) ++ [])

theorem checked274 : fastSearch 1 11 [0, 1, 4, 6, 2, 5, 3, 7] = out274 :=
  (fastSearch_step 1 10 [0, 1, 4, 6, 2, 5, 3, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 4, 6, 2, 5, 3, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 10 (afterEvent e)).map (e :: ·)) next274).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [6], [2], [5], [3], [7]] :: ·)) checked264)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4, 6], [2, 5], [3], [7]] :: ·)) checked265)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4, 6], [2, 5], [3], [7]] :: ·)) checked266)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4, 6], [2], [5], [3, 7]] :: ·)) checked267)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4, 6], [2], [5], [3, 7]] :: ·)) checked268)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4], [6], [2, 5], [3, 7]] :: ·)) checked269)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [6], [2, 5], [3, 7]] :: ·)) checked270)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [4, 6], [2, 5], [3, 7]] :: ·)) checked271)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4, 6], [2, 5], [3, 7]] :: ·)) checked272)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4, 6], [2, 5], [3, 7]] :: ·)) checked273)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out287 : List Schedule := [] ++ (out276.map ([[0, 1, 4], [6], [2], [3], [7], [5]] :: ·) ++
  out277.map ([[0], [1], [4, 6], [2, 3], [7], [5]] :: ·) ++
  out278.map ([[0, 1, 4, 6], [2, 3], [7], [5]] :: ·) ++
  out279.map ([[0], [1], [4, 6], [2], [3, 7], [5]] :: ·) ++
  out280.map ([[0, 1, 4, 6], [2], [3, 7], [5]] :: ·) ++
  out281.map ([[0], [1], [4], [6], [2, 3, 7], [5]] :: ·) ++
  out282.map ([[0, 1], [4], [6], [2, 3, 7], [5]] :: ·) ++
  out283.map ([[0], [1, 4], [6], [2, 3, 7], [5]] :: ·) ++
  out284.map ([[0, 1, 4], [6], [2, 3, 7], [5]] :: ·) ++
  out285.map ([[0], [1, 4, 6], [2, 3, 7], [5]] :: ·) ++
  out286.map ([[0, 1, 4, 6], [2, 3, 7], [5]] :: ·) ++ [])

theorem checked287 : fastSearch 1 11 [0, 1, 4, 6, 2, 3, 7, 5] = out287 :=
  (fastSearch_step 1 10 [0, 1, 4, 6, 2, 3, 7, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 4, 6, 2, 3, 7, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 10 (afterEvent e)).map (e :: ·)) next287).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [6], [2], [3], [7], [5]] :: ·)) checked276)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4, 6], [2, 3], [7], [5]] :: ·)) checked277)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4, 6], [2, 3], [7], [5]] :: ·)) checked278)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4, 6], [2], [3, 7], [5]] :: ·)) checked279)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4, 6], [2], [3, 7], [5]] :: ·)) checked280)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4], [6], [2, 3, 7], [5]] :: ·)) checked281)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [4], [6], [2, 3, 7], [5]] :: ·)) checked282)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4], [6], [2, 3, 7], [5]] :: ·)) checked283)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [6], [2, 3, 7], [5]] :: ·)) checked284)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4, 6], [2, 3, 7], [5]] :: ·)) checked285)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4, 6], [2, 3, 7], [5]] :: ·)) checked286)
      (rfl : ([] : List Schedule) = []))))))))))))))

def out294 : List Schedule := [] ++ (out263.map ([[0, 1, 4], [2], [6], [3], [5], [7]] :: ·) ++
  out274.map ([[0], [1], [4], [2, 6], [3, 5], [7]] :: ·) ++
  out275.map ([[0, 1, 4], [2, 6], [3, 5], [7]] :: ·) ++
  out287.map ([[0], [1], [4], [2, 6], [3], [5, 7]] :: ·) ++
  out288.map ([[0, 1, 4], [2, 6], [3], [5, 7]] :: ·) ++
  out289.map ([[0], [1], [4], [2], [6], [3, 5, 7]] :: ·) ++
  out290.map ([[0, 1], [4], [2], [6], [3, 5, 7]] :: ·) ++
  out291.map ([[0], [1, 4], [2], [6], [3, 5, 7]] :: ·) ++
  out292.map ([[0, 1, 4], [2], [6], [3, 5, 7]] :: ·) ++
  out293.map ([[0, 1, 4], [2, 6], [3, 5, 7]] :: ·) ++ [])

theorem checked294 : fastSearch 1 12 [0, 1, 4, 2, 6, 3, 5, 7] = out294 :=
  (fastSearch_step 1 11 [0, 1, 4, 2, 6, 3, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 4, 2, 6, 3, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 11 (afterEvent e)).map (e :: ·)) next294).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [2], [6], [3], [5], [7]] :: ·)) checked263)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4], [2, 6], [3, 5], [7]] :: ·)) checked274)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [2, 6], [3, 5], [7]] :: ·)) checked275)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4], [2, 6], [3], [5, 7]] :: ·)) checked287)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [2, 6], [3], [5, 7]] :: ·)) checked288)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4], [2], [6], [3, 5, 7]] :: ·)) checked289)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [4], [2], [6], [3, 5, 7]] :: ·)) checked290)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4], [2], [6], [3, 5, 7]] :: ·)) checked291)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [2], [6], [3, 5, 7]] :: ·)) checked292)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [2, 6], [3, 5, 7]] :: ·)) checked293)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out309 : List Schedule := [] ++ (out296.map ([[0, 1, 4], [2], [3], [6], [7], [5]] :: ·) ++
  out297.map ([[0], [1], [4], [2, 3, 6], [7], [5]] :: ·) ++
  out298.map ([[0, 1], [4], [2, 3, 6], [7], [5]] :: ·) ++
  out299.map ([[0], [1, 4], [2, 3, 6], [7], [5]] :: ·) ++
  out300.map ([[0, 1, 4], [2, 3, 6], [7], [5]] :: ·) ++
  out235.map ([[0], [1], [4], [2, 3], [6, 7], [5]] :: ·) ++
  out301.map ([[0, 1, 4], [2, 3], [6, 7], [5]] :: ·) ++
  out302.map ([[0], [1], [4], [2], [3, 6, 7], [5]] :: ·) ++
  out303.map ([[0, 1], [4], [2], [3, 6, 7], [5]] :: ·) ++
  out304.map ([[0], [1, 4], [2], [3, 6, 7], [5]] :: ·) ++
  out305.map ([[0, 1, 4], [2], [3, 6, 7], [5]] :: ·) ++
  out306.map ([[0, 1], [4], [2, 3, 6, 7], [5]] :: ·) ++
  out307.map ([[0], [1, 4], [2, 3, 6, 7], [5]] :: ·) ++
  out308.map ([[0, 1, 4], [2, 3, 6, 7], [5]] :: ·) ++ [])

theorem checked309 : fastSearch 1 12 [0, 1, 4, 2, 3, 6, 7, 5] = out309 :=
  (fastSearch_step 1 11 [0, 1, 4, 2, 3, 6, 7, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 4, 2, 3, 6, 7, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 11 (afterEvent e)).map (e :: ·)) next309).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [2], [3], [6], [7], [5]] :: ·)) checked296)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4], [2, 3, 6], [7], [5]] :: ·)) checked297)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [4], [2, 3, 6], [7], [5]] :: ·)) checked298)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4], [2, 3, 6], [7], [5]] :: ·)) checked299)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [2, 3, 6], [7], [5]] :: ·)) checked300)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4], [2, 3], [6, 7], [5]] :: ·)) checked235)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [2, 3], [6, 7], [5]] :: ·)) checked301)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4], [2], [3, 6, 7], [5]] :: ·)) checked302)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [4], [2], [3, 6, 7], [5]] :: ·)) checked303)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4], [2], [3, 6, 7], [5]] :: ·)) checked304)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [2], [3, 6, 7], [5]] :: ·)) checked305)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [4], [2, 3, 6, 7], [5]] :: ·)) checked306)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4], [2, 3, 6, 7], [5]] :: ·)) checked307)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [2, 3, 6, 7], [5]] :: ·)) checked308)
      (rfl : ([] : List Schedule) = [])))))))))))))))))

def out325 : List Schedule := [] ++ (out315.map ([[0, 1, 4], [2], [6], [7], [3], [5]] :: ·) ++
  out316.map ([[0], [1], [4], [2, 6, 7], [3], [5]] :: ·) ++
  out317.map ([[0, 1], [4], [2, 6, 7], [3], [5]] :: ·) ++
  out318.map ([[0], [1, 4], [2, 6, 7], [3], [5]] :: ·) ++
  out319.map ([[0, 1, 4], [2, 6, 7], [3], [5]] :: ·) ++
  out320.map ([[0], [1], [4], [2, 6], [7], [3, 5]] :: ·) ++
  out321.map ([[0, 1, 4], [2, 6], [7], [3, 5]] :: ·) ++
  out322.map ([[0], [1], [4], [2], [6, 7], [3, 5]] :: ·) ++
  out323.map ([[0, 1, 4], [2], [6, 7], [3, 5]] :: ·) ++
  out324.map ([[0, 1, 4], [2, 6, 7], [3, 5]] :: ·) ++ [])

theorem checked325 : fastSearch 1 11 [0, 1, 4, 2, 6, 7, 3, 5] = out325 :=
  (fastSearch_step 1 10 [0, 1, 4, 2, 6, 7, 3, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 4, 2, 6, 7, 3, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 10 (afterEvent e)).map (e :: ·)) next325).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [2], [6], [7], [3], [5]] :: ·)) checked315)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4], [2, 6, 7], [3], [5]] :: ·)) checked316)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [4], [2, 6, 7], [3], [5]] :: ·)) checked317)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4], [2, 6, 7], [3], [5]] :: ·)) checked318)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [2, 6, 7], [3], [5]] :: ·)) checked319)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4], [2, 6], [7], [3, 5]] :: ·)) checked320)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [2, 6], [7], [3, 5]] :: ·)) checked321)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4], [2], [6, 7], [3, 5]] :: ·)) checked322)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [2], [6, 7], [3, 5]] :: ·)) checked323)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [2, 6, 7], [3, 5]] :: ·)) checked324)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out337 : List Schedule := [] ++ (out327.map ([[0, 1, 2], [6], [4], [7], [3], [5]] :: ·) ++
  out328.map ([[0], [1], [2, 6], [4, 7], [3], [5]] :: ·) ++
  out329.map ([[0, 1, 2, 6], [4, 7], [3], [5]] :: ·) ++
  out330.map ([[0], [1], [2, 6], [4], [7], [3, 5]] :: ·) ++
  out331.map ([[0, 1, 2, 6], [4], [7], [3, 5]] :: ·) ++
  out332.map ([[0], [1], [2], [6], [4, 7], [3, 5]] :: ·) ++
  out333.map ([[0, 1, 2], [6], [4, 7], [3, 5]] :: ·) ++
  out334.map ([[0, 1], [2, 6], [4, 7], [3, 5]] :: ·) ++
  out335.map ([[0], [1, 2, 6], [4, 7], [3, 5]] :: ·) ++
  out336.map ([[0, 1, 2, 6], [4, 7], [3, 5]] :: ·) ++ [])

theorem checked337 : fastSearch 1 11 [0, 1, 2, 6, 4, 7, 3, 5] = out337 :=
  (fastSearch_step 1 10 [0, 1, 2, 6, 4, 7, 3, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 2, 6, 4, 7, 3, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 10 (afterEvent e)).map (e :: ·)) next337).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [6], [4], [7], [3], [5]] :: ·)) checked327)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 6], [4, 7], [3], [5]] :: ·)) checked328)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 6], [4, 7], [3], [5]] :: ·)) checked329)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 6], [4], [7], [3, 5]] :: ·)) checked330)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 6], [4], [7], [3, 5]] :: ·)) checked331)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2], [6], [4, 7], [3, 5]] :: ·)) checked332)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [6], [4, 7], [3, 5]] :: ·)) checked333)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2, 6], [4, 7], [3, 5]] :: ·)) checked334)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 6], [4, 7], [3, 5]] :: ·)) checked335)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 6], [4, 7], [3, 5]] :: ·)) checked336)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out341 : List Schedule := [] ++ (out311.map ([[0, 1, 2], [4], [6], [3], [7], [5]] :: ·) ++
  out312.map ([[0], [1], [2, 4, 6], [3], [7], [5]] :: ·) ++
  out313.map ([[0, 1], [2, 4, 6], [3], [7], [5]] :: ·) ++
  out314.map ([[0, 1, 2, 4, 6], [3], [7], [5]] :: ·) ++
  out325.map ([[0], [1], [2, 4], [6], [3, 7], [5]] :: ·) ++
  out326.map ([[0, 1, 2, 4], [6], [3, 7], [5]] :: ·) ++
  out337.map ([[0], [1], [2], [4, 6], [3, 7], [5]] :: ·) ++
  out338.map ([[0, 1, 2], [4, 6], [3, 7], [5]] :: ·) ++
  out339.map ([[0], [1, 2, 4, 6], [3, 7], [5]] :: ·) ++
  out340.map ([[0, 1, 2, 4, 6], [3, 7], [5]] :: ·) ++ [])

theorem checked341 : fastSearch 1 12 [0, 1, 2, 4, 6, 3, 7, 5] = out341 :=
  (fastSearch_step 1 11 [0, 1, 2, 4, 6, 3, 7, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 2, 4, 6, 3, 7, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 11 (afterEvent e)).map (e :: ·)) next341).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [4], [6], [3], [7], [5]] :: ·)) checked311)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 4, 6], [3], [7], [5]] :: ·)) checked312)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2, 4, 6], [3], [7], [5]] :: ·)) checked313)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 4, 6], [3], [7], [5]] :: ·)) checked314)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 4], [6], [3, 7], [5]] :: ·)) checked325)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 4], [6], [3, 7], [5]] :: ·)) checked326)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2], [4, 6], [3, 7], [5]] :: ·)) checked337)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [4, 6], [3, 7], [5]] :: ·)) checked338)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 4, 6], [3, 7], [5]] :: ·)) checked339)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 4, 6], [3, 7], [5]] :: ·)) checked340)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out356 : List Schedule := [] ++ (out344.map ([[1], [4, 6], [0, 2], [7], [3], [5]] :: ·) ++
  out345.map ([[1], [4, 6], [0], [2, 7], [3], [5]] :: ·) ++
  out346.map ([[1], [4], [6], [0, 2, 7], [3], [5]] :: ·) ++
  out347.map ([[1, 4], [6], [0, 2, 7], [3], [5]] :: ·) ++
  out348.map ([[1, 4, 6], [0, 2, 7], [3], [5]] :: ·) ++
  out349.map ([[1], [4, 6], [0], [2], [7], [3, 5]] :: ·) ++
  out350.map ([[1], [4], [6], [0, 2], [7], [3, 5]] :: ·) ++
  out351.map ([[1, 4, 6], [0, 2], [7], [3, 5]] :: ·) ++
  out352.map ([[1], [4], [6], [0], [2, 7], [3, 5]] :: ·) ++
  out353.map ([[1, 4, 6], [0], [2, 7], [3, 5]] :: ·) ++
  out354.map ([[1], [4, 6], [0, 2, 7], [3, 5]] :: ·) ++
  out355.map ([[1, 4, 6], [0, 2, 7], [3, 5]] :: ·) ++ [])

theorem checked356 : fastSearch 1 10 [1, 4, 6, 0, 2, 7, 3, 5] = out356 :=
  (fastSearch_step 1 9 [1, 4, 6, 0, 2, 7, 3, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 4, 6, 0, 2, 7, 3, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 9 (afterEvent e)).map (e :: ·)) next356).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4, 6], [0, 2], [7], [3], [5]] :: ·)) checked344)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4, 6], [0], [2, 7], [3], [5]] :: ·)) checked345)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [6], [0, 2, 7], [3], [5]] :: ·)) checked346)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [6], [0, 2, 7], [3], [5]] :: ·)) checked347)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4, 6], [0, 2, 7], [3], [5]] :: ·)) checked348)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4, 6], [0], [2], [7], [3, 5]] :: ·)) checked349)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [6], [0, 2], [7], [3, 5]] :: ·)) checked350)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4, 6], [0, 2], [7], [3, 5]] :: ·)) checked351)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [6], [0], [2, 7], [3, 5]] :: ·)) checked352)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4, 6], [0], [2, 7], [3, 5]] :: ·)) checked353)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4, 6], [0, 2, 7], [3, 5]] :: ·)) checked354)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4, 6], [0, 2, 7], [3, 5]] :: ·)) checked355)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out358 : List Schedule := [] ++ (out343.map ([[1], [4], [0, 6], [2, 3], [7], [5]] :: ·) ++
  out356.map ([[1], [4], [0, 6], [2], [3, 7], [5]] :: ·) ++
  out357.map ([[1], [4], [0], [6], [2, 3, 7], [5]] :: ·) ++
  out284.map ([[1, 4], [0], [6], [2, 3, 7], [5]] :: ·) ++ [])

theorem checked358 : fastSearch 1 11 [1, 4, 0, 6, 2, 3, 7, 5] = out358 :=
  (fastSearch_step 1 10 [1, 4, 0, 6, 2, 3, 7, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 4, 0, 6, 2, 3, 7, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 10 (afterEvent e)).map (e :: ·)) next358).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0, 6], [2, 3], [7], [5]] :: ·)) checked343)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0, 6], [2], [3, 7], [5]] :: ·)) checked356)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0], [6], [2, 3, 7], [5]] :: ·)) checked357)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0], [6], [2, 3, 7], [5]] :: ·)) checked284)
      (rfl : ([] : List Schedule) = [])))))))

def out369 : List Schedule := [] ++ (out359.map ([[1], [4], [0, 2, 6], [7], [3], [5]] :: ·) ++
  out360.map ([[1, 4], [0, 2, 6], [7], [3], [5]] :: ·) ++
  out361.map ([[1], [4], [0, 2], [6, 7], [3], [5]] :: ·) ++
  out362.map ([[1], [4], [0], [2, 6, 7], [3], [5]] :: ·) ++
  out319.map ([[1, 4], [0], [2, 6, 7], [3], [5]] :: ·) ++
  out363.map ([[1, 4], [0, 2, 6, 7], [3], [5]] :: ·) ++
  out364.map ([[1], [4], [0, 2], [6], [7], [3, 5]] :: ·) ++
  out365.map ([[1], [4], [0], [2, 6], [7], [3, 5]] :: ·) ++
  out366.map ([[1], [4], [0], [2], [6, 7], [3, 5]] :: ·) ++
  out367.map ([[1, 4], [0, 2], [6, 7], [3, 5]] :: ·) ++
  out368.map ([[1, 4], [0, 2, 6, 7], [3, 5]] :: ·) ++ [])

theorem checked369 : fastSearch 1 11 [1, 4, 0, 2, 6, 7, 3, 5] = out369 :=
  (fastSearch_step 1 10 [1, 4, 0, 2, 6, 7, 3, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 4, 0, 2, 6, 7, 3, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 10 (afterEvent e)).map (e :: ·)) next369).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0, 2, 6], [7], [3], [5]] :: ·)) checked359)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0, 2, 6], [7], [3], [5]] :: ·)) checked360)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0, 2], [6, 7], [3], [5]] :: ·)) checked361)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0], [2, 6, 7], [3], [5]] :: ·)) checked362)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0], [2, 6, 7], [3], [5]] :: ·)) checked319)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0, 2, 6, 7], [3], [5]] :: ·)) checked363)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0, 2], [6], [7], [3, 5]] :: ·)) checked364)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0], [2, 6], [7], [3, 5]] :: ·)) checked365)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0], [2], [6, 7], [3, 5]] :: ·)) checked366)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0, 2], [6, 7], [3, 5]] :: ·)) checked367)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0, 2, 6, 7], [3, 5]] :: ·)) checked368)
      (rfl : ([] : List Schedule) = []))))))))))))))

def out380 : List Schedule := [] ++ (out371.map ([[1], [4], [0, 6, 7], [2], [3], [5]] :: ·) ++
  out372.map ([[1, 4], [0, 6, 7], [2], [3], [5]] :: ·) ++
  out373.map ([[1], [4], [0, 6], [7], [2, 3], [5]] :: ·) ++
  out374.map ([[1], [4], [0], [6, 7], [2, 3], [5]] :: ·) ++
  out352.map ([[1], [4], [0, 6], [7], [2], [3, 5]] :: ·) ++
  out375.map ([[1], [4], [0], [6, 7], [2], [3, 5]] :: ·) ++
  out376.map ([[1], [4], [0], [6], [7], [2, 3, 5]] :: ·) ++
  out377.map ([[1, 4], [0], [6], [7], [2, 3, 5]] :: ·) ++
  out378.map ([[1], [4], [0, 6, 7], [2, 3, 5]] :: ·) ++
  out379.map ([[1, 4], [0, 6, 7], [2, 3, 5]] :: ·) ++ [])

theorem checked380 : fastSearch 1 10 [1, 4, 0, 6, 7, 2, 3, 5] = out380 :=
  (fastSearch_step 1 9 [1, 4, 0, 6, 7, 2, 3, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 4, 0, 6, 7, 2, 3, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 9 (afterEvent e)).map (e :: ·)) next380).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0, 6, 7], [2], [3], [5]] :: ·)) checked371)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0, 6, 7], [2], [3], [5]] :: ·)) checked372)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0, 6], [7], [2, 3], [5]] :: ·)) checked373)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0], [6, 7], [2, 3], [5]] :: ·)) checked374)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0, 6], [7], [2], [3, 5]] :: ·)) checked352)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0], [6, 7], [2], [3, 5]] :: ·)) checked375)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0], [6], [7], [2, 3, 5]] :: ·)) checked376)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0], [6], [7], [2, 3, 5]] :: ·)) checked377)
      (congrArg₂ List.append (congrArg (List.map ([[1], [4], [0, 6, 7], [2, 3, 5]] :: ·)) checked378)
      (congrArg₂ List.append (congrArg (List.map ([[1, 4], [0, 6, 7], [2, 3, 5]] :: ·)) checked379)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out385 : List Schedule := [] ++ (out370.map ([[1], [0, 4, 6], [2], [7], [3], [5]] :: ·) ++
  out380.map ([[1], [0, 4], [6], [2, 7], [3], [5]] :: ·) ++
  out381.map ([[1], [0], [4, 6], [2, 7], [3], [5]] :: ·) ++
  out365.map ([[1], [0, 4], [6], [2], [7], [3, 5]] :: ·) ++
  out382.map ([[1], [0], [4, 6], [2], [7], [3, 5]] :: ·) ++
  out383.map ([[1], [0], [4], [6], [2, 7], [3, 5]] :: ·) ++
  out384.map ([[1], [0, 4, 6], [2, 7], [3, 5]] :: ·) ++ [])

theorem checked385 : fastSearch 1 11 [1, 0, 4, 6, 2, 7, 3, 5] = out385 :=
  (fastSearch_step 1 10 [1, 0, 4, 6, 2, 7, 3, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 4, 6, 2, 7, 3, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 10 (afterEvent e)).map (e :: ·)) next385).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 4, 6], [2], [7], [3], [5]] :: ·)) checked370)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 4], [6], [2, 7], [3], [5]] :: ·)) checked380)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [4, 6], [2, 7], [3], [5]] :: ·)) checked381)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 4], [6], [2], [7], [3, 5]] :: ·)) checked365)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [4, 6], [2], [7], [3, 5]] :: ·)) checked382)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [4], [6], [2, 7], [3, 5]] :: ·)) checked383)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 4, 6], [2, 7], [3, 5]] :: ·)) checked384)
      (rfl : ([] : List Schedule) = []))))))))))

def out386 : List Schedule := [] ++ (out358.map ([[1], [0, 4], [2, 6], [3], [7], [5]] :: ·) ++
  out369.map ([[1], [0, 4], [2], [6], [3, 7], [5]] :: ·) ++
  out385.map ([[1], [0], [4], [2, 6], [3, 7], [5]] :: ·) ++ [])

theorem checked386 : fastSearch 1 12 [1, 0, 4, 2, 6, 3, 7, 5] = out386 :=
  (fastSearch_step 1 11 [1, 0, 4, 2, 6, 3, 7, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 4, 2, 6, 3, 7, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 11 (afterEvent e)).map (e :: ·)) next386).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 4], [2, 6], [3], [7], [5]] :: ·)) checked358)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 4], [2], [6], [3, 7], [5]] :: ·)) checked369)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [4], [2, 6], [3, 7], [5]] :: ·)) checked385)
      (rfl : ([] : List Schedule) = []))))))

def out389 : List Schedule := [] ++ (out4.map ([[0, 1, 2], [4], [3], [6], [5], [7]] :: ·) ++
  out294.map ([[0], [1], [2, 4], [3, 6], [5], [7]] :: ·) ++
  out295.map ([[0, 1, 2, 4], [3, 6], [5], [7]] :: ·) ++
  out309.map ([[0], [1], [2, 4], [3], [6], [5, 7]] :: ·) ++
  out310.map ([[0, 1, 2, 4], [3], [6], [5, 7]] :: ·) ++
  out341.map ([[0], [1], [2], [4], [3, 6], [5, 7]] :: ·) ++
  out342.map ([[0, 1, 2], [4], [3, 6], [5, 7]] :: ·) ++
  out386.map ([[0, 1], [2, 4], [3, 6], [5, 7]] :: ·) ++
  out387.map ([[0], [1, 2, 4], [3, 6], [5, 7]] :: ·) ++
  out388.map ([[0, 1, 2, 4], [3, 6], [5, 7]] :: ·) ++ [])

theorem checked389 : fastSearch 1 13 [0, 1, 2, 4, 3, 6, 5, 7] = out389 :=
  (fastSearch_step 1 12 [0, 1, 2, 4, 3, 6, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 2, 4, 3, 6, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 12 (afterEvent e)).map (e :: ·)) next389).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [4], [3], [6], [5], [7]] :: ·)) checked4)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 4], [3, 6], [5], [7]] :: ·)) checked294)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 4], [3, 6], [5], [7]] :: ·)) checked295)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 4], [3], [6], [5, 7]] :: ·)) checked309)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 4], [3], [6], [5, 7]] :: ·)) checked310)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2], [4], [3, 6], [5, 7]] :: ·)) checked341)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [4], [3, 6], [5, 7]] :: ·)) checked342)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2, 4], [3, 6], [5, 7]] :: ·)) checked386)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 4], [3, 6], [5, 7]] :: ·)) checked387)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 4], [3, 6], [5, 7]] :: ·)) checked388)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out397 : List Schedule := [] ++ (out394.map ([[1], [0, 6], [3], [2, 5], [4], [7]] :: ·) ++
  out395.map ([[1], [0, 6], [3], [2], [5], [4, 7]] :: ·) ++
  out396.map ([[1], [0], [6], [3], [2, 5], [4, 7]] :: ·) ++ [])

theorem checked397 : fastSearch 1 12 [1, 0, 6, 3, 2, 5, 4, 7] = out397 :=
  (fastSearch_step 1 11 [1, 0, 6, 3, 2, 5, 4, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 6, 3, 2, 5, 4, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 11 (afterEvent e)).map (e :: ·)) next397).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 6], [3], [2, 5], [4], [7]] :: ·)) checked394)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 6], [3], [2], [5], [4, 7]] :: ·)) checked395)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [6], [3], [2, 5], [4, 7]] :: ·)) checked396)
      (rfl : ([] : List Schedule) = []))))))

def out412 : List Schedule := [] ++ (out401.map ([[0, 1, 2], [6], [3], [5], [7], [4]] :: ·) ++
  out402.map ([[0], [1], [2, 6], [3, 5], [7], [4]] :: ·) ++
  out403.map ([[0, 1, 2, 6], [3, 5], [7], [4]] :: ·) ++
  out404.map ([[0], [1], [2, 6], [3], [5, 7], [4]] :: ·) ++
  out405.map ([[0, 1, 2, 6], [3], [5, 7], [4]] :: ·) ++
  out406.map ([[0], [1], [2], [6], [3, 5, 7], [4]] :: ·) ++
  out407.map ([[0, 1], [2], [6], [3, 5, 7], [4]] :: ·) ++
  out408.map ([[0], [1, 2], [6], [3, 5, 7], [4]] :: ·) ++
  out409.map ([[0, 1, 2], [6], [3, 5, 7], [4]] :: ·) ++
  out410.map ([[0], [1, 2, 6], [3, 5, 7], [4]] :: ·) ++
  out411.map ([[0, 1, 2, 6], [3, 5, 7], [4]] :: ·) ++ [])

theorem checked412 : fastSearch 1 12 [0, 1, 2, 6, 3, 5, 7, 4] = out412 :=
  (fastSearch_step 1 11 [0, 1, 2, 6, 3, 5, 7, 4]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 2, 6, 3, 5, 7, 4] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 11 (afterEvent e)).map (e :: ·)) next412).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [6], [3], [5], [7], [4]] :: ·)) checked401)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 6], [3, 5], [7], [4]] :: ·)) checked402)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 6], [3, 5], [7], [4]] :: ·)) checked403)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 6], [3], [5, 7], [4]] :: ·)) checked404)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 6], [3], [5, 7], [4]] :: ·)) checked405)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2], [6], [3, 5, 7], [4]] :: ·)) checked406)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2], [6], [3, 5, 7], [4]] :: ·)) checked407)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2], [6], [3, 5, 7], [4]] :: ·)) checked408)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [6], [3, 5, 7], [4]] :: ·)) checked409)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 6], [3, 5, 7], [4]] :: ·)) checked410)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 6], [3, 5, 7], [4]] :: ·)) checked411)
      (rfl : ([] : List Schedule) = []))))))))))))))

def out416 : List Schedule := [] ++ (out5.map ([[0, 1, 2], [3], [6], [5], [4], [7]] :: ·) ++
  out393.map ([[0], [1], [2, 3, 6], [5], [4], [7]] :: ·) ++
  out397.map ([[0, 1], [2, 3, 6], [5], [4], [7]] :: ·) ++
  out398.map ([[0, 1, 2, 3, 6], [5], [4], [7]] :: ·) ++
  out399.map ([[0], [1], [2, 3], [6], [5], [4, 7]] :: ·) ++
  out400.map ([[0, 1, 2, 3], [6], [5], [4, 7]] :: ·) ++
  out412.map ([[0], [1], [2], [3, 6], [5], [4, 7]] :: ·) ++
  out413.map ([[0, 1, 2], [3, 6], [5], [4, 7]] :: ·) ++
  out414.map ([[0], [1, 2, 3, 6], [5], [4, 7]] :: ·) ++
  out415.map ([[0, 1, 2, 3, 6], [5], [4, 7]] :: ·) ++ [])

theorem checked416 : fastSearch 1 13 [0, 1, 2, 3, 6, 5, 4, 7] = out416 :=
  (fastSearch_step 1 12 [0, 1, 2, 3, 6, 5, 4, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 2, 3, 6, 5, 4, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 12 (afterEvent e)).map (e :: ·)) next416).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [3], [6], [5], [4], [7]] :: ·)) checked5)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 3, 6], [5], [4], [7]] :: ·)) checked393)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2, 3, 6], [5], [4], [7]] :: ·)) checked397)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3, 6], [5], [4], [7]] :: ·)) checked398)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 3], [6], [5], [4, 7]] :: ·)) checked399)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3], [6], [5], [4, 7]] :: ·)) checked400)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2], [3, 6], [5], [4, 7]] :: ·)) checked412)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [3, 6], [5], [4, 7]] :: ·)) checked413)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 3, 6], [5], [4, 7]] :: ·)) checked414)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3, 6], [5], [4, 7]] :: ·)) checked415)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out430 : List Schedule := [] ++ (out418.map ([[1], [2, 6], [0, 5], [3], [4], [7]] :: ·) ++
  out419.map ([[1], [2, 6], [0], [5], [3, 4], [7]] :: ·) ++
  out420.map ([[1], [2], [6], [0, 5], [3, 4], [7]] :: ·) ++
  out421.map ([[1, 2, 6], [0, 5], [3, 4], [7]] :: ·) ++
  out422.map ([[1], [2, 6], [0], [5], [3], [4, 7]] :: ·) ++
  out423.map ([[1], [2], [6], [0, 5], [3], [4, 7]] :: ·) ++
  out424.map ([[1, 2, 6], [0, 5], [3], [4, 7]] :: ·) ++
  out425.map ([[1], [2], [6], [0], [5], [3, 4, 7]] :: ·) ++
  out426.map ([[1, 2], [6], [0], [5], [3, 4, 7]] :: ·) ++
  out427.map ([[1, 2, 6], [0], [5], [3, 4, 7]] :: ·) ++
  out428.map ([[1], [2, 6], [0, 5], [3, 4, 7]] :: ·) ++
  out429.map ([[1, 2, 6], [0, 5], [3, 4, 7]] :: ·) ++ [])

theorem checked430 : fastSearch 1 11 [1, 2, 6, 0, 5, 3, 4, 7] = out430 :=
  (fastSearch_step 1 10 [1, 2, 6, 0, 5, 3, 4, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 2, 6, 0, 5, 3, 4, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 10 (afterEvent e)).map (e :: ·)) next430).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2, 6], [0, 5], [3], [4], [7]] :: ·)) checked418)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2, 6], [0], [5], [3, 4], [7]] :: ·)) checked419)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [6], [0, 5], [3, 4], [7]] :: ·)) checked420)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2, 6], [0, 5], [3, 4], [7]] :: ·)) checked421)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2, 6], [0], [5], [3], [4, 7]] :: ·)) checked422)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [6], [0, 5], [3], [4, 7]] :: ·)) checked423)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2, 6], [0, 5], [3], [4, 7]] :: ·)) checked424)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [6], [0], [5], [3, 4, 7]] :: ·)) checked425)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [6], [0], [5], [3, 4, 7]] :: ·)) checked426)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2, 6], [0], [5], [3, 4, 7]] :: ·)) checked427)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2, 6], [0, 5], [3, 4, 7]] :: ·)) checked428)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2, 6], [0, 5], [3, 4, 7]] :: ·)) checked429)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out434 : List Schedule := [] ++ (out430.map ([[1], [2], [0, 6], [3, 5], [4], [7]] :: ·) ++
  out431.map ([[1], [2], [0, 6], [3], [5], [4, 7]] :: ·) ++
  out432.map ([[1], [2], [0], [6], [3, 5], [4, 7]] :: ·) ++
  out433.map ([[1, 2], [0, 6], [3, 5], [4, 7]] :: ·) ++ [])

theorem checked434 : fastSearch 1 12 [1, 2, 0, 6, 3, 5, 4, 7] = out434 :=
  (fastSearch_step 1 11 [1, 2, 0, 6, 3, 5, 4, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 2, 0, 6, 3, 5, 4, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 11 (afterEvent e)).map (e :: ·)) next434).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [0, 6], [3, 5], [4], [7]] :: ·)) checked430)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [0, 6], [3], [5], [4, 7]] :: ·)) checked431)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [0], [6], [3, 5], [4, 7]] :: ·)) checked432)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [0, 6], [3, 5], [4, 7]] :: ·)) checked433)
      (rfl : ([] : List Schedule) = [])))))))

def out439 : List Schedule := [] ++ (out435.map ([[1], [2], [0, 3, 6], [5], [7], [4]] :: ·) ++
  out436.map ([[1, 2], [0, 3, 6], [5], [7], [4]] :: ·) ++
  out437.map ([[1], [2], [0, 3], [6], [5, 7], [4]] :: ·) ++
  out438.map ([[1], [2], [0], [3, 6], [5, 7], [4]] :: ·) ++ [])

theorem checked439 : fastSearch 1 12 [1, 2, 0, 3, 6, 5, 7, 4] = out439 :=
  (fastSearch_step 1 11 [1, 2, 0, 3, 6, 5, 7, 4]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 2, 0, 3, 6, 5, 7, 4] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 11 (afterEvent e)).map (e :: ·)) next439).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [0, 3, 6], [5], [7], [4]] :: ·)) checked435)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [0, 3, 6], [5], [7], [4]] :: ·)) checked436)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [0, 3], [6], [5, 7], [4]] :: ·)) checked437)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [0], [3, 6], [5, 7], [4]] :: ·)) checked438)
      (rfl : ([] : List Schedule) = [])))))))

def out443 : List Schedule := [] ++ (out440.map ([[1], [0, 3], [2, 6], [5], [7], [4]] :: ·) ++
  out441.map ([[1], [0, 3], [2], [6], [5, 7], [4]] :: ·) ++
  out442.map ([[1], [0], [3], [2, 6], [5, 7], [4]] :: ·) ++ [])

theorem checked443 : fastSearch 1 12 [1, 0, 3, 2, 6, 5, 7, 4] = out443 :=
  (fastSearch_step 1 11 [1, 0, 3, 2, 6, 5, 7, 4]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 3, 2, 6, 5, 7, 4] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 11 (afterEvent e)).map (e :: ·)) next443).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3], [2, 6], [5], [7], [4]] :: ·)) checked440)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3], [2], [6], [5, 7], [4]] :: ·)) checked441)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [3], [2, 6], [5, 7], [4]] :: ·)) checked442)
      (rfl : ([] : List Schedule) = []))))))

def out448 : List Schedule := [] ++ (out445.map ([[1], [0, 6], [2, 5], [3], [7], [4]] :: ·) ++
  out446.map ([[1], [0, 6], [2], [5], [3, 7], [4]] :: ·) ++
  out447.map ([[1], [0], [6], [2, 5], [3, 7], [4]] :: ·) ++ [])

theorem checked448 : fastSearch 1 11 [1, 0, 6, 2, 5, 3, 7, 4] = out448 :=
  (fastSearch_step 1 10 [1, 0, 6, 2, 5, 3, 7, 4]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 6, 2, 5, 3, 7, 4] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 10 (afterEvent e)).map (e :: ·)) next448).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 6], [2, 5], [3], [7], [4]] :: ·)) checked445)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 6], [2], [5], [3, 7], [4]] :: ·)) checked446)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [6], [2, 5], [3, 7], [4]] :: ·)) checked447)
      (rfl : ([] : List Schedule) = []))))))

def out451 : List Schedule := [] ++ (out444.map ([[1], [0, 2, 6], [3], [5], [7], [4]] :: ·) ++
  out432.map ([[1], [0, 2], [6], [3, 5], [7], [4]] :: ·) ++
  out448.map ([[1], [0], [2, 6], [3, 5], [7], [4]] :: ·) ++
  out438.map ([[1], [0, 2], [6], [3], [5, 7], [4]] :: ·) ++
  out449.map ([[1], [0], [2, 6], [3], [5, 7], [4]] :: ·) ++
  out407.map ([[1], [0], [2], [6], [3, 5, 7], [4]] :: ·) ++
  out450.map ([[1], [0, 2, 6], [3, 5, 7], [4]] :: ·) ++ [])

theorem checked451 : fastSearch 1 12 [1, 0, 2, 6, 3, 5, 7, 4] = out451 :=
  (fastSearch_step 1 11 [1, 0, 2, 6, 3, 5, 7, 4]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 2, 6, 3, 5, 7, 4] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 11 (afterEvent e)).map (e :: ·)) next451).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2, 6], [3], [5], [7], [4]] :: ·)) checked444)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2], [6], [3, 5], [7], [4]] :: ·)) checked432)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [2, 6], [3, 5], [7], [4]] :: ·)) checked448)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2], [6], [3], [5, 7], [4]] :: ·)) checked438)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [2, 6], [3], [5, 7], [4]] :: ·)) checked449)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [2], [6], [3, 5, 7], [4]] :: ·)) checked407)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2, 6], [3, 5, 7], [4]] :: ·)) checked450)
      (rfl : ([] : List Schedule) = []))))))))))

def out452 : List Schedule := [] ++ (out417.map ([[1], [0, 2, 3], [6], [5], [4], [7]] :: ·) ++
  out434.map ([[1], [0, 2], [3, 6], [5], [4], [7]] :: ·) ++
  out397.map ([[1], [0], [2, 3, 6], [5], [4], [7]] :: ·) ++
  out439.map ([[1], [0, 2], [3], [6], [5], [4, 7]] :: ·) ++
  out443.map ([[1], [0], [2, 3], [6], [5], [4, 7]] :: ·) ++
  out451.map ([[1], [0], [2], [3, 6], [5], [4, 7]] :: ·) ++ [])

theorem checked452 : fastSearch 1 13 [1, 0, 2, 3, 6, 5, 4, 7] = out452 :=
  (fastSearch_step 1 12 [1, 0, 2, 3, 6, 5, 4, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 2, 3, 6, 5, 4, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 12 (afterEvent e)).map (e :: ·)) next452).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2, 3], [6], [5], [4], [7]] :: ·)) checked417)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2], [3, 6], [5], [4], [7]] :: ·)) checked434)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [2, 3, 6], [5], [4], [7]] :: ·)) checked397)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2], [3], [6], [5], [4, 7]] :: ·)) checked439)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [2, 3], [6], [5], [4, 7]] :: ·)) checked443)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [2], [3, 6], [5], [4, 7]] :: ·)) checked451)
      (rfl : ([] : List Schedule) = [])))))))))

def out471 : List Schedule := [] ++ (out467.map ([[1], [3], [0, 5], [4, 7], [2], [6]] :: ·) ++
  out468.map ([[1], [3], [0, 5], [4], [7], [2, 6]] :: ·) ++
  out469.map ([[1], [3], [0], [5], [4, 7], [2, 6]] :: ·) ++
  out470.map ([[1, 3], [0, 5], [4, 7], [2, 6]] :: ·) ++ [])

theorem checked471 : fastSearch 1 11 [1, 3, 0, 5, 4, 7, 2, 6] = out471 :=
  (fastSearch_step 1 10 [1, 3, 0, 5, 4, 7, 2, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 3, 0, 5, 4, 7, 2, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 10 (afterEvent e)).map (e :: ·)) next471).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0, 5], [4, 7], [2], [6]] :: ·)) checked467)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0, 5], [4], [7], [2, 6]] :: ·)) checked468)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0], [5], [4, 7], [2, 6]] :: ·)) checked469)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0, 5], [4, 7], [2, 6]] :: ·)) checked470)
      (rfl : ([] : List Schedule) = [])))))))

def out473 : List Schedule := [] ++ (out466.map ([[1], [0, 3, 5], [4], [2], [7], [6]] :: ·) ++
  out471.map ([[1], [0, 3], [5], [4], [2, 7], [6]] :: ·) ++
  out472.map ([[1], [0], [3, 5], [4], [2, 7], [6]] :: ·) ++ [])

theorem checked473 : fastSearch 1 12 [1, 0, 3, 5, 4, 2, 7, 6] = out473 :=
  (fastSearch_step 1 11 [1, 0, 3, 5, 4, 2, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 3, 5, 4, 2, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 11 (afterEvent e)).map (e :: ·)) next473).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3, 5], [4], [2], [7], [6]] :: ·)) checked466)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3], [5], [4], [2, 7], [6]] :: ·)) checked471)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [3, 5], [4], [2, 7], [6]] :: ·)) checked472)
      (rfl : ([] : List Schedule) = []))))))

def out487 : List Schedule := [] ++ (out477.map ([[0, 1, 4], [3], [7], [2], [5], [6]] :: ·) ++
  out478.map ([[0], [1], [4], [3, 7], [2, 5], [6]] :: ·) ++
  out479.map ([[0, 1, 4], [3, 7], [2, 5], [6]] :: ·) ++
  out480.map ([[0], [1], [4], [3, 7], [2], [5, 6]] :: ·) ++
  out481.map ([[0, 1, 4], [3, 7], [2], [5, 6]] :: ·) ++
  out482.map ([[0], [1], [4], [3], [7], [2, 5, 6]] :: ·) ++
  out483.map ([[0, 1], [4], [3], [7], [2, 5, 6]] :: ·) ++
  out484.map ([[0], [1, 4], [3], [7], [2, 5, 6]] :: ·) ++
  out485.map ([[0, 1, 4], [3], [7], [2, 5, 6]] :: ·) ++
  out486.map ([[0, 1, 4], [3, 7], [2, 5, 6]] :: ·) ++ [])

theorem checked487 : fastSearch 1 11 [0, 1, 4, 3, 7, 2, 5, 6] = out487 :=
  (fastSearch_step 1 10 [0, 1, 4, 3, 7, 2, 5, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 4, 3, 7, 2, 5, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 10 (afterEvent e)).map (e :: ·)) next487).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [3], [7], [2], [5], [6]] :: ·)) checked477)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4], [3, 7], [2, 5], [6]] :: ·)) checked478)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [3, 7], [2, 5], [6]] :: ·)) checked479)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4], [3, 7], [2], [5, 6]] :: ·)) checked480)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [3, 7], [2], [5, 6]] :: ·)) checked481)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4], [3], [7], [2, 5, 6]] :: ·)) checked482)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [4], [3], [7], [2, 5, 6]] :: ·)) checked483)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4], [3], [7], [2, 5, 6]] :: ·)) checked484)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [3], [7], [2, 5, 6]] :: ·)) checked485)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [3, 7], [2, 5, 6]] :: ·)) checked486)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out494 : List Schedule := [] ++ (out476.map ([[0, 1, 3], [4], [2], [7], [5], [6]] :: ·) ++
  out487.map ([[0], [1], [3, 4], [2, 7], [5], [6]] :: ·) ++
  out488.map ([[0, 1, 3, 4], [2, 7], [5], [6]] :: ·) ++
  out235.map ([[0], [1], [3, 4], [2], [7], [5, 6]] :: ·) ++
  out236.map ([[0, 1, 3, 4], [2], [7], [5, 6]] :: ·) ++
  out489.map ([[0], [1], [3], [4], [2, 7], [5, 6]] :: ·) ++
  out490.map ([[0, 1, 3], [4], [2, 7], [5, 6]] :: ·) ++
  out491.map ([[0, 1], [3, 4], [2, 7], [5, 6]] :: ·) ++
  out492.map ([[0], [1, 3, 4], [2, 7], [5, 6]] :: ·) ++
  out493.map ([[0, 1, 3, 4], [2, 7], [5, 6]] :: ·) ++ [])

theorem checked494 : fastSearch 1 12 [0, 1, 3, 4, 2, 7, 5, 6] = out494 :=
  (fastSearch_step 1 11 [0, 1, 3, 4, 2, 7, 5, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 3, 4, 2, 7, 5, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 11 (afterEvent e)).map (e :: ·)) next494).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [4], [2], [7], [5], [6]] :: ·)) checked476)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3, 4], [2, 7], [5], [6]] :: ·)) checked487)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3, 4], [2, 7], [5], [6]] :: ·)) checked488)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3, 4], [2], [7], [5, 6]] :: ·)) checked235)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3, 4], [2], [7], [5, 6]] :: ·)) checked236)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3], [4], [2, 7], [5, 6]] :: ·)) checked489)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [4], [2, 7], [5, 6]] :: ·)) checked490)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [3, 4], [2, 7], [5, 6]] :: ·)) checked491)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3, 4], [2, 7], [5, 6]] :: ·)) checked492)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3, 4], [2, 7], [5, 6]] :: ·)) checked493)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out501 : List Schedule := [] ++ (out497.map ([[1], [3], [0, 7], [2, 5], [4], [6]] :: ·) ++
  out498.map ([[1], [3], [0, 7], [2], [5], [4, 6]] :: ·) ++
  out499.map ([[1], [3], [0], [7], [2, 5], [4, 6]] :: ·) ++
  out500.map ([[1, 3], [0, 7], [2, 5], [4, 6]] :: ·) ++ [])

theorem checked501 : fastSearch 1 11 [1, 3, 0, 7, 2, 5, 4, 6] = out501 :=
  (fastSearch_step 1 10 [1, 3, 0, 7, 2, 5, 4, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 3, 0, 7, 2, 5, 4, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 10 (afterEvent e)).map (e :: ·)) next501).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0, 7], [2, 5], [4], [6]] :: ·)) checked497)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0, 7], [2], [5], [4, 6]] :: ·)) checked498)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0], [7], [2, 5], [4, 6]] :: ·)) checked499)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0, 7], [2, 5], [4, 6]] :: ·)) checked500)
      (rfl : ([] : List Schedule) = [])))))))

def out503 : List Schedule := [] ++ (out501.map ([[1], [0, 3], [2, 7], [5], [4], [6]] :: ·) ++
  out125.map ([[1], [0, 3], [2], [7], [5], [4, 6]] :: ·) ++
  out502.map ([[1], [0], [3], [2, 7], [5], [4, 6]] :: ·) ++ [])

theorem checked503 : fastSearch 1 12 [1, 0, 3, 2, 7, 5, 4, 6] = out503 :=
  (fastSearch_step 1 11 [1, 0, 3, 2, 7, 5, 4, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 3, 2, 7, 5, 4, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 11 (afterEvent e)).map (e :: ·)) next503).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3], [2, 7], [5], [4], [6]] :: ·)) checked501)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3], [2], [7], [5], [4, 6]] :: ·)) checked125)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [3], [2, 7], [5], [4, 6]] :: ·)) checked502)
      (rfl : ([] : List Schedule) = []))))))

def out509 : List Schedule := [] ++ (out464.map ([[0, 1, 3], [2], [4], [5], [7], [6]] :: ·) ++
  out465.map ([[0], [1], [3], [2, 4, 5], [7], [6]] :: ·) ++
  out473.map ([[0, 1], [3], [2, 4, 5], [7], [6]] :: ·) ++
  out474.map ([[0], [1, 3], [2, 4, 5], [7], [6]] :: ·) ++
  out475.map ([[0, 1, 3], [2, 4, 5], [7], [6]] :: ·) ++
  out494.map ([[0], [1], [3], [2, 4], [5, 7], [6]] :: ·) ++
  out495.map ([[0, 1, 3], [2, 4], [5, 7], [6]] :: ·) ++
  out496.map ([[0], [1], [3], [2], [4, 5, 7], [6]] :: ·) ++
  out503.map ([[0, 1], [3], [2], [4, 5, 7], [6]] :: ·) ++
  out504.map ([[0], [1, 3], [2], [4, 5, 7], [6]] :: ·) ++
  out505.map ([[0, 1, 3], [2], [4, 5, 7], [6]] :: ·) ++
  out506.map ([[0, 1], [3], [2, 4, 5, 7], [6]] :: ·) ++
  out507.map ([[0], [1, 3], [2, 4, 5, 7], [6]] :: ·) ++
  out508.map ([[0, 1, 3], [2, 4, 5, 7], [6]] :: ·) ++ [])

theorem checked509 : fastSearch 1 13 [0, 1, 3, 2, 4, 5, 7, 6] = out509 :=
  (fastSearch_step 1 12 [0, 1, 3, 2, 4, 5, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 3, 2, 4, 5, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 12 (afterEvent e)).map (e :: ·)) next509).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [2], [4], [5], [7], [6]] :: ·)) checked464)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3], [2, 4, 5], [7], [6]] :: ·)) checked465)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [3], [2, 4, 5], [7], [6]] :: ·)) checked473)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3], [2, 4, 5], [7], [6]] :: ·)) checked474)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [2, 4, 5], [7], [6]] :: ·)) checked475)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3], [2, 4], [5, 7], [6]] :: ·)) checked494)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [2, 4], [5, 7], [6]] :: ·)) checked495)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3], [2], [4, 5, 7], [6]] :: ·)) checked496)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [3], [2], [4, 5, 7], [6]] :: ·)) checked503)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3], [2], [4, 5, 7], [6]] :: ·)) checked504)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [2], [4, 5, 7], [6]] :: ·)) checked505)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [3], [2, 4, 5, 7], [6]] :: ·)) checked506)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3], [2, 4, 5, 7], [6]] :: ·)) checked507)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [2, 4, 5, 7], [6]] :: ·)) checked508)
      (rfl : ([] : List Schedule) = [])))))))))))))))))

def out521 : List Schedule := [] ++ (out512.map ([[0, 1, 4], [5], [2], [7], [3], [6]] :: ·) ++
  out513.map ([[0], [1], [4, 5], [2, 7], [3], [6]] :: ·) ++
  out514.map ([[0, 1, 4, 5], [2, 7], [3], [6]] :: ·) ++
  out515.map ([[0], [1], [4, 5], [2], [7], [3, 6]] :: ·) ++
  out516.map ([[0, 1, 4, 5], [2], [7], [3, 6]] :: ·) ++
  out517.map ([[0], [1], [4], [5], [2, 7], [3, 6]] :: ·) ++
  out518.map ([[0, 1, 4], [5], [2, 7], [3, 6]] :: ·) ++
  out200.map ([[0, 1], [4, 5], [2, 7], [3, 6]] :: ·) ++
  out519.map ([[0], [1, 4, 5], [2, 7], [3, 6]] :: ·) ++
  out520.map ([[0, 1, 4, 5], [2, 7], [3, 6]] :: ·) ++ [])

theorem checked521 : fastSearch 1 11 [0, 1, 4, 5, 2, 7, 3, 6] = out521 :=
  (fastSearch_step 1 10 [0, 1, 4, 5, 2, 7, 3, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 4, 5, 2, 7, 3, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 10 (afterEvent e)).map (e :: ·)) next521).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [5], [2], [7], [3], [6]] :: ·)) checked512)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4, 5], [2, 7], [3], [6]] :: ·)) checked513)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4, 5], [2, 7], [3], [6]] :: ·)) checked514)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4, 5], [2], [7], [3, 6]] :: ·)) checked515)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4, 5], [2], [7], [3, 6]] :: ·)) checked516)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4], [5], [2, 7], [3, 6]] :: ·)) checked517)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [5], [2, 7], [3, 6]] :: ·)) checked518)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [4, 5], [2, 7], [3, 6]] :: ·)) checked200)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4, 5], [2, 7], [3, 6]] :: ·)) checked519)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4, 5], [2, 7], [3, 6]] :: ·)) checked520)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out523 : List Schedule := [] ++ (out511.map ([[0, 1, 4], [2], [5], [3], [7], [6]] :: ·) ++
  out521.map ([[0], [1], [4], [2, 5], [3, 7], [6]] :: ·) ++
  out522.map ([[0, 1, 4], [2, 5], [3, 7], [6]] :: ·) ++ [])

theorem checked523 : fastSearch 1 12 [0, 1, 4, 2, 5, 3, 7, 6] = out523 :=
  (fastSearch_step 1 11 [0, 1, 4, 2, 5, 3, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 4, 2, 5, 3, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 11 (afterEvent e)).map (e :: ·)) next523).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [2], [5], [3], [7], [6]] :: ·)) checked511)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4], [2, 5], [3, 7], [6]] :: ·)) checked521)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [2, 5], [3, 7], [6]] :: ·)) checked522)
      (rfl : ([] : List Schedule) = []))))))

def out534 : List Schedule := [] ++ (out527.map ([[1], [0, 4, 7], [3], [2], [5], [6]] :: ·) ++
  out528.map ([[1], [0, 4], [7], [3], [2, 5], [6]] :: ·) ++
  out529.map ([[1], [0], [4, 7], [3], [2, 5], [6]] :: ·) ++
  out530.map ([[1], [0, 4], [7], [3], [2], [5, 6]] :: ·) ++
  out531.map ([[1], [0], [4, 7], [3], [2], [5, 6]] :: ·) ++
  out532.map ([[1], [0], [4], [7], [3], [2, 5, 6]] :: ·) ++
  out533.map ([[1], [0, 4, 7], [3], [2, 5, 6]] :: ·) ++ [])

theorem checked534 : fastSearch 1 11 [1, 0, 4, 7, 3, 2, 5, 6] = out534 :=
  (fastSearch_step 1 10 [1, 0, 4, 7, 3, 2, 5, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 4, 7, 3, 2, 5, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 10 (afterEvent e)).map (e :: ·)) next534).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 4, 7], [3], [2], [5], [6]] :: ·)) checked527)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 4], [7], [3], [2, 5], [6]] :: ·)) checked528)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [4, 7], [3], [2, 5], [6]] :: ·)) checked529)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 4], [7], [3], [2], [5, 6]] :: ·)) checked530)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [4, 7], [3], [2], [5, 6]] :: ·)) checked531)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [4], [7], [3], [2, 5, 6]] :: ·)) checked532)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 4, 7], [3], [2, 5, 6]] :: ·)) checked533)
      (rfl : ([] : List Schedule) = []))))))))))

def out540 : List Schedule := [] ++ (out525.map ([[0, 1, 4], [2], [3], [7], [5], [6]] :: ·) ++
  out526.map ([[0], [1], [4], [2, 3, 7], [5], [6]] :: ·) ++
  out534.map ([[0, 1], [4], [2, 3, 7], [5], [6]] :: ·) ++
  out535.map ([[0], [1, 4], [2, 3, 7], [5], [6]] :: ·) ++
  out536.map ([[0, 1, 4], [2, 3, 7], [5], [6]] :: ·) ++
  out235.map ([[0], [1], [4], [2, 3], [7], [5, 6]] :: ·) ++
  out301.map ([[0, 1, 4], [2, 3], [7], [5, 6]] :: ·) ++
  out537.map ([[0], [1], [4], [2], [3, 7], [5, 6]] :: ·) ++
  out538.map ([[0, 1, 4], [2], [3, 7], [5, 6]] :: ·) ++
  out539.map ([[0, 1, 4], [2, 3, 7], [5, 6]] :: ·) ++ [])

theorem checked540 : fastSearch 1 12 [0, 1, 4, 2, 3, 7, 5, 6] = out540 :=
  (fastSearch_step 1 11 [0, 1, 4, 2, 3, 7, 5, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 4, 2, 3, 7, 5, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 11 (afterEvent e)).map (e :: ·)) next540).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [2], [3], [7], [5], [6]] :: ·)) checked525)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4], [2, 3, 7], [5], [6]] :: ·)) checked526)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [4], [2, 3, 7], [5], [6]] :: ·)) checked534)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 4], [2, 3, 7], [5], [6]] :: ·)) checked535)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [2, 3, 7], [5], [6]] :: ·)) checked536)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4], [2, 3], [7], [5, 6]] :: ·)) checked235)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [2, 3], [7], [5, 6]] :: ·)) checked301)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [4], [2], [3, 7], [5, 6]] :: ·)) checked537)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [2], [3, 7], [5, 6]] :: ·)) checked538)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 4], [2, 3, 7], [5, 6]] :: ·)) checked539)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out552 : List Schedule := [] ++ (out542.map ([[0, 1, 2], [4], [7], [5], [3], [6]] :: ·) ++
  out543.map ([[0], [1], [2, 4, 7], [5], [3], [6]] :: ·) ++
  out544.map ([[0, 1], [2, 4, 7], [5], [3], [6]] :: ·) ++
  out545.map ([[0, 1, 2, 4, 7], [5], [3], [6]] :: ·) ++
  out546.map ([[0], [1], [2, 4], [7], [5], [3, 6]] :: ·) ++
  out547.map ([[0, 1, 2, 4], [7], [5], [3, 6]] :: ·) ++
  out548.map ([[0], [1], [2], [4, 7], [5], [3, 6]] :: ·) ++
  out549.map ([[0, 1, 2], [4, 7], [5], [3, 6]] :: ·) ++
  out550.map ([[0], [1, 2, 4, 7], [5], [3, 6]] :: ·) ++
  out551.map ([[0, 1, 2, 4, 7], [5], [3, 6]] :: ·) ++ [])

theorem checked552 : fastSearch 1 12 [0, 1, 2, 4, 7, 5, 3, 6] = out552 :=
  (fastSearch_step 1 11 [0, 1, 2, 4, 7, 5, 3, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 2, 4, 7, 5, 3, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 11 (afterEvent e)).map (e :: ·)) next552).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [4], [7], [5], [3], [6]] :: ·)) checked542)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 4, 7], [5], [3], [6]] :: ·)) checked543)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2, 4, 7], [5], [3], [6]] :: ·)) checked544)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 4, 7], [5], [3], [6]] :: ·)) checked545)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 4], [7], [5], [3, 6]] :: ·)) checked546)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 4], [7], [5], [3, 6]] :: ·)) checked547)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2], [4, 7], [5], [3, 6]] :: ·)) checked548)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [4, 7], [5], [3, 6]] :: ·)) checked549)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 4, 7], [5], [3, 6]] :: ·)) checked550)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 4, 7], [5], [3, 6]] :: ·)) checked551)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out558 : List Schedule := [] ++ (out553.map ([[1], [0, 2, 4], [7], [5], [3], [6]] :: ·) ++
  out554.map ([[1], [0, 2], [4, 7], [5], [3], [6]] :: ·) ++
  out544.map ([[1], [0], [2, 4, 7], [5], [3], [6]] :: ·) ++
  out555.map ([[1], [0, 2], [4], [7], [5], [3, 6]] :: ·) ++
  out556.map ([[1], [0], [2, 4], [7], [5], [3, 6]] :: ·) ++
  out557.map ([[1], [0], [2], [4, 7], [5], [3, 6]] :: ·) ++ [])

theorem checked558 : fastSearch 1 12 [1, 0, 2, 4, 7, 5, 3, 6] = out558 :=
  (fastSearch_step 1 11 [1, 0, 2, 4, 7, 5, 3, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 2, 4, 7, 5, 3, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 11 (afterEvent e)).map (e :: ·)) next558).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2, 4], [7], [5], [3], [6]] :: ·)) checked553)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2], [4, 7], [5], [3], [6]] :: ·)) checked554)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [2, 4, 7], [5], [3], [6]] :: ·)) checked544)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2], [4], [7], [5], [3, 6]] :: ·)) checked555)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [2, 4], [7], [5], [3, 6]] :: ·)) checked556)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [2], [4, 7], [5], [3, 6]] :: ·)) checked557)
      (rfl : ([] : List Schedule) = [])))))))))

def out563 : List Schedule := [] ++ (out8.map ([[0, 1, 2], [4], [3], [5], [7], [6]] :: ·) ++
  out523.map ([[0], [1], [2, 4], [3, 5], [7], [6]] :: ·) ++
  out524.map ([[0, 1, 2, 4], [3, 5], [7], [6]] :: ·) ++
  out540.map ([[0], [1], [2, 4], [3], [5, 7], [6]] :: ·) ++
  out541.map ([[0, 1, 2, 4], [3], [5, 7], [6]] :: ·) ++
  out552.map ([[0], [1], [2], [4], [3, 5, 7], [6]] :: ·) ++
  out558.map ([[0, 1], [2], [4], [3, 5, 7], [6]] :: ·) ++
  out559.map ([[0], [1, 2], [4], [3, 5, 7], [6]] :: ·) ++
  out560.map ([[0, 1, 2], [4], [3, 5, 7], [6]] :: ·) ++
  out561.map ([[0], [1, 2, 4], [3, 5, 7], [6]] :: ·) ++
  out562.map ([[0, 1, 2, 4], [3, 5, 7], [6]] :: ·) ++ [])

theorem checked563 : fastSearch 1 13 [0, 1, 2, 4, 3, 5, 7, 6] = out563 :=
  (fastSearch_step 1 12 [0, 1, 2, 4, 3, 5, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 2, 4, 3, 5, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 12 (afterEvent e)).map (e :: ·)) next563).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [4], [3], [5], [7], [6]] :: ·)) checked8)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 4], [3, 5], [7], [6]] :: ·)) checked523)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 4], [3, 5], [7], [6]] :: ·)) checked524)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 4], [3], [5, 7], [6]] :: ·)) checked540)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 4], [3], [5, 7], [6]] :: ·)) checked541)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2], [4], [3, 5, 7], [6]] :: ·)) checked552)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2], [4], [3, 5, 7], [6]] :: ·)) checked558)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2], [4], [3, 5, 7], [6]] :: ·)) checked559)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [4], [3, 5, 7], [6]] :: ·)) checked560)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 4], [3, 5, 7], [6]] :: ·)) checked561)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 4], [3, 5, 7], [6]] :: ·)) checked562)
      (rfl : ([] : List Schedule) = []))))))))))))))

def out572 : List Schedule := [] ++ (out567.map ([[0, 1, 5], [3], [2], [4], [7], [6]] :: ·) ++
  out568.map ([[0], [1], [5], [3], [2, 4, 7], [6]] :: ·) ++
  out569.map ([[0, 1], [5], [3], [2, 4, 7], [6]] :: ·) ++
  out570.map ([[0], [1, 5], [3], [2, 4, 7], [6]] :: ·) ++
  out571.map ([[0, 1, 5], [3], [2, 4, 7], [6]] :: ·) ++ [])

theorem checked572 : fastSearch 1 12 [0, 1, 5, 3, 2, 4, 7, 6] = out572 :=
  (fastSearch_step 1 11 [0, 1, 5, 3, 2, 4, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 5, 3, 2, 4, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 11 (afterEvent e)).map (e :: ·)) next572).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 5], [3], [2], [4], [7], [6]] :: ·)) checked567)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [5], [3], [2, 4, 7], [6]] :: ·)) checked568)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [5], [3], [2, 4, 7], [6]] :: ·)) checked569)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 5], [3], [2, 4, 7], [6]] :: ·)) checked570)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 5], [3], [2, 4, 7], [6]] :: ·)) checked571)
      (rfl : ([] : List Schedule) = []))))))))

def out575 : List Schedule := [] ++ (out573.map ([[1], [0, 5], [3], [2, 4], [7], [6]] :: ·) ++
  out574.map ([[1], [0, 5], [3], [2], [4, 7], [6]] :: ·) ++
  out569.map ([[1], [0], [5], [3], [2, 4, 7], [6]] :: ·) ++ [])

theorem checked575 : fastSearch 1 12 [1, 0, 5, 3, 2, 4, 7, 6] = out575 :=
  (fastSearch_step 1 11 [1, 0, 5, 3, 2, 4, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 5, 3, 2, 4, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 11 (afterEvent e)).map (e :: ·)) next575).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 5], [3], [2, 4], [7], [6]] :: ·)) checked573)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 5], [3], [2], [4, 7], [6]] :: ·)) checked574)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [5], [3], [2, 4, 7], [6]] :: ·)) checked569)
      (rfl : ([] : List Schedule) = []))))))

def out585 : List Schedule := [] ++ (out579.map ([[1], [0, 3, 7], [5], [2], [4], [6]] :: ·) ++
  out580.map ([[1], [0, 3], [7], [5], [2, 4], [6]] :: ·) ++
  out581.map ([[1], [0], [3, 7], [5], [2, 4], [6]] :: ·) ++
  out499.map ([[1], [0, 3], [7], [5], [2], [4, 6]] :: ·) ++
  out582.map ([[1], [0], [3, 7], [5], [2], [4, 6]] :: ·) ++
  out583.map ([[1], [0], [3], [7], [5], [2, 4, 6]] :: ·) ++
  out584.map ([[1], [0, 3, 7], [5], [2, 4, 6]] :: ·) ++ [])

theorem checked585 : fastSearch 1 11 [1, 0, 3, 7, 5, 2, 4, 6] = out585 :=
  (fastSearch_step 1 10 [1, 0, 3, 7, 5, 2, 4, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 3, 7, 5, 2, 4, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 10 (afterEvent e)).map (e :: ·)) next585).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3, 7], [5], [2], [4], [6]] :: ·)) checked579)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3], [7], [5], [2, 4], [6]] :: ·)) checked580)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [3, 7], [5], [2, 4], [6]] :: ·)) checked581)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3], [7], [5], [2], [4, 6]] :: ·)) checked499)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [3, 7], [5], [2], [4, 6]] :: ·)) checked582)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [3], [7], [5], [2, 4, 6]] :: ·)) checked583)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3, 7], [5], [2, 4, 6]] :: ·)) checked584)
      (rfl : ([] : List Schedule) = []))))))))))

def out593 : List Schedule := [] ++ (out577.map ([[0, 1, 3], [2], [5], [7], [4], [6]] :: ·) ++
  out578.map ([[0], [1], [3], [2, 5, 7], [4], [6]] :: ·) ++
  out585.map ([[0, 1], [3], [2, 5, 7], [4], [6]] :: ·) ++
  out586.map ([[0], [1, 3], [2, 5, 7], [4], [6]] :: ·) ++
  out587.map ([[0, 1, 3], [2, 5, 7], [4], [6]] :: ·) ++
  out588.map ([[0], [1], [3], [2, 5], [7], [4, 6]] :: ·) ++
  out589.map ([[0, 1, 3], [2, 5], [7], [4, 6]] :: ·) ++
  out590.map ([[0], [1], [3], [2], [5, 7], [4, 6]] :: ·) ++
  out591.map ([[0, 1, 3], [2], [5, 7], [4, 6]] :: ·) ++
  out592.map ([[0, 1, 3], [2, 5, 7], [4, 6]] :: ·) ++ [])

theorem checked593 : fastSearch 1 12 [0, 1, 3, 2, 5, 7, 4, 6] = out593 :=
  (fastSearch_step 1 11 [0, 1, 3, 2, 5, 7, 4, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 3, 2, 5, 7, 4, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 11 (afterEvent e)).map (e :: ·)) next593).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [2], [5], [7], [4], [6]] :: ·)) checked577)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3], [2, 5, 7], [4], [6]] :: ·)) checked578)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [3], [2, 5, 7], [4], [6]] :: ·)) checked585)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3], [2, 5, 7], [4], [6]] :: ·)) checked586)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [2, 5, 7], [4], [6]] :: ·)) checked587)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3], [2, 5], [7], [4, 6]] :: ·)) checked588)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [2, 5], [7], [4, 6]] :: ·)) checked589)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3], [2], [5, 7], [4, 6]] :: ·)) checked590)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [2], [5, 7], [4, 6]] :: ·)) checked591)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [2, 5, 7], [4, 6]] :: ·)) checked592)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out606 : List Schedule := [] ++ (out596.map ([[0, 1, 5], [2], [7], [3], [4], [6]] :: ·) ++
  out597.map ([[0], [1], [5], [2, 7], [3, 4], [6]] :: ·) ++
  out598.map ([[0, 1, 5], [2, 7], [3, 4], [6]] :: ·) ++
  out599.map ([[0], [1], [5], [2, 7], [3], [4, 6]] :: ·) ++
  out600.map ([[0, 1, 5], [2, 7], [3], [4, 6]] :: ·) ++
  out601.map ([[0], [1], [5], [2], [7], [3, 4, 6]] :: ·) ++
  out602.map ([[0, 1], [5], [2], [7], [3, 4, 6]] :: ·) ++
  out603.map ([[0], [1, 5], [2], [7], [3, 4, 6]] :: ·) ++
  out604.map ([[0, 1, 5], [2], [7], [3, 4, 6]] :: ·) ++
  out605.map ([[0, 1, 5], [2, 7], [3, 4, 6]] :: ·) ++ [])

theorem checked606 : fastSearch 1 11 [0, 1, 5, 2, 7, 3, 4, 6] = out606 :=
  (fastSearch_step 1 10 [0, 1, 5, 2, 7, 3, 4, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 5, 2, 7, 3, 4, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 10 (afterEvent e)).map (e :: ·)) next606).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 5], [2], [7], [3], [4], [6]] :: ·)) checked596)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [5], [2, 7], [3, 4], [6]] :: ·)) checked597)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 5], [2, 7], [3, 4], [6]] :: ·)) checked598)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [5], [2, 7], [3], [4, 6]] :: ·)) checked599)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 5], [2, 7], [3], [4, 6]] :: ·)) checked600)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [5], [2], [7], [3, 4, 6]] :: ·)) checked601)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [5], [2], [7], [3, 4, 6]] :: ·)) checked602)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 5], [2], [7], [3, 4, 6]] :: ·)) checked603)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 5], [2], [7], [3, 4, 6]] :: ·)) checked604)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 5], [2, 7], [3, 4, 6]] :: ·)) checked605)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out620 : List Schedule := [] ++ (out610.map ([[0, 1, 2], [5], [7], [3], [6], [4]] :: ·) ++
  out611.map ([[0], [1], [2, 5, 7], [3], [6], [4]] :: ·) ++
  out612.map ([[0, 1], [2, 5, 7], [3], [6], [4]] :: ·) ++
  out613.map ([[0, 1, 2, 5, 7], [3], [6], [4]] :: ·) ++
  out614.map ([[0], [1], [2, 5], [7], [3, 6], [4]] :: ·) ++
  out615.map ([[0, 1, 2, 5], [7], [3, 6], [4]] :: ·) ++
  out616.map ([[0], [1], [2], [5, 7], [3, 6], [4]] :: ·) ++
  out617.map ([[0, 1, 2], [5, 7], [3, 6], [4]] :: ·) ++
  out618.map ([[0], [1, 2, 5, 7], [3, 6], [4]] :: ·) ++
  out619.map ([[0, 1, 2, 5, 7], [3, 6], [4]] :: ·) ++ [])

theorem checked620 : fastSearch 1 11 [0, 1, 2, 5, 7, 3, 6, 4] = out620 :=
  (fastSearch_step 1 10 [0, 1, 2, 5, 7, 3, 6, 4]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 2, 5, 7, 3, 6, 4] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 10 (afterEvent e)).map (e :: ·)) next620).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [5], [7], [3], [6], [4]] :: ·)) checked610)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 5, 7], [3], [6], [4]] :: ·)) checked611)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2, 5, 7], [3], [6], [4]] :: ·)) checked612)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 5, 7], [3], [6], [4]] :: ·)) checked613)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 5], [7], [3, 6], [4]] :: ·)) checked614)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 5], [7], [3, 6], [4]] :: ·)) checked615)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2], [5, 7], [3, 6], [4]] :: ·)) checked616)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [5, 7], [3, 6], [4]] :: ·)) checked617)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 5, 7], [3, 6], [4]] :: ·)) checked618)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 5, 7], [3, 6], [4]] :: ·)) checked619)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out625 : List Schedule := [] ++ (out622.map ([[1], [0, 5], [2, 7], [3], [6], [4]] :: ·) ++
  out623.map ([[1], [0, 5], [2], [7], [3, 6], [4]] :: ·) ++
  out624.map ([[1], [0], [5], [2, 7], [3, 6], [4]] :: ·) ++ [])

theorem checked625 : fastSearch 1 11 [1, 0, 5, 2, 7, 3, 6, 4] = out625 :=
  (fastSearch_step 1 10 [1, 0, 5, 2, 7, 3, 6, 4]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 5, 2, 7, 3, 6, 4] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 10 (afterEvent e)).map (e :: ·)) next625).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 5], [2, 7], [3], [6], [4]] :: ·)) checked622)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 5], [2], [7], [3, 6], [4]] :: ·)) checked623)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [5], [2, 7], [3, 6], [4]] :: ·)) checked624)
      (rfl : ([] : List Schedule) = []))))))

def out628 : List Schedule := [] ++ (out595.map ([[0, 1, 2], [5], [3], [7], [4], [6]] :: ·) ++
  out606.map ([[0], [1], [2, 5], [3, 7], [4], [6]] :: ·) ++
  out607.map ([[0, 1, 2, 5], [3, 7], [4], [6]] :: ·) ++
  out608.map ([[0], [1], [2, 5], [3], [7], [4, 6]] :: ·) ++
  out609.map ([[0, 1, 2, 5], [3], [7], [4, 6]] :: ·) ++
  out620.map ([[0], [1], [2], [5], [3, 7], [4, 6]] :: ·) ++
  out621.map ([[0, 1, 2], [5], [3, 7], [4, 6]] :: ·) ++
  out625.map ([[0, 1], [2, 5], [3, 7], [4, 6]] :: ·) ++
  out626.map ([[0], [1, 2, 5], [3, 7], [4, 6]] :: ·) ++
  out627.map ([[0, 1, 2, 5], [3, 7], [4, 6]] :: ·) ++ [])

theorem checked628 : fastSearch 1 12 [0, 1, 2, 5, 3, 7, 4, 6] = out628 :=
  (fastSearch_step 1 11 [0, 1, 2, 5, 3, 7, 4, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 2, 5, 3, 7, 4, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 11 (afterEvent e)).map (e :: ·)) next628).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [5], [3], [7], [4], [6]] :: ·)) checked595)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 5], [3, 7], [4], [6]] :: ·)) checked606)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 5], [3, 7], [4], [6]] :: ·)) checked607)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 5], [3], [7], [4, 6]] :: ·)) checked608)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 5], [3], [7], [4, 6]] :: ·)) checked609)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2], [5], [3, 7], [4, 6]] :: ·)) checked620)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [5], [3, 7], [4, 6]] :: ·)) checked621)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2, 5], [3, 7], [4, 6]] :: ·)) checked625)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 5], [3, 7], [4, 6]] :: ·)) checked626)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 5], [3, 7], [4, 6]] :: ·)) checked627)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out632 : List Schedule := [] ++ (out9.map ([[0, 1, 2], [3], [5], [4], [7], [6]] :: ·) ++
  out572.map ([[0], [1], [2, 3, 5], [4], [7], [6]] :: ·) ++
  out575.map ([[0, 1], [2, 3, 5], [4], [7], [6]] :: ·) ++
  out576.map ([[0, 1, 2, 3, 5], [4], [7], [6]] :: ·) ++
  out593.map ([[0], [1], [2, 3], [5], [4, 7], [6]] :: ·) ++
  out594.map ([[0, 1, 2, 3], [5], [4, 7], [6]] :: ·) ++
  out628.map ([[0], [1], [2], [3, 5], [4, 7], [6]] :: ·) ++
  out629.map ([[0, 1, 2], [3, 5], [4, 7], [6]] :: ·) ++
  out630.map ([[0], [1, 2, 3, 5], [4, 7], [6]] :: ·) ++
  out631.map ([[0, 1, 2, 3, 5], [4, 7], [6]] :: ·) ++ [])

theorem checked632 : fastSearch 1 13 [0, 1, 2, 3, 5, 4, 7, 6] = out632 :=
  (fastSearch_step 1 12 [0, 1, 2, 3, 5, 4, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 2, 3, 5, 4, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 12 (afterEvent e)).map (e :: ·)) next632).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [3], [5], [4], [7], [6]] :: ·)) checked9)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 3, 5], [4], [7], [6]] :: ·)) checked572)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2, 3, 5], [4], [7], [6]] :: ·)) checked575)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3, 5], [4], [7], [6]] :: ·)) checked576)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 3], [5], [4, 7], [6]] :: ·)) checked593)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3], [5], [4, 7], [6]] :: ·)) checked594)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2], [3, 5], [4, 7], [6]] :: ·)) checked628)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [3, 5], [4, 7], [6]] :: ·)) checked629)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 3, 5], [4, 7], [6]] :: ·)) checked630)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3, 5], [4, 7], [6]] :: ·)) checked631)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out647 : List Schedule := [] ++ (out635.map ([[1], [3, 5], [0, 2], [7], [4], [6]] :: ·) ++
  out636.map ([[1], [3, 5], [0], [2, 7], [4], [6]] :: ·) ++
  out637.map ([[1], [3], [5], [0, 2, 7], [4], [6]] :: ·) ++
  out638.map ([[1, 3], [5], [0, 2, 7], [4], [6]] :: ·) ++
  out639.map ([[1, 3, 5], [0, 2, 7], [4], [6]] :: ·) ++
  out640.map ([[1], [3, 5], [0], [2], [7], [4, 6]] :: ·) ++
  out641.map ([[1], [3], [5], [0, 2], [7], [4, 6]] :: ·) ++
  out642.map ([[1, 3, 5], [0, 2], [7], [4, 6]] :: ·) ++
  out643.map ([[1], [3], [5], [0], [2, 7], [4, 6]] :: ·) ++
  out644.map ([[1, 3, 5], [0], [2, 7], [4, 6]] :: ·) ++
  out645.map ([[1], [3, 5], [0, 2, 7], [4, 6]] :: ·) ++
  out646.map ([[1, 3, 5], [0, 2, 7], [4, 6]] :: ·) ++ [])

theorem checked647 : fastSearch 1 11 [1, 3, 5, 0, 2, 7, 4, 6] = out647 :=
  (fastSearch_step 1 10 [1, 3, 5, 0, 2, 7, 4, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 3, 5, 0, 2, 7, 4, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 10 (afterEvent e)).map (e :: ·)) next647).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3, 5], [0, 2], [7], [4], [6]] :: ·)) checked635)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3, 5], [0], [2, 7], [4], [6]] :: ·)) checked636)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [5], [0, 2, 7], [4], [6]] :: ·)) checked637)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [5], [0, 2, 7], [4], [6]] :: ·)) checked638)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3, 5], [0, 2, 7], [4], [6]] :: ·)) checked639)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3, 5], [0], [2], [7], [4, 6]] :: ·)) checked640)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [5], [0, 2], [7], [4, 6]] :: ·)) checked641)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3, 5], [0, 2], [7], [4, 6]] :: ·)) checked642)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [5], [0], [2, 7], [4, 6]] :: ·)) checked643)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3, 5], [0], [2, 7], [4, 6]] :: ·)) checked644)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3, 5], [0, 2, 7], [4, 6]] :: ·)) checked645)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3, 5], [0, 2, 7], [4, 6]] :: ·)) checked646)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out649 : List Schedule := [] ++ (out634.map ([[1], [3], [0, 5], [2, 4], [7], [6]] :: ·) ++
  out647.map ([[1], [3], [0, 5], [2], [4, 7], [6]] :: ·) ++
  out648.map ([[1], [3], [0], [5], [2, 4, 7], [6]] :: ·) ++
  out118.map ([[1, 3], [0], [5], [2, 4, 7], [6]] :: ·) ++ [])

theorem checked649 : fastSearch 1 12 [1, 3, 0, 5, 2, 4, 7, 6] = out649 :=
  (fastSearch_step 1 11 [1, 3, 0, 5, 2, 4, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 3, 0, 5, 2, 4, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 11 (afterEvent e)).map (e :: ·)) next649).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0, 5], [2, 4], [7], [6]] :: ·)) checked634)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0, 5], [2], [4, 7], [6]] :: ·)) checked647)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0], [5], [2, 4, 7], [6]] :: ·)) checked648)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0], [5], [2, 4, 7], [6]] :: ·)) checked118)
      (rfl : ([] : List Schedule) = [])))))))

def out658 : List Schedule := [] ++ (out650.map ([[1], [3], [0, 2, 5], [7], [4], [6]] :: ·) ++
  out651.map ([[1, 3], [0, 2, 5], [7], [4], [6]] :: ·) ++
  out652.map ([[1], [3], [0, 2], [5, 7], [4], [6]] :: ·) ++
  out653.map ([[1], [3], [0], [2, 5, 7], [4], [6]] :: ·) ++
  out587.map ([[1, 3], [0], [2, 5, 7], [4], [6]] :: ·) ++
  out654.map ([[1, 3], [0, 2, 5, 7], [4], [6]] :: ·) ++
  out655.map ([[1], [3], [0, 2], [5], [7], [4, 6]] :: ·) ++
  out124.map ([[1], [3], [0], [2, 5], [7], [4, 6]] :: ·) ++
  out125.map ([[1], [3], [0], [2], [5, 7], [4, 6]] :: ·) ++
  out656.map ([[1, 3], [0, 2], [5, 7], [4, 6]] :: ·) ++
  out657.map ([[1, 3], [0, 2, 5, 7], [4, 6]] :: ·) ++ [])

theorem checked658 : fastSearch 1 12 [1, 3, 0, 2, 5, 7, 4, 6] = out658 :=
  (fastSearch_step 1 11 [1, 3, 0, 2, 5, 7, 4, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 3, 0, 2, 5, 7, 4, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 11 (afterEvent e)).map (e :: ·)) next658).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0, 2, 5], [7], [4], [6]] :: ·)) checked650)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0, 2, 5], [7], [4], [6]] :: ·)) checked651)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0, 2], [5, 7], [4], [6]] :: ·)) checked652)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0], [2, 5, 7], [4], [6]] :: ·)) checked653)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0], [2, 5, 7], [4], [6]] :: ·)) checked587)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0, 2, 5, 7], [4], [6]] :: ·)) checked654)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0, 2], [5], [7], [4, 6]] :: ·)) checked655)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0], [2, 5], [7], [4, 6]] :: ·)) checked124)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0], [2], [5, 7], [4, 6]] :: ·)) checked125)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0, 2], [5, 7], [4, 6]] :: ·)) checked656)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0, 2, 5, 7], [4, 6]] :: ·)) checked657)
      (rfl : ([] : List Schedule) = []))))))))))))))

def out666 : List Schedule := [] ++ (out660.map ([[1], [3], [0, 5, 7], [2], [4], [6]] :: ·) ++
  out661.map ([[1, 3], [0, 5, 7], [2], [4], [6]] :: ·) ++
  out467.map ([[1], [3], [0, 5], [7], [2, 4], [6]] :: ·) ++
  out580.map ([[1], [3], [0], [5, 7], [2, 4], [6]] :: ·) ++
  out643.map ([[1], [3], [0, 5], [7], [2], [4, 6]] :: ·) ++
  out499.map ([[1], [3], [0], [5, 7], [2], [4, 6]] :: ·) ++
  out662.map ([[1], [3], [0], [5], [7], [2, 4, 6]] :: ·) ++
  out663.map ([[1, 3], [0], [5], [7], [2, 4, 6]] :: ·) ++
  out664.map ([[1], [3], [0, 5, 7], [2, 4, 6]] :: ·) ++
  out665.map ([[1, 3], [0, 5, 7], [2, 4, 6]] :: ·) ++ [])

theorem checked666 : fastSearch 1 11 [1, 3, 0, 5, 7, 2, 4, 6] = out666 :=
  (fastSearch_step 1 10 [1, 3, 0, 5, 7, 2, 4, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 3, 0, 5, 7, 2, 4, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 10 (afterEvent e)).map (e :: ·)) next666).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0, 5, 7], [2], [4], [6]] :: ·)) checked660)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0, 5, 7], [2], [4], [6]] :: ·)) checked661)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0, 5], [7], [2, 4], [6]] :: ·)) checked467)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0], [5, 7], [2, 4], [6]] :: ·)) checked580)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0, 5], [7], [2], [4, 6]] :: ·)) checked643)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0], [5, 7], [2], [4, 6]] :: ·)) checked499)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0], [5], [7], [2, 4, 6]] :: ·)) checked662)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0], [5], [7], [2, 4, 6]] :: ·)) checked663)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0, 5, 7], [2, 4, 6]] :: ·)) checked664)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0, 5, 7], [2, 4, 6]] :: ·)) checked665)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out674 : List Schedule := [] ++ (out667.map ([[1], [0, 5], [3, 7], [2], [4], [6]] :: ·) ++
  out668.map ([[1], [0, 5], [3], [7], [2, 4], [6]] :: ·) ++
  out669.map ([[1], [0], [5], [3, 7], [2, 4], [6]] :: ·) ++
  out670.map ([[1], [0, 5], [3], [7], [2], [4, 6]] :: ·) ++
  out671.map ([[1], [0], [5], [3, 7], [2], [4, 6]] :: ·) ++
  out672.map ([[1], [0], [5], [3], [7], [2, 4, 6]] :: ·) ++
  out673.map ([[1], [0, 5], [3, 7], [2, 4, 6]] :: ·) ++ [])

theorem checked674 : fastSearch 1 11 [1, 0, 5, 3, 7, 2, 4, 6] = out674 :=
  (fastSearch_step 1 10 [1, 0, 5, 3, 7, 2, 4, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 5, 3, 7, 2, 4, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 10 (afterEvent e)).map (e :: ·)) next674).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 5], [3, 7], [2], [4], [6]] :: ·)) checked667)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 5], [3], [7], [2, 4], [6]] :: ·)) checked668)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [5], [3, 7], [2, 4], [6]] :: ·)) checked669)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 5], [3], [7], [2], [4, 6]] :: ·)) checked670)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [5], [3, 7], [2], [4, 6]] :: ·)) checked671)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [5], [3], [7], [2, 4, 6]] :: ·)) checked672)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 5], [3, 7], [2, 4, 6]] :: ·)) checked673)
      (rfl : ([] : List Schedule) = []))))))))))

def out681 : List Schedule := [] ++ (out676.map ([[1], [0, 3, 5], [7], [2], [6], [4]] :: ·) ++
  out499.map ([[1], [0, 3], [5, 7], [2], [6], [4]] :: ·) ++
  out677.map ([[1], [0], [3, 5, 7], [2], [6], [4]] :: ·) ++
  out678.map ([[1], [0, 3], [5], [7], [2, 6], [4]] :: ·) ++
  out679.map ([[1], [0], [3, 5], [7], [2, 6], [4]] :: ·) ++
  out680.map ([[1], [0], [3], [5, 7], [2, 6], [4]] :: ·) ++ [])

theorem checked681 : fastSearch 1 11 [1, 0, 3, 5, 7, 2, 6, 4] = out681 :=
  (fastSearch_step 1 10 [1, 0, 3, 5, 7, 2, 6, 4]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 3, 5, 7, 2, 6, 4] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 10 (afterEvent e)).map (e :: ·)) next681).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3, 5], [7], [2], [6], [4]] :: ·)) checked676)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3], [5, 7], [2], [6], [4]] :: ·)) checked499)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [3, 5, 7], [2], [6], [4]] :: ·)) checked677)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3], [5], [7], [2, 6], [4]] :: ·)) checked678)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [3, 5], [7], [2, 6], [4]] :: ·)) checked679)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [3], [5, 7], [2, 6], [4]] :: ·)) checked680)
      (rfl : ([] : List Schedule) = [])))))))))

def out683 : List Schedule := [] ++ (out659.map ([[1], [0, 3, 5], [2], [7], [4], [6]] :: ·) ++
  out666.map ([[1], [0, 3], [5], [2, 7], [4], [6]] :: ·) ++
  out674.map ([[1], [0], [3, 5], [2, 7], [4], [6]] :: ·) ++
  out124.map ([[1], [0, 3], [5], [2], [7], [4, 6]] :: ·) ++
  out675.map ([[1], [0], [3, 5], [2], [7], [4, 6]] :: ·) ++
  out681.map ([[1], [0], [3], [5], [2, 7], [4, 6]] :: ·) ++
  out682.map ([[1], [0, 3, 5], [2, 7], [4, 6]] :: ·) ++ [])

theorem checked683 : fastSearch 1 12 [1, 0, 3, 5, 2, 7, 4, 6] = out683 :=
  (fastSearch_step 1 11 [1, 0, 3, 5, 2, 7, 4, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 3, 5, 2, 7, 4, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 11 (afterEvent e)).map (e :: ·)) next683).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3, 5], [2], [7], [4], [6]] :: ·)) checked659)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3], [5], [2, 7], [4], [6]] :: ·)) checked666)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [3, 5], [2, 7], [4], [6]] :: ·)) checked674)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3], [5], [2], [7], [4, 6]] :: ·)) checked124)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [3, 5], [2], [7], [4, 6]] :: ·)) checked675)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [3], [5], [2, 7], [4, 6]] :: ·)) checked681)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3, 5], [2, 7], [4, 6]] :: ·)) checked682)
      (rfl : ([] : List Schedule) = []))))))))))

def out684 : List Schedule := [] ++ (out649.map ([[1], [0, 3], [2, 5], [4], [7], [6]] :: ·) ++
  out658.map ([[1], [0, 3], [2], [5], [4, 7], [6]] :: ·) ++
  out683.map ([[1], [0], [3], [2, 5], [4, 7], [6]] :: ·) ++ [])

theorem checked684 : fastSearch 1 13 [1, 0, 3, 2, 5, 4, 7, 6] = out684 :=
  (fastSearch_step 1 12 [1, 0, 3, 2, 5, 4, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 3, 2, 5, 4, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 12 (afterEvent e)).map (e :: ·)) next684).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3], [2, 5], [4], [7], [6]] :: ·)) checked649)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3], [2], [5], [4, 7], [6]] :: ·)) checked658)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [3], [2, 5], [4, 7], [6]] :: ·)) checked683)
      (rfl : ([] : List Schedule) = []))))))

def out698 : List Schedule := [] ++ (out695.map ([[1], [0, 2, 7], [4], [3], [6], [5]] :: ·) ++
  out696.map ([[1], [0, 2], [7], [4], [3, 6], [5]] :: ·) ++
  out697.map ([[1], [0], [2, 7], [4], [3, 6], [5]] :: ·) ++ [])

theorem checked698 : fastSearch 1 12 [1, 0, 2, 7, 4, 3, 6, 5] = out698 :=
  (fastSearch_step 1 11 [1, 0, 2, 7, 4, 3, 6, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 2, 7, 4, 3, 6, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 11 (afterEvent e)).map (e :: ·)) next698).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2, 7], [4], [3], [6], [5]] :: ·)) checked695)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2], [7], [4], [3, 6], [5]] :: ·)) checked696)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [2, 7], [4], [3, 6], [5]] :: ·)) checked697)
      (rfl : ([] : List Schedule) = []))))))

def out704 : List Schedule := [] ++ (out10.map ([[0, 1, 2], [3], [4], [7], [6], [5]] :: ·) ++
  out25.map ([[0], [1], [2, 3, 4], [7], [6], [5]] :: ·) ++
  out26.map ([[0, 1], [2, 3, 4], [7], [6], [5]] :: ·) ++
  out691.map ([[0, 1, 2, 3, 4], [7], [6], [5]] :: ·) ++
  out692.map ([[0], [1], [2, 3], [4, 7], [6], [5]] :: ·) ++
  out693.map ([[0, 1, 2, 3], [4, 7], [6], [5]] :: ·) ++
  out694.map ([[0], [1], [2], [3, 4, 7], [6], [5]] :: ·) ++
  out698.map ([[0, 1], [2], [3, 4, 7], [6], [5]] :: ·) ++
  out699.map ([[0], [1, 2], [3, 4, 7], [6], [5]] :: ·) ++
  out700.map ([[0, 1, 2], [3, 4, 7], [6], [5]] :: ·) ++
  out701.map ([[0, 1], [2, 3, 4, 7], [6], [5]] :: ·) ++
  out702.map ([[0], [1, 2, 3, 4, 7], [6], [5]] :: ·) ++
  out703.map ([[0, 1, 2, 3, 4, 7], [6], [5]] :: ·) ++ [])

theorem checked704 : fastSearch 1 13 [0, 1, 2, 3, 4, 7, 6, 5] = out704 :=
  (fastSearch_step 1 12 [0, 1, 2, 3, 4, 7, 6, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 2, 3, 4, 7, 6, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 12 (afterEvent e)).map (e :: ·)) next704).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [3], [4], [7], [6], [5]] :: ·)) checked10)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 3, 4], [7], [6], [5]] :: ·)) checked25)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2, 3, 4], [7], [6], [5]] :: ·)) checked26)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3, 4], [7], [6], [5]] :: ·)) checked691)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 3], [4, 7], [6], [5]] :: ·)) checked692)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3], [4, 7], [6], [5]] :: ·)) checked693)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2], [3, 4, 7], [6], [5]] :: ·)) checked694)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2], [3, 4, 7], [6], [5]] :: ·)) checked698)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2], [3, 4, 7], [6], [5]] :: ·)) checked699)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [3, 4, 7], [6], [5]] :: ·)) checked700)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2, 3, 4, 7], [6], [5]] :: ·)) checked701)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 3, 4, 7], [6], [5]] :: ·)) checked702)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3, 4, 7], [6], [5]] :: ·)) checked703)
      (rfl : ([] : List Schedule) = []))))))))))))))))

def out709 : List Schedule := [] ++ (out706.map ([[1], [2, 4], [0, 7], [3], [6], [5]] :: ·) ++
  out361.map ([[1], [2, 4], [0], [7], [3, 6], [5]] :: ·) ++
  out707.map ([[1], [2], [4], [0, 7], [3, 6], [5]] :: ·) ++
  out708.map ([[1, 2, 4], [0, 7], [3, 6], [5]] :: ·) ++ [])

theorem checked709 : fastSearch 1 11 [1, 2, 4, 0, 7, 3, 6, 5] = out709 :=
  (fastSearch_step 1 10 [1, 2, 4, 0, 7, 3, 6, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 2, 4, 0, 7, 3, 6, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 10 (afterEvent e)).map (e :: ·)) next709).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2, 4], [0, 7], [3], [6], [5]] :: ·)) checked706)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2, 4], [0], [7], [3, 6], [5]] :: ·)) checked361)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [4], [0, 7], [3, 6], [5]] :: ·)) checked707)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2, 4], [0, 7], [3, 6], [5]] :: ·)) checked708)
      (rfl : ([] : List Schedule) = [])))))))

def out710 : List Schedule := [] ++ (out709.map ([[1], [2], [0, 4], [3, 7], [6], [5]] :: ·) ++ [])

theorem checked710 : fastSearch 1 12 [1, 2, 0, 4, 3, 7, 6, 5] = out710 :=
  (fastSearch_step 1 11 [1, 2, 0, 4, 3, 7, 6, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 2, 0, 4, 3, 7, 6, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 11 (afterEvent e)).map (e :: ·)) next710).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [0, 4], [3, 7], [6], [5]] :: ·)) checked709)
      (rfl : ([] : List Schedule) = []))))

def out715 : List Schedule := [] ++ (out711.map ([[1], [2], [0, 3, 7], [4], [6], [5]] :: ·) ++
  out712.map ([[1, 2], [0, 3, 7], [4], [6], [5]] :: ·) ++
  out713.map ([[1], [2], [0, 3], [7], [4, 6], [5]] :: ·) ++
  out714.map ([[1], [2], [0], [3, 7], [4, 6], [5]] :: ·) ++ [])

theorem checked715 : fastSearch 1 12 [1, 2, 0, 3, 7, 4, 6, 5] = out715 :=
  (fastSearch_step 1 11 [1, 2, 0, 3, 7, 4, 6, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 2, 0, 3, 7, 4, 6, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 11 (afterEvent e)).map (e :: ·)) next715).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [0, 3, 7], [4], [6], [5]] :: ·)) checked711)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [0, 3, 7], [4], [6], [5]] :: ·)) checked712)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [0, 3], [7], [4, 6], [5]] :: ·)) checked713)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [0], [3, 7], [4, 6], [5]] :: ·)) checked714)
      (rfl : ([] : List Schedule) = [])))))))

def out720 : List Schedule := [] ++ (out716.map ([[1], [3], [0, 7], [2, 4], [6], [5]] :: ·) ++
  out717.map ([[1], [3], [0, 7], [2], [4, 6], [5]] :: ·) ++
  out718.map ([[1], [3], [0], [7], [2, 4, 6], [5]] :: ·) ++
  out719.map ([[1, 3], [0], [7], [2, 4, 6], [5]] :: ·) ++ [])

theorem checked720 : fastSearch 1 11 [1, 3, 0, 7, 2, 4, 6, 5] = out720 :=
  (fastSearch_step 1 10 [1, 3, 0, 7, 2, 4, 6, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 3, 0, 7, 2, 4, 6, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 1 10 (afterEvent e)).map (e :: ·)) next720).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0, 7], [2, 4], [6], [5]] :: ·)) checked716)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0, 7], [2], [4, 6], [5]] :: ·)) checked717)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0], [7], [2, 4, 6], [5]] :: ·)) checked718)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0], [7], [2, 4, 6], [5]] :: ·)) checked719)
      (rfl : ([] : List Schedule) = [])))))))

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

def paths : List Schedule := out755

theorem paths_eq : markedEightSchedulesWithoutFourAt 1 = paths := by
  exact (searchWithoutFour_eq 1).symm.trans ((fastSearch_eq 1 14 (List.range 8)).symm.trans checked755)

end MarkedDeterminantCoverage1
