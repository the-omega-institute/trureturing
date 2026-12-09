import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction0
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction1
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction2
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction3
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction4
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction5
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction6
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction7
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction8
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction9
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction10
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction11
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction12
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction13
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction14
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction15
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction16
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction17
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction18
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction19
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction20
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction21
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction22
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction23
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction24
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction25
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction26
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction27
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction28
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction29
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction30
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction31
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction32
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction33
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction34
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction35
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction36
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction37
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction38
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction39
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction40
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction41
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction42
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction43
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction44
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction45
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction46
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction47
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction48
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction49
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction50
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction51
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction52
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction53
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction54
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction55
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction56
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction57

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage3

set_option maxRecDepth 200000
set_option maxHeartbeats 0

attribute [local irreducible] fastSearch

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

def out6 : List Schedule := [] ++ (out0.map ([[2], [1, 4], [3], [0, 5], [6], [7]] :: ·) ++
  out1.map ([[2], [1, 4], [3], [0], [5, 6], [7]] :: ·) ++
  out2.map ([[2], [1], [4], [3], [0, 5, 6], [7]] :: ·) ++
  out3.map ([[2], [1, 4], [3], [0], [5], [6, 7]] :: ·) ++
  out4.map ([[2], [1], [4], [3], [0, 5], [6, 7]] :: ·) ++
  out5.map ([[2], [1], [4], [3], [0], [5, 6, 7]] :: ·) ++ [])

theorem checked6 : fastSearch 3 12 [2, 1, 4, 3, 0, 5, 6, 7] = out6 := by
  rewrite [fastSearch_step, next6]
  have terminal : [2, 1, 4, 3, 0, 5, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1, 4], [3], [0, 5], [6], [7]] = [2, 4, 1, 3, 5, 0, 6, 7] := rfl
  have step1 : afterEvent [[2], [1, 4], [3], [0], [5, 6], [7]] = [2, 4, 1, 3, 0, 6, 5, 7] := rfl
  have step2 : afterEvent [[2], [1], [4], [3], [0, 5, 6], [7]] = [2, 1, 4, 3, 6, 5, 0, 7] := rfl
  have step3 : afterEvent [[2], [1, 4], [3], [0], [5], [6, 7]] = [2, 4, 1, 3, 0, 5, 7, 6] := rfl
  have step4 : afterEvent [[2], [1], [4], [3], [0, 5], [6, 7]] = [2, 1, 4, 3, 5, 0, 7, 6] := rfl
  have step5 : afterEvent [[2], [1], [4], [3], [0], [5, 6, 7]] = [2, 1, 4, 3, 0, 7, 6, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5]
  simp only [checked0, checked1, checked2, checked3, checked4, checked5, out6, List.append_assoc]

def out19 : List Schedule := [] ++ (out6.map ([[2], [1], [0, 3, 4], [5], [6], [7]] :: ·) ++
  out7.map ([[2], [1], [0], [3], [4, 5, 6], [7]] :: ·) ++
  out8.map ([[2], [1], [0, 3], [4, 5, 6], [7]] :: ·) ++
  out9.map ([[2], [1], [0, 3, 4, 5, 6], [7]] :: ·) ++
  out10.map ([[2], [1], [0], [3], [4, 5], [6, 7]] :: ·) ++
  out11.map ([[2], [1], [0, 3, 4, 5], [6, 7]] :: ·) ++
  out12.map ([[2], [1], [0], [3], [4], [5, 6, 7]] :: ·) ++
  out13.map ([[2], [1], [0, 3], [4], [5, 6, 7]] :: ·) ++
  out14.map ([[2], [1], [0], [3, 4], [5, 6, 7]] :: ·) ++
  out15.map ([[2], [1], [0, 3, 4], [5, 6, 7]] :: ·) ++
  out16.map ([[2], [1], [0, 3], [4, 5, 6, 7]] :: ·) ++
  out17.map ([[2], [1], [0], [3, 4, 5, 6, 7]] :: ·) ++
  out18.map ([[2], [1], [0, 3, 4, 5, 6, 7]] :: ·) ++ [])

theorem checked19 : fastSearch 3 13 [2, 1, 0, 3, 4, 5, 6, 7] = out19 := by
  rewrite [fastSearch_step, next19]
  have terminal : [2, 1, 0, 3, 4, 5, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1], [0, 3, 4], [5], [6], [7]] = [2, 1, 4, 3, 0, 5, 6, 7] := rfl
  have step1 : afterEvent [[2], [1], [0], [3], [4, 5, 6], [7]] = [2, 1, 0, 3, 6, 5, 4, 7] := rfl
  have step2 : afterEvent [[2], [1], [0, 3], [4, 5, 6], [7]] = [2, 1, 3, 0, 6, 5, 4, 7] := rfl
  have step3 : afterEvent [[2], [1], [0, 3, 4, 5, 6], [7]] = [2, 1, 6, 5, 4, 3, 0, 7] := rfl
  have step4 : afterEvent [[2], [1], [0], [3], [4, 5], [6, 7]] = [2, 1, 0, 3, 5, 4, 7, 6] := rfl
  have step5 : afterEvent [[2], [1], [0, 3, 4, 5], [6, 7]] = [2, 1, 5, 4, 3, 0, 7, 6] := rfl
  have step6 : afterEvent [[2], [1], [0], [3], [4], [5, 6, 7]] = [2, 1, 0, 3, 4, 7, 6, 5] := rfl
  have step7 : afterEvent [[2], [1], [0, 3], [4], [5, 6, 7]] = [2, 1, 3, 0, 4, 7, 6, 5] := rfl
  have step8 : afterEvent [[2], [1], [0], [3, 4], [5, 6, 7]] = [2, 1, 0, 4, 3, 7, 6, 5] := rfl
  have step9 : afterEvent [[2], [1], [0, 3, 4], [5, 6, 7]] = [2, 1, 4, 3, 0, 7, 6, 5] := rfl
  have step10 : afterEvent [[2], [1], [0, 3], [4, 5, 6, 7]] = [2, 1, 3, 0, 7, 6, 5, 4] := rfl
  have step11 : afterEvent [[2], [1], [0], [3, 4, 5, 6, 7]] = [2, 1, 0, 7, 6, 5, 4, 3] := rfl
  have step12 : afterEvent [[2], [1], [0, 3, 4, 5, 6, 7]] = [2, 1, 7, 6, 5, 4, 3, 0] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10, step11, step12]
  simp only [checked6, checked7, checked8, checked9, checked10, checked11, checked12, checked13, checked14, checked15, checked16, checked17, checked18, out19, List.append_assoc]

def out27 : List Schedule := [] ++ (out20.map ([[2], [1, 4, 6], [3], [0], [5], [7]] :: ·) ++
  out21.map ([[2], [1, 4], [6], [3], [0, 5], [7]] :: ·) ++
  out22.map ([[2], [1], [4, 6], [3], [0, 5], [7]] :: ·) ++
  out23.map ([[2], [1, 4], [6], [3], [0], [5, 7]] :: ·) ++
  out24.map ([[2], [1], [4, 6], [3], [0], [5, 7]] :: ·) ++
  out25.map ([[2], [1], [4], [6], [3], [0, 5, 7]] :: ·) ++
  out26.map ([[2], [1, 4, 6], [3], [0, 5, 7]] :: ·) ++ [])

theorem checked27 : fastSearch 3 11 [2, 1, 4, 6, 3, 0, 5, 7] = out27 := by
  rewrite [fastSearch_step, next27]
  have terminal : [2, 1, 4, 6, 3, 0, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1, 4, 6], [3], [0], [5], [7]] = [2, 6, 4, 1, 3, 0, 5, 7] := rfl
  have step1 : afterEvent [[2], [1, 4], [6], [3], [0, 5], [7]] = [2, 4, 1, 6, 3, 5, 0, 7] := rfl
  have step2 : afterEvent [[2], [1], [4, 6], [3], [0, 5], [7]] = [2, 1, 6, 4, 3, 5, 0, 7] := rfl
  have step3 : afterEvent [[2], [1, 4], [6], [3], [0], [5, 7]] = [2, 4, 1, 6, 3, 0, 7, 5] := rfl
  have step4 : afterEvent [[2], [1], [4, 6], [3], [0], [5, 7]] = [2, 1, 6, 4, 3, 0, 7, 5] := rfl
  have step5 : afterEvent [[2], [1], [4], [6], [3], [0, 5, 7]] = [2, 1, 4, 6, 3, 7, 5, 0] := rfl
  have step6 : afterEvent [[2], [1, 4, 6], [3], [0, 5, 7]] = [2, 6, 4, 1, 3, 7, 5, 0] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked20, checked21, checked22, checked23, checked24, checked25, checked26, out27, List.append_assoc]

def out30 : List Schedule := [] ++ (out27.map ([[2], [1], [4], [0, 3, 6], [5], [7]] :: ·) ++
  out28.map ([[2], [1, 4], [0], [3], [6], [5, 7]] :: ·) ++
  out29.map ([[2], [1, 4], [0, 3, 6], [5, 7]] :: ·) ++ [])

theorem checked30 : fastSearch 3 12 [2, 1, 4, 0, 3, 6, 5, 7] = out30 := by
  rewrite [fastSearch_step, next30]
  have terminal : [2, 1, 4, 0, 3, 6, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1], [4], [0, 3, 6], [5], [7]] = [2, 1, 4, 6, 3, 0, 5, 7] := rfl
  have step1 : afterEvent [[2], [1, 4], [0], [3], [6], [5, 7]] = [2, 4, 1, 0, 3, 6, 7, 5] := rfl
  have step2 : afterEvent [[2], [1, 4], [0, 3, 6], [5, 7]] = [2, 4, 1, 6, 3, 0, 7, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked27, checked28, checked29, out30, List.append_assoc]

def out34 : List Schedule := [] ++ (out31.map ([[2], [1], [4], [0, 3, 5], [7], [6]] :: ·) ++
  out32.map ([[2], [1, 4], [0], [3], [5, 7], [6]] :: ·) ++
  out33.map ([[2], [1, 4], [0, 3, 5, 7], [6]] :: ·) ++ [])

theorem checked34 : fastSearch 3 12 [2, 1, 4, 0, 3, 5, 7, 6] = out34 := by
  rewrite [fastSearch_step, next34]
  have terminal : [2, 1, 4, 0, 3, 5, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1], [4], [0, 3, 5], [7], [6]] = [2, 1, 4, 5, 3, 0, 7, 6] := rfl
  have step1 : afterEvent [[2], [1, 4], [0], [3], [5, 7], [6]] = [2, 4, 1, 0, 3, 7, 5, 6] := rfl
  have step2 : afterEvent [[2], [1, 4], [0, 3, 5, 7], [6]] = [2, 4, 1, 7, 5, 3, 0, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked31, checked32, checked33, out34, List.append_assoc]

def out36 : List Schedule := [] ++ (out30.map ([[2], [1], [0, 4], [3], [5, 6], [7]] :: ·) ++
  out34.map ([[2], [1], [0, 4], [3], [5], [6, 7]] :: ·) ++
  out14.map ([[2], [1], [0], [4], [3], [5, 6, 7]] :: ·) ++
  out35.map ([[2], [1], [0, 4], [3, 5, 6, 7]] :: ·) ++ [])

theorem checked36 : fastSearch 3 13 [2, 1, 0, 4, 3, 5, 6, 7] = out36 := by
  rewrite [fastSearch_step, next36]
  have terminal : [2, 1, 0, 4, 3, 5, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1], [0, 4], [3], [5, 6], [7]] = [2, 1, 4, 0, 3, 6, 5, 7] := rfl
  have step1 : afterEvent [[2], [1], [0, 4], [3], [5], [6, 7]] = [2, 1, 4, 0, 3, 5, 7, 6] := rfl
  have step2 : afterEvent [[2], [1], [0], [4], [3], [5, 6, 7]] = [2, 1, 0, 4, 3, 7, 6, 5] := rfl
  have step3 : afterEvent [[2], [1], [0, 4], [3, 5, 6, 7]] = [2, 1, 4, 0, 7, 6, 5, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked30, checked34, checked14, checked35, out36, List.append_assoc]

def out48 : List Schedule := [] ++ (out38.map ([[1], [4], [0, 3, 5], [6], [2], [7]] :: ·) ++
  out39.map ([[1, 4], [0], [3], [5, 6], [2], [7]] :: ·) ++
  out40.map ([[1, 4], [0, 3, 5, 6], [2], [7]] :: ·) ++
  out41.map ([[1, 4], [0], [3], [5], [6], [2, 7]] :: ·) ++
  out42.map ([[1, 4], [0, 3, 5], [6], [2, 7]] :: ·) ++
  out43.map ([[1], [4], [0], [3], [5, 6], [2, 7]] :: ·) ++
  out44.map ([[1, 4], [0, 3], [5, 6], [2, 7]] :: ·) ++
  out45.map ([[1, 4], [0], [3, 5, 6], [2, 7]] :: ·) ++
  out46.map ([[1], [4], [0, 3, 5, 6], [2, 7]] :: ·) ++
  out47.map ([[1, 4], [0, 3, 5, 6], [2, 7]] :: ·) ++ [])

theorem checked48 : fastSearch 3 11 [1, 4, 0, 3, 5, 6, 2, 7] = out48 := by
  rewrite [fastSearch_step, next48]
  have terminal : [1, 4, 0, 3, 5, 6, 2, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [4], [0, 3, 5], [6], [2], [7]] = [1, 4, 5, 3, 0, 6, 2, 7] := rfl
  have step1 : afterEvent [[1, 4], [0], [3], [5, 6], [2], [7]] = [4, 1, 0, 3, 6, 5, 2, 7] := rfl
  have step2 : afterEvent [[1, 4], [0, 3, 5, 6], [2], [7]] = [4, 1, 6, 5, 3, 0, 2, 7] := rfl
  have step3 : afterEvent [[1, 4], [0], [3], [5], [6], [2, 7]] = [4, 1, 0, 3, 5, 6, 7, 2] := rfl
  have step4 : afterEvent [[1, 4], [0, 3, 5], [6], [2, 7]] = [4, 1, 5, 3, 0, 6, 7, 2] := rfl
  have step5 : afterEvent [[1], [4], [0], [3], [5, 6], [2, 7]] = [1, 4, 0, 3, 6, 5, 7, 2] := rfl
  have step6 : afterEvent [[1, 4], [0, 3], [5, 6], [2, 7]] = [4, 1, 3, 0, 6, 5, 7, 2] := rfl
  have step7 : afterEvent [[1, 4], [0], [3, 5, 6], [2, 7]] = [4, 1, 0, 6, 5, 3, 7, 2] := rfl
  have step8 : afterEvent [[1], [4], [0, 3, 5, 6], [2, 7]] = [1, 4, 6, 5, 3, 0, 7, 2] := rfl
  have step9 : afterEvent [[1, 4], [0, 3, 5, 6], [2, 7]] = [4, 1, 6, 5, 3, 0, 7, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked38, checked39, checked40, checked41, checked42, checked43, checked44, checked45, checked46, checked47, out48, List.append_assoc]

def out52 : List Schedule := [] ++ (out49.map ([[1], [4], [0, 3, 5], [2], [7], [6]] :: ·) ++
  out50.map ([[1, 4], [0], [3], [5], [2, 7], [6]] :: ·) ++
  out51.map ([[1, 4], [0, 3, 5], [2, 7], [6]] :: ·) ++ [])

theorem checked52 : fastSearch 3 11 [1, 4, 0, 3, 5, 2, 7, 6] = out52 := by
  rewrite [fastSearch_step, next52]
  have terminal : [1, 4, 0, 3, 5, 2, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [4], [0, 3, 5], [2], [7], [6]] = [1, 4, 5, 3, 0, 2, 7, 6] := rfl
  have step1 : afterEvent [[1, 4], [0], [3], [5], [2, 7], [6]] = [4, 1, 0, 3, 5, 7, 2, 6] := rfl
  have step2 : afterEvent [[1, 4], [0, 3, 5], [2, 7], [6]] = [4, 1, 5, 3, 0, 7, 2, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked49, checked50, checked51, out52, List.append_assoc]

def out55 : List Schedule := [] ++ (out48.map ([[1], [0, 4], [3], [5], [2, 6], [7]] :: ·) ++
  out52.map ([[1], [0, 4], [3], [5], [2], [6, 7]] :: ·) ++
  out53.map ([[1], [0], [4], [3], [5], [2, 6, 7]] :: ·) ++
  out54.map ([[1], [0], [4], [3, 5], [2, 6, 7]] :: ·) ++ [])

theorem checked55 : fastSearch 3 12 [1, 0, 4, 3, 5, 2, 6, 7] = out55 := by
  rewrite [fastSearch_step, next55]
  have terminal : [1, 0, 4, 3, 5, 2, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 4], [3], [5], [2, 6], [7]] = [1, 4, 0, 3, 5, 6, 2, 7] := rfl
  have step1 : afterEvent [[1], [0, 4], [3], [5], [2], [6, 7]] = [1, 4, 0, 3, 5, 2, 7, 6] := rfl
  have step2 : afterEvent [[1], [0], [4], [3], [5], [2, 6, 7]] = [1, 0, 4, 3, 5, 7, 6, 2] := rfl
  have step3 : afterEvent [[1], [0], [4], [3, 5], [2, 6, 7]] = [1, 0, 4, 5, 3, 7, 6, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked48, checked52, checked53, checked54, out55, List.append_assoc]

def out62 : List Schedule := [] ++ (out59.map ([[4], [0, 5], [3], [1, 6], [2], [7]] :: ·) ++
  out60.map ([[4], [0, 5], [3], [1], [6], [2, 7]] :: ·) ++
  out61.map ([[4], [0], [5], [3], [1, 6], [2, 7]] :: ·) ++ [])

theorem checked62 : fastSearch 3 10 [4, 0, 5, 3, 1, 6, 2, 7] = out62 := by
  rewrite [fastSearch_step, next62]
  have terminal : [4, 0, 5, 3, 1, 6, 2, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[4], [0, 5], [3], [1, 6], [2], [7]] = [4, 5, 0, 3, 6, 1, 2, 7] := rfl
  have step1 : afterEvent [[4], [0, 5], [3], [1], [6], [2, 7]] = [4, 5, 0, 3, 1, 6, 7, 2] := rfl
  have step2 : afterEvent [[4], [0], [5], [3], [1, 6], [2, 7]] = [4, 0, 5, 3, 6, 1, 7, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked59, checked60, checked61, out62, List.append_assoc]

def out73 : List Schedule := [] ++ (out56.map ([[0, 4, 5], [3], [1], [2], [6], [7]] :: ·) ++
  out57.map ([[0, 4], [5], [3], [1, 2], [6], [7]] :: ·) ++
  out58.map ([[0], [4, 5], [3], [1, 2], [6], [7]] :: ·) ++
  out62.map ([[0, 4], [5], [3], [1], [2, 6], [7]] :: ·) ++
  out63.map ([[0], [4, 5], [3], [1], [2, 6], [7]] :: ·) ++
  out64.map ([[0], [4], [5], [3], [1, 2, 6], [7]] :: ·) ++
  out65.map ([[0, 4, 5], [3], [1, 2, 6], [7]] :: ·) ++
  out66.map ([[0, 4], [5], [3], [1], [2], [6, 7]] :: ·) ++
  out67.map ([[0], [4, 5], [3], [1], [2], [6, 7]] :: ·) ++
  out68.map ([[0], [4], [5], [3], [1, 2], [6, 7]] :: ·) ++
  out69.map ([[0, 4, 5], [3], [1, 2], [6, 7]] :: ·) ++
  out70.map ([[0], [4], [5], [3], [1], [2, 6, 7]] :: ·) ++
  out71.map ([[0, 4, 5], [3], [1], [2, 6, 7]] :: ·) ++
  out72.map ([[0, 4, 5], [3], [1, 2, 6, 7]] :: ·) ++ [])

theorem checked73 : fastSearch 3 11 [0, 4, 5, 3, 1, 2, 6, 7] = out73 := by
  rewrite [fastSearch_step, next73]
  have terminal : [0, 4, 5, 3, 1, 2, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 4, 5], [3], [1], [2], [6], [7]] = [5, 4, 0, 3, 1, 2, 6, 7] := rfl
  have step1 : afterEvent [[0, 4], [5], [3], [1, 2], [6], [7]] = [4, 0, 5, 3, 2, 1, 6, 7] := rfl
  have step2 : afterEvent [[0], [4, 5], [3], [1, 2], [6], [7]] = [0, 5, 4, 3, 2, 1, 6, 7] := rfl
  have step3 : afterEvent [[0, 4], [5], [3], [1], [2, 6], [7]] = [4, 0, 5, 3, 1, 6, 2, 7] := rfl
  have step4 : afterEvent [[0], [4, 5], [3], [1], [2, 6], [7]] = [0, 5, 4, 3, 1, 6, 2, 7] := rfl
  have step5 : afterEvent [[0], [4], [5], [3], [1, 2, 6], [7]] = [0, 4, 5, 3, 6, 2, 1, 7] := rfl
  have step6 : afterEvent [[0, 4, 5], [3], [1, 2, 6], [7]] = [5, 4, 0, 3, 6, 2, 1, 7] := rfl
  have step7 : afterEvent [[0, 4], [5], [3], [1], [2], [6, 7]] = [4, 0, 5, 3, 1, 2, 7, 6] := rfl
  have step8 : afterEvent [[0], [4, 5], [3], [1], [2], [6, 7]] = [0, 5, 4, 3, 1, 2, 7, 6] := rfl
  have step9 : afterEvent [[0], [4], [5], [3], [1, 2], [6, 7]] = [0, 4, 5, 3, 2, 1, 7, 6] := rfl
  have step10 : afterEvent [[0, 4, 5], [3], [1, 2], [6, 7]] = [5, 4, 0, 3, 2, 1, 7, 6] := rfl
  have step11 : afterEvent [[0], [4], [5], [3], [1], [2, 6, 7]] = [0, 4, 5, 3, 1, 7, 6, 2] := rfl
  have step12 : afterEvent [[0, 4, 5], [3], [1], [2, 6, 7]] = [5, 4, 0, 3, 1, 7, 6, 2] := rfl
  have step13 : afterEvent [[0, 4, 5], [3], [1, 2, 6, 7]] = [5, 4, 0, 3, 7, 6, 2, 1] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10, step11, step12, step13]
  simp only [checked56, checked57, checked58, checked62, checked63, checked64, checked65, checked66, checked67, checked68, checked69, checked70, checked71, checked72, out73, List.append_assoc]

def out80 : List Schedule := [] ++ (out62.map ([[4], [0], [1, 3, 5], [6], [2], [7]] :: ·) ++
  out39.map ([[4], [0, 1], [3], [5, 6], [2], [7]] :: ·) ++
  out74.map ([[4], [0, 1, 3, 5, 6], [2], [7]] :: ·) ++
  out41.map ([[4], [0, 1], [3], [5], [6], [2, 7]] :: ·) ++
  out75.map ([[4], [0, 1, 3, 5], [6], [2, 7]] :: ·) ++
  out76.map ([[4], [0], [1], [3], [5, 6], [2, 7]] :: ·) ++
  out77.map ([[4], [0, 1, 3], [5, 6], [2, 7]] :: ·) ++
  out45.map ([[4], [0, 1], [3, 5, 6], [2, 7]] :: ·) ++
  out78.map ([[4], [0], [1, 3, 5, 6], [2, 7]] :: ·) ++
  out79.map ([[4], [0, 1, 3, 5, 6], [2, 7]] :: ·) ++ [])

theorem checked80 : fastSearch 3 11 [4, 0, 1, 3, 5, 6, 2, 7] = out80 := by
  rewrite [fastSearch_step, next80]
  have terminal : [4, 0, 1, 3, 5, 6, 2, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[4], [0], [1, 3, 5], [6], [2], [7]] = [4, 0, 5, 3, 1, 6, 2, 7] := rfl
  have step1 : afterEvent [[4], [0, 1], [3], [5, 6], [2], [7]] = [4, 1, 0, 3, 6, 5, 2, 7] := rfl
  have step2 : afterEvent [[4], [0, 1, 3, 5, 6], [2], [7]] = [4, 6, 5, 3, 1, 0, 2, 7] := rfl
  have step3 : afterEvent [[4], [0, 1], [3], [5], [6], [2, 7]] = [4, 1, 0, 3, 5, 6, 7, 2] := rfl
  have step4 : afterEvent [[4], [0, 1, 3, 5], [6], [2, 7]] = [4, 5, 3, 1, 0, 6, 7, 2] := rfl
  have step5 : afterEvent [[4], [0], [1], [3], [5, 6], [2, 7]] = [4, 0, 1, 3, 6, 5, 7, 2] := rfl
  have step6 : afterEvent [[4], [0, 1, 3], [5, 6], [2, 7]] = [4, 3, 1, 0, 6, 5, 7, 2] := rfl
  have step7 : afterEvent [[4], [0, 1], [3, 5, 6], [2, 7]] = [4, 1, 0, 6, 5, 3, 7, 2] := rfl
  have step8 : afterEvent [[4], [0], [1, 3, 5, 6], [2, 7]] = [4, 0, 6, 5, 3, 1, 7, 2] := rfl
  have step9 : afterEvent [[4], [0, 1, 3, 5, 6], [2, 7]] = [4, 6, 5, 3, 1, 0, 7, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked62, checked39, checked74, checked41, checked75, checked76, checked77, checked45, checked78, checked79, out80, List.append_assoc]

def out84 : List Schedule := [] ++ (out81.map ([[4], [0, 5], [3], [1, 6], [2], [7]] :: ·) ++
  out82.map ([[4], [0, 5], [3], [1], [6], [2, 7]] :: ·) ++
  out83.map ([[4], [0], [5], [3], [1, 6], [2, 7]] :: ·) ++ [])

theorem checked84 : fastSearch 3 11 [4, 0, 5, 3, 1, 6, 2, 7] = out84 := by
  rewrite [fastSearch_step, next84]
  have terminal : [4, 0, 5, 3, 1, 6, 2, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[4], [0, 5], [3], [1, 6], [2], [7]] = [4, 5, 0, 3, 6, 1, 2, 7] := rfl
  have step1 : afterEvent [[4], [0, 5], [3], [1], [6], [2, 7]] = [4, 5, 0, 3, 1, 6, 7, 2] := rfl
  have step2 : afterEvent [[4], [0], [5], [3], [1, 6], [2, 7]] = [4, 0, 5, 3, 6, 1, 7, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked81, checked82, checked83, out84, List.append_assoc]

def out86 : List Schedule := [] ++ (out66.map ([[4], [0], [1, 3, 5], [2], [7], [6]] :: ·) ++
  out50.map ([[4], [0, 1], [3], [5], [2, 7], [6]] :: ·) ++
  out85.map ([[4], [0, 1, 3, 5], [2, 7], [6]] :: ·) ++ [])

theorem checked86 : fastSearch 3 11 [4, 0, 1, 3, 5, 2, 7, 6] = out86 := by
  rewrite [fastSearch_step, next86]
  have terminal : [4, 0, 1, 3, 5, 2, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[4], [0], [1, 3, 5], [2], [7], [6]] = [4, 0, 5, 3, 1, 2, 7, 6] := rfl
  have step1 : afterEvent [[4], [0, 1], [3], [5], [2, 7], [6]] = [4, 1, 0, 3, 5, 7, 2, 6] := rfl
  have step2 : afterEvent [[4], [0, 1, 3, 5], [2, 7], [6]] = [4, 5, 3, 1, 0, 7, 2, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked66, checked50, checked85, out86, List.append_assoc]

def out93 : List Schedule := [] ++ (out73.map ([[0], [4], [1, 3, 5], [2], [6], [7]] :: ·) ++
  out80.map ([[0, 4], [1], [3], [5], [2, 6], [7]] :: ·) ++
  out84.map ([[0, 4], [1, 3, 5], [2, 6], [7]] :: ·) ++
  out86.map ([[0, 4], [1], [3], [5], [2], [6, 7]] :: ·) ++
  out87.map ([[0, 4], [1, 3, 5], [2], [6, 7]] :: ·) ++
  out88.map ([[0], [4], [1], [3], [5], [2, 6, 7]] :: ·) ++
  out89.map ([[0], [4], [1, 3], [5], [2, 6, 7]] :: ·) ++
  out90.map ([[0], [4], [1], [3, 5], [2, 6, 7]] :: ·) ++
  out91.map ([[0], [4], [1, 3, 5], [2, 6, 7]] :: ·) ++
  out92.map ([[0, 4], [1, 3, 5], [2, 6, 7]] :: ·) ++ [])

theorem checked93 : fastSearch 3 12 [0, 4, 1, 3, 5, 2, 6, 7] = out93 := by
  rewrite [fastSearch_step, next93]
  have terminal : [0, 4, 1, 3, 5, 2, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0], [4], [1, 3, 5], [2], [6], [7]] = [0, 4, 5, 3, 1, 2, 6, 7] := rfl
  have step1 : afterEvent [[0, 4], [1], [3], [5], [2, 6], [7]] = [4, 0, 1, 3, 5, 6, 2, 7] := rfl
  have step2 : afterEvent [[0, 4], [1, 3, 5], [2, 6], [7]] = [4, 0, 5, 3, 1, 6, 2, 7] := rfl
  have step3 : afterEvent [[0, 4], [1], [3], [5], [2], [6, 7]] = [4, 0, 1, 3, 5, 2, 7, 6] := rfl
  have step4 : afterEvent [[0, 4], [1, 3, 5], [2], [6, 7]] = [4, 0, 5, 3, 1, 2, 7, 6] := rfl
  have step5 : afterEvent [[0], [4], [1], [3], [5], [2, 6, 7]] = [0, 4, 1, 3, 5, 7, 6, 2] := rfl
  have step6 : afterEvent [[0], [4], [1, 3], [5], [2, 6, 7]] = [0, 4, 3, 1, 5, 7, 6, 2] := rfl
  have step7 : afterEvent [[0], [4], [1], [3, 5], [2, 6, 7]] = [0, 4, 1, 5, 3, 7, 6, 2] := rfl
  have step8 : afterEvent [[0], [4], [1, 3, 5], [2, 6, 7]] = [0, 4, 5, 3, 1, 7, 6, 2] := rfl
  have step9 : afterEvent [[0, 4], [1, 3, 5], [2, 6, 7]] = [4, 0, 5, 3, 1, 7, 6, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked73, checked80, checked84, checked86, checked87, checked88, checked89, checked90, checked91, checked92, out93, List.append_assoc]

def out108 : List Schedule := [] ++ (out94.map ([[1, 4, 6], [3], [0], [2], [5], [7]] :: ·) ++
  out95.map ([[1, 4], [6], [3], [0, 2], [5], [7]] :: ·) ++
  out96.map ([[1], [4, 6], [3], [0, 2], [5], [7]] :: ·) ++
  out97.map ([[1, 4], [6], [3], [0], [2, 5], [7]] :: ·) ++
  out98.map ([[1], [4, 6], [3], [0], [2, 5], [7]] :: ·) ++
  out99.map ([[1], [4], [6], [3], [0, 2, 5], [7]] :: ·) ++
  out100.map ([[1, 4, 6], [3], [0, 2, 5], [7]] :: ·) ++
  out101.map ([[1, 4], [6], [3], [0], [2], [5, 7]] :: ·) ++
  out102.map ([[1], [4, 6], [3], [0], [2], [5, 7]] :: ·) ++
  out103.map ([[1], [4], [6], [3], [0, 2], [5, 7]] :: ·) ++
  out104.map ([[1, 4, 6], [3], [0, 2], [5, 7]] :: ·) ++
  out105.map ([[1], [4], [6], [3], [0], [2, 5, 7]] :: ·) ++
  out106.map ([[1, 4, 6], [3], [0], [2, 5, 7]] :: ·) ++
  out107.map ([[1, 4, 6], [3], [0, 2, 5, 7]] :: ·) ++ [])

theorem checked108 : fastSearch 3 10 [1, 4, 6, 3, 0, 2, 5, 7] = out108 := by
  rewrite [fastSearch_step, next108]
  have terminal : [1, 4, 6, 3, 0, 2, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 4, 6], [3], [0], [2], [5], [7]] = [6, 4, 1, 3, 0, 2, 5, 7] := rfl
  have step1 : afterEvent [[1, 4], [6], [3], [0, 2], [5], [7]] = [4, 1, 6, 3, 2, 0, 5, 7] := rfl
  have step2 : afterEvent [[1], [4, 6], [3], [0, 2], [5], [7]] = [1, 6, 4, 3, 2, 0, 5, 7] := rfl
  have step3 : afterEvent [[1, 4], [6], [3], [0], [2, 5], [7]] = [4, 1, 6, 3, 0, 5, 2, 7] := rfl
  have step4 : afterEvent [[1], [4, 6], [3], [0], [2, 5], [7]] = [1, 6, 4, 3, 0, 5, 2, 7] := rfl
  have step5 : afterEvent [[1], [4], [6], [3], [0, 2, 5], [7]] = [1, 4, 6, 3, 5, 2, 0, 7] := rfl
  have step6 : afterEvent [[1, 4, 6], [3], [0, 2, 5], [7]] = [6, 4, 1, 3, 5, 2, 0, 7] := rfl
  have step7 : afterEvent [[1, 4], [6], [3], [0], [2], [5, 7]] = [4, 1, 6, 3, 0, 2, 7, 5] := rfl
  have step8 : afterEvent [[1], [4, 6], [3], [0], [2], [5, 7]] = [1, 6, 4, 3, 0, 2, 7, 5] := rfl
  have step9 : afterEvent [[1], [4], [6], [3], [0, 2], [5, 7]] = [1, 4, 6, 3, 2, 0, 7, 5] := rfl
  have step10 : afterEvent [[1, 4, 6], [3], [0, 2], [5, 7]] = [6, 4, 1, 3, 2, 0, 7, 5] := rfl
  have step11 : afterEvent [[1], [4], [6], [3], [0], [2, 5, 7]] = [1, 4, 6, 3, 0, 7, 5, 2] := rfl
  have step12 : afterEvent [[1, 4, 6], [3], [0], [2, 5, 7]] = [6, 4, 1, 3, 0, 7, 5, 2] := rfl
  have step13 : afterEvent [[1, 4, 6], [3], [0, 2, 5, 7]] = [6, 4, 1, 3, 7, 5, 2, 0] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10, step11, step12, step13]
  simp only [checked94, checked95, checked96, checked97, checked98, checked99, checked100, checked101, checked102, checked103, checked104, checked105, checked106, checked107, out108, List.append_assoc]

def out117 : List Schedule := [] ++ (out108.map ([[1], [4], [0, 3, 6], [2], [5], [7]] :: ·) ++
  out39.map ([[1, 4], [0], [3], [6], [2, 5], [7]] :: ·) ++
  out109.map ([[1, 4], [0, 3, 6], [2, 5], [7]] :: ·) ++
  out110.map ([[1, 4], [0], [3], [6], [2], [5, 7]] :: ·) ++
  out111.map ([[1, 4], [0, 3, 6], [2], [5, 7]] :: ·) ++
  out112.map ([[1], [4], [0], [3], [6], [2, 5, 7]] :: ·) ++
  out113.map ([[1], [4], [0, 3], [6], [2, 5, 7]] :: ·) ++
  out114.map ([[1], [4], [0], [3, 6], [2, 5, 7]] :: ·) ++
  out115.map ([[1], [4], [0, 3, 6], [2, 5, 7]] :: ·) ++
  out116.map ([[1, 4], [0, 3, 6], [2, 5, 7]] :: ·) ++ [])

theorem checked117 : fastSearch 3 11 [1, 4, 0, 3, 6, 2, 5, 7] = out117 := by
  rewrite [fastSearch_step, next117]
  have terminal : [1, 4, 0, 3, 6, 2, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [4], [0, 3, 6], [2], [5], [7]] = [1, 4, 6, 3, 0, 2, 5, 7] := rfl
  have step1 : afterEvent [[1, 4], [0], [3], [6], [2, 5], [7]] = [4, 1, 0, 3, 6, 5, 2, 7] := rfl
  have step2 : afterEvent [[1, 4], [0, 3, 6], [2, 5], [7]] = [4, 1, 6, 3, 0, 5, 2, 7] := rfl
  have step3 : afterEvent [[1, 4], [0], [3], [6], [2], [5, 7]] = [4, 1, 0, 3, 6, 2, 7, 5] := rfl
  have step4 : afterEvent [[1, 4], [0, 3, 6], [2], [5, 7]] = [4, 1, 6, 3, 0, 2, 7, 5] := rfl
  have step5 : afterEvent [[1], [4], [0], [3], [6], [2, 5, 7]] = [1, 4, 0, 3, 6, 7, 5, 2] := rfl
  have step6 : afterEvent [[1], [4], [0, 3], [6], [2, 5, 7]] = [1, 4, 3, 0, 6, 7, 5, 2] := rfl
  have step7 : afterEvent [[1], [4], [0], [3, 6], [2, 5, 7]] = [1, 4, 0, 6, 3, 7, 5, 2] := rfl
  have step8 : afterEvent [[1], [4], [0, 3, 6], [2, 5, 7]] = [1, 4, 6, 3, 0, 7, 5, 2] := rfl
  have step9 : afterEvent [[1, 4], [0, 3, 6], [2, 5, 7]] = [4, 1, 6, 3, 0, 7, 5, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked108, checked39, checked109, checked110, checked111, checked112, checked113, checked114, checked115, checked116, out117, List.append_assoc]

def out129 : List Schedule := [] ++ (out119.map ([[1], [4], [0, 3, 6], [7], [2], [5]] :: ·) ++
  out120.map ([[1, 4], [0], [3], [6, 7], [2], [5]] :: ·) ++
  out121.map ([[1, 4], [0, 3, 6, 7], [2], [5]] :: ·) ++
  out122.map ([[1, 4], [0], [3], [6], [7], [2, 5]] :: ·) ++
  out123.map ([[1, 4], [0, 3, 6], [7], [2, 5]] :: ·) ++
  out124.map ([[1], [4], [0], [3], [6, 7], [2, 5]] :: ·) ++
  out125.map ([[1, 4], [0, 3], [6, 7], [2, 5]] :: ·) ++
  out126.map ([[1, 4], [0], [3, 6, 7], [2, 5]] :: ·) ++
  out127.map ([[1], [4], [0, 3, 6, 7], [2, 5]] :: ·) ++
  out128.map ([[1, 4], [0, 3, 6, 7], [2, 5]] :: ·) ++ [])

theorem checked129 : fastSearch 3 10 [1, 4, 0, 3, 6, 7, 2, 5] = out129 := by
  rewrite [fastSearch_step, next129]
  have terminal : [1, 4, 0, 3, 6, 7, 2, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [4], [0, 3, 6], [7], [2], [5]] = [1, 4, 6, 3, 0, 7, 2, 5] := rfl
  have step1 : afterEvent [[1, 4], [0], [3], [6, 7], [2], [5]] = [4, 1, 0, 3, 7, 6, 2, 5] := rfl
  have step2 : afterEvent [[1, 4], [0, 3, 6, 7], [2], [5]] = [4, 1, 7, 6, 3, 0, 2, 5] := rfl
  have step3 : afterEvent [[1, 4], [0], [3], [6], [7], [2, 5]] = [4, 1, 0, 3, 6, 7, 5, 2] := rfl
  have step4 : afterEvent [[1, 4], [0, 3, 6], [7], [2, 5]] = [4, 1, 6, 3, 0, 7, 5, 2] := rfl
  have step5 : afterEvent [[1], [4], [0], [3], [6, 7], [2, 5]] = [1, 4, 0, 3, 7, 6, 5, 2] := rfl
  have step6 : afterEvent [[1, 4], [0, 3], [6, 7], [2, 5]] = [4, 1, 3, 0, 7, 6, 5, 2] := rfl
  have step7 : afterEvent [[1, 4], [0], [3, 6, 7], [2, 5]] = [4, 1, 0, 7, 6, 3, 5, 2] := rfl
  have step8 : afterEvent [[1], [4], [0, 3, 6, 7], [2, 5]] = [1, 4, 7, 6, 3, 0, 5, 2] := rfl
  have step9 : afterEvent [[1, 4], [0, 3, 6, 7], [2, 5]] = [4, 1, 7, 6, 3, 0, 5, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked119, checked120, checked121, checked122, checked123, checked124, checked125, checked126, checked127, checked128, out129, List.append_assoc]

def out130 : List Schedule := [] ++ (out129.map ([[1], [0, 4], [3], [6], [2, 7], [5]] :: ·) ++ [])

theorem checked130 : fastSearch 3 11 [1, 0, 4, 3, 6, 2, 7, 5] = out130 := by
  rewrite [fastSearch_step, next130]
  have terminal : [1, 0, 4, 3, 6, 2, 7, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 4], [3], [6], [2, 7], [5]] = [1, 4, 0, 3, 6, 7, 2, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0]
  simp only [checked129, out130, List.append_assoc]

def out131 : List Schedule := [] ++ (out117.map ([[1], [0, 4], [3], [2, 6], [5], [7]] :: ·) ++
  out118.map ([[1], [0, 4], [3], [2], [6], [5, 7]] :: ·) ++
  out130.map ([[1], [0], [4], [3], [2, 6], [5, 7]] :: ·) ++ [])

theorem checked131 : fastSearch 3 12 [1, 0, 4, 3, 2, 6, 5, 7] = out131 := by
  rewrite [fastSearch_step, next131]
  have terminal : [1, 0, 4, 3, 2, 6, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 4], [3], [2, 6], [5], [7]] = [1, 4, 0, 3, 6, 2, 5, 7] := rfl
  have step1 : afterEvent [[1], [0, 4], [3], [2], [6], [5, 7]] = [1, 4, 0, 3, 2, 6, 7, 5] := rfl
  have step2 : afterEvent [[1], [0], [4], [3], [2, 6], [5, 7]] = [1, 0, 4, 3, 6, 2, 7, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked117, checked118, checked130, out131, List.append_assoc]

def out141 : List Schedule := [] ++ (out132.map ([[4], [0], [1, 3, 6], [2], [5], [7]] :: ·) ++
  out39.map ([[4], [0, 1], [3], [6], [2, 5], [7]] :: ·) ++
  out133.map ([[4], [0, 1, 3, 6], [2, 5], [7]] :: ·) ++
  out110.map ([[4], [0, 1], [3], [6], [2], [5, 7]] :: ·) ++
  out134.map ([[4], [0, 1, 3, 6], [2], [5, 7]] :: ·) ++
  out135.map ([[4], [0], [1], [3], [6], [2, 5, 7]] :: ·) ++
  out136.map ([[4], [0], [1, 3], [6], [2, 5, 7]] :: ·) ++
  out137.map ([[4], [0, 1, 3], [6], [2, 5, 7]] :: ·) ++
  out138.map ([[4], [0], [1], [3, 6], [2, 5, 7]] :: ·) ++
  out139.map ([[4], [0], [1, 3, 6], [2, 5, 7]] :: ·) ++
  out140.map ([[4], [0, 1, 3, 6], [2, 5, 7]] :: ·) ++ [])

theorem checked141 : fastSearch 3 11 [4, 0, 1, 3, 6, 2, 5, 7] = out141 := by
  rewrite [fastSearch_step, next141]
  have terminal : [4, 0, 1, 3, 6, 2, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[4], [0], [1, 3, 6], [2], [5], [7]] = [4, 0, 6, 3, 1, 2, 5, 7] := rfl
  have step1 : afterEvent [[4], [0, 1], [3], [6], [2, 5], [7]] = [4, 1, 0, 3, 6, 5, 2, 7] := rfl
  have step2 : afterEvent [[4], [0, 1, 3, 6], [2, 5], [7]] = [4, 6, 3, 1, 0, 5, 2, 7] := rfl
  have step3 : afterEvent [[4], [0, 1], [3], [6], [2], [5, 7]] = [4, 1, 0, 3, 6, 2, 7, 5] := rfl
  have step4 : afterEvent [[4], [0, 1, 3, 6], [2], [5, 7]] = [4, 6, 3, 1, 0, 2, 7, 5] := rfl
  have step5 : afterEvent [[4], [0], [1], [3], [6], [2, 5, 7]] = [4, 0, 1, 3, 6, 7, 5, 2] := rfl
  have step6 : afterEvent [[4], [0], [1, 3], [6], [2, 5, 7]] = [4, 0, 3, 1, 6, 7, 5, 2] := rfl
  have step7 : afterEvent [[4], [0, 1, 3], [6], [2, 5, 7]] = [4, 3, 1, 0, 6, 7, 5, 2] := rfl
  have step8 : afterEvent [[4], [0], [1], [3, 6], [2, 5, 7]] = [4, 0, 1, 6, 3, 7, 5, 2] := rfl
  have step9 : afterEvent [[4], [0], [1, 3, 6], [2, 5, 7]] = [4, 0, 6, 3, 1, 7, 5, 2] := rfl
  have step10 : afterEvent [[4], [0, 1, 3, 6], [2, 5, 7]] = [4, 6, 3, 1, 0, 7, 5, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10]
  simp only [checked132, checked39, checked133, checked110, checked134, checked135, checked136, checked137, checked138, checked139, checked140, out141, List.append_assoc]

def out150 : List Schedule := [] ++ (out143.map ([[0, 4, 6], [3], [1], [2], [7], [5]] :: ·) ++
  out144.map ([[0, 4], [6], [3], [1, 2], [7], [5]] :: ·) ++
  out145.map ([[0], [4, 6], [3], [1, 2], [7], [5]] :: ·) ++
  out146.map ([[0, 4], [6], [3], [1], [2, 7], [5]] :: ·) ++
  out147.map ([[0], [4, 6], [3], [1], [2, 7], [5]] :: ·) ++
  out148.map ([[0], [4], [6], [3], [1, 2, 7], [5]] :: ·) ++
  out149.map ([[0, 4, 6], [3], [1, 2, 7], [5]] :: ·) ++ [])

theorem checked150 : fastSearch 3 10 [0, 4, 6, 3, 1, 2, 7, 5] = out150 := by
  rewrite [fastSearch_step, next150]
  have terminal : [0, 4, 6, 3, 1, 2, 7, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 4, 6], [3], [1], [2], [7], [5]] = [6, 4, 0, 3, 1, 2, 7, 5] := rfl
  have step1 : afterEvent [[0, 4], [6], [3], [1, 2], [7], [5]] = [4, 0, 6, 3, 2, 1, 7, 5] := rfl
  have step2 : afterEvent [[0], [4, 6], [3], [1, 2], [7], [5]] = [0, 6, 4, 3, 2, 1, 7, 5] := rfl
  have step3 : afterEvent [[0, 4], [6], [3], [1], [2, 7], [5]] = [4, 0, 6, 3, 1, 7, 2, 5] := rfl
  have step4 : afterEvent [[0], [4, 6], [3], [1], [2, 7], [5]] = [0, 6, 4, 3, 1, 7, 2, 5] := rfl
  have step5 : afterEvent [[0], [4], [6], [3], [1, 2, 7], [5]] = [0, 4, 6, 3, 7, 2, 1, 5] := rfl
  have step6 : afterEvent [[0, 4, 6], [3], [1, 2, 7], [5]] = [6, 4, 0, 3, 7, 2, 1, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked143, checked144, checked145, checked146, checked147, checked148, checked149, out150, List.append_assoc]

def out157 : List Schedule := [] ++ (out146.map ([[4], [0], [1, 3, 6], [7], [2], [5]] :: ·) ++
  out120.map ([[4], [0, 1], [3], [6, 7], [2], [5]] :: ·) ++
  out151.map ([[4], [0, 1, 3, 6, 7], [2], [5]] :: ·) ++
  out122.map ([[4], [0, 1], [3], [6], [7], [2, 5]] :: ·) ++
  out152.map ([[4], [0, 1, 3, 6], [7], [2, 5]] :: ·) ++
  out153.map ([[4], [0], [1], [3], [6, 7], [2, 5]] :: ·) ++
  out154.map ([[4], [0, 1, 3], [6, 7], [2, 5]] :: ·) ++
  out126.map ([[4], [0, 1], [3, 6, 7], [2, 5]] :: ·) ++
  out155.map ([[4], [0], [1, 3, 6, 7], [2, 5]] :: ·) ++
  out156.map ([[4], [0, 1, 3, 6, 7], [2, 5]] :: ·) ++ [])

theorem checked157 : fastSearch 3 10 [4, 0, 1, 3, 6, 7, 2, 5] = out157 := by
  rewrite [fastSearch_step, next157]
  have terminal : [4, 0, 1, 3, 6, 7, 2, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[4], [0], [1, 3, 6], [7], [2], [5]] = [4, 0, 6, 3, 1, 7, 2, 5] := rfl
  have step1 : afterEvent [[4], [0, 1], [3], [6, 7], [2], [5]] = [4, 1, 0, 3, 7, 6, 2, 5] := rfl
  have step2 : afterEvent [[4], [0, 1, 3, 6, 7], [2], [5]] = [4, 7, 6, 3, 1, 0, 2, 5] := rfl
  have step3 : afterEvent [[4], [0, 1], [3], [6], [7], [2, 5]] = [4, 1, 0, 3, 6, 7, 5, 2] := rfl
  have step4 : afterEvent [[4], [0, 1, 3, 6], [7], [2, 5]] = [4, 6, 3, 1, 0, 7, 5, 2] := rfl
  have step5 : afterEvent [[4], [0], [1], [3], [6, 7], [2, 5]] = [4, 0, 1, 3, 7, 6, 5, 2] := rfl
  have step6 : afterEvent [[4], [0, 1, 3], [6, 7], [2, 5]] = [4, 3, 1, 0, 7, 6, 5, 2] := rfl
  have step7 : afterEvent [[4], [0, 1], [3, 6, 7], [2, 5]] = [4, 1, 0, 7, 6, 3, 5, 2] := rfl
  have step8 : afterEvent [[4], [0], [1, 3, 6, 7], [2, 5]] = [4, 0, 7, 6, 3, 1, 5, 2] := rfl
  have step9 : afterEvent [[4], [0, 1, 3, 6, 7], [2, 5]] = [4, 7, 6, 3, 1, 0, 5, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked146, checked120, checked151, checked122, checked152, checked153, checked154, checked126, checked155, checked156, out157, List.append_assoc]

def out159 : List Schedule := [] ++ (out150.map ([[0], [4], [1, 3, 6], [2], [7], [5]] :: ·) ++
  out157.map ([[0, 4], [1], [3], [6], [2, 7], [5]] :: ·) ++
  out158.map ([[0, 4], [1, 3, 6], [2, 7], [5]] :: ·) ++ [])

theorem checked159 : fastSearch 3 11 [0, 4, 1, 3, 6, 2, 7, 5] = out159 := by
  rewrite [fastSearch_step, next159]
  have terminal : [0, 4, 1, 3, 6, 2, 7, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0], [4], [1, 3, 6], [2], [7], [5]] = [0, 4, 6, 3, 1, 2, 7, 5] := rfl
  have step1 : afterEvent [[0, 4], [1], [3], [6], [2, 7], [5]] = [4, 0, 1, 3, 6, 7, 2, 5] := rfl
  have step2 : afterEvent [[0, 4], [1, 3, 6], [2, 7], [5]] = [4, 0, 6, 3, 1, 7, 2, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked150, checked157, checked158, out159, List.append_assoc]

def out161 : List Schedule := [] ++ (out141.map ([[0, 4], [1], [3], [2, 6], [5], [7]] :: ·) ++
  out142.map ([[0, 4], [1], [3], [2], [6], [5, 7]] :: ·) ++
  out159.map ([[0], [4], [1], [3], [2, 6], [5, 7]] :: ·) ++
  out160.map ([[0, 4], [1, 3], [2, 6], [5, 7]] :: ·) ++ [])

theorem checked161 : fastSearch 3 12 [0, 4, 1, 3, 2, 6, 5, 7] = out161 := by
  rewrite [fastSearch_step, next161]
  have terminal : [0, 4, 1, 3, 2, 6, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 4], [1], [3], [2, 6], [5], [7]] = [4, 0, 1, 3, 6, 2, 5, 7] := rfl
  have step1 : afterEvent [[0, 4], [1], [3], [2], [6], [5, 7]] = [4, 0, 1, 3, 2, 6, 7, 5] := rfl
  have step2 : afterEvent [[0], [4], [1], [3], [2, 6], [5, 7]] = [0, 4, 1, 3, 6, 2, 7, 5] := rfl
  have step3 : afterEvent [[0, 4], [1, 3], [2, 6], [5, 7]] = [4, 0, 3, 1, 6, 2, 7, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked141, checked142, checked159, checked160, out161, List.append_assoc]

def out166 : List Schedule := [] ++ (out165.map ([[0], [4], [1, 3, 6], [5], [7], [2]] :: ·) ++
  out135.map ([[0, 4], [1], [3], [6], [5, 7], [2]] :: ·) ++
  out139.map ([[0, 4], [1, 3, 6], [5, 7], [2]] :: ·) ++ [])

theorem checked166 : fastSearch 3 11 [0, 4, 1, 3, 6, 5, 7, 2] = out166 := by
  rewrite [fastSearch_step, next166]
  have terminal : [0, 4, 1, 3, 6, 5, 7, 2] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0], [4], [1, 3, 6], [5], [7], [2]] = [0, 4, 6, 3, 1, 5, 7, 2] := rfl
  have step1 : afterEvent [[0, 4], [1], [3], [6], [5, 7], [2]] = [4, 0, 1, 3, 6, 7, 5, 2] := rfl
  have step2 : afterEvent [[0, 4], [1, 3, 6], [5, 7], [2]] = [4, 0, 6, 3, 1, 7, 5, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked165, checked135, checked139, out166, List.append_assoc]

def out167 : List Schedule := [] ++ (out162.map ([[0, 1, 4], [3], [6], [5], [2], [7]] :: ·) ++
  out163.map ([[0, 1, 4], [3, 6], [5], [2], [7]] :: ·) ++
  out164.map ([[0, 1], [4], [3], [6], [5], [2, 7]] :: ·) ++
  out166.map ([[0], [1, 4], [3], [6], [5], [2, 7]] :: ·) ++ [])

theorem checked167 : fastSearch 3 12 [0, 1, 4, 3, 6, 5, 2, 7] = out167 := by
  rewrite [fastSearch_step, next167]
  have terminal : [0, 1, 4, 3, 6, 5, 2, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 1, 4], [3], [6], [5], [2], [7]] = [4, 1, 0, 3, 6, 5, 2, 7] := rfl
  have step1 : afterEvent [[0, 1, 4], [3, 6], [5], [2], [7]] = [4, 1, 0, 6, 3, 5, 2, 7] := rfl
  have step2 : afterEvent [[0, 1], [4], [3], [6], [5], [2, 7]] = [1, 0, 4, 3, 6, 5, 7, 2] := rfl
  have step3 : afterEvent [[0], [1, 4], [3], [6], [5], [2, 7]] = [0, 4, 1, 3, 6, 5, 7, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked162, checked163, checked164, checked166, out167, List.append_assoc]

def out173 : List Schedule := [] ++ (out169.map ([[1, 4], [0], [3], [2, 7], [5], [6]] :: ·) ++
  out170.map ([[1, 4], [0], [3], [2], [7], [5, 6]] :: ·) ++
  out171.map ([[1], [4], [0], [3], [2, 7], [5, 6]] :: ·) ++
  out172.map ([[1, 4], [0, 3], [2, 7], [5, 6]] :: ·) ++ [])

theorem checked173 : fastSearch 3 11 [1, 4, 0, 3, 2, 7, 5, 6] = out173 := by
  rewrite [fastSearch_step, next173]
  have terminal : [1, 4, 0, 3, 2, 7, 5, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 4], [0], [3], [2, 7], [5], [6]] = [4, 1, 0, 3, 7, 2, 5, 6] := rfl
  have step1 : afterEvent [[1, 4], [0], [3], [2], [7], [5, 6]] = [4, 1, 0, 3, 2, 7, 6, 5] := rfl
  have step2 : afterEvent [[1], [4], [0], [3], [2, 7], [5, 6]] = [1, 4, 0, 3, 7, 2, 6, 5] := rfl
  have step3 : afterEvent [[1, 4], [0, 3], [2, 7], [5, 6]] = [4, 1, 3, 0, 7, 2, 6, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked169, checked170, checked171, checked172, out173, List.append_assoc]

def out175 : List Schedule := [] ++ (out52.map ([[1], [0, 4], [3], [2, 5], [7], [6]] :: ·) ++
  out173.map ([[1], [0, 4], [3], [2], [5, 7], [6]] :: ·) ++
  out174.map ([[1], [0], [4], [3], [2, 5, 7], [6]] :: ·) ++ [])

theorem checked175 : fastSearch 3 12 [1, 0, 4, 3, 2, 5, 7, 6] = out175 := by
  rewrite [fastSearch_step, next175]
  have terminal : [1, 0, 4, 3, 2, 5, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 4], [3], [2, 5], [7], [6]] = [1, 4, 0, 3, 5, 2, 7, 6] := rfl
  have step1 : afterEvent [[1], [0, 4], [3], [2], [5, 7], [6]] = [1, 4, 0, 3, 2, 7, 5, 6] := rfl
  have step2 : afterEvent [[1], [0], [4], [3], [2, 5, 7], [6]] = [1, 0, 4, 3, 7, 5, 2, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked52, checked173, checked174, out175, List.append_assoc]

def out178 : List Schedule := [] ++ (out169.map ([[4], [0, 1], [3], [2, 7], [5], [6]] :: ·) ++
  out170.map ([[4], [0, 1], [3], [2], [7], [5, 6]] :: ·) ++
  out176.map ([[4], [0], [1], [3], [2, 7], [5, 6]] :: ·) ++
  out177.map ([[4], [0, 1, 3], [2, 7], [5, 6]] :: ·) ++ [])

theorem checked178 : fastSearch 3 11 [4, 0, 1, 3, 2, 7, 5, 6] = out178 := by
  rewrite [fastSearch_step, next178]
  have terminal : [4, 0, 1, 3, 2, 7, 5, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[4], [0, 1], [3], [2, 7], [5], [6]] = [4, 1, 0, 3, 7, 2, 5, 6] := rfl
  have step1 : afterEvent [[4], [0, 1], [3], [2], [7], [5, 6]] = [4, 1, 0, 3, 2, 7, 6, 5] := rfl
  have step2 : afterEvent [[4], [0], [1], [3], [2, 7], [5, 6]] = [4, 0, 1, 3, 7, 2, 6, 5] := rfl
  have step3 : afterEvent [[4], [0, 1, 3], [2, 7], [5, 6]] = [4, 3, 1, 0, 7, 2, 6, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked169, checked170, checked176, checked177, out178, List.append_assoc]

def out182 : List Schedule := [] ++ (out179.map ([[0], [4], [1, 3, 7], [5], [2], [6]] :: ·) ++
  out180.map ([[0, 4], [1], [3], [7], [5], [2, 6]] :: ·) ++
  out181.map ([[0, 4], [1, 3, 7], [5], [2, 6]] :: ·) ++ [])

theorem checked182 : fastSearch 3 11 [0, 4, 1, 3, 7, 5, 2, 6] = out182 := by
  rewrite [fastSearch_step, next182]
  have terminal : [0, 4, 1, 3, 7, 5, 2, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0], [4], [1, 3, 7], [5], [2], [6]] = [0, 4, 7, 3, 1, 5, 2, 6] := rfl
  have step1 : afterEvent [[0, 4], [1], [3], [7], [5], [2, 6]] = [4, 0, 1, 3, 7, 5, 6, 2] := rfl
  have step2 : afterEvent [[0, 4], [1, 3, 7], [5], [2, 6]] = [4, 0, 7, 3, 1, 5, 6, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked179, checked180, checked181, out182, List.append_assoc]

def out184 : List Schedule := [] ++ (out86.map ([[0, 4], [1], [3], [2, 5], [7], [6]] :: ·) ++
  out178.map ([[0, 4], [1], [3], [2], [5, 7], [6]] :: ·) ++
  out182.map ([[0], [4], [1], [3], [2, 5, 7], [6]] :: ·) ++
  out183.map ([[0], [4], [1, 3], [2, 5, 7], [6]] :: ·) ++ [])

theorem checked184 : fastSearch 3 12 [0, 4, 1, 3, 2, 5, 7, 6] = out184 := by
  rewrite [fastSearch_step, next184]
  have terminal : [0, 4, 1, 3, 2, 5, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 4], [1], [3], [2, 5], [7], [6]] = [4, 0, 1, 3, 5, 2, 7, 6] := rfl
  have step1 : afterEvent [[0, 4], [1], [3], [2], [5, 7], [6]] = [4, 0, 1, 3, 2, 7, 5, 6] := rfl
  have step2 : afterEvent [[0], [4], [1], [3], [2, 5, 7], [6]] = [0, 4, 1, 3, 7, 5, 2, 6] := rfl
  have step3 : afterEvent [[0], [4], [1, 3], [2, 5, 7], [6]] = [0, 4, 3, 1, 7, 5, 2, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked86, checked178, checked182, checked183, out184, List.append_assoc]

def out191 : List Schedule := [] ++ (out187.map ([[1], [0, 4], [3], [5, 7], [2], [6]] :: ·) ++
  out188.map ([[1], [0, 4], [3], [5], [7], [2, 6]] :: ·) ++
  out189.map ([[1], [0], [4], [3], [5, 7], [2, 6]] :: ·) ++
  out190.map ([[1], [0, 4], [3, 5, 7], [2, 6]] :: ·) ++ [])

theorem checked191 : fastSearch 3 11 [1, 0, 4, 3, 5, 7, 2, 6] = out191 := by
  rewrite [fastSearch_step, next191]
  have terminal : [1, 0, 4, 3, 5, 7, 2, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 4], [3], [5, 7], [2], [6]] = [1, 4, 0, 3, 7, 5, 2, 6] := rfl
  have step1 : afterEvent [[1], [0, 4], [3], [5], [7], [2, 6]] = [1, 4, 0, 3, 5, 7, 6, 2] := rfl
  have step2 : afterEvent [[1], [0], [4], [3], [5, 7], [2, 6]] = [1, 0, 4, 3, 7, 5, 6, 2] := rfl
  have step3 : afterEvent [[1], [0, 4], [3, 5, 7], [2, 6]] = [1, 4, 0, 7, 5, 3, 6, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked187, checked188, checked189, checked190, out191, List.append_assoc]

def out202 : List Schedule := [] ++ (out192.map ([[0], [4], [1, 3, 5], [7], [2], [6]] :: ·) ++
  out193.map ([[0, 4], [1], [3], [5, 7], [2], [6]] :: ·) ++
  out194.map ([[0, 4], [1, 3, 5, 7], [2], [6]] :: ·) ++
  out195.map ([[0, 4], [1], [3], [5], [7], [2, 6]] :: ·) ++
  out196.map ([[0, 4], [1, 3, 5], [7], [2, 6]] :: ·) ++
  out197.map ([[0], [4], [1], [3], [5, 7], [2, 6]] :: ·) ++
  out198.map ([[0, 4], [1, 3], [5, 7], [2, 6]] :: ·) ++
  out199.map ([[0, 4], [1], [3, 5, 7], [2, 6]] :: ·) ++
  out200.map ([[0], [4], [1, 3, 5, 7], [2, 6]] :: ·) ++
  out201.map ([[0, 4], [1, 3, 5, 7], [2, 6]] :: ·) ++ [])

theorem checked202 : fastSearch 3 11 [0, 4, 1, 3, 5, 7, 2, 6] = out202 := by
  rewrite [fastSearch_step, next202]
  have terminal : [0, 4, 1, 3, 5, 7, 2, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0], [4], [1, 3, 5], [7], [2], [6]] = [0, 4, 5, 3, 1, 7, 2, 6] := rfl
  have step1 : afterEvent [[0, 4], [1], [3], [5, 7], [2], [6]] = [4, 0, 1, 3, 7, 5, 2, 6] := rfl
  have step2 : afterEvent [[0, 4], [1, 3, 5, 7], [2], [6]] = [4, 0, 7, 5, 3, 1, 2, 6] := rfl
  have step3 : afterEvent [[0, 4], [1], [3], [5], [7], [2, 6]] = [4, 0, 1, 3, 5, 7, 6, 2] := rfl
  have step4 : afterEvent [[0, 4], [1, 3, 5], [7], [2, 6]] = [4, 0, 5, 3, 1, 7, 6, 2] := rfl
  have step5 : afterEvent [[0], [4], [1], [3], [5, 7], [2, 6]] = [0, 4, 1, 3, 7, 5, 6, 2] := rfl
  have step6 : afterEvent [[0, 4], [1, 3], [5, 7], [2, 6]] = [4, 0, 3, 1, 7, 5, 6, 2] := rfl
  have step7 : afterEvent [[0, 4], [1], [3, 5, 7], [2, 6]] = [4, 0, 1, 7, 5, 3, 6, 2] := rfl
  have step8 : afterEvent [[0], [4], [1, 3, 5, 7], [2, 6]] = [0, 4, 7, 5, 3, 1, 6, 2] := rfl
  have step9 : afterEvent [[0, 4], [1, 3, 5, 7], [2, 6]] = [4, 0, 7, 5, 3, 1, 6, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked192, checked193, checked194, checked195, checked196, checked197, checked198, checked199, checked200, checked201, out202, List.append_assoc]

def out203 : List Schedule := [] ++ (out185.map ([[0, 1, 4], [3], [5], [2], [7], [6]] :: ·) ++
  out186.map ([[0, 1, 4], [3, 5], [2], [7], [6]] :: ·) ++
  out191.map ([[0, 1], [4], [3], [5], [2, 7], [6]] :: ·) ++
  out202.map ([[0], [1, 4], [3], [5], [2, 7], [6]] :: ·) ++ [])

theorem checked203 : fastSearch 3 12 [0, 1, 4, 3, 5, 2, 7, 6] = out203 := by
  rewrite [fastSearch_step, next203]
  have terminal : [0, 1, 4, 3, 5, 2, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 1, 4], [3], [5], [2], [7], [6]] = [4, 1, 0, 3, 5, 2, 7, 6] := rfl
  have step1 : afterEvent [[0, 1, 4], [3, 5], [2], [7], [6]] = [4, 1, 0, 5, 3, 2, 7, 6] := rfl
  have step2 : afterEvent [[0, 1], [4], [3], [5], [2, 7], [6]] = [1, 0, 4, 3, 5, 7, 2, 6] := rfl
  have step3 : afterEvent [[0], [1, 4], [3], [5], [2, 7], [6]] = [0, 4, 1, 3, 5, 7, 2, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked185, checked186, checked191, checked202, out203, List.append_assoc]

def out210 : List Schedule := [] ++ (out207.map ([[0], [4], [1, 3, 7], [2], [6], [5]] :: ·) ++
  out208.map ([[0, 4], [1], [3], [7], [2, 6], [5]] :: ·) ++
  out209.map ([[0, 4], [1, 3, 7], [2, 6], [5]] :: ·) ++ [])

theorem checked210 : fastSearch 3 11 [0, 4, 1, 3, 7, 2, 6, 5] = out210 := by
  rewrite [fastSearch_step, next210]
  have terminal : [0, 4, 1, 3, 7, 2, 6, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0], [4], [1, 3, 7], [2], [6], [5]] = [0, 4, 7, 3, 1, 2, 6, 5] := rfl
  have step1 : afterEvent [[0, 4], [1], [3], [7], [2, 6], [5]] = [4, 0, 1, 3, 7, 6, 2, 5] := rfl
  have step2 : afterEvent [[0, 4], [1, 3, 7], [2, 6], [5]] = [4, 0, 7, 3, 1, 6, 2, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked207, checked208, checked209, out210, List.append_assoc]

def out211 : List Schedule := [] ++ (out205.map ([[0, 1, 4], [3], [2], [7], [6], [5]] :: ·) ++
  out206.map ([[0, 1], [4], [3], [2, 7], [6], [5]] :: ·) ++
  out210.map ([[0], [1, 4], [3], [2, 7], [6], [5]] :: ·) ++ [])

theorem checked211 : fastSearch 3 12 [0, 1, 4, 3, 2, 7, 6, 5] = out211 := by
  rewrite [fastSearch_step, next211]
  have terminal : [0, 1, 4, 3, 2, 7, 6, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 1, 4], [3], [2], [7], [6], [5]] = [4, 1, 0, 3, 2, 7, 6, 5] := rfl
  have step1 : afterEvent [[0, 1], [4], [3], [2, 7], [6], [5]] = [1, 0, 4, 3, 7, 2, 6, 5] := rfl
  have step2 : afterEvent [[0], [1, 4], [3], [2, 7], [6], [5]] = [0, 4, 1, 3, 7, 2, 6, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked205, checked206, checked210, out211, List.append_assoc]

def out214 : List Schedule := [] ++ (out37.map ([[0, 1, 4], [3], [2], [5], [6], [7]] :: ·) ++
  out55.map ([[0, 1], [4], [3], [2, 5], [6], [7]] :: ·) ++
  out93.map ([[0], [1, 4], [3], [2, 5], [6], [7]] :: ·) ++
  out131.map ([[0, 1], [4], [3], [2], [5, 6], [7]] :: ·) ++
  out161.map ([[0], [1, 4], [3], [2], [5, 6], [7]] :: ·) ++
  out167.map ([[0], [1], [4], [3], [2, 5, 6], [7]] :: ·) ++
  out168.map ([[0, 1, 4], [3], [2, 5, 6], [7]] :: ·) ++
  out175.map ([[0, 1], [4], [3], [2], [5], [6, 7]] :: ·) ++
  out184.map ([[0], [1, 4], [3], [2], [5], [6, 7]] :: ·) ++
  out203.map ([[0], [1], [4], [3], [2, 5], [6, 7]] :: ·) ++
  out204.map ([[0, 1, 4], [3], [2, 5], [6, 7]] :: ·) ++
  out211.map ([[0], [1], [4], [3], [2], [5, 6, 7]] :: ·) ++
  out212.map ([[0, 1, 4], [3], [2], [5, 6, 7]] :: ·) ++
  out213.map ([[0, 1, 4], [3], [2, 5, 6, 7]] :: ·) ++ [])

theorem checked214 : fastSearch 3 13 [0, 1, 4, 3, 2, 5, 6, 7] = out214 := by
  rewrite [fastSearch_step, next214]
  have terminal : [0, 1, 4, 3, 2, 5, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 1, 4], [3], [2], [5], [6], [7]] = [4, 1, 0, 3, 2, 5, 6, 7] := rfl
  have step1 : afterEvent [[0, 1], [4], [3], [2, 5], [6], [7]] = [1, 0, 4, 3, 5, 2, 6, 7] := rfl
  have step2 : afterEvent [[0], [1, 4], [3], [2, 5], [6], [7]] = [0, 4, 1, 3, 5, 2, 6, 7] := rfl
  have step3 : afterEvent [[0, 1], [4], [3], [2], [5, 6], [7]] = [1, 0, 4, 3, 2, 6, 5, 7] := rfl
  have step4 : afterEvent [[0], [1, 4], [3], [2], [5, 6], [7]] = [0, 4, 1, 3, 2, 6, 5, 7] := rfl
  have step5 : afterEvent [[0], [1], [4], [3], [2, 5, 6], [7]] = [0, 1, 4, 3, 6, 5, 2, 7] := rfl
  have step6 : afterEvent [[0, 1, 4], [3], [2, 5, 6], [7]] = [4, 1, 0, 3, 6, 5, 2, 7] := rfl
  have step7 : afterEvent [[0, 1], [4], [3], [2], [5], [6, 7]] = [1, 0, 4, 3, 2, 5, 7, 6] := rfl
  have step8 : afterEvent [[0], [1, 4], [3], [2], [5], [6, 7]] = [0, 4, 1, 3, 2, 5, 7, 6] := rfl
  have step9 : afterEvent [[0], [1], [4], [3], [2, 5], [6, 7]] = [0, 1, 4, 3, 5, 2, 7, 6] := rfl
  have step10 : afterEvent [[0, 1, 4], [3], [2, 5], [6, 7]] = [4, 1, 0, 3, 5, 2, 7, 6] := rfl
  have step11 : afterEvent [[0], [1], [4], [3], [2], [5, 6, 7]] = [0, 1, 4, 3, 2, 7, 6, 5] := rfl
  have step12 : afterEvent [[0, 1, 4], [3], [2], [5, 6, 7]] = [4, 1, 0, 3, 2, 7, 6, 5] := rfl
  have step13 : afterEvent [[0, 1, 4], [3], [2, 5, 6, 7]] = [4, 1, 0, 3, 7, 6, 5, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10, step11, step12, step13]
  simp only [checked37, checked55, checked93, checked131, checked161, checked167, checked168, checked175, checked184, checked203, checked204, checked211, checked212, checked213, out214, List.append_assoc]

def out226 : List Schedule := [] ++ (out216.map ([[1], [5], [0, 3, 4], [2], [6], [7]] :: ·) ++
  out217.map ([[1, 5], [0], [3], [4], [2, 6], [7]] :: ·) ++
  out218.map ([[1, 5], [0, 3, 4], [2, 6], [7]] :: ·) ++
  out219.map ([[1, 5], [0], [3], [4], [2], [6, 7]] :: ·) ++
  out220.map ([[1, 5], [0, 3, 4], [2], [6, 7]] :: ·) ++
  out221.map ([[1], [5], [0], [3], [4], [2, 6, 7]] :: ·) ++
  out222.map ([[1], [5], [0, 3], [4], [2, 6, 7]] :: ·) ++
  out223.map ([[1], [5], [0], [3, 4], [2, 6, 7]] :: ·) ++
  out224.map ([[1], [5], [0, 3, 4], [2, 6, 7]] :: ·) ++
  out225.map ([[1, 5], [0, 3, 4], [2, 6, 7]] :: ·) ++ [])

theorem checked226 : fastSearch 3 11 [1, 5, 0, 3, 4, 2, 6, 7] = out226 := by
  rewrite [fastSearch_step, next226]
  have terminal : [1, 5, 0, 3, 4, 2, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [5], [0, 3, 4], [2], [6], [7]] = [1, 5, 4, 3, 0, 2, 6, 7] := rfl
  have step1 : afterEvent [[1, 5], [0], [3], [4], [2, 6], [7]] = [5, 1, 0, 3, 4, 6, 2, 7] := rfl
  have step2 : afterEvent [[1, 5], [0, 3, 4], [2, 6], [7]] = [5, 1, 4, 3, 0, 6, 2, 7] := rfl
  have step3 : afterEvent [[1, 5], [0], [3], [4], [2], [6, 7]] = [5, 1, 0, 3, 4, 2, 7, 6] := rfl
  have step4 : afterEvent [[1, 5], [0, 3, 4], [2], [6, 7]] = [5, 1, 4, 3, 0, 2, 7, 6] := rfl
  have step5 : afterEvent [[1], [5], [0], [3], [4], [2, 6, 7]] = [1, 5, 0, 3, 4, 7, 6, 2] := rfl
  have step6 : afterEvent [[1], [5], [0, 3], [4], [2, 6, 7]] = [1, 5, 3, 0, 4, 7, 6, 2] := rfl
  have step7 : afterEvent [[1], [5], [0], [3, 4], [2, 6, 7]] = [1, 5, 0, 4, 3, 7, 6, 2] := rfl
  have step8 : afterEvent [[1], [5], [0, 3, 4], [2, 6, 7]] = [1, 5, 4, 3, 0, 7, 6, 2] := rfl
  have step9 : afterEvent [[1, 5], [0, 3, 4], [2, 6, 7]] = [5, 1, 4, 3, 0, 7, 6, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked216, checked217, checked218, checked219, checked220, checked221, checked222, checked223, checked224, checked225, out226, List.append_assoc]

def out232 : List Schedule := [] ++ (out229.map ([[1], [5], [0, 3, 6], [2], [7], [4]] :: ·) ++
  out230.map ([[1, 5], [0], [3], [6], [2, 7], [4]] :: ·) ++
  out231.map ([[1, 5], [0, 3, 6], [2, 7], [4]] :: ·) ++ [])

theorem checked232 : fastSearch 3 10 [1, 5, 0, 3, 6, 2, 7, 4] = out232 := by
  rewrite [fastSearch_step, next232]
  have terminal : [1, 5, 0, 3, 6, 2, 7, 4] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [5], [0, 3, 6], [2], [7], [4]] = [1, 5, 6, 3, 0, 2, 7, 4] := rfl
  have step1 : afterEvent [[1, 5], [0], [3], [6], [2, 7], [4]] = [5, 1, 0, 3, 6, 7, 2, 4] := rfl
  have step2 : afterEvent [[1, 5], [0, 3, 6], [2, 7], [4]] = [5, 1, 6, 3, 0, 7, 2, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked229, checked230, checked231, out232, List.append_assoc]

def out234 : List Schedule := [] ++ (out227.map ([[1, 5], [0], [3], [2, 6], [4], [7]] :: ·) ++
  out228.map ([[1, 5], [0], [3], [2], [6], [4, 7]] :: ·) ++
  out232.map ([[1], [5], [0], [3], [2, 6], [4, 7]] :: ·) ++
  out233.map ([[1, 5], [0, 3], [2, 6], [4, 7]] :: ·) ++ [])

theorem checked234 : fastSearch 3 11 [1, 5, 0, 3, 2, 6, 4, 7] = out234 := by
  rewrite [fastSearch_step, next234]
  have terminal : [1, 5, 0, 3, 2, 6, 4, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 5], [0], [3], [2, 6], [4], [7]] = [5, 1, 0, 3, 6, 2, 4, 7] := rfl
  have step1 : afterEvent [[1, 5], [0], [3], [2], [6], [4, 7]] = [5, 1, 0, 3, 2, 6, 7, 4] := rfl
  have step2 : afterEvent [[1], [5], [0], [3], [2, 6], [4, 7]] = [1, 5, 0, 3, 6, 2, 7, 4] := rfl
  have step3 : afterEvent [[1, 5], [0, 3], [2, 6], [4, 7]] = [5, 1, 3, 0, 6, 2, 7, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked227, checked228, checked232, checked233, out234, List.append_assoc]

def out239 : List Schedule := [] ++ (out219.map ([[1, 5], [0], [3], [2, 4], [7], [6]] :: ·) ++
  out236.map ([[1, 5], [0], [3], [2], [4, 7], [6]] :: ·) ++
  out237.map ([[1], [5], [0], [3], [2, 4, 7], [6]] :: ·) ++
  out238.map ([[1], [5], [0, 3], [2, 4, 7], [6]] :: ·) ++ [])

theorem checked239 : fastSearch 3 11 [1, 5, 0, 3, 2, 4, 7, 6] = out239 := by
  rewrite [fastSearch_step, next239]
  have terminal : [1, 5, 0, 3, 2, 4, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 5], [0], [3], [2, 4], [7], [6]] = [5, 1, 0, 3, 4, 2, 7, 6] := rfl
  have step1 : afterEvent [[1, 5], [0], [3], [2], [4, 7], [6]] = [5, 1, 0, 3, 2, 7, 4, 6] := rfl
  have step2 : afterEvent [[1], [5], [0], [3], [2, 4, 7], [6]] = [1, 5, 0, 3, 7, 4, 2, 6] := rfl
  have step3 : afterEvent [[1], [5], [0, 3], [2, 4, 7], [6]] = [1, 5, 3, 0, 7, 4, 2, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked219, checked236, checked237, checked238, out239, List.append_assoc]

def out242 : List Schedule := [] ++ (out226.map ([[1], [0, 5], [3], [2, 4], [6], [7]] :: ·) ++
  out234.map ([[1], [0, 5], [3], [2], [4, 6], [7]] :: ·) ++
  out235.map ([[1], [0], [5], [3], [2, 4, 6], [7]] :: ·) ++
  out239.map ([[1], [0, 5], [3], [2], [4], [6, 7]] :: ·) ++
  out240.map ([[1], [0], [5], [3], [2, 4], [6, 7]] :: ·) ++
  out241.map ([[1], [0], [5], [3], [2], [4, 6, 7]] :: ·) ++ [])

theorem checked242 : fastSearch 3 12 [1, 0, 5, 3, 2, 4, 6, 7] = out242 := by
  rewrite [fastSearch_step, next242]
  have terminal : [1, 0, 5, 3, 2, 4, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 5], [3], [2, 4], [6], [7]] = [1, 5, 0, 3, 4, 2, 6, 7] := rfl
  have step1 : afterEvent [[1], [0, 5], [3], [2], [4, 6], [7]] = [1, 5, 0, 3, 2, 6, 4, 7] := rfl
  have step2 : afterEvent [[1], [0], [5], [3], [2, 4, 6], [7]] = [1, 0, 5, 3, 6, 4, 2, 7] := rfl
  have step3 : afterEvent [[1], [0, 5], [3], [2], [4], [6, 7]] = [1, 5, 0, 3, 2, 4, 7, 6] := rfl
  have step4 : afterEvent [[1], [0], [5], [3], [2, 4], [6, 7]] = [1, 0, 5, 3, 4, 2, 7, 6] := rfl
  have step5 : afterEvent [[1], [0], [5], [3], [2], [4, 6, 7]] = [1, 0, 5, 3, 2, 7, 6, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5]
  simp only [checked226, checked234, checked235, checked239, checked240, checked241, out242, List.append_assoc]

def out255 : List Schedule := [] ++ (out245.map ([[1], [5], [2, 3, 6], [0], [4], [7]] :: ·) ++
  out246.map ([[1, 5], [2], [3], [6], [0, 4], [7]] :: ·) ++
  out247.map ([[1, 5], [2, 3, 6], [0, 4], [7]] :: ·) ++
  out248.map ([[1, 5], [2], [3], [6], [0], [4, 7]] :: ·) ++
  out249.map ([[1, 5], [2, 3, 6], [0], [4, 7]] :: ·) ++
  out250.map ([[1], [5], [2], [3], [6], [0, 4, 7]] :: ·) ++
  out251.map ([[1], [5], [2, 3], [6], [0, 4, 7]] :: ·) ++
  out252.map ([[1], [5], [2], [3, 6], [0, 4, 7]] :: ·) ++
  out253.map ([[1], [5], [2, 3, 6], [0, 4, 7]] :: ·) ++
  out254.map ([[1, 5], [2, 3, 6], [0, 4, 7]] :: ·) ++ [])

theorem checked255 : fastSearch 3 10 [1, 5, 2, 3, 6, 0, 4, 7] = out255 := by
  rewrite [fastSearch_step, next255]
  have terminal : [1, 5, 2, 3, 6, 0, 4, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [5], [2, 3, 6], [0], [4], [7]] = [1, 5, 6, 3, 2, 0, 4, 7] := rfl
  have step1 : afterEvent [[1, 5], [2], [3], [6], [0, 4], [7]] = [5, 1, 2, 3, 6, 4, 0, 7] := rfl
  have step2 : afterEvent [[1, 5], [2, 3, 6], [0, 4], [7]] = [5, 1, 6, 3, 2, 4, 0, 7] := rfl
  have step3 : afterEvent [[1, 5], [2], [3], [6], [0], [4, 7]] = [5, 1, 2, 3, 6, 0, 7, 4] := rfl
  have step4 : afterEvent [[1, 5], [2, 3, 6], [0], [4, 7]] = [5, 1, 6, 3, 2, 0, 7, 4] := rfl
  have step5 : afterEvent [[1], [5], [2], [3], [6], [0, 4, 7]] = [1, 5, 2, 3, 6, 7, 4, 0] := rfl
  have step6 : afterEvent [[1], [5], [2, 3], [6], [0, 4, 7]] = [1, 5, 3, 2, 6, 7, 4, 0] := rfl
  have step7 : afterEvent [[1], [5], [2], [3, 6], [0, 4, 7]] = [1, 5, 2, 6, 3, 7, 4, 0] := rfl
  have step8 : afterEvent [[1], [5], [2, 3, 6], [0, 4, 7]] = [1, 5, 6, 3, 2, 7, 4, 0] := rfl
  have step9 : afterEvent [[1, 5], [2, 3, 6], [0, 4, 7]] = [5, 1, 6, 3, 2, 7, 4, 0] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked245, checked246, checked247, checked248, checked249, checked250, checked251, checked252, checked253, checked254, out255, List.append_assoc]

def out262 : List Schedule := [] ++ (out258.map ([[1, 2, 5], [3], [6], [0], [7], [4]] :: ·) ++
  out259.map ([[1, 2, 5], [3, 6], [0], [7], [4]] :: ·) ++
  out260.map ([[1, 2], [5], [3], [6], [0, 7], [4]] :: ·) ++
  out261.map ([[1], [2, 5], [3], [6], [0, 7], [4]] :: ·) ++ [])

theorem checked262 : fastSearch 3 10 [1, 2, 5, 3, 6, 0, 7, 4] = out262 := by
  rewrite [fastSearch_step, next262]
  have terminal : [1, 2, 5, 3, 6, 0, 7, 4] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 2, 5], [3], [6], [0], [7], [4]] = [5, 2, 1, 3, 6, 0, 7, 4] := rfl
  have step1 : afterEvent [[1, 2, 5], [3, 6], [0], [7], [4]] = [5, 2, 1, 6, 3, 0, 7, 4] := rfl
  have step2 : afterEvent [[1, 2], [5], [3], [6], [0, 7], [4]] = [2, 1, 5, 3, 6, 7, 0, 4] := rfl
  have step3 : afterEvent [[1], [2, 5], [3], [6], [0, 7], [4]] = [1, 5, 2, 3, 6, 7, 0, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked258, checked259, checked260, checked261, out262, List.append_assoc]

def out264 : List Schedule := [] ++ (out243.map ([[1, 2, 5], [3], [0], [6], [4], [7]] :: ·) ++
  out244.map ([[1, 2], [5], [3], [0, 6], [4], [7]] :: ·) ++
  out255.map ([[1], [2, 5], [3], [0, 6], [4], [7]] :: ·) ++
  out256.map ([[1, 2], [5], [3], [0], [6], [4, 7]] :: ·) ++
  out257.map ([[1], [2, 5], [3], [0], [6], [4, 7]] :: ·) ++
  out262.map ([[1], [2], [5], [3], [0, 6], [4, 7]] :: ·) ++
  out263.map ([[1, 2, 5], [3], [0, 6], [4, 7]] :: ·) ++ [])

theorem checked264 : fastSearch 3 11 [1, 2, 5, 3, 0, 6, 4, 7] = out264 := by
  rewrite [fastSearch_step, next264]
  have terminal : [1, 2, 5, 3, 0, 6, 4, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 2, 5], [3], [0], [6], [4], [7]] = [5, 2, 1, 3, 0, 6, 4, 7] := rfl
  have step1 : afterEvent [[1, 2], [5], [3], [0, 6], [4], [7]] = [2, 1, 5, 3, 6, 0, 4, 7] := rfl
  have step2 : afterEvent [[1], [2, 5], [3], [0, 6], [4], [7]] = [1, 5, 2, 3, 6, 0, 4, 7] := rfl
  have step3 : afterEvent [[1, 2], [5], [3], [0], [6], [4, 7]] = [2, 1, 5, 3, 0, 6, 7, 4] := rfl
  have step4 : afterEvent [[1], [2, 5], [3], [0], [6], [4, 7]] = [1, 5, 2, 3, 0, 6, 7, 4] := rfl
  have step5 : afterEvent [[1], [2], [5], [3], [0, 6], [4, 7]] = [1, 2, 5, 3, 6, 0, 7, 4] := rfl
  have step6 : afterEvent [[1, 2, 5], [3], [0, 6], [4, 7]] = [5, 2, 1, 3, 6, 0, 7, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked243, checked244, checked255, checked256, checked257, checked262, checked263, out264, List.append_assoc]

def out272 : List Schedule := [] ++ (out269.map ([[1], [2], [0, 3, 6], [5], [7], [4]] :: ·) ++
  out270.map ([[1, 2], [0], [3], [6], [5, 7], [4]] :: ·) ++
  out271.map ([[1, 2], [0, 3, 6], [5, 7], [4]] :: ·) ++ [])

theorem checked272 : fastSearch 3 11 [1, 2, 0, 3, 6, 5, 7, 4] = out272 := by
  rewrite [fastSearch_step, next272]
  have terminal : [1, 2, 0, 3, 6, 5, 7, 4] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [2], [0, 3, 6], [5], [7], [4]] = [1, 2, 6, 3, 0, 5, 7, 4] := rfl
  have step1 : afterEvent [[1, 2], [0], [3], [6], [5, 7], [4]] = [2, 1, 0, 3, 6, 7, 5, 4] := rfl
  have step2 : afterEvent [[1, 2], [0, 3, 6], [5, 7], [4]] = [2, 1, 6, 3, 0, 7, 5, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked269, checked270, checked271, out272, List.append_assoc]

def out277 : List Schedule := [] ++ (out264.map ([[1], [2], [0, 3, 5], [6], [4], [7]] :: ·) ++
  out265.map ([[1, 2], [0], [3], [5, 6], [4], [7]] :: ·) ++
  out266.map ([[1, 2], [0, 3, 5, 6], [4], [7]] :: ·) ++
  out267.map ([[1, 2], [0], [3], [5], [6], [4, 7]] :: ·) ++
  out268.map ([[1, 2], [0, 3, 5], [6], [4, 7]] :: ·) ++
  out272.map ([[1], [2], [0], [3], [5, 6], [4, 7]] :: ·) ++
  out273.map ([[1, 2], [0, 3], [5, 6], [4, 7]] :: ·) ++
  out274.map ([[1, 2], [0], [3, 5, 6], [4, 7]] :: ·) ++
  out275.map ([[1], [2], [0, 3, 5, 6], [4, 7]] :: ·) ++
  out276.map ([[1, 2], [0, 3, 5, 6], [4, 7]] :: ·) ++ [])

theorem checked277 : fastSearch 3 12 [1, 2, 0, 3, 5, 6, 4, 7] = out277 := by
  rewrite [fastSearch_step, next277]
  have terminal : [1, 2, 0, 3, 5, 6, 4, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [2], [0, 3, 5], [6], [4], [7]] = [1, 2, 5, 3, 0, 6, 4, 7] := rfl
  have step1 : afterEvent [[1, 2], [0], [3], [5, 6], [4], [7]] = [2, 1, 0, 3, 6, 5, 4, 7] := rfl
  have step2 : afterEvent [[1, 2], [0, 3, 5, 6], [4], [7]] = [2, 1, 6, 5, 3, 0, 4, 7] := rfl
  have step3 : afterEvent [[1, 2], [0], [3], [5], [6], [4, 7]] = [2, 1, 0, 3, 5, 6, 7, 4] := rfl
  have step4 : afterEvent [[1, 2], [0, 3, 5], [6], [4, 7]] = [2, 1, 5, 3, 0, 6, 7, 4] := rfl
  have step5 : afterEvent [[1], [2], [0], [3], [5, 6], [4, 7]] = [1, 2, 0, 3, 6, 5, 7, 4] := rfl
  have step6 : afterEvent [[1, 2], [0, 3], [5, 6], [4, 7]] = [2, 1, 3, 0, 6, 5, 7, 4] := rfl
  have step7 : afterEvent [[1, 2], [0], [3, 5, 6], [4, 7]] = [2, 1, 0, 6, 5, 3, 7, 4] := rfl
  have step8 : afterEvent [[1], [2], [0, 3, 5, 6], [4, 7]] = [1, 2, 6, 5, 3, 0, 7, 4] := rfl
  have step9 : afterEvent [[1, 2], [0, 3, 5, 6], [4, 7]] = [2, 1, 6, 5, 3, 0, 7, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked264, checked265, checked266, checked267, checked268, checked272, checked273, checked274, checked275, checked276, out277, List.append_assoc]

def out286 : List Schedule := [] ++ (out279.map ([[1, 2, 5], [3], [0], [4], [7], [6]] :: ·) ++
  out280.map ([[1, 2], [5], [3], [0, 4], [7], [6]] :: ·) ++
  out281.map ([[1], [2, 5], [3], [0, 4], [7], [6]] :: ·) ++
  out282.map ([[1, 2], [5], [3], [0], [4, 7], [6]] :: ·) ++
  out283.map ([[1], [2, 5], [3], [0], [4, 7], [6]] :: ·) ++
  out284.map ([[1], [2], [5], [3], [0, 4, 7], [6]] :: ·) ++
  out285.map ([[1, 2, 5], [3], [0, 4, 7], [6]] :: ·) ++ [])

theorem checked286 : fastSearch 3 11 [1, 2, 5, 3, 0, 4, 7, 6] = out286 := by
  rewrite [fastSearch_step, next286]
  have terminal : [1, 2, 5, 3, 0, 4, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 2, 5], [3], [0], [4], [7], [6]] = [5, 2, 1, 3, 0, 4, 7, 6] := rfl
  have step1 : afterEvent [[1, 2], [5], [3], [0, 4], [7], [6]] = [2, 1, 5, 3, 4, 0, 7, 6] := rfl
  have step2 : afterEvent [[1], [2, 5], [3], [0, 4], [7], [6]] = [1, 5, 2, 3, 4, 0, 7, 6] := rfl
  have step3 : afterEvent [[1, 2], [5], [3], [0], [4, 7], [6]] = [2, 1, 5, 3, 0, 7, 4, 6] := rfl
  have step4 : afterEvent [[1], [2, 5], [3], [0], [4, 7], [6]] = [1, 5, 2, 3, 0, 7, 4, 6] := rfl
  have step5 : afterEvent [[1], [2], [5], [3], [0, 4, 7], [6]] = [1, 2, 5, 3, 7, 4, 0, 6] := rfl
  have step6 : afterEvent [[1, 2, 5], [3], [0, 4, 7], [6]] = [5, 2, 1, 3, 7, 4, 0, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked279, checked280, checked281, checked282, checked283, checked284, checked285, out286, List.append_assoc]

def out289 : List Schedule := [] ++ (out282.map ([[2], [1], [0, 3, 5], [7], [4], [6]] :: ·) ++
  out287.map ([[2], [1], [0], [3], [5, 7], [4, 6]] :: ·) ++
  out288.map ([[2], [1], [0, 3, 5, 7], [4, 6]] :: ·) ++ [])

theorem checked289 : fastSearch 3 11 [2, 1, 0, 3, 5, 7, 4, 6] = out289 := by
  rewrite [fastSearch_step, next289]
  have terminal : [2, 1, 0, 3, 5, 7, 4, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1], [0, 3, 5], [7], [4], [6]] = [2, 1, 5, 3, 0, 7, 4, 6] := rfl
  have step1 : afterEvent [[2], [1], [0], [3], [5, 7], [4, 6]] = [2, 1, 0, 3, 7, 5, 6, 4] := rfl
  have step2 : afterEvent [[2], [1], [0, 3, 5, 7], [4, 6]] = [2, 1, 7, 5, 3, 0, 6, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked282, checked287, checked288, out289, List.append_assoc]

def out291 : List Schedule := [] ++ (out286.map ([[1], [2], [0, 3, 5], [4], [7], [6]] :: ·) ++
  out289.map ([[1, 2], [0], [3], [5], [4, 7], [6]] :: ·) ++
  out290.map ([[1, 2], [0, 3, 5], [4, 7], [6]] :: ·) ++ [])

theorem checked291 : fastSearch 3 12 [1, 2, 0, 3, 5, 4, 7, 6] = out291 := by
  rewrite [fastSearch_step, next291]
  have terminal : [1, 2, 0, 3, 5, 4, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [2], [0, 3, 5], [4], [7], [6]] = [1, 2, 5, 3, 0, 4, 7, 6] := rfl
  have step1 : afterEvent [[1, 2], [0], [3], [5], [4, 7], [6]] = [2, 1, 0, 3, 5, 7, 4, 6] := rfl
  have step2 : afterEvent [[1, 2], [0, 3, 5], [4, 7], [6]] = [2, 1, 5, 3, 0, 7, 4, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked286, checked289, checked290, out291, List.append_assoc]

def out295 : List Schedule := [] ++ (out241.map ([[1], [0], [2, 3, 5], [7], [6], [4]] :: ·) ++
  out293.map ([[1], [0, 2], [3], [5, 7], [6], [4]] :: ·) ++
  out294.map ([[1], [0, 2, 3, 5, 7], [6], [4]] :: ·) ++ [])

theorem checked295 : fastSearch 3 12 [1, 0, 2, 3, 5, 7, 6, 4] = out295 := by
  rewrite [fastSearch_step, next295]
  have terminal : [1, 0, 2, 3, 5, 7, 6, 4] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0], [2, 3, 5], [7], [6], [4]] = [1, 0, 5, 3, 2, 7, 6, 4] := rfl
  have step1 : afterEvent [[1], [0, 2], [3], [5, 7], [6], [4]] = [1, 2, 0, 3, 7, 5, 6, 4] := rfl
  have step2 : afterEvent [[1], [0, 2, 3, 5, 7], [6], [4]] = [1, 7, 5, 3, 2, 0, 6, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked241, checked293, checked294, out295, List.append_assoc]

def out301 : List Schedule := [] ++ (out242.map ([[1], [0], [2, 3, 5], [4], [6], [7]] :: ·) ++
  out277.map ([[1], [0, 2], [3], [5], [4, 6], [7]] :: ·) ++
  out278.map ([[1], [0, 2, 3, 5], [4, 6], [7]] :: ·) ++
  out291.map ([[1], [0, 2], [3], [5], [4], [6, 7]] :: ·) ++
  out292.map ([[1], [0, 2, 3, 5], [4], [6, 7]] :: ·) ++
  out295.map ([[1], [0], [2], [3], [5], [4, 6, 7]] :: ·) ++
  out296.map ([[1], [0], [2, 3], [5], [4, 6, 7]] :: ·) ++
  out297.map ([[1], [0, 2, 3], [5], [4, 6, 7]] :: ·) ++
  out298.map ([[1], [0], [2], [3, 5], [4, 6, 7]] :: ·) ++
  out299.map ([[1], [0], [2, 3, 5], [4, 6, 7]] :: ·) ++
  out300.map ([[1], [0, 2, 3, 5], [4, 6, 7]] :: ·) ++ [])

theorem checked301 : fastSearch 3 13 [1, 0, 2, 3, 5, 4, 6, 7] = out301 := by
  rewrite [fastSearch_step, next301]
  have terminal : [1, 0, 2, 3, 5, 4, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0], [2, 3, 5], [4], [6], [7]] = [1, 0, 5, 3, 2, 4, 6, 7] := rfl
  have step1 : afterEvent [[1], [0, 2], [3], [5], [4, 6], [7]] = [1, 2, 0, 3, 5, 6, 4, 7] := rfl
  have step2 : afterEvent [[1], [0, 2, 3, 5], [4, 6], [7]] = [1, 5, 3, 2, 0, 6, 4, 7] := rfl
  have step3 : afterEvent [[1], [0, 2], [3], [5], [4], [6, 7]] = [1, 2, 0, 3, 5, 4, 7, 6] := rfl
  have step4 : afterEvent [[1], [0, 2, 3, 5], [4], [6, 7]] = [1, 5, 3, 2, 0, 4, 7, 6] := rfl
  have step5 : afterEvent [[1], [0], [2], [3], [5], [4, 6, 7]] = [1, 0, 2, 3, 5, 7, 6, 4] := rfl
  have step6 : afterEvent [[1], [0], [2, 3], [5], [4, 6, 7]] = [1, 0, 3, 2, 5, 7, 6, 4] := rfl
  have step7 : afterEvent [[1], [0, 2, 3], [5], [4, 6, 7]] = [1, 3, 2, 0, 5, 7, 6, 4] := rfl
  have step8 : afterEvent [[1], [0], [2], [3, 5], [4, 6, 7]] = [1, 0, 2, 5, 3, 7, 6, 4] := rfl
  have step9 : afterEvent [[1], [0], [2, 3, 5], [4, 6, 7]] = [1, 0, 5, 3, 2, 7, 6, 4] := rfl
  have step10 : afterEvent [[1], [0, 2, 3, 5], [4, 6, 7]] = [1, 5, 3, 2, 0, 7, 6, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10]
  simp only [checked242, checked277, checked278, checked291, checked292, checked295, checked296, checked297, checked298, checked299, checked300, out301, List.append_assoc]

def out313 : List Schedule := [] ++ (out303.map ([[2], [5], [0, 3, 4], [6], [1], [7]] :: ·) ++
  out304.map ([[2, 5], [0], [3], [4, 6], [1], [7]] :: ·) ++
  out305.map ([[2, 5], [0, 3, 4, 6], [1], [7]] :: ·) ++
  out306.map ([[2, 5], [0], [3], [4], [6], [1, 7]] :: ·) ++
  out307.map ([[2, 5], [0, 3, 4], [6], [1, 7]] :: ·) ++
  out308.map ([[2], [5], [0], [3], [4, 6], [1, 7]] :: ·) ++
  out309.map ([[2, 5], [0, 3], [4, 6], [1, 7]] :: ·) ++
  out310.map ([[2, 5], [0], [3, 4, 6], [1, 7]] :: ·) ++
  out311.map ([[2], [5], [0, 3, 4, 6], [1, 7]] :: ·) ++
  out312.map ([[2, 5], [0, 3, 4, 6], [1, 7]] :: ·) ++ [])

theorem checked313 : fastSearch 3 10 [2, 5, 0, 3, 4, 6, 1, 7] = out313 := by
  rewrite [fastSearch_step, next313]
  have terminal : [2, 5, 0, 3, 4, 6, 1, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [5], [0, 3, 4], [6], [1], [7]] = [2, 5, 4, 3, 0, 6, 1, 7] := rfl
  have step1 : afterEvent [[2, 5], [0], [3], [4, 6], [1], [7]] = [5, 2, 0, 3, 6, 4, 1, 7] := rfl
  have step2 : afterEvent [[2, 5], [0, 3, 4, 6], [1], [7]] = [5, 2, 6, 4, 3, 0, 1, 7] := rfl
  have step3 : afterEvent [[2, 5], [0], [3], [4], [6], [1, 7]] = [5, 2, 0, 3, 4, 6, 7, 1] := rfl
  have step4 : afterEvent [[2, 5], [0, 3, 4], [6], [1, 7]] = [5, 2, 4, 3, 0, 6, 7, 1] := rfl
  have step5 : afterEvent [[2], [5], [0], [3], [4, 6], [1, 7]] = [2, 5, 0, 3, 6, 4, 7, 1] := rfl
  have step6 : afterEvent [[2, 5], [0, 3], [4, 6], [1, 7]] = [5, 2, 3, 0, 6, 4, 7, 1] := rfl
  have step7 : afterEvent [[2, 5], [0], [3, 4, 6], [1, 7]] = [5, 2, 0, 6, 4, 3, 7, 1] := rfl
  have step8 : afterEvent [[2], [5], [0, 3, 4, 6], [1, 7]] = [2, 5, 6, 4, 3, 0, 7, 1] := rfl
  have step9 : afterEvent [[2, 5], [0, 3, 4, 6], [1, 7]] = [5, 2, 6, 4, 3, 0, 7, 1] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked303, checked304, checked305, checked306, checked307, checked308, checked309, checked310, checked311, checked312, out313, List.append_assoc]

def out317 : List Schedule := [] ++ (out313.map ([[2], [0, 5], [3], [4], [1, 6], [7]] :: ·) ++
  out314.map ([[2], [0, 5], [3], [4], [1], [6, 7]] :: ·) ++
  out315.map ([[2], [0], [5], [3], [4], [1, 6, 7]] :: ·) ++
  out316.map ([[2], [0], [5], [3, 4], [1, 6, 7]] :: ·) ++ [])

theorem checked317 : fastSearch 3 11 [2, 0, 5, 3, 4, 1, 6, 7] = out317 := by
  rewrite [fastSearch_step, next317]
  have terminal : [2, 0, 5, 3, 4, 1, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0, 5], [3], [4], [1, 6], [7]] = [2, 5, 0, 3, 4, 6, 1, 7] := rfl
  have step1 : afterEvent [[2], [0, 5], [3], [4], [1], [6, 7]] = [2, 5, 0, 3, 4, 1, 7, 6] := rfl
  have step2 : afterEvent [[2], [0], [5], [3], [4], [1, 6, 7]] = [2, 0, 5, 3, 4, 7, 6, 1] := rfl
  have step3 : afterEvent [[2], [0], [5], [3, 4], [1, 6, 7]] = [2, 0, 5, 4, 3, 7, 6, 1] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked313, checked314, checked315, checked316, out317, List.append_assoc]

def out327 : List Schedule := [] ++ (out58.map ([[0], [5], [2, 3, 4], [1], [6], [7]] :: ·) ++
  out318.map ([[0, 5], [2], [3], [4], [1, 6], [7]] :: ·) ++
  out319.map ([[0, 5], [2, 3, 4], [1, 6], [7]] :: ·) ++
  out320.map ([[0, 5], [2], [3], [4], [1], [6, 7]] :: ·) ++
  out321.map ([[0, 5], [2, 3, 4], [1], [6, 7]] :: ·) ++
  out322.map ([[0], [5], [2], [3], [4], [1, 6, 7]] :: ·) ++
  out323.map ([[0], [5], [2, 3], [4], [1, 6, 7]] :: ·) ++
  out324.map ([[0], [5], [2], [3, 4], [1, 6, 7]] :: ·) ++
  out325.map ([[0], [5], [2, 3, 4], [1, 6, 7]] :: ·) ++
  out326.map ([[0, 5], [2, 3, 4], [1, 6, 7]] :: ·) ++ [])

theorem checked327 : fastSearch 3 11 [0, 5, 2, 3, 4, 1, 6, 7] = out327 := by
  rewrite [fastSearch_step, next327]
  have terminal : [0, 5, 2, 3, 4, 1, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0], [5], [2, 3, 4], [1], [6], [7]] = [0, 5, 4, 3, 2, 1, 6, 7] := rfl
  have step1 : afterEvent [[0, 5], [2], [3], [4], [1, 6], [7]] = [5, 0, 2, 3, 4, 6, 1, 7] := rfl
  have step2 : afterEvent [[0, 5], [2, 3, 4], [1, 6], [7]] = [5, 0, 4, 3, 2, 6, 1, 7] := rfl
  have step3 : afterEvent [[0, 5], [2], [3], [4], [1], [6, 7]] = [5, 0, 2, 3, 4, 1, 7, 6] := rfl
  have step4 : afterEvent [[0, 5], [2, 3, 4], [1], [6, 7]] = [5, 0, 4, 3, 2, 1, 7, 6] := rfl
  have step5 : afterEvent [[0], [5], [2], [3], [4], [1, 6, 7]] = [0, 5, 2, 3, 4, 7, 6, 1] := rfl
  have step6 : afterEvent [[0], [5], [2, 3], [4], [1, 6, 7]] = [0, 5, 3, 2, 4, 7, 6, 1] := rfl
  have step7 : afterEvent [[0], [5], [2], [3, 4], [1, 6, 7]] = [0, 5, 2, 4, 3, 7, 6, 1] := rfl
  have step8 : afterEvent [[0], [5], [2, 3, 4], [1, 6, 7]] = [0, 5, 4, 3, 2, 7, 6, 1] := rfl
  have step9 : afterEvent [[0, 5], [2, 3, 4], [1, 6, 7]] = [5, 0, 4, 3, 2, 7, 6, 1] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked58, checked318, checked319, checked320, checked321, checked322, checked323, checked324, checked325, checked326, out327, List.append_assoc]

def out342 : List Schedule := [] ++ (out328.map ([[2, 5, 6], [3], [0], [1], [4], [7]] :: ·) ++
  out329.map ([[2, 5], [6], [3], [0, 1], [4], [7]] :: ·) ++
  out330.map ([[2], [5, 6], [3], [0, 1], [4], [7]] :: ·) ++
  out331.map ([[2, 5], [6], [3], [0], [1, 4], [7]] :: ·) ++
  out332.map ([[2], [5, 6], [3], [0], [1, 4], [7]] :: ·) ++
  out333.map ([[2], [5], [6], [3], [0, 1, 4], [7]] :: ·) ++
  out334.map ([[2, 5, 6], [3], [0, 1, 4], [7]] :: ·) ++
  out335.map ([[2, 5], [6], [3], [0], [1], [4, 7]] :: ·) ++
  out336.map ([[2], [5, 6], [3], [0], [1], [4, 7]] :: ·) ++
  out337.map ([[2], [5], [6], [3], [0, 1], [4, 7]] :: ·) ++
  out338.map ([[2, 5, 6], [3], [0, 1], [4, 7]] :: ·) ++
  out339.map ([[2], [5], [6], [3], [0], [1, 4, 7]] :: ·) ++
  out340.map ([[2, 5, 6], [3], [0], [1, 4, 7]] :: ·) ++
  out341.map ([[2, 5, 6], [3], [0, 1, 4, 7]] :: ·) ++ [])

theorem checked342 : fastSearch 3 9 [2, 5, 6, 3, 0, 1, 4, 7] = out342 := by
  rewrite [fastSearch_step, next342]
  have terminal : [2, 5, 6, 3, 0, 1, 4, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2, 5, 6], [3], [0], [1], [4], [7]] = [6, 5, 2, 3, 0, 1, 4, 7] := rfl
  have step1 : afterEvent [[2, 5], [6], [3], [0, 1], [4], [7]] = [5, 2, 6, 3, 1, 0, 4, 7] := rfl
  have step2 : afterEvent [[2], [5, 6], [3], [0, 1], [4], [7]] = [2, 6, 5, 3, 1, 0, 4, 7] := rfl
  have step3 : afterEvent [[2, 5], [6], [3], [0], [1, 4], [7]] = [5, 2, 6, 3, 0, 4, 1, 7] := rfl
  have step4 : afterEvent [[2], [5, 6], [3], [0], [1, 4], [7]] = [2, 6, 5, 3, 0, 4, 1, 7] := rfl
  have step5 : afterEvent [[2], [5], [6], [3], [0, 1, 4], [7]] = [2, 5, 6, 3, 4, 1, 0, 7] := rfl
  have step6 : afterEvent [[2, 5, 6], [3], [0, 1, 4], [7]] = [6, 5, 2, 3, 4, 1, 0, 7] := rfl
  have step7 : afterEvent [[2, 5], [6], [3], [0], [1], [4, 7]] = [5, 2, 6, 3, 0, 1, 7, 4] := rfl
  have step8 : afterEvent [[2], [5, 6], [3], [0], [1], [4, 7]] = [2, 6, 5, 3, 0, 1, 7, 4] := rfl
  have step9 : afterEvent [[2], [5], [6], [3], [0, 1], [4, 7]] = [2, 5, 6, 3, 1, 0, 7, 4] := rfl
  have step10 : afterEvent [[2, 5, 6], [3], [0, 1], [4, 7]] = [6, 5, 2, 3, 1, 0, 7, 4] := rfl
  have step11 : afterEvent [[2], [5], [6], [3], [0], [1, 4, 7]] = [2, 5, 6, 3, 0, 7, 4, 1] := rfl
  have step12 : afterEvent [[2, 5, 6], [3], [0], [1, 4, 7]] = [6, 5, 2, 3, 0, 7, 4, 1] := rfl
  have step13 : afterEvent [[2, 5, 6], [3], [0, 1, 4, 7]] = [6, 5, 2, 3, 7, 4, 1, 0] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10, step11, step12, step13]
  simp only [checked328, checked329, checked330, checked331, checked332, checked333, checked334, checked335, checked336, checked337, checked338, checked339, checked340, checked341, out342, List.append_assoc]

def out351 : List Schedule := [] ++ (out342.map ([[2], [5], [0, 3, 6], [1], [4], [7]] :: ·) ++
  out304.map ([[2, 5], [0], [3], [6], [1, 4], [7]] :: ·) ++
  out343.map ([[2, 5], [0, 3, 6], [1, 4], [7]] :: ·) ++
  out344.map ([[2, 5], [0], [3], [6], [1], [4, 7]] :: ·) ++
  out345.map ([[2, 5], [0, 3, 6], [1], [4, 7]] :: ·) ++
  out346.map ([[2], [5], [0], [3], [6], [1, 4, 7]] :: ·) ++
  out347.map ([[2], [5], [0, 3], [6], [1, 4, 7]] :: ·) ++
  out348.map ([[2], [5], [0], [3, 6], [1, 4, 7]] :: ·) ++
  out349.map ([[2], [5], [0, 3, 6], [1, 4, 7]] :: ·) ++
  out350.map ([[2, 5], [0, 3, 6], [1, 4, 7]] :: ·) ++ [])

theorem checked351 : fastSearch 3 10 [2, 5, 0, 3, 6, 1, 4, 7] = out351 := by
  rewrite [fastSearch_step, next351]
  have terminal : [2, 5, 0, 3, 6, 1, 4, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [5], [0, 3, 6], [1], [4], [7]] = [2, 5, 6, 3, 0, 1, 4, 7] := rfl
  have step1 : afterEvent [[2, 5], [0], [3], [6], [1, 4], [7]] = [5, 2, 0, 3, 6, 4, 1, 7] := rfl
  have step2 : afterEvent [[2, 5], [0, 3, 6], [1, 4], [7]] = [5, 2, 6, 3, 0, 4, 1, 7] := rfl
  have step3 : afterEvent [[2, 5], [0], [3], [6], [1], [4, 7]] = [5, 2, 0, 3, 6, 1, 7, 4] := rfl
  have step4 : afterEvent [[2, 5], [0, 3, 6], [1], [4, 7]] = [5, 2, 6, 3, 0, 1, 7, 4] := rfl
  have step5 : afterEvent [[2], [5], [0], [3], [6], [1, 4, 7]] = [2, 5, 0, 3, 6, 7, 4, 1] := rfl
  have step6 : afterEvent [[2], [5], [0, 3], [6], [1, 4, 7]] = [2, 5, 3, 0, 6, 7, 4, 1] := rfl
  have step7 : afterEvent [[2], [5], [0], [3, 6], [1, 4, 7]] = [2, 5, 0, 6, 3, 7, 4, 1] := rfl
  have step8 : afterEvent [[2], [5], [0, 3, 6], [1, 4, 7]] = [2, 5, 6, 3, 0, 7, 4, 1] := rfl
  have step9 : afterEvent [[2, 5], [0, 3, 6], [1, 4, 7]] = [5, 2, 6, 3, 0, 7, 4, 1] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked342, checked304, checked343, checked344, checked345, checked346, checked347, checked348, checked349, checked350, out351, List.append_assoc]

def out354 : List Schedule := [] ++ (out351.map ([[2], [0, 5], [3], [1, 6], [4], [7]] :: ·) ++
  out352.map ([[2], [0, 5], [3], [1], [6], [4, 7]] :: ·) ++
  out353.map ([[2], [0], [5], [3], [1, 6], [4, 7]] :: ·) ++ [])

theorem checked354 : fastSearch 3 11 [2, 0, 5, 3, 1, 6, 4, 7] = out354 := by
  rewrite [fastSearch_step, next354]
  have terminal : [2, 0, 5, 3, 1, 6, 4, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0, 5], [3], [1, 6], [4], [7]] = [2, 5, 0, 3, 6, 1, 4, 7] := rfl
  have step1 : afterEvent [[2], [0, 5], [3], [1], [6], [4, 7]] = [2, 5, 0, 3, 1, 6, 7, 4] := rfl
  have step2 : afterEvent [[2], [0], [5], [3], [1, 6], [4, 7]] = [2, 0, 5, 3, 6, 1, 7, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked351, checked352, checked353, out354, List.append_assoc]

def out364 : List Schedule := [] ++ (out355.map ([[5], [0], [2, 3, 6], [1], [4], [7]] :: ·) ++
  out304.map ([[5], [0, 2], [3], [6], [1, 4], [7]] :: ·) ++
  out356.map ([[5], [0, 2, 3, 6], [1, 4], [7]] :: ·) ++
  out344.map ([[5], [0, 2], [3], [6], [1], [4, 7]] :: ·) ++
  out357.map ([[5], [0, 2, 3, 6], [1], [4, 7]] :: ·) ++
  out358.map ([[5], [0], [2], [3], [6], [1, 4, 7]] :: ·) ++
  out359.map ([[5], [0], [2, 3], [6], [1, 4, 7]] :: ·) ++
  out360.map ([[5], [0, 2, 3], [6], [1, 4, 7]] :: ·) ++
  out361.map ([[5], [0], [2], [3, 6], [1, 4, 7]] :: ·) ++
  out362.map ([[5], [0], [2, 3, 6], [1, 4, 7]] :: ·) ++
  out363.map ([[5], [0, 2, 3, 6], [1, 4, 7]] :: ·) ++ [])

theorem checked364 : fastSearch 3 10 [5, 0, 2, 3, 6, 1, 4, 7] = out364 := by
  rewrite [fastSearch_step, next364]
  have terminal : [5, 0, 2, 3, 6, 1, 4, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[5], [0], [2, 3, 6], [1], [4], [7]] = [5, 0, 6, 3, 2, 1, 4, 7] := rfl
  have step1 : afterEvent [[5], [0, 2], [3], [6], [1, 4], [7]] = [5, 2, 0, 3, 6, 4, 1, 7] := rfl
  have step2 : afterEvent [[5], [0, 2, 3, 6], [1, 4], [7]] = [5, 6, 3, 2, 0, 4, 1, 7] := rfl
  have step3 : afterEvent [[5], [0, 2], [3], [6], [1], [4, 7]] = [5, 2, 0, 3, 6, 1, 7, 4] := rfl
  have step4 : afterEvent [[5], [0, 2, 3, 6], [1], [4, 7]] = [5, 6, 3, 2, 0, 1, 7, 4] := rfl
  have step5 : afterEvent [[5], [0], [2], [3], [6], [1, 4, 7]] = [5, 0, 2, 3, 6, 7, 4, 1] := rfl
  have step6 : afterEvent [[5], [0], [2, 3], [6], [1, 4, 7]] = [5, 0, 3, 2, 6, 7, 4, 1] := rfl
  have step7 : afterEvent [[5], [0, 2, 3], [6], [1, 4, 7]] = [5, 3, 2, 0, 6, 7, 4, 1] := rfl
  have step8 : afterEvent [[5], [0], [2], [3, 6], [1, 4, 7]] = [5, 0, 2, 6, 3, 7, 4, 1] := rfl
  have step9 : afterEvent [[5], [0], [2, 3, 6], [1, 4, 7]] = [5, 0, 6, 3, 2, 7, 4, 1] := rfl
  have step10 : afterEvent [[5], [0, 2, 3, 6], [1, 4, 7]] = [5, 6, 3, 2, 0, 7, 4, 1] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10]
  simp only [checked355, checked304, checked356, checked344, checked357, checked358, checked359, checked360, checked361, checked362, checked363, out364, List.append_assoc]

def out369 : List Schedule := [] ++ (out366.map ([[0], [5], [2, 3, 6], [1], [7], [4]] :: ·) ++
  out367.map ([[0, 5], [2], [3], [6], [1, 7], [4]] :: ·) ++
  out368.map ([[0, 5], [2, 3, 6], [1, 7], [4]] :: ·) ++ [])

theorem checked369 : fastSearch 3 10 [0, 5, 2, 3, 6, 1, 7, 4] = out369 := by
  rewrite [fastSearch_step, next369]
  have terminal : [0, 5, 2, 3, 6, 1, 7, 4] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0], [5], [2, 3, 6], [1], [7], [4]] = [0, 5, 6, 3, 2, 1, 7, 4] := rfl
  have step1 : afterEvent [[0, 5], [2], [3], [6], [1, 7], [4]] = [5, 0, 2, 3, 6, 7, 1, 4] := rfl
  have step2 : afterEvent [[0, 5], [2, 3, 6], [1, 7], [4]] = [5, 0, 6, 3, 2, 7, 1, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked366, checked367, checked368, out369, List.append_assoc]

def out371 : List Schedule := [] ++ (out364.map ([[0, 5], [2], [3], [1, 6], [4], [7]] :: ·) ++
  out365.map ([[0, 5], [2], [3], [1], [6], [4, 7]] :: ·) ++
  out369.map ([[0], [5], [2], [3], [1, 6], [4, 7]] :: ·) ++
  out370.map ([[0, 5], [2, 3], [1, 6], [4, 7]] :: ·) ++ [])

theorem checked371 : fastSearch 3 11 [0, 5, 2, 3, 1, 6, 4, 7] = out371 := by
  rewrite [fastSearch_step, next371]
  have terminal : [0, 5, 2, 3, 1, 6, 4, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 5], [2], [3], [1, 6], [4], [7]] = [5, 0, 2, 3, 6, 1, 4, 7] := rfl
  have step1 : afterEvent [[0, 5], [2], [3], [1], [6], [4, 7]] = [5, 0, 2, 3, 1, 6, 7, 4] := rfl
  have step2 : afterEvent [[0], [5], [2], [3], [1, 6], [4, 7]] = [0, 5, 2, 3, 6, 1, 7, 4] := rfl
  have step3 : afterEvent [[0, 5], [2, 3], [1, 6], [4, 7]] = [5, 0, 3, 2, 6, 1, 7, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked364, checked365, checked369, checked370, out371, List.append_assoc]

def out376 : List Schedule := [] ++ (out372.map ([[0, 2, 5], [3], [6], [4], [1], [7]] :: ·) ++
  out373.map ([[0, 2, 5], [3, 6], [4], [1], [7]] :: ·) ++
  out374.map ([[0, 2], [5], [3], [6], [4], [1, 7]] :: ·) ++
  out375.map ([[0], [2, 5], [3], [6], [4], [1, 7]] :: ·) ++ [])

theorem checked376 : fastSearch 3 11 [0, 2, 5, 3, 6, 4, 1, 7] = out376 := by
  rewrite [fastSearch_step, next376]
  have terminal : [0, 2, 5, 3, 6, 4, 1, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 2, 5], [3], [6], [4], [1], [7]] = [5, 2, 0, 3, 6, 4, 1, 7] := rfl
  have step1 : afterEvent [[0, 2, 5], [3, 6], [4], [1], [7]] = [5, 2, 0, 6, 3, 4, 1, 7] := rfl
  have step2 : afterEvent [[0, 2], [5], [3], [6], [4], [1, 7]] = [2, 0, 5, 3, 6, 4, 7, 1] := rfl
  have step3 : afterEvent [[0], [2, 5], [3], [6], [4], [1, 7]] = [0, 5, 2, 3, 6, 4, 7, 1] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked372, checked373, checked374, checked375, out376, List.append_assoc]

def out382 : List Schedule := [] ++ (out378.map ([[2, 5], [0], [3], [1, 7], [4], [6]] :: ·) ++
  out379.map ([[2, 5], [0], [3], [1], [7], [4, 6]] :: ·) ++
  out380.map ([[2], [5], [0], [3], [1, 7], [4, 6]] :: ·) ++
  out381.map ([[2, 5], [0, 3], [1, 7], [4, 6]] :: ·) ++ [])

theorem checked382 : fastSearch 3 10 [2, 5, 0, 3, 1, 7, 4, 6] = out382 := by
  rewrite [fastSearch_step, next382]
  have terminal : [2, 5, 0, 3, 1, 7, 4, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2, 5], [0], [3], [1, 7], [4], [6]] = [5, 2, 0, 3, 7, 1, 4, 6] := rfl
  have step1 : afterEvent [[2, 5], [0], [3], [1], [7], [4, 6]] = [5, 2, 0, 3, 1, 7, 6, 4] := rfl
  have step2 : afterEvent [[2], [5], [0], [3], [1, 7], [4, 6]] = [2, 5, 0, 3, 7, 1, 6, 4] := rfl
  have step3 : afterEvent [[2, 5], [0, 3], [1, 7], [4, 6]] = [5, 2, 3, 0, 7, 1, 6, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked378, checked379, checked380, checked381, out382, List.append_assoc]

def out384 : List Schedule := [] ++ (out314.map ([[2], [0, 5], [3], [1, 4], [7], [6]] :: ·) ++
  out382.map ([[2], [0, 5], [3], [1], [4, 7], [6]] :: ·) ++
  out383.map ([[2], [0], [5], [3], [1, 4, 7], [6]] :: ·) ++ [])

theorem checked384 : fastSearch 3 11 [2, 0, 5, 3, 1, 4, 7, 6] = out384 := by
  rewrite [fastSearch_step, next384]
  have terminal : [2, 0, 5, 3, 1, 4, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0, 5], [3], [1, 4], [7], [6]] = [2, 5, 0, 3, 4, 1, 7, 6] := rfl
  have step1 : afterEvent [[2], [0, 5], [3], [1], [4, 7], [6]] = [2, 5, 0, 3, 1, 7, 4, 6] := rfl
  have step2 : afterEvent [[2], [0], [5], [3], [1, 4, 7], [6]] = [2, 0, 5, 3, 7, 4, 1, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked314, checked382, checked383, out384, List.append_assoc]

def out388 : List Schedule := [] ++ (out320.map ([[0, 5], [2], [3], [1, 4], [7], [6]] :: ·) ++
  out385.map ([[0, 5], [2], [3], [1], [4, 7], [6]] :: ·) ++
  out386.map ([[0], [5], [2], [3], [1, 4, 7], [6]] :: ·) ++
  out387.map ([[0], [5], [2, 3], [1, 4, 7], [6]] :: ·) ++ [])

theorem checked388 : fastSearch 3 11 [0, 5, 2, 3, 1, 4, 7, 6] = out388 := by
  rewrite [fastSearch_step, next388]
  have terminal : [0, 5, 2, 3, 1, 4, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 5], [2], [3], [1, 4], [7], [6]] = [5, 0, 2, 3, 4, 1, 7, 6] := rfl
  have step1 : afterEvent [[0, 5], [2], [3], [1], [4, 7], [6]] = [5, 0, 2, 3, 1, 7, 4, 6] := rfl
  have step2 : afterEvent [[0], [5], [2], [3], [1, 4, 7], [6]] = [0, 5, 2, 3, 7, 4, 1, 6] := rfl
  have step3 : afterEvent [[0], [5], [2, 3], [1, 4, 7], [6]] = [0, 5, 3, 2, 7, 4, 1, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked320, checked385, checked386, checked387, out388, List.append_assoc]

def out393 : List Schedule := [] ++ (out389.map ([[0, 2, 5], [3], [4], [1], [7], [6]] :: ·) ++
  out390.map ([[0, 2, 5], [3, 4], [1], [7], [6]] :: ·) ++
  out391.map ([[0, 2], [5], [3], [4], [1, 7], [6]] :: ·) ++
  out392.map ([[0], [2, 5], [3], [4], [1, 7], [6]] :: ·) ++ [])

theorem checked393 : fastSearch 3 11 [0, 2, 5, 3, 4, 1, 7, 6] = out393 := by
  rewrite [fastSearch_step, next393]
  have terminal : [0, 2, 5, 3, 4, 1, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 2, 5], [3], [4], [1], [7], [6]] = [5, 2, 0, 3, 4, 1, 7, 6] := rfl
  have step1 : afterEvent [[0, 2, 5], [3, 4], [1], [7], [6]] = [5, 2, 0, 4, 3, 1, 7, 6] := rfl
  have step2 : afterEvent [[0, 2], [5], [3], [4], [1, 7], [6]] = [2, 0, 5, 3, 4, 7, 1, 6] := rfl
  have step3 : afterEvent [[0], [2, 5], [3], [4], [1, 7], [6]] = [0, 5, 2, 3, 4, 7, 1, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked389, checked390, checked391, checked392, out393, List.append_assoc]

def out398 : List Schedule := [] ++ (out302.map ([[0, 2, 5], [3], [1], [4], [6], [7]] :: ·) ++
  out317.map ([[0, 2], [5], [3], [1, 4], [6], [7]] :: ·) ++
  out327.map ([[0], [2, 5], [3], [1, 4], [6], [7]] :: ·) ++
  out354.map ([[0, 2], [5], [3], [1], [4, 6], [7]] :: ·) ++
  out371.map ([[0], [2, 5], [3], [1], [4, 6], [7]] :: ·) ++
  out376.map ([[0], [2], [5], [3], [1, 4, 6], [7]] :: ·) ++
  out377.map ([[0, 2, 5], [3], [1, 4, 6], [7]] :: ·) ++
  out384.map ([[0, 2], [5], [3], [1], [4], [6, 7]] :: ·) ++
  out388.map ([[0], [2, 5], [3], [1], [4], [6, 7]] :: ·) ++
  out393.map ([[0], [2], [5], [3], [1, 4], [6, 7]] :: ·) ++
  out394.map ([[0, 2, 5], [3], [1, 4], [6, 7]] :: ·) ++
  out395.map ([[0], [2], [5], [3], [1], [4, 6, 7]] :: ·) ++
  out396.map ([[0, 2, 5], [3], [1], [4, 6, 7]] :: ·) ++
  out397.map ([[0, 2, 5], [3], [1, 4, 6, 7]] :: ·) ++ [])

theorem checked398 : fastSearch 3 12 [0, 2, 5, 3, 1, 4, 6, 7] = out398 := by
  rewrite [fastSearch_step, next398]
  have terminal : [0, 2, 5, 3, 1, 4, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 2, 5], [3], [1], [4], [6], [7]] = [5, 2, 0, 3, 1, 4, 6, 7] := rfl
  have step1 : afterEvent [[0, 2], [5], [3], [1, 4], [6], [7]] = [2, 0, 5, 3, 4, 1, 6, 7] := rfl
  have step2 : afterEvent [[0], [2, 5], [3], [1, 4], [6], [7]] = [0, 5, 2, 3, 4, 1, 6, 7] := rfl
  have step3 : afterEvent [[0, 2], [5], [3], [1], [4, 6], [7]] = [2, 0, 5, 3, 1, 6, 4, 7] := rfl
  have step4 : afterEvent [[0], [2, 5], [3], [1], [4, 6], [7]] = [0, 5, 2, 3, 1, 6, 4, 7] := rfl
  have step5 : afterEvent [[0], [2], [5], [3], [1, 4, 6], [7]] = [0, 2, 5, 3, 6, 4, 1, 7] := rfl
  have step6 : afterEvent [[0, 2, 5], [3], [1, 4, 6], [7]] = [5, 2, 0, 3, 6, 4, 1, 7] := rfl
  have step7 : afterEvent [[0, 2], [5], [3], [1], [4], [6, 7]] = [2, 0, 5, 3, 1, 4, 7, 6] := rfl
  have step8 : afterEvent [[0], [2, 5], [3], [1], [4], [6, 7]] = [0, 5, 2, 3, 1, 4, 7, 6] := rfl
  have step9 : afterEvent [[0], [2], [5], [3], [1, 4], [6, 7]] = [0, 2, 5, 3, 4, 1, 7, 6] := rfl
  have step10 : afterEvent [[0, 2, 5], [3], [1, 4], [6, 7]] = [5, 2, 0, 3, 4, 1, 7, 6] := rfl
  have step11 : afterEvent [[0], [2], [5], [3], [1], [4, 6, 7]] = [0, 2, 5, 3, 1, 7, 6, 4] := rfl
  have step12 : afterEvent [[0, 2, 5], [3], [1], [4, 6, 7]] = [5, 2, 0, 3, 1, 7, 6, 4] := rfl
  have step13 : afterEvent [[0, 2, 5], [3], [1, 4, 6, 7]] = [5, 2, 0, 3, 7, 6, 4, 1] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10, step11, step12, step13]
  simp only [checked302, checked317, checked327, checked354, checked371, checked376, checked377, checked384, checked388, checked393, checked394, checked395, checked396, checked397, out398, List.append_assoc]

def out405 : List Schedule := [] ++ (out354.map ([[2], [0], [1, 3, 5], [6], [4], [7]] :: ·) ++
  out265.map ([[2], [0, 1], [3], [5, 6], [4], [7]] :: ·) ++
  out399.map ([[2], [0, 1, 3, 5, 6], [4], [7]] :: ·) ++
  out267.map ([[2], [0, 1], [3], [5], [6], [4, 7]] :: ·) ++
  out400.map ([[2], [0, 1, 3, 5], [6], [4, 7]] :: ·) ++
  out401.map ([[2], [0], [1], [3], [5, 6], [4, 7]] :: ·) ++
  out402.map ([[2], [0, 1, 3], [5, 6], [4, 7]] :: ·) ++
  out274.map ([[2], [0, 1], [3, 5, 6], [4, 7]] :: ·) ++
  out403.map ([[2], [0], [1, 3, 5, 6], [4, 7]] :: ·) ++
  out404.map ([[2], [0, 1, 3, 5, 6], [4, 7]] :: ·) ++ [])

theorem checked405 : fastSearch 3 12 [2, 0, 1, 3, 5, 6, 4, 7] = out405 := by
  rewrite [fastSearch_step, next405]
  have terminal : [2, 0, 1, 3, 5, 6, 4, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0], [1, 3, 5], [6], [4], [7]] = [2, 0, 5, 3, 1, 6, 4, 7] := rfl
  have step1 : afterEvent [[2], [0, 1], [3], [5, 6], [4], [7]] = [2, 1, 0, 3, 6, 5, 4, 7] := rfl
  have step2 : afterEvent [[2], [0, 1, 3, 5, 6], [4], [7]] = [2, 6, 5, 3, 1, 0, 4, 7] := rfl
  have step3 : afterEvent [[2], [0, 1], [3], [5], [6], [4, 7]] = [2, 1, 0, 3, 5, 6, 7, 4] := rfl
  have step4 : afterEvent [[2], [0, 1, 3, 5], [6], [4, 7]] = [2, 5, 3, 1, 0, 6, 7, 4] := rfl
  have step5 : afterEvent [[2], [0], [1], [3], [5, 6], [4, 7]] = [2, 0, 1, 3, 6, 5, 7, 4] := rfl
  have step6 : afterEvent [[2], [0, 1, 3], [5, 6], [4, 7]] = [2, 3, 1, 0, 6, 5, 7, 4] := rfl
  have step7 : afterEvent [[2], [0, 1], [3, 5, 6], [4, 7]] = [2, 1, 0, 6, 5, 3, 7, 4] := rfl
  have step8 : afterEvent [[2], [0], [1, 3, 5, 6], [4, 7]] = [2, 0, 6, 5, 3, 1, 7, 4] := rfl
  have step9 : afterEvent [[2], [0, 1, 3, 5, 6], [4, 7]] = [2, 6, 5, 3, 1, 0, 7, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked354, checked265, checked399, checked267, checked400, checked401, checked402, checked274, checked403, checked404, out405, List.append_assoc]

def out417 : List Schedule := [] ++ (out406.map ([[2, 5, 6], [3], [0], [1], [4], [7]] :: ·) ++
  out407.map ([[2, 5], [6], [3], [0, 1], [4], [7]] :: ·) ++
  out408.map ([[2], [5, 6], [3], [0, 1], [4], [7]] :: ·) ++
  out343.map ([[2, 5], [6], [3], [0], [1, 4], [7]] :: ·) ++
  out409.map ([[2], [5, 6], [3], [0], [1, 4], [7]] :: ·) ++
  out410.map ([[2], [5], [6], [3], [0, 1, 4], [7]] :: ·) ++
  out411.map ([[2, 5, 6], [3], [0, 1, 4], [7]] :: ·) ++
  out345.map ([[2, 5], [6], [3], [0], [1], [4, 7]] :: ·) ++
  out412.map ([[2], [5, 6], [3], [0], [1], [4, 7]] :: ·) ++
  out413.map ([[2], [5], [6], [3], [0, 1], [4, 7]] :: ·) ++
  out414.map ([[2, 5, 6], [3], [0, 1], [4, 7]] :: ·) ++
  out349.map ([[2], [5], [6], [3], [0], [1, 4, 7]] :: ·) ++
  out415.map ([[2, 5, 6], [3], [0], [1, 4, 7]] :: ·) ++
  out416.map ([[2, 5, 6], [3], [0, 1, 4, 7]] :: ·) ++ [])

theorem checked417 : fastSearch 3 10 [2, 5, 6, 3, 0, 1, 4, 7] = out417 := by
  rewrite [fastSearch_step, next417]
  have terminal : [2, 5, 6, 3, 0, 1, 4, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2, 5, 6], [3], [0], [1], [4], [7]] = [6, 5, 2, 3, 0, 1, 4, 7] := rfl
  have step1 : afterEvent [[2, 5], [6], [3], [0, 1], [4], [7]] = [5, 2, 6, 3, 1, 0, 4, 7] := rfl
  have step2 : afterEvent [[2], [5, 6], [3], [0, 1], [4], [7]] = [2, 6, 5, 3, 1, 0, 4, 7] := rfl
  have step3 : afterEvent [[2, 5], [6], [3], [0], [1, 4], [7]] = [5, 2, 6, 3, 0, 4, 1, 7] := rfl
  have step4 : afterEvent [[2], [5, 6], [3], [0], [1, 4], [7]] = [2, 6, 5, 3, 0, 4, 1, 7] := rfl
  have step5 : afterEvent [[2], [5], [6], [3], [0, 1, 4], [7]] = [2, 5, 6, 3, 4, 1, 0, 7] := rfl
  have step6 : afterEvent [[2, 5, 6], [3], [0, 1, 4], [7]] = [6, 5, 2, 3, 4, 1, 0, 7] := rfl
  have step7 : afterEvent [[2, 5], [6], [3], [0], [1], [4, 7]] = [5, 2, 6, 3, 0, 1, 7, 4] := rfl
  have step8 : afterEvent [[2], [5, 6], [3], [0], [1], [4, 7]] = [2, 6, 5, 3, 0, 1, 7, 4] := rfl
  have step9 : afterEvent [[2], [5], [6], [3], [0, 1], [4, 7]] = [2, 5, 6, 3, 1, 0, 7, 4] := rfl
  have step10 : afterEvent [[2, 5, 6], [3], [0, 1], [4, 7]] = [6, 5, 2, 3, 1, 0, 7, 4] := rfl
  have step11 : afterEvent [[2], [5], [6], [3], [0], [1, 4, 7]] = [2, 5, 6, 3, 0, 7, 4, 1] := rfl
  have step12 : afterEvent [[2, 5, 6], [3], [0], [1, 4, 7]] = [6, 5, 2, 3, 0, 7, 4, 1] := rfl
  have step13 : afterEvent [[2, 5, 6], [3], [0, 1, 4, 7]] = [6, 5, 2, 3, 7, 4, 1, 0] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10, step11, step12, step13]
  simp only [checked406, checked407, checked408, checked343, checked409, checked410, checked411, checked345, checked412, checked413, checked414, checked349, checked415, checked416, out417, List.append_assoc]

def out426 : List Schedule := [] ++ (out417.map ([[2], [5], [0, 3, 6], [1], [4], [7]] :: ·) ++
  out372.map ([[2, 5], [0], [3], [6], [1, 4], [7]] :: ·) ++
  out418.map ([[2, 5], [0, 3, 6], [1, 4], [7]] :: ·) ++
  out419.map ([[2, 5], [0], [3], [6], [1], [4, 7]] :: ·) ++
  out420.map ([[2, 5], [0, 3, 6], [1], [4, 7]] :: ·) ++
  out421.map ([[2], [5], [0], [3], [6], [1, 4, 7]] :: ·) ++
  out422.map ([[2], [5], [0, 3], [6], [1, 4, 7]] :: ·) ++
  out423.map ([[2], [5], [0], [3, 6], [1, 4, 7]] :: ·) ++
  out424.map ([[2], [5], [0, 3, 6], [1, 4, 7]] :: ·) ++
  out425.map ([[2, 5], [0, 3, 6], [1, 4, 7]] :: ·) ++ [])

theorem checked426 : fastSearch 3 11 [2, 5, 0, 3, 6, 1, 4, 7] = out426 := by
  rewrite [fastSearch_step, next426]
  have terminal : [2, 5, 0, 3, 6, 1, 4, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [5], [0, 3, 6], [1], [4], [7]] = [2, 5, 6, 3, 0, 1, 4, 7] := rfl
  have step1 : afterEvent [[2, 5], [0], [3], [6], [1, 4], [7]] = [5, 2, 0, 3, 6, 4, 1, 7] := rfl
  have step2 : afterEvent [[2, 5], [0, 3, 6], [1, 4], [7]] = [5, 2, 6, 3, 0, 4, 1, 7] := rfl
  have step3 : afterEvent [[2, 5], [0], [3], [6], [1], [4, 7]] = [5, 2, 0, 3, 6, 1, 7, 4] := rfl
  have step4 : afterEvent [[2, 5], [0, 3, 6], [1], [4, 7]] = [5, 2, 6, 3, 0, 1, 7, 4] := rfl
  have step5 : afterEvent [[2], [5], [0], [3], [6], [1, 4, 7]] = [2, 5, 0, 3, 6, 7, 4, 1] := rfl
  have step6 : afterEvent [[2], [5], [0, 3], [6], [1, 4, 7]] = [2, 5, 3, 0, 6, 7, 4, 1] := rfl
  have step7 : afterEvent [[2], [5], [0], [3, 6], [1, 4, 7]] = [2, 5, 0, 6, 3, 7, 4, 1] := rfl
  have step8 : afterEvent [[2], [5], [0, 3, 6], [1, 4, 7]] = [2, 5, 6, 3, 0, 7, 4, 1] := rfl
  have step9 : afterEvent [[2, 5], [0, 3, 6], [1, 4, 7]] = [5, 2, 6, 3, 0, 7, 4, 1] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked417, checked372, checked418, checked419, checked420, checked421, checked422, checked423, checked424, checked425, out426, List.append_assoc]

def out429 : List Schedule := [] ++ (out426.map ([[2], [0, 5], [3], [1, 6], [4], [7]] :: ·) ++
  out427.map ([[2], [0, 5], [3], [1], [6], [4, 7]] :: ·) ++
  out428.map ([[2], [0], [5], [3], [1, 6], [4, 7]] :: ·) ++ [])

theorem checked429 : fastSearch 3 12 [2, 0, 5, 3, 1, 6, 4, 7] = out429 := by
  rewrite [fastSearch_step, next429]
  have terminal : [2, 0, 5, 3, 1, 6, 4, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0, 5], [3], [1, 6], [4], [7]] = [2, 5, 0, 3, 6, 1, 4, 7] := rfl
  have step1 : afterEvent [[2], [0, 5], [3], [1], [6], [4, 7]] = [2, 5, 0, 3, 1, 6, 7, 4] := rfl
  have step2 : afterEvent [[2], [0], [5], [3], [1, 6], [4, 7]] = [2, 0, 5, 3, 6, 1, 7, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked426, checked427, checked428, out429, List.append_assoc]

def out431 : List Schedule := [] ++ (out384.map ([[2], [0], [1, 3, 5], [4], [7], [6]] :: ·) ++
  out289.map ([[2], [0, 1], [3], [5], [4, 7], [6]] :: ·) ++
  out430.map ([[2], [0, 1, 3, 5], [4, 7], [6]] :: ·) ++ [])

theorem checked431 : fastSearch 3 12 [2, 0, 1, 3, 5, 4, 7, 6] = out431 := by
  rewrite [fastSearch_step, next431]
  have terminal : [2, 0, 1, 3, 5, 4, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0], [1, 3, 5], [4], [7], [6]] = [2, 0, 5, 3, 1, 4, 7, 6] := rfl
  have step1 : afterEvent [[2], [0, 1], [3], [5], [4, 7], [6]] = [2, 1, 0, 3, 5, 7, 4, 6] := rfl
  have step2 : afterEvent [[2], [0, 1, 3, 5], [4, 7], [6]] = [2, 5, 3, 1, 0, 7, 4, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked384, checked289, checked430, out431, List.append_assoc]

def out437 : List Schedule := [] ++ (out433.map ([[2, 5], [0], [3], [1, 7], [4], [6]] :: ·) ++
  out434.map ([[2, 5], [0], [3], [1], [7], [4, 6]] :: ·) ++
  out435.map ([[2], [5], [0], [3], [1, 7], [4, 6]] :: ·) ++
  out436.map ([[2, 5], [0, 3], [1, 7], [4, 6]] :: ·) ++ [])

theorem checked437 : fastSearch 3 11 [2, 5, 0, 3, 1, 7, 4, 6] = out437 := by
  rewrite [fastSearch_step, next437]
  have terminal : [2, 5, 0, 3, 1, 7, 4, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2, 5], [0], [3], [1, 7], [4], [6]] = [5, 2, 0, 3, 7, 1, 4, 6] := rfl
  have step1 : afterEvent [[2, 5], [0], [3], [1], [7], [4, 6]] = [5, 2, 0, 3, 1, 7, 6, 4] := rfl
  have step2 : afterEvent [[2], [5], [0], [3], [1, 7], [4, 6]] = [2, 5, 0, 3, 7, 1, 6, 4] := rfl
  have step3 : afterEvent [[2, 5], [0, 3], [1, 7], [4, 6]] = [5, 2, 3, 0, 7, 1, 6, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked433, checked434, checked435, checked436, out437, List.append_assoc]

def out439 : List Schedule := [] ++ (out432.map ([[2], [0, 5], [3], [1, 4], [7], [6]] :: ·) ++
  out437.map ([[2], [0, 5], [3], [1], [4, 7], [6]] :: ·) ++
  out438.map ([[2], [0], [5], [3], [1, 4, 7], [6]] :: ·) ++ [])

theorem checked439 : fastSearch 3 12 [2, 0, 5, 3, 1, 4, 7, 6] = out439 := by
  rewrite [fastSearch_step, next439]
  have terminal : [2, 0, 5, 3, 1, 4, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0, 5], [3], [1, 4], [7], [6]] = [2, 5, 0, 3, 4, 1, 7, 6] := rfl
  have step1 : afterEvent [[2], [0, 5], [3], [1], [4, 7], [6]] = [2, 5, 0, 3, 1, 7, 4, 6] := rfl
  have step2 : afterEvent [[2], [0], [5], [3], [1, 4, 7], [6]] = [2, 0, 5, 3, 7, 4, 1, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked432, checked437, checked438, out439, List.append_assoc]

def out442 : List Schedule := [] ++ (out395.map ([[0], [2], [1, 3, 5], [7], [6], [4]] :: ·) ++
  out440.map ([[0, 2], [1], [3], [5, 7], [6], [4]] :: ·) ++
  out441.map ([[0, 2], [1, 3, 5, 7], [6], [4]] :: ·) ++ [])

theorem checked442 : fastSearch 3 12 [0, 2, 1, 3, 5, 7, 6, 4] = out442 := by
  rewrite [fastSearch_step, next442]
  have terminal : [0, 2, 1, 3, 5, 7, 6, 4] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0], [2], [1, 3, 5], [7], [6], [4]] = [0, 2, 5, 3, 1, 7, 6, 4] := rfl
  have step1 : afterEvent [[0, 2], [1], [3], [5, 7], [6], [4]] = [2, 0, 1, 3, 7, 5, 6, 4] := rfl
  have step2 : afterEvent [[0, 2], [1, 3, 5, 7], [6], [4]] = [2, 0, 7, 5, 3, 1, 6, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked395, checked440, checked441, out442, List.append_assoc]

def out448 : List Schedule := [] ++ (out443.map ([[0, 2], [3], [1, 5], [7], [6], [4]] :: ·) ++
  out444.map ([[0, 2], [3], [1], [5, 7], [6], [4]] :: ·) ++
  out445.map ([[0], [2], [3], [1, 5, 7], [6], [4]] :: ·) ++
  out446.map ([[0], [2, 3], [1, 5, 7], [6], [4]] :: ·) ++
  out447.map ([[0, 2, 3], [1, 5, 7], [6], [4]] :: ·) ++ [])

theorem checked448 : fastSearch 3 12 [0, 2, 3, 1, 5, 7, 6, 4] = out448 := by
  rewrite [fastSearch_step, next448]
  have terminal : [0, 2, 3, 1, 5, 7, 6, 4] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 2], [3], [1, 5], [7], [6], [4]] = [2, 0, 3, 5, 1, 7, 6, 4] := rfl
  have step1 : afterEvent [[0, 2], [3], [1], [5, 7], [6], [4]] = [2, 0, 3, 1, 7, 5, 6, 4] := rfl
  have step2 : afterEvent [[0], [2], [3], [1, 5, 7], [6], [4]] = [0, 2, 3, 7, 5, 1, 6, 4] := rfl
  have step3 : afterEvent [[0], [2, 3], [1, 5, 7], [6], [4]] = [0, 3, 2, 7, 5, 1, 6, 4] := rfl
  have step4 : afterEvent [[0, 2, 3], [1, 5, 7], [6], [4]] = [3, 2, 0, 7, 5, 1, 6, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4]
  simp only [checked443, checked444, checked445, checked446, checked447, out448, List.append_assoc]

def out452 : List Schedule := [] ++ (out398.map ([[0], [2], [1, 3, 5], [4], [6], [7]] :: ·) ++
  out405.map ([[0, 2], [1], [3], [5], [4, 6], [7]] :: ·) ++
  out429.map ([[0, 2], [1, 3, 5], [4, 6], [7]] :: ·) ++
  out431.map ([[0, 2], [1], [3], [5], [4], [6, 7]] :: ·) ++
  out439.map ([[0, 2], [1, 3, 5], [4], [6, 7]] :: ·) ++
  out442.map ([[0], [2], [1], [3], [5], [4, 6, 7]] :: ·) ++
  out448.map ([[0], [2], [1, 3], [5], [4, 6, 7]] :: ·) ++
  out449.map ([[0], [2], [1], [3, 5], [4, 6, 7]] :: ·) ++
  out450.map ([[0], [2], [1, 3, 5], [4, 6, 7]] :: ·) ++
  out451.map ([[0, 2], [1, 3, 5], [4, 6, 7]] :: ·) ++ [])

theorem checked452 : fastSearch 3 13 [0, 2, 1, 3, 5, 4, 6, 7] = out452 := by
  rewrite [fastSearch_step, next452]
  have terminal : [0, 2, 1, 3, 5, 4, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0], [2], [1, 3, 5], [4], [6], [7]] = [0, 2, 5, 3, 1, 4, 6, 7] := rfl
  have step1 : afterEvent [[0, 2], [1], [3], [5], [4, 6], [7]] = [2, 0, 1, 3, 5, 6, 4, 7] := rfl
  have step2 : afterEvent [[0, 2], [1, 3, 5], [4, 6], [7]] = [2, 0, 5, 3, 1, 6, 4, 7] := rfl
  have step3 : afterEvent [[0, 2], [1], [3], [5], [4], [6, 7]] = [2, 0, 1, 3, 5, 4, 7, 6] := rfl
  have step4 : afterEvent [[0, 2], [1, 3, 5], [4], [6, 7]] = [2, 0, 5, 3, 1, 4, 7, 6] := rfl
  have step5 : afterEvent [[0], [2], [1], [3], [5], [4, 6, 7]] = [0, 2, 1, 3, 5, 7, 6, 4] := rfl
  have step6 : afterEvent [[0], [2], [1, 3], [5], [4, 6, 7]] = [0, 2, 3, 1, 5, 7, 6, 4] := rfl
  have step7 : afterEvent [[0], [2], [1], [3, 5], [4, 6, 7]] = [0, 2, 1, 5, 3, 7, 6, 4] := rfl
  have step8 : afterEvent [[0], [2], [1, 3, 5], [4, 6, 7]] = [0, 2, 5, 3, 1, 7, 6, 4] := rfl
  have step9 : afterEvent [[0, 2], [1, 3, 5], [4, 6, 7]] = [2, 0, 5, 3, 1, 7, 6, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked398, checked405, checked429, checked431, checked439, checked442, checked448, checked449, checked450, checked451, out452, List.append_assoc]

def out456 : List Schedule := [] ++ (out453.map ([[3], [2], [1, 5], [0, 6], [4], [7]] :: ·) ++
  out454.map ([[3], [2], [1, 5], [0], [6], [4, 7]] :: ·) ++
  out455.map ([[3], [2], [1], [5], [0, 6], [4, 7]] :: ·) ++ [])

theorem checked456 : fastSearch 3 12 [3, 2, 1, 5, 0, 6, 4, 7] = out456 := by
  rewrite [fastSearch_step, next456]
  have terminal : [3, 2, 1, 5, 0, 6, 4, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[3], [2], [1, 5], [0, 6], [4], [7]] = [3, 2, 5, 1, 6, 0, 4, 7] := rfl
  have step1 : afterEvent [[3], [2], [1, 5], [0], [6], [4, 7]] = [3, 2, 5, 1, 0, 6, 7, 4] := rfl
  have step2 : afterEvent [[3], [2], [1], [5], [0, 6], [4, 7]] = [3, 2, 1, 5, 6, 0, 7, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked453, checked454, checked455, out456, List.append_assoc]

def out459 : List Schedule := [] ++ (out456.map ([[3], [2], [1], [0, 5], [4, 6], [7]] :: ·) ++
  out457.map ([[3], [2], [1], [0, 5], [4], [6, 7]] :: ·) ++
  out458.map ([[3], [2], [1], [0], [5], [4, 6, 7]] :: ·) ++ [])

theorem checked459 : fastSearch 3 13 [3, 2, 1, 0, 5, 4, 6, 7] = out459 := by
  rewrite [fastSearch_step, next459]
  have terminal : [3, 2, 1, 0, 5, 4, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[3], [2], [1], [0, 5], [4, 6], [7]] = [3, 2, 1, 5, 0, 6, 4, 7] := rfl
  have step1 : afterEvent [[3], [2], [1], [0, 5], [4], [6, 7]] = [3, 2, 1, 5, 0, 4, 7, 6] := rfl
  have step2 : afterEvent [[3], [2], [1], [0], [5], [4, 6, 7]] = [3, 2, 1, 0, 5, 7, 6, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked456, checked457, checked458, out459, List.append_assoc]

def out464 : List Schedule := [] ++ (out461.map ([[1], [0, 5], [4], [3], [2, 6], [7]] :: ·) ++
  out462.map ([[1], [0, 5], [4], [3], [2], [6, 7]] :: ·) ++
  out463.map ([[1], [0], [5], [4], [3], [2, 6, 7]] :: ·) ++ [])

theorem checked464 : fastSearch 3 13 [1, 0, 5, 4, 3, 2, 6, 7] = out464 := by
  rewrite [fastSearch_step, next464]
  have terminal : [1, 0, 5, 4, 3, 2, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 5], [4], [3], [2, 6], [7]] = [1, 5, 0, 4, 3, 6, 2, 7] := rfl
  have step1 : afterEvent [[1], [0, 5], [4], [3], [2], [6, 7]] = [1, 5, 0, 4, 3, 2, 7, 6] := rfl
  have step2 : afterEvent [[1], [0], [5], [4], [3], [2, 6, 7]] = [1, 0, 5, 4, 3, 7, 6, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked461, checked462, checked463, out464, List.append_assoc]

def out481 : List Schedule := [] ++ (out467.map ([[1, 2, 6], [3], [0], [4], [5], [7]] :: ·) ++
  out468.map ([[1, 2], [6], [3], [0, 4], [5], [7]] :: ·) ++
  out469.map ([[1], [2, 6], [3], [0, 4], [5], [7]] :: ·) ++
  out470.map ([[1, 2], [6], [3], [0], [4, 5], [7]] :: ·) ++
  out471.map ([[1], [2, 6], [3], [0], [4, 5], [7]] :: ·) ++
  out472.map ([[1], [2], [6], [3], [0, 4, 5], [7]] :: ·) ++
  out473.map ([[1, 2, 6], [3], [0, 4, 5], [7]] :: ·) ++
  out474.map ([[1, 2], [6], [3], [0], [4], [5, 7]] :: ·) ++
  out475.map ([[1], [2, 6], [3], [0], [4], [5, 7]] :: ·) ++
  out476.map ([[1], [2], [6], [3], [0, 4], [5, 7]] :: ·) ++
  out477.map ([[1, 2, 6], [3], [0, 4], [5, 7]] :: ·) ++
  out478.map ([[1], [2], [6], [3], [0], [4, 5, 7]] :: ·) ++
  out479.map ([[1, 2, 6], [3], [0], [4, 5, 7]] :: ·) ++
  out480.map ([[1, 2, 6], [3], [0, 4, 5, 7]] :: ·) ++ [])

theorem checked481 : fastSearch 3 11 [1, 2, 6, 3, 0, 4, 5, 7] = out481 := by
  rewrite [fastSearch_step, next481]
  have terminal : [1, 2, 6, 3, 0, 4, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 2, 6], [3], [0], [4], [5], [7]] = [6, 2, 1, 3, 0, 4, 5, 7] := rfl
  have step1 : afterEvent [[1, 2], [6], [3], [0, 4], [5], [7]] = [2, 1, 6, 3, 4, 0, 5, 7] := rfl
  have step2 : afterEvent [[1], [2, 6], [3], [0, 4], [5], [7]] = [1, 6, 2, 3, 4, 0, 5, 7] := rfl
  have step3 : afterEvent [[1, 2], [6], [3], [0], [4, 5], [7]] = [2, 1, 6, 3, 0, 5, 4, 7] := rfl
  have step4 : afterEvent [[1], [2, 6], [3], [0], [4, 5], [7]] = [1, 6, 2, 3, 0, 5, 4, 7] := rfl
  have step5 : afterEvent [[1], [2], [6], [3], [0, 4, 5], [7]] = [1, 2, 6, 3, 5, 4, 0, 7] := rfl
  have step6 : afterEvent [[1, 2, 6], [3], [0, 4, 5], [7]] = [6, 2, 1, 3, 5, 4, 0, 7] := rfl
  have step7 : afterEvent [[1, 2], [6], [3], [0], [4], [5, 7]] = [2, 1, 6, 3, 0, 4, 7, 5] := rfl
  have step8 : afterEvent [[1], [2, 6], [3], [0], [4], [5, 7]] = [1, 6, 2, 3, 0, 4, 7, 5] := rfl
  have step9 : afterEvent [[1], [2], [6], [3], [0, 4], [5, 7]] = [1, 2, 6, 3, 4, 0, 7, 5] := rfl
  have step10 : afterEvent [[1, 2, 6], [3], [0, 4], [5, 7]] = [6, 2, 1, 3, 4, 0, 7, 5] := rfl
  have step11 : afterEvent [[1], [2], [6], [3], [0], [4, 5, 7]] = [1, 2, 6, 3, 0, 7, 5, 4] := rfl
  have step12 : afterEvent [[1, 2, 6], [3], [0], [4, 5, 7]] = [6, 2, 1, 3, 0, 7, 5, 4] := rfl
  have step13 : afterEvent [[1, 2, 6], [3], [0, 4, 5, 7]] = [6, 2, 1, 3, 7, 5, 4, 0] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10, step11, step12, step13]
  simp only [checked467, checked468, checked469, checked470, checked471, checked472, checked473, checked474, checked475, checked476, checked477, checked478, checked479, checked480, out481, List.append_assoc]

def out490 : List Schedule := [] ++ (out481.map ([[1], [2], [0, 3, 6], [4], [5], [7]] :: ·) ++
  out265.map ([[1, 2], [0], [3], [6], [4, 5], [7]] :: ·) ++
  out482.map ([[1, 2], [0, 3, 6], [4, 5], [7]] :: ·) ++
  out483.map ([[1, 2], [0], [3], [6], [4], [5, 7]] :: ·) ++
  out484.map ([[1, 2], [0, 3, 6], [4], [5, 7]] :: ·) ++
  out485.map ([[1], [2], [0], [3], [6], [4, 5, 7]] :: ·) ++
  out486.map ([[1], [2], [0, 3], [6], [4, 5, 7]] :: ·) ++
  out487.map ([[1], [2], [0], [3, 6], [4, 5, 7]] :: ·) ++
  out488.map ([[1], [2], [0, 3, 6], [4, 5, 7]] :: ·) ++
  out489.map ([[1, 2], [0, 3, 6], [4, 5, 7]] :: ·) ++ [])

theorem checked490 : fastSearch 3 12 [1, 2, 0, 3, 6, 4, 5, 7] = out490 := by
  rewrite [fastSearch_step, next490]
  have terminal : [1, 2, 0, 3, 6, 4, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [2], [0, 3, 6], [4], [5], [7]] = [1, 2, 6, 3, 0, 4, 5, 7] := rfl
  have step1 : afterEvent [[1, 2], [0], [3], [6], [4, 5], [7]] = [2, 1, 0, 3, 6, 5, 4, 7] := rfl
  have step2 : afterEvent [[1, 2], [0, 3, 6], [4, 5], [7]] = [2, 1, 6, 3, 0, 5, 4, 7] := rfl
  have step3 : afterEvent [[1, 2], [0], [3], [6], [4], [5, 7]] = [2, 1, 0, 3, 6, 4, 7, 5] := rfl
  have step4 : afterEvent [[1, 2], [0, 3, 6], [4], [5, 7]] = [2, 1, 6, 3, 0, 4, 7, 5] := rfl
  have step5 : afterEvent [[1], [2], [0], [3], [6], [4, 5, 7]] = [1, 2, 0, 3, 6, 7, 5, 4] := rfl
  have step6 : afterEvent [[1], [2], [0, 3], [6], [4, 5, 7]] = [1, 2, 3, 0, 6, 7, 5, 4] := rfl
  have step7 : afterEvent [[1], [2], [0], [3, 6], [4, 5, 7]] = [1, 2, 0, 6, 3, 7, 5, 4] := rfl
  have step8 : afterEvent [[1], [2], [0, 3, 6], [4, 5, 7]] = [1, 2, 6, 3, 0, 7, 5, 4] := rfl
  have step9 : afterEvent [[1, 2], [0, 3, 6], [4, 5, 7]] = [2, 1, 6, 3, 0, 7, 5, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked481, checked265, checked482, checked483, checked484, checked485, checked486, checked487, checked488, checked489, out490, List.append_assoc]

def out499 : List Schedule := [] ++ (out492.map ([[1, 2, 4], [3], [0], [6], [7], [5]] :: ·) ++
  out493.map ([[1, 2], [4], [3], [0, 6], [7], [5]] :: ·) ++
  out494.map ([[1], [2, 4], [3], [0, 6], [7], [5]] :: ·) ++
  out495.map ([[1, 2], [4], [3], [0], [6, 7], [5]] :: ·) ++
  out496.map ([[1], [2, 4], [3], [0], [6, 7], [5]] :: ·) ++
  out497.map ([[1], [2], [4], [3], [0, 6, 7], [5]] :: ·) ++
  out498.map ([[1, 2, 4], [3], [0, 6, 7], [5]] :: ·) ++ [])

theorem checked499 : fastSearch 3 11 [1, 2, 4, 3, 0, 6, 7, 5] = out499 := by
  rewrite [fastSearch_step, next499]
  have terminal : [1, 2, 4, 3, 0, 6, 7, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 2, 4], [3], [0], [6], [7], [5]] = [4, 2, 1, 3, 0, 6, 7, 5] := rfl
  have step1 : afterEvent [[1, 2], [4], [3], [0, 6], [7], [5]] = [2, 1, 4, 3, 6, 0, 7, 5] := rfl
  have step2 : afterEvent [[1], [2, 4], [3], [0, 6], [7], [5]] = [1, 4, 2, 3, 6, 0, 7, 5] := rfl
  have step3 : afterEvent [[1, 2], [4], [3], [0], [6, 7], [5]] = [2, 1, 4, 3, 0, 7, 6, 5] := rfl
  have step4 : afterEvent [[1], [2, 4], [3], [0], [6, 7], [5]] = [1, 4, 2, 3, 0, 7, 6, 5] := rfl
  have step5 : afterEvent [[1], [2], [4], [3], [0, 6, 7], [5]] = [1, 2, 4, 3, 7, 6, 0, 5] := rfl
  have step6 : afterEvent [[1, 2, 4], [3], [0, 6, 7], [5]] = [4, 2, 1, 3, 7, 6, 0, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked492, checked493, checked494, checked495, checked496, checked497, checked498, out499, List.append_assoc]

def out507 : List Schedule := [] ++ (out499.map ([[1], [2], [0, 3, 4], [6], [7], [5]] :: ·) ++
  out483.map ([[1, 2], [0], [3], [4, 6], [7], [5]] :: ·) ++
  out500.map ([[1, 2], [0, 3, 4, 6], [7], [5]] :: ·) ++
  out501.map ([[1, 2], [0], [3], [4], [6, 7], [5]] :: ·) ++
  out5.map ([[1, 2], [0, 3, 4], [6, 7], [5]] :: ·) ++
  out502.map ([[1], [2], [0], [3], [4, 6, 7], [5]] :: ·) ++
  out503.map ([[1], [2], [0, 3], [4, 6, 7], [5]] :: ·) ++
  out504.map ([[1, 2], [0], [3, 4, 6, 7], [5]] :: ·) ++
  out505.map ([[1], [2], [0, 3, 4, 6, 7], [5]] :: ·) ++
  out506.map ([[1, 2], [0, 3, 4, 6, 7], [5]] :: ·) ++ [])

theorem checked507 : fastSearch 3 12 [1, 2, 0, 3, 4, 6, 7, 5] = out507 := by
  rewrite [fastSearch_step, next507]
  have terminal : [1, 2, 0, 3, 4, 6, 7, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [2], [0, 3, 4], [6], [7], [5]] = [1, 2, 4, 3, 0, 6, 7, 5] := rfl
  have step1 : afterEvent [[1, 2], [0], [3], [4, 6], [7], [5]] = [2, 1, 0, 3, 6, 4, 7, 5] := rfl
  have step2 : afterEvent [[1, 2], [0, 3, 4, 6], [7], [5]] = [2, 1, 6, 4, 3, 0, 7, 5] := rfl
  have step3 : afterEvent [[1, 2], [0], [3], [4], [6, 7], [5]] = [2, 1, 0, 3, 4, 7, 6, 5] := rfl
  have step4 : afterEvent [[1, 2], [0, 3, 4], [6, 7], [5]] = [2, 1, 4, 3, 0, 7, 6, 5] := rfl
  have step5 : afterEvent [[1], [2], [0], [3], [4, 6, 7], [5]] = [1, 2, 0, 3, 7, 6, 4, 5] := rfl
  have step6 : afterEvent [[1], [2], [0, 3], [4, 6, 7], [5]] = [1, 2, 3, 0, 7, 6, 4, 5] := rfl
  have step7 : afterEvent [[1, 2], [0], [3, 4, 6, 7], [5]] = [2, 1, 0, 7, 6, 4, 3, 5] := rfl
  have step8 : afterEvent [[1], [2], [0, 3, 4, 6, 7], [5]] = [1, 2, 7, 6, 4, 3, 0, 5] := rfl
  have step9 : afterEvent [[1, 2], [0, 3, 4, 6, 7], [5]] = [2, 1, 7, 6, 4, 3, 0, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked499, checked483, checked500, checked501, checked5, checked502, checked503, checked504, checked505, checked506, out507, List.append_assoc]

def out514 : List Schedule := [] ++ (out510.map ([[1, 6], [0], [3], [2, 7], [4], [5]] :: ·) ++
  out511.map ([[1, 6], [0], [3], [2], [7], [4, 5]] :: ·) ++
  out512.map ([[1], [6], [0], [3], [2, 7], [4, 5]] :: ·) ++
  out513.map ([[1, 6], [0, 3], [2, 7], [4, 5]] :: ·) ++ [])

theorem checked514 : fastSearch 3 10 [1, 6, 0, 3, 2, 7, 4, 5] = out514 := by
  rewrite [fastSearch_step, next514]
  have terminal : [1, 6, 0, 3, 2, 7, 4, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 6], [0], [3], [2, 7], [4], [5]] = [6, 1, 0, 3, 7, 2, 4, 5] := rfl
  have step1 : afterEvent [[1, 6], [0], [3], [2], [7], [4, 5]] = [6, 1, 0, 3, 2, 7, 5, 4] := rfl
  have step2 : afterEvent [[1], [6], [0], [3], [2, 7], [4, 5]] = [1, 6, 0, 3, 7, 2, 5, 4] := rfl
  have step3 : afterEvent [[1, 6], [0, 3], [2, 7], [4, 5]] = [6, 1, 3, 0, 7, 2, 5, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked510, checked511, checked512, checked513, out514, List.append_assoc]

def out516 : List Schedule := [] ++ (out509.map ([[1], [0, 6], [3], [2, 4], [7], [5]] :: ·) ++
  out514.map ([[1], [0, 6], [3], [2], [4, 7], [5]] :: ·) ++
  out515.map ([[1], [0], [6], [3], [2, 4, 7], [5]] :: ·) ++ [])

theorem checked516 : fastSearch 3 11 [1, 0, 6, 3, 2, 4, 7, 5] = out516 := by
  rewrite [fastSearch_step, next516]
  have terminal : [1, 0, 6, 3, 2, 4, 7, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 6], [3], [2, 4], [7], [5]] = [1, 6, 0, 3, 4, 2, 7, 5] := rfl
  have step1 : afterEvent [[1], [0, 6], [3], [2], [4, 7], [5]] = [1, 6, 0, 3, 2, 7, 4, 5] := rfl
  have step2 : afterEvent [[1], [0], [6], [3], [2, 4, 7], [5]] = [1, 0, 6, 3, 7, 4, 2, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked509, checked514, checked515, out516, List.append_assoc]

def out524 : List Schedule := [] ++ (out517.map ([[1, 2, 6], [3], [0], [7], [4], [5]] :: ·) ++
  out518.map ([[1, 2], [6], [3], [0, 7], [4], [5]] :: ·) ++
  out519.map ([[1], [2, 6], [3], [0, 7], [4], [5]] :: ·) ++
  out520.map ([[1, 2], [6], [3], [0], [7], [4, 5]] :: ·) ++
  out521.map ([[1], [2, 6], [3], [0], [7], [4, 5]] :: ·) ++
  out522.map ([[1], [2], [6], [3], [0, 7], [4, 5]] :: ·) ++
  out523.map ([[1, 2, 6], [3], [0, 7], [4, 5]] :: ·) ++ [])

theorem checked524 : fastSearch 3 10 [1, 2, 6, 3, 0, 7, 4, 5] = out524 := by
  rewrite [fastSearch_step, next524]
  have terminal : [1, 2, 6, 3, 0, 7, 4, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 2, 6], [3], [0], [7], [4], [5]] = [6, 2, 1, 3, 0, 7, 4, 5] := rfl
  have step1 : afterEvent [[1, 2], [6], [3], [0, 7], [4], [5]] = [2, 1, 6, 3, 7, 0, 4, 5] := rfl
  have step2 : afterEvent [[1], [2, 6], [3], [0, 7], [4], [5]] = [1, 6, 2, 3, 7, 0, 4, 5] := rfl
  have step3 : afterEvent [[1, 2], [6], [3], [0], [7], [4, 5]] = [2, 1, 6, 3, 0, 7, 5, 4] := rfl
  have step4 : afterEvent [[1], [2, 6], [3], [0], [7], [4, 5]] = [1, 6, 2, 3, 0, 7, 5, 4] := rfl
  have step5 : afterEvent [[1], [2], [6], [3], [0, 7], [4, 5]] = [1, 2, 6, 3, 7, 0, 5, 4] := rfl
  have step6 : afterEvent [[1, 2, 6], [3], [0, 7], [4, 5]] = [6, 2, 1, 3, 7, 0, 5, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked517, checked518, checked519, checked520, checked521, checked522, checked523, out524, List.append_assoc]

def out532 : List Schedule := [] ++ (out524.map ([[1], [2], [0, 3, 6], [7], [4], [5]] :: ·) ++
  out525.map ([[1, 2], [0], [3], [6, 7], [4], [5]] :: ·) ++
  out526.map ([[1, 2], [0, 3, 6, 7], [4], [5]] :: ·) ++
  out270.map ([[1, 2], [0], [3], [6], [7], [4, 5]] :: ·) ++
  out271.map ([[1, 2], [0, 3, 6], [7], [4, 5]] :: ·) ++
  out527.map ([[1], [2], [0], [3], [6, 7], [4, 5]] :: ·) ++
  out528.map ([[1, 2], [0, 3], [6, 7], [4, 5]] :: ·) ++
  out529.map ([[1, 2], [0], [3, 6, 7], [4, 5]] :: ·) ++
  out530.map ([[1], [2], [0, 3, 6, 7], [4, 5]] :: ·) ++
  out531.map ([[1, 2], [0, 3, 6, 7], [4, 5]] :: ·) ++ [])

theorem checked532 : fastSearch 3 11 [1, 2, 0, 3, 6, 7, 4, 5] = out532 := by
  rewrite [fastSearch_step, next532]
  have terminal : [1, 2, 0, 3, 6, 7, 4, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [2], [0, 3, 6], [7], [4], [5]] = [1, 2, 6, 3, 0, 7, 4, 5] := rfl
  have step1 : afterEvent [[1, 2], [0], [3], [6, 7], [4], [5]] = [2, 1, 0, 3, 7, 6, 4, 5] := rfl
  have step2 : afterEvent [[1, 2], [0, 3, 6, 7], [4], [5]] = [2, 1, 7, 6, 3, 0, 4, 5] := rfl
  have step3 : afterEvent [[1, 2], [0], [3], [6], [7], [4, 5]] = [2, 1, 0, 3, 6, 7, 5, 4] := rfl
  have step4 : afterEvent [[1, 2], [0, 3, 6], [7], [4, 5]] = [2, 1, 6, 3, 0, 7, 5, 4] := rfl
  have step5 : afterEvent [[1], [2], [0], [3], [6, 7], [4, 5]] = [1, 2, 0, 3, 7, 6, 5, 4] := rfl
  have step6 : afterEvent [[1, 2], [0, 3], [6, 7], [4, 5]] = [2, 1, 3, 0, 7, 6, 5, 4] := rfl
  have step7 : afterEvent [[1, 2], [0], [3, 6, 7], [4, 5]] = [2, 1, 0, 7, 6, 3, 5, 4] := rfl
  have step8 : afterEvent [[1], [2], [0, 3, 6, 7], [4, 5]] = [1, 2, 7, 6, 3, 0, 5, 4] := rfl
  have step9 : afterEvent [[1, 2], [0, 3, 6, 7], [4, 5]] = [2, 1, 7, 6, 3, 0, 5, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked524, checked525, checked526, checked270, checked271, checked527, checked528, checked529, checked530, checked531, out532, List.append_assoc]

def out534 : List Schedule := [] ++ (out516.map ([[1], [0], [2, 3, 6], [4], [7], [5]] :: ·) ++
  out532.map ([[1], [0, 2], [3], [6], [4, 7], [5]] :: ·) ++
  out533.map ([[1], [0, 2, 3, 6], [4, 7], [5]] :: ·) ++ [])

theorem checked534 : fastSearch 3 12 [1, 0, 2, 3, 6, 4, 7, 5] = out534 := by
  rewrite [fastSearch_step, next534]
  have terminal : [1, 0, 2, 3, 6, 4, 7, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0], [2, 3, 6], [4], [7], [5]] = [1, 0, 6, 3, 2, 4, 7, 5] := rfl
  have step1 : afterEvent [[1], [0, 2], [3], [6], [4, 7], [5]] = [1, 2, 0, 3, 6, 7, 4, 5] := rfl
  have step2 : afterEvent [[1], [0, 2, 3, 6], [4, 7], [5]] = [1, 6, 3, 2, 0, 7, 4, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked516, checked532, checked533, out534, List.append_assoc]

def out539 : List Schedule := [] ++ (out535.map ([[1], [3], [2, 6], [0, 7], [4], [5]] :: ·) ++
  out536.map ([[1], [3], [2, 6], [0], [7], [4, 5]] :: ·) ++
  out537.map ([[1], [3], [2], [6], [0, 7], [4, 5]] :: ·) ++
  out538.map ([[1, 3], [2, 6], [0, 7], [4, 5]] :: ·) ++ [])

theorem checked539 : fastSearch 3 11 [1, 3, 2, 6, 0, 7, 4, 5] = out539 := by
  rewrite [fastSearch_step, next539]
  have terminal : [1, 3, 2, 6, 0, 7, 4, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [3], [2, 6], [0, 7], [4], [5]] = [1, 3, 6, 2, 7, 0, 4, 5] := rfl
  have step1 : afterEvent [[1], [3], [2, 6], [0], [7], [4, 5]] = [1, 3, 6, 2, 0, 7, 5, 4] := rfl
  have step2 : afterEvent [[1], [3], [2], [6], [0, 7], [4, 5]] = [1, 3, 2, 6, 7, 0, 5, 4] := rfl
  have step3 : afterEvent [[1, 3], [2, 6], [0, 7], [4, 5]] = [3, 1, 6, 2, 7, 0, 5, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked535, checked536, checked537, checked538, out539, List.append_assoc]

def out540 : List Schedule := [] ++ (out539.map ([[1], [3], [2], [0, 6], [4, 7], [5]] :: ·) ++ [])

theorem checked540 : fastSearch 3 12 [1, 3, 2, 0, 6, 4, 7, 5] = out540 := by
  rewrite [fastSearch_step, next540]
  have terminal : [1, 3, 2, 0, 6, 4, 7, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [3], [2], [0, 6], [4, 7], [5]] = [1, 3, 2, 6, 0, 7, 4, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0]
  simp only [checked539, out540, List.append_assoc]

def out544 : List Schedule := [] ++ (out131.map ([[1], [0], [2, 3, 4], [6], [5], [7]] :: ·) ++
  out490.map ([[1], [0, 2], [3], [4, 6], [5], [7]] :: ·) ++
  out491.map ([[1], [0, 2, 3, 4, 6], [5], [7]] :: ·) ++
  out507.map ([[1], [0, 2], [3], [4], [6], [5, 7]] :: ·) ++
  out508.map ([[1], [0, 2, 3, 4], [6], [5, 7]] :: ·) ++
  out534.map ([[1], [0], [2], [3], [4, 6], [5, 7]] :: ·) ++
  out540.map ([[1], [0, 2, 3], [4, 6], [5, 7]] :: ·) ++
  out541.map ([[1], [0, 2], [3, 4, 6], [5, 7]] :: ·) ++
  out542.map ([[1], [0], [2, 3, 4, 6], [5, 7]] :: ·) ++
  out543.map ([[1], [0, 2, 3, 4, 6], [5, 7]] :: ·) ++ [])

theorem checked544 : fastSearch 3 13 [1, 0, 2, 3, 4, 6, 5, 7] = out544 := by
  rewrite [fastSearch_step, next544]
  have terminal : [1, 0, 2, 3, 4, 6, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0], [2, 3, 4], [6], [5], [7]] = [1, 0, 4, 3, 2, 6, 5, 7] := rfl
  have step1 : afterEvent [[1], [0, 2], [3], [4, 6], [5], [7]] = [1, 2, 0, 3, 6, 4, 5, 7] := rfl
  have step2 : afterEvent [[1], [0, 2, 3, 4, 6], [5], [7]] = [1, 6, 4, 3, 2, 0, 5, 7] := rfl
  have step3 : afterEvent [[1], [0, 2], [3], [4], [6], [5, 7]] = [1, 2, 0, 3, 4, 6, 7, 5] := rfl
  have step4 : afterEvent [[1], [0, 2, 3, 4], [6], [5, 7]] = [1, 4, 3, 2, 0, 6, 7, 5] := rfl
  have step5 : afterEvent [[1], [0], [2], [3], [4, 6], [5, 7]] = [1, 0, 2, 3, 6, 4, 7, 5] := rfl
  have step6 : afterEvent [[1], [0, 2, 3], [4, 6], [5, 7]] = [1, 3, 2, 0, 6, 4, 7, 5] := rfl
  have step7 : afterEvent [[1], [0, 2], [3, 4, 6], [5, 7]] = [1, 2, 0, 6, 4, 3, 7, 5] := rfl
  have step8 : afterEvent [[1], [0], [2, 3, 4, 6], [5, 7]] = [1, 0, 6, 4, 3, 2, 7, 5] := rfl
  have step9 : afterEvent [[1], [0, 2, 3, 4, 6], [5, 7]] = [1, 6, 4, 3, 2, 0, 7, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked131, checked490, checked491, checked507, checked508, checked534, checked540, checked541, checked542, checked543, out544, List.append_assoc]

def out550 : List Schedule := [] ++ (out546.map ([[2], [0, 4], [3], [6], [1, 5], [7]] :: ·) ++
  out547.map ([[2], [0, 4], [3], [6], [1], [5, 7]] :: ·) ++
  out548.map ([[2], [0], [4], [3], [6], [1, 5, 7]] :: ·) ++
  out549.map ([[2], [0], [4], [3, 6], [1, 5, 7]] :: ·) ++ [])

theorem checked550 : fastSearch 3 11 [2, 0, 4, 3, 6, 1, 5, 7] = out550 := by
  rewrite [fastSearch_step, next550]
  have terminal : [2, 0, 4, 3, 6, 1, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0, 4], [3], [6], [1, 5], [7]] = [2, 4, 0, 3, 6, 5, 1, 7] := rfl
  have step1 : afterEvent [[2], [0, 4], [3], [6], [1], [5, 7]] = [2, 4, 0, 3, 6, 1, 7, 5] := rfl
  have step2 : afterEvent [[2], [0], [4], [3], [6], [1, 5, 7]] = [2, 0, 4, 3, 6, 7, 5, 1] := rfl
  have step3 : afterEvent [[2], [0], [4], [3, 6], [1, 5, 7]] = [2, 0, 4, 6, 3, 7, 5, 1] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked546, checked547, checked548, checked549, out550, List.append_assoc]

def out561 : List Schedule := [] ++ (out551.map ([[0], [4], [2, 3, 6], [1], [5], [7]] :: ·) ++
  out552.map ([[0, 4], [2], [3], [6], [1, 5], [7]] :: ·) ++
  out553.map ([[0, 4], [2, 3, 6], [1, 5], [7]] :: ·) ++
  out554.map ([[0, 4], [2], [3], [6], [1], [5, 7]] :: ·) ++
  out555.map ([[0, 4], [2, 3, 6], [1], [5, 7]] :: ·) ++
  out556.map ([[0], [4], [2], [3], [6], [1, 5, 7]] :: ·) ++
  out557.map ([[0], [4], [2, 3], [6], [1, 5, 7]] :: ·) ++
  out558.map ([[0], [4], [2], [3, 6], [1, 5, 7]] :: ·) ++
  out559.map ([[0], [4], [2, 3, 6], [1, 5, 7]] :: ·) ++
  out560.map ([[0, 4], [2, 3, 6], [1, 5, 7]] :: ·) ++ [])

theorem checked561 : fastSearch 3 11 [0, 4, 2, 3, 6, 1, 5, 7] = out561 := by
  rewrite [fastSearch_step, next561]
  have terminal : [0, 4, 2, 3, 6, 1, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0], [4], [2, 3, 6], [1], [5], [7]] = [0, 4, 6, 3, 2, 1, 5, 7] := rfl
  have step1 : afterEvent [[0, 4], [2], [3], [6], [1, 5], [7]] = [4, 0, 2, 3, 6, 5, 1, 7] := rfl
  have step2 : afterEvent [[0, 4], [2, 3, 6], [1, 5], [7]] = [4, 0, 6, 3, 2, 5, 1, 7] := rfl
  have step3 : afterEvent [[0, 4], [2], [3], [6], [1], [5, 7]] = [4, 0, 2, 3, 6, 1, 7, 5] := rfl
  have step4 : afterEvent [[0, 4], [2, 3, 6], [1], [5, 7]] = [4, 0, 6, 3, 2, 1, 7, 5] := rfl
  have step5 : afterEvent [[0], [4], [2], [3], [6], [1, 5, 7]] = [0, 4, 2, 3, 6, 7, 5, 1] := rfl
  have step6 : afterEvent [[0], [4], [2, 3], [6], [1, 5, 7]] = [0, 4, 3, 2, 6, 7, 5, 1] := rfl
  have step7 : afterEvent [[0], [4], [2], [3, 6], [1, 5, 7]] = [0, 4, 2, 6, 3, 7, 5, 1] := rfl
  have step8 : afterEvent [[0], [4], [2, 3, 6], [1, 5, 7]] = [0, 4, 6, 3, 2, 7, 5, 1] := rfl
  have step9 : afterEvent [[0, 4], [2, 3, 6], [1, 5, 7]] = [4, 0, 6, 3, 2, 7, 5, 1] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked551, checked552, checked553, checked554, checked555, checked556, checked557, checked558, checked559, checked560, out561, List.append_assoc]

def out564 : List Schedule := [] ++ (out547.map ([[2], [0, 4], [3], [1, 6], [7], [5]] :: ·) ++
  out562.map ([[2], [0, 4], [3], [1], [6, 7], [5]] :: ·) ++
  out563.map ([[2], [0], [4], [3], [1, 6, 7], [5]] :: ·) ++ [])

theorem checked564 : fastSearch 3 11 [2, 0, 4, 3, 1, 6, 7, 5] = out564 := by
  rewrite [fastSearch_step, next564]
  have terminal : [2, 0, 4, 3, 1, 6, 7, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0, 4], [3], [1, 6], [7], [5]] = [2, 4, 0, 3, 6, 1, 7, 5] := rfl
  have step1 : afterEvent [[2], [0, 4], [3], [1], [6, 7], [5]] = [2, 4, 0, 3, 1, 7, 6, 5] := rfl
  have step2 : afterEvent [[2], [0], [4], [3], [1, 6, 7], [5]] = [2, 0, 4, 3, 7, 6, 1, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked547, checked562, checked563, out564, List.append_assoc]

def out568 : List Schedule := [] ++ (out554.map ([[0, 4], [2], [3], [1, 6], [7], [5]] :: ·) ++
  out565.map ([[0, 4], [2], [3], [1], [6, 7], [5]] :: ·) ++
  out566.map ([[0], [4], [2], [3], [1, 6, 7], [5]] :: ·) ++
  out567.map ([[0], [4], [2, 3], [1, 6, 7], [5]] :: ·) ++ [])

theorem checked568 : fastSearch 3 11 [0, 4, 2, 3, 1, 6, 7, 5] = out568 := by
  rewrite [fastSearch_step, next568]
  have terminal : [0, 4, 2, 3, 1, 6, 7, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 4], [2], [3], [1, 6], [7], [5]] = [4, 0, 2, 3, 6, 1, 7, 5] := rfl
  have step1 : afterEvent [[0, 4], [2], [3], [1], [6, 7], [5]] = [4, 0, 2, 3, 1, 7, 6, 5] := rfl
  have step2 : afterEvent [[0], [4], [2], [3], [1, 6, 7], [5]] = [0, 4, 2, 3, 7, 6, 1, 5] := rfl
  have step3 : afterEvent [[0], [4], [2, 3], [1, 6, 7], [5]] = [0, 4, 3, 2, 7, 6, 1, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked554, checked565, checked566, checked567, out568, List.append_assoc]

def out573 : List Schedule := [] ++ (out569.map ([[0, 2, 4], [3], [6], [1], [7], [5]] :: ·) ++
  out570.map ([[0, 2, 4], [3, 6], [1], [7], [5]] :: ·) ++
  out571.map ([[0, 2], [4], [3], [6], [1, 7], [5]] :: ·) ++
  out572.map ([[0], [2, 4], [3], [6], [1, 7], [5]] :: ·) ++ [])

theorem checked573 : fastSearch 3 11 [0, 2, 4, 3, 6, 1, 7, 5] = out573 := by
  rewrite [fastSearch_step, next573]
  have terminal : [0, 2, 4, 3, 6, 1, 7, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 2, 4], [3], [6], [1], [7], [5]] = [4, 2, 0, 3, 6, 1, 7, 5] := rfl
  have step1 : afterEvent [[0, 2, 4], [3, 6], [1], [7], [5]] = [4, 2, 0, 6, 3, 1, 7, 5] := rfl
  have step2 : afterEvent [[0, 2], [4], [3], [6], [1, 7], [5]] = [2, 0, 4, 3, 6, 7, 1, 5] := rfl
  have step3 : afterEvent [[0], [2, 4], [3], [6], [1, 7], [5]] = [0, 4, 2, 3, 6, 7, 1, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked569, checked570, checked571, checked572, out573, List.append_assoc]

def out575 : List Schedule := [] ++ (out545.map ([[0, 2, 4], [3], [1], [6], [5], [7]] :: ·) ++
  out550.map ([[0, 2], [4], [3], [1, 6], [5], [7]] :: ·) ++
  out561.map ([[0], [2, 4], [3], [1, 6], [5], [7]] :: ·) ++
  out564.map ([[0, 2], [4], [3], [1], [6], [5, 7]] :: ·) ++
  out568.map ([[0], [2, 4], [3], [1], [6], [5, 7]] :: ·) ++
  out573.map ([[0], [2], [4], [3], [1, 6], [5, 7]] :: ·) ++
  out574.map ([[0, 2, 4], [3], [1, 6], [5, 7]] :: ·) ++ [])

theorem checked575 : fastSearch 3 12 [0, 2, 4, 3, 1, 6, 5, 7] = out575 := by
  rewrite [fastSearch_step, next575]
  have terminal : [0, 2, 4, 3, 1, 6, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 2, 4], [3], [1], [6], [5], [7]] = [4, 2, 0, 3, 1, 6, 5, 7] := rfl
  have step1 : afterEvent [[0, 2], [4], [3], [1, 6], [5], [7]] = [2, 0, 4, 3, 6, 1, 5, 7] := rfl
  have step2 : afterEvent [[0], [2, 4], [3], [1, 6], [5], [7]] = [0, 4, 2, 3, 6, 1, 5, 7] := rfl
  have step3 : afterEvent [[0, 2], [4], [3], [1], [6], [5, 7]] = [2, 0, 4, 3, 1, 6, 7, 5] := rfl
  have step4 : afterEvent [[0], [2, 4], [3], [1], [6], [5, 7]] = [0, 4, 2, 3, 1, 6, 7, 5] := rfl
  have step5 : afterEvent [[0], [2], [4], [3], [1, 6], [5, 7]] = [0, 2, 4, 3, 6, 1, 7, 5] := rfl
  have step6 : afterEvent [[0, 2, 4], [3], [1, 6], [5, 7]] = [4, 2, 0, 3, 6, 1, 7, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked545, checked550, checked561, checked564, checked568, checked573, checked574, out575, List.append_assoc]

def out582 : List Schedule := [] ++ (out576.map ([[2], [0, 6], [3], [1, 4], [5], [7]] :: ·) ++
  out577.map ([[2], [0, 6], [3], [1], [4, 5], [7]] :: ·) ++
  out578.map ([[2], [0], [6], [3], [1, 4, 5], [7]] :: ·) ++
  out579.map ([[2], [0, 6], [3], [1], [4], [5, 7]] :: ·) ++
  out580.map ([[2], [0], [6], [3], [1, 4], [5, 7]] :: ·) ++
  out581.map ([[2], [0], [6], [3], [1], [4, 5, 7]] :: ·) ++ [])

theorem checked582 : fastSearch 3 11 [2, 0, 6, 3, 1, 4, 5, 7] = out582 := by
  rewrite [fastSearch_step, next582]
  have terminal : [2, 0, 6, 3, 1, 4, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0, 6], [3], [1, 4], [5], [7]] = [2, 6, 0, 3, 4, 1, 5, 7] := rfl
  have step1 : afterEvent [[2], [0, 6], [3], [1], [4, 5], [7]] = [2, 6, 0, 3, 1, 5, 4, 7] := rfl
  have step2 : afterEvent [[2], [0], [6], [3], [1, 4, 5], [7]] = [2, 0, 6, 3, 5, 4, 1, 7] := rfl
  have step3 : afterEvent [[2], [0, 6], [3], [1], [4], [5, 7]] = [2, 6, 0, 3, 1, 4, 7, 5] := rfl
  have step4 : afterEvent [[2], [0], [6], [3], [1, 4], [5, 7]] = [2, 0, 6, 3, 4, 1, 7, 5] := rfl
  have step5 : afterEvent [[2], [0], [6], [3], [1], [4, 5, 7]] = [2, 0, 6, 3, 1, 7, 5, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5]
  simp only [checked576, checked577, checked578, checked579, checked580, checked581, out582, List.append_assoc]

def out591 : List Schedule := [] ++ (out582.map ([[2], [0], [1, 3, 6], [4], [5], [7]] :: ·) ++
  out265.map ([[2], [0, 1], [3], [6], [4, 5], [7]] :: ·) ++
  out583.map ([[2], [0, 1, 3, 6], [4, 5], [7]] :: ·) ++
  out483.map ([[2], [0, 1], [3], [6], [4], [5, 7]] :: ·) ++
  out584.map ([[2], [0, 1, 3, 6], [4], [5, 7]] :: ·) ++
  out585.map ([[2], [0], [1], [3], [6], [4, 5, 7]] :: ·) ++
  out586.map ([[2], [0], [1, 3], [6], [4, 5, 7]] :: ·) ++
  out587.map ([[2], [0, 1, 3], [6], [4, 5, 7]] :: ·) ++
  out588.map ([[2], [0], [1], [3, 6], [4, 5, 7]] :: ·) ++
  out589.map ([[2], [0], [1, 3, 6], [4, 5, 7]] :: ·) ++
  out590.map ([[2], [0, 1, 3, 6], [4, 5, 7]] :: ·) ++ [])

theorem checked591 : fastSearch 3 12 [2, 0, 1, 3, 6, 4, 5, 7] = out591 := by
  rewrite [fastSearch_step, next591]
  have terminal : [2, 0, 1, 3, 6, 4, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0], [1, 3, 6], [4], [5], [7]] = [2, 0, 6, 3, 1, 4, 5, 7] := rfl
  have step1 : afterEvent [[2], [0, 1], [3], [6], [4, 5], [7]] = [2, 1, 0, 3, 6, 5, 4, 7] := rfl
  have step2 : afterEvent [[2], [0, 1, 3, 6], [4, 5], [7]] = [2, 6, 3, 1, 0, 5, 4, 7] := rfl
  have step3 : afterEvent [[2], [0, 1], [3], [6], [4], [5, 7]] = [2, 1, 0, 3, 6, 4, 7, 5] := rfl
  have step4 : afterEvent [[2], [0, 1, 3, 6], [4], [5, 7]] = [2, 6, 3, 1, 0, 4, 7, 5] := rfl
  have step5 : afterEvent [[2], [0], [1], [3], [6], [4, 5, 7]] = [2, 0, 1, 3, 6, 7, 5, 4] := rfl
  have step6 : afterEvent [[2], [0], [1, 3], [6], [4, 5, 7]] = [2, 0, 3, 1, 6, 7, 5, 4] := rfl
  have step7 : afterEvent [[2], [0, 1, 3], [6], [4, 5, 7]] = [2, 3, 1, 0, 6, 7, 5, 4] := rfl
  have step8 : afterEvent [[2], [0], [1], [3, 6], [4, 5, 7]] = [2, 0, 1, 6, 3, 7, 5, 4] := rfl
  have step9 : afterEvent [[2], [0], [1, 3, 6], [4, 5, 7]] = [2, 0, 6, 3, 1, 7, 5, 4] := rfl
  have step10 : afterEvent [[2], [0, 1, 3, 6], [4, 5, 7]] = [2, 6, 3, 1, 0, 7, 5, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10]
  simp only [checked582, checked265, checked583, checked483, checked584, checked585, checked586, checked587, checked588, checked589, checked590, out591, List.append_assoc]

def out600 : List Schedule := [] ++ (out564.map ([[2], [0], [1, 3, 4], [6], [7], [5]] :: ·) ++
  out483.map ([[2], [0, 1], [3], [4, 6], [7], [5]] :: ·) ++
  out593.map ([[2], [0, 1, 3, 4, 6], [7], [5]] :: ·) ++
  out501.map ([[2], [0, 1], [3], [4], [6, 7], [5]] :: ·) ++
  out594.map ([[2], [0, 1, 3, 4], [6, 7], [5]] :: ·) ++
  out595.map ([[2], [0], [1], [3], [4, 6, 7], [5]] :: ·) ++
  out596.map ([[2], [0], [1, 3], [4, 6, 7], [5]] :: ·) ++
  out597.map ([[2], [0, 1, 3], [4, 6, 7], [5]] :: ·) ++
  out504.map ([[2], [0, 1], [3, 4, 6, 7], [5]] :: ·) ++
  out598.map ([[2], [0], [1, 3, 4, 6, 7], [5]] :: ·) ++
  out599.map ([[2], [0, 1, 3, 4, 6, 7], [5]] :: ·) ++ [])

theorem checked600 : fastSearch 3 12 [2, 0, 1, 3, 4, 6, 7, 5] = out600 := by
  rewrite [fastSearch_step, next600]
  have terminal : [2, 0, 1, 3, 4, 6, 7, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0], [1, 3, 4], [6], [7], [5]] = [2, 0, 4, 3, 1, 6, 7, 5] := rfl
  have step1 : afterEvent [[2], [0, 1], [3], [4, 6], [7], [5]] = [2, 1, 0, 3, 6, 4, 7, 5] := rfl
  have step2 : afterEvent [[2], [0, 1, 3, 4, 6], [7], [5]] = [2, 6, 4, 3, 1, 0, 7, 5] := rfl
  have step3 : afterEvent [[2], [0, 1], [3], [4], [6, 7], [5]] = [2, 1, 0, 3, 4, 7, 6, 5] := rfl
  have step4 : afterEvent [[2], [0, 1, 3, 4], [6, 7], [5]] = [2, 4, 3, 1, 0, 7, 6, 5] := rfl
  have step5 : afterEvent [[2], [0], [1], [3], [4, 6, 7], [5]] = [2, 0, 1, 3, 7, 6, 4, 5] := rfl
  have step6 : afterEvent [[2], [0], [1, 3], [4, 6, 7], [5]] = [2, 0, 3, 1, 7, 6, 4, 5] := rfl
  have step7 : afterEvent [[2], [0, 1, 3], [4, 6, 7], [5]] = [2, 3, 1, 0, 7, 6, 4, 5] := rfl
  have step8 : afterEvent [[2], [0, 1], [3, 4, 6, 7], [5]] = [2, 1, 0, 7, 6, 4, 3, 5] := rfl
  have step9 : afterEvent [[2], [0], [1, 3, 4, 6, 7], [5]] = [2, 0, 7, 6, 4, 3, 1, 5] := rfl
  have step10 : afterEvent [[2], [0, 1, 3, 4, 6, 7], [5]] = [2, 7, 6, 4, 3, 1, 0, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10]
  simp only [checked564, checked483, checked593, checked501, checked594, checked595, checked596, checked597, checked504, checked598, checked599, out600, List.append_assoc]

def out604 : List Schedule := [] ++ (out601.map ([[2], [0, 4], [3], [1, 6], [7], [5]] :: ·) ++
  out602.map ([[2], [0, 4], [3], [1], [6, 7], [5]] :: ·) ++
  out603.map ([[2], [0], [4], [3], [1, 6, 7], [5]] :: ·) ++ [])

theorem checked604 : fastSearch 3 12 [2, 0, 4, 3, 1, 6, 7, 5] = out604 := by
  rewrite [fastSearch_step, next604]
  have terminal : [2, 0, 4, 3, 1, 6, 7, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0, 4], [3], [1, 6], [7], [5]] = [2, 4, 0, 3, 6, 1, 7, 5] := rfl
  have step1 : afterEvent [[2], [0, 4], [3], [1], [6, 7], [5]] = [2, 4, 0, 3, 1, 7, 6, 5] := rfl
  have step2 : afterEvent [[2], [0], [4], [3], [1, 6, 7], [5]] = [2, 0, 4, 3, 7, 6, 1, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked601, checked602, checked603, out604, List.append_assoc]

def out617 : List Schedule := [] ++ (out607.map ([[2], [6], [0, 3, 7], [1], [4], [5]] :: ·) ++
  out608.map ([[2, 6], [0], [3], [7], [1, 4], [5]] :: ·) ++
  out609.map ([[2, 6], [0, 3, 7], [1, 4], [5]] :: ·) ++
  out610.map ([[2, 6], [0], [3], [7], [1], [4, 5]] :: ·) ++
  out611.map ([[2, 6], [0, 3, 7], [1], [4, 5]] :: ·) ++
  out612.map ([[2], [6], [0], [3], [7], [1, 4, 5]] :: ·) ++
  out613.map ([[2], [6], [0, 3], [7], [1, 4, 5]] :: ·) ++
  out614.map ([[2], [6], [0], [3, 7], [1, 4, 5]] :: ·) ++
  out615.map ([[2], [6], [0, 3, 7], [1, 4, 5]] :: ·) ++
  out616.map ([[2, 6], [0, 3, 7], [1, 4, 5]] :: ·) ++ [])

theorem checked617 : fastSearch 3 9 [2, 6, 0, 3, 7, 1, 4, 5] = out617 := by
  rewrite [fastSearch_step, next617]
  have terminal : [2, 6, 0, 3, 7, 1, 4, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [6], [0, 3, 7], [1], [4], [5]] = [2, 6, 7, 3, 0, 1, 4, 5] := rfl
  have step1 : afterEvent [[2, 6], [0], [3], [7], [1, 4], [5]] = [6, 2, 0, 3, 7, 4, 1, 5] := rfl
  have step2 : afterEvent [[2, 6], [0, 3, 7], [1, 4], [5]] = [6, 2, 7, 3, 0, 4, 1, 5] := rfl
  have step3 : afterEvent [[2, 6], [0], [3], [7], [1], [4, 5]] = [6, 2, 0, 3, 7, 1, 5, 4] := rfl
  have step4 : afterEvent [[2, 6], [0, 3, 7], [1], [4, 5]] = [6, 2, 7, 3, 0, 1, 5, 4] := rfl
  have step5 : afterEvent [[2], [6], [0], [3], [7], [1, 4, 5]] = [2, 6, 0, 3, 7, 5, 4, 1] := rfl
  have step6 : afterEvent [[2], [6], [0, 3], [7], [1, 4, 5]] = [2, 6, 3, 0, 7, 5, 4, 1] := rfl
  have step7 : afterEvent [[2], [6], [0], [3, 7], [1, 4, 5]] = [2, 6, 0, 7, 3, 5, 4, 1] := rfl
  have step8 : afterEvent [[2], [6], [0, 3, 7], [1, 4, 5]] = [2, 6, 7, 3, 0, 5, 4, 1] := rfl
  have step9 : afterEvent [[2, 6], [0, 3, 7], [1, 4, 5]] = [6, 2, 7, 3, 0, 5, 4, 1] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked607, checked608, checked609, checked610, checked611, checked612, checked613, checked614, checked615, checked616, out617, List.append_assoc]

def out620 : List Schedule := [] ++ (out617.map ([[2], [0, 6], [3], [1, 7], [4], [5]] :: ·) ++
  out618.map ([[2], [0, 6], [3], [1], [7], [4, 5]] :: ·) ++
  out619.map ([[2], [0], [6], [3], [1, 7], [4, 5]] :: ·) ++ [])

theorem checked620 : fastSearch 3 10 [2, 0, 6, 3, 1, 7, 4, 5] = out620 := by
  rewrite [fastSearch_step, next620]
  have terminal : [2, 0, 6, 3, 1, 7, 4, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0, 6], [3], [1, 7], [4], [5]] = [2, 6, 0, 3, 7, 1, 4, 5] := rfl
  have step1 : afterEvent [[2], [0, 6], [3], [1], [7], [4, 5]] = [2, 6, 0, 3, 1, 7, 5, 4] := rfl
  have step2 : afterEvent [[2], [0], [6], [3], [1, 7], [4, 5]] = [2, 0, 6, 3, 7, 1, 5, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked617, checked618, checked619, out620, List.append_assoc]

def out625 : List Schedule := [] ++ (out621.map ([[0, 6], [2], [3], [1, 7], [4], [5]] :: ·) ++
  out622.map ([[0, 6], [2], [3], [1], [7], [4, 5]] :: ·) ++
  out623.map ([[0], [6], [2], [3], [1, 7], [4, 5]] :: ·) ++
  out624.map ([[0, 6], [2, 3], [1, 7], [4, 5]] :: ·) ++ [])

theorem checked625 : fastSearch 3 10 [0, 6, 2, 3, 1, 7, 4, 5] = out625 := by
  rewrite [fastSearch_step, next625]
  have terminal : [0, 6, 2, 3, 1, 7, 4, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 6], [2], [3], [1, 7], [4], [5]] = [6, 0, 2, 3, 7, 1, 4, 5] := rfl
  have step1 : afterEvent [[0, 6], [2], [3], [1], [7], [4, 5]] = [6, 0, 2, 3, 1, 7, 5, 4] := rfl
  have step2 : afterEvent [[0], [6], [2], [3], [1, 7], [4, 5]] = [0, 6, 2, 3, 7, 1, 5, 4] := rfl
  have step3 : afterEvent [[0, 6], [2, 3], [1, 7], [4, 5]] = [6, 0, 3, 2, 7, 1, 5, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked621, checked622, checked623, checked624, out625, List.append_assoc]

def out628 : List Schedule := [] ++ (out605.map ([[0, 2, 6], [3], [1], [4], [7], [5]] :: ·) ++
  out580.map ([[0, 2], [6], [3], [1, 4], [7], [5]] :: ·) ++
  out606.map ([[0], [2, 6], [3], [1, 4], [7], [5]] :: ·) ++
  out620.map ([[0, 2], [6], [3], [1], [4, 7], [5]] :: ·) ++
  out625.map ([[0], [2, 6], [3], [1], [4, 7], [5]] :: ·) ++
  out626.map ([[0], [2], [6], [3], [1, 4, 7], [5]] :: ·) ++
  out627.map ([[0, 2, 6], [3], [1, 4, 7], [5]] :: ·) ++ [])

theorem checked628 : fastSearch 3 11 [0, 2, 6, 3, 1, 4, 7, 5] = out628 := by
  rewrite [fastSearch_step, next628]
  have terminal : [0, 2, 6, 3, 1, 4, 7, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 2, 6], [3], [1], [4], [7], [5]] = [6, 2, 0, 3, 1, 4, 7, 5] := rfl
  have step1 : afterEvent [[0, 2], [6], [3], [1, 4], [7], [5]] = [2, 0, 6, 3, 4, 1, 7, 5] := rfl
  have step2 : afterEvent [[0], [2, 6], [3], [1, 4], [7], [5]] = [0, 6, 2, 3, 4, 1, 7, 5] := rfl
  have step3 : afterEvent [[0, 2], [6], [3], [1], [4, 7], [5]] = [2, 0, 6, 3, 1, 7, 4, 5] := rfl
  have step4 : afterEvent [[0], [2, 6], [3], [1], [4, 7], [5]] = [0, 6, 2, 3, 1, 7, 4, 5] := rfl
  have step5 : afterEvent [[0], [2], [6], [3], [1, 4, 7], [5]] = [0, 2, 6, 3, 7, 4, 1, 5] := rfl
  have step6 : afterEvent [[0, 2, 6], [3], [1, 4, 7], [5]] = [6, 2, 0, 3, 7, 4, 1, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked605, checked580, checked606, checked620, checked625, checked626, checked627, out628, List.append_assoc]

def out635 : List Schedule := [] ++ (out620.map ([[2], [0], [1, 3, 6], [7], [4], [5]] :: ·) ++
  out525.map ([[2], [0, 1], [3], [6, 7], [4], [5]] :: ·) ++
  out629.map ([[2], [0, 1, 3, 6, 7], [4], [5]] :: ·) ++
  out270.map ([[2], [0, 1], [3], [6], [7], [4, 5]] :: ·) ++
  out630.map ([[2], [0, 1, 3, 6], [7], [4, 5]] :: ·) ++
  out631.map ([[2], [0], [1], [3], [6, 7], [4, 5]] :: ·) ++
  out632.map ([[2], [0, 1, 3], [6, 7], [4, 5]] :: ·) ++
  out529.map ([[2], [0, 1], [3, 6, 7], [4, 5]] :: ·) ++
  out633.map ([[2], [0], [1, 3, 6, 7], [4, 5]] :: ·) ++
  out634.map ([[2], [0, 1, 3, 6, 7], [4, 5]] :: ·) ++ [])

theorem checked635 : fastSearch 3 11 [2, 0, 1, 3, 6, 7, 4, 5] = out635 := by
  rewrite [fastSearch_step, next635]
  have terminal : [2, 0, 1, 3, 6, 7, 4, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0], [1, 3, 6], [7], [4], [5]] = [2, 0, 6, 3, 1, 7, 4, 5] := rfl
  have step1 : afterEvent [[2], [0, 1], [3], [6, 7], [4], [5]] = [2, 1, 0, 3, 7, 6, 4, 5] := rfl
  have step2 : afterEvent [[2], [0, 1, 3, 6, 7], [4], [5]] = [2, 7, 6, 3, 1, 0, 4, 5] := rfl
  have step3 : afterEvent [[2], [0, 1], [3], [6], [7], [4, 5]] = [2, 1, 0, 3, 6, 7, 5, 4] := rfl
  have step4 : afterEvent [[2], [0, 1, 3, 6], [7], [4, 5]] = [2, 6, 3, 1, 0, 7, 5, 4] := rfl
  have step5 : afterEvent [[2], [0], [1], [3], [6, 7], [4, 5]] = [2, 0, 1, 3, 7, 6, 5, 4] := rfl
  have step6 : afterEvent [[2], [0, 1, 3], [6, 7], [4, 5]] = [2, 3, 1, 0, 7, 6, 5, 4] := rfl
  have step7 : afterEvent [[2], [0, 1], [3, 6, 7], [4, 5]] = [2, 1, 0, 7, 6, 3, 5, 4] := rfl
  have step8 : afterEvent [[2], [0], [1, 3, 6, 7], [4, 5]] = [2, 0, 7, 6, 3, 1, 5, 4] := rfl
  have step9 : afterEvent [[2], [0, 1, 3, 6, 7], [4, 5]] = [2, 7, 6, 3, 1, 0, 5, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked620, checked525, checked629, checked270, checked630, checked631, checked632, checked529, checked633, checked634, out635, List.append_assoc]

def out646 : List Schedule := [] ++ (out636.map ([[2], [6], [0, 3, 7], [1], [4], [5]] :: ·) ++
  out637.map ([[2, 6], [0], [3], [7], [1, 4], [5]] :: ·) ++
  out638.map ([[2, 6], [0, 3, 7], [1, 4], [5]] :: ·) ++
  out639.map ([[2, 6], [0], [3], [7], [1], [4, 5]] :: ·) ++
  out640.map ([[2, 6], [0, 3, 7], [1], [4, 5]] :: ·) ++
  out641.map ([[2], [6], [0], [3], [7], [1, 4, 5]] :: ·) ++
  out642.map ([[2], [6], [0, 3], [7], [1, 4, 5]] :: ·) ++
  out643.map ([[2], [6], [0], [3, 7], [1, 4, 5]] :: ·) ++
  out644.map ([[2], [6], [0, 3, 7], [1, 4, 5]] :: ·) ++
  out645.map ([[2, 6], [0, 3, 7], [1, 4, 5]] :: ·) ++ [])

theorem checked646 : fastSearch 3 10 [2, 6, 0, 3, 7, 1, 4, 5] = out646 := by
  rewrite [fastSearch_step, next646]
  have terminal : [2, 6, 0, 3, 7, 1, 4, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [6], [0, 3, 7], [1], [4], [5]] = [2, 6, 7, 3, 0, 1, 4, 5] := rfl
  have step1 : afterEvent [[2, 6], [0], [3], [7], [1, 4], [5]] = [6, 2, 0, 3, 7, 4, 1, 5] := rfl
  have step2 : afterEvent [[2, 6], [0, 3, 7], [1, 4], [5]] = [6, 2, 7, 3, 0, 4, 1, 5] := rfl
  have step3 : afterEvent [[2, 6], [0], [3], [7], [1], [4, 5]] = [6, 2, 0, 3, 7, 1, 5, 4] := rfl
  have step4 : afterEvent [[2, 6], [0, 3, 7], [1], [4, 5]] = [6, 2, 7, 3, 0, 1, 5, 4] := rfl
  have step5 : afterEvent [[2], [6], [0], [3], [7], [1, 4, 5]] = [2, 6, 0, 3, 7, 5, 4, 1] := rfl
  have step6 : afterEvent [[2], [6], [0, 3], [7], [1, 4, 5]] = [2, 6, 3, 0, 7, 5, 4, 1] := rfl
  have step7 : afterEvent [[2], [6], [0], [3, 7], [1, 4, 5]] = [2, 6, 0, 7, 3, 5, 4, 1] := rfl
  have step8 : afterEvent [[2], [6], [0, 3, 7], [1, 4, 5]] = [2, 6, 7, 3, 0, 5, 4, 1] := rfl
  have step9 : afterEvent [[2, 6], [0, 3, 7], [1, 4, 5]] = [6, 2, 7, 3, 0, 5, 4, 1] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked636, checked637, checked638, checked639, checked640, checked641, checked642, checked643, checked644, checked645, out646, List.append_assoc]

def out649 : List Schedule := [] ++ (out646.map ([[2], [0, 6], [3], [1, 7], [4], [5]] :: ·) ++
  out647.map ([[2], [0, 6], [3], [1], [7], [4, 5]] :: ·) ++
  out648.map ([[2], [0], [6], [3], [1, 7], [4, 5]] :: ·) ++ [])

theorem checked649 : fastSearch 3 11 [2, 0, 6, 3, 1, 7, 4, 5] = out649 := by
  rewrite [fastSearch_step, next649]
  have terminal : [2, 0, 6, 3, 1, 7, 4, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0, 6], [3], [1, 7], [4], [5]] = [2, 6, 0, 3, 7, 1, 4, 5] := rfl
  have step1 : afterEvent [[2], [0, 6], [3], [1], [7], [4, 5]] = [2, 6, 0, 3, 1, 7, 5, 4] := rfl
  have step2 : afterEvent [[2], [0], [6], [3], [1, 7], [4, 5]] = [2, 0, 6, 3, 7, 1, 5, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked646, checked647, checked648, out649, List.append_assoc]

def out650 : List Schedule := [] ++ (out628.map ([[0], [2], [1, 3, 6], [4], [7], [5]] :: ·) ++
  out635.map ([[0, 2], [1], [3], [6], [4, 7], [5]] :: ·) ++
  out649.map ([[0, 2], [1, 3, 6], [4, 7], [5]] :: ·) ++ [])

theorem checked650 : fastSearch 3 12 [0, 2, 1, 3, 6, 4, 7, 5] = out650 := by
  rewrite [fastSearch_step, next650]
  have terminal : [0, 2, 1, 3, 6, 4, 7, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0], [2], [1, 3, 6], [4], [7], [5]] = [0, 2, 6, 3, 1, 4, 7, 5] := rfl
  have step1 : afterEvent [[0, 2], [1], [3], [6], [4, 7], [5]] = [2, 0, 1, 3, 6, 7, 4, 5] := rfl
  have step2 : afterEvent [[0, 2], [1, 3, 6], [4, 7], [5]] = [2, 0, 6, 3, 1, 7, 4, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked628, checked635, checked649, out650, List.append_assoc]

def out654 : List Schedule := [] ++ (out651.map ([[2], [0, 3, 6], [1], [7], [4], [5]] :: ·) ++
  out652.map ([[2], [0], [3], [6], [1, 7], [4, 5]] :: ·) ++
  out653.map ([[2], [0, 3, 6], [1, 7], [4, 5]] :: ·) ++ [])

theorem checked654 : fastSearch 3 11 [2, 0, 3, 6, 1, 7, 4, 5] = out654 := by
  rewrite [fastSearch_step, next654]
  have terminal : [2, 0, 3, 6, 1, 7, 4, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0, 3, 6], [1], [7], [4], [5]] = [2, 6, 3, 0, 1, 7, 4, 5] := rfl
  have step1 : afterEvent [[2], [0], [3], [6], [1, 7], [4, 5]] = [2, 0, 3, 6, 7, 1, 5, 4] := rfl
  have step2 : afterEvent [[2], [0, 3, 6], [1, 7], [4, 5]] = [2, 6, 3, 0, 7, 1, 5, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked651, checked652, checked653, out654, List.append_assoc]

def out655 : List Schedule := [] ++ (out654.map ([[2], [0], [3], [1, 6], [4, 7], [5]] :: ·) ++ [])

theorem checked655 : fastSearch 3 12 [2, 0, 3, 1, 6, 4, 7, 5] = out655 := by
  rewrite [fastSearch_step, next655]
  have terminal : [2, 0, 3, 1, 6, 4, 7, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0], [3], [1, 6], [4, 7], [5]] = [2, 0, 3, 6, 1, 7, 4, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0]
  simp only [checked654, out655, List.append_assoc]

def out659 : List Schedule := [] ++ (out575.map ([[0], [2], [1, 3, 4], [6], [5], [7]] :: ·) ++
  out591.map ([[0, 2], [1], [3], [4, 6], [5], [7]] :: ·) ++
  out592.map ([[0, 2], [1, 3, 4, 6], [5], [7]] :: ·) ++
  out600.map ([[0, 2], [1], [3], [4], [6], [5, 7]] :: ·) ++
  out604.map ([[0, 2], [1, 3, 4], [6], [5, 7]] :: ·) ++
  out650.map ([[0], [2], [1], [3], [4, 6], [5, 7]] :: ·) ++
  out655.map ([[0, 2], [1, 3], [4, 6], [5, 7]] :: ·) ++
  out656.map ([[0, 2], [1], [3, 4, 6], [5, 7]] :: ·) ++
  out657.map ([[0], [2], [1, 3, 4, 6], [5, 7]] :: ·) ++
  out658.map ([[0, 2], [1, 3, 4, 6], [5, 7]] :: ·) ++ [])

theorem checked659 : fastSearch 3 13 [0, 2, 1, 3, 4, 6, 5, 7] = out659 := by
  rewrite [fastSearch_step, next659]
  have terminal : [0, 2, 1, 3, 4, 6, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0], [2], [1, 3, 4], [6], [5], [7]] = [0, 2, 4, 3, 1, 6, 5, 7] := rfl
  have step1 : afterEvent [[0, 2], [1], [3], [4, 6], [5], [7]] = [2, 0, 1, 3, 6, 4, 5, 7] := rfl
  have step2 : afterEvent [[0, 2], [1, 3, 4, 6], [5], [7]] = [2, 0, 6, 4, 3, 1, 5, 7] := rfl
  have step3 : afterEvent [[0, 2], [1], [3], [4], [6], [5, 7]] = [2, 0, 1, 3, 4, 6, 7, 5] := rfl
  have step4 : afterEvent [[0, 2], [1, 3, 4], [6], [5, 7]] = [2, 0, 4, 3, 1, 6, 7, 5] := rfl
  have step5 : afterEvent [[0], [2], [1], [3], [4, 6], [5, 7]] = [0, 2, 1, 3, 6, 4, 7, 5] := rfl
  have step6 : afterEvent [[0, 2], [1, 3], [4, 6], [5, 7]] = [2, 0, 3, 1, 6, 4, 7, 5] := rfl
  have step7 : afterEvent [[0, 2], [1], [3, 4, 6], [5, 7]] = [2, 0, 1, 6, 4, 3, 7, 5] := rfl
  have step8 : afterEvent [[0], [2], [1, 3, 4, 6], [5, 7]] = [0, 2, 6, 4, 3, 1, 7, 5] := rfl
  have step9 : afterEvent [[0, 2], [1, 3, 4, 6], [5, 7]] = [2, 0, 6, 4, 3, 1, 7, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked575, checked591, checked592, checked600, checked604, checked650, checked655, checked656, checked657, checked658, out659, List.append_assoc]

def out663 : List Schedule := [] ++ (out660.map ([[3], [2], [1], [0, 4, 6], [5], [7]] :: ·) ++
  out661.map ([[3], [2], [1], [0, 4], [6], [5, 7]] :: ·) ++
  out662.map ([[3], [2], [1], [0], [4, 6], [5, 7]] :: ·) ++ [])

theorem checked663 : fastSearch 3 13 [3, 2, 1, 0, 4, 6, 5, 7] = out663 := by
  rewrite [fastSearch_step, next663]
  have terminal : [3, 2, 1, 0, 4, 6, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[3], [2], [1], [0, 4, 6], [5], [7]] = [3, 2, 1, 6, 4, 0, 5, 7] := rfl
  have step1 : afterEvent [[3], [2], [1], [0, 4], [6], [5, 7]] = [3, 2, 1, 4, 0, 6, 7, 5] := rfl
  have step2 : afterEvent [[3], [2], [1], [0], [4, 6], [5, 7]] = [3, 2, 1, 0, 6, 4, 7, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked660, checked661, checked662, out663, List.append_assoc]

def out675 : List Schedule := [] ++ (out664.map ([[1, 4, 6], [3], [0], [2], [5], [7]] :: ·) ++
  out665.map ([[1, 4], [6], [3], [0, 2], [5], [7]] :: ·) ++
  out666.map ([[1], [4, 6], [3], [0, 2], [5], [7]] :: ·) ++
  out109.map ([[1, 4], [6], [3], [0], [2, 5], [7]] :: ·) ++
  out667.map ([[1], [4, 6], [3], [0], [2, 5], [7]] :: ·) ++
  out668.map ([[1], [4], [6], [3], [0, 2, 5], [7]] :: ·) ++
  out669.map ([[1, 4, 6], [3], [0, 2, 5], [7]] :: ·) ++
  out111.map ([[1, 4], [6], [3], [0], [2], [5, 7]] :: ·) ++
  out670.map ([[1], [4, 6], [3], [0], [2], [5, 7]] :: ·) ++
  out671.map ([[1], [4], [6], [3], [0, 2], [5, 7]] :: ·) ++
  out672.map ([[1, 4, 6], [3], [0, 2], [5, 7]] :: ·) ++
  out115.map ([[1], [4], [6], [3], [0], [2, 5, 7]] :: ·) ++
  out673.map ([[1, 4, 6], [3], [0], [2, 5, 7]] :: ·) ++
  out674.map ([[1, 4, 6], [3], [0, 2, 5, 7]] :: ·) ++ [])

theorem checked675 : fastSearch 3 11 [1, 4, 6, 3, 0, 2, 5, 7] = out675 := by
  rewrite [fastSearch_step, next675]
  have terminal : [1, 4, 6, 3, 0, 2, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 4, 6], [3], [0], [2], [5], [7]] = [6, 4, 1, 3, 0, 2, 5, 7] := rfl
  have step1 : afterEvent [[1, 4], [6], [3], [0, 2], [5], [7]] = [4, 1, 6, 3, 2, 0, 5, 7] := rfl
  have step2 : afterEvent [[1], [4, 6], [3], [0, 2], [5], [7]] = [1, 6, 4, 3, 2, 0, 5, 7] := rfl
  have step3 : afterEvent [[1, 4], [6], [3], [0], [2, 5], [7]] = [4, 1, 6, 3, 0, 5, 2, 7] := rfl
  have step4 : afterEvent [[1], [4, 6], [3], [0], [2, 5], [7]] = [1, 6, 4, 3, 0, 5, 2, 7] := rfl
  have step5 : afterEvent [[1], [4], [6], [3], [0, 2, 5], [7]] = [1, 4, 6, 3, 5, 2, 0, 7] := rfl
  have step6 : afterEvent [[1, 4, 6], [3], [0, 2, 5], [7]] = [6, 4, 1, 3, 5, 2, 0, 7] := rfl
  have step7 : afterEvent [[1, 4], [6], [3], [0], [2], [5, 7]] = [4, 1, 6, 3, 0, 2, 7, 5] := rfl
  have step8 : afterEvent [[1], [4, 6], [3], [0], [2], [5, 7]] = [1, 6, 4, 3, 0, 2, 7, 5] := rfl
  have step9 : afterEvent [[1], [4], [6], [3], [0, 2], [5, 7]] = [1, 4, 6, 3, 2, 0, 7, 5] := rfl
  have step10 : afterEvent [[1, 4, 6], [3], [0, 2], [5, 7]] = [6, 4, 1, 3, 2, 0, 7, 5] := rfl
  have step11 : afterEvent [[1], [4], [6], [3], [0], [2, 5, 7]] = [1, 4, 6, 3, 0, 7, 5, 2] := rfl
  have step12 : afterEvent [[1, 4, 6], [3], [0], [2, 5, 7]] = [6, 4, 1, 3, 0, 7, 5, 2] := rfl
  have step13 : afterEvent [[1, 4, 6], [3], [0, 2, 5, 7]] = [6, 4, 1, 3, 7, 5, 2, 0] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10, step11, step12, step13]
  simp only [checked664, checked665, checked666, checked109, checked667, checked668, checked669, checked111, checked670, checked671, checked672, checked115, checked673, checked674, out675, List.append_assoc]

def out684 : List Schedule := [] ++ (out675.map ([[1], [4], [0, 3, 6], [2], [5], [7]] :: ·) ++
  out162.map ([[1, 4], [0], [3], [6], [2, 5], [7]] :: ·) ++
  out676.map ([[1, 4], [0, 3, 6], [2, 5], [7]] :: ·) ++
  out677.map ([[1, 4], [0], [3], [6], [2], [5, 7]] :: ·) ++
  out678.map ([[1, 4], [0, 3, 6], [2], [5, 7]] :: ·) ++
  out679.map ([[1], [4], [0], [3], [6], [2, 5, 7]] :: ·) ++
  out680.map ([[1], [4], [0, 3], [6], [2, 5, 7]] :: ·) ++
  out681.map ([[1], [4], [0], [3, 6], [2, 5, 7]] :: ·) ++
  out682.map ([[1], [4], [0, 3, 6], [2, 5, 7]] :: ·) ++
  out683.map ([[1, 4], [0, 3, 6], [2, 5, 7]] :: ·) ++ [])

theorem checked684 : fastSearch 3 12 [1, 4, 0, 3, 6, 2, 5, 7] = out684 := by
  rewrite [fastSearch_step, next684]
  have terminal : [1, 4, 0, 3, 6, 2, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [4], [0, 3, 6], [2], [5], [7]] = [1, 4, 6, 3, 0, 2, 5, 7] := rfl
  have step1 : afterEvent [[1, 4], [0], [3], [6], [2, 5], [7]] = [4, 1, 0, 3, 6, 5, 2, 7] := rfl
  have step2 : afterEvent [[1, 4], [0, 3, 6], [2, 5], [7]] = [4, 1, 6, 3, 0, 5, 2, 7] := rfl
  have step3 : afterEvent [[1, 4], [0], [3], [6], [2], [5, 7]] = [4, 1, 0, 3, 6, 2, 7, 5] := rfl
  have step4 : afterEvent [[1, 4], [0, 3, 6], [2], [5, 7]] = [4, 1, 6, 3, 0, 2, 7, 5] := rfl
  have step5 : afterEvent [[1], [4], [0], [3], [6], [2, 5, 7]] = [1, 4, 0, 3, 6, 7, 5, 2] := rfl
  have step6 : afterEvent [[1], [4], [0, 3], [6], [2, 5, 7]] = [1, 4, 3, 0, 6, 7, 5, 2] := rfl
  have step7 : afterEvent [[1], [4], [0], [3, 6], [2, 5, 7]] = [1, 4, 0, 6, 3, 7, 5, 2] := rfl
  have step8 : afterEvent [[1], [4], [0, 3, 6], [2, 5, 7]] = [1, 4, 6, 3, 0, 7, 5, 2] := rfl
  have step9 : afterEvent [[1, 4], [0, 3, 6], [2, 5, 7]] = [4, 1, 6, 3, 0, 7, 5, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked675, checked162, checked676, checked677, checked678, checked679, checked680, checked681, checked682, checked683, out684, List.append_assoc]

def out695 : List Schedule := [] ++ (out686.map ([[1], [4], [0, 3, 6], [7], [2], [5]] :: ·) ++
  out687.map ([[1, 4], [0], [3], [6, 7], [2], [5]] :: ·) ++
  out688.map ([[1, 4], [0, 3, 6, 7], [2], [5]] :: ·) ++
  out689.map ([[1, 4], [0], [3], [6], [7], [2, 5]] :: ·) ++
  out116.map ([[1, 4], [0, 3, 6], [7], [2, 5]] :: ·) ++
  out690.map ([[1], [4], [0], [3], [6, 7], [2, 5]] :: ·) ++
  out691.map ([[1, 4], [0, 3], [6, 7], [2, 5]] :: ·) ++
  out692.map ([[1, 4], [0], [3, 6, 7], [2, 5]] :: ·) ++
  out693.map ([[1], [4], [0, 3, 6, 7], [2, 5]] :: ·) ++
  out694.map ([[1, 4], [0, 3, 6, 7], [2, 5]] :: ·) ++ [])

theorem checked695 : fastSearch 3 11 [1, 4, 0, 3, 6, 7, 2, 5] = out695 := by
  rewrite [fastSearch_step, next695]
  have terminal : [1, 4, 0, 3, 6, 7, 2, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [4], [0, 3, 6], [7], [2], [5]] = [1, 4, 6, 3, 0, 7, 2, 5] := rfl
  have step1 : afterEvent [[1, 4], [0], [3], [6, 7], [2], [5]] = [4, 1, 0, 3, 7, 6, 2, 5] := rfl
  have step2 : afterEvent [[1, 4], [0, 3, 6, 7], [2], [5]] = [4, 1, 7, 6, 3, 0, 2, 5] := rfl
  have step3 : afterEvent [[1, 4], [0], [3], [6], [7], [2, 5]] = [4, 1, 0, 3, 6, 7, 5, 2] := rfl
  have step4 : afterEvent [[1, 4], [0, 3, 6], [7], [2, 5]] = [4, 1, 6, 3, 0, 7, 5, 2] := rfl
  have step5 : afterEvent [[1], [4], [0], [3], [6, 7], [2, 5]] = [1, 4, 0, 3, 7, 6, 5, 2] := rfl
  have step6 : afterEvent [[1, 4], [0, 3], [6, 7], [2, 5]] = [4, 1, 3, 0, 7, 6, 5, 2] := rfl
  have step7 : afterEvent [[1, 4], [0], [3, 6, 7], [2, 5]] = [4, 1, 0, 7, 6, 3, 5, 2] := rfl
  have step8 : afterEvent [[1], [4], [0, 3, 6, 7], [2, 5]] = [1, 4, 7, 6, 3, 0, 5, 2] := rfl
  have step9 : afterEvent [[1, 4], [0, 3, 6, 7], [2, 5]] = [4, 1, 7, 6, 3, 0, 5, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked686, checked687, checked688, checked689, checked116, checked690, checked691, checked692, checked693, checked694, out695, List.append_assoc]

def out696 : List Schedule := [] ++ (out695.map ([[1], [0, 4], [3], [6], [2, 7], [5]] :: ·) ++ [])

theorem checked696 : fastSearch 3 12 [1, 0, 4, 3, 6, 2, 7, 5] = out696 := by
  rewrite [fastSearch_step, next696]
  have terminal : [1, 0, 4, 3, 6, 2, 7, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 4], [3], [6], [2, 7], [5]] = [1, 4, 0, 3, 6, 7, 2, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0]
  simp only [checked695, out696, List.append_assoc]

def out697 : List Schedule := [] ++ (out684.map ([[1], [0, 4], [3], [2, 6], [5], [7]] :: ·) ++
  out685.map ([[1], [0, 4], [3], [2], [6], [5, 7]] :: ·) ++
  out696.map ([[1], [0], [4], [3], [2, 6], [5, 7]] :: ·) ++ [])

theorem checked697 : fastSearch 3 13 [1, 0, 4, 3, 2, 6, 5, 7] = out697 := by
  rewrite [fastSearch_step, next697]
  have terminal : [1, 0, 4, 3, 2, 6, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 4], [3], [2, 6], [5], [7]] = [1, 4, 0, 3, 6, 2, 5, 7] := rfl
  have step1 : afterEvent [[1], [0, 4], [3], [2], [6], [5, 7]] = [1, 4, 0, 3, 2, 6, 7, 5] := rfl
  have step2 : afterEvent [[1], [0], [4], [3], [2, 6], [5, 7]] = [1, 0, 4, 3, 6, 2, 7, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked684, checked685, checked696, out697, List.append_assoc]

def out713 : List Schedule := [] ++ (out703.map ([[0], [6], [1, 3, 5], [2], [4], [7]] :: ·) ++
  out704.map ([[0, 6], [1], [3], [5], [2, 4], [7]] :: ·) ++
  out705.map ([[0, 6], [1, 3, 5], [2, 4], [7]] :: ·) ++
  out706.map ([[0, 6], [1], [3], [5], [2], [4, 7]] :: ·) ++
  out707.map ([[0, 6], [1, 3, 5], [2], [4, 7]] :: ·) ++
  out708.map ([[0], [6], [1], [3], [5], [2, 4, 7]] :: ·) ++
  out709.map ([[0], [6], [1, 3], [5], [2, 4, 7]] :: ·) ++
  out710.map ([[0], [6], [1], [3, 5], [2, 4, 7]] :: ·) ++
  out711.map ([[0], [6], [1, 3, 5], [2, 4, 7]] :: ·) ++
  out712.map ([[0, 6], [1, 3, 5], [2, 4, 7]] :: ·) ++ [])

theorem checked713 : fastSearch 3 11 [0, 6, 1, 3, 5, 2, 4, 7] = out713 := by
  rewrite [fastSearch_step, next713]
  have terminal : [0, 6, 1, 3, 5, 2, 4, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0], [6], [1, 3, 5], [2], [4], [7]] = [0, 6, 5, 3, 1, 2, 4, 7] := rfl
  have step1 : afterEvent [[0, 6], [1], [3], [5], [2, 4], [7]] = [6, 0, 1, 3, 5, 4, 2, 7] := rfl
  have step2 : afterEvent [[0, 6], [1, 3, 5], [2, 4], [7]] = [6, 0, 5, 3, 1, 4, 2, 7] := rfl
  have step3 : afterEvent [[0, 6], [1], [3], [5], [2], [4, 7]] = [6, 0, 1, 3, 5, 2, 7, 4] := rfl
  have step4 : afterEvent [[0, 6], [1, 3, 5], [2], [4, 7]] = [6, 0, 5, 3, 1, 2, 7, 4] := rfl
  have step5 : afterEvent [[0], [6], [1], [3], [5], [2, 4, 7]] = [0, 6, 1, 3, 5, 7, 4, 2] := rfl
  have step6 : afterEvent [[0], [6], [1, 3], [5], [2, 4, 7]] = [0, 6, 3, 1, 5, 7, 4, 2] := rfl
  have step7 : afterEvent [[0], [6], [1], [3, 5], [2, 4, 7]] = [0, 6, 1, 5, 3, 7, 4, 2] := rfl
  have step8 : afterEvent [[0], [6], [1, 3, 5], [2, 4, 7]] = [0, 6, 5, 3, 1, 7, 4, 2] := rfl
  have step9 : afterEvent [[0, 6], [1, 3, 5], [2, 4, 7]] = [6, 0, 5, 3, 1, 7, 4, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked703, checked704, checked705, checked706, checked707, checked708, checked709, checked710, checked711, checked712, out713, List.append_assoc]

def out720 : List Schedule := [] ++ (out716.map ([[0, 1, 6], [3], [5], [2], [7], [4]] :: ·) ++
  out717.map ([[0, 1, 6], [3, 5], [2], [7], [4]] :: ·) ++
  out718.map ([[0, 1], [6], [3], [5], [2, 7], [4]] :: ·) ++
  out719.map ([[0], [1, 6], [3], [5], [2, 7], [4]] :: ·) ++ [])

theorem checked720 : fastSearch 3 11 [0, 1, 6, 3, 5, 2, 7, 4] = out720 := by
  rewrite [fastSearch_step, next720]
  have terminal : [0, 1, 6, 3, 5, 2, 7, 4] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 1, 6], [3], [5], [2], [7], [4]] = [6, 1, 0, 3, 5, 2, 7, 4] := rfl
  have step1 : afterEvent [[0, 1, 6], [3, 5], [2], [7], [4]] = [6, 1, 0, 5, 3, 2, 7, 4] := rfl
  have step2 : afterEvent [[0, 1], [6], [3], [5], [2, 7], [4]] = [1, 0, 6, 3, 5, 7, 2, 4] := rfl
  have step3 : afterEvent [[0], [1, 6], [3], [5], [2, 7], [4]] = [0, 6, 1, 3, 5, 7, 2, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked716, checked717, checked718, checked719, out720, List.append_assoc]

def out722 : List Schedule := [] ++ (out701.map ([[0, 1, 6], [3], [2], [5], [4], [7]] :: ·) ++
  out702.map ([[0, 1], [6], [3], [2, 5], [4], [7]] :: ·) ++
  out713.map ([[0], [1, 6], [3], [2, 5], [4], [7]] :: ·) ++
  out714.map ([[0, 1], [6], [3], [2], [5], [4, 7]] :: ·) ++
  out715.map ([[0], [1, 6], [3], [2], [5], [4, 7]] :: ·) ++
  out720.map ([[0], [1], [6], [3], [2, 5], [4, 7]] :: ·) ++
  out721.map ([[0, 1, 6], [3], [2, 5], [4, 7]] :: ·) ++ [])

theorem checked722 : fastSearch 3 12 [0, 1, 6, 3, 2, 5, 4, 7] = out722 := by
  rewrite [fastSearch_step, next722]
  have terminal : [0, 1, 6, 3, 2, 5, 4, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 1, 6], [3], [2], [5], [4], [7]] = [6, 1, 0, 3, 2, 5, 4, 7] := rfl
  have step1 : afterEvent [[0, 1], [6], [3], [2, 5], [4], [7]] = [1, 0, 6, 3, 5, 2, 4, 7] := rfl
  have step2 : afterEvent [[0], [1, 6], [3], [2, 5], [4], [7]] = [0, 6, 1, 3, 5, 2, 4, 7] := rfl
  have step3 : afterEvent [[0, 1], [6], [3], [2], [5], [4, 7]] = [1, 0, 6, 3, 2, 5, 7, 4] := rfl
  have step4 : afterEvent [[0], [1, 6], [3], [2], [5], [4, 7]] = [0, 6, 1, 3, 2, 5, 7, 4] := rfl
  have step5 : afterEvent [[0], [1], [6], [3], [2, 5], [4, 7]] = [0, 1, 6, 3, 5, 2, 7, 4] := rfl
  have step6 : afterEvent [[0, 1, 6], [3], [2, 5], [4, 7]] = [6, 1, 0, 3, 5, 2, 7, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked701, checked702, checked713, checked714, checked715, checked720, checked721, out722, List.append_assoc]

def out725 : List Schedule := [] ++ (out714.map ([[1], [0], [2, 3, 6], [5], [7], [4]] :: ·) ++
  out485.map ([[1], [0, 2], [3], [6], [5, 7], [4]] :: ·) ++
  out724.map ([[1], [0, 2, 3, 6], [5, 7], [4]] :: ·) ++ [])

theorem checked725 : fastSearch 3 12 [1, 0, 2, 3, 6, 5, 7, 4] = out725 := by
  rewrite [fastSearch_step, next725]
  have terminal : [1, 0, 2, 3, 6, 5, 7, 4] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0], [2, 3, 6], [5], [7], [4]] = [1, 0, 6, 3, 2, 5, 7, 4] := rfl
  have step1 : afterEvent [[1], [0, 2], [3], [6], [5, 7], [4]] = [1, 2, 0, 3, 6, 7, 5, 4] := rfl
  have step2 : afterEvent [[1], [0, 2, 3, 6], [5, 7], [4]] = [1, 6, 3, 2, 0, 7, 5, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked714, checked485, checked724, out725, List.append_assoc]

def out732 : List Schedule := [] ++ (out726.map ([[0, 2, 6], [3], [1], [5], [7], [4]] :: ·) ++
  out727.map ([[0, 2], [6], [3], [1, 5], [7], [4]] :: ·) ++
  out728.map ([[0], [2, 6], [3], [1, 5], [7], [4]] :: ·) ++
  out581.map ([[0, 2], [6], [3], [1], [5, 7], [4]] :: ·) ++
  out729.map ([[0], [2, 6], [3], [1], [5, 7], [4]] :: ·) ++
  out730.map ([[0], [2], [6], [3], [1, 5, 7], [4]] :: ·) ++
  out731.map ([[0, 2, 6], [3], [1, 5, 7], [4]] :: ·) ++ [])

theorem checked732 : fastSearch 3 11 [0, 2, 6, 3, 1, 5, 7, 4] = out732 := by
  rewrite [fastSearch_step, next732]
  have terminal : [0, 2, 6, 3, 1, 5, 7, 4] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 2, 6], [3], [1], [5], [7], [4]] = [6, 2, 0, 3, 1, 5, 7, 4] := rfl
  have step1 : afterEvent [[0, 2], [6], [3], [1, 5], [7], [4]] = [2, 0, 6, 3, 5, 1, 7, 4] := rfl
  have step2 : afterEvent [[0], [2, 6], [3], [1, 5], [7], [4]] = [0, 6, 2, 3, 5, 1, 7, 4] := rfl
  have step3 : afterEvent [[0, 2], [6], [3], [1], [5, 7], [4]] = [2, 0, 6, 3, 1, 7, 5, 4] := rfl
  have step4 : afterEvent [[0], [2, 6], [3], [1], [5, 7], [4]] = [0, 6, 2, 3, 1, 7, 5, 4] := rfl
  have step5 : afterEvent [[0], [2], [6], [3], [1, 5, 7], [4]] = [0, 2, 6, 3, 7, 5, 1, 4] := rfl
  have step6 : afterEvent [[0, 2, 6], [3], [1, 5, 7], [4]] = [6, 2, 0, 3, 7, 5, 1, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked726, checked727, checked728, checked581, checked729, checked730, checked731, out732, List.append_assoc]

def out733 : List Schedule := [] ++ (out732.map ([[0], [2], [1, 3, 6], [5], [7], [4]] :: ·) ++
  out585.map ([[0, 2], [1], [3], [6], [5, 7], [4]] :: ·) ++
  out589.map ([[0, 2], [1, 3, 6], [5, 7], [4]] :: ·) ++ [])

theorem checked733 : fastSearch 3 12 [0, 2, 1, 3, 6, 5, 7, 4] = out733 := by
  rewrite [fastSearch_step, next733]
  have terminal : [0, 2, 1, 3, 6, 5, 7, 4] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0], [2], [1, 3, 6], [5], [7], [4]] = [0, 2, 6, 3, 1, 5, 7, 4] := rfl
  have step1 : afterEvent [[0, 2], [1], [3], [6], [5, 7], [4]] = [2, 0, 1, 3, 6, 7, 5, 4] := rfl
  have step2 : afterEvent [[0, 2], [1, 3, 6], [5, 7], [4]] = [2, 0, 6, 3, 1, 7, 5, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked732, checked585, checked589, out733, List.append_assoc]

def out738 : List Schedule := [] ++ (out7.map ([[0, 1, 2], [3], [6], [5], [4], [7]] :: ·) ++
  out700.map ([[0, 1, 2], [3, 6], [5], [4], [7]] :: ·) ++
  out722.map ([[0], [1], [2, 3, 6], [5], [4], [7]] :: ·) ++
  out723.map ([[0, 1, 2, 3, 6], [5], [4], [7]] :: ·) ++
  out725.map ([[0, 1], [2], [3], [6], [5], [4, 7]] :: ·) ++
  out733.map ([[0], [1, 2], [3], [6], [5], [4, 7]] :: ·) ++
  out734.map ([[0, 1, 2, 3], [6], [5], [4, 7]] :: ·) ++
  out735.map ([[0, 1], [2, 3, 6], [5], [4, 7]] :: ·) ++
  out736.map ([[0], [1, 2, 3, 6], [5], [4, 7]] :: ·) ++
  out737.map ([[0, 1, 2, 3, 6], [5], [4, 7]] :: ·) ++ [])

theorem checked738 : fastSearch 3 13 [0, 1, 2, 3, 6, 5, 4, 7] = out738 := by
  rewrite [fastSearch_step, next738]
  have terminal : [0, 1, 2, 3, 6, 5, 4, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 1, 2], [3], [6], [5], [4], [7]] = [2, 1, 0, 3, 6, 5, 4, 7] := rfl
  have step1 : afterEvent [[0, 1, 2], [3, 6], [5], [4], [7]] = [2, 1, 0, 6, 3, 5, 4, 7] := rfl
  have step2 : afterEvent [[0], [1], [2, 3, 6], [5], [4], [7]] = [0, 1, 6, 3, 2, 5, 4, 7] := rfl
  have step3 : afterEvent [[0, 1, 2, 3, 6], [5], [4], [7]] = [6, 3, 2, 1, 0, 5, 4, 7] := rfl
  have step4 : afterEvent [[0, 1], [2], [3], [6], [5], [4, 7]] = [1, 0, 2, 3, 6, 5, 7, 4] := rfl
  have step5 : afterEvent [[0], [1, 2], [3], [6], [5], [4, 7]] = [0, 2, 1, 3, 6, 5, 7, 4] := rfl
  have step6 : afterEvent [[0, 1, 2, 3], [6], [5], [4, 7]] = [3, 2, 1, 0, 6, 5, 7, 4] := rfl
  have step7 : afterEvent [[0, 1], [2, 3, 6], [5], [4, 7]] = [1, 0, 6, 3, 2, 5, 7, 4] := rfl
  have step8 : afterEvent [[0], [1, 2, 3, 6], [5], [4, 7]] = [0, 6, 3, 2, 1, 5, 7, 4] := rfl
  have step9 : afterEvent [[0, 1, 2, 3, 6], [5], [4, 7]] = [6, 3, 2, 1, 0, 5, 7, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked7, checked700, checked722, checked723, checked725, checked733, checked734, checked735, checked736, checked737, out738, List.append_assoc]

def out747 : List Schedule := [] ++ (out740.map ([[1, 6], [3], [0, 2], [5], [4], [7]] :: ·) ++
  out741.map ([[1, 6], [3], [0], [2, 5], [4], [7]] :: ·) ++
  out742.map ([[1], [6], [3], [0, 2, 5], [4], [7]] :: ·) ++
  out743.map ([[1, 6], [3], [0], [2], [5], [4, 7]] :: ·) ++
  out744.map ([[1], [6], [3], [0, 2], [5], [4, 7]] :: ·) ++
  out745.map ([[1], [6], [3], [0], [2, 5], [4, 7]] :: ·) ++
  out746.map ([[1, 6], [3], [0, 2, 5], [4, 7]] :: ·) ++ [])

theorem checked747 : fastSearch 3 11 [1, 6, 3, 0, 2, 5, 4, 7] = out747 := by
  rewrite [fastSearch_step, next747]
  have terminal : [1, 6, 3, 0, 2, 5, 4, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 6], [3], [0, 2], [5], [4], [7]] = [6, 1, 3, 2, 0, 5, 4, 7] := rfl
  have step1 : afterEvent [[1, 6], [3], [0], [2, 5], [4], [7]] = [6, 1, 3, 0, 5, 2, 4, 7] := rfl
  have step2 : afterEvent [[1], [6], [3], [0, 2, 5], [4], [7]] = [1, 6, 3, 5, 2, 0, 4, 7] := rfl
  have step3 : afterEvent [[1, 6], [3], [0], [2], [5], [4, 7]] = [6, 1, 3, 0, 2, 5, 7, 4] := rfl
  have step4 : afterEvent [[1], [6], [3], [0, 2], [5], [4, 7]] = [1, 6, 3, 2, 0, 5, 7, 4] := rfl
  have step5 : afterEvent [[1], [6], [3], [0], [2, 5], [4, 7]] = [1, 6, 3, 0, 5, 2, 7, 4] := rfl
  have step6 : afterEvent [[1, 6], [3], [0, 2, 5], [4, 7]] = [6, 1, 3, 5, 2, 0, 7, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked740, checked741, checked742, checked743, checked744, checked745, checked746, out747, List.append_assoc]

def out750 : List Schedule := [] ++ (out747.map ([[1], [0, 3, 6], [2], [5], [4], [7]] :: ·) ++
  out748.map ([[1], [0], [3], [6], [2, 5], [4, 7]] :: ·) ++
  out749.map ([[1], [0, 3, 6], [2, 5], [4, 7]] :: ·) ++ [])

theorem checked750 : fastSearch 3 12 [1, 0, 3, 6, 2, 5, 4, 7] = out750 := by
  rewrite [fastSearch_step, next750]
  have terminal : [1, 0, 3, 6, 2, 5, 4, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 3, 6], [2], [5], [4], [7]] = [1, 6, 3, 0, 2, 5, 4, 7] := rfl
  have step1 : afterEvent [[1], [0], [3], [6], [2, 5], [4, 7]] = [1, 0, 3, 6, 5, 2, 7, 4] := rfl
  have step2 : afterEvent [[1], [0, 3, 6], [2, 5], [4, 7]] = [1, 6, 3, 0, 5, 2, 7, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked747, checked748, checked749, out750, List.append_assoc]

def out762 : List Schedule := [] ++ (out752.map ([[0], [1, 3, 6], [2], [5], [7], [4]] :: ·) ++
  out748.map ([[0, 1], [3], [6], [2, 5], [7], [4]] :: ·) ++
  out753.map ([[0, 1, 3, 6], [2, 5], [7], [4]] :: ·) ++
  out754.map ([[0, 1], [3], [6], [2], [5, 7], [4]] :: ·) ++
  out755.map ([[0, 1, 3, 6], [2], [5, 7], [4]] :: ·) ++
  out756.map ([[0], [1], [3], [6], [2, 5, 7], [4]] :: ·) ++
  out757.map ([[0], [1, 3], [6], [2, 5, 7], [4]] :: ·) ++
  out758.map ([[0, 1, 3], [6], [2, 5, 7], [4]] :: ·) ++
  out759.map ([[0], [1], [3, 6], [2, 5, 7], [4]] :: ·) ++
  out760.map ([[0], [1, 3, 6], [2, 5, 7], [4]] :: ·) ++
  out761.map ([[0, 1, 3, 6], [2, 5, 7], [4]] :: ·) ++ [])

theorem checked762 : fastSearch 3 12 [0, 1, 3, 6, 2, 5, 7, 4] = out762 := by
  rewrite [fastSearch_step, next762]
  have terminal : [0, 1, 3, 6, 2, 5, 7, 4] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0], [1, 3, 6], [2], [5], [7], [4]] = [0, 6, 3, 1, 2, 5, 7, 4] := rfl
  have step1 : afterEvent [[0, 1], [3], [6], [2, 5], [7], [4]] = [1, 0, 3, 6, 5, 2, 7, 4] := rfl
  have step2 : afterEvent [[0, 1, 3, 6], [2, 5], [7], [4]] = [6, 3, 1, 0, 5, 2, 7, 4] := rfl
  have step3 : afterEvent [[0, 1], [3], [6], [2], [5, 7], [4]] = [1, 0, 3, 6, 2, 7, 5, 4] := rfl
  have step4 : afterEvent [[0, 1, 3, 6], [2], [5, 7], [4]] = [6, 3, 1, 0, 2, 7, 5, 4] := rfl
  have step5 : afterEvent [[0], [1], [3], [6], [2, 5, 7], [4]] = [0, 1, 3, 6, 7, 5, 2, 4] := rfl
  have step6 : afterEvent [[0], [1, 3], [6], [2, 5, 7], [4]] = [0, 3, 1, 6, 7, 5, 2, 4] := rfl
  have step7 : afterEvent [[0, 1, 3], [6], [2, 5, 7], [4]] = [3, 1, 0, 6, 7, 5, 2, 4] := rfl
  have step8 : afterEvent [[0], [1], [3, 6], [2, 5, 7], [4]] = [0, 1, 6, 3, 7, 5, 2, 4] := rfl
  have step9 : afterEvent [[0], [1, 3, 6], [2, 5, 7], [4]] = [0, 6, 3, 1, 7, 5, 2, 4] := rfl
  have step10 : afterEvent [[0, 1, 3, 6], [2, 5, 7], [4]] = [6, 3, 1, 0, 7, 5, 2, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10]
  simp only [checked752, checked748, checked753, checked754, checked755, checked756, checked757, checked758, checked759, checked760, checked761, out762, List.append_assoc]

def out765 : List Schedule := [] ++ (out763.map ([[3], [1], [0, 6], [2, 5], [7], [4]] :: ·) ++
  out764.map ([[3], [1], [0, 6], [2], [5, 7], [4]] :: ·) ++
  out758.map ([[3], [1], [0], [6], [2, 5, 7], [4]] :: ·) ++ [])

theorem checked765 : fastSearch 3 12 [3, 1, 0, 6, 2, 5, 7, 4] = out765 := by
  rewrite [fastSearch_step, next765]
  have terminal : [3, 1, 0, 6, 2, 5, 7, 4] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[3], [1], [0, 6], [2, 5], [7], [4]] = [3, 1, 6, 0, 5, 2, 7, 4] := rfl
  have step1 : afterEvent [[3], [1], [0, 6], [2], [5, 7], [4]] = [3, 1, 6, 0, 2, 7, 5, 4] := rfl
  have step2 : afterEvent [[3], [1], [0], [6], [2, 5, 7], [4]] = [3, 1, 0, 6, 7, 5, 2, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked763, checked764, checked758, out765, List.append_assoc]

def out766 : List Schedule := [] ++ (out750.map ([[0, 1], [3], [2, 6], [5], [4], [7]] :: ·) ++
  out751.map ([[0, 1], [3], [2], [6], [5], [4, 7]] :: ·) ++
  out762.map ([[0], [1], [3], [2, 6], [5], [4, 7]] :: ·) ++
  out765.map ([[0, 1, 3], [2, 6], [5], [4, 7]] :: ·) ++ [])

theorem checked766 : fastSearch 3 13 [0, 1, 3, 2, 6, 5, 4, 7] = out766 := by
  rewrite [fastSearch_step, next766]
  have terminal : [0, 1, 3, 2, 6, 5, 4, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 1], [3], [2, 6], [5], [4], [7]] = [1, 0, 3, 6, 2, 5, 4, 7] := rfl
  have step1 : afterEvent [[0, 1], [3], [2], [6], [5], [4, 7]] = [1, 0, 3, 2, 6, 5, 7, 4] := rfl
  have step2 : afterEvent [[0], [1], [3], [2, 6], [5], [4, 7]] = [0, 1, 3, 6, 2, 5, 7, 4] := rfl
  have step3 : afterEvent [[0, 1, 3], [2, 6], [5], [4, 7]] = [3, 1, 0, 6, 2, 5, 7, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked750, checked751, checked762, checked765, out766, List.append_assoc]

def out782 : List Schedule := [] ++ (out777.map ([[1, 2, 4], [3], [0], [7], [5], [6]] :: ·) ++
  out778.map ([[1, 2], [4], [3], [0, 7], [5], [6]] :: ·) ++
  out779.map ([[1], [2, 4], [3], [0, 7], [5], [6]] :: ·) ++
  out495.map ([[1, 2], [4], [3], [0], [7], [5, 6]] :: ·) ++
  out496.map ([[1], [2, 4], [3], [0], [7], [5, 6]] :: ·) ++
  out780.map ([[1], [2], [4], [3], [0, 7], [5, 6]] :: ·) ++
  out781.map ([[1, 2, 4], [3], [0, 7], [5, 6]] :: ·) ++ [])

theorem checked782 : fastSearch 3 11 [1, 2, 4, 3, 0, 7, 5, 6] = out782 := by
  rewrite [fastSearch_step, next782]
  have terminal : [1, 2, 4, 3, 0, 7, 5, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 2, 4], [3], [0], [7], [5], [6]] = [4, 2, 1, 3, 0, 7, 5, 6] := rfl
  have step1 : afterEvent [[1, 2], [4], [3], [0, 7], [5], [6]] = [2, 1, 4, 3, 7, 0, 5, 6] := rfl
  have step2 : afterEvent [[1], [2, 4], [3], [0, 7], [5], [6]] = [1, 4, 2, 3, 7, 0, 5, 6] := rfl
  have step3 : afterEvent [[1, 2], [4], [3], [0], [7], [5, 6]] = [2, 1, 4, 3, 0, 7, 6, 5] := rfl
  have step4 : afterEvent [[1], [2, 4], [3], [0], [7], [5, 6]] = [1, 4, 2, 3, 0, 7, 6, 5] := rfl
  have step5 : afterEvent [[1], [2], [4], [3], [0, 7], [5, 6]] = [1, 2, 4, 3, 7, 0, 6, 5] := rfl
  have step6 : afterEvent [[1, 2, 4], [3], [0, 7], [5, 6]] = [4, 2, 1, 3, 7, 0, 6, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked777, checked778, checked779, checked495, checked496, checked780, checked781, out782, List.append_assoc]

def out789 : List Schedule := [] ++ (out783.map ([[2], [1, 7], [3], [0, 4], [5], [6]] :: ·) ++
  out784.map ([[2], [1, 7], [3], [0], [4, 5], [6]] :: ·) ++
  out785.map ([[2], [1], [7], [3], [0, 4, 5], [6]] :: ·) ++
  out786.map ([[2], [1, 7], [3], [0], [4], [5, 6]] :: ·) ++
  out787.map ([[2], [1], [7], [3], [0, 4], [5, 6]] :: ·) ++
  out788.map ([[2], [1], [7], [3], [0], [4, 5, 6]] :: ·) ++ [])

theorem checked789 : fastSearch 3 10 [2, 1, 7, 3, 0, 4, 5, 6] = out789 := by
  rewrite [fastSearch_step, next789]
  have terminal : [2, 1, 7, 3, 0, 4, 5, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1, 7], [3], [0, 4], [5], [6]] = [2, 7, 1, 3, 4, 0, 5, 6] := rfl
  have step1 : afterEvent [[2], [1, 7], [3], [0], [4, 5], [6]] = [2, 7, 1, 3, 0, 5, 4, 6] := rfl
  have step2 : afterEvent [[2], [1], [7], [3], [0, 4, 5], [6]] = [2, 1, 7, 3, 5, 4, 0, 6] := rfl
  have step3 : afterEvent [[2], [1, 7], [3], [0], [4], [5, 6]] = [2, 7, 1, 3, 0, 4, 6, 5] := rfl
  have step4 : afterEvent [[2], [1], [7], [3], [0, 4], [5, 6]] = [2, 1, 7, 3, 4, 0, 6, 5] := rfl
  have step5 : afterEvent [[2], [1], [7], [3], [0], [4, 5, 6]] = [2, 1, 7, 3, 0, 6, 5, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5]
  simp only [checked783, checked784, checked785, checked786, checked787, checked788, out789, List.append_assoc]

def out793 : List Schedule := [] ++ (out789.map ([[2], [1], [0, 3, 7], [4], [5], [6]] :: ·) ++
  out790.map ([[2], [1], [0], [3], [7], [4, 5, 6]] :: ·) ++
  out528.map ([[2], [1], [0, 3], [7], [4, 5, 6]] :: ·) ++
  out791.map ([[2], [1], [0], [3, 7], [4, 5, 6]] :: ·) ++
  out792.map ([[2], [1], [0, 3, 7], [4, 5, 6]] :: ·) ++ [])

theorem checked793 : fastSearch 3 11 [2, 1, 0, 3, 7, 4, 5, 6] = out793 := by
  rewrite [fastSearch_step, next793]
  have terminal : [2, 1, 0, 3, 7, 4, 5, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1], [0, 3, 7], [4], [5], [6]] = [2, 1, 7, 3, 0, 4, 5, 6] := rfl
  have step1 : afterEvent [[2], [1], [0], [3], [7], [4, 5, 6]] = [2, 1, 0, 3, 7, 6, 5, 4] := rfl
  have step2 : afterEvent [[2], [1], [0, 3], [7], [4, 5, 6]] = [2, 1, 3, 0, 7, 6, 5, 4] := rfl
  have step3 : afterEvent [[2], [1], [0], [3, 7], [4, 5, 6]] = [2, 1, 0, 7, 3, 6, 5, 4] := rfl
  have step4 : afterEvent [[2], [1], [0, 3, 7], [4, 5, 6]] = [2, 1, 7, 3, 0, 6, 5, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4]
  simp only [checked789, checked790, checked528, checked791, checked792, out793, List.append_assoc]

def out801 : List Schedule := [] ++ (out795.map ([[1, 2, 7], [3], [0], [4], [6], [5]] :: ·) ++
  out787.map ([[1, 2], [7], [3], [0, 4], [6], [5]] :: ·) ++
  out796.map ([[1], [2, 7], [3], [0, 4], [6], [5]] :: ·) ++
  out797.map ([[1, 2], [7], [3], [0], [4, 6], [5]] :: ·) ++
  out798.map ([[1], [2, 7], [3], [0], [4, 6], [5]] :: ·) ++
  out799.map ([[1], [2], [7], [3], [0, 4, 6], [5]] :: ·) ++
  out800.map ([[1, 2, 7], [3], [0, 4, 6], [5]] :: ·) ++ [])

theorem checked801 : fastSearch 3 10 [1, 2, 7, 3, 0, 4, 6, 5] = out801 := by
  rewrite [fastSearch_step, next801]
  have terminal : [1, 2, 7, 3, 0, 4, 6, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 2, 7], [3], [0], [4], [6], [5]] = [7, 2, 1, 3, 0, 4, 6, 5] := rfl
  have step1 : afterEvent [[1, 2], [7], [3], [0, 4], [6], [5]] = [2, 1, 7, 3, 4, 0, 6, 5] := rfl
  have step2 : afterEvent [[1], [2, 7], [3], [0, 4], [6], [5]] = [1, 7, 2, 3, 4, 0, 6, 5] := rfl
  have step3 : afterEvent [[1, 2], [7], [3], [0], [4, 6], [5]] = [2, 1, 7, 3, 0, 6, 4, 5] := rfl
  have step4 : afterEvent [[1], [2, 7], [3], [0], [4, 6], [5]] = [1, 7, 2, 3, 0, 6, 4, 5] := rfl
  have step5 : afterEvent [[1], [2], [7], [3], [0, 4, 6], [5]] = [1, 2, 7, 3, 6, 4, 0, 5] := rfl
  have step6 : afterEvent [[1, 2, 7], [3], [0, 4, 6], [5]] = [7, 2, 1, 3, 6, 4, 0, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked795, checked787, checked796, checked797, checked798, checked799, checked800, out801, List.append_assoc]

def out803 : List Schedule := [] ++ (out801.map ([[1], [2], [0, 3, 7], [4], [6], [5]] :: ·) ++
  out525.map ([[1, 2], [0], [3], [7], [4, 6], [5]] :: ·) ++
  out802.map ([[1, 2], [0, 3, 7], [4, 6], [5]] :: ·) ++ [])

theorem checked803 : fastSearch 3 11 [1, 2, 0, 3, 7, 4, 6, 5] = out803 := by
  rewrite [fastSearch_step, next803]
  have terminal : [1, 2, 0, 3, 7, 4, 6, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [2], [0, 3, 7], [4], [6], [5]] = [1, 2, 7, 3, 0, 4, 6, 5] := rfl
  have step1 : afterEvent [[1, 2], [0], [3], [7], [4, 6], [5]] = [2, 1, 0, 3, 7, 6, 4, 5] := rfl
  have step2 : afterEvent [[1, 2], [0, 3, 7], [4, 6], [5]] = [2, 1, 7, 3, 0, 6, 4, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked801, checked525, checked802, out803, List.append_assoc]

def out808 : List Schedule := [] ++ (out782.map ([[1], [2], [0, 3, 4], [7], [5], [6]] :: ·) ++
  out793.map ([[1, 2], [0], [3], [4, 7], [5], [6]] :: ·) ++
  out794.map ([[1, 2], [0, 3, 4, 7], [5], [6]] :: ·) ++
  out501.map ([[1, 2], [0], [3], [4], [7], [5, 6]] :: ·) ++
  out5.map ([[1, 2], [0, 3, 4], [7], [5, 6]] :: ·) ++
  out803.map ([[1], [2], [0], [3], [4, 7], [5, 6]] :: ·) ++
  out804.map ([[1, 2], [0, 3], [4, 7], [5, 6]] :: ·) ++
  out805.map ([[1, 2], [0], [3, 4, 7], [5, 6]] :: ·) ++
  out806.map ([[1], [2], [0, 3, 4, 7], [5, 6]] :: ·) ++
  out807.map ([[1, 2], [0, 3, 4, 7], [5, 6]] :: ·) ++ [])

theorem checked808 : fastSearch 3 12 [1, 2, 0, 3, 4, 7, 5, 6] = out808 := by
  rewrite [fastSearch_step, next808]
  have terminal : [1, 2, 0, 3, 4, 7, 5, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [2], [0, 3, 4], [7], [5], [6]] = [1, 2, 4, 3, 0, 7, 5, 6] := rfl
  have step1 : afterEvent [[1, 2], [0], [3], [4, 7], [5], [6]] = [2, 1, 0, 3, 7, 4, 5, 6] := rfl
  have step2 : afterEvent [[1, 2], [0, 3, 4, 7], [5], [6]] = [2, 1, 7, 4, 3, 0, 5, 6] := rfl
  have step3 : afterEvent [[1, 2], [0], [3], [4], [7], [5, 6]] = [2, 1, 0, 3, 4, 7, 6, 5] := rfl
  have step4 : afterEvent [[1, 2], [0, 3, 4], [7], [5, 6]] = [2, 1, 4, 3, 0, 7, 6, 5] := rfl
  have step5 : afterEvent [[1], [2], [0], [3], [4, 7], [5, 6]] = [1, 2, 0, 3, 7, 4, 6, 5] := rfl
  have step6 : afterEvent [[1, 2], [0, 3], [4, 7], [5, 6]] = [2, 1, 3, 0, 7, 4, 6, 5] := rfl
  have step7 : afterEvent [[1, 2], [0], [3, 4, 7], [5, 6]] = [2, 1, 0, 7, 4, 3, 6, 5] := rfl
  have step8 : afterEvent [[1], [2], [0, 3, 4, 7], [5, 6]] = [1, 2, 7, 4, 3, 0, 6, 5] := rfl
  have step9 : afterEvent [[1, 2], [0, 3, 4, 7], [5, 6]] = [2, 1, 7, 4, 3, 0, 6, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked782, checked793, checked794, checked501, checked5, checked803, checked804, checked805, checked806, checked807, out808, List.append_assoc]

def out812 : List Schedule := [] ++ (out810.map ([[1], [0], [2, 3, 7], [5], [4], [6]] :: ·) ++
  out293.map ([[1], [0, 2], [3], [7], [5], [4, 6]] :: ·) ++
  out811.map ([[1], [0, 2, 3, 7], [5], [4, 6]] :: ·) ++ [])

theorem checked812 : fastSearch 3 12 [1, 0, 2, 3, 7, 5, 4, 6] = out812 := by
  rewrite [fastSearch_step, next812]
  have terminal : [1, 0, 2, 3, 7, 5, 4, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0], [2, 3, 7], [5], [4], [6]] = [1, 0, 7, 3, 2, 5, 4, 6] := rfl
  have step1 : afterEvent [[1], [0, 2], [3], [7], [5], [4, 6]] = [1, 2, 0, 3, 7, 5, 6, 4] := rfl
  have step2 : afterEvent [[1], [0, 2, 3, 7], [5], [4, 6]] = [1, 7, 3, 2, 0, 5, 6, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked810, checked293, checked811, out812, List.append_assoc]

def out818 : List Schedule := [] ++ (out175.map ([[1], [0], [2, 3, 4], [5], [7], [6]] :: ·) ++
  out291.map ([[1], [0, 2], [3], [4, 5], [7], [6]] :: ·) ++
  out776.map ([[1], [0, 2, 3, 4, 5], [7], [6]] :: ·) ++
  out808.map ([[1], [0, 2], [3], [4], [5, 7], [6]] :: ·) ++
  out809.map ([[1], [0, 2, 3, 4], [5, 7], [6]] :: ·) ++
  out812.map ([[1], [0], [2], [3], [4, 5, 7], [6]] :: ·) ++
  out813.map ([[1], [0], [2, 3], [4, 5, 7], [6]] :: ·) ++
  out814.map ([[1], [0, 2, 3], [4, 5, 7], [6]] :: ·) ++
  out815.map ([[1], [0, 2], [3, 4, 5, 7], [6]] :: ·) ++
  out816.map ([[1], [0], [2, 3, 4, 5, 7], [6]] :: ·) ++
  out817.map ([[1], [0, 2, 3, 4, 5, 7], [6]] :: ·) ++ [])

theorem checked818 : fastSearch 3 13 [1, 0, 2, 3, 4, 5, 7, 6] = out818 := by
  rewrite [fastSearch_step, next818]
  have terminal : [1, 0, 2, 3, 4, 5, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0], [2, 3, 4], [5], [7], [6]] = [1, 0, 4, 3, 2, 5, 7, 6] := rfl
  have step1 : afterEvent [[1], [0, 2], [3], [4, 5], [7], [6]] = [1, 2, 0, 3, 5, 4, 7, 6] := rfl
  have step2 : afterEvent [[1], [0, 2, 3, 4, 5], [7], [6]] = [1, 5, 4, 3, 2, 0, 7, 6] := rfl
  have step3 : afterEvent [[1], [0, 2], [3], [4], [5, 7], [6]] = [1, 2, 0, 3, 4, 7, 5, 6] := rfl
  have step4 : afterEvent [[1], [0, 2, 3, 4], [5, 7], [6]] = [1, 4, 3, 2, 0, 7, 5, 6] := rfl
  have step5 : afterEvent [[1], [0], [2], [3], [4, 5, 7], [6]] = [1, 0, 2, 3, 7, 5, 4, 6] := rfl
  have step6 : afterEvent [[1], [0], [2, 3], [4, 5, 7], [6]] = [1, 0, 3, 2, 7, 5, 4, 6] := rfl
  have step7 : afterEvent [[1], [0, 2, 3], [4, 5, 7], [6]] = [1, 3, 2, 0, 7, 5, 4, 6] := rfl
  have step8 : afterEvent [[1], [0, 2], [3, 4, 5, 7], [6]] = [1, 2, 0, 7, 5, 4, 3, 6] := rfl
  have step9 : afterEvent [[1], [0], [2, 3, 4, 5, 7], [6]] = [1, 0, 7, 5, 4, 3, 2, 6] := rfl
  have step10 : afterEvent [[1], [0, 2, 3, 4, 5, 7], [6]] = [1, 7, 5, 4, 3, 2, 0, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10]
  simp only [checked175, checked291, checked776, checked808, checked809, checked812, checked813, checked814, checked815, checked816, checked817, out818, List.append_assoc]

def out830 : List Schedule := [] ++ (out820.map ([[2], [4], [0, 3, 5], [7], [1], [6]] :: ·) ++
  out821.map ([[2, 4], [0], [3], [5, 7], [1], [6]] :: ·) ++
  out822.map ([[2, 4], [0, 3, 5, 7], [1], [6]] :: ·) ++
  out823.map ([[2, 4], [0], [3], [5], [7], [1, 6]] :: ·) ++
  out824.map ([[2, 4], [0, 3, 5], [7], [1, 6]] :: ·) ++
  out825.map ([[2], [4], [0], [3], [5, 7], [1, 6]] :: ·) ++
  out826.map ([[2, 4], [0, 3], [5, 7], [1, 6]] :: ·) ++
  out827.map ([[2, 4], [0], [3, 5, 7], [1, 6]] :: ·) ++
  out828.map ([[2], [4], [0, 3, 5, 7], [1, 6]] :: ·) ++
  out829.map ([[2, 4], [0, 3, 5, 7], [1, 6]] :: ·) ++ [])

theorem checked830 : fastSearch 3 10 [2, 4, 0, 3, 5, 7, 1, 6] = out830 := by
  rewrite [fastSearch_step, next830]
  have terminal : [2, 4, 0, 3, 5, 7, 1, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [4], [0, 3, 5], [7], [1], [6]] = [2, 4, 5, 3, 0, 7, 1, 6] := rfl
  have step1 : afterEvent [[2, 4], [0], [3], [5, 7], [1], [6]] = [4, 2, 0, 3, 7, 5, 1, 6] := rfl
  have step2 : afterEvent [[2, 4], [0, 3, 5, 7], [1], [6]] = [4, 2, 7, 5, 3, 0, 1, 6] := rfl
  have step3 : afterEvent [[2, 4], [0], [3], [5], [7], [1, 6]] = [4, 2, 0, 3, 5, 7, 6, 1] := rfl
  have step4 : afterEvent [[2, 4], [0, 3, 5], [7], [1, 6]] = [4, 2, 5, 3, 0, 7, 6, 1] := rfl
  have step5 : afterEvent [[2], [4], [0], [3], [5, 7], [1, 6]] = [2, 4, 0, 3, 7, 5, 6, 1] := rfl
  have step6 : afterEvent [[2, 4], [0, 3], [5, 7], [1, 6]] = [4, 2, 3, 0, 7, 5, 6, 1] := rfl
  have step7 : afterEvent [[2, 4], [0], [3, 5, 7], [1, 6]] = [4, 2, 0, 7, 5, 3, 6, 1] := rfl
  have step8 : afterEvent [[2], [4], [0, 3, 5, 7], [1, 6]] = [2, 4, 7, 5, 3, 0, 6, 1] := rfl
  have step9 : afterEvent [[2, 4], [0, 3, 5, 7], [1, 6]] = [4, 2, 7, 5, 3, 0, 6, 1] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked820, checked821, checked822, checked823, checked824, checked825, checked826, checked827, checked828, checked829, out830, List.append_assoc]

def out831 : List Schedule := [] ++ (out830.map ([[2], [0, 4], [3], [5], [1, 7], [6]] :: ·) ++ [])

theorem checked831 : fastSearch 3 11 [2, 0, 4, 3, 5, 1, 7, 6] = out831 := by
  rewrite [fastSearch_step, next831]
  have terminal : [2, 0, 4, 3, 5, 1, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0, 4], [3], [5], [1, 7], [6]] = [2, 4, 0, 3, 5, 7, 1, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0]
  simp only [checked830, out831, List.append_assoc]

def out834 : List Schedule := [] ++ (out68.map ([[0], [4], [2, 3, 5], [1], [7], [6]] :: ·) ++
  out832.map ([[0, 4], [2], [3], [5], [1, 7], [6]] :: ·) ++
  out833.map ([[0, 4], [2, 3, 5], [1, 7], [6]] :: ·) ++ [])

theorem checked834 : fastSearch 3 11 [0, 4, 2, 3, 5, 1, 7, 6] = out834 := by
  rewrite [fastSearch_step, next834]
  have terminal : [0, 4, 2, 3, 5, 1, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0], [4], [2, 3, 5], [1], [7], [6]] = [0, 4, 5, 3, 2, 1, 7, 6] := rfl
  have step1 : afterEvent [[0, 4], [2], [3], [5], [1, 7], [6]] = [4, 0, 2, 3, 5, 7, 1, 6] := rfl
  have step2 : afterEvent [[0, 4], [2, 3, 5], [1, 7], [6]] = [4, 0, 5, 3, 2, 7, 1, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked68, checked832, checked833, out834, List.append_assoc]

def out844 : List Schedule := [] ++ (out835.map ([[2], [4], [0, 3, 7], [1], [5], [6]] :: ·) ++
  out821.map ([[2, 4], [0], [3], [7], [1, 5], [6]] :: ·) ++
  out836.map ([[2, 4], [0, 3, 7], [1, 5], [6]] :: ·) ++
  out837.map ([[2, 4], [0], [3], [7], [1], [5, 6]] :: ·) ++
  out838.map ([[2, 4], [0, 3, 7], [1], [5, 6]] :: ·) ++
  out839.map ([[2], [4], [0], [3], [7], [1, 5, 6]] :: ·) ++
  out840.map ([[2], [4], [0, 3], [7], [1, 5, 6]] :: ·) ++
  out841.map ([[2], [4], [0], [3, 7], [1, 5, 6]] :: ·) ++
  out842.map ([[2], [4], [0, 3, 7], [1, 5, 6]] :: ·) ++
  out843.map ([[2, 4], [0, 3, 7], [1, 5, 6]] :: ·) ++ [])

theorem checked844 : fastSearch 3 10 [2, 4, 0, 3, 7, 1, 5, 6] = out844 := by
  rewrite [fastSearch_step, next844]
  have terminal : [2, 4, 0, 3, 7, 1, 5, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [4], [0, 3, 7], [1], [5], [6]] = [2, 4, 7, 3, 0, 1, 5, 6] := rfl
  have step1 : afterEvent [[2, 4], [0], [3], [7], [1, 5], [6]] = [4, 2, 0, 3, 7, 5, 1, 6] := rfl
  have step2 : afterEvent [[2, 4], [0, 3, 7], [1, 5], [6]] = [4, 2, 7, 3, 0, 5, 1, 6] := rfl
  have step3 : afterEvent [[2, 4], [0], [3], [7], [1], [5, 6]] = [4, 2, 0, 3, 7, 1, 6, 5] := rfl
  have step4 : afterEvent [[2, 4], [0, 3, 7], [1], [5, 6]] = [4, 2, 7, 3, 0, 1, 6, 5] := rfl
  have step5 : afterEvent [[2], [4], [0], [3], [7], [1, 5, 6]] = [2, 4, 0, 3, 7, 6, 5, 1] := rfl
  have step6 : afterEvent [[2], [4], [0, 3], [7], [1, 5, 6]] = [2, 4, 3, 0, 7, 6, 5, 1] := rfl
  have step7 : afterEvent [[2], [4], [0], [3, 7], [1, 5, 6]] = [2, 4, 0, 7, 3, 6, 5, 1] := rfl
  have step8 : afterEvent [[2], [4], [0, 3, 7], [1, 5, 6]] = [2, 4, 7, 3, 0, 6, 5, 1] := rfl
  have step9 : afterEvent [[2, 4], [0, 3, 7], [1, 5, 6]] = [4, 2, 7, 3, 0, 6, 5, 1] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked835, checked821, checked836, checked837, checked838, checked839, checked840, checked841, checked842, checked843, out844, List.append_assoc]

def out846 : List Schedule := [] ++ (out844.map ([[2], [0, 4], [3], [1, 7], [5], [6]] :: ·) ++
  out562.map ([[2], [0, 4], [3], [1], [7], [5, 6]] :: ·) ++
  out845.map ([[2], [0], [4], [3], [1, 7], [5, 6]] :: ·) ++ [])

theorem checked846 : fastSearch 3 11 [2, 0, 4, 3, 1, 7, 5, 6] = out846 := by
  rewrite [fastSearch_step, next846]
  have terminal : [2, 0, 4, 3, 1, 7, 5, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0, 4], [3], [1, 7], [5], [6]] = [2, 4, 0, 3, 7, 1, 5, 6] := rfl
  have step1 : afterEvent [[2], [0, 4], [3], [1], [7], [5, 6]] = [2, 4, 0, 3, 1, 7, 6, 5] := rfl
  have step2 : afterEvent [[2], [0], [4], [3], [1, 7], [5, 6]] = [2, 0, 4, 3, 7, 1, 6, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked844, checked562, checked845, out846, List.append_assoc]

def out850 : List Schedule := [] ++ (out847.map ([[0, 4], [2], [3], [1, 7], [5], [6]] :: ·) ++
  out565.map ([[0, 4], [2], [3], [1], [7], [5, 6]] :: ·) ++
  out848.map ([[0], [4], [2], [3], [1, 7], [5, 6]] :: ·) ++
  out849.map ([[0, 4], [2, 3], [1, 7], [5, 6]] :: ·) ++ [])

theorem checked850 : fastSearch 3 11 [0, 4, 2, 3, 1, 7, 5, 6] = out850 := by
  rewrite [fastSearch_step, next850]
  have terminal : [0, 4, 2, 3, 1, 7, 5, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 4], [2], [3], [1, 7], [5], [6]] = [4, 0, 2, 3, 7, 1, 5, 6] := rfl
  have step1 : afterEvent [[0, 4], [2], [3], [1], [7], [5, 6]] = [4, 0, 2, 3, 1, 7, 6, 5] := rfl
  have step2 : afterEvent [[0], [4], [2], [3], [1, 7], [5, 6]] = [0, 4, 2, 3, 7, 1, 6, 5] := rfl
  have step3 : afterEvent [[0, 4], [2, 3], [1, 7], [5, 6]] = [4, 0, 3, 2, 7, 1, 6, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked847, checked565, checked848, checked849, out850, List.append_assoc]

def out853 : List Schedule := [] ++ (out819.map ([[0, 2, 4], [3], [1], [5], [7], [6]] :: ·) ++
  out831.map ([[0, 2], [4], [3], [1, 5], [7], [6]] :: ·) ++
  out834.map ([[0], [2, 4], [3], [1, 5], [7], [6]] :: ·) ++
  out846.map ([[0, 2], [4], [3], [1], [5, 7], [6]] :: ·) ++
  out850.map ([[0], [2, 4], [3], [1], [5, 7], [6]] :: ·) ++
  out851.map ([[0], [2], [4], [3], [1, 5, 7], [6]] :: ·) ++
  out852.map ([[0, 2, 4], [3], [1, 5, 7], [6]] :: ·) ++ [])

theorem checked853 : fastSearch 3 12 [0, 2, 4, 3, 1, 5, 7, 6] = out853 := by
  rewrite [fastSearch_step, next853]
  have terminal : [0, 2, 4, 3, 1, 5, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 2, 4], [3], [1], [5], [7], [6]] = [4, 2, 0, 3, 1, 5, 7, 6] := rfl
  have step1 : afterEvent [[0, 2], [4], [3], [1, 5], [7], [6]] = [2, 0, 4, 3, 5, 1, 7, 6] := rfl
  have step2 : afterEvent [[0], [2, 4], [3], [1, 5], [7], [6]] = [0, 4, 2, 3, 5, 1, 7, 6] := rfl
  have step3 : afterEvent [[0, 2], [4], [3], [1], [5, 7], [6]] = [2, 0, 4, 3, 1, 7, 5, 6] := rfl
  have step4 : afterEvent [[0], [2, 4], [3], [1], [5, 7], [6]] = [0, 4, 2, 3, 1, 7, 5, 6] := rfl
  have step5 : afterEvent [[0], [2], [4], [3], [1, 5, 7], [6]] = [0, 2, 4, 3, 7, 5, 1, 6] := rfl
  have step6 : afterEvent [[0, 2, 4], [3], [1, 5, 7], [6]] = [4, 2, 0, 3, 7, 5, 1, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked819, checked831, checked834, checked846, checked850, checked851, checked852, out853, List.append_assoc]

def out860 : List Schedule := [] ++ (out846.map ([[2], [0], [1, 3, 4], [7], [5], [6]] :: ·) ++
  out793.map ([[2], [0, 1], [3], [4, 7], [5], [6]] :: ·) ++
  out855.map ([[2], [0, 1, 3, 4, 7], [5], [6]] :: ·) ++
  out501.map ([[2], [0, 1], [3], [4], [7], [5, 6]] :: ·) ++
  out594.map ([[2], [0, 1, 3, 4], [7], [5, 6]] :: ·) ++
  out856.map ([[2], [0], [1], [3], [4, 7], [5, 6]] :: ·) ++
  out857.map ([[2], [0, 1, 3], [4, 7], [5, 6]] :: ·) ++
  out805.map ([[2], [0, 1], [3, 4, 7], [5, 6]] :: ·) ++
  out858.map ([[2], [0], [1, 3, 4, 7], [5, 6]] :: ·) ++
  out859.map ([[2], [0, 1, 3, 4, 7], [5, 6]] :: ·) ++ [])

theorem checked860 : fastSearch 3 12 [2, 0, 1, 3, 4, 7, 5, 6] = out860 := by
  rewrite [fastSearch_step, next860]
  have terminal : [2, 0, 1, 3, 4, 7, 5, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0], [1, 3, 4], [7], [5], [6]] = [2, 0, 4, 3, 1, 7, 5, 6] := rfl
  have step1 : afterEvent [[2], [0, 1], [3], [4, 7], [5], [6]] = [2, 1, 0, 3, 7, 4, 5, 6] := rfl
  have step2 : afterEvent [[2], [0, 1, 3, 4, 7], [5], [6]] = [2, 7, 4, 3, 1, 0, 5, 6] := rfl
  have step3 : afterEvent [[2], [0, 1], [3], [4], [7], [5, 6]] = [2, 1, 0, 3, 4, 7, 6, 5] := rfl
  have step4 : afterEvent [[2], [0, 1, 3, 4], [7], [5, 6]] = [2, 4, 3, 1, 0, 7, 6, 5] := rfl
  have step5 : afterEvent [[2], [0], [1], [3], [4, 7], [5, 6]] = [2, 0, 1, 3, 7, 4, 6, 5] := rfl
  have step6 : afterEvent [[2], [0, 1, 3], [4, 7], [5, 6]] = [2, 3, 1, 0, 7, 4, 6, 5] := rfl
  have step7 : afterEvent [[2], [0, 1], [3, 4, 7], [5, 6]] = [2, 1, 0, 7, 4, 3, 6, 5] := rfl
  have step8 : afterEvent [[2], [0], [1, 3, 4, 7], [5, 6]] = [2, 0, 7, 4, 3, 1, 6, 5] := rfl
  have step9 : afterEvent [[2], [0, 1, 3, 4, 7], [5, 6]] = [2, 7, 4, 3, 1, 0, 6, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked846, checked793, checked855, checked501, checked594, checked856, checked857, checked805, checked858, checked859, out860, List.append_assoc]

def out871 : List Schedule := [] ++ (out861.map ([[2], [4], [0, 3, 7], [1], [5], [6]] :: ·) ++
  out862.map ([[2, 4], [0], [3], [7], [1, 5], [6]] :: ·) ++
  out863.map ([[2, 4], [0, 3, 7], [1, 5], [6]] :: ·) ++
  out864.map ([[2, 4], [0], [3], [7], [1], [5, 6]] :: ·) ++
  out865.map ([[2, 4], [0, 3, 7], [1], [5, 6]] :: ·) ++
  out866.map ([[2], [4], [0], [3], [7], [1, 5, 6]] :: ·) ++
  out867.map ([[2], [4], [0, 3], [7], [1, 5, 6]] :: ·) ++
  out868.map ([[2], [4], [0], [3, 7], [1, 5, 6]] :: ·) ++
  out869.map ([[2], [4], [0, 3, 7], [1, 5, 6]] :: ·) ++
  out870.map ([[2, 4], [0, 3, 7], [1, 5, 6]] :: ·) ++ [])

theorem checked871 : fastSearch 3 11 [2, 4, 0, 3, 7, 1, 5, 6] = out871 := by
  rewrite [fastSearch_step, next871]
  have terminal : [2, 4, 0, 3, 7, 1, 5, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [4], [0, 3, 7], [1], [5], [6]] = [2, 4, 7, 3, 0, 1, 5, 6] := rfl
  have step1 : afterEvent [[2, 4], [0], [3], [7], [1, 5], [6]] = [4, 2, 0, 3, 7, 5, 1, 6] := rfl
  have step2 : afterEvent [[2, 4], [0, 3, 7], [1, 5], [6]] = [4, 2, 7, 3, 0, 5, 1, 6] := rfl
  have step3 : afterEvent [[2, 4], [0], [3], [7], [1], [5, 6]] = [4, 2, 0, 3, 7, 1, 6, 5] := rfl
  have step4 : afterEvent [[2, 4], [0, 3, 7], [1], [5, 6]] = [4, 2, 7, 3, 0, 1, 6, 5] := rfl
  have step5 : afterEvent [[2], [4], [0], [3], [7], [1, 5, 6]] = [2, 4, 0, 3, 7, 6, 5, 1] := rfl
  have step6 : afterEvent [[2], [4], [0, 3], [7], [1, 5, 6]] = [2, 4, 3, 0, 7, 6, 5, 1] := rfl
  have step7 : afterEvent [[2], [4], [0], [3, 7], [1, 5, 6]] = [2, 4, 0, 7, 3, 6, 5, 1] := rfl
  have step8 : afterEvent [[2], [4], [0, 3, 7], [1, 5, 6]] = [2, 4, 7, 3, 0, 6, 5, 1] := rfl
  have step9 : afterEvent [[2, 4], [0, 3, 7], [1, 5, 6]] = [4, 2, 7, 3, 0, 6, 5, 1] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked861, checked862, checked863, checked864, checked865, checked866, checked867, checked868, checked869, checked870, out871, List.append_assoc]

def out873 : List Schedule := [] ++ (out871.map ([[2], [0, 4], [3], [1, 7], [5], [6]] :: ·) ++
  out602.map ([[2], [0, 4], [3], [1], [7], [5, 6]] :: ·) ++
  out872.map ([[2], [0], [4], [3], [1, 7], [5, 6]] :: ·) ++ [])

theorem checked873 : fastSearch 3 12 [2, 0, 4, 3, 1, 7, 5, 6] = out873 := by
  rewrite [fastSearch_step, next873]
  have terminal : [2, 0, 4, 3, 1, 7, 5, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0, 4], [3], [1, 7], [5], [6]] = [2, 4, 0, 3, 7, 1, 5, 6] := rfl
  have step1 : afterEvent [[2], [0, 4], [3], [1], [7], [5, 6]] = [2, 4, 0, 3, 1, 7, 6, 5] := rfl
  have step2 : afterEvent [[2], [0], [4], [3], [1, 7], [5, 6]] = [2, 0, 4, 3, 7, 1, 6, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked871, checked602, checked872, out873, List.append_assoc]

def out881 : List Schedule := [] ++ (out874.map ([[0, 2, 7], [3], [1], [5], [4], [6]] :: ·) ++
  out875.map ([[0, 2], [7], [3], [1, 5], [4], [6]] :: ·) ++
  out876.map ([[0], [2, 7], [3], [1, 5], [4], [6]] :: ·) ++
  out877.map ([[0, 2], [7], [3], [1], [5], [4, 6]] :: ·) ++
  out878.map ([[0], [2, 7], [3], [1], [5], [4, 6]] :: ·) ++
  out879.map ([[0], [2], [7], [3], [1, 5], [4, 6]] :: ·) ++
  out880.map ([[0, 2, 7], [3], [1, 5], [4, 6]] :: ·) ++ [])

theorem checked881 : fastSearch 3 11 [0, 2, 7, 3, 1, 5, 4, 6] = out881 := by
  rewrite [fastSearch_step, next881]
  have terminal : [0, 2, 7, 3, 1, 5, 4, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 2, 7], [3], [1], [5], [4], [6]] = [7, 2, 0, 3, 1, 5, 4, 6] := rfl
  have step1 : afterEvent [[0, 2], [7], [3], [1, 5], [4], [6]] = [2, 0, 7, 3, 5, 1, 4, 6] := rfl
  have step2 : afterEvent [[0], [2, 7], [3], [1, 5], [4], [6]] = [0, 7, 2, 3, 5, 1, 4, 6] := rfl
  have step3 : afterEvent [[0, 2], [7], [3], [1], [5], [4, 6]] = [2, 0, 7, 3, 1, 5, 6, 4] := rfl
  have step4 : afterEvent [[0], [2, 7], [3], [1], [5], [4, 6]] = [0, 7, 2, 3, 1, 5, 6, 4] := rfl
  have step5 : afterEvent [[0], [2], [7], [3], [1, 5], [4, 6]] = [0, 2, 7, 3, 5, 1, 6, 4] := rfl
  have step6 : afterEvent [[0, 2, 7], [3], [1, 5], [4, 6]] = [7, 2, 0, 3, 5, 1, 6, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked874, checked875, checked876, checked877, checked878, checked879, checked880, out881, List.append_assoc]

def out883 : List Schedule := [] ++ (out881.map ([[0], [2], [1, 3, 7], [5], [4], [6]] :: ·) ++
  out440.map ([[0, 2], [1], [3], [7], [5], [4, 6]] :: ·) ++
  out882.map ([[0, 2], [1, 3, 7], [5], [4, 6]] :: ·) ++ [])

theorem checked883 : fastSearch 3 12 [0, 2, 1, 3, 7, 5, 4, 6] = out883 := by
  rewrite [fastSearch_step, next883]
  have terminal : [0, 2, 1, 3, 7, 5, 4, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0], [2], [1, 3, 7], [5], [4], [6]] = [0, 2, 7, 3, 1, 5, 4, 6] := rfl
  have step1 : afterEvent [[0, 2], [1], [3], [7], [5], [4, 6]] = [2, 0, 1, 3, 7, 5, 6, 4] := rfl
  have step2 : afterEvent [[0, 2], [1, 3, 7], [5], [4, 6]] = [2, 0, 7, 3, 1, 5, 6, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked881, checked440, checked882, out883, List.append_assoc]

def out887 : List Schedule := [] ++ (out884.map ([[2], [0, 3, 7], [1], [5], [4], [6]] :: ·) ++
  out885.map ([[2], [0], [3], [7], [1, 5], [4, 6]] :: ·) ++
  out886.map ([[2], [0, 3, 7], [1, 5], [4, 6]] :: ·) ++ [])

theorem checked887 : fastSearch 3 11 [2, 0, 3, 7, 1, 5, 4, 6] = out887 := by
  rewrite [fastSearch_step, next887]
  have terminal : [2, 0, 3, 7, 1, 5, 4, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0, 3, 7], [1], [5], [4], [6]] = [2, 7, 3, 0, 1, 5, 4, 6] := rfl
  have step1 : afterEvent [[2], [0], [3], [7], [1, 5], [4, 6]] = [2, 0, 3, 7, 5, 1, 6, 4] := rfl
  have step2 : afterEvent [[2], [0, 3, 7], [1, 5], [4, 6]] = [2, 7, 3, 0, 5, 1, 6, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked884, checked885, checked886, out887, List.append_assoc]

def out890 : List Schedule := [] ++ (out887.map ([[0, 2], [3], [1, 7], [5], [4], [6]] :: ·) ++
  out444.map ([[0, 2], [3], [1], [7], [5], [4, 6]] :: ·) ++
  out888.map ([[0], [2], [3], [1, 7], [5], [4, 6]] :: ·) ++
  out889.map ([[0, 2, 3], [1, 7], [5], [4, 6]] :: ·) ++ [])

theorem checked890 : fastSearch 3 12 [0, 2, 3, 1, 7, 5, 4, 6] = out890 := by
  rewrite [fastSearch_step, next890]
  have terminal : [0, 2, 3, 1, 7, 5, 4, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 2], [3], [1, 7], [5], [4], [6]] = [2, 0, 3, 7, 1, 5, 4, 6] := rfl
  have step1 : afterEvent [[0, 2], [3], [1], [7], [5], [4, 6]] = [2, 0, 3, 1, 7, 5, 6, 4] := rfl
  have step2 : afterEvent [[0], [2], [3], [1, 7], [5], [4, 6]] = [0, 2, 3, 7, 1, 5, 6, 4] := rfl
  have step3 : afterEvent [[0, 2, 3], [1, 7], [5], [4, 6]] = [3, 2, 0, 7, 1, 5, 6, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked887, checked444, checked888, checked889, out890, List.append_assoc]

def out894 : List Schedule := [] ++ (out853.map ([[0], [2], [1, 3, 4], [5], [7], [6]] :: ·) ++
  out431.map ([[0, 2], [1], [3], [4, 5], [7], [6]] :: ·) ++
  out854.map ([[0, 2], [1, 3, 4, 5], [7], [6]] :: ·) ++
  out860.map ([[0, 2], [1], [3], [4], [5, 7], [6]] :: ·) ++
  out873.map ([[0, 2], [1, 3, 4], [5, 7], [6]] :: ·) ++
  out883.map ([[0], [2], [1], [3], [4, 5, 7], [6]] :: ·) ++
  out890.map ([[0], [2], [1, 3], [4, 5, 7], [6]] :: ·) ++
  out891.map ([[0, 2], [1], [3, 4, 5, 7], [6]] :: ·) ++
  out892.map ([[0], [2], [1, 3, 4, 5, 7], [6]] :: ·) ++
  out893.map ([[0, 2], [1, 3, 4, 5, 7], [6]] :: ·) ++ [])

theorem checked894 : fastSearch 3 13 [0, 2, 1, 3, 4, 5, 7, 6] = out894 := by
  rewrite [fastSearch_step, next894]
  have terminal : [0, 2, 1, 3, 4, 5, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0], [2], [1, 3, 4], [5], [7], [6]] = [0, 2, 4, 3, 1, 5, 7, 6] := rfl
  have step1 : afterEvent [[0, 2], [1], [3], [4, 5], [7], [6]] = [2, 0, 1, 3, 5, 4, 7, 6] := rfl
  have step2 : afterEvent [[0, 2], [1, 3, 4, 5], [7], [6]] = [2, 0, 5, 4, 3, 1, 7, 6] := rfl
  have step3 : afterEvent [[0, 2], [1], [3], [4], [5, 7], [6]] = [2, 0, 1, 3, 4, 7, 5, 6] := rfl
  have step4 : afterEvent [[0, 2], [1, 3, 4], [5, 7], [6]] = [2, 0, 4, 3, 1, 7, 5, 6] := rfl
  have step5 : afterEvent [[0], [2], [1], [3], [4, 5, 7], [6]] = [0, 2, 1, 3, 7, 5, 4, 6] := rfl
  have step6 : afterEvent [[0], [2], [1, 3], [4, 5, 7], [6]] = [0, 2, 3, 1, 7, 5, 4, 6] := rfl
  have step7 : afterEvent [[0, 2], [1], [3, 4, 5, 7], [6]] = [2, 0, 1, 7, 5, 4, 3, 6] := rfl
  have step8 : afterEvent [[0], [2], [1, 3, 4, 5, 7], [6]] = [0, 2, 7, 5, 4, 3, 1, 6] := rfl
  have step9 : afterEvent [[0, 2], [1, 3, 4, 5, 7], [6]] = [2, 0, 7, 5, 4, 3, 1, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked853, checked431, checked854, checked860, checked873, checked883, checked890, checked891, checked892, checked893, out894, List.append_assoc]

def out899 : List Schedule := [] ++ (out896.map ([[3], [2], [1, 4], [0, 7], [5], [6]] :: ·) ++
  out897.map ([[3], [2], [1, 4], [0], [7], [5, 6]] :: ·) ++
  out898.map ([[3], [2], [1], [4], [0, 7], [5, 6]] :: ·) ++ [])

theorem checked899 : fastSearch 3 12 [3, 2, 1, 4, 0, 7, 5, 6] = out899 := by
  rewrite [fastSearch_step, next899]
  have terminal : [3, 2, 1, 4, 0, 7, 5, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[3], [2], [1, 4], [0, 7], [5], [6]] = [3, 2, 4, 1, 7, 0, 5, 6] := rfl
  have step1 : afterEvent [[3], [2], [1, 4], [0], [7], [5, 6]] = [3, 2, 4, 1, 0, 7, 6, 5] := rfl
  have step2 : afterEvent [[3], [2], [1], [4], [0, 7], [5, 6]] = [3, 2, 1, 4, 7, 0, 6, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked896, checked897, checked898, out899, List.append_assoc]

def out901 : List Schedule := [] ++ (out895.map ([[3], [2], [1], [0, 4, 5], [7], [6]] :: ·) ++
  out899.map ([[3], [2], [1], [0, 4], [5, 7], [6]] :: ·) ++
  out900.map ([[3], [2], [1], [0], [4, 5, 7], [6]] :: ·) ++ [])

theorem checked901 : fastSearch 3 13 [3, 2, 1, 0, 4, 5, 7, 6] = out901 := by
  rewrite [fastSearch_step, next901]
  have terminal : [3, 2, 1, 0, 4, 5, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[3], [2], [1], [0, 4, 5], [7], [6]] = [3, 2, 1, 5, 4, 0, 7, 6] := rfl
  have step1 : afterEvent [[3], [2], [1], [0, 4], [5, 7], [6]] = [3, 2, 1, 4, 0, 7, 5, 6] := rfl
  have step2 : afterEvent [[3], [2], [1], [0], [4, 5, 7], [6]] = [3, 2, 1, 0, 7, 5, 4, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked895, checked899, checked900, out901, List.append_assoc]

def out905 : List Schedule := [] ++ (out902.map ([[1], [4], [0, 3, 5], [2], [7], [6]] :: ·) ++
  out903.map ([[1, 4], [0], [3], [5], [2, 7], [6]] :: ·) ++
  out904.map ([[1, 4], [0, 3, 5], [2, 7], [6]] :: ·) ++ [])

theorem checked905 : fastSearch 3 12 [1, 4, 0, 3, 5, 2, 7, 6] = out905 := by
  rewrite [fastSearch_step, next905]
  have terminal : [1, 4, 0, 3, 5, 2, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [4], [0, 3, 5], [2], [7], [6]] = [1, 4, 5, 3, 0, 2, 7, 6] := rfl
  have step1 : afterEvent [[1, 4], [0], [3], [5], [2, 7], [6]] = [4, 1, 0, 3, 5, 7, 2, 6] := rfl
  have step2 : afterEvent [[1, 4], [0, 3, 5], [2, 7], [6]] = [4, 1, 5, 3, 0, 7, 2, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked902, checked903, checked904, out905, List.append_assoc]

def out909 : List Schedule := [] ++ (out906.map ([[1, 4], [0], [3], [2, 7], [5], [6]] :: ·) ++
  out205.map ([[1, 4], [0], [3], [2], [7], [5, 6]] :: ·) ++
  out907.map ([[1], [4], [0], [3], [2, 7], [5, 6]] :: ·) ++
  out908.map ([[1, 4], [0, 3], [2, 7], [5, 6]] :: ·) ++ [])

theorem checked909 : fastSearch 3 12 [1, 4, 0, 3, 2, 7, 5, 6] = out909 := by
  rewrite [fastSearch_step, next909]
  have terminal : [1, 4, 0, 3, 2, 7, 5, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 4], [0], [3], [2, 7], [5], [6]] = [4, 1, 0, 3, 7, 2, 5, 6] := rfl
  have step1 : afterEvent [[1, 4], [0], [3], [2], [7], [5, 6]] = [4, 1, 0, 3, 2, 7, 6, 5] := rfl
  have step2 : afterEvent [[1], [4], [0], [3], [2, 7], [5, 6]] = [1, 4, 0, 3, 7, 2, 6, 5] := rfl
  have step3 : afterEvent [[1, 4], [0, 3], [2, 7], [5, 6]] = [4, 1, 3, 0, 7, 2, 6, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked906, checked205, checked907, checked908, out909, List.append_assoc]

def out911 : List Schedule := [] ++ (out905.map ([[1], [0, 4], [3], [2, 5], [7], [6]] :: ·) ++
  out909.map ([[1], [0, 4], [3], [2], [5, 7], [6]] :: ·) ++
  out910.map ([[1], [0], [4], [3], [2, 5, 7], [6]] :: ·) ++ [])

theorem checked911 : fastSearch 3 13 [1, 0, 4, 3, 2, 5, 7, 6] = out911 := by
  rewrite [fastSearch_step, next911]
  have terminal : [1, 0, 4, 3, 2, 5, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 4], [3], [2, 5], [7], [6]] = [1, 4, 0, 3, 5, 2, 7, 6] := rfl
  have step1 : afterEvent [[1], [0, 4], [3], [2], [5, 7], [6]] = [1, 4, 0, 3, 2, 7, 5, 6] := rfl
  have step2 : afterEvent [[1], [0], [4], [3], [2, 5, 7], [6]] = [1, 0, 4, 3, 7, 5, 2, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked905, checked909, checked910, out911, List.append_assoc]

def out917 : List Schedule := [] ++ (out914.map ([[2], [1], [5], [0, 3, 7], [4], [6]] :: ·) ++
  out915.map ([[2], [1, 5], [0], [3], [7], [4, 6]] :: ·) ++
  out916.map ([[2], [1, 5], [0, 3, 7], [4, 6]] :: ·) ++ [])

theorem checked917 : fastSearch 3 11 [2, 1, 5, 0, 3, 7, 4, 6] = out917 := by
  rewrite [fastSearch_step, next917]
  have terminal : [2, 1, 5, 0, 3, 7, 4, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1], [5], [0, 3, 7], [4], [6]] = [2, 1, 5, 7, 3, 0, 4, 6] := rfl
  have step1 : afterEvent [[2], [1, 5], [0], [3], [7], [4, 6]] = [2, 5, 1, 0, 3, 7, 6, 4] := rfl
  have step2 : afterEvent [[2], [1, 5], [0, 3, 7], [4, 6]] = [2, 5, 1, 7, 3, 0, 6, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked914, checked915, checked916, out917, List.append_assoc]

def out918 : List Schedule := [] ++ (out917.map ([[2], [1], [0, 5], [3], [4, 7], [6]] :: ·) ++ [])

theorem checked918 : fastSearch 3 12 [2, 1, 0, 5, 3, 4, 7, 6] = out918 := by
  rewrite [fastSearch_step, next918]
  have terminal : [2, 1, 0, 5, 3, 4, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1], [0, 5], [3], [4, 7], [6]] = [2, 1, 5, 0, 3, 7, 4, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0]
  simp only [checked917, out918, List.append_assoc]

def out922 : List Schedule := [] ++ (out67.map ([[0], [5], [1, 3, 4], [2], [7], [6]] :: ·) ++
  out920.map ([[0, 5], [1], [3], [4], [2, 7], [6]] :: ·) ++
  out921.map ([[0, 5], [1, 3, 4], [2, 7], [6]] :: ·) ++ [])

theorem checked922 : fastSearch 3 11 [0, 5, 1, 3, 4, 2, 7, 6] = out922 := by
  rewrite [fastSearch_step, next922]
  have terminal : [0, 5, 1, 3, 4, 2, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0], [5], [1, 3, 4], [2], [7], [6]] = [0, 5, 4, 3, 1, 2, 7, 6] := rfl
  have step1 : afterEvent [[0, 5], [1], [3], [4], [2, 7], [6]] = [5, 0, 1, 3, 4, 7, 2, 6] := rfl
  have step2 : afterEvent [[0, 5], [1, 3, 4], [2, 7], [6]] = [5, 0, 4, 3, 1, 7, 2, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked67, checked920, checked921, out922, List.append_assoc]

def out937 : List Schedule := [] ++ (out923.map ([[1, 5, 7], [3], [0], [2], [4], [6]] :: ·) ++
  out924.map ([[1, 5], [7], [3], [0, 2], [4], [6]] :: ·) ++
  out925.map ([[1], [5, 7], [3], [0, 2], [4], [6]] :: ·) ++
  out926.map ([[1, 5], [7], [3], [0], [2, 4], [6]] :: ·) ++
  out927.map ([[1], [5, 7], [3], [0], [2, 4], [6]] :: ·) ++
  out928.map ([[1], [5], [7], [3], [0, 2, 4], [6]] :: ·) ++
  out929.map ([[1, 5, 7], [3], [0, 2, 4], [6]] :: ·) ++
  out930.map ([[1, 5], [7], [3], [0], [2], [4, 6]] :: ·) ++
  out931.map ([[1], [5, 7], [3], [0], [2], [4, 6]] :: ·) ++
  out932.map ([[1], [5], [7], [3], [0, 2], [4, 6]] :: ·) ++
  out933.map ([[1, 5, 7], [3], [0, 2], [4, 6]] :: ·) ++
  out934.map ([[1], [5], [7], [3], [0], [2, 4, 6]] :: ·) ++
  out935.map ([[1, 5, 7], [3], [0], [2, 4, 6]] :: ·) ++
  out936.map ([[1, 5, 7], [3], [0, 2, 4, 6]] :: ·) ++ [])

theorem checked937 : fastSearch 3 9 [1, 5, 7, 3, 0, 2, 4, 6] = out937 := by
  rewrite [fastSearch_step, next937]
  have terminal : [1, 5, 7, 3, 0, 2, 4, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 5, 7], [3], [0], [2], [4], [6]] = [7, 5, 1, 3, 0, 2, 4, 6] := rfl
  have step1 : afterEvent [[1, 5], [7], [3], [0, 2], [4], [6]] = [5, 1, 7, 3, 2, 0, 4, 6] := rfl
  have step2 : afterEvent [[1], [5, 7], [3], [0, 2], [4], [6]] = [1, 7, 5, 3, 2, 0, 4, 6] := rfl
  have step3 : afterEvent [[1, 5], [7], [3], [0], [2, 4], [6]] = [5, 1, 7, 3, 0, 4, 2, 6] := rfl
  have step4 : afterEvent [[1], [5, 7], [3], [0], [2, 4], [6]] = [1, 7, 5, 3, 0, 4, 2, 6] := rfl
  have step5 : afterEvent [[1], [5], [7], [3], [0, 2, 4], [6]] = [1, 5, 7, 3, 4, 2, 0, 6] := rfl
  have step6 : afterEvent [[1, 5, 7], [3], [0, 2, 4], [6]] = [7, 5, 1, 3, 4, 2, 0, 6] := rfl
  have step7 : afterEvent [[1, 5], [7], [3], [0], [2], [4, 6]] = [5, 1, 7, 3, 0, 2, 6, 4] := rfl
  have step8 : afterEvent [[1], [5, 7], [3], [0], [2], [4, 6]] = [1, 7, 5, 3, 0, 2, 6, 4] := rfl
  have step9 : afterEvent [[1], [5], [7], [3], [0, 2], [4, 6]] = [1, 5, 7, 3, 2, 0, 6, 4] := rfl
  have step10 : afterEvent [[1, 5, 7], [3], [0, 2], [4, 6]] = [7, 5, 1, 3, 2, 0, 6, 4] := rfl
  have step11 : afterEvent [[1], [5], [7], [3], [0], [2, 4, 6]] = [1, 5, 7, 3, 0, 6, 4, 2] := rfl
  have step12 : afterEvent [[1, 5, 7], [3], [0], [2, 4, 6]] = [7, 5, 1, 3, 0, 6, 4, 2] := rfl
  have step13 : afterEvent [[1, 5, 7], [3], [0, 2, 4, 6]] = [7, 5, 1, 3, 6, 4, 2, 0] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10, step11, step12, step13]
  simp only [checked923, checked924, checked925, checked926, checked927, checked928, checked929, checked930, checked931, checked932, checked933, checked934, checked935, checked936, out937, List.append_assoc]

def out947 : List Schedule := [] ++ (out937.map ([[1], [5], [0, 3, 7], [2], [4], [6]] :: ·) ++
  out938.map ([[1, 5], [0], [3], [7], [2, 4], [6]] :: ·) ++
  out939.map ([[1, 5], [0, 3, 7], [2, 4], [6]] :: ·) ++
  out940.map ([[1, 5], [0], [3], [7], [2], [4, 6]] :: ·) ++
  out941.map ([[1, 5], [0, 3, 7], [2], [4, 6]] :: ·) ++
  out942.map ([[1], [5], [0], [3], [7], [2, 4, 6]] :: ·) ++
  out943.map ([[1], [5], [0, 3], [7], [2, 4, 6]] :: ·) ++
  out944.map ([[1], [5], [0], [3, 7], [2, 4, 6]] :: ·) ++
  out945.map ([[1], [5], [0, 3, 7], [2, 4, 6]] :: ·) ++
  out946.map ([[1, 5], [0, 3, 7], [2, 4, 6]] :: ·) ++ [])

theorem checked947 : fastSearch 3 10 [1, 5, 0, 3, 7, 2, 4, 6] = out947 := by
  rewrite [fastSearch_step, next947]
  have terminal : [1, 5, 0, 3, 7, 2, 4, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [5], [0, 3, 7], [2], [4], [6]] = [1, 5, 7, 3, 0, 2, 4, 6] := rfl
  have step1 : afterEvent [[1, 5], [0], [3], [7], [2, 4], [6]] = [5, 1, 0, 3, 7, 4, 2, 6] := rfl
  have step2 : afterEvent [[1, 5], [0, 3, 7], [2, 4], [6]] = [5, 1, 7, 3, 0, 4, 2, 6] := rfl
  have step3 : afterEvent [[1, 5], [0], [3], [7], [2], [4, 6]] = [5, 1, 0, 3, 7, 2, 6, 4] := rfl
  have step4 : afterEvent [[1, 5], [0, 3, 7], [2], [4, 6]] = [5, 1, 7, 3, 0, 2, 6, 4] := rfl
  have step5 : afterEvent [[1], [5], [0], [3], [7], [2, 4, 6]] = [1, 5, 0, 3, 7, 6, 4, 2] := rfl
  have step6 : afterEvent [[1], [5], [0, 3], [7], [2, 4, 6]] = [1, 5, 3, 0, 7, 6, 4, 2] := rfl
  have step7 : afterEvent [[1], [5], [0], [3, 7], [2, 4, 6]] = [1, 5, 0, 7, 3, 6, 4, 2] := rfl
  have step8 : afterEvent [[1], [5], [0, 3, 7], [2, 4, 6]] = [1, 5, 7, 3, 0, 6, 4, 2] := rfl
  have step9 : afterEvent [[1, 5], [0, 3, 7], [2, 4, 6]] = [5, 1, 7, 3, 0, 6, 4, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked937, checked938, checked939, checked940, checked941, checked942, checked943, checked944, checked945, checked946, out947, List.append_assoc]

def out950 : List Schedule := [] ++ (out947.map ([[1], [0, 5], [3], [2, 7], [4], [6]] :: ·) ++
  out948.map ([[1], [0, 5], [3], [2], [7], [4, 6]] :: ·) ++
  out949.map ([[1], [0], [5], [3], [2, 7], [4, 6]] :: ·) ++ [])

theorem checked950 : fastSearch 3 11 [1, 0, 5, 3, 2, 7, 4, 6] = out950 := by
  rewrite [fastSearch_step, next950]
  have terminal : [1, 0, 5, 3, 2, 7, 4, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 5], [3], [2, 7], [4], [6]] = [1, 5, 0, 3, 7, 2, 4, 6] := rfl
  have step1 : afterEvent [[1], [0, 5], [3], [2], [7], [4, 6]] = [1, 5, 0, 3, 2, 7, 6, 4] := rfl
  have step2 : afterEvent [[1], [0], [5], [3], [2, 7], [4, 6]] = [1, 0, 5, 3, 7, 2, 6, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked947, checked948, checked949, out950, List.append_assoc]

def out960 : List Schedule := [] ++ (out951.map ([[5], [0], [1, 3, 7], [2], [4], [6]] :: ·) ++
  out938.map ([[5], [0, 1], [3], [7], [2, 4], [6]] :: ·) ++
  out952.map ([[5], [0, 1, 3, 7], [2, 4], [6]] :: ·) ++
  out940.map ([[5], [0, 1], [3], [7], [2], [4, 6]] :: ·) ++
  out953.map ([[5], [0, 1, 3, 7], [2], [4, 6]] :: ·) ++
  out954.map ([[5], [0], [1], [3], [7], [2, 4, 6]] :: ·) ++
  out955.map ([[5], [0], [1, 3], [7], [2, 4, 6]] :: ·) ++
  out956.map ([[5], [0, 1, 3], [7], [2, 4, 6]] :: ·) ++
  out957.map ([[5], [0], [1], [3, 7], [2, 4, 6]] :: ·) ++
  out958.map ([[5], [0], [1, 3, 7], [2, 4, 6]] :: ·) ++
  out959.map ([[5], [0, 1, 3, 7], [2, 4, 6]] :: ·) ++ [])

theorem checked960 : fastSearch 3 10 [5, 0, 1, 3, 7, 2, 4, 6] = out960 := by
  rewrite [fastSearch_step, next960]
  have terminal : [5, 0, 1, 3, 7, 2, 4, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[5], [0], [1, 3, 7], [2], [4], [6]] = [5, 0, 7, 3, 1, 2, 4, 6] := rfl
  have step1 : afterEvent [[5], [0, 1], [3], [7], [2, 4], [6]] = [5, 1, 0, 3, 7, 4, 2, 6] := rfl
  have step2 : afterEvent [[5], [0, 1, 3, 7], [2, 4], [6]] = [5, 7, 3, 1, 0, 4, 2, 6] := rfl
  have step3 : afterEvent [[5], [0, 1], [3], [7], [2], [4, 6]] = [5, 1, 0, 3, 7, 2, 6, 4] := rfl
  have step4 : afterEvent [[5], [0, 1, 3, 7], [2], [4, 6]] = [5, 7, 3, 1, 0, 2, 6, 4] := rfl
  have step5 : afterEvent [[5], [0], [1], [3], [7], [2, 4, 6]] = [5, 0, 1, 3, 7, 6, 4, 2] := rfl
  have step6 : afterEvent [[5], [0], [1, 3], [7], [2, 4, 6]] = [5, 0, 3, 1, 7, 6, 4, 2] := rfl
  have step7 : afterEvent [[5], [0, 1, 3], [7], [2, 4, 6]] = [5, 3, 1, 0, 7, 6, 4, 2] := rfl
  have step8 : afterEvent [[5], [0], [1], [3, 7], [2, 4, 6]] = [5, 0, 1, 7, 3, 6, 4, 2] := rfl
  have step9 : afterEvent [[5], [0], [1, 3, 7], [2, 4, 6]] = [5, 0, 7, 3, 1, 6, 4, 2] := rfl
  have step10 : afterEvent [[5], [0, 1, 3, 7], [2, 4, 6]] = [5, 7, 3, 1, 0, 6, 4, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10]
  simp only [checked951, checked938, checked952, checked940, checked953, checked954, checked955, checked956, checked957, checked958, checked959, out960, List.append_assoc]

def out965 : List Schedule := [] ++ (out962.map ([[0], [5], [1, 3, 7], [2], [6], [4]] :: ·) ++
  out963.map ([[0, 5], [1], [3], [7], [2, 6], [4]] :: ·) ++
  out964.map ([[0, 5], [1, 3, 7], [2, 6], [4]] :: ·) ++ [])

theorem checked965 : fastSearch 3 10 [0, 5, 1, 3, 7, 2, 6, 4] = out965 := by
  rewrite [fastSearch_step, next965]
  have terminal : [0, 5, 1, 3, 7, 2, 6, 4] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0], [5], [1, 3, 7], [2], [6], [4]] = [0, 5, 7, 3, 1, 2, 6, 4] := rfl
  have step1 : afterEvent [[0, 5], [1], [3], [7], [2, 6], [4]] = [5, 0, 1, 3, 7, 6, 2, 4] := rfl
  have step2 : afterEvent [[0, 5], [1, 3, 7], [2, 6], [4]] = [5, 0, 7, 3, 1, 6, 2, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked962, checked963, checked964, out965, List.append_assoc]

def out967 : List Schedule := [] ++ (out960.map ([[0, 5], [1], [3], [2, 7], [4], [6]] :: ·) ++
  out961.map ([[0, 5], [1], [3], [2], [7], [4, 6]] :: ·) ++
  out965.map ([[0], [5], [1], [3], [2, 7], [4, 6]] :: ·) ++
  out966.map ([[0, 5], [1, 3], [2, 7], [4, 6]] :: ·) ++ [])

theorem checked967 : fastSearch 3 11 [0, 5, 1, 3, 2, 7, 4, 6] = out967 := by
  rewrite [fastSearch_step, next967]
  have terminal : [0, 5, 1, 3, 2, 7, 4, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 5], [1], [3], [2, 7], [4], [6]] = [5, 0, 1, 3, 7, 2, 4, 6] := rfl
  have step1 : afterEvent [[0, 5], [1], [3], [2], [7], [4, 6]] = [5, 0, 1, 3, 2, 7, 6, 4] := rfl
  have step2 : afterEvent [[0], [5], [1], [3], [2, 7], [4, 6]] = [0, 5, 1, 3, 7, 2, 6, 4] := rfl
  have step3 : afterEvent [[0, 5], [1, 3], [2, 7], [4, 6]] = [5, 0, 3, 1, 7, 2, 6, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked960, checked961, checked965, checked966, out967, List.append_assoc]

def out970 : List Schedule := [] ++ (out919.map ([[0, 1, 5], [3], [2], [4], [7], [6]] :: ·) ++
  out240.map ([[0, 1], [5], [3], [2, 4], [7], [6]] :: ·) ++
  out922.map ([[0], [1, 5], [3], [2, 4], [7], [6]] :: ·) ++
  out950.map ([[0, 1], [5], [3], [2], [4, 7], [6]] :: ·) ++
  out967.map ([[0], [1, 5], [3], [2], [4, 7], [6]] :: ·) ++
  out968.map ([[0], [1], [5], [3], [2, 4, 7], [6]] :: ·) ++
  out969.map ([[0, 1, 5], [3], [2, 4, 7], [6]] :: ·) ++ [])

theorem checked970 : fastSearch 3 12 [0, 1, 5, 3, 2, 4, 7, 6] = out970 := by
  rewrite [fastSearch_step, next970]
  have terminal : [0, 1, 5, 3, 2, 4, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 1, 5], [3], [2], [4], [7], [6]] = [5, 1, 0, 3, 2, 4, 7, 6] := rfl
  have step1 : afterEvent [[0, 1], [5], [3], [2, 4], [7], [6]] = [1, 0, 5, 3, 4, 2, 7, 6] := rfl
  have step2 : afterEvent [[0], [1, 5], [3], [2, 4], [7], [6]] = [0, 5, 1, 3, 4, 2, 7, 6] := rfl
  have step3 : afterEvent [[0, 1], [5], [3], [2], [4, 7], [6]] = [1, 0, 5, 3, 2, 7, 4, 6] := rfl
  have step4 : afterEvent [[0], [1, 5], [3], [2], [4, 7], [6]] = [0, 5, 1, 3, 2, 7, 4, 6] := rfl
  have step5 : afterEvent [[0], [1], [5], [3], [2, 4, 7], [6]] = [0, 1, 5, 3, 7, 4, 2, 6] := rfl
  have step6 : afterEvent [[0, 1, 5], [3], [2, 4, 7], [6]] = [5, 1, 0, 3, 7, 4, 2, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked919, checked240, checked922, checked950, checked967, checked968, checked969, out970, List.append_assoc]

def out979 : List Schedule := [] ++ (out972.map ([[1, 2, 7], [3], [0], [5], [4], [6]] :: ·) ++
  out973.map ([[1, 2], [7], [3], [0, 5], [4], [6]] :: ·) ++
  out974.map ([[1], [2, 7], [3], [0, 5], [4], [6]] :: ·) ++
  out975.map ([[1, 2], [7], [3], [0], [5], [4, 6]] :: ·) ++
  out976.map ([[1], [2, 7], [3], [0], [5], [4, 6]] :: ·) ++
  out977.map ([[1], [2], [7], [3], [0, 5], [4, 6]] :: ·) ++
  out978.map ([[1, 2, 7], [3], [0, 5], [4, 6]] :: ·) ++ [])

theorem checked979 : fastSearch 3 10 [1, 2, 7, 3, 0, 5, 4, 6] = out979 := by
  rewrite [fastSearch_step, next979]
  have terminal : [1, 2, 7, 3, 0, 5, 4, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 2, 7], [3], [0], [5], [4], [6]] = [7, 2, 1, 3, 0, 5, 4, 6] := rfl
  have step1 : afterEvent [[1, 2], [7], [3], [0, 5], [4], [6]] = [2, 1, 7, 3, 5, 0, 4, 6] := rfl
  have step2 : afterEvent [[1], [2, 7], [3], [0, 5], [4], [6]] = [1, 7, 2, 3, 5, 0, 4, 6] := rfl
  have step3 : afterEvent [[1, 2], [7], [3], [0], [5], [4, 6]] = [2, 1, 7, 3, 0, 5, 6, 4] := rfl
  have step4 : afterEvent [[1], [2, 7], [3], [0], [5], [4, 6]] = [1, 7, 2, 3, 0, 5, 6, 4] := rfl
  have step5 : afterEvent [[1], [2], [7], [3], [0, 5], [4, 6]] = [1, 2, 7, 3, 5, 0, 6, 4] := rfl
  have step6 : afterEvent [[1, 2, 7], [3], [0, 5], [4, 6]] = [7, 2, 1, 3, 5, 0, 6, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked972, checked973, checked974, checked975, checked976, checked977, checked978, out979, List.append_assoc]

def out981 : List Schedule := [] ++ (out979.map ([[1], [2], [0, 3, 7], [5], [4], [6]] :: ·) ++
  out287.map ([[1, 2], [0], [3], [7], [5], [4, 6]] :: ·) ++
  out980.map ([[1, 2], [0, 3, 7], [5], [4, 6]] :: ·) ++ [])

theorem checked981 : fastSearch 3 11 [1, 2, 0, 3, 7, 5, 4, 6] = out981 := by
  rewrite [fastSearch_step, next981]
  have terminal : [1, 2, 0, 3, 7, 5, 4, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [2], [0, 3, 7], [5], [4], [6]] = [1, 2, 7, 3, 0, 5, 4, 6] := rfl
  have step1 : afterEvent [[1, 2], [0], [3], [7], [5], [4, 6]] = [2, 1, 0, 3, 7, 5, 6, 4] := rfl
  have step2 : afterEvent [[1, 2], [0, 3, 7], [5], [4, 6]] = [2, 1, 7, 3, 0, 5, 6, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked979, checked287, checked980, out981, List.append_assoc]

def out989 : List Schedule := [] ++ (out950.map ([[1], [0], [2, 3, 5], [7], [4], [6]] :: ·) ++
  out981.map ([[1], [0, 2], [3], [5, 7], [4], [6]] :: ·) ++
  out982.map ([[1], [0, 2, 3, 5, 7], [4], [6]] :: ·) ++
  out983.map ([[1], [0, 2], [3], [5], [7], [4, 6]] :: ·) ++
  out984.map ([[1], [0, 2, 3, 5], [7], [4, 6]] :: ·) ++
  out985.map ([[1], [0], [2], [3], [5, 7], [4, 6]] :: ·) ++
  out986.map ([[1], [0, 2, 3], [5, 7], [4, 6]] :: ·) ++
  out987.map ([[1], [0, 2], [3, 5, 7], [4, 6]] :: ·) ++
  out988.map ([[1], [0], [2, 3, 5, 7], [4, 6]] :: ·) ++
  out294.map ([[1], [0, 2, 3, 5, 7], [4, 6]] :: ·) ++ [])

theorem checked989 : fastSearch 3 12 [1, 0, 2, 3, 5, 7, 4, 6] = out989 := by
  rewrite [fastSearch_step, next989]
  have terminal : [1, 0, 2, 3, 5, 7, 4, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0], [2, 3, 5], [7], [4], [6]] = [1, 0, 5, 3, 2, 7, 4, 6] := rfl
  have step1 : afterEvent [[1], [0, 2], [3], [5, 7], [4], [6]] = [1, 2, 0, 3, 7, 5, 4, 6] := rfl
  have step2 : afterEvent [[1], [0, 2, 3, 5, 7], [4], [6]] = [1, 7, 5, 3, 2, 0, 4, 6] := rfl
  have step3 : afterEvent [[1], [0, 2], [3], [5], [7], [4, 6]] = [1, 2, 0, 3, 5, 7, 6, 4] := rfl
  have step4 : afterEvent [[1], [0, 2, 3, 5], [7], [4, 6]] = [1, 5, 3, 2, 0, 7, 6, 4] := rfl
  have step5 : afterEvent [[1], [0], [2], [3], [5, 7], [4, 6]] = [1, 0, 2, 3, 7, 5, 6, 4] := rfl
  have step6 : afterEvent [[1], [0, 2, 3], [5, 7], [4, 6]] = [1, 3, 2, 0, 7, 5, 6, 4] := rfl
  have step7 : afterEvent [[1], [0, 2], [3, 5, 7], [4, 6]] = [1, 2, 0, 7, 5, 3, 6, 4] := rfl
  have step8 : afterEvent [[1], [0], [2, 3, 5, 7], [4, 6]] = [1, 0, 7, 5, 3, 2, 6, 4] := rfl
  have step9 : afterEvent [[1], [0, 2, 3, 5, 7], [4, 6]] = [1, 7, 5, 3, 2, 0, 6, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked950, checked981, checked982, checked983, checked984, checked985, checked986, checked987, checked988, checked294, out989, List.append_assoc]

def out994 : List Schedule := [] ++ (out991.map ([[2], [0, 5], [3], [7], [1, 4], [6]] :: ·) ++
  out380.map ([[2], [0, 5], [3], [7], [1], [4, 6]] :: ·) ++
  out992.map ([[2], [0], [5], [3], [7], [1, 4, 6]] :: ·) ++
  out993.map ([[2], [0], [5], [3, 7], [1, 4, 6]] :: ·) ++ [])

theorem checked994 : fastSearch 3 10 [2, 0, 5, 3, 7, 1, 4, 6] = out994 := by
  rewrite [fastSearch_step, next994]
  have terminal : [2, 0, 5, 3, 7, 1, 4, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0, 5], [3], [7], [1, 4], [6]] = [2, 5, 0, 3, 7, 4, 1, 6] := rfl
  have step1 : afterEvent [[2], [0, 5], [3], [7], [1], [4, 6]] = [2, 5, 0, 3, 7, 1, 6, 4] := rfl
  have step2 : afterEvent [[2], [0], [5], [3], [7], [1, 4, 6]] = [2, 0, 5, 3, 7, 6, 4, 1] := rfl
  have step3 : afterEvent [[2], [0], [5], [3, 7], [1, 4, 6]] = [2, 0, 5, 7, 3, 6, 4, 1] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked991, checked380, checked992, checked993, out994, List.append_assoc]

def out1005 : List Schedule := [] ++ (out995.map ([[0], [5], [2, 3, 7], [1], [4], [6]] :: ·) ++
  out996.map ([[0, 5], [2], [3], [7], [1, 4], [6]] :: ·) ++
  out997.map ([[0, 5], [2, 3, 7], [1, 4], [6]] :: ·) ++
  out998.map ([[0, 5], [2], [3], [7], [1], [4, 6]] :: ·) ++
  out999.map ([[0, 5], [2, 3, 7], [1], [4, 6]] :: ·) ++
  out1000.map ([[0], [5], [2], [3], [7], [1, 4, 6]] :: ·) ++
  out1001.map ([[0], [5], [2, 3], [7], [1, 4, 6]] :: ·) ++
  out1002.map ([[0], [5], [2], [3, 7], [1, 4, 6]] :: ·) ++
  out1003.map ([[0], [5], [2, 3, 7], [1, 4, 6]] :: ·) ++
  out1004.map ([[0, 5], [2, 3, 7], [1, 4, 6]] :: ·) ++ [])

theorem checked1005 : fastSearch 3 10 [0, 5, 2, 3, 7, 1, 4, 6] = out1005 := by
  rewrite [fastSearch_step, next1005]
  have terminal : [0, 5, 2, 3, 7, 1, 4, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0], [5], [2, 3, 7], [1], [4], [6]] = [0, 5, 7, 3, 2, 1, 4, 6] := rfl
  have step1 : afterEvent [[0, 5], [2], [3], [7], [1, 4], [6]] = [5, 0, 2, 3, 7, 4, 1, 6] := rfl
  have step2 : afterEvent [[0, 5], [2, 3, 7], [1, 4], [6]] = [5, 0, 7, 3, 2, 4, 1, 6] := rfl
  have step3 : afterEvent [[0, 5], [2], [3], [7], [1], [4, 6]] = [5, 0, 2, 3, 7, 1, 6, 4] := rfl
  have step4 : afterEvent [[0, 5], [2, 3, 7], [1], [4, 6]] = [5, 0, 7, 3, 2, 1, 6, 4] := rfl
  have step5 : afterEvent [[0], [5], [2], [3], [7], [1, 4, 6]] = [0, 5, 2, 3, 7, 6, 4, 1] := rfl
  have step6 : afterEvent [[0], [5], [2, 3], [7], [1, 4, 6]] = [0, 5, 3, 2, 7, 6, 4, 1] := rfl
  have step7 : afterEvent [[0], [5], [2], [3, 7], [1, 4, 6]] = [0, 5, 2, 7, 3, 6, 4, 1] := rfl
  have step8 : afterEvent [[0], [5], [2, 3, 7], [1, 4, 6]] = [0, 5, 7, 3, 2, 6, 4, 1] := rfl
  have step9 : afterEvent [[0, 5], [2, 3, 7], [1, 4, 6]] = [5, 0, 7, 3, 2, 6, 4, 1] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked995, checked996, checked997, checked998, checked999, checked1000, checked1001, checked1002, checked1003, checked1004, out1005, List.append_assoc]

def out1010 : List Schedule := [] ++ (out990.map ([[0, 2, 5], [3], [1], [7], [4], [6]] :: ·) ++
  out994.map ([[0, 2], [5], [3], [1, 7], [4], [6]] :: ·) ++
  out1005.map ([[0], [2, 5], [3], [1, 7], [4], [6]] :: ·) ++
  out1006.map ([[0, 2], [5], [3], [1], [7], [4, 6]] :: ·) ++
  out1007.map ([[0], [2, 5], [3], [1], [7], [4, 6]] :: ·) ++
  out1008.map ([[0], [2], [5], [3], [1, 7], [4, 6]] :: ·) ++
  out1009.map ([[0, 2, 5], [3], [1, 7], [4, 6]] :: ·) ++ [])

theorem checked1010 : fastSearch 3 11 [0, 2, 5, 3, 1, 7, 4, 6] = out1010 := by
  rewrite [fastSearch_step, next1010]
  have terminal : [0, 2, 5, 3, 1, 7, 4, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 2, 5], [3], [1], [7], [4], [6]] = [5, 2, 0, 3, 1, 7, 4, 6] := rfl
  have step1 : afterEvent [[0, 2], [5], [3], [1, 7], [4], [6]] = [2, 0, 5, 3, 7, 1, 4, 6] := rfl
  have step2 : afterEvent [[0], [2, 5], [3], [1, 7], [4], [6]] = [0, 5, 2, 3, 7, 1, 4, 6] := rfl
  have step3 : afterEvent [[0, 2], [5], [3], [1], [7], [4, 6]] = [2, 0, 5, 3, 1, 7, 6, 4] := rfl
  have step4 : afterEvent [[0], [2, 5], [3], [1], [7], [4, 6]] = [0, 5, 2, 3, 1, 7, 6, 4] := rfl
  have step5 : afterEvent [[0], [2], [5], [3], [1, 7], [4, 6]] = [0, 2, 5, 3, 7, 1, 6, 4] := rfl
  have step6 : afterEvent [[0, 2, 5], [3], [1, 7], [4, 6]] = [5, 2, 0, 3, 7, 1, 6, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked990, checked994, checked1005, checked1006, checked1007, checked1008, checked1009, out1010, List.append_assoc]

def out1013 : List Schedule := [] ++ (out1011.map ([[2], [0], [1, 3, 7], [5], [4], [6]] :: ·) ++
  out287.map ([[2], [0, 1], [3], [7], [5], [4, 6]] :: ·) ++
  out1012.map ([[2], [0, 1, 3, 7], [5], [4, 6]] :: ·) ++ [])

theorem checked1013 : fastSearch 3 11 [2, 0, 1, 3, 7, 5, 4, 6] = out1013 := by
  rewrite [fastSearch_step, next1013]
  have terminal : [2, 0, 1, 3, 7, 5, 4, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0], [1, 3, 7], [5], [4], [6]] = [2, 0, 7, 3, 1, 5, 4, 6] := rfl
  have step1 : afterEvent [[2], [0, 1], [3], [7], [5], [4, 6]] = [2, 1, 0, 3, 7, 5, 6, 4] := rfl
  have step2 : afterEvent [[2], [0, 1, 3, 7], [5], [4, 6]] = [2, 7, 3, 1, 0, 5, 6, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked1011, checked287, checked1012, out1013, List.append_assoc]

def out1019 : List Schedule := [] ++ (out1017.map ([[0], [2], [1, 3, 7], [5], [6], [4]] :: ·) ++
  out631.map ([[0, 2], [1], [3], [7], [5, 6], [4]] :: ·) ++
  out1018.map ([[0, 2], [1, 3, 7], [5, 6], [4]] :: ·) ++ [])

theorem checked1019 : fastSearch 3 11 [0, 2, 1, 3, 7, 5, 6, 4] = out1019 := by
  rewrite [fastSearch_step, next1019]
  have terminal : [0, 2, 1, 3, 7, 5, 6, 4] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0], [2], [1, 3, 7], [5], [6], [4]] = [0, 2, 7, 3, 1, 5, 6, 4] := rfl
  have step1 : afterEvent [[0, 2], [1], [3], [7], [5, 6], [4]] = [2, 0, 1, 3, 7, 6, 5, 4] := rfl
  have step2 : afterEvent [[0, 2], [1, 3, 7], [5, 6], [4]] = [2, 0, 7, 3, 1, 6, 5, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked1017, checked631, checked1018, out1019, List.append_assoc]

def out1022 : List Schedule := [] ++ (out1010.map ([[0], [2], [1, 3, 5], [7], [4], [6]] :: ·) ++
  out1013.map ([[0, 2], [1], [3], [5, 7], [4], [6]] :: ·) ++
  out1014.map ([[0, 2], [1, 3, 5, 7], [4], [6]] :: ·) ++
  out1015.map ([[0, 2], [1], [3], [5], [7], [4, 6]] :: ·) ++
  out1016.map ([[0, 2], [1, 3, 5], [7], [4, 6]] :: ·) ++
  out1019.map ([[0], [2], [1], [3], [5, 7], [4, 6]] :: ·) ++
  out444.map ([[0, 2], [1, 3], [5, 7], [4, 6]] :: ·) ++
  out1020.map ([[0, 2], [1], [3, 5, 7], [4, 6]] :: ·) ++
  out1021.map ([[0], [2], [1, 3, 5, 7], [4, 6]] :: ·) ++
  out441.map ([[0, 2], [1, 3, 5, 7], [4, 6]] :: ·) ++ [])

theorem checked1022 : fastSearch 3 12 [0, 2, 1, 3, 5, 7, 4, 6] = out1022 := by
  rewrite [fastSearch_step, next1022]
  have terminal : [0, 2, 1, 3, 5, 7, 4, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0], [2], [1, 3, 5], [7], [4], [6]] = [0, 2, 5, 3, 1, 7, 4, 6] := rfl
  have step1 : afterEvent [[0, 2], [1], [3], [5, 7], [4], [6]] = [2, 0, 1, 3, 7, 5, 4, 6] := rfl
  have step2 : afterEvent [[0, 2], [1, 3, 5, 7], [4], [6]] = [2, 0, 7, 5, 3, 1, 4, 6] := rfl
  have step3 : afterEvent [[0, 2], [1], [3], [5], [7], [4, 6]] = [2, 0, 1, 3, 5, 7, 6, 4] := rfl
  have step4 : afterEvent [[0, 2], [1, 3, 5], [7], [4, 6]] = [2, 0, 5, 3, 1, 7, 6, 4] := rfl
  have step5 : afterEvent [[0], [2], [1], [3], [5, 7], [4, 6]] = [0, 2, 1, 3, 7, 5, 6, 4] := rfl
  have step6 : afterEvent [[0, 2], [1, 3], [5, 7], [4, 6]] = [2, 0, 3, 1, 7, 5, 6, 4] := rfl
  have step7 : afterEvent [[0, 2], [1], [3, 5, 7], [4, 6]] = [2, 0, 1, 7, 5, 3, 6, 4] := rfl
  have step8 : afterEvent [[0], [2], [1, 3, 5, 7], [4, 6]] = [0, 2, 7, 5, 3, 1, 6, 4] := rfl
  have step9 : afterEvent [[0, 2], [1, 3, 5, 7], [4, 6]] = [2, 0, 7, 5, 3, 1, 6, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked1010, checked1013, checked1014, checked1015, checked1016, checked1019, checked444, checked1020, checked1021, checked441, out1022, List.append_assoc]

def out1035 : List Schedule := [] ++ (out1024.map ([[1, 5, 7], [3], [0], [2], [4], [6]] :: ·) ++
  out1025.map ([[1, 5], [7], [3], [0, 2], [4], [6]] :: ·) ++
  out1026.map ([[1], [5, 7], [3], [0, 2], [4], [6]] :: ·) ++
  out939.map ([[1, 5], [7], [3], [0], [2, 4], [6]] :: ·) ++
  out1027.map ([[1], [5, 7], [3], [0], [2, 4], [6]] :: ·) ++
  out1028.map ([[1], [5], [7], [3], [0, 2, 4], [6]] :: ·) ++
  out1029.map ([[1, 5, 7], [3], [0, 2, 4], [6]] :: ·) ++
  out941.map ([[1, 5], [7], [3], [0], [2], [4, 6]] :: ·) ++
  out1030.map ([[1], [5, 7], [3], [0], [2], [4, 6]] :: ·) ++
  out1031.map ([[1], [5], [7], [3], [0, 2], [4, 6]] :: ·) ++
  out1032.map ([[1, 5, 7], [3], [0, 2], [4, 6]] :: ·) ++
  out945.map ([[1], [5], [7], [3], [0], [2, 4, 6]] :: ·) ++
  out1033.map ([[1, 5, 7], [3], [0], [2, 4, 6]] :: ·) ++
  out1034.map ([[1, 5, 7], [3], [0, 2, 4, 6]] :: ·) ++ [])

theorem checked1035 : fastSearch 3 10 [1, 5, 7, 3, 0, 2, 4, 6] = out1035 := by
  rewrite [fastSearch_step, next1035]
  have terminal : [1, 5, 7, 3, 0, 2, 4, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 5, 7], [3], [0], [2], [4], [6]] = [7, 5, 1, 3, 0, 2, 4, 6] := rfl
  have step1 : afterEvent [[1, 5], [7], [3], [0, 2], [4], [6]] = [5, 1, 7, 3, 2, 0, 4, 6] := rfl
  have step2 : afterEvent [[1], [5, 7], [3], [0, 2], [4], [6]] = [1, 7, 5, 3, 2, 0, 4, 6] := rfl
  have step3 : afterEvent [[1, 5], [7], [3], [0], [2, 4], [6]] = [5, 1, 7, 3, 0, 4, 2, 6] := rfl
  have step4 : afterEvent [[1], [5, 7], [3], [0], [2, 4], [6]] = [1, 7, 5, 3, 0, 4, 2, 6] := rfl
  have step5 : afterEvent [[1], [5], [7], [3], [0, 2, 4], [6]] = [1, 5, 7, 3, 4, 2, 0, 6] := rfl
  have step6 : afterEvent [[1, 5, 7], [3], [0, 2, 4], [6]] = [7, 5, 1, 3, 4, 2, 0, 6] := rfl
  have step7 : afterEvent [[1, 5], [7], [3], [0], [2], [4, 6]] = [5, 1, 7, 3, 0, 2, 6, 4] := rfl
  have step8 : afterEvent [[1], [5, 7], [3], [0], [2], [4, 6]] = [1, 7, 5, 3, 0, 2, 6, 4] := rfl
  have step9 : afterEvent [[1], [5], [7], [3], [0, 2], [4, 6]] = [1, 5, 7, 3, 2, 0, 6, 4] := rfl
  have step10 : afterEvent [[1, 5, 7], [3], [0, 2], [4, 6]] = [7, 5, 1, 3, 2, 0, 6, 4] := rfl
  have step11 : afterEvent [[1], [5], [7], [3], [0], [2, 4, 6]] = [1, 5, 7, 3, 0, 6, 4, 2] := rfl
  have step12 : afterEvent [[1, 5, 7], [3], [0], [2, 4, 6]] = [7, 5, 1, 3, 0, 6, 4, 2] := rfl
  have step13 : afterEvent [[1, 5, 7], [3], [0, 2, 4, 6]] = [7, 5, 1, 3, 6, 4, 2, 0] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10, step11, step12, step13]
  simp only [checked1024, checked1025, checked1026, checked939, checked1027, checked1028, checked1029, checked941, checked1030, checked1031, checked1032, checked945, checked1033, checked1034, out1035, List.append_assoc]

def out1045 : List Schedule := [] ++ (out1035.map ([[1], [5], [0, 3, 7], [2], [4], [6]] :: ·) ++
  out1036.map ([[1, 5], [0], [3], [7], [2, 4], [6]] :: ·) ++
  out1037.map ([[1, 5], [0, 3, 7], [2, 4], [6]] :: ·) ++
  out1038.map ([[1, 5], [0], [3], [7], [2], [4, 6]] :: ·) ++
  out1039.map ([[1, 5], [0, 3, 7], [2], [4, 6]] :: ·) ++
  out1040.map ([[1], [5], [0], [3], [7], [2, 4, 6]] :: ·) ++
  out1041.map ([[1], [5], [0, 3], [7], [2, 4, 6]] :: ·) ++
  out1042.map ([[1], [5], [0], [3, 7], [2, 4, 6]] :: ·) ++
  out1043.map ([[1], [5], [0, 3, 7], [2, 4, 6]] :: ·) ++
  out1044.map ([[1, 5], [0, 3, 7], [2, 4, 6]] :: ·) ++ [])

theorem checked1045 : fastSearch 3 11 [1, 5, 0, 3, 7, 2, 4, 6] = out1045 := by
  rewrite [fastSearch_step, next1045]
  have terminal : [1, 5, 0, 3, 7, 2, 4, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [5], [0, 3, 7], [2], [4], [6]] = [1, 5, 7, 3, 0, 2, 4, 6] := rfl
  have step1 : afterEvent [[1, 5], [0], [3], [7], [2, 4], [6]] = [5, 1, 0, 3, 7, 4, 2, 6] := rfl
  have step2 : afterEvent [[1, 5], [0, 3, 7], [2, 4], [6]] = [5, 1, 7, 3, 0, 4, 2, 6] := rfl
  have step3 : afterEvent [[1, 5], [0], [3], [7], [2], [4, 6]] = [5, 1, 0, 3, 7, 2, 6, 4] := rfl
  have step4 : afterEvent [[1, 5], [0, 3, 7], [2], [4, 6]] = [5, 1, 7, 3, 0, 2, 6, 4] := rfl
  have step5 : afterEvent [[1], [5], [0], [3], [7], [2, 4, 6]] = [1, 5, 0, 3, 7, 6, 4, 2] := rfl
  have step6 : afterEvent [[1], [5], [0, 3], [7], [2, 4, 6]] = [1, 5, 3, 0, 7, 6, 4, 2] := rfl
  have step7 : afterEvent [[1], [5], [0], [3, 7], [2, 4, 6]] = [1, 5, 0, 7, 3, 6, 4, 2] := rfl
  have step8 : afterEvent [[1], [5], [0, 3, 7], [2, 4, 6]] = [1, 5, 7, 3, 0, 6, 4, 2] := rfl
  have step9 : afterEvent [[1, 5], [0, 3, 7], [2, 4, 6]] = [5, 1, 7, 3, 0, 6, 4, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked1035, checked1036, checked1037, checked1038, checked1039, checked1040, checked1041, checked1042, checked1043, checked1044, out1045, List.append_assoc]

def out1048 : List Schedule := [] ++ (out1045.map ([[1], [0, 5], [3], [2, 7], [4], [6]] :: ·) ++
  out1046.map ([[1], [0, 5], [3], [2], [7], [4, 6]] :: ·) ++
  out1047.map ([[1], [0], [5], [3], [2, 7], [4, 6]] :: ·) ++ [])

theorem checked1048 : fastSearch 3 12 [1, 0, 5, 3, 2, 7, 4, 6] = out1048 := by
  rewrite [fastSearch_step, next1048]
  have terminal : [1, 0, 5, 3, 2, 7, 4, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 5], [3], [2, 7], [4], [6]] = [1, 5, 0, 3, 7, 2, 4, 6] := rfl
  have step1 : afterEvent [[1], [0, 5], [3], [2], [7], [4, 6]] = [1, 5, 0, 3, 2, 7, 6, 4] := rfl
  have step2 : afterEvent [[1], [0], [5], [3], [2, 7], [4, 6]] = [1, 0, 5, 3, 7, 2, 6, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked1045, checked1046, checked1047, out1048, List.append_assoc]

def out1051 : List Schedule := [] ++ (out10.map ([[0, 1, 2], [3], [5], [4], [7], [6]] :: ·) ++
  out918.map ([[0, 1, 2], [3, 5], [4], [7], [6]] :: ·) ++
  out970.map ([[0], [1], [2, 3, 5], [4], [7], [6]] :: ·) ++
  out971.map ([[0, 1, 2, 3, 5], [4], [7], [6]] :: ·) ++
  out989.map ([[0, 1], [2], [3], [5], [4, 7], [6]] :: ·) ++
  out1022.map ([[0], [1, 2], [3], [5], [4, 7], [6]] :: ·) ++
  out1023.map ([[0, 1, 2, 3], [5], [4, 7], [6]] :: ·) ++
  out1048.map ([[0, 1], [2, 3, 5], [4, 7], [6]] :: ·) ++
  out1049.map ([[0], [1, 2, 3, 5], [4, 7], [6]] :: ·) ++
  out1050.map ([[0, 1, 2, 3, 5], [4, 7], [6]] :: ·) ++ [])

theorem checked1051 : fastSearch 3 13 [0, 1, 2, 3, 5, 4, 7, 6] = out1051 := by
  rewrite [fastSearch_step, next1051]
  have terminal : [0, 1, 2, 3, 5, 4, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 1, 2], [3], [5], [4], [7], [6]] = [2, 1, 0, 3, 5, 4, 7, 6] := rfl
  have step1 : afterEvent [[0, 1, 2], [3, 5], [4], [7], [6]] = [2, 1, 0, 5, 3, 4, 7, 6] := rfl
  have step2 : afterEvent [[0], [1], [2, 3, 5], [4], [7], [6]] = [0, 1, 5, 3, 2, 4, 7, 6] := rfl
  have step3 : afterEvent [[0, 1, 2, 3, 5], [4], [7], [6]] = [5, 3, 2, 1, 0, 4, 7, 6] := rfl
  have step4 : afterEvent [[0, 1], [2], [3], [5], [4, 7], [6]] = [1, 0, 2, 3, 5, 7, 4, 6] := rfl
  have step5 : afterEvent [[0], [1, 2], [3], [5], [4, 7], [6]] = [0, 2, 1, 3, 5, 7, 4, 6] := rfl
  have step6 : afterEvent [[0, 1, 2, 3], [5], [4, 7], [6]] = [3, 2, 1, 0, 5, 7, 4, 6] := rfl
  have step7 : afterEvent [[0, 1], [2, 3, 5], [4, 7], [6]] = [1, 0, 5, 3, 2, 7, 4, 6] := rfl
  have step8 : afterEvent [[0], [1, 2, 3, 5], [4, 7], [6]] = [0, 5, 3, 2, 1, 7, 4, 6] := rfl
  have step9 : afterEvent [[0, 1, 2, 3, 5], [4, 7], [6]] = [5, 3, 2, 1, 0, 7, 4, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked10, checked918, checked970, checked971, checked989, checked1022, checked1023, checked1048, checked1049, checked1050, out1051, List.append_assoc]

def out1060 : List Schedule := [] ++ (out1053.map ([[1, 5], [3], [0, 2], [7], [4], [6]] :: ·) ++
  out1054.map ([[1, 5], [3], [0], [2, 7], [4], [6]] :: ·) ++
  out1055.map ([[1], [5], [3], [0, 2, 7], [4], [6]] :: ·) ++
  out1056.map ([[1, 5], [3], [0], [2], [7], [4, 6]] :: ·) ++
  out1057.map ([[1], [5], [3], [0, 2], [7], [4, 6]] :: ·) ++
  out1058.map ([[1], [5], [3], [0], [2, 7], [4, 6]] :: ·) ++
  out1059.map ([[1, 5], [3], [0, 2, 7], [4, 6]] :: ·) ++ [])

theorem checked1060 : fastSearch 3 11 [1, 5, 3, 0, 2, 7, 4, 6] = out1060 := by
  rewrite [fastSearch_step, next1060]
  have terminal : [1, 5, 3, 0, 2, 7, 4, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 5], [3], [0, 2], [7], [4], [6]] = [5, 1, 3, 2, 0, 7, 4, 6] := rfl
  have step1 : afterEvent [[1, 5], [3], [0], [2, 7], [4], [6]] = [5, 1, 3, 0, 7, 2, 4, 6] := rfl
  have step2 : afterEvent [[1], [5], [3], [0, 2, 7], [4], [6]] = [1, 5, 3, 7, 2, 0, 4, 6] := rfl
  have step3 : afterEvent [[1, 5], [3], [0], [2], [7], [4, 6]] = [5, 1, 3, 0, 2, 7, 6, 4] := rfl
  have step4 : afterEvent [[1], [5], [3], [0, 2], [7], [4, 6]] = [1, 5, 3, 2, 0, 7, 6, 4] := rfl
  have step5 : afterEvent [[1], [5], [3], [0], [2, 7], [4, 6]] = [1, 5, 3, 0, 7, 2, 6, 4] := rfl
  have step6 : afterEvent [[1, 5], [3], [0, 2, 7], [4, 6]] = [5, 1, 3, 7, 2, 0, 6, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked1053, checked1054, checked1055, checked1056, checked1057, checked1058, checked1059, out1060, List.append_assoc]

def out1063 : List Schedule := [] ++ (out1060.map ([[1], [0, 3, 5], [2], [7], [4], [6]] :: ·) ++
  out1061.map ([[1], [0], [3], [5], [2, 7], [4, 6]] :: ·) ++
  out1062.map ([[1], [0, 3, 5], [2, 7], [4, 6]] :: ·) ++ [])

theorem checked1063 : fastSearch 3 12 [1, 0, 3, 5, 2, 7, 4, 6] = out1063 := by
  rewrite [fastSearch_step, next1063]
  have terminal : [1, 0, 3, 5, 2, 7, 4, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 3, 5], [2], [7], [4], [6]] = [1, 5, 3, 0, 2, 7, 4, 6] := rfl
  have step1 : afterEvent [[1], [0], [3], [5], [2, 7], [4, 6]] = [1, 0, 3, 5, 7, 2, 6, 4] := rfl
  have step2 : afterEvent [[1], [0, 3, 5], [2, 7], [4, 6]] = [1, 5, 3, 0, 7, 2, 6, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked1060, checked1061, checked1062, out1063, List.append_assoc]

def out1064 : List Schedule := [] ++ (out1063.map ([[1], [0], [3], [2, 5], [4, 7], [6]] :: ·) ++ [])

theorem checked1064 : fastSearch 3 13 [1, 0, 3, 2, 5, 4, 7, 6] = out1064 := by
  rewrite [fastSearch_step, next1064]
  have terminal : [1, 0, 3, 2, 5, 4, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0], [3], [2, 5], [4, 7], [6]] = [1, 0, 3, 5, 2, 7, 4, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0]
  simp only [checked1063, out1064, List.append_assoc]

def out1069 : List Schedule := [] ++ (out1065.map ([[0], [3], [2, 5], [1, 7], [4], [6]] :: ·) ++
  out1066.map ([[0], [3], [2, 5], [1], [7], [4, 6]] :: ·) ++
  out1067.map ([[0], [3], [2], [5], [1, 7], [4, 6]] :: ·) ++
  out1068.map ([[0, 3], [2, 5], [1, 7], [4, 6]] :: ·) ++ [])

theorem checked1069 : fastSearch 3 12 [0, 3, 2, 5, 1, 7, 4, 6] = out1069 := by
  rewrite [fastSearch_step, next1069]
  have terminal : [0, 3, 2, 5, 1, 7, 4, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0], [3], [2, 5], [1, 7], [4], [6]] = [0, 3, 5, 2, 7, 1, 4, 6] := rfl
  have step1 : afterEvent [[0], [3], [2, 5], [1], [7], [4, 6]] = [0, 3, 5, 2, 1, 7, 6, 4] := rfl
  have step2 : afterEvent [[0], [3], [2], [5], [1, 7], [4, 6]] = [0, 3, 2, 5, 7, 1, 6, 4] := rfl
  have step3 : afterEvent [[0, 3], [2, 5], [1, 7], [4, 6]] = [3, 0, 5, 2, 7, 1, 6, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked1065, checked1066, checked1067, checked1068, out1069, List.append_assoc]

def out1070 : List Schedule := [] ++ (out1069.map ([[0], [3], [2], [1, 5], [4, 7], [6]] :: ·) ++ [])

theorem checked1070 : fastSearch 3 13 [0, 3, 2, 1, 5, 4, 7, 6] = out1070 := by
  rewrite [fastSearch_step, next1070]
  have terminal : [0, 3, 2, 1, 5, 4, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0], [3], [2], [1, 5], [4, 7], [6]] = [0, 3, 2, 5, 1, 7, 4, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0]
  simp only [checked1069, out1070, List.append_assoc]

def out1077 : List Schedule := [] ++ (out1073.map ([[1, 5], [2], [0, 4], [7], [3], [6]] :: ·) ++
  out1074.map ([[1, 5], [2], [0], [4, 7], [3], [6]] :: ·) ++
  out1075.map ([[1], [5], [2], [0, 4, 7], [3], [6]] :: ·) ++
  out1076.map ([[1], [5], [2], [0, 4, 7], [3, 6]] :: ·) ++ [])

theorem checked1077 : fastSearch 3 12 [1, 5, 2, 0, 4, 7, 3, 6] = out1077 := by
  rewrite [fastSearch_step, next1077]
  have terminal : [1, 5, 2, 0, 4, 7, 3, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 5], [2], [0, 4], [7], [3], [6]] = [5, 1, 2, 4, 0, 7, 3, 6] := rfl
  have step1 : afterEvent [[1, 5], [2], [0], [4, 7], [3], [6]] = [5, 1, 2, 0, 7, 4, 3, 6] := rfl
  have step2 : afterEvent [[1], [5], [2], [0, 4, 7], [3], [6]] = [1, 5, 2, 7, 4, 0, 3, 6] := rfl
  have step3 : afterEvent [[1], [5], [2], [0, 4, 7], [3, 6]] = [1, 5, 2, 7, 4, 0, 6, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked1073, checked1074, checked1075, checked1076, out1077, List.append_assoc]

def out1078 : List Schedule := [] ++ (out1072.map ([[1], [0, 2, 5], [4], [3], [7], [6]] :: ·) ++
  out1077.map ([[1], [0, 2, 5], [4], [3, 7], [6]] :: ·) ++ [])

theorem checked1078 : fastSearch 3 13 [1, 0, 2, 5, 4, 3, 7, 6] = out1078 := by
  rewrite [fastSearch_step, next1078]
  have terminal : [1, 0, 2, 5, 4, 3, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 2, 5], [4], [3], [7], [6]] = [1, 5, 2, 0, 4, 3, 7, 6] := rfl
  have step1 : afterEvent [[1], [0, 2, 5], [4], [3, 7], [6]] = [1, 5, 2, 0, 4, 7, 3, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1]
  simp only [checked1072, checked1077, out1078, List.append_assoc]

def out1088 : List Schedule := [] ++ (out1086.map ([[1], [0], [2, 3, 7], [4], [6], [5]] :: ·) ++
  out502.map ([[1], [0, 2], [3], [7], [4, 6], [5]] :: ·) ++
  out1087.map ([[1], [0, 2, 3, 7], [4, 6], [5]] :: ·) ++ [])

theorem checked1088 : fastSearch 3 12 [1, 0, 2, 3, 7, 4, 6, 5] = out1088 := by
  rewrite [fastSearch_step, next1088]
  have terminal : [1, 0, 2, 3, 7, 4, 6, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0], [2, 3, 7], [4], [6], [5]] = [1, 0, 7, 3, 2, 4, 6, 5] := rfl
  have step1 : afterEvent [[1], [0, 2], [3], [7], [4, 6], [5]] = [1, 2, 0, 3, 7, 6, 4, 5] := rfl
  have step2 : afterEvent [[1], [0, 2, 3, 7], [4, 6], [5]] = [1, 7, 3, 2, 0, 6, 4, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked1086, checked502, checked1087, out1088, List.append_assoc]

def out1096 : List Schedule := [] ++ (out1089.map ([[0, 2, 7], [3], [1], [4], [6], [5]] :: ·) ++
  out1090.map ([[0, 2], [7], [3], [1, 4], [6], [5]] :: ·) ++
  out1091.map ([[0], [2, 7], [3], [1, 4], [6], [5]] :: ·) ++
  out1092.map ([[0, 2], [7], [3], [1], [4, 6], [5]] :: ·) ++
  out1093.map ([[0], [2, 7], [3], [1], [4, 6], [5]] :: ·) ++
  out1094.map ([[0], [2], [7], [3], [1, 4, 6], [5]] :: ·) ++
  out1095.map ([[0, 2, 7], [3], [1, 4, 6], [5]] :: ·) ++ [])

theorem checked1096 : fastSearch 3 11 [0, 2, 7, 3, 1, 4, 6, 5] = out1096 := by
  rewrite [fastSearch_step, next1096]
  have terminal : [0, 2, 7, 3, 1, 4, 6, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 2, 7], [3], [1], [4], [6], [5]] = [7, 2, 0, 3, 1, 4, 6, 5] := rfl
  have step1 : afterEvent [[0, 2], [7], [3], [1, 4], [6], [5]] = [2, 0, 7, 3, 4, 1, 6, 5] := rfl
  have step2 : afterEvent [[0], [2, 7], [3], [1, 4], [6], [5]] = [0, 7, 2, 3, 4, 1, 6, 5] := rfl
  have step3 : afterEvent [[0, 2], [7], [3], [1], [4, 6], [5]] = [2, 0, 7, 3, 1, 6, 4, 5] := rfl
  have step4 : afterEvent [[0], [2, 7], [3], [1], [4, 6], [5]] = [0, 7, 2, 3, 1, 6, 4, 5] := rfl
  have step5 : afterEvent [[0], [2], [7], [3], [1, 4, 6], [5]] = [0, 2, 7, 3, 6, 4, 1, 5] := rfl
  have step6 : afterEvent [[0, 2, 7], [3], [1, 4, 6], [5]] = [7, 2, 0, 3, 6, 4, 1, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked1089, checked1090, checked1091, checked1092, checked1093, checked1094, checked1095, out1096, List.append_assoc]

def out1098 : List Schedule := [] ++ (out1096.map ([[0], [2], [1, 3, 7], [4], [6], [5]] :: ·) ++
  out595.map ([[0, 2], [1], [3], [7], [4, 6], [5]] :: ·) ++
  out1097.map ([[0, 2], [1, 3, 7], [4, 6], [5]] :: ·) ++ [])

theorem checked1098 : fastSearch 3 12 [0, 2, 1, 3, 7, 4, 6, 5] = out1098 := by
  rewrite [fastSearch_step, next1098]
  have terminal : [0, 2, 1, 3, 7, 4, 6, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0], [2], [1, 3, 7], [4], [6], [5]] = [0, 2, 7, 3, 1, 4, 6, 5] := rfl
  have step1 : afterEvent [[0, 2], [1], [3], [7], [4, 6], [5]] = [2, 0, 1, 3, 7, 6, 4, 5] := rfl
  have step2 : afterEvent [[0, 2], [1, 3, 7], [4, 6], [5]] = [2, 0, 7, 3, 1, 6, 4, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked1096, checked595, checked1097, out1098, List.append_assoc]

def out1104 : List Schedule := [] ++ (out12.map ([[0, 1, 2], [3], [4], [7], [6], [5]] :: ·) ++
  out14.map ([[0, 1, 2], [3, 4], [7], [6], [5]] :: ·) ++
  out211.map ([[0], [1], [2, 3, 4], [7], [6], [5]] :: ·) ++
  out1085.map ([[0, 1, 2, 3, 4], [7], [6], [5]] :: ·) ++
  out1088.map ([[0, 1], [2], [3], [4, 7], [6], [5]] :: ·) ++
  out1098.map ([[0], [1, 2], [3], [4, 7], [6], [5]] :: ·) ++
  out1099.map ([[0, 1, 2, 3], [4, 7], [6], [5]] :: ·) ++
  out1100.map ([[0, 1, 2], [3, 4, 7], [6], [5]] :: ·) ++
  out1101.map ([[0, 1], [2, 3, 4, 7], [6], [5]] :: ·) ++
  out1102.map ([[0], [1, 2, 3, 4, 7], [6], [5]] :: ·) ++
  out1103.map ([[0, 1, 2, 3, 4, 7], [6], [5]] :: ·) ++ [])

theorem checked1104 : fastSearch 3 13 [0, 1, 2, 3, 4, 7, 6, 5] = out1104 := by
  rewrite [fastSearch_step, next1104]
  have terminal : [0, 1, 2, 3, 4, 7, 6, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 1, 2], [3], [4], [7], [6], [5]] = [2, 1, 0, 3, 4, 7, 6, 5] := rfl
  have step1 : afterEvent [[0, 1, 2], [3, 4], [7], [6], [5]] = [2, 1, 0, 4, 3, 7, 6, 5] := rfl
  have step2 : afterEvent [[0], [1], [2, 3, 4], [7], [6], [5]] = [0, 1, 4, 3, 2, 7, 6, 5] := rfl
  have step3 : afterEvent [[0, 1, 2, 3, 4], [7], [6], [5]] = [4, 3, 2, 1, 0, 7, 6, 5] := rfl
  have step4 : afterEvent [[0, 1], [2], [3], [4, 7], [6], [5]] = [1, 0, 2, 3, 7, 4, 6, 5] := rfl
  have step5 : afterEvent [[0], [1, 2], [3], [4, 7], [6], [5]] = [0, 2, 1, 3, 7, 4, 6, 5] := rfl
  have step6 : afterEvent [[0, 1, 2, 3], [4, 7], [6], [5]] = [3, 2, 1, 0, 7, 4, 6, 5] := rfl
  have step7 : afterEvent [[0, 1, 2], [3, 4, 7], [6], [5]] = [2, 1, 0, 7, 4, 3, 6, 5] := rfl
  have step8 : afterEvent [[0, 1], [2, 3, 4, 7], [6], [5]] = [1, 0, 7, 4, 3, 2, 6, 5] := rfl
  have step9 : afterEvent [[0], [1, 2, 3, 4, 7], [6], [5]] = [0, 7, 4, 3, 2, 1, 6, 5] := rfl
  have step10 : afterEvent [[0, 1, 2, 3, 4, 7], [6], [5]] = [7, 4, 3, 2, 1, 0, 6, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10]
  simp only [checked12, checked14, checked211, checked1085, checked1088, checked1098, checked1099, checked1100, checked1101, checked1102, checked1103, out1104, List.append_assoc]

def out1111 : List Schedule := [] ++ (out1106.map ([[0, 1], [3], [2, 4], [7], [6], [5]] :: ·) ++
  out1107.map ([[0, 1], [3], [2], [4, 7], [6], [5]] :: ·) ++
  out1108.map ([[0], [1], [3], [2, 4, 7], [6], [5]] :: ·) ++
  out1109.map ([[0], [1, 3], [2, 4, 7], [6], [5]] :: ·) ++
  out1110.map ([[0, 1, 3], [2, 4, 7], [6], [5]] :: ·) ++ [])

theorem checked1111 : fastSearch 3 13 [0, 1, 3, 2, 4, 7, 6, 5] = out1111 := by
  rewrite [fastSearch_step, next1111]
  have terminal : [0, 1, 3, 2, 4, 7, 6, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 1], [3], [2, 4], [7], [6], [5]] = [1, 0, 3, 4, 2, 7, 6, 5] := rfl
  have step1 : afterEvent [[0, 1], [3], [2], [4, 7], [6], [5]] = [1, 0, 3, 2, 7, 4, 6, 5] := rfl
  have step2 : afterEvent [[0], [1], [3], [2, 4, 7], [6], [5]] = [0, 1, 3, 7, 4, 2, 6, 5] := rfl
  have step3 : afterEvent [[0], [1, 3], [2, 4, 7], [6], [5]] = [0, 3, 1, 7, 4, 2, 6, 5] := rfl
  have step4 : afterEvent [[0, 1, 3], [2, 4, 7], [6], [5]] = [3, 1, 0, 7, 4, 2, 6, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4]
  simp only [checked1106, checked1107, checked1108, checked1109, checked1110, out1111, List.append_assoc]

def out1119 : List Schedule := [] ++ (out14.map ([[0, 1, 2], [4], [3], [7], [6], [5]] :: ·) ++
  out1114.map ([[0, 1], [2, 4], [3], [7], [6], [5]] :: ·) ++
  out1115.map ([[0], [1, 2, 4], [3], [7], [6], [5]] :: ·) ++
  out1116.map ([[0, 1, 2], [4], [3, 7], [6], [5]] :: ·) ++
  out1117.map ([[0], [1, 2, 4], [3, 7], [6], [5]] :: ·) ++
  out1118.map ([[0, 1, 2, 4], [3, 7], [6], [5]] :: ·) ++ [])

theorem checked1119 : fastSearch 3 13 [0, 1, 2, 4, 3, 7, 6, 5] = out1119 := by
  rewrite [fastSearch_step, next1119]
  have terminal : [0, 1, 2, 4, 3, 7, 6, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 1, 2], [4], [3], [7], [6], [5]] = [2, 1, 0, 4, 3, 7, 6, 5] := rfl
  have step1 : afterEvent [[0, 1], [2, 4], [3], [7], [6], [5]] = [1, 0, 4, 2, 3, 7, 6, 5] := rfl
  have step2 : afterEvent [[0], [1, 2, 4], [3], [7], [6], [5]] = [0, 4, 2, 1, 3, 7, 6, 5] := rfl
  have step3 : afterEvent [[0, 1, 2], [4], [3, 7], [6], [5]] = [2, 1, 0, 4, 7, 3, 6, 5] := rfl
  have step4 : afterEvent [[0], [1, 2, 4], [3, 7], [6], [5]] = [0, 4, 2, 1, 7, 3, 6, 5] := rfl
  have step5 : afterEvent [[0, 1, 2, 4], [3, 7], [6], [5]] = [4, 2, 1, 0, 7, 3, 6, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5]
  simp only [checked14, checked1114, checked1115, checked1116, checked1117, checked1118, out1119, List.append_assoc]

def out1125 : List Schedule := [] ++ (out1122.map ([[0], [4], [1, 3, 7], [2], [6], [5]] :: ·) ++
  out1123.map ([[0, 4], [1], [3], [7], [2, 6], [5]] :: ·) ++
  out1124.map ([[0, 4], [1, 3, 7], [2, 6], [5]] :: ·) ++ [])

theorem checked1125 : fastSearch 3 12 [0, 4, 1, 3, 7, 2, 6, 5] = out1125 := by
  rewrite [fastSearch_step, next1125]
  have terminal : [0, 4, 1, 3, 7, 2, 6, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0], [4], [1, 3, 7], [2], [6], [5]] = [0, 4, 7, 3, 1, 2, 6, 5] := rfl
  have step1 : afterEvent [[0, 4], [1], [3], [7], [2, 6], [5]] = [4, 0, 1, 3, 7, 6, 2, 5] := rfl
  have step2 : afterEvent [[0, 4], [1, 3, 7], [2, 6], [5]] = [4, 0, 7, 3, 1, 6, 2, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked1122, checked1123, checked1124, out1125, List.append_assoc]

def out1126 : List Schedule := [] ++ (out212.map ([[0, 1, 4], [3], [2], [7], [6], [5]] :: ·) ++
  out1121.map ([[0, 1], [4], [3], [2, 7], [6], [5]] :: ·) ++
  out1125.map ([[0], [1, 4], [3], [2, 7], [6], [5]] :: ·) ++ [])

theorem checked1126 : fastSearch 3 13 [0, 1, 4, 3, 2, 7, 6, 5] = out1126 := by
  rewrite [fastSearch_step, next1126]
  have terminal : [0, 1, 4, 3, 2, 7, 6, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 1, 4], [3], [2], [7], [6], [5]] = [4, 1, 0, 3, 2, 7, 6, 5] := rfl
  have step1 : afterEvent [[0, 1], [4], [3], [2, 7], [6], [5]] = [1, 0, 4, 3, 7, 2, 6, 5] := rfl
  have step2 : afterEvent [[0], [1, 4], [3], [2, 7], [6], [5]] = [0, 4, 1, 3, 7, 2, 6, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked212, checked1121, checked1125, out1126, List.append_assoc]

def out1142 : List Schedule := [] ++ (out19.map ([[0, 1, 2], [3], [4], [5], [6], [7]] :: ·) ++
  out36.map ([[0, 1, 2], [3, 4], [5], [6], [7]] :: ·) ++
  out214.map ([[0], [1], [2, 3, 4], [5], [6], [7]] :: ·) ++
  out215.map ([[0, 1, 2, 3, 4], [5], [6], [7]] :: ·) ++
  out301.map ([[0, 1], [2], [3], [4, 5], [6], [7]] :: ·) ++
  out452.map ([[0], [1, 2], [3], [4, 5], [6], [7]] :: ·) ++
  out459.map ([[0, 1, 2, 3], [4, 5], [6], [7]] :: ·) ++
  out460.map ([[0, 1, 2], [3, 4, 5], [6], [7]] :: ·) ++
  out464.map ([[0, 1], [2, 3, 4, 5], [6], [7]] :: ·) ++
  out465.map ([[0], [1, 2, 3, 4, 5], [6], [7]] :: ·) ++
  out466.map ([[0, 1, 2, 3, 4, 5], [6], [7]] :: ·) ++
  out544.map ([[0, 1], [2], [3], [4], [5, 6], [7]] :: ·) ++
  out659.map ([[0], [1, 2], [3], [4], [5, 6], [7]] :: ·) ++
  out663.map ([[0, 1, 2, 3], [4], [5, 6], [7]] :: ·) ++
  out697.map ([[0, 1], [2, 3, 4], [5, 6], [7]] :: ·) ++
  out698.map ([[0], [1, 2, 3, 4], [5, 6], [7]] :: ·) ++
  out699.map ([[0, 1, 2, 3, 4], [5, 6], [7]] :: ·) ++
  out738.map ([[0], [1], [2], [3], [4, 5, 6], [7]] :: ·) ++
  out739.map ([[0, 1, 2], [3], [4, 5, 6], [7]] :: ·) ++
  out766.map ([[0], [1], [2, 3], [4, 5, 6], [7]] :: ·) ++
  out767.map ([[0], [1, 2, 3], [4, 5, 6], [7]] :: ·) ++
  out768.map ([[0, 1, 2, 3], [4, 5, 6], [7]] :: ·) ++
  out769.map ([[0, 1], [2], [3, 4, 5, 6], [7]] :: ·) ++
  out770.map ([[0], [1, 2], [3, 4, 5, 6], [7]] :: ·) ++
  out771.map ([[0, 1, 2], [3, 4, 5, 6], [7]] :: ·) ++
  out772.map ([[0], [1], [2, 3, 4, 5, 6], [7]] :: ·) ++
  out773.map ([[0, 1], [2, 3, 4, 5, 6], [7]] :: ·) ++
  out774.map ([[0], [1, 2, 3, 4, 5, 6], [7]] :: ·) ++
  out775.map ([[0, 1, 2, 3, 4, 5, 6], [7]] :: ·) ++
  out818.map ([[0, 1], [2], [3], [4], [5], [6, 7]] :: ·) ++
  out894.map ([[0], [1, 2], [3], [4], [5], [6, 7]] :: ·) ++
  out901.map ([[0, 1, 2, 3], [4], [5], [6, 7]] :: ·) ++
  out911.map ([[0, 1], [2, 3, 4], [5], [6, 7]] :: ·) ++
  out912.map ([[0], [1, 2, 3, 4], [5], [6, 7]] :: ·) ++
  out913.map ([[0, 1, 2, 3, 4], [5], [6, 7]] :: ·) ++
  out1051.map ([[0], [1], [2], [3], [4, 5], [6, 7]] :: ·) ++
  out1052.map ([[0, 1, 2], [3], [4, 5], [6, 7]] :: ·) ++
  out1064.map ([[0, 1], [2, 3], [4, 5], [6, 7]] :: ·) ++
  out1070.map ([[0], [1, 2, 3], [4, 5], [6, 7]] :: ·) ++
  out1071.map ([[0, 1, 2, 3], [4, 5], [6, 7]] :: ·) ++
  out1078.map ([[0, 1], [2], [3, 4, 5], [6, 7]] :: ·) ++
  out1079.map ([[0], [1, 2], [3, 4, 5], [6, 7]] :: ·) ++
  out1080.map ([[0, 1, 2], [3, 4, 5], [6, 7]] :: ·) ++
  out1081.map ([[0], [1], [2, 3, 4, 5], [6, 7]] :: ·) ++
  out1082.map ([[0, 1], [2, 3, 4, 5], [6, 7]] :: ·) ++
  out1083.map ([[0], [1, 2, 3, 4, 5], [6, 7]] :: ·) ++
  out1084.map ([[0, 1, 2, 3, 4, 5], [6, 7]] :: ·) ++
  out1104.map ([[0], [1], [2], [3], [4], [5, 6, 7]] :: ·) ++
  out1105.map ([[0, 1, 2], [3], [4], [5, 6, 7]] :: ·) ++
  out1111.map ([[0], [1], [2, 3], [4], [5, 6, 7]] :: ·) ++
  out1112.map ([[0], [1, 2, 3], [4], [5, 6, 7]] :: ·) ++
  out1113.map ([[0, 1, 2, 3], [4], [5, 6, 7]] :: ·) ++
  out1119.map ([[0], [1], [2], [3, 4], [5, 6, 7]] :: ·) ++
  out1120.map ([[0, 1, 2], [3, 4], [5, 6, 7]] :: ·) ++
  out1126.map ([[0], [1], [2, 3, 4], [5, 6, 7]] :: ·) ++
  out1127.map ([[0, 1], [2, 3, 4], [5, 6, 7]] :: ·) ++
  out1128.map ([[0], [1, 2, 3, 4], [5, 6, 7]] :: ·) ++
  out1129.map ([[0, 1, 2, 3, 4], [5, 6, 7]] :: ·) ++
  out1130.map ([[0, 1, 2], [3], [4, 5, 6, 7]] :: ·) ++
  out1131.map ([[0], [1], [2, 3], [4, 5, 6, 7]] :: ·) ++
  out1132.map ([[0, 1], [2, 3], [4, 5, 6, 7]] :: ·) ++
  out1133.map ([[0], [1, 2, 3], [4, 5, 6, 7]] :: ·) ++
  out1134.map ([[0, 1, 2, 3], [4, 5, 6, 7]] :: ·) ++
  out1135.map ([[0], [1], [2], [3, 4, 5, 6, 7]] :: ·) ++
  out1136.map ([[0, 1], [2], [3, 4, 5, 6, 7]] :: ·) ++
  out1137.map ([[0], [1, 2], [3, 4, 5, 6, 7]] :: ·) ++
  out1138.map ([[0, 1, 2], [3, 4, 5, 6, 7]] :: ·) ++
  out1139.map ([[0], [1], [2, 3, 4, 5, 6, 7]] :: ·) ++
  out1140.map ([[0, 1], [2, 3, 4, 5, 6, 7]] :: ·) ++
  out1141.map ([[0], [1, 2, 3, 4, 5, 6, 7]] :: ·) ++ [])

theorem checked1142 : fastSearch 3 14 (List.range 8) = out1142 := by
  rewrite [fastSearch_step, next1142]
  have terminal : (List.range 8) ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 1, 2], [3], [4], [5], [6], [7]] = [2, 1, 0, 3, 4, 5, 6, 7] := rfl
  have step1 : afterEvent [[0, 1, 2], [3, 4], [5], [6], [7]] = [2, 1, 0, 4, 3, 5, 6, 7] := rfl
  have step2 : afterEvent [[0], [1], [2, 3, 4], [5], [6], [7]] = [0, 1, 4, 3, 2, 5, 6, 7] := rfl
  have step3 : afterEvent [[0, 1, 2, 3, 4], [5], [6], [7]] = [4, 3, 2, 1, 0, 5, 6, 7] := rfl
  have step4 : afterEvent [[0, 1], [2], [3], [4, 5], [6], [7]] = [1, 0, 2, 3, 5, 4, 6, 7] := rfl
  have step5 : afterEvent [[0], [1, 2], [3], [4, 5], [6], [7]] = [0, 2, 1, 3, 5, 4, 6, 7] := rfl
  have step6 : afterEvent [[0, 1, 2, 3], [4, 5], [6], [7]] = [3, 2, 1, 0, 5, 4, 6, 7] := rfl
  have step7 : afterEvent [[0, 1, 2], [3, 4, 5], [6], [7]] = [2, 1, 0, 5, 4, 3, 6, 7] := rfl
  have step8 : afterEvent [[0, 1], [2, 3, 4, 5], [6], [7]] = [1, 0, 5, 4, 3, 2, 6, 7] := rfl
  have step9 : afterEvent [[0], [1, 2, 3, 4, 5], [6], [7]] = [0, 5, 4, 3, 2, 1, 6, 7] := rfl
  have step10 : afterEvent [[0, 1, 2, 3, 4, 5], [6], [7]] = [5, 4, 3, 2, 1, 0, 6, 7] := rfl
  have step11 : afterEvent [[0, 1], [2], [3], [4], [5, 6], [7]] = [1, 0, 2, 3, 4, 6, 5, 7] := rfl
  have step12 : afterEvent [[0], [1, 2], [3], [4], [5, 6], [7]] = [0, 2, 1, 3, 4, 6, 5, 7] := rfl
  have step13 : afterEvent [[0, 1, 2, 3], [4], [5, 6], [7]] = [3, 2, 1, 0, 4, 6, 5, 7] := rfl
  have step14 : afterEvent [[0, 1], [2, 3, 4], [5, 6], [7]] = [1, 0, 4, 3, 2, 6, 5, 7] := rfl
  have step15 : afterEvent [[0], [1, 2, 3, 4], [5, 6], [7]] = [0, 4, 3, 2, 1, 6, 5, 7] := rfl
  have step16 : afterEvent [[0, 1, 2, 3, 4], [5, 6], [7]] = [4, 3, 2, 1, 0, 6, 5, 7] := rfl
  have step17 : afterEvent [[0], [1], [2], [3], [4, 5, 6], [7]] = [0, 1, 2, 3, 6, 5, 4, 7] := rfl
  have step18 : afterEvent [[0, 1, 2], [3], [4, 5, 6], [7]] = [2, 1, 0, 3, 6, 5, 4, 7] := rfl
  have step19 : afterEvent [[0], [1], [2, 3], [4, 5, 6], [7]] = [0, 1, 3, 2, 6, 5, 4, 7] := rfl
  have step20 : afterEvent [[0], [1, 2, 3], [4, 5, 6], [7]] = [0, 3, 2, 1, 6, 5, 4, 7] := rfl
  have step21 : afterEvent [[0, 1, 2, 3], [4, 5, 6], [7]] = [3, 2, 1, 0, 6, 5, 4, 7] := rfl
  have step22 : afterEvent [[0, 1], [2], [3, 4, 5, 6], [7]] = [1, 0, 2, 6, 5, 4, 3, 7] := rfl
  have step23 : afterEvent [[0], [1, 2], [3, 4, 5, 6], [7]] = [0, 2, 1, 6, 5, 4, 3, 7] := rfl
  have step24 : afterEvent [[0, 1, 2], [3, 4, 5, 6], [7]] = [2, 1, 0, 6, 5, 4, 3, 7] := rfl
  have step25 : afterEvent [[0], [1], [2, 3, 4, 5, 6], [7]] = [0, 1, 6, 5, 4, 3, 2, 7] := rfl
  have step26 : afterEvent [[0, 1], [2, 3, 4, 5, 6], [7]] = [1, 0, 6, 5, 4, 3, 2, 7] := rfl
  have step27 : afterEvent [[0], [1, 2, 3, 4, 5, 6], [7]] = [0, 6, 5, 4, 3, 2, 1, 7] := rfl
  have step28 : afterEvent [[0, 1, 2, 3, 4, 5, 6], [7]] = [6, 5, 4, 3, 2, 1, 0, 7] := rfl
  have step29 : afterEvent [[0, 1], [2], [3], [4], [5], [6, 7]] = [1, 0, 2, 3, 4, 5, 7, 6] := rfl
  have step30 : afterEvent [[0], [1, 2], [3], [4], [5], [6, 7]] = [0, 2, 1, 3, 4, 5, 7, 6] := rfl
  have step31 : afterEvent [[0, 1, 2, 3], [4], [5], [6, 7]] = [3, 2, 1, 0, 4, 5, 7, 6] := rfl
  have step32 : afterEvent [[0, 1], [2, 3, 4], [5], [6, 7]] = [1, 0, 4, 3, 2, 5, 7, 6] := rfl
  have step33 : afterEvent [[0], [1, 2, 3, 4], [5], [6, 7]] = [0, 4, 3, 2, 1, 5, 7, 6] := rfl
  have step34 : afterEvent [[0, 1, 2, 3, 4], [5], [6, 7]] = [4, 3, 2, 1, 0, 5, 7, 6] := rfl
  have step35 : afterEvent [[0], [1], [2], [3], [4, 5], [6, 7]] = [0, 1, 2, 3, 5, 4, 7, 6] := rfl
  have step36 : afterEvent [[0, 1, 2], [3], [4, 5], [6, 7]] = [2, 1, 0, 3, 5, 4, 7, 6] := rfl
  have step37 : afterEvent [[0, 1], [2, 3], [4, 5], [6, 7]] = [1, 0, 3, 2, 5, 4, 7, 6] := rfl
  have step38 : afterEvent [[0], [1, 2, 3], [4, 5], [6, 7]] = [0, 3, 2, 1, 5, 4, 7, 6] := rfl
  have step39 : afterEvent [[0, 1, 2, 3], [4, 5], [6, 7]] = [3, 2, 1, 0, 5, 4, 7, 6] := rfl
  have step40 : afterEvent [[0, 1], [2], [3, 4, 5], [6, 7]] = [1, 0, 2, 5, 4, 3, 7, 6] := rfl
  have step41 : afterEvent [[0], [1, 2], [3, 4, 5], [6, 7]] = [0, 2, 1, 5, 4, 3, 7, 6] := rfl
  have step42 : afterEvent [[0, 1, 2], [3, 4, 5], [6, 7]] = [2, 1, 0, 5, 4, 3, 7, 6] := rfl
  have step43 : afterEvent [[0], [1], [2, 3, 4, 5], [6, 7]] = [0, 1, 5, 4, 3, 2, 7, 6] := rfl
  have step44 : afterEvent [[0, 1], [2, 3, 4, 5], [6, 7]] = [1, 0, 5, 4, 3, 2, 7, 6] := rfl
  have step45 : afterEvent [[0], [1, 2, 3, 4, 5], [6, 7]] = [0, 5, 4, 3, 2, 1, 7, 6] := rfl
  have step46 : afterEvent [[0, 1, 2, 3, 4, 5], [6, 7]] = [5, 4, 3, 2, 1, 0, 7, 6] := rfl
  have step47 : afterEvent [[0], [1], [2], [3], [4], [5, 6, 7]] = [0, 1, 2, 3, 4, 7, 6, 5] := rfl
  have step48 : afterEvent [[0, 1, 2], [3], [4], [5, 6, 7]] = [2, 1, 0, 3, 4, 7, 6, 5] := rfl
  have step49 : afterEvent [[0], [1], [2, 3], [4], [5, 6, 7]] = [0, 1, 3, 2, 4, 7, 6, 5] := rfl
  have step50 : afterEvent [[0], [1, 2, 3], [4], [5, 6, 7]] = [0, 3, 2, 1, 4, 7, 6, 5] := rfl
  have step51 : afterEvent [[0, 1, 2, 3], [4], [5, 6, 7]] = [3, 2, 1, 0, 4, 7, 6, 5] := rfl
  have step52 : afterEvent [[0], [1], [2], [3, 4], [5, 6, 7]] = [0, 1, 2, 4, 3, 7, 6, 5] := rfl
  have step53 : afterEvent [[0, 1, 2], [3, 4], [5, 6, 7]] = [2, 1, 0, 4, 3, 7, 6, 5] := rfl
  have step54 : afterEvent [[0], [1], [2, 3, 4], [5, 6, 7]] = [0, 1, 4, 3, 2, 7, 6, 5] := rfl
  have step55 : afterEvent [[0, 1], [2, 3, 4], [5, 6, 7]] = [1, 0, 4, 3, 2, 7, 6, 5] := rfl
  have step56 : afterEvent [[0], [1, 2, 3, 4], [5, 6, 7]] = [0, 4, 3, 2, 1, 7, 6, 5] := rfl
  have step57 : afterEvent [[0, 1, 2, 3, 4], [5, 6, 7]] = [4, 3, 2, 1, 0, 7, 6, 5] := rfl
  have step58 : afterEvent [[0, 1, 2], [3], [4, 5, 6, 7]] = [2, 1, 0, 3, 7, 6, 5, 4] := rfl
  have step59 : afterEvent [[0], [1], [2, 3], [4, 5, 6, 7]] = [0, 1, 3, 2, 7, 6, 5, 4] := rfl
  have step60 : afterEvent [[0, 1], [2, 3], [4, 5, 6, 7]] = [1, 0, 3, 2, 7, 6, 5, 4] := rfl
  have step61 : afterEvent [[0], [1, 2, 3], [4, 5, 6, 7]] = [0, 3, 2, 1, 7, 6, 5, 4] := rfl
  have step62 : afterEvent [[0, 1, 2, 3], [4, 5, 6, 7]] = [3, 2, 1, 0, 7, 6, 5, 4] := rfl
  have step63 : afterEvent [[0], [1], [2], [3, 4, 5, 6, 7]] = [0, 1, 2, 7, 6, 5, 4, 3] := rfl
  have step64 : afterEvent [[0, 1], [2], [3, 4, 5, 6, 7]] = [1, 0, 2, 7, 6, 5, 4, 3] := rfl
  have step65 : afterEvent [[0], [1, 2], [3, 4, 5, 6, 7]] = [0, 2, 1, 7, 6, 5, 4, 3] := rfl
  have step66 : afterEvent [[0, 1, 2], [3, 4, 5, 6, 7]] = [2, 1, 0, 7, 6, 5, 4, 3] := rfl
  have step67 : afterEvent [[0], [1], [2, 3, 4, 5, 6, 7]] = [0, 1, 7, 6, 5, 4, 3, 2] := rfl
  have step68 : afterEvent [[0, 1], [2, 3, 4, 5, 6, 7]] = [1, 0, 7, 6, 5, 4, 3, 2] := rfl
  have step69 : afterEvent [[0], [1, 2, 3, 4, 5, 6, 7]] = [0, 7, 6, 5, 4, 3, 2, 1] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10, step11, step12, step13, step14, step15, step16, step17, step18, step19, step20, step21, step22, step23, step24, step25, step26, step27, step28, step29, step30, step31, step32, step33, step34, step35, step36, step37, step38, step39, step40, step41, step42, step43, step44, step45, step46, step47, step48, step49, step50, step51, step52, step53, step54, step55, step56, step57, step58, step59, step60, step61, step62, step63, step64, step65, step66, step67, step68, step69]
  simp only [checked19, checked36, checked214, checked215, checked301, checked452, checked459, checked460, checked464, checked465, checked466, checked544, checked659, checked663, checked697, checked698, checked699, checked738, checked739, checked766, checked767, checked768, checked769, checked770, checked771, checked772, checked773, checked774, checked775, checked818, checked894, checked901, checked911, checked912, checked913, checked1051, checked1052, checked1064, checked1070, checked1071, checked1078, checked1079, checked1080, checked1081, checked1082, checked1083, checked1084, checked1104, checked1105, checked1111, checked1112, checked1113, checked1119, checked1120, checked1126, checked1127, checked1128, checked1129, checked1130, checked1131, checked1132, checked1133, checked1134, checked1135, checked1136, checked1137, checked1138, checked1139, checked1140, checked1141, out1142, List.append_assoc]

def paths : List Schedule := out1142

theorem paths_eq : markedEightSchedulesWithoutFourAt 3 = paths := by
  exact (searchWithoutFour_eq 3).symm.trans ((fastSearch_eq 3 14 (List.range 8)).symm.trans checked1142)

end MarkedDeterminantCoverage3
