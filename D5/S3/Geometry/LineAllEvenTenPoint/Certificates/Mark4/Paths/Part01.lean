/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/Paths/Part01
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/Paths/Part01.checked3
   digest: Combine exact sweep branches for mark 4. -/
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction0
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction1
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction2
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction3
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction4
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction5
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction6
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction7
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction8
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction9
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction10
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction11
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction12
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction13
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction14
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction15
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction16
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction17
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction18
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction19
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction20
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction21
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction22
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction23
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction24
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction25
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction26
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction27
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction28
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction29
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction30
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction31
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction32
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction33
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction34
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction35
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction36
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction37
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction38
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction39
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction40
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction41
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction42
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction43
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction44
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction45
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction46
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction47
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction48
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction49
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction50
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction51
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction52
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction53
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction54
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction55
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction56
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction57

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage4

set_option maxRecDepth 200000
set_option maxHeartbeats 0

attribute [local irreducible] fastSearch

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

def out3 : List Schedule := [] ++ (out0.map ([[2], [1], [5], [0, 4, 6], [3], [7]] :: ·) ++
  out1.map ([[2], [1, 5], [0], [4], [6], [3, 7]] :: ·) ++
  out2.map ([[2], [1, 5], [0, 4, 6], [3, 7]] :: ·) ++ [])

theorem checked3 : fastSearch 4 11 [2, 1, 5, 0, 4, 6, 3, 7] = out3 := by
  rewrite [fastSearch_step, next3]
  have terminal : [2, 1, 5, 0, 4, 6, 3, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1], [5], [0, 4, 6], [3], [7]] = [2, 1, 5, 6, 4, 0, 3, 7] := rfl
  have step1 : afterEvent [[2], [1, 5], [0], [4], [6], [3, 7]] = [2, 5, 1, 0, 4, 6, 7, 3] := rfl
  have step2 : afterEvent [[2], [1, 5], [0, 4, 6], [3, 7]] = [2, 5, 1, 6, 4, 0, 7, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked0, checked1, checked2, out3, List.append_assoc]

def out6 : List Schedule := [] ++ (out3.map ([[2], [1], [0, 5], [4], [3, 6], [7]] :: ·) ++
  out4.map ([[2], [1], [0, 5], [4], [3], [6, 7]] :: ·) ++
  out5.map ([[2], [1], [0], [5], [4], [3, 6, 7]] :: ·) ++ [])

theorem checked6 : fastSearch 4 12 [2, 1, 0, 5, 4, 3, 6, 7] = out6 := by
  rewrite [fastSearch_step, next6]
  have terminal : [2, 1, 0, 5, 4, 3, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1], [0, 5], [4], [3, 6], [7]] = [2, 1, 5, 0, 4, 6, 3, 7] := rfl
  have step1 : afterEvent [[2], [1], [0, 5], [4], [3], [6, 7]] = [2, 1, 5, 0, 4, 3, 7, 6] := rfl
  have step2 : afterEvent [[2], [1], [0], [5], [4], [3, 6, 7]] = [2, 1, 0, 5, 4, 7, 6, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked3, checked4, checked5, out6, List.append_assoc]

def out14 : List Schedule := [] ++ (out7.map ([[2], [1, 3, 6], [4], [0], [5], [7]] :: ·) ++
  out8.map ([[2], [1, 3], [6], [4], [0, 5], [7]] :: ·) ++
  out9.map ([[2], [1], [3, 6], [4], [0, 5], [7]] :: ·) ++
  out10.map ([[2], [1, 3], [6], [4], [0], [5, 7]] :: ·) ++
  out11.map ([[2], [1], [3, 6], [4], [0], [5, 7]] :: ·) ++
  out12.map ([[2], [1], [3], [6], [4], [0, 5, 7]] :: ·) ++
  out13.map ([[2], [1, 3, 6], [4], [0, 5, 7]] :: ·) ++ [])

theorem checked14 : fastSearch 4 11 [2, 1, 3, 6, 4, 0, 5, 7] = out14 := by
  rewrite [fastSearch_step, next14]
  have terminal : [2, 1, 3, 6, 4, 0, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1, 3, 6], [4], [0], [5], [7]] = [2, 6, 3, 1, 4, 0, 5, 7] := rfl
  have step1 : afterEvent [[2], [1, 3], [6], [4], [0, 5], [7]] = [2, 3, 1, 6, 4, 5, 0, 7] := rfl
  have step2 : afterEvent [[2], [1], [3, 6], [4], [0, 5], [7]] = [2, 1, 6, 3, 4, 5, 0, 7] := rfl
  have step3 : afterEvent [[2], [1, 3], [6], [4], [0], [5, 7]] = [2, 3, 1, 6, 4, 0, 7, 5] := rfl
  have step4 : afterEvent [[2], [1], [3, 6], [4], [0], [5, 7]] = [2, 1, 6, 3, 4, 0, 7, 5] := rfl
  have step5 : afterEvent [[2], [1], [3], [6], [4], [0, 5, 7]] = [2, 1, 3, 6, 4, 7, 5, 0] := rfl
  have step6 : afterEvent [[2], [1, 3, 6], [4], [0, 5, 7]] = [2, 6, 3, 1, 4, 7, 5, 0] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked7, checked8, checked9, checked10, checked11, checked12, checked13, out14, List.append_assoc]

def out17 : List Schedule := [] ++ (out14.map ([[2], [1], [3], [0, 4, 6], [5], [7]] :: ·) ++
  out15.map ([[2], [1, 3], [0], [4], [6], [5, 7]] :: ·) ++
  out16.map ([[2], [1, 3], [0, 4, 6], [5, 7]] :: ·) ++ [])

theorem checked17 : fastSearch 4 12 [2, 1, 3, 0, 4, 6, 5, 7] = out17 := by
  rewrite [fastSearch_step, next17]
  have terminal : [2, 1, 3, 0, 4, 6, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1], [3], [0, 4, 6], [5], [7]] = [2, 1, 3, 6, 4, 0, 5, 7] := rfl
  have step1 : afterEvent [[2], [1, 3], [0], [4], [6], [5, 7]] = [2, 3, 1, 0, 4, 6, 7, 5] := rfl
  have step2 : afterEvent [[2], [1, 3], [0, 4, 6], [5, 7]] = [2, 3, 1, 6, 4, 0, 7, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked14, checked15, checked16, out17, List.append_assoc]

def out22 : List Schedule := [] ++ (out19.map ([[2], [1], [3], [0, 4, 5], [7], [6]] :: ·) ++
  out20.map ([[2], [1, 3], [0], [4], [5, 7], [6]] :: ·) ++
  out21.map ([[2], [1, 3], [0, 4, 5, 7], [6]] :: ·) ++ [])

theorem checked22 : fastSearch 4 12 [2, 1, 3, 0, 4, 5, 7, 6] = out22 := by
  rewrite [fastSearch_step, next22]
  have terminal : [2, 1, 3, 0, 4, 5, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1], [3], [0, 4, 5], [7], [6]] = [2, 1, 3, 5, 4, 0, 7, 6] := rfl
  have step1 : afterEvent [[2], [1, 3], [0], [4], [5, 7], [6]] = [2, 3, 1, 0, 4, 7, 5, 6] := rfl
  have step2 : afterEvent [[2], [1, 3], [0, 4, 5, 7], [6]] = [2, 3, 1, 7, 5, 4, 0, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked19, checked20, checked21, out22, List.append_assoc]

def out30 : List Schedule := [] ++ (out6.map ([[2], [1], [0], [3, 4, 5], [6], [7]] :: ·) ++
  out17.map ([[2], [1], [0, 3], [4], [5, 6], [7]] :: ·) ++
  out18.map ([[2], [1], [0, 3, 4, 5, 6], [7]] :: ·) ++
  out22.map ([[2], [1], [0, 3], [4], [5], [6, 7]] :: ·) ++
  out23.map ([[2], [1], [0, 3, 4, 5], [6, 7]] :: ·) ++
  out24.map ([[2], [1], [0], [3], [4], [5, 6, 7]] :: ·) ++
  out25.map ([[2], [1], [0], [3, 4], [5, 6, 7]] :: ·) ++
  out26.map ([[2], [1], [0, 3, 4], [5, 6, 7]] :: ·) ++
  out27.map ([[2], [1], [0, 3], [4, 5, 6, 7]] :: ·) ++
  out28.map ([[2], [1], [0], [3, 4, 5, 6, 7]] :: ·) ++
  out29.map ([[2], [1], [0, 3, 4, 5, 6, 7]] :: ·) ++ [])

theorem checked30 : fastSearch 4 13 [2, 1, 0, 3, 4, 5, 6, 7] = out30 := by
  rewrite [fastSearch_step, next30]
  have terminal : [2, 1, 0, 3, 4, 5, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1], [0], [3, 4, 5], [6], [7]] = [2, 1, 0, 5, 4, 3, 6, 7] := rfl
  have step1 : afterEvent [[2], [1], [0, 3], [4], [5, 6], [7]] = [2, 1, 3, 0, 4, 6, 5, 7] := rfl
  have step2 : afterEvent [[2], [1], [0, 3, 4, 5, 6], [7]] = [2, 1, 6, 5, 4, 3, 0, 7] := rfl
  have step3 : afterEvent [[2], [1], [0, 3], [4], [5], [6, 7]] = [2, 1, 3, 0, 4, 5, 7, 6] := rfl
  have step4 : afterEvent [[2], [1], [0, 3, 4, 5], [6, 7]] = [2, 1, 5, 4, 3, 0, 7, 6] := rfl
  have step5 : afterEvent [[2], [1], [0], [3], [4], [5, 6, 7]] = [2, 1, 0, 3, 4, 7, 6, 5] := rfl
  have step6 : afterEvent [[2], [1], [0], [3, 4], [5, 6, 7]] = [2, 1, 0, 4, 3, 7, 6, 5] := rfl
  have step7 : afterEvent [[2], [1], [0, 3, 4], [5, 6, 7]] = [2, 1, 4, 3, 0, 7, 6, 5] := rfl
  have step8 : afterEvent [[2], [1], [0, 3], [4, 5, 6, 7]] = [2, 1, 3, 0, 7, 6, 5, 4] := rfl
  have step9 : afterEvent [[2], [1], [0], [3, 4, 5, 6, 7]] = [2, 1, 0, 7, 6, 5, 4, 3] := rfl
  have step10 : afterEvent [[2], [1], [0, 3, 4, 5, 6, 7]] = [2, 1, 7, 6, 5, 4, 3, 0] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10]
  simp only [checked6, checked17, checked18, checked22, checked23, checked24, checked25, checked26, checked27, checked28, checked29, out30, List.append_assoc]

def out35 : List Schedule := [] ++ (out32.map ([[3], [1], [5], [0, 4, 6], [2], [7]] :: ·) ++
  out33.map ([[3], [1, 5], [0], [4], [6], [2, 7]] :: ·) ++
  out34.map ([[3], [1, 5], [0, 4, 6], [2, 7]] :: ·) ++ [])

theorem checked35 : fastSearch 4 10 [3, 1, 5, 0, 4, 6, 2, 7] = out35 := by
  rewrite [fastSearch_step, next35]
  have terminal : [3, 1, 5, 0, 4, 6, 2, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[3], [1], [5], [0, 4, 6], [2], [7]] = [3, 1, 5, 6, 4, 0, 2, 7] := rfl
  have step1 : afterEvent [[3], [1, 5], [0], [4], [6], [2, 7]] = [3, 5, 1, 0, 4, 6, 7, 2] := rfl
  have step2 : afterEvent [[3], [1, 5], [0, 4, 6], [2, 7]] = [3, 5, 1, 6, 4, 0, 7, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked32, checked33, checked34, out35, List.append_assoc]

def out48 : List Schedule := [] ++ (out37.map ([[1, 3, 5], [0], [4], [6], [7], [2]] :: ·) ++
  out38.map ([[1, 3, 5], [0, 4], [6], [7], [2]] :: ·) ++
  out39.map ([[1, 3, 5], [0], [4, 6], [7], [2]] :: ·) ++
  out40.map ([[1], [3], [5], [0, 4, 6], [7], [2]] :: ·) ++
  out41.map ([[1, 3, 5], [0, 4, 6], [7], [2]] :: ·) ++
  out42.map ([[1, 3], [5], [0], [4], [6, 7], [2]] :: ·) ++
  out43.map ([[1], [3, 5], [0], [4], [6, 7], [2]] :: ·) ++
  out44.map ([[1, 3, 5], [0], [4, 6, 7], [2]] :: ·) ++
  out45.map ([[1, 3], [5], [0, 4, 6, 7], [2]] :: ·) ++
  out46.map ([[1], [3, 5], [0, 4, 6, 7], [2]] :: ·) ++
  out47.map ([[1, 3, 5], [0, 4, 6, 7], [2]] :: ·) ++ [])

theorem checked48 : fastSearch 4 10 [1, 3, 5, 0, 4, 6, 7, 2] = out48 := by
  rewrite [fastSearch_step, next48]
  have terminal : [1, 3, 5, 0, 4, 6, 7, 2] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 3, 5], [0], [4], [6], [7], [2]] = [5, 3, 1, 0, 4, 6, 7, 2] := rfl
  have step1 : afterEvent [[1, 3, 5], [0, 4], [6], [7], [2]] = [5, 3, 1, 4, 0, 6, 7, 2] := rfl
  have step2 : afterEvent [[1, 3, 5], [0], [4, 6], [7], [2]] = [5, 3, 1, 0, 6, 4, 7, 2] := rfl
  have step3 : afterEvent [[1], [3], [5], [0, 4, 6], [7], [2]] = [1, 3, 5, 6, 4, 0, 7, 2] := rfl
  have step4 : afterEvent [[1, 3, 5], [0, 4, 6], [7], [2]] = [5, 3, 1, 6, 4, 0, 7, 2] := rfl
  have step5 : afterEvent [[1, 3], [5], [0], [4], [6, 7], [2]] = [3, 1, 5, 0, 4, 7, 6, 2] := rfl
  have step6 : afterEvent [[1], [3, 5], [0], [4], [6, 7], [2]] = [1, 5, 3, 0, 4, 7, 6, 2] := rfl
  have step7 : afterEvent [[1, 3, 5], [0], [4, 6, 7], [2]] = [5, 3, 1, 0, 7, 6, 4, 2] := rfl
  have step8 : afterEvent [[1, 3], [5], [0, 4, 6, 7], [2]] = [3, 1, 5, 7, 6, 4, 0, 2] := rfl
  have step9 : afterEvent [[1], [3, 5], [0, 4, 6, 7], [2]] = [1, 5, 3, 7, 6, 4, 0, 2] := rfl
  have step10 : afterEvent [[1, 3, 5], [0, 4, 6, 7], [2]] = [5, 3, 1, 7, 6, 4, 0, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10]
  simp only [checked37, checked38, checked39, checked40, checked41, checked42, checked43, checked44, checked45, checked46, checked47, out48, List.append_assoc]

def out50 : List Schedule := [] ++ (out35.map ([[1, 3], [0, 5], [4], [6], [2], [7]] :: ·) ++
  out36.map ([[1, 3], [0], [5], [4], [6], [2, 7]] :: ·) ++
  out48.map ([[1], [3], [0, 5], [4], [6], [2, 7]] :: ·) ++
  out49.map ([[1, 3], [0, 5], [4, 6], [2, 7]] :: ·) ++ [])

theorem checked50 : fastSearch 4 11 [1, 3, 0, 5, 4, 6, 2, 7] = out50 := by
  rewrite [fastSearch_step, next50]
  have terminal : [1, 3, 0, 5, 4, 6, 2, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 3], [0, 5], [4], [6], [2], [7]] = [3, 1, 5, 0, 4, 6, 2, 7] := rfl
  have step1 : afterEvent [[1, 3], [0], [5], [4], [6], [2, 7]] = [3, 1, 0, 5, 4, 6, 7, 2] := rfl
  have step2 : afterEvent [[1], [3], [0, 5], [4], [6], [2, 7]] = [1, 3, 5, 0, 4, 6, 7, 2] := rfl
  have step3 : afterEvent [[1, 3], [0, 5], [4, 6], [2, 7]] = [3, 1, 5, 0, 6, 4, 7, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked35, checked36, checked48, checked49, out50, List.append_assoc]

def out54 : List Schedule := [] ++ (out51.map ([[1], [0], [5], [3, 4, 6], [2], [7]] :: ·) ++
  out52.map ([[1], [0, 5], [3], [4], [6], [2, 7]] :: ·) ++
  out53.map ([[1], [0, 5], [3, 4, 6], [2, 7]] :: ·) ++ [])

theorem checked54 : fastSearch 4 11 [1, 0, 5, 3, 4, 6, 2, 7] = out54 := by
  rewrite [fastSearch_step, next54]
  have terminal : [1, 0, 5, 3, 4, 6, 2, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0], [5], [3, 4, 6], [2], [7]] = [1, 0, 5, 6, 4, 3, 2, 7] := rfl
  have step1 : afterEvent [[1], [0, 5], [3], [4], [6], [2, 7]] = [1, 5, 0, 3, 4, 6, 7, 2] := rfl
  have step2 : afterEvent [[1], [0, 5], [3, 4, 6], [2, 7]] = [1, 5, 0, 6, 4, 3, 7, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked51, checked52, checked53, out54, List.append_assoc]

def out74 : List Schedule := [] ++ (out60.map ([[1, 3, 5], [7], [4], [0], [2], [6]] :: ·) ++
  out61.map ([[1, 3], [5, 7], [4], [0], [2], [6]] :: ·) ++
  out62.map ([[1], [3, 5, 7], [4], [0], [2], [6]] :: ·) ++
  out63.map ([[1, 3], [5], [7], [4], [0, 2], [6]] :: ·) ++
  out64.map ([[1], [3, 5], [7], [4], [0, 2], [6]] :: ·) ++
  out65.map ([[1], [3], [5, 7], [4], [0, 2], [6]] :: ·) ++
  out66.map ([[1, 3], [5], [7], [4], [0], [2, 6]] :: ·) ++
  out67.map ([[1], [3, 5], [7], [4], [0], [2, 6]] :: ·) ++
  out68.map ([[1], [3], [5, 7], [4], [0], [2, 6]] :: ·) ++
  out69.map ([[1], [3], [5], [7], [4], [0, 2, 6]] :: ·) ++
  out70.map ([[1, 3, 5], [7], [4], [0, 2, 6]] :: ·) ++
  out71.map ([[1, 3], [5, 7], [4], [0, 2, 6]] :: ·) ++
  out72.map ([[1], [3, 5, 7], [4], [0, 2, 6]] :: ·) ++
  out73.map ([[1, 3, 5, 7], [4], [0, 2, 6]] :: ·) ++ [])

theorem checked74 : fastSearch 4 9 [1, 3, 5, 7, 4, 0, 2, 6] = out74 := by
  rewrite [fastSearch_step, next74]
  have terminal : [1, 3, 5, 7, 4, 0, 2, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 3, 5], [7], [4], [0], [2], [6]] = [5, 3, 1, 7, 4, 0, 2, 6] := rfl
  have step1 : afterEvent [[1, 3], [5, 7], [4], [0], [2], [6]] = [3, 1, 7, 5, 4, 0, 2, 6] := rfl
  have step2 : afterEvent [[1], [3, 5, 7], [4], [0], [2], [6]] = [1, 7, 5, 3, 4, 0, 2, 6] := rfl
  have step3 : afterEvent [[1, 3], [5], [7], [4], [0, 2], [6]] = [3, 1, 5, 7, 4, 2, 0, 6] := rfl
  have step4 : afterEvent [[1], [3, 5], [7], [4], [0, 2], [6]] = [1, 5, 3, 7, 4, 2, 0, 6] := rfl
  have step5 : afterEvent [[1], [3], [5, 7], [4], [0, 2], [6]] = [1, 3, 7, 5, 4, 2, 0, 6] := rfl
  have step6 : afterEvent [[1, 3], [5], [7], [4], [0], [2, 6]] = [3, 1, 5, 7, 4, 0, 6, 2] := rfl
  have step7 : afterEvent [[1], [3, 5], [7], [4], [0], [2, 6]] = [1, 5, 3, 7, 4, 0, 6, 2] := rfl
  have step8 : afterEvent [[1], [3], [5, 7], [4], [0], [2, 6]] = [1, 3, 7, 5, 4, 0, 6, 2] := rfl
  have step9 : afterEvent [[1], [3], [5], [7], [4], [0, 2, 6]] = [1, 3, 5, 7, 4, 6, 2, 0] := rfl
  have step10 : afterEvent [[1, 3, 5], [7], [4], [0, 2, 6]] = [5, 3, 1, 7, 4, 6, 2, 0] := rfl
  have step11 : afterEvent [[1, 3], [5, 7], [4], [0, 2, 6]] = [3, 1, 7, 5, 4, 6, 2, 0] := rfl
  have step12 : afterEvent [[1], [3, 5, 7], [4], [0, 2, 6]] = [1, 7, 5, 3, 4, 6, 2, 0] := rfl
  have step13 : afterEvent [[1, 3, 5, 7], [4], [0, 2, 6]] = [7, 5, 3, 1, 4, 6, 2, 0] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10, step11, step12, step13]
  simp only [checked60, checked61, checked62, checked63, checked64, checked65, checked66, checked67, checked68, checked69, checked70, checked71, checked72, checked73, out74, List.append_assoc]

def out79 : List Schedule := [] ++ (out57.map ([[1, 3, 5], [0], [4], [7], [2], [6]] :: ·) ++
  out58.map ([[1, 3, 5], [0, 4], [7], [2], [6]] :: ·) ++
  out59.map ([[1, 3, 5], [0], [4, 7], [2], [6]] :: ·) ++
  out74.map ([[1], [3], [5], [0, 4, 7], [2], [6]] :: ·) ++
  out75.map ([[1, 3, 5], [0, 4, 7], [2], [6]] :: ·) ++
  out42.map ([[1, 3], [5], [0], [4], [7], [2, 6]] :: ·) ++
  out43.map ([[1], [3, 5], [0], [4], [7], [2, 6]] :: ·) ++
  out76.map ([[1, 3], [5], [0, 4, 7], [2, 6]] :: ·) ++
  out77.map ([[1], [3, 5], [0, 4, 7], [2, 6]] :: ·) ++
  out78.map ([[1, 3, 5], [0, 4, 7], [2, 6]] :: ·) ++ [])

theorem checked79 : fastSearch 4 10 [1, 3, 5, 0, 4, 7, 2, 6] = out79 := by
  rewrite [fastSearch_step, next79]
  have terminal : [1, 3, 5, 0, 4, 7, 2, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 3, 5], [0], [4], [7], [2], [6]] = [5, 3, 1, 0, 4, 7, 2, 6] := rfl
  have step1 : afterEvent [[1, 3, 5], [0, 4], [7], [2], [6]] = [5, 3, 1, 4, 0, 7, 2, 6] := rfl
  have step2 : afterEvent [[1, 3, 5], [0], [4, 7], [2], [6]] = [5, 3, 1, 0, 7, 4, 2, 6] := rfl
  have step3 : afterEvent [[1], [3], [5], [0, 4, 7], [2], [6]] = [1, 3, 5, 7, 4, 0, 2, 6] := rfl
  have step4 : afterEvent [[1, 3, 5], [0, 4, 7], [2], [6]] = [5, 3, 1, 7, 4, 0, 2, 6] := rfl
  have step5 : afterEvent [[1, 3], [5], [0], [4], [7], [2, 6]] = [3, 1, 5, 0, 4, 7, 6, 2] := rfl
  have step6 : afterEvent [[1], [3, 5], [0], [4], [7], [2, 6]] = [1, 5, 3, 0, 4, 7, 6, 2] := rfl
  have step7 : afterEvent [[1, 3], [5], [0, 4, 7], [2, 6]] = [3, 1, 5, 7, 4, 0, 6, 2] := rfl
  have step8 : afterEvent [[1], [3, 5], [0, 4, 7], [2, 6]] = [1, 5, 3, 7, 4, 0, 6, 2] := rfl
  have step9 : afterEvent [[1, 3, 5], [0, 4, 7], [2, 6]] = [5, 3, 1, 7, 4, 0, 6, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked57, checked58, checked59, checked74, checked75, checked42, checked43, checked76, checked77, checked78, out79, List.append_assoc]

def out80 : List Schedule := [] ++ (out55.map ([[1, 3], [0, 5], [4], [2], [7], [6]] :: ·) ++
  out56.map ([[1, 3], [0], [5], [4], [2, 7], [6]] :: ·) ++
  out79.map ([[1], [3], [0, 5], [4], [2, 7], [6]] :: ·) ++ [])

theorem checked80 : fastSearch 4 11 [1, 3, 0, 5, 4, 2, 7, 6] = out80 := by
  rewrite [fastSearch_step, next80]
  have terminal : [1, 3, 0, 5, 4, 2, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 3], [0, 5], [4], [2], [7], [6]] = [3, 1, 5, 0, 4, 2, 7, 6] := rfl
  have step1 : afterEvent [[1, 3], [0], [5], [4], [2, 7], [6]] = [3, 1, 0, 5, 4, 7, 2, 6] := rfl
  have step2 : afterEvent [[1], [3], [0, 5], [4], [2, 7], [6]] = [1, 3, 5, 0, 4, 7, 2, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked55, checked56, checked79, out80, List.append_assoc]

def out84 : List Schedule := [] ++ (out31.map ([[1], [0, 3, 5], [4], [2], [6], [7]] :: ·) ++
  out50.map ([[1], [0, 3], [5], [4], [2, 6], [7]] :: ·) ++
  out54.map ([[1], [0], [3, 5], [4], [2, 6], [7]] :: ·) ++
  out80.map ([[1], [0, 3], [5], [4], [2], [6, 7]] :: ·) ++
  out81.map ([[1], [0], [3, 5], [4], [2], [6, 7]] :: ·) ++
  out82.map ([[1], [0], [3], [5], [4], [2, 6, 7]] :: ·) ++
  out83.map ([[1], [0, 3, 5], [4], [2, 6, 7]] :: ·) ++ [])

theorem checked84 : fastSearch 4 12 [1, 0, 3, 5, 4, 2, 6, 7] = out84 := by
  rewrite [fastSearch_step, next84]
  have terminal : [1, 0, 3, 5, 4, 2, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 3, 5], [4], [2], [6], [7]] = [1, 5, 3, 0, 4, 2, 6, 7] := rfl
  have step1 : afterEvent [[1], [0, 3], [5], [4], [2, 6], [7]] = [1, 3, 0, 5, 4, 6, 2, 7] := rfl
  have step2 : afterEvent [[1], [0], [3, 5], [4], [2, 6], [7]] = [1, 0, 5, 3, 4, 6, 2, 7] := rfl
  have step3 : afterEvent [[1], [0, 3], [5], [4], [2], [6, 7]] = [1, 3, 0, 5, 4, 2, 7, 6] := rfl
  have step4 : afterEvent [[1], [0], [3, 5], [4], [2], [6, 7]] = [1, 0, 5, 3, 4, 2, 7, 6] := rfl
  have step5 : afterEvent [[1], [0], [3], [5], [4], [2, 6, 7]] = [1, 0, 3, 5, 4, 7, 6, 2] := rfl
  have step6 : afterEvent [[1], [0, 3, 5], [4], [2, 6, 7]] = [1, 5, 3, 0, 4, 7, 6, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked31, checked50, checked54, checked80, checked81, checked82, checked83, out84, List.append_assoc]

def out88 : List Schedule := [] ++ (out85.map ([[3], [1], [2], [0, 4, 6], [5], [7]] :: ·) ++
  out86.map ([[3], [1, 2], [0], [4], [6], [5, 7]] :: ·) ++
  out87.map ([[3], [1, 2], [0, 4, 6], [5, 7]] :: ·) ++ [])

theorem checked88 : fastSearch 4 11 [3, 1, 2, 0, 4, 6, 5, 7] = out88 := by
  rewrite [fastSearch_step, next88]
  have terminal : [3, 1, 2, 0, 4, 6, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[3], [1], [2], [0, 4, 6], [5], [7]] = [3, 1, 2, 6, 4, 0, 5, 7] := rfl
  have step1 : afterEvent [[3], [1, 2], [0], [4], [6], [5, 7]] = [3, 2, 1, 0, 4, 6, 7, 5] := rfl
  have step2 : afterEvent [[3], [1, 2], [0, 4, 6], [5, 7]] = [3, 2, 1, 6, 4, 0, 7, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked85, checked86, checked87, out88, List.append_assoc]

def out101 : List Schedule := [] ++ (out91.map ([[1, 3, 6], [0], [4], [5], [2], [7]] :: ·) ++
  out92.map ([[1, 3, 6], [0, 4], [5], [2], [7]] :: ·) ++
  out93.map ([[1, 3, 6], [0], [4, 5], [2], [7]] :: ·) ++
  out94.map ([[1], [3], [6], [0, 4, 5], [2], [7]] :: ·) ++
  out95.map ([[1, 3, 6], [0, 4, 5], [2], [7]] :: ·) ++
  out96.map ([[1, 3], [6], [0], [4], [5], [2, 7]] :: ·) ++
  out97.map ([[1], [3, 6], [0], [4], [5], [2, 7]] :: ·) ++
  out98.map ([[1, 3], [6], [0, 4, 5], [2, 7]] :: ·) ++
  out99.map ([[1], [3, 6], [0, 4, 5], [2, 7]] :: ·) ++
  out100.map ([[1, 3, 6], [0, 4, 5], [2, 7]] :: ·) ++ [])

theorem checked101 : fastSearch 4 10 [1, 3, 6, 0, 4, 5, 2, 7] = out101 := by
  rewrite [fastSearch_step, next101]
  have terminal : [1, 3, 6, 0, 4, 5, 2, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 3, 6], [0], [4], [5], [2], [7]] = [6, 3, 1, 0, 4, 5, 2, 7] := rfl
  have step1 : afterEvent [[1, 3, 6], [0, 4], [5], [2], [7]] = [6, 3, 1, 4, 0, 5, 2, 7] := rfl
  have step2 : afterEvent [[1, 3, 6], [0], [4, 5], [2], [7]] = [6, 3, 1, 0, 5, 4, 2, 7] := rfl
  have step3 : afterEvent [[1], [3], [6], [0, 4, 5], [2], [7]] = [1, 3, 6, 5, 4, 0, 2, 7] := rfl
  have step4 : afterEvent [[1, 3, 6], [0, 4, 5], [2], [7]] = [6, 3, 1, 5, 4, 0, 2, 7] := rfl
  have step5 : afterEvent [[1, 3], [6], [0], [4], [5], [2, 7]] = [3, 1, 6, 0, 4, 5, 7, 2] := rfl
  have step6 : afterEvent [[1], [3, 6], [0], [4], [5], [2, 7]] = [1, 6, 3, 0, 4, 5, 7, 2] := rfl
  have step7 : afterEvent [[1, 3], [6], [0, 4, 5], [2, 7]] = [3, 1, 6, 5, 4, 0, 7, 2] := rfl
  have step8 : afterEvent [[1], [3, 6], [0, 4, 5], [2, 7]] = [1, 6, 3, 5, 4, 0, 7, 2] := rfl
  have step9 : afterEvent [[1, 3, 6], [0, 4, 5], [2, 7]] = [6, 3, 1, 5, 4, 0, 7, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked91, checked92, checked93, checked94, checked95, checked96, checked97, checked98, checked99, checked100, out101, List.append_assoc]

def out107 : List Schedule := [] ++ (out103.map ([[1, 3, 6], [0], [4], [2], [7], [5]] :: ·) ++
  out104.map ([[1, 3, 6], [0, 4], [2], [7], [5]] :: ·) ++
  out105.map ([[1, 3], [6], [0], [4], [2, 7], [5]] :: ·) ++
  out106.map ([[1], [3, 6], [0], [4], [2, 7], [5]] :: ·) ++ [])

theorem checked107 : fastSearch 4 10 [1, 3, 6, 0, 4, 2, 7, 5] = out107 := by
  rewrite [fastSearch_step, next107]
  have terminal : [1, 3, 6, 0, 4, 2, 7, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 3, 6], [0], [4], [2], [7], [5]] = [6, 3, 1, 0, 4, 2, 7, 5] := rfl
  have step1 : afterEvent [[1, 3, 6], [0, 4], [2], [7], [5]] = [6, 3, 1, 4, 0, 2, 7, 5] := rfl
  have step2 : afterEvent [[1, 3], [6], [0], [4], [2, 7], [5]] = [3, 1, 6, 0, 4, 7, 2, 5] := rfl
  have step3 : afterEvent [[1], [3, 6], [0], [4], [2, 7], [5]] = [1, 6, 3, 0, 4, 7, 2, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked103, checked104, checked105, checked106, out107, List.append_assoc]

def out110 : List Schedule := [] ++ (out89.map ([[1, 3], [0, 6], [4], [2], [5], [7]] :: ·) ++
  out90.map ([[1, 3], [0], [6], [4], [2, 5], [7]] :: ·) ++
  out101.map ([[1], [3], [0, 6], [4], [2, 5], [7]] :: ·) ++
  out102.map ([[1, 3], [0], [6], [4], [2], [5, 7]] :: ·) ++
  out107.map ([[1], [3], [0, 6], [4], [2], [5, 7]] :: ·) ++
  out108.map ([[1], [3], [0], [6], [4], [2, 5, 7]] :: ·) ++
  out109.map ([[1, 3], [0, 6], [4], [2, 5, 7]] :: ·) ++ [])

theorem checked110 : fastSearch 4 11 [1, 3, 0, 6, 4, 2, 5, 7] = out110 := by
  rewrite [fastSearch_step, next110]
  have terminal : [1, 3, 0, 6, 4, 2, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 3], [0, 6], [4], [2], [5], [7]] = [3, 1, 6, 0, 4, 2, 5, 7] := rfl
  have step1 : afterEvent [[1, 3], [0], [6], [4], [2, 5], [7]] = [3, 1, 0, 6, 4, 5, 2, 7] := rfl
  have step2 : afterEvent [[1], [3], [0, 6], [4], [2, 5], [7]] = [1, 3, 6, 0, 4, 5, 2, 7] := rfl
  have step3 : afterEvent [[1, 3], [0], [6], [4], [2], [5, 7]] = [3, 1, 0, 6, 4, 2, 7, 5] := rfl
  have step4 : afterEvent [[1], [3], [0, 6], [4], [2], [5, 7]] = [1, 3, 6, 0, 4, 2, 7, 5] := rfl
  have step5 : afterEvent [[1], [3], [0], [6], [4], [2, 5, 7]] = [1, 3, 0, 6, 4, 7, 5, 2] := rfl
  have step6 : afterEvent [[1, 3], [0, 6], [4], [2, 5, 7]] = [3, 1, 6, 0, 4, 7, 5, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked89, checked90, checked101, checked102, checked107, checked108, checked109, out110, List.append_assoc]

def out116 : List Schedule := [] ++ (out113.map ([[1], [3], [2], [0, 4, 6], [7], [5]] :: ·) ++
  out114.map ([[1, 3], [2], [0], [4], [6, 7], [5]] :: ·) ++
  out115.map ([[1, 3], [2], [0, 4, 6, 7], [5]] :: ·) ++ [])

theorem checked116 : fastSearch 4 11 [1, 3, 2, 0, 4, 6, 7, 5] = out116 := by
  rewrite [fastSearch_step, next116]
  have terminal : [1, 3, 2, 0, 4, 6, 7, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [3], [2], [0, 4, 6], [7], [5]] = [1, 3, 2, 6, 4, 0, 7, 5] := rfl
  have step1 : afterEvent [[1, 3], [2], [0], [4], [6, 7], [5]] = [3, 1, 2, 0, 4, 7, 6, 5] := rfl
  have step2 : afterEvent [[1, 3], [2], [0, 4, 6, 7], [5]] = [3, 1, 2, 7, 6, 4, 0, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked113, checked114, checked115, out116, List.append_assoc]

def out122 : List Schedule := [] ++ (out88.map ([[1, 3], [0, 2], [4], [6], [5], [7]] :: ·) ++
  out110.map ([[1], [3], [0], [2, 4, 6], [5], [7]] :: ·) ++
  out111.map ([[1, 3], [0, 2, 4, 6], [5], [7]] :: ·) ++
  out112.map ([[1, 3], [0], [2], [4], [6], [5, 7]] :: ·) ++
  out116.map ([[1], [3], [0, 2], [4], [6], [5, 7]] :: ·) ++
  out117.map ([[1, 3], [0, 2, 4], [6], [5, 7]] :: ·) ++
  out118.map ([[1, 3], [0, 2], [4, 6], [5, 7]] :: ·) ++
  out119.map ([[1, 3], [0], [2, 4, 6], [5, 7]] :: ·) ++
  out120.map ([[1], [3], [0, 2, 4, 6], [5, 7]] :: ·) ++
  out121.map ([[1, 3], [0, 2, 4, 6], [5, 7]] :: ·) ++ [])

theorem checked122 : fastSearch 4 12 [1, 3, 0, 2, 4, 6, 5, 7] = out122 := by
  rewrite [fastSearch_step, next122]
  have terminal : [1, 3, 0, 2, 4, 6, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 3], [0, 2], [4], [6], [5], [7]] = [3, 1, 2, 0, 4, 6, 5, 7] := rfl
  have step1 : afterEvent [[1], [3], [0], [2, 4, 6], [5], [7]] = [1, 3, 0, 6, 4, 2, 5, 7] := rfl
  have step2 : afterEvent [[1, 3], [0, 2, 4, 6], [5], [7]] = [3, 1, 6, 4, 2, 0, 5, 7] := rfl
  have step3 : afterEvent [[1, 3], [0], [2], [4], [6], [5, 7]] = [3, 1, 0, 2, 4, 6, 7, 5] := rfl
  have step4 : afterEvent [[1], [3], [0, 2], [4], [6], [5, 7]] = [1, 3, 2, 0, 4, 6, 7, 5] := rfl
  have step5 : afterEvent [[1, 3], [0, 2, 4], [6], [5, 7]] = [3, 1, 4, 2, 0, 6, 7, 5] := rfl
  have step6 : afterEvent [[1, 3], [0, 2], [4, 6], [5, 7]] = [3, 1, 2, 0, 6, 4, 7, 5] := rfl
  have step7 : afterEvent [[1, 3], [0], [2, 4, 6], [5, 7]] = [3, 1, 0, 6, 4, 2, 7, 5] := rfl
  have step8 : afterEvent [[1], [3], [0, 2, 4, 6], [5, 7]] = [1, 3, 6, 4, 2, 0, 7, 5] := rfl
  have step9 : afterEvent [[1, 3], [0, 2, 4, 6], [5, 7]] = [3, 1, 6, 4, 2, 0, 7, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked88, checked110, checked111, checked112, checked116, checked117, checked118, checked119, checked120, checked121, out122, List.append_assoc]

def out134 : List Schedule := [] ++ (out127.map ([[1, 3], [2, 7], [4], [0], [5], [6]] :: ·) ++
  out128.map ([[1, 3], [2], [7], [4], [0, 5], [6]] :: ·) ++
  out129.map ([[1], [3], [2, 7], [4], [0, 5], [6]] :: ·) ++
  out130.map ([[1, 3], [2], [7], [4], [0], [5, 6]] :: ·) ++
  out131.map ([[1], [3], [2, 7], [4], [0], [5, 6]] :: ·) ++
  out132.map ([[1], [3], [2], [7], [4], [0, 5, 6]] :: ·) ++
  out133.map ([[1, 3], [2, 7], [4], [0, 5, 6]] :: ·) ++ [])

theorem checked134 : fastSearch 4 10 [1, 3, 2, 7, 4, 0, 5, 6] = out134 := by
  rewrite [fastSearch_step, next134]
  have terminal : [1, 3, 2, 7, 4, 0, 5, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 3], [2, 7], [4], [0], [5], [6]] = [3, 1, 7, 2, 4, 0, 5, 6] := rfl
  have step1 : afterEvent [[1, 3], [2], [7], [4], [0, 5], [6]] = [3, 1, 2, 7, 4, 5, 0, 6] := rfl
  have step2 : afterEvent [[1], [3], [2, 7], [4], [0, 5], [6]] = [1, 3, 7, 2, 4, 5, 0, 6] := rfl
  have step3 : afterEvent [[1, 3], [2], [7], [4], [0], [5, 6]] = [3, 1, 2, 7, 4, 0, 6, 5] := rfl
  have step4 : afterEvent [[1], [3], [2, 7], [4], [0], [5, 6]] = [1, 3, 7, 2, 4, 0, 6, 5] := rfl
  have step5 : afterEvent [[1], [3], [2], [7], [4], [0, 5, 6]] = [1, 3, 2, 7, 4, 6, 5, 0] := rfl
  have step6 : afterEvent [[1, 3], [2, 7], [4], [0, 5, 6]] = [3, 1, 7, 2, 4, 6, 5, 0] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked127, checked128, checked129, checked130, checked131, checked132, checked133, out134, List.append_assoc]

def out136 : List Schedule := [] ++ (out134.map ([[1], [3], [2], [0, 4, 7], [5], [6]] :: ·) ++
  out114.map ([[1, 3], [2], [0], [4], [7], [5, 6]] :: ·) ++
  out135.map ([[1, 3], [2], [0, 4, 7], [5, 6]] :: ·) ++ [])

theorem checked136 : fastSearch 4 11 [1, 3, 2, 0, 4, 7, 5, 6] = out136 := by
  rewrite [fastSearch_step, next136]
  have terminal : [1, 3, 2, 0, 4, 7, 5, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [3], [2], [0, 4, 7], [5], [6]] = [1, 3, 2, 7, 4, 0, 5, 6] := rfl
  have step1 : afterEvent [[1, 3], [2], [0], [4], [7], [5, 6]] = [3, 1, 2, 0, 4, 7, 6, 5] := rfl
  have step2 : afterEvent [[1, 3], [2], [0, 4, 7], [5, 6]] = [3, 1, 2, 7, 4, 0, 6, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked134, checked114, checked135, out136, List.append_assoc]

def out142 : List Schedule := [] ++ (out124.map ([[1, 3], [0, 2], [4], [5], [7], [6]] :: ·) ++
  out80.map ([[1], [3], [0], [2, 4, 5], [7], [6]] :: ·) ++
  out125.map ([[1, 3], [0, 2, 4, 5], [7], [6]] :: ·) ++
  out126.map ([[1, 3], [0], [2], [4], [5, 7], [6]] :: ·) ++
  out136.map ([[1], [3], [0, 2], [4], [5, 7], [6]] :: ·) ++
  out137.map ([[1, 3], [0, 2, 4], [5, 7], [6]] :: ·) ++
  out138.map ([[1, 3], [0, 2], [4, 5, 7], [6]] :: ·) ++
  out139.map ([[1, 3], [0], [2, 4, 5, 7], [6]] :: ·) ++
  out140.map ([[1], [3], [0, 2, 4, 5, 7], [6]] :: ·) ++
  out141.map ([[1, 3], [0, 2, 4, 5, 7], [6]] :: ·) ++ [])

theorem checked142 : fastSearch 4 12 [1, 3, 0, 2, 4, 5, 7, 6] = out142 := by
  rewrite [fastSearch_step, next142]
  have terminal : [1, 3, 0, 2, 4, 5, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 3], [0, 2], [4], [5], [7], [6]] = [3, 1, 2, 0, 4, 5, 7, 6] := rfl
  have step1 : afterEvent [[1], [3], [0], [2, 4, 5], [7], [6]] = [1, 3, 0, 5, 4, 2, 7, 6] := rfl
  have step2 : afterEvent [[1, 3], [0, 2, 4, 5], [7], [6]] = [3, 1, 5, 4, 2, 0, 7, 6] := rfl
  have step3 : afterEvent [[1, 3], [0], [2], [4], [5, 7], [6]] = [3, 1, 0, 2, 4, 7, 5, 6] := rfl
  have step4 : afterEvent [[1], [3], [0, 2], [4], [5, 7], [6]] = [1, 3, 2, 0, 4, 7, 5, 6] := rfl
  have step5 : afterEvent [[1, 3], [0, 2, 4], [5, 7], [6]] = [3, 1, 4, 2, 0, 7, 5, 6] := rfl
  have step6 : afterEvent [[1, 3], [0, 2], [4, 5, 7], [6]] = [3, 1, 2, 0, 7, 5, 4, 6] := rfl
  have step7 : afterEvent [[1, 3], [0], [2, 4, 5, 7], [6]] = [3, 1, 0, 7, 5, 4, 2, 6] := rfl
  have step8 : afterEvent [[1], [3], [0, 2, 4, 5, 7], [6]] = [1, 3, 7, 5, 4, 2, 0, 6] := rfl
  have step9 : afterEvent [[1, 3], [0, 2, 4, 5, 7], [6]] = [3, 1, 7, 5, 4, 2, 0, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked124, checked80, checked125, checked126, checked136, checked137, checked138, checked139, checked140, checked141, out142, List.append_assoc]

def out159 : List Schedule := [] ++ (out75.map ([[1, 3, 5], [7], [4], [0], [2], [6]] :: ·) ++
  out148.map ([[1, 3], [5, 7], [4], [0], [2], [6]] :: ·) ++
  out149.map ([[1], [3, 5, 7], [4], [0], [2], [6]] :: ·) ++
  out150.map ([[1, 3], [5], [7], [4], [0, 2], [6]] :: ·) ++
  out151.map ([[1], [3, 5], [7], [4], [0, 2], [6]] :: ·) ++
  out152.map ([[1], [3], [5, 7], [4], [0, 2], [6]] :: ·) ++
  out76.map ([[1, 3], [5], [7], [4], [0], [2, 6]] :: ·) ++
  out77.map ([[1], [3, 5], [7], [4], [0], [2, 6]] :: ·) ++
  out153.map ([[1], [3], [5, 7], [4], [0], [2, 6]] :: ·) ++
  out154.map ([[1], [3], [5], [7], [4], [0, 2, 6]] :: ·) ++
  out155.map ([[1, 3, 5], [7], [4], [0, 2, 6]] :: ·) ++
  out156.map ([[1, 3], [5, 7], [4], [0, 2, 6]] :: ·) ++
  out157.map ([[1], [3, 5, 7], [4], [0, 2, 6]] :: ·) ++
  out158.map ([[1, 3, 5, 7], [4], [0, 2, 6]] :: ·) ++ [])

theorem checked159 : fastSearch 4 10 [1, 3, 5, 7, 4, 0, 2, 6] = out159 := by
  rewrite [fastSearch_step, next159]
  have terminal : [1, 3, 5, 7, 4, 0, 2, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 3, 5], [7], [4], [0], [2], [6]] = [5, 3, 1, 7, 4, 0, 2, 6] := rfl
  have step1 : afterEvent [[1, 3], [5, 7], [4], [0], [2], [6]] = [3, 1, 7, 5, 4, 0, 2, 6] := rfl
  have step2 : afterEvent [[1], [3, 5, 7], [4], [0], [2], [6]] = [1, 7, 5, 3, 4, 0, 2, 6] := rfl
  have step3 : afterEvent [[1, 3], [5], [7], [4], [0, 2], [6]] = [3, 1, 5, 7, 4, 2, 0, 6] := rfl
  have step4 : afterEvent [[1], [3, 5], [7], [4], [0, 2], [6]] = [1, 5, 3, 7, 4, 2, 0, 6] := rfl
  have step5 : afterEvent [[1], [3], [5, 7], [4], [0, 2], [6]] = [1, 3, 7, 5, 4, 2, 0, 6] := rfl
  have step6 : afterEvent [[1, 3], [5], [7], [4], [0], [2, 6]] = [3, 1, 5, 7, 4, 0, 6, 2] := rfl
  have step7 : afterEvent [[1], [3, 5], [7], [4], [0], [2, 6]] = [1, 5, 3, 7, 4, 0, 6, 2] := rfl
  have step8 : afterEvent [[1], [3], [5, 7], [4], [0], [2, 6]] = [1, 3, 7, 5, 4, 0, 6, 2] := rfl
  have step9 : afterEvent [[1], [3], [5], [7], [4], [0, 2, 6]] = [1, 3, 5, 7, 4, 6, 2, 0] := rfl
  have step10 : afterEvent [[1, 3, 5], [7], [4], [0, 2, 6]] = [5, 3, 1, 7, 4, 6, 2, 0] := rfl
  have step11 : afterEvent [[1, 3], [5, 7], [4], [0, 2, 6]] = [3, 1, 7, 5, 4, 6, 2, 0] := rfl
  have step12 : afterEvent [[1], [3, 5, 7], [4], [0, 2, 6]] = [1, 7, 5, 3, 4, 6, 2, 0] := rfl
  have step13 : afterEvent [[1, 3, 5, 7], [4], [0, 2, 6]] = [7, 5, 3, 1, 4, 6, 2, 0] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10, step11, step12, step13]
  simp only [checked75, checked148, checked149, checked150, checked151, checked152, checked76, checked77, checked153, checked154, checked155, checked156, checked157, checked158, out159, List.append_assoc]

def out166 : List Schedule := [] ++ (out145.map ([[1, 3, 5], [0], [4], [7], [2], [6]] :: ·) ++
  out146.map ([[1, 3, 5], [0, 4], [7], [2], [6]] :: ·) ++
  out147.map ([[1, 3, 5], [0], [4, 7], [2], [6]] :: ·) ++
  out159.map ([[1], [3], [5], [0, 4, 7], [2], [6]] :: ·) ++
  out160.map ([[1, 3, 5], [0, 4, 7], [2], [6]] :: ·) ++
  out161.map ([[1, 3], [5], [0], [4], [7], [2, 6]] :: ·) ++
  out162.map ([[1], [3, 5], [0], [4], [7], [2, 6]] :: ·) ++
  out163.map ([[1, 3], [5], [0, 4, 7], [2, 6]] :: ·) ++
  out164.map ([[1], [3, 5], [0, 4, 7], [2, 6]] :: ·) ++
  out165.map ([[1, 3, 5], [0, 4, 7], [2, 6]] :: ·) ++ [])

theorem checked166 : fastSearch 4 11 [1, 3, 5, 0, 4, 7, 2, 6] = out166 := by
  rewrite [fastSearch_step, next166]
  have terminal : [1, 3, 5, 0, 4, 7, 2, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 3, 5], [0], [4], [7], [2], [6]] = [5, 3, 1, 0, 4, 7, 2, 6] := rfl
  have step1 : afterEvent [[1, 3, 5], [0, 4], [7], [2], [6]] = [5, 3, 1, 4, 0, 7, 2, 6] := rfl
  have step2 : afterEvent [[1, 3, 5], [0], [4, 7], [2], [6]] = [5, 3, 1, 0, 7, 4, 2, 6] := rfl
  have step3 : afterEvent [[1], [3], [5], [0, 4, 7], [2], [6]] = [1, 3, 5, 7, 4, 0, 2, 6] := rfl
  have step4 : afterEvent [[1, 3, 5], [0, 4, 7], [2], [6]] = [5, 3, 1, 7, 4, 0, 2, 6] := rfl
  have step5 : afterEvent [[1, 3], [5], [0], [4], [7], [2, 6]] = [3, 1, 5, 0, 4, 7, 6, 2] := rfl
  have step6 : afterEvent [[1], [3, 5], [0], [4], [7], [2, 6]] = [1, 5, 3, 0, 4, 7, 6, 2] := rfl
  have step7 : afterEvent [[1, 3], [5], [0, 4, 7], [2, 6]] = [3, 1, 5, 7, 4, 0, 6, 2] := rfl
  have step8 : afterEvent [[1], [3, 5], [0, 4, 7], [2, 6]] = [1, 5, 3, 7, 4, 0, 6, 2] := rfl
  have step9 : afterEvent [[1, 3, 5], [0, 4, 7], [2, 6]] = [5, 3, 1, 7, 4, 0, 6, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked145, checked146, checked147, checked159, checked160, checked161, checked162, checked163, checked164, checked165, out166, List.append_assoc]

def out167 : List Schedule := [] ++ (out143.map ([[1, 3], [0, 5], [4], [2], [7], [6]] :: ·) ++
  out144.map ([[1, 3], [0], [5], [4], [2, 7], [6]] :: ·) ++
  out166.map ([[1], [3], [0, 5], [4], [2, 7], [6]] :: ·) ++ [])

theorem checked167 : fastSearch 4 12 [1, 3, 0, 5, 4, 2, 7, 6] = out167 := by
  rewrite [fastSearch_step, next167]
  have terminal : [1, 3, 0, 5, 4, 2, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 3], [0, 5], [4], [2], [7], [6]] = [3, 1, 5, 0, 4, 2, 7, 6] := rfl
  have step1 : afterEvent [[1, 3], [0], [5], [4], [2, 7], [6]] = [3, 1, 0, 5, 4, 7, 2, 6] := rfl
  have step2 : afterEvent [[1], [3], [0, 5], [4], [2, 7], [6]] = [1, 3, 5, 0, 4, 7, 2, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked143, checked144, checked166, out167, List.append_assoc]

def out172 : List Schedule := [] ++ (out169.map ([[1], [3], [0, 4, 7], [2], [6], [5]] :: ·) ++
  out170.map ([[1, 3], [0], [4], [7], [2, 6], [5]] :: ·) ++
  out171.map ([[1, 3], [0, 4, 7], [2, 6], [5]] :: ·) ++ [])

theorem checked172 : fastSearch 4 11 [1, 3, 0, 4, 7, 2, 6, 5] = out172 := by
  rewrite [fastSearch_step, next172]
  have terminal : [1, 3, 0, 4, 7, 2, 6, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [3], [0, 4, 7], [2], [6], [5]] = [1, 3, 7, 4, 0, 2, 6, 5] := rfl
  have step1 : afterEvent [[1, 3], [0], [4], [7], [2, 6], [5]] = [3, 1, 0, 4, 7, 6, 2, 5] := rfl
  have step2 : afterEvent [[1, 3], [0, 4, 7], [2, 6], [5]] = [3, 1, 7, 4, 0, 6, 2, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked169, checked170, checked171, out172, List.append_assoc]

def out173 : List Schedule := [] ++ (out172.map ([[1], [0, 3], [4], [2, 7], [6], [5]] :: ·) ++ [])

theorem checked173 : fastSearch 4 12 [1, 0, 3, 4, 2, 7, 6, 5] = out173 := by
  rewrite [fastSearch_step, next173]
  have terminal : [1, 0, 3, 4, 2, 7, 6, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 3], [4], [2, 7], [6], [5]] = [1, 3, 0, 4, 7, 2, 6, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0]
  simp only [checked172, out173, List.append_assoc]

def out177 : List Schedule := [] ++ (out84.map ([[1], [0], [3], [2, 4, 5], [6], [7]] :: ·) ++
  out122.map ([[1], [0, 3], [2], [4], [5, 6], [7]] :: ·) ++
  out123.map ([[1], [0, 3], [2, 4, 5, 6], [7]] :: ·) ++
  out142.map ([[1], [0, 3], [2], [4], [5], [6, 7]] :: ·) ++
  out167.map ([[1], [0, 3], [2, 4, 5], [6, 7]] :: ·) ++
  out168.map ([[1], [0], [3], [2], [4], [5, 6, 7]] :: ·) ++
  out173.map ([[1], [0], [3], [2, 4], [5, 6, 7]] :: ·) ++
  out174.map ([[1], [0, 3], [2], [4, 5, 6, 7]] :: ·) ++
  out175.map ([[1], [0], [3], [2, 4, 5, 6, 7]] :: ·) ++
  out176.map ([[1], [0, 3], [2, 4, 5, 6, 7]] :: ·) ++ [])

theorem checked177 : fastSearch 4 13 [1, 0, 3, 2, 4, 5, 6, 7] = out177 := by
  rewrite [fastSearch_step, next177]
  have terminal : [1, 0, 3, 2, 4, 5, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0], [3], [2, 4, 5], [6], [7]] = [1, 0, 3, 5, 4, 2, 6, 7] := rfl
  have step1 : afterEvent [[1], [0, 3], [2], [4], [5, 6], [7]] = [1, 3, 0, 2, 4, 6, 5, 7] := rfl
  have step2 : afterEvent [[1], [0, 3], [2, 4, 5, 6], [7]] = [1, 3, 0, 6, 5, 4, 2, 7] := rfl
  have step3 : afterEvent [[1], [0, 3], [2], [4], [5], [6, 7]] = [1, 3, 0, 2, 4, 5, 7, 6] := rfl
  have step4 : afterEvent [[1], [0, 3], [2, 4, 5], [6, 7]] = [1, 3, 0, 5, 4, 2, 7, 6] := rfl
  have step5 : afterEvent [[1], [0], [3], [2], [4], [5, 6, 7]] = [1, 0, 3, 2, 4, 7, 6, 5] := rfl
  have step6 : afterEvent [[1], [0], [3], [2, 4], [5, 6, 7]] = [1, 0, 3, 4, 2, 7, 6, 5] := rfl
  have step7 : afterEvent [[1], [0, 3], [2], [4, 5, 6, 7]] = [1, 3, 0, 2, 7, 6, 5, 4] := rfl
  have step8 : afterEvent [[1], [0], [3], [2, 4, 5, 6, 7]] = [1, 0, 3, 7, 6, 5, 4, 2] := rfl
  have step9 : afterEvent [[1], [0, 3], [2, 4, 5, 6, 7]] = [1, 3, 0, 7, 6, 5, 4, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked84, checked122, checked123, checked142, checked167, checked168, checked173, checked174, checked175, checked176, out177, List.append_assoc]

def out182 : List Schedule := [] ++ (out178.map ([[3], [0, 5], [2], [4], [1, 6], [7]] :: ·) ++
  out179.map ([[3], [0, 5], [2], [4], [1], [6, 7]] :: ·) ++
  out180.map ([[3], [0], [5], [2], [4], [1, 6, 7]] :: ·) ++
  out181.map ([[3], [0], [5], [2, 4], [1, 6, 7]] :: ·) ++ [])

theorem checked182 : fastSearch 4 11 [3, 0, 5, 2, 4, 1, 6, 7] = out182 := by
  rewrite [fastSearch_step, next182]
  have terminal : [3, 0, 5, 2, 4, 1, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[3], [0, 5], [2], [4], [1, 6], [7]] = [3, 5, 0, 2, 4, 6, 1, 7] := rfl
  have step1 : afterEvent [[3], [0, 5], [2], [4], [1], [6, 7]] = [3, 5, 0, 2, 4, 1, 7, 6] := rfl
  have step2 : afterEvent [[3], [0], [5], [2], [4], [1, 6, 7]] = [3, 0, 5, 2, 4, 7, 6, 1] := rfl
  have step3 : afterEvent [[3], [0], [5], [2, 4], [1, 6, 7]] = [3, 0, 5, 4, 2, 7, 6, 1] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked178, checked179, checked180, checked181, out182, List.append_assoc]

def out194 : List Schedule := [] ++ (out184.map ([[0, 3, 5], [2], [4], [6], [1], [7]] :: ·) ++
  out185.map ([[0, 3, 5], [2, 4], [6], [1], [7]] :: ·) ++
  out186.map ([[0, 3, 5], [2], [4, 6], [1], [7]] :: ·) ++
  out187.map ([[0], [3], [5], [2, 4, 6], [1], [7]] :: ·) ++
  out188.map ([[0, 3, 5], [2, 4, 6], [1], [7]] :: ·) ++
  out189.map ([[0, 3], [5], [2], [4], [6], [1, 7]] :: ·) ++
  out190.map ([[0], [3, 5], [2], [4], [6], [1, 7]] :: ·) ++
  out191.map ([[0, 3], [5], [2, 4, 6], [1, 7]] :: ·) ++
  out192.map ([[0], [3, 5], [2, 4, 6], [1, 7]] :: ·) ++
  out193.map ([[0, 3, 5], [2, 4, 6], [1, 7]] :: ·) ++ [])

theorem checked194 : fastSearch 4 11 [0, 3, 5, 2, 4, 6, 1, 7] = out194 := by
  rewrite [fastSearch_step, next194]
  have terminal : [0, 3, 5, 2, 4, 6, 1, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 3, 5], [2], [4], [6], [1], [7]] = [5, 3, 0, 2, 4, 6, 1, 7] := rfl
  have step1 : afterEvent [[0, 3, 5], [2, 4], [6], [1], [7]] = [5, 3, 0, 4, 2, 6, 1, 7] := rfl
  have step2 : afterEvent [[0, 3, 5], [2], [4, 6], [1], [7]] = [5, 3, 0, 2, 6, 4, 1, 7] := rfl
  have step3 : afterEvent [[0], [3], [5], [2, 4, 6], [1], [7]] = [0, 3, 5, 6, 4, 2, 1, 7] := rfl
  have step4 : afterEvent [[0, 3, 5], [2, 4, 6], [1], [7]] = [5, 3, 0, 6, 4, 2, 1, 7] := rfl
  have step5 : afterEvent [[0, 3], [5], [2], [4], [6], [1, 7]] = [3, 0, 5, 2, 4, 6, 7, 1] := rfl
  have step6 : afterEvent [[0], [3, 5], [2], [4], [6], [1, 7]] = [0, 5, 3, 2, 4, 6, 7, 1] := rfl
  have step7 : afterEvent [[0, 3], [5], [2, 4, 6], [1, 7]] = [3, 0, 5, 6, 4, 2, 7, 1] := rfl
  have step8 : afterEvent [[0], [3, 5], [2, 4, 6], [1, 7]] = [0, 5, 3, 6, 4, 2, 7, 1] := rfl
  have step9 : afterEvent [[0, 3, 5], [2, 4, 6], [1, 7]] = [5, 3, 0, 6, 4, 2, 7, 1] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked184, checked185, checked186, checked187, checked188, checked189, checked190, checked191, checked192, checked193, out194, List.append_assoc]

def out199 : List Schedule := [] ++ (out182.map ([[0, 3], [2, 5], [4], [1], [6], [7]] :: ·) ++
  out183.map ([[0, 3], [2], [5], [4], [1, 6], [7]] :: ·) ++
  out194.map ([[0], [3], [2, 5], [4], [1, 6], [7]] :: ·) ++
  out195.map ([[0, 3], [2], [5], [4], [1], [6, 7]] :: ·) ++
  out196.map ([[0], [3], [2, 5], [4], [1], [6, 7]] :: ·) ++
  out197.map ([[0], [3], [2], [5], [4], [1, 6, 7]] :: ·) ++
  out198.map ([[0, 3], [2, 5], [4], [1, 6, 7]] :: ·) ++ [])

theorem checked199 : fastSearch 4 12 [0, 3, 2, 5, 4, 1, 6, 7] = out199 := by
  rewrite [fastSearch_step, next199]
  have terminal : [0, 3, 2, 5, 4, 1, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 3], [2, 5], [4], [1], [6], [7]] = [3, 0, 5, 2, 4, 1, 6, 7] := rfl
  have step1 : afterEvent [[0, 3], [2], [5], [4], [1, 6], [7]] = [3, 0, 2, 5, 4, 6, 1, 7] := rfl
  have step2 : afterEvent [[0], [3], [2, 5], [4], [1, 6], [7]] = [0, 3, 5, 2, 4, 6, 1, 7] := rfl
  have step3 : afterEvent [[0, 3], [2], [5], [4], [1], [6, 7]] = [3, 0, 2, 5, 4, 1, 7, 6] := rfl
  have step4 : afterEvent [[0], [3], [2, 5], [4], [1], [6, 7]] = [0, 3, 5, 2, 4, 1, 7, 6] := rfl
  have step5 : afterEvent [[0], [3], [2], [5], [4], [1, 6, 7]] = [0, 3, 2, 5, 4, 7, 6, 1] := rfl
  have step6 : afterEvent [[0, 3], [2, 5], [4], [1, 6, 7]] = [3, 0, 5, 2, 4, 7, 6, 1] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked182, checked183, checked194, checked195, checked196, checked197, checked198, out199, List.append_assoc]

def out207 : List Schedule := [] ++ (out200.map ([[3], [0, 2, 6], [4], [1], [5], [7]] :: ·) ++
  out201.map ([[3], [0, 2], [6], [4], [1, 5], [7]] :: ·) ++
  out202.map ([[3], [0], [2, 6], [4], [1, 5], [7]] :: ·) ++
  out203.map ([[3], [0, 2], [6], [4], [1], [5, 7]] :: ·) ++
  out204.map ([[3], [0], [2, 6], [4], [1], [5, 7]] :: ·) ++
  out205.map ([[3], [0], [2], [6], [4], [1, 5, 7]] :: ·) ++
  out206.map ([[3], [0, 2, 6], [4], [1, 5, 7]] :: ·) ++ [])

theorem checked207 : fastSearch 4 11 [3, 0, 2, 6, 4, 1, 5, 7] = out207 := by
  rewrite [fastSearch_step, next207]
  have terminal : [3, 0, 2, 6, 4, 1, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[3], [0, 2, 6], [4], [1], [5], [7]] = [3, 6, 2, 0, 4, 1, 5, 7] := rfl
  have step1 : afterEvent [[3], [0, 2], [6], [4], [1, 5], [7]] = [3, 2, 0, 6, 4, 5, 1, 7] := rfl
  have step2 : afterEvent [[3], [0], [2, 6], [4], [1, 5], [7]] = [3, 0, 6, 2, 4, 5, 1, 7] := rfl
  have step3 : afterEvent [[3], [0, 2], [6], [4], [1], [5, 7]] = [3, 2, 0, 6, 4, 1, 7, 5] := rfl
  have step4 : afterEvent [[3], [0], [2, 6], [4], [1], [5, 7]] = [3, 0, 6, 2, 4, 1, 7, 5] := rfl
  have step5 : afterEvent [[3], [0], [2], [6], [4], [1, 5, 7]] = [3, 0, 2, 6, 4, 7, 5, 1] := rfl
  have step6 : afterEvent [[3], [0, 2, 6], [4], [1, 5, 7]] = [3, 6, 2, 0, 4, 7, 5, 1] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked200, checked201, checked202, checked203, checked204, checked205, checked206, out207, List.append_assoc]

def out210 : List Schedule := [] ++ (out207.map ([[3], [0], [2], [1, 4, 6], [5], [7]] :: ·) ++
  out208.map ([[3], [0, 2], [1], [4], [6], [5, 7]] :: ·) ++
  out209.map ([[3], [0, 2], [1, 4, 6], [5, 7]] :: ·) ++ [])

theorem checked210 : fastSearch 4 12 [3, 0, 2, 1, 4, 6, 5, 7] = out210 := by
  rewrite [fastSearch_step, next210]
  have terminal : [3, 0, 2, 1, 4, 6, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[3], [0], [2], [1, 4, 6], [5], [7]] = [3, 0, 2, 6, 4, 1, 5, 7] := rfl
  have step1 : afterEvent [[3], [0, 2], [1], [4], [6], [5, 7]] = [3, 2, 0, 1, 4, 6, 7, 5] := rfl
  have step2 : afterEvent [[3], [0, 2], [1, 4, 6], [5, 7]] = [3, 2, 0, 6, 4, 1, 7, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked207, checked208, checked209, out210, List.append_assoc]

def out214 : List Schedule := [] ++ (out195.map ([[3], [0], [2], [1, 4, 5], [7], [6]] :: ·) ++
  out212.map ([[3], [0, 2], [1], [4], [5, 7], [6]] :: ·) ++
  out213.map ([[3], [0, 2], [1, 4, 5, 7], [6]] :: ·) ++ [])

theorem checked214 : fastSearch 4 12 [3, 0, 2, 1, 4, 5, 7, 6] = out214 := by
  rewrite [fastSearch_step, next214]
  have terminal : [3, 0, 2, 1, 4, 5, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[3], [0], [2], [1, 4, 5], [7], [6]] = [3, 0, 2, 5, 4, 1, 7, 6] := rfl
  have step1 : afterEvent [[3], [0, 2], [1], [4], [5, 7], [6]] = [3, 2, 0, 1, 4, 7, 5, 6] := rfl
  have step2 : afterEvent [[3], [0, 2], [1, 4, 5, 7], [6]] = [3, 2, 0, 7, 5, 4, 1, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked195, checked212, checked213, out214, List.append_assoc]

def out221 : List Schedule := [] ++ (out199.map ([[0], [3], [2], [1, 4, 5], [6], [7]] :: ·) ++
  out210.map ([[0, 3], [2], [1], [4], [5, 6], [7]] :: ·) ++
  out211.map ([[0, 3], [2], [1, 4, 5, 6], [7]] :: ·) ++
  out214.map ([[0, 3], [2], [1], [4], [5], [6, 7]] :: ·) ++
  out215.map ([[0, 3], [2], [1, 4, 5], [6, 7]] :: ·) ++
  out216.map ([[0], [3], [2], [1], [4], [5, 6, 7]] :: ·) ++
  out217.map ([[0], [3], [2], [1, 4], [5, 6, 7]] :: ·) ++
  out218.map ([[0, 3], [2], [1], [4, 5, 6, 7]] :: ·) ++
  out219.map ([[0], [3], [2], [1, 4, 5, 6, 7]] :: ·) ++
  out220.map ([[0, 3], [2], [1, 4, 5, 6, 7]] :: ·) ++ [])

theorem checked221 : fastSearch 4 13 [0, 3, 2, 1, 4, 5, 6, 7] = out221 := by
  rewrite [fastSearch_step, next221]
  have terminal : [0, 3, 2, 1, 4, 5, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0], [3], [2], [1, 4, 5], [6], [7]] = [0, 3, 2, 5, 4, 1, 6, 7] := rfl
  have step1 : afterEvent [[0, 3], [2], [1], [4], [5, 6], [7]] = [3, 0, 2, 1, 4, 6, 5, 7] := rfl
  have step2 : afterEvent [[0, 3], [2], [1, 4, 5, 6], [7]] = [3, 0, 2, 6, 5, 4, 1, 7] := rfl
  have step3 : afterEvent [[0, 3], [2], [1], [4], [5], [6, 7]] = [3, 0, 2, 1, 4, 5, 7, 6] := rfl
  have step4 : afterEvent [[0, 3], [2], [1, 4, 5], [6, 7]] = [3, 0, 2, 5, 4, 1, 7, 6] := rfl
  have step5 : afterEvent [[0], [3], [2], [1], [4], [5, 6, 7]] = [0, 3, 2, 1, 4, 7, 6, 5] := rfl
  have step6 : afterEvent [[0], [3], [2], [1, 4], [5, 6, 7]] = [0, 3, 2, 4, 1, 7, 6, 5] := rfl
  have step7 : afterEvent [[0, 3], [2], [1], [4, 5, 6, 7]] = [3, 0, 2, 1, 7, 6, 5, 4] := rfl
  have step8 : afterEvent [[0], [3], [2], [1, 4, 5, 6, 7]] = [0, 3, 2, 7, 6, 5, 4, 1] := rfl
  have step9 : afterEvent [[0, 3], [2], [1, 4, 5, 6, 7]] = [3, 0, 2, 7, 6, 5, 4, 1] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked199, checked210, checked211, checked214, checked215, checked216, checked217, checked218, checked219, checked220, out221, List.append_assoc]

def out227 : List Schedule := [] ++ (out222.map ([[2], [1], [0], [4], [3, 5, 6], [7]] :: ·) ++
  out223.map ([[2], [1], [0, 4], [3, 5, 6], [7]] :: ·) ++
  out224.map ([[2], [1], [0], [4], [3, 5], [6, 7]] :: ·) ++
  out25.map ([[2], [1], [0], [4], [3], [5, 6, 7]] :: ·) ++
  out225.map ([[2], [1], [0, 4], [3], [5, 6, 7]] :: ·) ++
  out226.map ([[2], [1], [0, 4], [3, 5, 6, 7]] :: ·) ++ [])

theorem checked227 : fastSearch 4 13 [2, 1, 0, 4, 3, 5, 6, 7] = out227 := by
  rewrite [fastSearch_step, next227]
  have terminal : [2, 1, 0, 4, 3, 5, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1], [0], [4], [3, 5, 6], [7]] = [2, 1, 0, 4, 6, 5, 3, 7] := rfl
  have step1 : afterEvent [[2], [1], [0, 4], [3, 5, 6], [7]] = [2, 1, 4, 0, 6, 5, 3, 7] := rfl
  have step2 : afterEvent [[2], [1], [0], [4], [3, 5], [6, 7]] = [2, 1, 0, 4, 5, 3, 7, 6] := rfl
  have step3 : afterEvent [[2], [1], [0], [4], [3], [5, 6, 7]] = [2, 1, 0, 4, 3, 7, 6, 5] := rfl
  have step4 : afterEvent [[2], [1], [0, 4], [3], [5, 6, 7]] = [2, 1, 4, 0, 3, 7, 6, 5] := rfl
  have step5 : afterEvent [[2], [1], [0, 4], [3, 5, 6, 7]] = [2, 1, 4, 0, 7, 6, 5, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5]
  simp only [checked222, checked223, checked224, checked25, checked225, checked226, out227, List.append_assoc]

def out234 : List Schedule := [] ++ (out229.map ([[2], [1], [0, 3, 5], [4], [6], [7]] :: ·) ++
  out230.map ([[2], [1], [0, 3, 5], [4, 6], [7]] :: ·) ++
  out231.map ([[2], [1], [0, 3], [5], [4], [6, 7]] :: ·) ++
  out232.map ([[2], [1], [0], [3, 5], [4], [6, 7]] :: ·) ++
  out233.map ([[2], [1], [0, 3, 5], [4, 6, 7]] :: ·) ++ [])

theorem checked234 : fastSearch 4 13 [2, 1, 0, 3, 5, 4, 6, 7] = out234 := by
  rewrite [fastSearch_step, next234]
  have terminal : [2, 1, 0, 3, 5, 4, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1], [0, 3, 5], [4], [6], [7]] = [2, 1, 5, 3, 0, 4, 6, 7] := rfl
  have step1 : afterEvent [[2], [1], [0, 3, 5], [4, 6], [7]] = [2, 1, 5, 3, 0, 6, 4, 7] := rfl
  have step2 : afterEvent [[2], [1], [0, 3], [5], [4], [6, 7]] = [2, 1, 3, 0, 5, 4, 7, 6] := rfl
  have step3 : afterEvent [[2], [1], [0], [3, 5], [4], [6, 7]] = [2, 1, 0, 5, 3, 4, 7, 6] := rfl
  have step4 : afterEvent [[2], [1], [0, 3, 5], [4, 6, 7]] = [2, 1, 5, 3, 0, 7, 6, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4]
  simp only [checked229, checked230, checked231, checked232, checked233, out234, List.append_assoc]

def out246 : List Schedule := [] ++ (out235.map ([[3], [0, 2, 5], [1], [4], [6], [7]] :: ·) ++
  out236.map ([[3], [0, 2, 5], [1, 4], [6], [7]] :: ·) ++
  out237.map ([[3], [0, 2, 5], [1], [4, 6], [7]] :: ·) ++
  out238.map ([[3], [0], [2], [5], [1, 4, 6], [7]] :: ·) ++
  out239.map ([[3], [0, 2, 5], [1, 4, 6], [7]] :: ·) ++
  out240.map ([[3], [0, 2], [5], [1], [4], [6, 7]] :: ·) ++
  out241.map ([[3], [0], [2, 5], [1], [4], [6, 7]] :: ·) ++
  out242.map ([[3], [0, 2, 5], [1], [4, 6, 7]] :: ·) ++
  out243.map ([[3], [0, 2], [5], [1, 4, 6, 7]] :: ·) ++
  out244.map ([[3], [0], [2, 5], [1, 4, 6, 7]] :: ·) ++
  out245.map ([[3], [0, 2, 5], [1, 4, 6, 7]] :: ·) ++ [])

theorem checked246 : fastSearch 4 12 [3, 0, 2, 5, 1, 4, 6, 7] = out246 := by
  rewrite [fastSearch_step, next246]
  have terminal : [3, 0, 2, 5, 1, 4, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[3], [0, 2, 5], [1], [4], [6], [7]] = [3, 5, 2, 0, 1, 4, 6, 7] := rfl
  have step1 : afterEvent [[3], [0, 2, 5], [1, 4], [6], [7]] = [3, 5, 2, 0, 4, 1, 6, 7] := rfl
  have step2 : afterEvent [[3], [0, 2, 5], [1], [4, 6], [7]] = [3, 5, 2, 0, 1, 6, 4, 7] := rfl
  have step3 : afterEvent [[3], [0], [2], [5], [1, 4, 6], [7]] = [3, 0, 2, 5, 6, 4, 1, 7] := rfl
  have step4 : afterEvent [[3], [0, 2, 5], [1, 4, 6], [7]] = [3, 5, 2, 0, 6, 4, 1, 7] := rfl
  have step5 : afterEvent [[3], [0, 2], [5], [1], [4], [6, 7]] = [3, 2, 0, 5, 1, 4, 7, 6] := rfl
  have step6 : afterEvent [[3], [0], [2, 5], [1], [4], [6, 7]] = [3, 0, 5, 2, 1, 4, 7, 6] := rfl
  have step7 : afterEvent [[3], [0, 2, 5], [1], [4, 6, 7]] = [3, 5, 2, 0, 1, 7, 6, 4] := rfl
  have step8 : afterEvent [[3], [0, 2], [5], [1, 4, 6, 7]] = [3, 2, 0, 5, 7, 6, 4, 1] := rfl
  have step9 : afterEvent [[3], [0], [2, 5], [1, 4, 6, 7]] = [3, 0, 5, 2, 7, 6, 4, 1] := rfl
  have step10 : afterEvent [[3], [0, 2, 5], [1, 4, 6, 7]] = [3, 5, 2, 0, 7, 6, 4, 1] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10]
  simp only [checked235, checked236, checked237, checked238, checked239, checked240, checked241, checked242, checked243, checked244, checked245, out246, List.append_assoc]

end MarkedDeterminantCoverage4
