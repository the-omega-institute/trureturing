/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/Paths/Part01
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/Paths/Part01.checked6
   digest: Combine exact sweep branches for mark 3. -/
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

end MarkedDeterminantCoverage3
