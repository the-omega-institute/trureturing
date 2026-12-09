/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/Paths/Part05
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/Paths/Part05.checked927
   digest: Combine exact sweep branches for mark 4. -/
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.Paths.Part04

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage4

set_option maxRecDepth 200000
set_option maxHeartbeats 0

attribute [local irreducible] fastSearch

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

def out927 : List Schedule := [] ++ (out923.map ([[2, 3], [0, 7], [1], [5], [4], [6]] :: ·) ++
  out924.map ([[2, 3], [0], [7], [1, 5], [4], [6]] :: ·) ++
  out925.map ([[2], [3], [0, 7], [1, 5], [4], [6]] :: ·) ++
  out926.map ([[2, 3], [0, 7], [1, 5], [4, 6]] :: ·) ++ [])

theorem checked927 : fastSearch 4 11 [2, 3, 0, 7, 1, 5, 4, 6] = out927 := by
  rewrite [fastSearch_step, next927]
  have terminal : [2, 3, 0, 7, 1, 5, 4, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2, 3], [0, 7], [1], [5], [4], [6]] = [3, 2, 7, 0, 1, 5, 4, 6] := rfl
  have step1 : afterEvent [[2, 3], [0], [7], [1, 5], [4], [6]] = [3, 2, 0, 7, 5, 1, 4, 6] := rfl
  have step2 : afterEvent [[2], [3], [0, 7], [1, 5], [4], [6]] = [2, 3, 7, 0, 5, 1, 4, 6] := rfl
  have step3 : afterEvent [[2, 3], [0, 7], [1, 5], [4, 6]] = [3, 2, 7, 0, 5, 1, 6, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked923, checked924, checked925, checked926, out927, List.append_assoc]

def out928 : List Schedule := [] ++ (out927.map ([[2], [0, 3], [1, 7], [5], [4], [6]] :: ·) ++ [])

theorem checked928 : fastSearch 4 12 [2, 0, 3, 1, 7, 5, 4, 6] = out928 := by
  rewrite [fastSearch_step, next928]
  have terminal : [2, 0, 3, 1, 7, 5, 4, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0, 3], [1, 7], [5], [4], [6]] = [2, 3, 0, 7, 1, 5, 4, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0]
  simp only [checked927, out928, List.append_assoc]

def out932 : List Schedule := [] ++ (out887.map ([[0, 2], [1, 3], [4], [5], [7], [6]] :: ·) ++
  out415.map ([[0], [2], [1], [3, 4, 5], [7], [6]] :: ·) ++
  out888.map ([[0, 2], [1, 3, 4, 5], [7], [6]] :: ·) ++
  out899.map ([[0, 2], [1], [3], [4], [5, 7], [6]] :: ·) ++
  out921.map ([[0], [2], [1, 3], [4], [5, 7], [6]] :: ·) ++
  out922.map ([[0, 2], [1, 3, 4], [5, 7], [6]] :: ·) ++
  out928.map ([[0, 2], [1, 3], [4, 5, 7], [6]] :: ·) ++
  out929.map ([[0, 2], [1], [3, 4, 5, 7], [6]] :: ·) ++
  out930.map ([[0], [2], [1, 3, 4, 5, 7], [6]] :: ·) ++
  out931.map ([[0, 2], [1, 3, 4, 5, 7], [6]] :: ·) ++ [])

theorem checked932 : fastSearch 4 13 [0, 2, 1, 3, 4, 5, 7, 6] = out932 := by
  rewrite [fastSearch_step, next932]
  have terminal : [0, 2, 1, 3, 4, 5, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 2], [1, 3], [4], [5], [7], [6]] = [2, 0, 3, 1, 4, 5, 7, 6] := rfl
  have step1 : afterEvent [[0], [2], [1], [3, 4, 5], [7], [6]] = [0, 2, 1, 5, 4, 3, 7, 6] := rfl
  have step2 : afterEvent [[0, 2], [1, 3, 4, 5], [7], [6]] = [2, 0, 5, 4, 3, 1, 7, 6] := rfl
  have step3 : afterEvent [[0, 2], [1], [3], [4], [5, 7], [6]] = [2, 0, 1, 3, 4, 7, 5, 6] := rfl
  have step4 : afterEvent [[0], [2], [1, 3], [4], [5, 7], [6]] = [0, 2, 3, 1, 4, 7, 5, 6] := rfl
  have step5 : afterEvent [[0, 2], [1, 3, 4], [5, 7], [6]] = [2, 0, 4, 3, 1, 7, 5, 6] := rfl
  have step6 : afterEvent [[0, 2], [1, 3], [4, 5, 7], [6]] = [2, 0, 3, 1, 7, 5, 4, 6] := rfl
  have step7 : afterEvent [[0, 2], [1], [3, 4, 5, 7], [6]] = [2, 0, 1, 7, 5, 4, 3, 6] := rfl
  have step8 : afterEvent [[0], [2], [1, 3, 4, 5, 7], [6]] = [0, 2, 7, 5, 4, 3, 1, 6] := rfl
  have step9 : afterEvent [[0, 2], [1, 3, 4, 5, 7], [6]] = [2, 0, 7, 5, 4, 3, 1, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked887, checked415, checked888, checked899, checked921, checked922, checked928, checked929, checked930, checked931, out932, List.append_assoc]

def out934 : List Schedule := [] ++ (out933.map ([[3], [1], [0], [2, 4, 5], [7], [6]] :: ·) ++
  out821.map ([[3], [1], [0, 2], [4], [5, 7], [6]] :: ·) ++
  out141.map ([[3], [1], [0, 2, 4, 5, 7], [6]] :: ·) ++ [])

theorem checked934 : fastSearch 4 12 [3, 1, 0, 2, 4, 5, 7, 6] = out934 := by
  rewrite [fastSearch_step, next934]
  have terminal : [3, 1, 0, 2, 4, 5, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[3], [1], [0], [2, 4, 5], [7], [6]] = [3, 1, 0, 5, 4, 2, 7, 6] := rfl
  have step1 : afterEvent [[3], [1], [0, 2], [4], [5, 7], [6]] = [3, 1, 2, 0, 4, 7, 5, 6] := rfl
  have step2 : afterEvent [[3], [1], [0, 2, 4, 5, 7], [6]] = [3, 1, 7, 5, 4, 2, 0, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked933, checked821, checked141, out934, List.append_assoc]

def out942 : List Schedule := [] ++ (out938.map ([[1], [0, 3, 5], [4], [7], [2], [6]] :: ·) ++
  out939.map ([[1], [0, 3, 5], [4, 7], [2], [6]] :: ·) ++
  out940.map ([[1], [0, 3], [5], [4], [7], [2, 6]] :: ·) ++
  out941.map ([[1], [0], [3, 5], [4], [7], [2, 6]] :: ·) ++ [])

theorem checked942 : fastSearch 4 11 [1, 0, 3, 5, 4, 7, 2, 6] = out942 := by
  rewrite [fastSearch_step, next942]
  have terminal : [1, 0, 3, 5, 4, 7, 2, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 3, 5], [4], [7], [2], [6]] = [1, 5, 3, 0, 4, 7, 2, 6] := rfl
  have step1 : afterEvent [[1], [0, 3, 5], [4, 7], [2], [6]] = [1, 5, 3, 0, 7, 4, 2, 6] := rfl
  have step2 : afterEvent [[1], [0, 3], [5], [4], [7], [2, 6]] = [1, 3, 0, 5, 4, 7, 6, 2] := rfl
  have step3 : afterEvent [[1], [0], [3, 5], [4], [7], [2, 6]] = [1, 0, 5, 3, 4, 7, 6, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked938, checked939, checked940, checked941, out942, List.append_assoc]

def out946 : List Schedule := [] ++ (out943.map ([[3], [0], [5], [1, 4, 7], [2], [6]] :: ·) ++
  out944.map ([[3], [0, 5], [1], [4], [7], [2, 6]] :: ·) ++
  out945.map ([[3], [0, 5], [1, 4, 7], [2, 6]] :: ·) ++ [])

theorem checked946 : fastSearch 4 10 [3, 0, 5, 1, 4, 7, 2, 6] = out946 := by
  rewrite [fastSearch_step, next946]
  have terminal : [3, 0, 5, 1, 4, 7, 2, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[3], [0], [5], [1, 4, 7], [2], [6]] = [3, 0, 5, 7, 4, 1, 2, 6] := rfl
  have step1 : afterEvent [[3], [0, 5], [1], [4], [7], [2, 6]] = [3, 5, 0, 1, 4, 7, 6, 2] := rfl
  have step2 : afterEvent [[3], [0, 5], [1, 4, 7], [2, 6]] = [3, 5, 0, 7, 4, 1, 6, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked943, checked944, checked945, out946, List.append_assoc]

def out950 : List Schedule := [] ++ (out946.map ([[0, 3], [1, 5], [4], [7], [2], [6]] :: ·) ++
  out947.map ([[0, 3], [1], [5], [4], [7], [2, 6]] :: ·) ++
  out948.map ([[0], [3], [1, 5], [4], [7], [2, 6]] :: ·) ++
  out949.map ([[0, 3], [1, 5], [4, 7], [2, 6]] :: ·) ++ [])

theorem checked950 : fastSearch 4 11 [0, 3, 1, 5, 4, 7, 2, 6] = out950 := by
  rewrite [fastSearch_step, next950]
  have terminal : [0, 3, 1, 5, 4, 7, 2, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 3], [1, 5], [4], [7], [2], [6]] = [3, 0, 5, 1, 4, 7, 2, 6] := rfl
  have step1 : afterEvent [[0, 3], [1], [5], [4], [7], [2, 6]] = [3, 0, 1, 5, 4, 7, 6, 2] := rfl
  have step2 : afterEvent [[0], [3], [1, 5], [4], [7], [2, 6]] = [0, 3, 5, 1, 4, 7, 6, 2] := rfl
  have step3 : afterEvent [[0, 3], [1, 5], [4, 7], [2, 6]] = [3, 0, 5, 1, 7, 4, 6, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked946, checked947, checked948, checked949, out950, List.append_assoc]

def out960 : List Schedule := [] ++ (out951.map ([[0, 1, 5], [3], [4], [7], [2], [6]] :: ·) ++
  out952.map ([[0, 1, 5], [3, 4], [7], [2], [6]] :: ·) ++
  out953.map ([[0, 1, 5], [3], [4, 7], [2], [6]] :: ·) ++
  out954.map ([[0], [1], [5], [3, 4, 7], [2], [6]] :: ·) ++
  out955.map ([[0, 1, 5], [3, 4, 7], [2], [6]] :: ·) ++
  out941.map ([[0, 1], [5], [3], [4], [7], [2, 6]] :: ·) ++
  out956.map ([[0], [1, 5], [3], [4], [7], [2, 6]] :: ·) ++
  out957.map ([[0, 1], [5], [3, 4, 7], [2, 6]] :: ·) ++
  out958.map ([[0], [1, 5], [3, 4, 7], [2, 6]] :: ·) ++
  out959.map ([[0, 1, 5], [3, 4, 7], [2, 6]] :: ·) ++ [])

theorem checked960 : fastSearch 4 11 [0, 1, 5, 3, 4, 7, 2, 6] = out960 := by
  rewrite [fastSearch_step, next960]
  have terminal : [0, 1, 5, 3, 4, 7, 2, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 1, 5], [3], [4], [7], [2], [6]] = [5, 1, 0, 3, 4, 7, 2, 6] := rfl
  have step1 : afterEvent [[0, 1, 5], [3, 4], [7], [2], [6]] = [5, 1, 0, 4, 3, 7, 2, 6] := rfl
  have step2 : afterEvent [[0, 1, 5], [3], [4, 7], [2], [6]] = [5, 1, 0, 3, 7, 4, 2, 6] := rfl
  have step3 : afterEvent [[0], [1], [5], [3, 4, 7], [2], [6]] = [0, 1, 5, 7, 4, 3, 2, 6] := rfl
  have step4 : afterEvent [[0, 1, 5], [3, 4, 7], [2], [6]] = [5, 1, 0, 7, 4, 3, 2, 6] := rfl
  have step5 : afterEvent [[0, 1], [5], [3], [4], [7], [2, 6]] = [1, 0, 5, 3, 4, 7, 6, 2] := rfl
  have step6 : afterEvent [[0], [1, 5], [3], [4], [7], [2, 6]] = [0, 5, 1, 3, 4, 7, 6, 2] := rfl
  have step7 : afterEvent [[0, 1], [5], [3, 4, 7], [2, 6]] = [1, 0, 5, 7, 4, 3, 6, 2] := rfl
  have step8 : afterEvent [[0], [1, 5], [3, 4, 7], [2, 6]] = [0, 5, 1, 7, 4, 3, 6, 2] := rfl
  have step9 : afterEvent [[0, 1, 5], [3, 4, 7], [2, 6]] = [5, 1, 0, 7, 4, 3, 6, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked951, checked952, checked953, checked954, checked955, checked941, checked956, checked957, checked958, checked959, out960, List.append_assoc]

def out961 : List Schedule := [] ++ (out933.map ([[0, 1, 3], [5], [4], [2], [7], [6]] :: ·) ++
  out81.map ([[0, 1], [3, 5], [4], [2], [7], [6]] :: ·) ++
  out937.map ([[0], [1, 3, 5], [4], [2], [7], [6]] :: ·) ++
  out942.map ([[0, 1], [3], [5], [4], [2, 7], [6]] :: ·) ++
  out950.map ([[0], [1, 3], [5], [4], [2, 7], [6]] :: ·) ++
  out960.map ([[0], [1], [3, 5], [4], [2, 7], [6]] :: ·) ++ [])

theorem checked961 : fastSearch 4 12 [0, 1, 3, 5, 4, 2, 7, 6] = out961 := by
  rewrite [fastSearch_step, next961]
  have terminal : [0, 1, 3, 5, 4, 2, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 1, 3], [5], [4], [2], [7], [6]] = [3, 1, 0, 5, 4, 2, 7, 6] := rfl
  have step1 : afterEvent [[0, 1], [3, 5], [4], [2], [7], [6]] = [1, 0, 5, 3, 4, 2, 7, 6] := rfl
  have step2 : afterEvent [[0], [1, 3, 5], [4], [2], [7], [6]] = [0, 5, 3, 1, 4, 2, 7, 6] := rfl
  have step3 : afterEvent [[0, 1], [3], [5], [4], [2, 7], [6]] = [1, 0, 3, 5, 4, 7, 2, 6] := rfl
  have step4 : afterEvent [[0], [1, 3], [5], [4], [2, 7], [6]] = [0, 3, 1, 5, 4, 7, 2, 6] := rfl
  have step5 : afterEvent [[0], [1], [3, 5], [4], [2, 7], [6]] = [0, 1, 5, 3, 4, 7, 2, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5]
  simp only [checked933, checked81, checked937, checked942, checked950, checked960, out961, List.append_assoc]

def out964 : List Schedule := [] ++ (out963.map ([[3], [0], [2], [1, 4, 7], [5], [6]] :: ·) ++
  out575.map ([[3], [0, 2], [1], [4], [7], [5, 6]] :: ·) ++
  out882.map ([[3], [0, 2], [1, 4, 7], [5, 6]] :: ·) ++ [])

theorem checked964 : fastSearch 4 11 [3, 0, 2, 1, 4, 7, 5, 6] = out964 := by
  rewrite [fastSearch_step, next964]
  have terminal : [3, 0, 2, 1, 4, 7, 5, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[3], [0], [2], [1, 4, 7], [5], [6]] = [3, 0, 2, 7, 4, 1, 5, 6] := rfl
  have step1 : afterEvent [[3], [0, 2], [1], [4], [7], [5, 6]] = [3, 2, 0, 1, 4, 7, 6, 5] := rfl
  have step2 : afterEvent [[3], [0, 2], [1, 4, 7], [5, 6]] = [3, 2, 0, 7, 4, 1, 6, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked963, checked575, checked882, out964, List.append_assoc]

def out969 : List Schedule := [] ++ (out965.map ([[3], [0, 7], [1], [4], [2, 5], [6]] :: ·) ++
  out966.map ([[3], [0, 7], [1], [4], [2], [5, 6]] :: ·) ++
  out967.map ([[3], [0], [7], [1], [4], [2, 5, 6]] :: ·) ++
  out968.map ([[3], [0], [7], [1, 4], [2, 5, 6]] :: ·) ++ [])

theorem checked969 : fastSearch 4 10 [3, 0, 7, 1, 4, 2, 5, 6] = out969 := by
  rewrite [fastSearch_step, next969]
  have terminal : [3, 0, 7, 1, 4, 2, 5, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[3], [0, 7], [1], [4], [2, 5], [6]] = [3, 7, 0, 1, 4, 5, 2, 6] := rfl
  have step1 : afterEvent [[3], [0, 7], [1], [4], [2], [5, 6]] = [3, 7, 0, 1, 4, 2, 6, 5] := rfl
  have step2 : afterEvent [[3], [0], [7], [1], [4], [2, 5, 6]] = [3, 0, 7, 1, 4, 6, 5, 2] := rfl
  have step3 : afterEvent [[3], [0], [7], [1, 4], [2, 5, 6]] = [3, 0, 7, 4, 1, 6, 5, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked965, checked966, checked967, checked968, out969, List.append_assoc]

def out981 : List Schedule := [] ++ (out971.map ([[0, 3, 7], [1], [4], [5], [2], [6]] :: ·) ++
  out972.map ([[0, 3, 7], [1, 4], [5], [2], [6]] :: ·) ++
  out973.map ([[0, 3, 7], [1], [4, 5], [2], [6]] :: ·) ++
  out974.map ([[0], [3], [7], [1, 4, 5], [2], [6]] :: ·) ++
  out975.map ([[0, 3, 7], [1, 4, 5], [2], [6]] :: ·) ++
  out976.map ([[0, 3], [7], [1], [4], [5], [2, 6]] :: ·) ++
  out977.map ([[0], [3, 7], [1], [4], [5], [2, 6]] :: ·) ++
  out978.map ([[0, 3], [7], [1, 4, 5], [2, 6]] :: ·) ++
  out979.map ([[0], [3, 7], [1, 4, 5], [2, 6]] :: ·) ++
  out980.map ([[0, 3, 7], [1, 4, 5], [2, 6]] :: ·) ++ [])

theorem checked981 : fastSearch 4 10 [0, 3, 7, 1, 4, 5, 2, 6] = out981 := by
  rewrite [fastSearch_step, next981]
  have terminal : [0, 3, 7, 1, 4, 5, 2, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 3, 7], [1], [4], [5], [2], [6]] = [7, 3, 0, 1, 4, 5, 2, 6] := rfl
  have step1 : afterEvent [[0, 3, 7], [1, 4], [5], [2], [6]] = [7, 3, 0, 4, 1, 5, 2, 6] := rfl
  have step2 : afterEvent [[0, 3, 7], [1], [4, 5], [2], [6]] = [7, 3, 0, 1, 5, 4, 2, 6] := rfl
  have step3 : afterEvent [[0], [3], [7], [1, 4, 5], [2], [6]] = [0, 3, 7, 5, 4, 1, 2, 6] := rfl
  have step4 : afterEvent [[0, 3, 7], [1, 4, 5], [2], [6]] = [7, 3, 0, 5, 4, 1, 2, 6] := rfl
  have step5 : afterEvent [[0, 3], [7], [1], [4], [5], [2, 6]] = [3, 0, 7, 1, 4, 5, 6, 2] := rfl
  have step6 : afterEvent [[0], [3, 7], [1], [4], [5], [2, 6]] = [0, 7, 3, 1, 4, 5, 6, 2] := rfl
  have step7 : afterEvent [[0, 3], [7], [1, 4, 5], [2, 6]] = [3, 0, 7, 5, 4, 1, 6, 2] := rfl
  have step8 : afterEvent [[0], [3, 7], [1, 4, 5], [2, 6]] = [0, 7, 3, 5, 4, 1, 6, 2] := rfl
  have step9 : afterEvent [[0, 3, 7], [1, 4, 5], [2, 6]] = [7, 3, 0, 5, 4, 1, 6, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked971, checked972, checked973, checked974, checked975, checked976, checked977, checked978, checked979, checked980, out981, List.append_assoc]

def out986 : List Schedule := [] ++ (out969.map ([[0, 3], [1, 7], [4], [2], [5], [6]] :: ·) ++
  out970.map ([[0, 3], [1], [7], [4], [2, 5], [6]] :: ·) ++
  out981.map ([[0], [3], [1, 7], [4], [2, 5], [6]] :: ·) ++
  out982.map ([[0, 3], [1], [7], [4], [2], [5, 6]] :: ·) ++
  out983.map ([[0], [3], [1, 7], [4], [2], [5, 6]] :: ·) ++
  out984.map ([[0], [3], [1], [7], [4], [2, 5, 6]] :: ·) ++
  out985.map ([[0, 3], [1, 7], [4], [2, 5, 6]] :: ·) ++ [])

theorem checked986 : fastSearch 4 11 [0, 3, 1, 7, 4, 2, 5, 6] = out986 := by
  rewrite [fastSearch_step, next986]
  have terminal : [0, 3, 1, 7, 4, 2, 5, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 3], [1, 7], [4], [2], [5], [6]] = [3, 0, 7, 1, 4, 2, 5, 6] := rfl
  have step1 : afterEvent [[0, 3], [1], [7], [4], [2, 5], [6]] = [3, 0, 1, 7, 4, 5, 2, 6] := rfl
  have step2 : afterEvent [[0], [3], [1, 7], [4], [2, 5], [6]] = [0, 3, 7, 1, 4, 5, 2, 6] := rfl
  have step3 : afterEvent [[0, 3], [1], [7], [4], [2], [5, 6]] = [3, 0, 1, 7, 4, 2, 6, 5] := rfl
  have step4 : afterEvent [[0], [3], [1, 7], [4], [2], [5, 6]] = [0, 3, 7, 1, 4, 2, 6, 5] := rfl
  have step5 : afterEvent [[0], [3], [1], [7], [4], [2, 5, 6]] = [0, 3, 1, 7, 4, 6, 5, 2] := rfl
  have step6 : afterEvent [[0, 3], [1, 7], [4], [2, 5, 6]] = [3, 0, 7, 1, 4, 6, 5, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked969, checked970, checked981, checked982, checked983, checked984, checked985, out986, List.append_assoc]

def out992 : List Schedule := [] ++ (out964.map ([[0, 3], [1, 2], [4], [7], [5], [6]] :: ·) ++
  out986.map ([[0], [3], [1], [2, 4, 7], [5], [6]] :: ·) ++
  out987.map ([[0, 3], [1, 2, 4, 7], [5], [6]] :: ·) ++
  out760.map ([[0, 3], [1], [2], [4], [7], [5, 6]] :: ·) ++
  out643.map ([[0], [3], [1, 2], [4], [7], [5, 6]] :: ·) ++
  out761.map ([[0, 3], [1, 2, 4], [7], [5, 6]] :: ·) ++
  out988.map ([[0, 3], [1, 2], [4, 7], [5, 6]] :: ·) ++
  out989.map ([[0, 3], [1], [2, 4, 7], [5, 6]] :: ·) ++
  out990.map ([[0], [3], [1, 2, 4, 7], [5, 6]] :: ·) ++
  out991.map ([[0, 3], [1, 2, 4, 7], [5, 6]] :: ·) ++ [])

theorem checked992 : fastSearch 4 12 [0, 3, 1, 2, 4, 7, 5, 6] = out992 := by
  rewrite [fastSearch_step, next992]
  have terminal : [0, 3, 1, 2, 4, 7, 5, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 3], [1, 2], [4], [7], [5], [6]] = [3, 0, 2, 1, 4, 7, 5, 6] := rfl
  have step1 : afterEvent [[0], [3], [1], [2, 4, 7], [5], [6]] = [0, 3, 1, 7, 4, 2, 5, 6] := rfl
  have step2 : afterEvent [[0, 3], [1, 2, 4, 7], [5], [6]] = [3, 0, 7, 4, 2, 1, 5, 6] := rfl
  have step3 : afterEvent [[0, 3], [1], [2], [4], [7], [5, 6]] = [3, 0, 1, 2, 4, 7, 6, 5] := rfl
  have step4 : afterEvent [[0], [3], [1, 2], [4], [7], [5, 6]] = [0, 3, 2, 1, 4, 7, 6, 5] := rfl
  have step5 : afterEvent [[0, 3], [1, 2, 4], [7], [5, 6]] = [3, 0, 4, 2, 1, 7, 6, 5] := rfl
  have step6 : afterEvent [[0, 3], [1, 2], [4, 7], [5, 6]] = [3, 0, 2, 1, 7, 4, 6, 5] := rfl
  have step7 : afterEvent [[0, 3], [1], [2, 4, 7], [5, 6]] = [3, 0, 1, 7, 4, 2, 6, 5] := rfl
  have step8 : afterEvent [[0], [3], [1, 2, 4, 7], [5, 6]] = [0, 3, 7, 4, 2, 1, 6, 5] := rfl
  have step9 : afterEvent [[0, 3], [1, 2, 4, 7], [5, 6]] = [3, 0, 7, 4, 2, 1, 6, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked964, checked986, checked987, checked760, checked643, checked761, checked988, checked989, checked990, checked991, out992, List.append_assoc]

def out997 : List Schedule := [] ++ (out934.map ([[0, 1, 3], [2], [4], [5], [7], [6]] :: ·) ++
  out935.map ([[0, 1, 3], [2, 4], [5], [7], [6]] :: ·) ++
  out936.map ([[0, 1, 3], [2], [4, 5], [7], [6]] :: ·) ++
  out961.map ([[0], [1], [3], [2, 4, 5], [7], [6]] :: ·) ++
  out962.map ([[0, 1, 3], [2, 4, 5], [7], [6]] :: ·) ++
  out857.map ([[0, 1], [3], [2], [4], [5, 7], [6]] :: ·) ++
  out992.map ([[0], [1, 3], [2], [4], [5, 7], [6]] :: ·) ++
  out993.map ([[0, 1, 3], [2], [4, 5, 7], [6]] :: ·) ++
  out994.map ([[0, 1], [3], [2, 4, 5, 7], [6]] :: ·) ++
  out995.map ([[0], [1, 3], [2, 4, 5, 7], [6]] :: ·) ++
  out996.map ([[0, 1, 3], [2, 4, 5, 7], [6]] :: ·) ++ [])

theorem checked997 : fastSearch 4 13 [0, 1, 3, 2, 4, 5, 7, 6] = out997 := by
  rewrite [fastSearch_step, next997]
  have terminal : [0, 1, 3, 2, 4, 5, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 1, 3], [2], [4], [5], [7], [6]] = [3, 1, 0, 2, 4, 5, 7, 6] := rfl
  have step1 : afterEvent [[0, 1, 3], [2, 4], [5], [7], [6]] = [3, 1, 0, 4, 2, 5, 7, 6] := rfl
  have step2 : afterEvent [[0, 1, 3], [2], [4, 5], [7], [6]] = [3, 1, 0, 2, 5, 4, 7, 6] := rfl
  have step3 : afterEvent [[0], [1], [3], [2, 4, 5], [7], [6]] = [0, 1, 3, 5, 4, 2, 7, 6] := rfl
  have step4 : afterEvent [[0, 1, 3], [2, 4, 5], [7], [6]] = [3, 1, 0, 5, 4, 2, 7, 6] := rfl
  have step5 : afterEvent [[0, 1], [3], [2], [4], [5, 7], [6]] = [1, 0, 3, 2, 4, 7, 5, 6] := rfl
  have step6 : afterEvent [[0], [1, 3], [2], [4], [5, 7], [6]] = [0, 3, 1, 2, 4, 7, 5, 6] := rfl
  have step7 : afterEvent [[0, 1, 3], [2], [4, 5, 7], [6]] = [3, 1, 0, 2, 7, 5, 4, 6] := rfl
  have step8 : afterEvent [[0, 1], [3], [2, 4, 5, 7], [6]] = [1, 0, 3, 7, 5, 4, 2, 6] := rfl
  have step9 : afterEvent [[0], [1, 3], [2, 4, 5, 7], [6]] = [0, 3, 1, 7, 5, 4, 2, 6] := rfl
  have step10 : afterEvent [[0, 1, 3], [2, 4, 5, 7], [6]] = [3, 1, 0, 7, 5, 4, 2, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10]
  simp only [checked934, checked935, checked936, checked961, checked962, checked857, checked992, checked993, checked994, checked995, checked996, out997, List.append_assoc]

def out1003 : List Schedule := [] ++ (out999.map ([[1], [4], [0, 3, 7], [5], [2], [6]] :: ·) ++
  out1000.map ([[1, 4], [0, 3, 7], [5], [2], [6]] :: ·) ++
  out1001.map ([[1], [4], [0, 3], [7], [5], [2, 6]] :: ·) ++
  out1002.map ([[1], [4], [0], [3, 7], [5], [2, 6]] :: ·) ++ [])

theorem checked1003 : fastSearch 4 12 [1, 4, 0, 3, 7, 5, 2, 6] = out1003 := by
  rewrite [fastSearch_step, next1003]
  have terminal : [1, 4, 0, 3, 7, 5, 2, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [4], [0, 3, 7], [5], [2], [6]] = [1, 4, 7, 3, 0, 5, 2, 6] := rfl
  have step1 : afterEvent [[1, 4], [0, 3, 7], [5], [2], [6]] = [4, 1, 7, 3, 0, 5, 2, 6] := rfl
  have step2 : afterEvent [[1], [4], [0, 3], [7], [5], [2, 6]] = [1, 4, 3, 0, 7, 5, 6, 2] := rfl
  have step3 : afterEvent [[1], [4], [0], [3, 7], [5], [2, 6]] = [1, 4, 0, 7, 3, 5, 6, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked999, checked1000, checked1001, checked1002, out1003, List.append_assoc]

def out1004 : List Schedule := [] ++ (out998.map ([[1], [0], [4], [3], [2, 5, 7], [6]] :: ·) ++
  out1003.map ([[1], [0, 4], [3], [2, 5, 7], [6]] :: ·) ++ [])

theorem checked1004 : fastSearch 4 13 [1, 0, 4, 3, 2, 5, 7, 6] = out1004 := by
  rewrite [fastSearch_step, next1004]
  have terminal : [1, 0, 4, 3, 2, 5, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0], [4], [3], [2, 5, 7], [6]] = [1, 0, 4, 3, 7, 5, 2, 6] := rfl
  have step1 : afterEvent [[1], [0, 4], [3], [2, 5, 7], [6]] = [1, 4, 0, 3, 7, 5, 2, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1]
  simp only [checked998, checked1003, out1004, List.append_assoc]

def out1015 : List Schedule := [] ++ (out1008.map ([[1, 3], [0, 5], [7], [4], [2], [6]] :: ·) ++
  out1009.map ([[1, 3], [0], [5, 7], [4], [2], [6]] :: ·) ++
  out1010.map ([[1], [3], [0, 5, 7], [4], [2], [6]] :: ·) ++
  out1011.map ([[1, 3], [0], [5], [7], [4], [2, 6]] :: ·) ++
  out1012.map ([[1], [3], [0, 5], [7], [4], [2, 6]] :: ·) ++
  out1013.map ([[1], [3], [0], [5, 7], [4], [2, 6]] :: ·) ++
  out1014.map ([[1, 3], [0, 5, 7], [4], [2, 6]] :: ·) ++ [])

theorem checked1015 : fastSearch 4 11 [1, 3, 0, 5, 7, 4, 2, 6] = out1015 := by
  rewrite [fastSearch_step, next1015]
  have terminal : [1, 3, 0, 5, 7, 4, 2, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 3], [0, 5], [7], [4], [2], [6]] = [3, 1, 5, 0, 7, 4, 2, 6] := rfl
  have step1 : afterEvent [[1, 3], [0], [5, 7], [4], [2], [6]] = [3, 1, 0, 7, 5, 4, 2, 6] := rfl
  have step2 : afterEvent [[1], [3], [0, 5, 7], [4], [2], [6]] = [1, 3, 7, 5, 0, 4, 2, 6] := rfl
  have step3 : afterEvent [[1, 3], [0], [5], [7], [4], [2, 6]] = [3, 1, 0, 5, 7, 4, 6, 2] := rfl
  have step4 : afterEvent [[1], [3], [0, 5], [7], [4], [2, 6]] = [1, 3, 5, 0, 7, 4, 6, 2] := rfl
  have step5 : afterEvent [[1], [3], [0], [5, 7], [4], [2, 6]] = [1, 3, 0, 7, 5, 4, 6, 2] := rfl
  have step6 : afterEvent [[1, 3], [0, 5, 7], [4], [2, 6]] = [3, 1, 7, 5, 0, 4, 6, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked1008, checked1009, checked1010, checked1011, checked1012, checked1013, checked1014, out1015, List.append_assoc]

def out1017 : List Schedule := [] ++ (out1007.map ([[1, 3], [0, 5], [2], [4], [7], [6]] :: ·) ++
  out1015.map ([[1], [3], [0], [5], [2, 4, 7], [6]] :: ·) ++
  out1016.map ([[1, 3], [0, 5], [2, 4, 7], [6]] :: ·) ++ [])

theorem checked1017 : fastSearch 4 12 [1, 3, 0, 5, 2, 4, 7, 6] = out1017 := by
  rewrite [fastSearch_step, next1017]
  have terminal : [1, 3, 0, 5, 2, 4, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 3], [0, 5], [2], [4], [7], [6]] = [3, 1, 5, 0, 2, 4, 7, 6] := rfl
  have step1 : afterEvent [[1], [3], [0], [5], [2, 4, 7], [6]] = [1, 3, 0, 5, 7, 4, 2, 6] := rfl
  have step2 : afterEvent [[1, 3], [0, 5], [2, 4, 7], [6]] = [3, 1, 5, 0, 7, 4, 2, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked1007, checked1015, checked1016, out1017, List.append_assoc]

def out1018 : List Schedule := [] ++ (out1017.map ([[1], [0, 3], [2, 5], [4], [7], [6]] :: ·) ++ [])

theorem checked1018 : fastSearch 4 13 [1, 0, 3, 2, 5, 4, 7, 6] = out1018 := by
  rewrite [fastSearch_step, next1018]
  have terminal : [1, 0, 3, 2, 5, 4, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 3], [2, 5], [4], [7], [6]] = [1, 3, 0, 5, 2, 4, 7, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0]
  simp only [checked1017, out1018, List.append_assoc]

def out1024 : List Schedule := [] ++ (out1021.map ([[1, 2], [0, 5], [4], [7], [3], [6]] :: ·) ++
  out5.map ([[1, 2], [0], [5], [4], [7], [3, 6]] :: ·) ++
  out1022.map ([[1], [2], [0, 5], [4], [7], [3, 6]] :: ·) ++
  out1023.map ([[1, 2], [0, 5], [4, 7], [3, 6]] :: ·) ++ [])

theorem checked1024 : fastSearch 4 12 [1, 2, 0, 5, 4, 7, 3, 6] = out1024 := by
  rewrite [fastSearch_step, next1024]
  have terminal : [1, 2, 0, 5, 4, 7, 3, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 2], [0, 5], [4], [7], [3], [6]] = [2, 1, 5, 0, 4, 7, 3, 6] := rfl
  have step1 : afterEvent [[1, 2], [0], [5], [4], [7], [3, 6]] = [2, 1, 0, 5, 4, 7, 6, 3] := rfl
  have step2 : afterEvent [[1], [2], [0, 5], [4], [7], [3, 6]] = [1, 2, 5, 0, 4, 7, 6, 3] := rfl
  have step3 : afterEvent [[1, 2], [0, 5], [4, 7], [3, 6]] = [2, 1, 5, 0, 7, 4, 6, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked1021, checked5, checked1022, checked1023, out1024, List.append_assoc]

def out1028 : List Schedule := [] ++ (out1025.map ([[1], [0], [5], [2, 4, 7], [3], [6]] :: ·) ++
  out1026.map ([[1], [0, 5], [2], [4], [7], [3, 6]] :: ·) ++
  out1027.map ([[1], [0, 5], [2, 4, 7], [3, 6]] :: ·) ++ [])

theorem checked1028 : fastSearch 4 12 [1, 0, 5, 2, 4, 7, 3, 6] = out1028 := by
  rewrite [fastSearch_step, next1028]
  have terminal : [1, 0, 5, 2, 4, 7, 3, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0], [5], [2, 4, 7], [3], [6]] = [1, 0, 5, 7, 4, 2, 3, 6] := rfl
  have step1 : afterEvent [[1], [0, 5], [2], [4], [7], [3, 6]] = [1, 5, 0, 2, 4, 7, 6, 3] := rfl
  have step2 : afterEvent [[1], [0, 5], [2, 4, 7], [3, 6]] = [1, 5, 0, 7, 4, 2, 6, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked1025, checked1026, checked1027, out1028, List.append_assoc]

def out1029 : List Schedule := [] ++ (out1020.map ([[1], [0, 2, 5], [4], [3], [7], [6]] :: ·) ++
  out1024.map ([[1], [0, 2], [5], [4], [3, 7], [6]] :: ·) ++
  out1028.map ([[1], [0], [2, 5], [4], [3, 7], [6]] :: ·) ++ [])

theorem checked1029 : fastSearch 4 13 [1, 0, 2, 5, 4, 3, 7, 6] = out1029 := by
  rewrite [fastSearch_step, next1029]
  have terminal : [1, 0, 2, 5, 4, 3, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 2, 5], [4], [3], [7], [6]] = [1, 5, 2, 0, 4, 3, 7, 6] := rfl
  have step1 : afterEvent [[1], [0, 2], [5], [4], [3, 7], [6]] = [1, 2, 0, 5, 4, 7, 3, 6] := rfl
  have step2 : afterEvent [[1], [0], [2, 5], [4], [3, 7], [6]] = [1, 0, 5, 2, 4, 7, 3, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked1020, checked1024, checked1028, out1029, List.append_assoc]

def out1039 : List Schedule := [] ++ (out1030.map ([[2, 5], [0, 1], [4], [7], [3], [6]] :: ·) ++
  out1031.map ([[2], [5], [0], [1, 4, 7], [3], [6]] :: ·) ++
  out1032.map ([[2, 5], [0, 1, 4, 7], [3], [6]] :: ·) ++
  out1033.map ([[2, 5], [0], [1], [4], [7], [3, 6]] :: ·) ++
  out1034.map ([[2], [5], [0, 1], [4], [7], [3, 6]] :: ·) ++
  out1035.map ([[2, 5], [0, 1, 4], [7], [3, 6]] :: ·) ++
  out1036.map ([[2, 5], [0, 1], [4, 7], [3, 6]] :: ·) ++
  out413.map ([[2, 5], [0], [1, 4, 7], [3, 6]] :: ·) ++
  out1037.map ([[2], [5], [0, 1, 4, 7], [3, 6]] :: ·) ++
  out1038.map ([[2, 5], [0, 1, 4, 7], [3, 6]] :: ·) ++ [])

theorem checked1039 : fastSearch 4 11 [2, 5, 0, 1, 4, 7, 3, 6] = out1039 := by
  rewrite [fastSearch_step, next1039]
  have terminal : [2, 5, 0, 1, 4, 7, 3, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2, 5], [0, 1], [4], [7], [3], [6]] = [5, 2, 1, 0, 4, 7, 3, 6] := rfl
  have step1 : afterEvent [[2], [5], [0], [1, 4, 7], [3], [6]] = [2, 5, 0, 7, 4, 1, 3, 6] := rfl
  have step2 : afterEvent [[2, 5], [0, 1, 4, 7], [3], [6]] = [5, 2, 7, 4, 1, 0, 3, 6] := rfl
  have step3 : afterEvent [[2, 5], [0], [1], [4], [7], [3, 6]] = [5, 2, 0, 1, 4, 7, 6, 3] := rfl
  have step4 : afterEvent [[2], [5], [0, 1], [4], [7], [3, 6]] = [2, 5, 1, 0, 4, 7, 6, 3] := rfl
  have step5 : afterEvent [[2, 5], [0, 1, 4], [7], [3, 6]] = [5, 2, 4, 1, 0, 7, 6, 3] := rfl
  have step6 : afterEvent [[2, 5], [0, 1], [4, 7], [3, 6]] = [5, 2, 1, 0, 7, 4, 6, 3] := rfl
  have step7 : afterEvent [[2, 5], [0], [1, 4, 7], [3, 6]] = [5, 2, 0, 7, 4, 1, 6, 3] := rfl
  have step8 : afterEvent [[2], [5], [0, 1, 4, 7], [3, 6]] = [2, 5, 7, 4, 1, 0, 6, 3] := rfl
  have step9 : afterEvent [[2, 5], [0, 1, 4, 7], [3, 6]] = [5, 2, 7, 4, 1, 0, 6, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked1030, checked1031, checked1032, checked1033, checked1034, checked1035, checked1036, checked413, checked1037, checked1038, out1039, List.append_assoc]

def out1040 : List Schedule := [] ++ (out1039.map ([[2], [0, 5], [1], [4], [3, 7], [6]] :: ·) ++ [])

theorem checked1040 : fastSearch 4 12 [2, 0, 5, 1, 4, 3, 7, 6] = out1040 := by
  rewrite [fastSearch_step, next1040]
  have terminal : [2, 0, 5, 1, 4, 3, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0, 5], [1], [4], [3, 7], [6]] = [2, 5, 0, 1, 4, 7, 3, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0]
  simp only [checked1039, out1040, List.append_assoc]

def out1056 : List Schedule := [] ++ (out410.map ([[0, 2, 5], [7], [4], [1], [3], [6]] :: ·) ++
  out1045.map ([[0, 2], [5, 7], [4], [1], [3], [6]] :: ·) ++
  out1046.map ([[0], [2, 5, 7], [4], [1], [3], [6]] :: ·) ++
  out1047.map ([[0, 2], [5], [7], [4], [1, 3], [6]] :: ·) ++
  out1048.map ([[0], [2, 5], [7], [4], [1, 3], [6]] :: ·) ++
  out1049.map ([[0], [2], [5, 7], [4], [1, 3], [6]] :: ·) ++
  out411.map ([[0, 2], [5], [7], [4], [1], [3, 6]] :: ·) ++
  out412.map ([[0], [2, 5], [7], [4], [1], [3, 6]] :: ·) ++
  out1050.map ([[0], [2], [5, 7], [4], [1], [3, 6]] :: ·) ++
  out1051.map ([[0], [2], [5], [7], [4], [1, 3, 6]] :: ·) ++
  out1052.map ([[0, 2, 5], [7], [4], [1, 3, 6]] :: ·) ++
  out1053.map ([[0, 2], [5, 7], [4], [1, 3, 6]] :: ·) ++
  out1054.map ([[0], [2, 5, 7], [4], [1, 3, 6]] :: ·) ++
  out1055.map ([[0, 2, 5, 7], [4], [1, 3, 6]] :: ·) ++ [])

theorem checked1056 : fastSearch 4 11 [0, 2, 5, 7, 4, 1, 3, 6] = out1056 := by
  rewrite [fastSearch_step, next1056]
  have terminal : [0, 2, 5, 7, 4, 1, 3, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 2, 5], [7], [4], [1], [3], [6]] = [5, 2, 0, 7, 4, 1, 3, 6] := rfl
  have step1 : afterEvent [[0, 2], [5, 7], [4], [1], [3], [6]] = [2, 0, 7, 5, 4, 1, 3, 6] := rfl
  have step2 : afterEvent [[0], [2, 5, 7], [4], [1], [3], [6]] = [0, 7, 5, 2, 4, 1, 3, 6] := rfl
  have step3 : afterEvent [[0, 2], [5], [7], [4], [1, 3], [6]] = [2, 0, 5, 7, 4, 3, 1, 6] := rfl
  have step4 : afterEvent [[0], [2, 5], [7], [4], [1, 3], [6]] = [0, 5, 2, 7, 4, 3, 1, 6] := rfl
  have step5 : afterEvent [[0], [2], [5, 7], [4], [1, 3], [6]] = [0, 2, 7, 5, 4, 3, 1, 6] := rfl
  have step6 : afterEvent [[0, 2], [5], [7], [4], [1], [3, 6]] = [2, 0, 5, 7, 4, 1, 6, 3] := rfl
  have step7 : afterEvent [[0], [2, 5], [7], [4], [1], [3, 6]] = [0, 5, 2, 7, 4, 1, 6, 3] := rfl
  have step8 : afterEvent [[0], [2], [5, 7], [4], [1], [3, 6]] = [0, 2, 7, 5, 4, 1, 6, 3] := rfl
  have step9 : afterEvent [[0], [2], [5], [7], [4], [1, 3, 6]] = [0, 2, 5, 7, 4, 6, 3, 1] := rfl
  have step10 : afterEvent [[0, 2, 5], [7], [4], [1, 3, 6]] = [5, 2, 0, 7, 4, 6, 3, 1] := rfl
  have step11 : afterEvent [[0, 2], [5, 7], [4], [1, 3, 6]] = [2, 0, 7, 5, 4, 6, 3, 1] := rfl
  have step12 : afterEvent [[0], [2, 5, 7], [4], [1, 3, 6]] = [0, 7, 5, 2, 4, 6, 3, 1] := rfl
  have step13 : afterEvent [[0, 2, 5, 7], [4], [1, 3, 6]] = [7, 5, 2, 0, 4, 6, 3, 1] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10, step11, step12, step13]
  simp only [checked410, checked1045, checked1046, checked1047, checked1048, checked1049, checked411, checked412, checked1050, checked1051, checked1052, checked1053, checked1054, checked1055, out1056, List.append_assoc]

def out1062 : List Schedule := [] ++ (out1042.map ([[0, 2, 5], [1], [4], [7], [3], [6]] :: ·) ++
  out1043.map ([[0, 2, 5], [1, 4], [7], [3], [6]] :: ·) ++
  out1044.map ([[0, 2, 5], [1], [4, 7], [3], [6]] :: ·) ++
  out1056.map ([[0], [2], [5], [1, 4, 7], [3], [6]] :: ·) ++
  out1057.map ([[0, 2, 5], [1, 4, 7], [3], [6]] :: ·) ++
  out1058.map ([[0, 2], [5], [1], [4], [7], [3, 6]] :: ·) ++
  out287.map ([[0], [2, 5], [1], [4], [7], [3, 6]] :: ·) ++
  out1059.map ([[0, 2], [5], [1, 4, 7], [3, 6]] :: ·) ++
  out1060.map ([[0], [2, 5], [1, 4, 7], [3, 6]] :: ·) ++
  out1061.map ([[0, 2, 5], [1, 4, 7], [3, 6]] :: ·) ++ [])

theorem checked1062 : fastSearch 4 12 [0, 2, 5, 1, 4, 7, 3, 6] = out1062 := by
  rewrite [fastSearch_step, next1062]
  have terminal : [0, 2, 5, 1, 4, 7, 3, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 2, 5], [1], [4], [7], [3], [6]] = [5, 2, 0, 1, 4, 7, 3, 6] := rfl
  have step1 : afterEvent [[0, 2, 5], [1, 4], [7], [3], [6]] = [5, 2, 0, 4, 1, 7, 3, 6] := rfl
  have step2 : afterEvent [[0, 2, 5], [1], [4, 7], [3], [6]] = [5, 2, 0, 1, 7, 4, 3, 6] := rfl
  have step3 : afterEvent [[0], [2], [5], [1, 4, 7], [3], [6]] = [0, 2, 5, 7, 4, 1, 3, 6] := rfl
  have step4 : afterEvent [[0, 2, 5], [1, 4, 7], [3], [6]] = [5, 2, 0, 7, 4, 1, 3, 6] := rfl
  have step5 : afterEvent [[0, 2], [5], [1], [4], [7], [3, 6]] = [2, 0, 5, 1, 4, 7, 6, 3] := rfl
  have step6 : afterEvent [[0], [2, 5], [1], [4], [7], [3, 6]] = [0, 5, 2, 1, 4, 7, 6, 3] := rfl
  have step7 : afterEvent [[0, 2], [5], [1, 4, 7], [3, 6]] = [2, 0, 5, 7, 4, 1, 6, 3] := rfl
  have step8 : afterEvent [[0], [2, 5], [1, 4, 7], [3, 6]] = [0, 5, 2, 7, 4, 1, 6, 3] := rfl
  have step9 : afterEvent [[0, 2, 5], [1, 4, 7], [3, 6]] = [5, 2, 0, 7, 4, 1, 6, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked1042, checked1043, checked1044, checked1056, checked1057, checked1058, checked287, checked1059, checked1060, checked1061, out1062, List.append_assoc]

def out1063 : List Schedule := [] ++ (out1040.map ([[0, 2], [1, 5], [4], [3], [7], [6]] :: ·) ++
  out1041.map ([[0, 2], [1], [5], [4], [3, 7], [6]] :: ·) ++
  out1062.map ([[0], [2], [1, 5], [4], [3, 7], [6]] :: ·) ++ [])

theorem checked1063 : fastSearch 4 13 [0, 2, 1, 5, 4, 3, 7, 6] = out1063 := by
  rewrite [fastSearch_step, next1063]
  have terminal : [0, 2, 1, 5, 4, 3, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 2], [1, 5], [4], [3], [7], [6]] = [2, 0, 5, 1, 4, 3, 7, 6] := rfl
  have step1 : afterEvent [[0, 2], [1], [5], [4], [3, 7], [6]] = [2, 0, 1, 5, 4, 7, 3, 6] := rfl
  have step2 : afterEvent [[0], [2], [1, 5], [4], [3, 7], [6]] = [0, 2, 5, 1, 4, 7, 3, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked1040, checked1041, checked1062, out1063, List.append_assoc]

def out1068 : List Schedule := [] ++ (out1065.map ([[0, 1, 5], [4], [3], [2], [7], [6]] :: ·) ++
  out1066.map ([[0, 1], [5], [4], [3], [2, 7], [6]] :: ·) ++
  out1067.map ([[0], [1, 5], [4], [3], [2, 7], [6]] :: ·) ++ [])

theorem checked1068 : fastSearch 4 13 [0, 1, 5, 4, 3, 2, 7, 6] = out1068 := by
  rewrite [fastSearch_step, next1068]
  have terminal : [0, 1, 5, 4, 3, 2, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 1, 5], [4], [3], [2], [7], [6]] = [5, 1, 0, 4, 3, 2, 7, 6] := rfl
  have step1 : afterEvent [[0, 1], [5], [4], [3], [2, 7], [6]] = [1, 0, 5, 4, 3, 7, 2, 6] := rfl
  have step2 : afterEvent [[0], [1, 5], [4], [3], [2, 7], [6]] = [0, 5, 1, 4, 3, 7, 2, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked1065, checked1066, checked1067, out1068, List.append_assoc]

def out1081 : List Schedule := [] ++ (out845.map ([[0, 1, 2], [7], [4], [3], [6], [5]] :: ·) ++
  out1076.map ([[0, 1], [2, 7], [4], [3], [6], [5]] :: ·) ++
  out1077.map ([[0], [1, 2, 7], [4], [3], [6], [5]] :: ·) ++
  out1078.map ([[0, 1], [2], [7], [4], [3, 6], [5]] :: ·) ++
  out1079.map ([[0], [1, 2], [7], [4], [3, 6], [5]] :: ·) ++
  out1080.map ([[0], [1], [2, 7], [4], [3, 6], [5]] :: ·) ++ [])

theorem checked1081 : fastSearch 4 12 [0, 1, 2, 7, 4, 3, 6, 5] = out1081 := by
  rewrite [fastSearch_step, next1081]
  have terminal : [0, 1, 2, 7, 4, 3, 6, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 1, 2], [7], [4], [3], [6], [5]] = [2, 1, 0, 7, 4, 3, 6, 5] := rfl
  have step1 : afterEvent [[0, 1], [2, 7], [4], [3], [6], [5]] = [1, 0, 7, 2, 4, 3, 6, 5] := rfl
  have step2 : afterEvent [[0], [1, 2, 7], [4], [3], [6], [5]] = [0, 7, 2, 1, 4, 3, 6, 5] := rfl
  have step3 : afterEvent [[0, 1], [2], [7], [4], [3, 6], [5]] = [1, 0, 2, 7, 4, 6, 3, 5] := rfl
  have step4 : afterEvent [[0], [1, 2], [7], [4], [3, 6], [5]] = [0, 2, 1, 7, 4, 6, 3, 5] := rfl
  have step5 : afterEvent [[0], [1], [2, 7], [4], [3, 6], [5]] = [0, 1, 7, 2, 4, 6, 3, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5]
  simp only [checked845, checked1076, checked1077, checked1078, checked1079, checked1080, out1081, List.append_assoc]

def out1086 : List Schedule := [] ++ (out24.map ([[0, 1, 2], [3], [4], [7], [6], [5]] :: ·) ++
  out168.map ([[0, 1], [2, 3], [4], [7], [6], [5]] :: ·) ++
  out216.map ([[0], [1, 2, 3], [4], [7], [6], [5]] :: ·) ++
  out25.map ([[0, 1, 2], [3, 4], [7], [6], [5]] :: ·) ++
  out1072.map ([[0, 1, 2, 3, 4], [7], [6], [5]] :: ·) ++
  out1073.map ([[0, 1, 2], [3], [4, 7], [6], [5]] :: ·) ++
  out1074.map ([[0], [1, 2, 3], [4, 7], [6], [5]] :: ·) ++
  out1075.map ([[0, 1, 2, 3], [4, 7], [6], [5]] :: ·) ++
  out1081.map ([[0], [1], [2], [3, 4, 7], [6], [5]] :: ·) ++
  out1082.map ([[0, 1, 2], [3, 4, 7], [6], [5]] :: ·) ++
  out1083.map ([[0, 1], [2, 3, 4, 7], [6], [5]] :: ·) ++
  out1084.map ([[0], [1, 2, 3, 4, 7], [6], [5]] :: ·) ++
  out1085.map ([[0, 1, 2, 3, 4, 7], [6], [5]] :: ·) ++ [])

theorem checked1086 : fastSearch 4 13 [0, 1, 2, 3, 4, 7, 6, 5] = out1086 := by
  rewrite [fastSearch_step, next1086]
  have terminal : [0, 1, 2, 3, 4, 7, 6, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 1, 2], [3], [4], [7], [6], [5]] = [2, 1, 0, 3, 4, 7, 6, 5] := rfl
  have step1 : afterEvent [[0, 1], [2, 3], [4], [7], [6], [5]] = [1, 0, 3, 2, 4, 7, 6, 5] := rfl
  have step2 : afterEvent [[0], [1, 2, 3], [4], [7], [6], [5]] = [0, 3, 2, 1, 4, 7, 6, 5] := rfl
  have step3 : afterEvent [[0, 1, 2], [3, 4], [7], [6], [5]] = [2, 1, 0, 4, 3, 7, 6, 5] := rfl
  have step4 : afterEvent [[0, 1, 2, 3, 4], [7], [6], [5]] = [4, 3, 2, 1, 0, 7, 6, 5] := rfl
  have step5 : afterEvent [[0, 1, 2], [3], [4, 7], [6], [5]] = [2, 1, 0, 3, 7, 4, 6, 5] := rfl
  have step6 : afterEvent [[0], [1, 2, 3], [4, 7], [6], [5]] = [0, 3, 2, 1, 7, 4, 6, 5] := rfl
  have step7 : afterEvent [[0, 1, 2, 3], [4, 7], [6], [5]] = [3, 2, 1, 0, 7, 4, 6, 5] := rfl
  have step8 : afterEvent [[0], [1], [2], [3, 4, 7], [6], [5]] = [0, 1, 2, 7, 4, 3, 6, 5] := rfl
  have step9 : afterEvent [[0, 1, 2], [3, 4, 7], [6], [5]] = [2, 1, 0, 7, 4, 3, 6, 5] := rfl
  have step10 : afterEvent [[0, 1], [2, 3, 4, 7], [6], [5]] = [1, 0, 7, 4, 3, 2, 6, 5] := rfl
  have step11 : afterEvent [[0], [1, 2, 3, 4, 7], [6], [5]] = [0, 7, 4, 3, 2, 1, 6, 5] := rfl
  have step12 : afterEvent [[0, 1, 2, 3, 4, 7], [6], [5]] = [7, 4, 3, 2, 1, 0, 6, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10, step11, step12]
  simp only [checked24, checked168, checked216, checked25, checked1072, checked1073, checked1074, checked1075, checked1081, checked1082, checked1083, checked1084, checked1085, out1086, List.append_assoc]

def out1094 : List Schedule := [] ++ (out1091.map ([[1], [0], [2, 4, 7], [3], [6], [5]] :: ·) ++
  out1092.map ([[1], [0, 2], [4], [7], [3, 6], [5]] :: ·) ++
  out1093.map ([[1], [0, 2, 4, 7], [3, 6], [5]] :: ·) ++ [])

theorem checked1094 : fastSearch 4 12 [1, 0, 2, 4, 7, 3, 6, 5] = out1094 := by
  rewrite [fastSearch_step, next1094]
  have terminal : [1, 0, 2, 4, 7, 3, 6, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0], [2, 4, 7], [3], [6], [5]] = [1, 0, 7, 4, 2, 3, 6, 5] := rfl
  have step1 : afterEvent [[1], [0, 2], [4], [7], [3, 6], [5]] = [1, 2, 0, 4, 7, 6, 3, 5] := rfl
  have step2 : afterEvent [[1], [0, 2, 4, 7], [3, 6], [5]] = [1, 7, 4, 2, 0, 6, 3, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked1091, checked1092, checked1093, out1094, List.append_assoc]

def out1102 : List Schedule := [] ++ (out1095.map ([[0, 2, 7], [4], [1], [3], [6], [5]] :: ·) ++
  out1096.map ([[0, 2], [7], [4], [1, 3], [6], [5]] :: ·) ++
  out1097.map ([[0], [2, 7], [4], [1, 3], [6], [5]] :: ·) ++
  out1098.map ([[0, 2], [7], [4], [1], [3, 6], [5]] :: ·) ++
  out1099.map ([[0], [2, 7], [4], [1], [3, 6], [5]] :: ·) ++
  out1100.map ([[0], [2], [7], [4], [1, 3, 6], [5]] :: ·) ++
  out1101.map ([[0, 2, 7], [4], [1, 3, 6], [5]] :: ·) ++ [])

theorem checked1102 : fastSearch 4 11 [0, 2, 7, 4, 1, 3, 6, 5] = out1102 := by
  rewrite [fastSearch_step, next1102]
  have terminal : [0, 2, 7, 4, 1, 3, 6, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 2, 7], [4], [1], [3], [6], [5]] = [7, 2, 0, 4, 1, 3, 6, 5] := rfl
  have step1 : afterEvent [[0, 2], [7], [4], [1, 3], [6], [5]] = [2, 0, 7, 4, 3, 1, 6, 5] := rfl
  have step2 : afterEvent [[0], [2, 7], [4], [1, 3], [6], [5]] = [0, 7, 2, 4, 3, 1, 6, 5] := rfl
  have step3 : afterEvent [[0, 2], [7], [4], [1], [3, 6], [5]] = [2, 0, 7, 4, 1, 6, 3, 5] := rfl
  have step4 : afterEvent [[0], [2, 7], [4], [1], [3, 6], [5]] = [0, 7, 2, 4, 1, 6, 3, 5] := rfl
  have step5 : afterEvent [[0], [2], [7], [4], [1, 3, 6], [5]] = [0, 2, 7, 4, 6, 3, 1, 5] := rfl
  have step6 : afterEvent [[0, 2, 7], [4], [1, 3, 6], [5]] = [7, 2, 0, 4, 6, 3, 1, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked1095, checked1096, checked1097, checked1098, checked1099, checked1100, checked1101, out1102, List.append_assoc]

def out1105 : List Schedule := [] ++ (out1102.map ([[0], [2], [1, 4, 7], [3], [6], [5]] :: ·) ++
  out1103.map ([[0, 2], [1], [4], [7], [3, 6], [5]] :: ·) ++
  out1104.map ([[0, 2], [1, 4, 7], [3, 6], [5]] :: ·) ++ [])

theorem checked1105 : fastSearch 4 12 [0, 2, 1, 4, 7, 3, 6, 5] = out1105 := by
  rewrite [fastSearch_step, next1105]
  have terminal : [0, 2, 1, 4, 7, 3, 6, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0], [2], [1, 4, 7], [3], [6], [5]] = [0, 2, 7, 4, 1, 3, 6, 5] := rfl
  have step1 : afterEvent [[0, 2], [1], [4], [7], [3, 6], [5]] = [2, 0, 1, 4, 7, 6, 3, 5] := rfl
  have step2 : afterEvent [[0, 2], [1, 4, 7], [3, 6], [5]] = [2, 0, 7, 4, 1, 6, 3, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked1102, checked1103, checked1104, out1105, List.append_assoc]

def out1107 : List Schedule := [] ++ (out25.map ([[0, 1, 2], [4], [3], [7], [6], [5]] :: ·) ++
  out1094.map ([[0, 1], [2], [4], [3, 7], [6], [5]] :: ·) ++
  out1105.map ([[0], [1, 2], [4], [3, 7], [6], [5]] :: ·) ++
  out1106.map ([[0, 1, 2, 4], [3, 7], [6], [5]] :: ·) ++ [])

theorem checked1107 : fastSearch 4 13 [0, 1, 2, 4, 3, 7, 6, 5] = out1107 := by
  rewrite [fastSearch_step, next1107]
  have terminal : [0, 1, 2, 4, 3, 7, 6, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 1, 2], [4], [3], [7], [6], [5]] = [2, 1, 0, 4, 3, 7, 6, 5] := rfl
  have step1 : afterEvent [[0, 1], [2], [4], [3, 7], [6], [5]] = [1, 0, 2, 4, 7, 3, 6, 5] := rfl
  have step2 : afterEvent [[0], [1, 2], [4], [3, 7], [6], [5]] = [0, 2, 1, 4, 7, 3, 6, 5] := rfl
  have step3 : afterEvent [[0, 1, 2, 4], [3, 7], [6], [5]] = [4, 2, 1, 0, 7, 3, 6, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked25, checked1094, checked1105, checked1106, out1107, List.append_assoc]

def out1117 : List Schedule := [] ++ (out1114.map ([[1, 2], [0, 7], [3], [6], [5], [4]] :: ·) ++
  out1115.map ([[1, 2], [0], [7], [3, 6], [5], [4]] :: ·) ++
  out1116.map ([[1], [2], [0, 7], [3, 6], [5], [4]] :: ·) ++ [])

theorem checked1117 : fastSearch 4 12 [1, 2, 0, 7, 3, 6, 5, 4] = out1117 := by
  rewrite [fastSearch_step, next1117]
  have terminal : [1, 2, 0, 7, 3, 6, 5, 4] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 2], [0, 7], [3], [6], [5], [4]] = [2, 1, 7, 0, 3, 6, 5, 4] := rfl
  have step1 : afterEvent [[1, 2], [0], [7], [3, 6], [5], [4]] = [2, 1, 0, 7, 6, 3, 5, 4] := rfl
  have step2 : afterEvent [[1], [2], [0, 7], [3, 6], [5], [4]] = [1, 2, 7, 0, 6, 3, 5, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked1114, checked1115, checked1116, out1117, List.append_assoc]

def out1119 : List Schedule := [] ++ (out1113.map ([[1], [0, 2, 3], [7], [6], [5], [4]] :: ·) ++
  out1117.map ([[1], [0, 2], [3, 7], [6], [5], [4]] :: ·) ++
  out1118.map ([[1], [0], [2, 3, 7], [6], [5], [4]] :: ·) ++ [])

theorem checked1119 : fastSearch 4 13 [1, 0, 2, 3, 7, 6, 5, 4] = out1119 := by
  rewrite [fastSearch_step, next1119]
  have terminal : [1, 0, 2, 3, 7, 6, 5, 4] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 2, 3], [7], [6], [5], [4]] = [1, 3, 2, 0, 7, 6, 5, 4] := rfl
  have step1 : afterEvent [[1], [0, 2], [3, 7], [6], [5], [4]] = [1, 2, 0, 7, 3, 6, 5, 4] := rfl
  have step2 : afterEvent [[1], [0], [2, 3, 7], [6], [5], [4]] = [1, 0, 7, 3, 2, 6, 5, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked1113, checked1117, checked1118, out1119, List.append_assoc]

def out1123 : List Schedule := [] ++ (out1120.map ([[0, 2], [1, 3], [7], [6], [5], [4]] :: ·) ++
  out1121.map ([[0, 2], [1], [3, 7], [6], [5], [4]] :: ·) ++
  out1122.map ([[0], [2], [1, 3, 7], [6], [5], [4]] :: ·) ++ [])

theorem checked1123 : fastSearch 4 13 [0, 2, 1, 3, 7, 6, 5, 4] = out1123 := by
  rewrite [fastSearch_step, next1123]
  have terminal : [0, 2, 1, 3, 7, 6, 5, 4] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 2], [1, 3], [7], [6], [5], [4]] = [2, 0, 3, 1, 7, 6, 5, 4] := rfl
  have step1 : afterEvent [[0, 2], [1], [3, 7], [6], [5], [4]] = [2, 0, 1, 7, 3, 6, 5, 4] := rfl
  have step2 : afterEvent [[0], [2], [1, 3, 7], [6], [5], [4]] = [0, 2, 7, 3, 1, 6, 5, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked1120, checked1121, checked1122, out1123, List.append_assoc]

def out1130 : List Schedule := [] ++ (out1127.map ([[0, 3], [1, 7], [2], [6], [5], [4]] :: ·) ++
  out1128.map ([[0, 3], [1], [7], [2, 6], [5], [4]] :: ·) ++
  out1129.map ([[0], [3], [1, 7], [2, 6], [5], [4]] :: ·) ++ [])

theorem checked1130 : fastSearch 4 12 [0, 3, 1, 7, 2, 6, 5, 4] = out1130 := by
  rewrite [fastSearch_step, next1130]
  have terminal : [0, 3, 1, 7, 2, 6, 5, 4] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 3], [1, 7], [2], [6], [5], [4]] = [3, 0, 7, 1, 2, 6, 5, 4] := rfl
  have step1 : afterEvent [[0, 3], [1], [7], [2, 6], [5], [4]] = [3, 0, 1, 7, 6, 2, 5, 4] := rfl
  have step2 : afterEvent [[0], [3], [1, 7], [2, 6], [5], [4]] = [0, 3, 7, 1, 6, 2, 5, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked1127, checked1128, checked1129, out1130, List.append_assoc]

def out1131 : List Schedule := [] ++ (out1125.map ([[0, 1, 3], [2], [7], [6], [5], [4]] :: ·) ++
  out1126.map ([[0, 1], [3], [2, 7], [6], [5], [4]] :: ·) ++
  out1130.map ([[0], [1, 3], [2, 7], [6], [5], [4]] :: ·) ++ [])

theorem checked1131 : fastSearch 4 13 [0, 1, 3, 2, 7, 6, 5, 4] = out1131 := by
  rewrite [fastSearch_step, next1131]
  have terminal : [0, 1, 3, 2, 7, 6, 5, 4] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 1, 3], [2], [7], [6], [5], [4]] = [3, 1, 0, 2, 7, 6, 5, 4] := rfl
  have step1 : afterEvent [[0, 1], [3], [2, 7], [6], [5], [4]] = [1, 0, 3, 7, 2, 6, 5, 4] := rfl
  have step2 : afterEvent [[0], [1, 3], [2, 7], [6], [5], [4]] = [0, 3, 1, 7, 2, 6, 5, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked1125, checked1126, checked1130, out1131, List.append_assoc]

def out1142 : List Schedule := [] ++ (out30.map ([[0, 1, 2], [3], [4], [5], [6], [7]] :: ·) ++
  out177.map ([[0, 1], [2, 3], [4], [5], [6], [7]] :: ·) ++
  out221.map ([[0], [1, 2, 3], [4], [5], [6], [7]] :: ·) ++
  out227.map ([[0, 1, 2], [3, 4], [5], [6], [7]] :: ·) ++
  out228.map ([[0, 1, 2, 3, 4], [5], [6], [7]] :: ·) ++
  out234.map ([[0, 1, 2], [3], [4, 5], [6], [7]] :: ·) ++
  out261.map ([[0], [1, 2, 3], [4, 5], [6], [7]] :: ·) ++
  out262.map ([[0, 1, 2, 3], [4, 5], [6], [7]] :: ·) ++
  out432.map ([[0], [1], [2], [3, 4, 5], [6], [7]] :: ·) ++
  out438.map ([[0, 1, 2], [3, 4, 5], [6], [7]] :: ·) ++
  out439.map ([[0, 1], [2, 3, 4, 5], [6], [7]] :: ·) ++
  out440.map ([[0], [1, 2, 3, 4, 5], [6], [7]] :: ·) ++
  out441.map ([[0, 1, 2, 3, 4, 5], [6], [7]] :: ·) ++
  out548.map ([[0, 1], [2], [3], [4], [5, 6], [7]] :: ·) ++
  out660.map ([[0], [1, 2], [3], [4], [5, 6], [7]] :: ·) ++
  out800.map ([[0], [1], [2, 3], [4], [5, 6], [7]] :: ·) ++
  out801.map ([[0, 1], [2, 3, 4], [5, 6], [7]] :: ·) ++
  out802.map ([[0], [1, 2, 3, 4], [5, 6], [7]] :: ·) ++
  out803.map ([[0, 1, 2, 3, 4], [5, 6], [7]] :: ·) ++
  out804.map ([[0, 1, 2], [3], [4, 5, 6], [7]] :: ·) ++
  out810.map ([[0, 1], [2, 3], [4, 5, 6], [7]] :: ·) ++
  out811.map ([[0], [1, 2, 3], [4, 5, 6], [7]] :: ·) ++
  out812.map ([[0, 1, 2, 3], [4, 5, 6], [7]] :: ·) ++
  out813.map ([[0, 1], [2], [3, 4, 5, 6], [7]] :: ·) ++
  out814.map ([[0], [1, 2], [3, 4, 5, 6], [7]] :: ·) ++
  out815.map ([[0, 1, 2], [3, 4, 5, 6], [7]] :: ·) ++
  out816.map ([[0], [1], [2, 3, 4, 5, 6], [7]] :: ·) ++
  out817.map ([[0, 1], [2, 3, 4, 5, 6], [7]] :: ·) ++
  out818.map ([[0], [1, 2, 3, 4, 5, 6], [7]] :: ·) ++
  out819.map ([[0, 1, 2, 3, 4, 5, 6], [7]] :: ·) ++
  out863.map ([[0, 1], [2], [3], [4], [5], [6, 7]] :: ·) ++
  out932.map ([[0], [1, 2], [3], [4], [5], [6, 7]] :: ·) ++
  out997.map ([[0], [1], [2, 3], [4], [5], [6, 7]] :: ·) ++
  out1004.map ([[0, 1], [2, 3, 4], [5], [6, 7]] :: ·) ++
  out1005.map ([[0], [1, 2, 3, 4], [5], [6, 7]] :: ·) ++
  out1006.map ([[0, 1, 2, 3, 4], [5], [6, 7]] :: ·) ++
  out1018.map ([[0, 1], [2, 3], [4, 5], [6, 7]] :: ·) ++
  out1019.map ([[0, 1, 2, 3], [4, 5], [6, 7]] :: ·) ++
  out1029.map ([[0, 1], [2], [3, 4, 5], [6, 7]] :: ·) ++
  out1063.map ([[0], [1, 2], [3, 4, 5], [6, 7]] :: ·) ++
  out1064.map ([[0, 1, 2], [3, 4, 5], [6, 7]] :: ·) ++
  out1068.map ([[0], [1], [2, 3, 4, 5], [6, 7]] :: ·) ++
  out1069.map ([[0, 1], [2, 3, 4, 5], [6, 7]] :: ·) ++
  out1070.map ([[0], [1, 2, 3, 4, 5], [6, 7]] :: ·) ++
  out1071.map ([[0, 1, 2, 3, 4, 5], [6, 7]] :: ·) ++
  out1086.map ([[0], [1], [2], [3], [4], [5, 6, 7]] :: ·) ++
  out1087.map ([[0, 1, 2], [3], [4], [5, 6, 7]] :: ·) ++
  out1088.map ([[0, 1], [2, 3], [4], [5, 6, 7]] :: ·) ++
  out1089.map ([[0], [1, 2, 3], [4], [5, 6, 7]] :: ·) ++
  out1090.map ([[0, 1, 2, 3], [4], [5, 6, 7]] :: ·) ++
  out1107.map ([[0], [1], [2], [3, 4], [5, 6, 7]] :: ·) ++
  out1108.map ([[0, 1, 2], [3, 4], [5, 6, 7]] :: ·) ++
  out1109.map ([[0], [1], [2, 3, 4], [5, 6, 7]] :: ·) ++
  out1110.map ([[0, 1], [2, 3, 4], [5, 6, 7]] :: ·) ++
  out1111.map ([[0], [1, 2, 3, 4], [5, 6, 7]] :: ·) ++
  out1112.map ([[0, 1, 2, 3, 4], [5, 6, 7]] :: ·) ++
  out1119.map ([[0, 1], [2], [3], [4, 5, 6, 7]] :: ·) ++
  out1123.map ([[0], [1, 2], [3], [4, 5, 6, 7]] :: ·) ++
  out1124.map ([[0, 1, 2], [3], [4, 5, 6, 7]] :: ·) ++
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

theorem checked1142 : fastSearch 4 14 (List.range 8) = out1142 := by
  rewrite [fastSearch_step, next1142]
  have terminal : (List.range 8) ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 1, 2], [3], [4], [5], [6], [7]] = [2, 1, 0, 3, 4, 5, 6, 7] := rfl
  have step1 : afterEvent [[0, 1], [2, 3], [4], [5], [6], [7]] = [1, 0, 3, 2, 4, 5, 6, 7] := rfl
  have step2 : afterEvent [[0], [1, 2, 3], [4], [5], [6], [7]] = [0, 3, 2, 1, 4, 5, 6, 7] := rfl
  have step3 : afterEvent [[0, 1, 2], [3, 4], [5], [6], [7]] = [2, 1, 0, 4, 3, 5, 6, 7] := rfl
  have step4 : afterEvent [[0, 1, 2, 3, 4], [5], [6], [7]] = [4, 3, 2, 1, 0, 5, 6, 7] := rfl
  have step5 : afterEvent [[0, 1, 2], [3], [4, 5], [6], [7]] = [2, 1, 0, 3, 5, 4, 6, 7] := rfl
  have step6 : afterEvent [[0], [1, 2, 3], [4, 5], [6], [7]] = [0, 3, 2, 1, 5, 4, 6, 7] := rfl
  have step7 : afterEvent [[0, 1, 2, 3], [4, 5], [6], [7]] = [3, 2, 1, 0, 5, 4, 6, 7] := rfl
  have step8 : afterEvent [[0], [1], [2], [3, 4, 5], [6], [7]] = [0, 1, 2, 5, 4, 3, 6, 7] := rfl
  have step9 : afterEvent [[0, 1, 2], [3, 4, 5], [6], [7]] = [2, 1, 0, 5, 4, 3, 6, 7] := rfl
  have step10 : afterEvent [[0, 1], [2, 3, 4, 5], [6], [7]] = [1, 0, 5, 4, 3, 2, 6, 7] := rfl
  have step11 : afterEvent [[0], [1, 2, 3, 4, 5], [6], [7]] = [0, 5, 4, 3, 2, 1, 6, 7] := rfl
  have step12 : afterEvent [[0, 1, 2, 3, 4, 5], [6], [7]] = [5, 4, 3, 2, 1, 0, 6, 7] := rfl
  have step13 : afterEvent [[0, 1], [2], [3], [4], [5, 6], [7]] = [1, 0, 2, 3, 4, 6, 5, 7] := rfl
  have step14 : afterEvent [[0], [1, 2], [3], [4], [5, 6], [7]] = [0, 2, 1, 3, 4, 6, 5, 7] := rfl
  have step15 : afterEvent [[0], [1], [2, 3], [4], [5, 6], [7]] = [0, 1, 3, 2, 4, 6, 5, 7] := rfl
  have step16 : afterEvent [[0, 1], [2, 3, 4], [5, 6], [7]] = [1, 0, 4, 3, 2, 6, 5, 7] := rfl
  have step17 : afterEvent [[0], [1, 2, 3, 4], [5, 6], [7]] = [0, 4, 3, 2, 1, 6, 5, 7] := rfl
  have step18 : afterEvent [[0, 1, 2, 3, 4], [5, 6], [7]] = [4, 3, 2, 1, 0, 6, 5, 7] := rfl
  have step19 : afterEvent [[0, 1, 2], [3], [4, 5, 6], [7]] = [2, 1, 0, 3, 6, 5, 4, 7] := rfl
  have step20 : afterEvent [[0, 1], [2, 3], [4, 5, 6], [7]] = [1, 0, 3, 2, 6, 5, 4, 7] := rfl
  have step21 : afterEvent [[0], [1, 2, 3], [4, 5, 6], [7]] = [0, 3, 2, 1, 6, 5, 4, 7] := rfl
  have step22 : afterEvent [[0, 1, 2, 3], [4, 5, 6], [7]] = [3, 2, 1, 0, 6, 5, 4, 7] := rfl
  have step23 : afterEvent [[0, 1], [2], [3, 4, 5, 6], [7]] = [1, 0, 2, 6, 5, 4, 3, 7] := rfl
  have step24 : afterEvent [[0], [1, 2], [3, 4, 5, 6], [7]] = [0, 2, 1, 6, 5, 4, 3, 7] := rfl
  have step25 : afterEvent [[0, 1, 2], [3, 4, 5, 6], [7]] = [2, 1, 0, 6, 5, 4, 3, 7] := rfl
  have step26 : afterEvent [[0], [1], [2, 3, 4, 5, 6], [7]] = [0, 1, 6, 5, 4, 3, 2, 7] := rfl
  have step27 : afterEvent [[0, 1], [2, 3, 4, 5, 6], [7]] = [1, 0, 6, 5, 4, 3, 2, 7] := rfl
  have step28 : afterEvent [[0], [1, 2, 3, 4, 5, 6], [7]] = [0, 6, 5, 4, 3, 2, 1, 7] := rfl
  have step29 : afterEvent [[0, 1, 2, 3, 4, 5, 6], [7]] = [6, 5, 4, 3, 2, 1, 0, 7] := rfl
  have step30 : afterEvent [[0, 1], [2], [3], [4], [5], [6, 7]] = [1, 0, 2, 3, 4, 5, 7, 6] := rfl
  have step31 : afterEvent [[0], [1, 2], [3], [4], [5], [6, 7]] = [0, 2, 1, 3, 4, 5, 7, 6] := rfl
  have step32 : afterEvent [[0], [1], [2, 3], [4], [5], [6, 7]] = [0, 1, 3, 2, 4, 5, 7, 6] := rfl
  have step33 : afterEvent [[0, 1], [2, 3, 4], [5], [6, 7]] = [1, 0, 4, 3, 2, 5, 7, 6] := rfl
  have step34 : afterEvent [[0], [1, 2, 3, 4], [5], [6, 7]] = [0, 4, 3, 2, 1, 5, 7, 6] := rfl
  have step35 : afterEvent [[0, 1, 2, 3, 4], [5], [6, 7]] = [4, 3, 2, 1, 0, 5, 7, 6] := rfl
  have step36 : afterEvent [[0, 1], [2, 3], [4, 5], [6, 7]] = [1, 0, 3, 2, 5, 4, 7, 6] := rfl
  have step37 : afterEvent [[0, 1, 2, 3], [4, 5], [6, 7]] = [3, 2, 1, 0, 5, 4, 7, 6] := rfl
  have step38 : afterEvent [[0, 1], [2], [3, 4, 5], [6, 7]] = [1, 0, 2, 5, 4, 3, 7, 6] := rfl
  have step39 : afterEvent [[0], [1, 2], [3, 4, 5], [6, 7]] = [0, 2, 1, 5, 4, 3, 7, 6] := rfl
  have step40 : afterEvent [[0, 1, 2], [3, 4, 5], [6, 7]] = [2, 1, 0, 5, 4, 3, 7, 6] := rfl
  have step41 : afterEvent [[0], [1], [2, 3, 4, 5], [6, 7]] = [0, 1, 5, 4, 3, 2, 7, 6] := rfl
  have step42 : afterEvent [[0, 1], [2, 3, 4, 5], [6, 7]] = [1, 0, 5, 4, 3, 2, 7, 6] := rfl
  have step43 : afterEvent [[0], [1, 2, 3, 4, 5], [6, 7]] = [0, 5, 4, 3, 2, 1, 7, 6] := rfl
  have step44 : afterEvent [[0, 1, 2, 3, 4, 5], [6, 7]] = [5, 4, 3, 2, 1, 0, 7, 6] := rfl
  have step45 : afterEvent [[0], [1], [2], [3], [4], [5, 6, 7]] = [0, 1, 2, 3, 4, 7, 6, 5] := rfl
  have step46 : afterEvent [[0, 1, 2], [3], [4], [5, 6, 7]] = [2, 1, 0, 3, 4, 7, 6, 5] := rfl
  have step47 : afterEvent [[0, 1], [2, 3], [4], [5, 6, 7]] = [1, 0, 3, 2, 4, 7, 6, 5] := rfl
  have step48 : afterEvent [[0], [1, 2, 3], [4], [5, 6, 7]] = [0, 3, 2, 1, 4, 7, 6, 5] := rfl
  have step49 : afterEvent [[0, 1, 2, 3], [4], [5, 6, 7]] = [3, 2, 1, 0, 4, 7, 6, 5] := rfl
  have step50 : afterEvent [[0], [1], [2], [3, 4], [5, 6, 7]] = [0, 1, 2, 4, 3, 7, 6, 5] := rfl
  have step51 : afterEvent [[0, 1, 2], [3, 4], [5, 6, 7]] = [2, 1, 0, 4, 3, 7, 6, 5] := rfl
  have step52 : afterEvent [[0], [1], [2, 3, 4], [5, 6, 7]] = [0, 1, 4, 3, 2, 7, 6, 5] := rfl
  have step53 : afterEvent [[0, 1], [2, 3, 4], [5, 6, 7]] = [1, 0, 4, 3, 2, 7, 6, 5] := rfl
  have step54 : afterEvent [[0], [1, 2, 3, 4], [5, 6, 7]] = [0, 4, 3, 2, 1, 7, 6, 5] := rfl
  have step55 : afterEvent [[0, 1, 2, 3, 4], [5, 6, 7]] = [4, 3, 2, 1, 0, 7, 6, 5] := rfl
  have step56 : afterEvent [[0, 1], [2], [3], [4, 5, 6, 7]] = [1, 0, 2, 3, 7, 6, 5, 4] := rfl
  have step57 : afterEvent [[0], [1, 2], [3], [4, 5, 6, 7]] = [0, 2, 1, 3, 7, 6, 5, 4] := rfl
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
  simp only [checked30, checked177, checked221, checked227, checked228, checked234, checked261, checked262, checked432, checked438, checked439, checked440, checked441, checked548, checked660, checked800, checked801, checked802, checked803, checked804, checked810, checked811, checked812, checked813, checked814, checked815, checked816, checked817, checked818, checked819, checked863, checked932, checked997, checked1004, checked1005, checked1006, checked1018, checked1019, checked1029, checked1063, checked1064, checked1068, checked1069, checked1070, checked1071, checked1086, checked1087, checked1088, checked1089, checked1090, checked1107, checked1108, checked1109, checked1110, checked1111, checked1112, checked1119, checked1123, checked1124, checked1131, checked1132, checked1133, checked1134, checked1135, checked1136, checked1137, checked1138, checked1139, checked1140, checked1141, out1142, List.append_assoc]

end MarkedDeterminantCoverage4
