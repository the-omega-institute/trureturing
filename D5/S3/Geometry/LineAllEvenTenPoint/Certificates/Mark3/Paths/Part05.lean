/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/Paths/Part05
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/Paths/Part05.checked918
   digest: Combine exact sweep branches for mark 3. -/
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.Paths.Part04

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage3

set_option maxRecDepth 200000
set_option maxHeartbeats 0

attribute [local irreducible] fastSearch

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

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

end MarkedDeterminantCoverage3
