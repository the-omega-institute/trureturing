/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/TermPaths/Part06
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/TermPaths/Part06.checked1192
   digest: Combine exact sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.TermPaths.Part05

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

def out1192 : List Schedule := [] ++ (out1020.map ([[0], [1, 2, 4], [3], [6], [5], [7]] :: ·) ++
  out1043.map ([[0], [1, 2], [4], [3, 6], [5], [7]] :: ·) ++
  out1132.map ([[0], [1], [2, 4], [3, 6], [5], [7]] :: ·) ++
  out1133.map ([[0, 1, 2, 4], [3, 6], [5], [7]] :: ·) ++
  out797.map ([[0], [1, 2], [4], [3], [6], [5, 7]] :: ·) ++
  out1145.map ([[0], [1], [2, 4], [3], [6], [5, 7]] :: ·) ++
  out1146.map ([[0, 1, 2, 4], [3], [6], [5, 7]] :: ·) ++
  out1187.map ([[0], [1], [2], [4], [3, 6], [5, 7]] :: ·) ++
  out1188.map ([[0, 1, 2], [4], [3, 6], [5, 7]] :: ·) ++
  out1189.map ([[0, 1], [2, 4], [3, 6], [5, 7]] :: ·) ++
  out1190.map ([[0], [1, 2, 4], [3, 6], [5, 7]] :: ·) ++
  out1191.map ([[0, 1, 2, 4], [3, 6], [5, 7]] :: ·) ++ [])

theorem checked1192 : fastSearch 0 13 [0, 1, 2, 4, 3, 6, 5, 7] = out1192 :=
  (fastSearch_step 0 12 [0, 1, 2, 4, 3, 6, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 2, 4, 3, 6, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 12 (afterEvent e)).map (e :: ·)) next1192).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 4], [3], [6], [5], [7]] :: ·)) checked1020)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2], [4], [3, 6], [5], [7]] :: ·)) checked1043)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 4], [3, 6], [5], [7]] :: ·)) checked1132)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 4], [3, 6], [5], [7]] :: ·)) checked1133)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2], [4], [3], [6], [5, 7]] :: ·)) checked797)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 4], [3], [6], [5, 7]] :: ·)) checked1145)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 4], [3], [6], [5, 7]] :: ·)) checked1146)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2], [4], [3, 6], [5, 7]] :: ·)) checked1187)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [4], [3, 6], [5, 7]] :: ·)) checked1188)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2, 4], [3, 6], [5, 7]] :: ·)) checked1189)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 4], [3, 6], [5, 7]] :: ·)) checked1190)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 4], [3, 6], [5, 7]] :: ·)) checked1191)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out1205 : List Schedule := [] ++ (out1195.map ([[0], [2, 6], [1, 5], [3], [4], [7]] :: ·) ++
  out755.map ([[0], [2, 6], [1], [5], [3, 4], [7]] :: ·) ++
  out1196.map ([[0], [2], [6], [1, 5], [3, 4], [7]] :: ·) ++
  out1197.map ([[0, 2, 6], [1, 5], [3, 4], [7]] :: ·) ++
  out1198.map ([[0], [2, 6], [1], [5], [3], [4, 7]] :: ·) ++
  out376.map ([[0], [2], [6], [1, 5], [3], [4, 7]] :: ·) ++
  out1199.map ([[0, 2, 6], [1, 5], [3], [4, 7]] :: ·) ++
  out1200.map ([[0], [2], [6], [1], [5], [3, 4, 7]] :: ·) ++
  out1201.map ([[0, 2], [6], [1], [5], [3, 4, 7]] :: ·) ++
  out1202.map ([[0, 2, 6], [1], [5], [3, 4, 7]] :: ·) ++
  out1203.map ([[0], [2, 6], [1, 5], [3, 4, 7]] :: ·) ++
  out1204.map ([[0, 2, 6], [1, 5], [3, 4, 7]] :: ·) ++ [])

theorem checked1205 : fastSearch 0 11 [0, 2, 6, 1, 5, 3, 4, 7] = out1205 :=
  (fastSearch_step 0 10 [0, 2, 6, 1, 5, 3, 4, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 6, 1, 5, 3, 4, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next1205).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 6], [1, 5], [3], [4], [7]] :: ·)) checked1195)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 6], [1], [5], [3, 4], [7]] :: ·)) checked755)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [6], [1, 5], [3, 4], [7]] :: ·)) checked1196)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 6], [1, 5], [3, 4], [7]] :: ·)) checked1197)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 6], [1], [5], [3], [4, 7]] :: ·)) checked1198)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [6], [1, 5], [3], [4, 7]] :: ·)) checked376)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 6], [1, 5], [3], [4, 7]] :: ·)) checked1199)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [6], [1], [5], [3, 4, 7]] :: ·)) checked1200)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [6], [1], [5], [3, 4, 7]] :: ·)) checked1201)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 6], [1], [5], [3, 4, 7]] :: ·)) checked1202)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 6], [1, 5], [3, 4, 7]] :: ·)) checked1203)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 6], [1, 5], [3, 4, 7]] :: ·)) checked1204)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out1209 : List Schedule := [] ++ (out1205.map ([[0], [2], [1, 6], [3, 5], [4], [7]] :: ·) ++
  out1206.map ([[0], [2], [1, 6], [3], [5], [4, 7]] :: ·) ++
  out1207.map ([[0], [2], [1], [6], [3, 5], [4, 7]] :: ·) ++
  out1208.map ([[0, 2], [1, 6], [3, 5], [4, 7]] :: ·) ++ [])

theorem checked1209 : fastSearch 0 12 [0, 2, 1, 6, 3, 5, 4, 7] = out1209 :=
  (fastSearch_step 0 11 [0, 2, 1, 6, 3, 5, 4, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 1, 6, 3, 5, 4, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 11 (afterEvent e)).map (e :: ·)) next1209).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 6], [3, 5], [4], [7]] :: ·)) checked1205)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 6], [3], [5], [4, 7]] :: ·)) checked1206)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1], [6], [3, 5], [4, 7]] :: ·)) checked1207)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1, 6], [3, 5], [4, 7]] :: ·)) checked1208)
      (rfl : ([] : List Schedule) = [])))))))

def out1214 : List Schedule := [] ++ (out1210.map ([[0], [1, 6], [3], [2, 5], [4], [7]] :: ·) ++
  out1211.map ([[0], [1, 6], [3], [2], [5], [4, 7]] :: ·) ++
  out1212.map ([[0], [1], [6], [3], [2, 5], [4, 7]] :: ·) ++
  out1213.map ([[0, 1, 6], [3], [2, 5], [4, 7]] :: ·) ++ [])

theorem checked1214 : fastSearch 0 12 [0, 1, 6, 3, 2, 5, 4, 7] = out1214 :=
  (fastSearch_step 0 11 [0, 1, 6, 3, 2, 5, 4, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 6, 3, 2, 5, 4, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 11 (afterEvent e)).map (e :: ·)) next1214).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 6], [3], [2, 5], [4], [7]] :: ·)) checked1210)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 6], [3], [2], [5], [4, 7]] :: ·)) checked1211)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [6], [3], [2, 5], [4, 7]] :: ·)) checked1212)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 6], [3], [2, 5], [4, 7]] :: ·)) checked1213)
      (rfl : ([] : List Schedule) = [])))))))

def out1220 : List Schedule := [] ++ (out1217.map ([[0], [2], [1, 3, 6], [5], [7], [4]] :: ·) ++
  out1218.map ([[0, 2], [1, 3, 6], [5], [7], [4]] :: ·) ++
  out748.map ([[0], [2], [1, 3], [6], [5, 7], [4]] :: ·) ++
  out1219.map ([[0], [2], [1], [3, 6], [5, 7], [4]] :: ·) ++ [])

theorem checked1220 : fastSearch 0 12 [0, 2, 1, 3, 6, 5, 7, 4] = out1220 :=
  (fastSearch_step 0 11 [0, 2, 1, 3, 6, 5, 7, 4]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 1, 3, 6, 5, 7, 4] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 11 (afterEvent e)).map (e :: ·)) next1220).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 3, 6], [5], [7], [4]] :: ·)) checked1217)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1, 3, 6], [5], [7], [4]] :: ·)) checked1218)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 3], [6], [5, 7], [4]] :: ·)) checked748)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1], [3, 6], [5, 7], [4]] :: ·)) checked1219)
      (rfl : ([] : List Schedule) = [])))))))

def out1224 : List Schedule := [] ++ (out1221.map ([[0], [1, 3], [2, 6], [5], [7], [4]] :: ·) ++
  out922.map ([[0], [1, 3], [2], [6], [5, 7], [4]] :: ·) ++
  out1222.map ([[0], [1], [3], [2, 6], [5, 7], [4]] :: ·) ++
  out1223.map ([[0, 1, 3], [2, 6], [5, 7], [4]] :: ·) ++ [])

theorem checked1224 : fastSearch 0 12 [0, 1, 3, 2, 6, 5, 7, 4] = out1224 :=
  (fastSearch_step 0 11 [0, 1, 3, 2, 6, 5, 7, 4]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 3, 2, 6, 5, 7, 4] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 11 (afterEvent e)).map (e :: ·)) next1224).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3], [2, 6], [5], [7], [4]] :: ·)) checked1221)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3], [2], [6], [5, 7], [4]] :: ·)) checked922)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3], [2, 6], [5, 7], [4]] :: ·)) checked1222)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [2, 6], [5, 7], [4]] :: ·)) checked1223)
      (rfl : ([] : List Schedule) = [])))))))

def out1231 : List Schedule := [] ++ (out1227.map ([[0], [1, 6], [2, 5], [3], [7], [4]] :: ·) ++
  out1228.map ([[0], [1, 6], [2], [5], [3, 7], [4]] :: ·) ++
  out1229.map ([[0], [1], [6], [2, 5], [3, 7], [4]] :: ·) ++
  out1230.map ([[0, 1, 6], [2, 5], [3, 7], [4]] :: ·) ++ [])

theorem checked1231 : fastSearch 0 11 [0, 1, 6, 2, 5, 3, 7, 4] = out1231 :=
  (fastSearch_step 0 10 [0, 1, 6, 2, 5, 3, 7, 4]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 6, 2, 5, 3, 7, 4] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next1231).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 6], [2, 5], [3], [7], [4]] :: ·)) checked1227)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 6], [2], [5], [3, 7], [4]] :: ·)) checked1228)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [6], [2, 5], [3, 7], [4]] :: ·)) checked1229)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 6], [2, 5], [3, 7], [4]] :: ·)) checked1230)
      (rfl : ([] : List Schedule) = [])))))))

def out1240 : List Schedule := [] ++ (out1226.map ([[0], [1, 2, 6], [3], [5], [7], [4]] :: ·) ++
  out1207.map ([[0], [1, 2], [6], [3, 5], [7], [4]] :: ·) ++
  out1231.map ([[0], [1], [2, 6], [3, 5], [7], [4]] :: ·) ++
  out1232.map ([[0, 1, 2, 6], [3, 5], [7], [4]] :: ·) ++
  out1219.map ([[0], [1, 2], [6], [3], [5, 7], [4]] :: ·) ++
  out1233.map ([[0], [1], [2, 6], [3], [5, 7], [4]] :: ·) ++
  out1234.map ([[0, 1, 2, 6], [3], [5, 7], [4]] :: ·) ++
  out1235.map ([[0], [1], [2], [6], [3, 5, 7], [4]] :: ·) ++
  out1236.map ([[0, 1], [2], [6], [3, 5, 7], [4]] :: ·) ++
  out1237.map ([[0, 1, 2], [6], [3, 5, 7], [4]] :: ·) ++
  out1238.map ([[0], [1, 2, 6], [3, 5, 7], [4]] :: ·) ++
  out1239.map ([[0, 1, 2, 6], [3, 5, 7], [4]] :: ·) ++ [])

theorem checked1240 : fastSearch 0 12 [0, 1, 2, 6, 3, 5, 7, 4] = out1240 :=
  (fastSearch_step 0 11 [0, 1, 2, 6, 3, 5, 7, 4]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 2, 6, 3, 5, 7, 4] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 11 (afterEvent e)).map (e :: ·)) next1240).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 6], [3], [5], [7], [4]] :: ·)) checked1226)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2], [6], [3, 5], [7], [4]] :: ·)) checked1207)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 6], [3, 5], [7], [4]] :: ·)) checked1231)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 6], [3, 5], [7], [4]] :: ·)) checked1232)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2], [6], [3], [5, 7], [4]] :: ·)) checked1219)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 6], [3], [5, 7], [4]] :: ·)) checked1233)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 6], [3], [5, 7], [4]] :: ·)) checked1234)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2], [6], [3, 5, 7], [4]] :: ·)) checked1235)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2], [6], [3, 5, 7], [4]] :: ·)) checked1236)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [6], [3, 5, 7], [4]] :: ·)) checked1237)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 6], [3, 5, 7], [4]] :: ·)) checked1238)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 6], [3, 5, 7], [4]] :: ·)) checked1239)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out1243 : List Schedule := [] ++ (out23.map ([[0], [1, 2, 3], [6], [5], [4], [7]] :: ·) ++
  out1209.map ([[0], [1, 2], [3, 6], [5], [4], [7]] :: ·) ++
  out1214.map ([[0], [1], [2, 3, 6], [5], [4], [7]] :: ·) ++
  out1215.map ([[0, 1], [2, 3, 6], [5], [4], [7]] :: ·) ++
  out1216.map ([[0, 1, 2, 3, 6], [5], [4], [7]] :: ·) ++
  out1220.map ([[0], [1, 2], [3], [6], [5], [4, 7]] :: ·) ++
  out1224.map ([[0], [1], [2, 3], [6], [5], [4, 7]] :: ·) ++
  out1225.map ([[0, 1, 2, 3], [6], [5], [4, 7]] :: ·) ++
  out1240.map ([[0], [1], [2], [3, 6], [5], [4, 7]] :: ·) ++
  out1241.map ([[0, 1, 2], [3, 6], [5], [4, 7]] :: ·) ++
  out1242.map ([[0, 1, 2, 3, 6], [5], [4, 7]] :: ·) ++ [])

theorem checked1243 : fastSearch 0 13 [0, 1, 2, 3, 6, 5, 4, 7] = out1243 :=
  (fastSearch_step 0 12 [0, 1, 2, 3, 6, 5, 4, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 2, 3, 6, 5, 4, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 12 (afterEvent e)).map (e :: ·)) next1243).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 3], [6], [5], [4], [7]] :: ·)) checked23)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2], [3, 6], [5], [4], [7]] :: ·)) checked1209)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 3, 6], [5], [4], [7]] :: ·)) checked1214)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2, 3, 6], [5], [4], [7]] :: ·)) checked1215)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3, 6], [5], [4], [7]] :: ·)) checked1216)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2], [3], [6], [5], [4, 7]] :: ·)) checked1220)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 3], [6], [5], [4, 7]] :: ·)) checked1224)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3], [6], [5], [4, 7]] :: ·)) checked1225)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2], [3, 6], [5], [4, 7]] :: ·)) checked1240)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [3, 6], [5], [4, 7]] :: ·)) checked1241)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 3, 6], [5], [4, 7]] :: ·)) checked1242)
      (rfl : ([] : List Schedule) = []))))))))))))))

def out1259 : List Schedule := [] ++ (out1254.map ([[0], [2, 4], [3], [1, 5], [7], [6]] :: ·) ++
  out1255.map ([[0], [2, 4], [3], [1], [5, 7], [6]] :: ·) ++
  out1256.map ([[0], [2], [4], [3], [1, 5, 7], [6]] :: ·) ++
  out1257.map ([[0, 2], [4], [3], [1, 5, 7], [6]] :: ·) ++
  out1258.map ([[0, 2, 4], [3], [1, 5, 7], [6]] :: ·) ++ [])

theorem checked1259 : fastSearch 0 12 [0, 2, 4, 3, 1, 5, 7, 6] = out1259 :=
  (fastSearch_step 0 11 [0, 2, 4, 3, 1, 5, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 4, 3, 1, 5, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 11 (afterEvent e)).map (e :: ·)) next1259).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 4], [3], [1, 5], [7], [6]] :: ·)) checked1254)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 4], [3], [1], [5, 7], [6]] :: ·)) checked1255)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [4], [3], [1, 5, 7], [6]] :: ·)) checked1256)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [4], [3], [1, 5, 7], [6]] :: ·)) checked1257)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 4], [3], [1, 5, 7], [6]] :: ·)) checked1258)
      (rfl : ([] : List Schedule) = []))))))))

def out1266 : List Schedule := [] ++ (out1263.map ([[0], [3], [2, 4], [1, 7], [5], [6]] :: ·) ++
  out873.map ([[0], [3], [2, 4], [1], [7], [5, 6]] :: ·) ++
  out1264.map ([[0], [3], [2], [4], [1, 7], [5, 6]] :: ·) ++
  out1265.map ([[0, 3], [2, 4], [1, 7], [5, 6]] :: ·) ++ [])

theorem checked1266 : fastSearch 0 11 [0, 3, 2, 4, 1, 7, 5, 6] = out1266 :=
  (fastSearch_step 0 10 [0, 3, 2, 4, 1, 7, 5, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 3, 2, 4, 1, 7, 5, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next1266).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [2, 4], [1, 7], [5], [6]] :: ·)) checked1263)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [2, 4], [1], [7], [5, 6]] :: ·)) checked873)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [2], [4], [1, 7], [5, 6]] :: ·)) checked1264)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [2, 4], [1, 7], [5, 6]] :: ·)) checked1265)
      (rfl : ([] : List Schedule) = [])))))))

def out1270 : List Schedule := [] ++ (out1267.map ([[0], [3], [2], [1, 7], [4, 5], [6]] :: ·) ++
  out1268.map ([[0], [3], [2], [1, 7], [4], [5, 6]] :: ·) ++
  out1269.map ([[0], [3], [2], [1], [7], [4, 5, 6]] :: ·) ++
  out974.map ([[0, 3], [2], [1], [7], [4, 5, 6]] :: ·) ++ [])

theorem checked1270 : fastSearch 0 11 [0, 3, 2, 1, 7, 4, 5, 6] = out1270 :=
  (fastSearch_step 0 10 [0, 3, 2, 1, 7, 4, 5, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 3, 2, 1, 7, 4, 5, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next1270).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [2], [1, 7], [4, 5], [6]] :: ·)) checked1267)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [2], [1, 7], [4], [5, 6]] :: ·)) checked1268)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [2], [1], [7], [4, 5, 6]] :: ·)) checked1269)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [2], [1], [7], [4, 5, 6]] :: ·)) checked974)
      (rfl : ([] : List Schedule) = [])))))))

def out1283 : List Schedule := [] ++ (out1271.map ([[0], [2, 3, 7], [4], [1], [5], [6]] :: ·) ++
  out1272.map ([[0], [2, 3], [7], [4], [1, 5], [6]] :: ·) ++
  out1273.map ([[0], [2], [3, 7], [4], [1, 5], [6]] :: ·) ++
  out1274.map ([[0, 2, 3, 7], [4], [1, 5], [6]] :: ·) ++
  out1275.map ([[0], [2, 3], [7], [4], [1], [5, 6]] :: ·) ++
  out1276.map ([[0], [2], [3, 7], [4], [1], [5, 6]] :: ·) ++
  out1277.map ([[0, 2, 3, 7], [4], [1], [5, 6]] :: ·) ++
  out1278.map ([[0], [2], [3], [7], [4], [1, 5, 6]] :: ·) ++
  out1279.map ([[0, 2], [3], [7], [4], [1, 5, 6]] :: ·) ++
  out1280.map ([[0, 2, 3], [7], [4], [1, 5, 6]] :: ·) ++
  out1281.map ([[0], [2, 3, 7], [4], [1, 5, 6]] :: ·) ++
  out1282.map ([[0, 2, 3, 7], [4], [1, 5, 6]] :: ·) ++ [])

theorem checked1283 : fastSearch 0 11 [0, 2, 3, 7, 4, 1, 5, 6] = out1283 :=
  (fastSearch_step 0 10 [0, 2, 3, 7, 4, 1, 5, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 3, 7, 4, 1, 5, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next1283).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 3, 7], [4], [1], [5], [6]] :: ·)) checked1271)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 3], [7], [4], [1, 5], [6]] :: ·)) checked1272)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [3, 7], [4], [1, 5], [6]] :: ·)) checked1273)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 3, 7], [4], [1, 5], [6]] :: ·)) checked1274)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 3], [7], [4], [1], [5, 6]] :: ·)) checked1275)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [3, 7], [4], [1], [5, 6]] :: ·)) checked1276)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 3, 7], [4], [1], [5, 6]] :: ·)) checked1277)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [3], [7], [4], [1, 5, 6]] :: ·)) checked1278)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [3], [7], [4], [1, 5, 6]] :: ·)) checked1279)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 3], [7], [4], [1, 5, 6]] :: ·)) checked1280)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 3, 7], [4], [1, 5, 6]] :: ·)) checked1281)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 3, 7], [4], [1, 5, 6]] :: ·)) checked1282)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out1288 : List Schedule := [] ++ (out1268.map ([[0], [2, 3], [1, 7], [4], [6], [5]] :: ·) ++
  out800.map ([[0], [2, 3], [1], [7], [4, 6], [5]] :: ·) ++
  out1286.map ([[0], [2], [3], [1, 7], [4, 6], [5]] :: ·) ++
  out1287.map ([[0, 2, 3], [1, 7], [4, 6], [5]] :: ·) ++ [])

theorem checked1288 : fastSearch 0 11 [0, 2, 3, 1, 7, 4, 6, 5] = out1288 :=
  (fastSearch_step 0 10 [0, 2, 3, 1, 7, 4, 6, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 3, 1, 7, 4, 6, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next1288).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 3], [1, 7], [4], [6], [5]] :: ·)) checked1268)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 3], [1], [7], [4, 6], [5]] :: ·)) checked800)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [3], [1, 7], [4, 6], [5]] :: ·)) checked1286)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 3], [1, 7], [4, 6], [5]] :: ·)) checked1287)
      (rfl : ([] : List Schedule) = [])))))))

def out1292 : List Schedule := [] ++ (out1266.map ([[0], [2, 3], [1, 4], [7], [5], [6]] :: ·) ++
  out1270.map ([[0], [2, 3], [1], [4, 7], [5], [6]] :: ·) ++
  out1283.map ([[0], [2], [3], [1, 4, 7], [5], [6]] :: ·) ++
  out1284.map ([[0, 2], [3], [1, 4, 7], [5], [6]] :: ·) ++
  out1285.map ([[0, 2, 3], [1, 4, 7], [5], [6]] :: ·) ++
  out785.map ([[0], [2, 3], [1], [4], [7], [5, 6]] :: ·) ++
  out786.map ([[0], [2], [3], [1, 4], [7], [5, 6]] :: ·) ++
  out787.map ([[0, 2, 3], [1, 4], [7], [5, 6]] :: ·) ++
  out1288.map ([[0], [2], [3], [1], [4, 7], [5, 6]] :: ·) ++
  out1289.map ([[0, 2, 3], [1], [4, 7], [5, 6]] :: ·) ++
  out1290.map ([[0], [2, 3], [1, 4, 7], [5, 6]] :: ·) ++
  out1291.map ([[0, 2, 3], [1, 4, 7], [5, 6]] :: ·) ++ [])

theorem checked1292 : fastSearch 0 12 [0, 2, 3, 1, 4, 7, 5, 6] = out1292 :=
  (fastSearch_step 0 11 [0, 2, 3, 1, 4, 7, 5, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 3, 1, 4, 7, 5, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 11 (afterEvent e)).map (e :: ·)) next1292).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 3], [1, 4], [7], [5], [6]] :: ·)) checked1266)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 3], [1], [4, 7], [5], [6]] :: ·)) checked1270)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [3], [1, 4, 7], [5], [6]] :: ·)) checked1283)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [3], [1, 4, 7], [5], [6]] :: ·)) checked1284)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 3], [1, 4, 7], [5], [6]] :: ·)) checked1285)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 3], [1], [4], [7], [5, 6]] :: ·)) checked785)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [3], [1, 4], [7], [5, 6]] :: ·)) checked786)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 3], [1, 4], [7], [5, 6]] :: ·)) checked787)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [3], [1], [4, 7], [5, 6]] :: ·)) checked1288)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 3], [1], [4, 7], [5, 6]] :: ·)) checked1289)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 3], [1, 4, 7], [5, 6]] :: ·)) checked1290)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 3], [1, 4, 7], [5, 6]] :: ·)) checked1291)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out1304 : List Schedule := [] ++ (out1293.map ([[0], [4], [2, 7], [1, 3], [5], [6]] :: ·) ++
  out1294.map ([[0], [4], [2, 7], [1], [3, 5], [6]] :: ·) ++
  out1295.map ([[0], [4], [2], [7], [1, 3, 5], [6]] :: ·) ++
  out1296.map ([[0, 4], [2], [7], [1, 3, 5], [6]] :: ·) ++
  out1297.map ([[0], [4], [2, 7], [1], [3], [5, 6]] :: ·) ++
  out1298.map ([[0], [4], [2], [7], [1, 3], [5, 6]] :: ·) ++
  out1299.map ([[0, 4], [2, 7], [1, 3], [5, 6]] :: ·) ++
  out1300.map ([[0], [4], [2], [7], [1], [3, 5, 6]] :: ·) ++
  out1301.map ([[0, 4], [2], [7], [1], [3, 5, 6]] :: ·) ++
  out1302.map ([[0, 4], [2], [7], [1, 3, 5, 6]] :: ·) ++
  out1303.map ([[0, 4], [2, 7], [1, 3, 5, 6]] :: ·) ++ [])

theorem checked1304 : fastSearch 0 10 [0, 4, 2, 7, 1, 3, 5, 6] = out1304 :=
  (fastSearch_step 0 9 [0, 4, 2, 7, 1, 3, 5, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 4, 2, 7, 1, 3, 5, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 9 (afterEvent e)).map (e :: ·)) next1304).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [2, 7], [1, 3], [5], [6]] :: ·)) checked1293)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [2, 7], [1], [3, 5], [6]] :: ·)) checked1294)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [2], [7], [1, 3, 5], [6]] :: ·)) checked1295)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [2], [7], [1, 3, 5], [6]] :: ·)) checked1296)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [2, 7], [1], [3], [5, 6]] :: ·)) checked1297)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [2], [7], [1, 3], [5, 6]] :: ·)) checked1298)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [2, 7], [1, 3], [5, 6]] :: ·)) checked1299)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [2], [7], [1], [3, 5, 6]] :: ·)) checked1300)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [2], [7], [1], [3, 5, 6]] :: ·)) checked1301)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [2], [7], [1, 3, 5, 6]] :: ·)) checked1302)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [2, 7], [1, 3, 5, 6]] :: ·)) checked1303)
      (rfl : ([] : List Schedule) = []))))))))))))))

def out1317 : List Schedule := [] ++ (out1305.map ([[0], [2, 4, 7], [1], [5], [3], [6]] :: ·) ++
  out1306.map ([[0], [2, 4], [7], [1, 5], [3], [6]] :: ·) ++
  out1307.map ([[0], [2], [4, 7], [1, 5], [3], [6]] :: ·) ++
  out1308.map ([[0, 2, 4, 7], [1, 5], [3], [6]] :: ·) ++
  out1309.map ([[0], [2, 4], [7], [1], [5], [3, 6]] :: ·) ++
  out1310.map ([[0], [2], [4, 7], [1], [5], [3, 6]] :: ·) ++
  out1311.map ([[0, 2, 4, 7], [1], [5], [3, 6]] :: ·) ++
  out1312.map ([[0], [2], [4], [7], [1, 5], [3, 6]] :: ·) ++
  out1313.map ([[0, 2, 4], [7], [1, 5], [3, 6]] :: ·) ++
  out1314.map ([[0, 2], [4, 7], [1, 5], [3, 6]] :: ·) ++
  out1315.map ([[0], [2, 4, 7], [1, 5], [3, 6]] :: ·) ++
  out1316.map ([[0, 2, 4, 7], [1, 5], [3, 6]] :: ·) ++ [])

theorem checked1317 : fastSearch 0 10 [0, 2, 4, 7, 1, 5, 3, 6] = out1317 :=
  (fastSearch_step 0 9 [0, 2, 4, 7, 1, 5, 3, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 4, 7, 1, 5, 3, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 9 (afterEvent e)).map (e :: ·)) next1317).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 4, 7], [1], [5], [3], [6]] :: ·)) checked1305)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 4], [7], [1, 5], [3], [6]] :: ·)) checked1306)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [4, 7], [1, 5], [3], [6]] :: ·)) checked1307)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 4, 7], [1, 5], [3], [6]] :: ·)) checked1308)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 4], [7], [1], [5], [3, 6]] :: ·)) checked1309)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [4, 7], [1], [5], [3, 6]] :: ·)) checked1310)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 4, 7], [1], [5], [3, 6]] :: ·)) checked1311)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [4], [7], [1, 5], [3, 6]] :: ·)) checked1312)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 4], [7], [1, 5], [3, 6]] :: ·)) checked1313)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [4, 7], [1, 5], [3, 6]] :: ·)) checked1314)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 4, 7], [1, 5], [3, 6]] :: ·)) checked1315)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 4, 7], [1, 5], [3, 6]] :: ·)) checked1316)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out1326 : List Schedule := [] ++ (out1304.map ([[0], [2, 4], [1, 7], [3], [5], [6]] :: ·) ++
  out186.map ([[0], [2, 4], [1], [7], [3, 5], [6]] :: ·) ++
  out1317.map ([[0], [2], [4], [1, 7], [3, 5], [6]] :: ·) ++
  out1318.map ([[0, 2, 4], [1, 7], [3, 5], [6]] :: ·) ++
  out1319.map ([[0], [2, 4], [1], [7], [3], [5, 6]] :: ·) ++
  out1320.map ([[0], [2], [4], [1, 7], [3], [5, 6]] :: ·) ++
  out1321.map ([[0, 2, 4], [1, 7], [3], [5, 6]] :: ·) ++
  out1322.map ([[0], [2], [4], [1], [7], [3, 5, 6]] :: ·) ++
  out1158.map ([[0, 2], [4], [1], [7], [3, 5, 6]] :: ·) ++
  out1323.map ([[0, 2, 4], [1], [7], [3, 5, 6]] :: ·) ++
  out1324.map ([[0], [2, 4], [1, 7], [3, 5, 6]] :: ·) ++
  out1325.map ([[0, 2, 4], [1, 7], [3, 5, 6]] :: ·) ++ [])

theorem checked1326 : fastSearch 0 11 [0, 2, 4, 1, 7, 3, 5, 6] = out1326 :=
  (fastSearch_step 0 10 [0, 2, 4, 1, 7, 3, 5, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 4, 1, 7, 3, 5, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next1326).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 4], [1, 7], [3], [5], [6]] :: ·)) checked1304)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 4], [1], [7], [3, 5], [6]] :: ·)) checked186)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [4], [1, 7], [3, 5], [6]] :: ·)) checked1317)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 4], [1, 7], [3, 5], [6]] :: ·)) checked1318)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 4], [1], [7], [3], [5, 6]] :: ·)) checked1319)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [4], [1, 7], [3], [5, 6]] :: ·)) checked1320)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 4], [1, 7], [3], [5, 6]] :: ·)) checked1321)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [4], [1], [7], [3, 5, 6]] :: ·)) checked1322)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [4], [1], [7], [3, 5, 6]] :: ·)) checked1158)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 4], [1], [7], [3, 5, 6]] :: ·)) checked1323)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 4], [1, 7], [3, 5, 6]] :: ·)) checked1324)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 4], [1, 7], [3, 5, 6]] :: ·)) checked1325)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out1330 : List Schedule := [] ++ (out1327.map ([[0], [2], [1, 4, 7], [3], [6], [5]] :: ·) ++
  out1328.map ([[0, 2], [1, 4, 7], [3], [6], [5]] :: ·) ++
  out1151.map ([[0], [2], [1, 4], [7], [3, 6], [5]] :: ·) ++
  out1329.map ([[0], [2], [1], [4, 7], [3, 6], [5]] :: ·) ++ [])

theorem checked1330 : fastSearch 0 11 [0, 2, 1, 4, 7, 3, 6, 5] = out1330 :=
  (fastSearch_step 0 10 [0, 2, 1, 4, 7, 3, 6, 5]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 1, 4, 7, 3, 6, 5] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next1330).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 4, 7], [3], [6], [5]] :: ·)) checked1327)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1, 4, 7], [3], [6], [5]] :: ·)) checked1328)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 4], [7], [3, 6], [5]] :: ·)) checked1151)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1], [4, 7], [3, 6], [5]] :: ·)) checked1329)
      (rfl : ([] : List Schedule) = [])))))))

def out1332 : List Schedule := [] ++ (out1326.map ([[0], [2], [1, 4], [3, 7], [5], [6]] :: ·) ++
  out794.map ([[0], [2], [1, 4], [3], [7], [5, 6]] :: ·) ++
  out1330.map ([[0], [2], [1], [4], [3, 7], [5, 6]] :: ·) ++
  out1331.map ([[0, 2], [1, 4], [3, 7], [5, 6]] :: ·) ++ [])

theorem checked1332 : fastSearch 0 12 [0, 2, 1, 4, 3, 7, 5, 6] = out1332 :=
  (fastSearch_step 0 11 [0, 2, 1, 4, 3, 7, 5, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 1, 4, 3, 7, 5, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 11 (afterEvent e)).map (e :: ·)) next1332).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 4], [3, 7], [5], [6]] :: ·)) checked1326)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 4], [3], [7], [5, 6]] :: ·)) checked794)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1], [4], [3, 7], [5, 6]] :: ·)) checked1330)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1, 4], [3, 7], [5, 6]] :: ·)) checked1331)
      (rfl : ([] : List Schedule) = [])))))))

def out1337 : List Schedule := [] ++ (out1333.map ([[0], [2], [1, 3, 7], [5], [4], [6]] :: ·) ++
  out1334.map ([[0, 2], [1, 3, 7], [5], [4], [6]] :: ·) ++
  out1335.map ([[0], [2], [1, 3], [7], [5], [4, 6]] :: ·) ++
  out1336.map ([[0], [2], [1], [3, 7], [5], [4, 6]] :: ·) ++ [])

theorem checked1337 : fastSearch 0 12 [0, 2, 1, 3, 7, 5, 4, 6] = out1337 :=
  (fastSearch_step 0 11 [0, 2, 1, 3, 7, 5, 4, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 1, 3, 7, 5, 4, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 11 (afterEvent e)).map (e :: ·)) next1337).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 3, 7], [5], [4], [6]] :: ·)) checked1333)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1, 3, 7], [5], [4], [6]] :: ·)) checked1334)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 3], [7], [5], [4, 6]] :: ·)) checked1335)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1], [3, 7], [5], [4, 6]] :: ·)) checked1336)
      (rfl : ([] : List Schedule) = [])))))))

def out1342 : List Schedule := [] ++ (out1259.map ([[0], [2], [1, 3, 4], [5], [7], [6]] :: ·) ++
  out1260.map ([[0, 2], [1, 3, 4], [5], [7], [6]] :: ·) ++
  out423.map ([[0], [2], [1, 3], [4, 5], [7], [6]] :: ·) ++
  out671.map ([[0], [2], [1], [3, 4, 5], [7], [6]] :: ·) ++
  out1261.map ([[0, 2], [1], [3, 4, 5], [7], [6]] :: ·) ++
  out1262.map ([[0, 2], [1, 3, 4, 5], [7], [6]] :: ·) ++
  out1292.map ([[0], [2], [1, 3], [4], [5, 7], [6]] :: ·) ++
  out1332.map ([[0], [2], [1], [3, 4], [5, 7], [6]] :: ·) ++
  out1337.map ([[0], [2], [1], [3], [4, 5, 7], [6]] :: ·) ++
  out1338.map ([[0, 2], [1], [3], [4, 5, 7], [6]] :: ·) ++
  out1339.map ([[0, 2], [1], [3, 4, 5, 7], [6]] :: ·) ++
  out1340.map ([[0], [2], [1, 3, 4, 5, 7], [6]] :: ·) ++
  out1341.map ([[0, 2], [1, 3, 4, 5, 7], [6]] :: ·) ++ [])

theorem checked1342 : fastSearch 0 13 [0, 2, 1, 3, 4, 5, 7, 6] = out1342 :=
  (fastSearch_step 0 12 [0, 2, 1, 3, 4, 5, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 1, 3, 4, 5, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 12 (afterEvent e)).map (e :: ·)) next1342).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 3, 4], [5], [7], [6]] :: ·)) checked1259)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1, 3, 4], [5], [7], [6]] :: ·)) checked1260)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 3], [4, 5], [7], [6]] :: ·)) checked423)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1], [3, 4, 5], [7], [6]] :: ·)) checked671)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1], [3, 4, 5], [7], [6]] :: ·)) checked1261)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1, 3, 4, 5], [7], [6]] :: ·)) checked1262)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 3], [4], [5, 7], [6]] :: ·)) checked1292)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1], [3, 4], [5, 7], [6]] :: ·)) checked1332)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1], [3], [4, 5, 7], [6]] :: ·)) checked1337)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1], [3], [4, 5, 7], [6]] :: ·)) checked1338)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1], [3, 4, 5, 7], [6]] :: ·)) checked1339)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 3, 4, 5, 7], [6]] :: ·)) checked1340)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1, 3, 4, 5, 7], [6]] :: ·)) checked1341)
      (rfl : ([] : List Schedule) = []))))))))))))))))

def out1356 : List Schedule := [] ++ (out1345.map ([[0], [3, 4, 5], [1], [7], [2], [6]] :: ·) ++
  out1346.map ([[0], [3, 4], [5], [1, 7], [2], [6]] :: ·) ++
  out1347.map ([[0], [3], [4, 5], [1, 7], [2], [6]] :: ·) ++
  out1348.map ([[0, 3, 4, 5], [1, 7], [2], [6]] :: ·) ++
  out1349.map ([[0], [3, 4], [5], [1], [7], [2, 6]] :: ·) ++
  out507.map ([[0], [3], [4, 5], [1], [7], [2, 6]] :: ·) ++
  out1350.map ([[0, 3, 4, 5], [1], [7], [2, 6]] :: ·) ++
  out1351.map ([[0], [3], [4], [5], [1, 7], [2, 6]] :: ·) ++
  out1352.map ([[0, 3, 4], [5], [1, 7], [2, 6]] :: ·) ++
  out1353.map ([[0, 3], [4, 5], [1, 7], [2, 6]] :: ·) ++
  out1354.map ([[0], [3, 4, 5], [1, 7], [2, 6]] :: ·) ++
  out1355.map ([[0, 3, 4, 5], [1, 7], [2, 6]] :: ·) ++ [])

theorem checked1356 : fastSearch 0 10 [0, 3, 4, 5, 1, 7, 2, 6] = out1356 :=
  (fastSearch_step 0 9 [0, 3, 4, 5, 1, 7, 2, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 3, 4, 5, 1, 7, 2, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 9 (afterEvent e)).map (e :: ·)) next1356).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 4, 5], [1], [7], [2], [6]] :: ·)) checked1345)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 4], [5], [1, 7], [2], [6]] :: ·)) checked1346)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [4, 5], [1, 7], [2], [6]] :: ·)) checked1347)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 4, 5], [1, 7], [2], [6]] :: ·)) checked1348)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 4], [5], [1], [7], [2, 6]] :: ·)) checked1349)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [4, 5], [1], [7], [2, 6]] :: ·)) checked507)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 4, 5], [1], [7], [2, 6]] :: ·)) checked1350)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [4], [5], [1, 7], [2, 6]] :: ·)) checked1351)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 4], [5], [1, 7], [2, 6]] :: ·)) checked1352)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [4, 5], [1, 7], [2, 6]] :: ·)) checked1353)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 4, 5], [1, 7], [2, 6]] :: ·)) checked1354)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 4, 5], [1, 7], [2, 6]] :: ·)) checked1355)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out1358 : List Schedule := [] ++ (out1343.map ([[0], [3, 4], [1, 5], [2], [7], [6]] :: ·) ++
  out1344.map ([[0], [3, 4], [1], [5], [2, 7], [6]] :: ·) ++
  out1356.map ([[0], [3], [4], [1, 5], [2, 7], [6]] :: ·) ++
  out1357.map ([[0, 3, 4], [1, 5], [2, 7], [6]] :: ·) ++ [])

theorem checked1358 : fastSearch 0 11 [0, 3, 4, 1, 5, 2, 7, 6] = out1358 :=
  (fastSearch_step 0 10 [0, 3, 4, 1, 5, 2, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 3, 4, 1, 5, 2, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next1358).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 4], [1, 5], [2], [7], [6]] :: ·)) checked1343)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 4], [1], [5], [2, 7], [6]] :: ·)) checked1344)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [4], [1, 5], [2, 7], [6]] :: ·)) checked1356)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 4], [1, 5], [2, 7], [6]] :: ·)) checked1357)
      (rfl : ([] : List Schedule) = [])))))))

def out1368 : List Schedule := [] ++ (out1359.map ([[0], [3, 4], [1, 2], [7], [5], [6]] :: ·) ++
  out1360.map ([[0], [3, 4], [1], [2, 7], [5], [6]] :: ·) ++
  out1361.map ([[0], [3], [4], [1, 2, 7], [5], [6]] :: ·) ++
  out1362.map ([[0, 3], [4], [1, 2, 7], [5], [6]] :: ·) ++
  out1363.map ([[0, 3, 4], [1, 2, 7], [5], [6]] :: ·) ++
  out872.map ([[0], [3, 4], [1], [2], [7], [5, 6]] :: ·) ++
  out873.map ([[0], [3], [4], [1, 2], [7], [5, 6]] :: ·) ++
  out874.map ([[0, 3, 4], [1, 2], [7], [5, 6]] :: ·) ++
  out1364.map ([[0], [3], [4], [1], [2, 7], [5, 6]] :: ·) ++
  out1365.map ([[0, 3, 4], [1], [2, 7], [5, 6]] :: ·) ++
  out1366.map ([[0], [3, 4], [1, 2, 7], [5, 6]] :: ·) ++
  out1367.map ([[0, 3, 4], [1, 2, 7], [5, 6]] :: ·) ++ [])

theorem checked1368 : fastSearch 0 11 [0, 3, 4, 1, 2, 7, 5, 6] = out1368 :=
  (fastSearch_step 0 10 [0, 3, 4, 1, 2, 7, 5, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 3, 4, 1, 2, 7, 5, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next1368).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 4], [1, 2], [7], [5], [6]] :: ·)) checked1359)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 4], [1], [2, 7], [5], [6]] :: ·)) checked1360)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [4], [1, 2, 7], [5], [6]] :: ·)) checked1361)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [4], [1, 2, 7], [5], [6]] :: ·)) checked1362)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 4], [1, 2, 7], [5], [6]] :: ·)) checked1363)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 4], [1], [2], [7], [5, 6]] :: ·)) checked872)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [4], [1, 2], [7], [5, 6]] :: ·)) checked873)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 4], [1, 2], [7], [5, 6]] :: ·)) checked874)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [4], [1], [2, 7], [5, 6]] :: ·)) checked1364)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 4], [1], [2, 7], [5, 6]] :: ·)) checked1365)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3, 4], [1, 2, 7], [5, 6]] :: ·)) checked1366)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3, 4], [1, 2, 7], [5, 6]] :: ·)) checked1367)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out1371 : List Schedule := [] ++ (out1358.map ([[0], [3], [1, 4], [2, 5], [7], [6]] :: ·) ++
  out1368.map ([[0], [3], [1, 4], [2], [5, 7], [6]] :: ·) ++
  out1369.map ([[0], [3], [1], [4], [2, 5, 7], [6]] :: ·) ++
  out1370.map ([[0, 3], [1], [4], [2, 5, 7], [6]] :: ·) ++ [])

theorem checked1371 : fastSearch 0 12 [0, 3, 1, 4, 2, 5, 7, 6] = out1371 :=
  (fastSearch_step 0 11 [0, 3, 1, 4, 2, 5, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 3, 1, 4, 2, 5, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 11 (afterEvent e)).map (e :: ·)) next1371).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1, 4], [2, 5], [7], [6]] :: ·)) checked1358)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1, 4], [2], [5, 7], [6]] :: ·)) checked1368)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1], [4], [2, 5, 7], [6]] :: ·)) checked1369)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1], [4], [2, 5, 7], [6]] :: ·)) checked1370)
      (rfl : ([] : List Schedule) = [])))))))

def out1375 : List Schedule := [] ++ (out495.map ([[0], [3], [1, 5], [4, 7], [2], [6]] :: ·) ++
  out453.map ([[0], [3], [1, 5], [4], [7], [2, 6]] :: ·) ++
  out1373.map ([[0], [3], [1], [5], [4, 7], [2, 6]] :: ·) ++
  out1374.map ([[0, 3], [1, 5], [4, 7], [2, 6]] :: ·) ++ [])

theorem checked1375 : fastSearch 0 11 [0, 3, 1, 5, 4, 7, 2, 6] = out1375 :=
  (fastSearch_step 0 10 [0, 3, 1, 5, 4, 7, 2, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 3, 1, 5, 4, 7, 2, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next1375).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1, 5], [4, 7], [2], [6]] :: ·)) checked495)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1, 5], [4], [7], [2, 6]] :: ·)) checked453)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1], [5], [4, 7], [2, 6]] :: ·)) checked1373)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1, 5], [4, 7], [2, 6]] :: ·)) checked1374)
      (rfl : ([] : List Schedule) = [])))))))

def out1387 : List Schedule := [] ++ (out1376.map ([[0], [1, 5], [3, 4], [7], [2], [6]] :: ·) ++
  out1377.map ([[0], [1, 5], [3], [4, 7], [2], [6]] :: ·) ++
  out1378.map ([[0], [1], [5], [3, 4, 7], [2], [6]] :: ·) ++
  out1379.map ([[0, 1], [5], [3, 4, 7], [2], [6]] :: ·) ++
  out1380.map ([[0, 1, 5], [3, 4, 7], [2], [6]] :: ·) ++
  out1381.map ([[0], [1, 5], [3], [4], [7], [2, 6]] :: ·) ++
  out252.map ([[0], [1], [5], [3, 4], [7], [2, 6]] :: ·) ++
  out1382.map ([[0, 1, 5], [3, 4], [7], [2, 6]] :: ·) ++
  out1383.map ([[0], [1], [5], [3], [4, 7], [2, 6]] :: ·) ++
  out1384.map ([[0, 1, 5], [3], [4, 7], [2, 6]] :: ·) ++
  out1385.map ([[0], [1, 5], [3, 4, 7], [2, 6]] :: ·) ++
  out1386.map ([[0, 1, 5], [3, 4, 7], [2, 6]] :: ·) ++ [])

theorem checked1387 : fastSearch 0 11 [0, 1, 5, 3, 4, 7, 2, 6] = out1387 :=
  (fastSearch_step 0 10 [0, 1, 5, 3, 4, 7, 2, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 5, 3, 4, 7, 2, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next1387).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 5], [3, 4], [7], [2], [6]] :: ·)) checked1376)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 5], [3], [4, 7], [2], [6]] :: ·)) checked1377)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [5], [3, 4, 7], [2], [6]] :: ·)) checked1378)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [5], [3, 4, 7], [2], [6]] :: ·)) checked1379)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 5], [3, 4, 7], [2], [6]] :: ·)) checked1380)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 5], [3], [4], [7], [2, 6]] :: ·)) checked1381)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [5], [3, 4], [7], [2, 6]] :: ·)) checked252)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 5], [3, 4], [7], [2, 6]] :: ·)) checked1382)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [5], [3], [4, 7], [2, 6]] :: ·)) checked1383)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 5], [3], [4, 7], [2, 6]] :: ·)) checked1384)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 5], [3, 4, 7], [2, 6]] :: ·)) checked1385)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 5], [3, 4, 7], [2, 6]] :: ·)) checked1386)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out1389 : List Schedule := [] ++ (out1372.map ([[0], [1, 3, 5], [4], [2], [7], [6]] :: ·) ++
  out1375.map ([[0], [1, 3], [5], [4], [2, 7], [6]] :: ·) ++
  out1387.map ([[0], [1], [3, 5], [4], [2, 7], [6]] :: ·) ++
  out1388.map ([[0, 1, 3, 5], [4], [2, 7], [6]] :: ·) ++ [])

theorem checked1389 : fastSearch 0 12 [0, 1, 3, 5, 4, 2, 7, 6] = out1389 :=
  (fastSearch_step 0 11 [0, 1, 3, 5, 4, 2, 7, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 3, 5, 4, 2, 7, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 11 (afterEvent e)).map (e :: ·)) next1389).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3, 5], [4], [2], [7], [6]] :: ·)) checked1372)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3], [5], [4], [2, 7], [6]] :: ·)) checked1375)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3, 5], [4], [2, 7], [6]] :: ·)) checked1387)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3, 5], [4], [2, 7], [6]] :: ·)) checked1388)
      (rfl : ([] : List Schedule) = [])))))))

def out1397 : List Schedule := [] ++ (out1393.map ([[0], [3], [1, 7], [4], [2, 5], [6]] :: ·) ++
  out1394.map ([[0], [3], [1, 7], [4], [2], [5, 6]] :: ·) ++
  out1395.map ([[0], [3], [1], [7], [4], [2, 5, 6]] :: ·) ++
  out1396.map ([[0, 3], [1], [7], [4], [2, 5, 6]] :: ·) ++ [])

theorem checked1397 : fastSearch 0 11 [0, 3, 1, 7, 4, 2, 5, 6] = out1397 :=
  (fastSearch_step 0 10 [0, 3, 1, 7, 4, 2, 5, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 3, 1, 7, 4, 2, 5, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next1397).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1, 7], [4], [2, 5], [6]] :: ·)) checked1393)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1, 7], [4], [2], [5, 6]] :: ·)) checked1394)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1], [7], [4], [2, 5, 6]] :: ·)) checked1395)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1], [7], [4], [2, 5, 6]] :: ·)) checked1396)
      (rfl : ([] : List Schedule) = [])))))))

def out1403 : List Schedule := [] ++ (out27.map ([[0], [3], [1, 2, 4], [7], [5], [6]] :: ·) ++
  out1392.map ([[0, 3], [1, 2, 4], [7], [5], [6]] :: ·) ++
  out1270.map ([[0], [3], [1, 2], [4, 7], [5], [6]] :: ·) ++
  out1397.map ([[0], [3], [1], [2, 4, 7], [5], [6]] :: ·) ++
  out1398.map ([[0, 3], [1], [2, 4, 7], [5], [6]] :: ·) ++
  out1399.map ([[0, 3], [1, 2, 4, 7], [5], [6]] :: ·) ++
  out785.map ([[0], [3], [1, 2], [4], [7], [5, 6]] :: ·) ++
  out945.map ([[0], [3], [1], [2, 4], [7], [5, 6]] :: ·) ++
  out1400.map ([[0], [3], [1], [2], [4, 7], [5, 6]] :: ·) ++
  out1401.map ([[0, 3], [1, 2], [4, 7], [5, 6]] :: ·) ++
  out1402.map ([[0, 3], [1, 2, 4, 7], [5, 6]] :: ·) ++ [])

theorem checked1403 : fastSearch 0 12 [0, 3, 1, 2, 4, 7, 5, 6] = out1403 :=
  (fastSearch_step 0 11 [0, 3, 1, 2, 4, 7, 5, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 3, 1, 2, 4, 7, 5, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 11 (afterEvent e)).map (e :: ·)) next1403).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1, 2, 4], [7], [5], [6]] :: ·)) checked27)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1, 2, 4], [7], [5], [6]] :: ·)) checked1392)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1, 2], [4, 7], [5], [6]] :: ·)) checked1270)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1], [2, 4, 7], [5], [6]] :: ·)) checked1397)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1], [2, 4, 7], [5], [6]] :: ·)) checked1398)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1, 2, 4, 7], [5], [6]] :: ·)) checked1399)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1, 2], [4], [7], [5, 6]] :: ·)) checked785)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1], [2, 4], [7], [5, 6]] :: ·)) checked945)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1], [2], [4, 7], [5, 6]] :: ·)) checked1400)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1, 2], [4, 7], [5, 6]] :: ·)) checked1401)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1, 2, 4, 7], [5, 6]] :: ·)) checked1402)
      (rfl : ([] : List Schedule) = []))))))))))))))

def out1413 : List Schedule := [] ++ (out1404.map ([[0], [3], [1, 4, 7], [2], [5], [6]] :: ·) ++
  out1405.map ([[0, 3], [1, 4, 7], [2], [5], [6]] :: ·) ++
  out1406.map ([[0], [3], [1, 4], [7], [2, 5], [6]] :: ·) ++
  out1407.map ([[0], [3], [1], [4, 7], [2, 5], [6]] :: ·) ++
  out1364.map ([[0], [3], [1, 4], [7], [2], [5, 6]] :: ·) ++
  out1408.map ([[0], [3], [1], [4, 7], [2], [5, 6]] :: ·) ++
  out1409.map ([[0], [3], [1], [4], [7], [2, 5, 6]] :: ·) ++
  out1410.map ([[0, 3], [1], [4], [7], [2, 5, 6]] :: ·) ++
  out1411.map ([[0], [3], [1, 4, 7], [2, 5, 6]] :: ·) ++
  out1412.map ([[0, 3], [1, 4, 7], [2, 5, 6]] :: ·) ++ [])

theorem checked1413 : fastSearch 0 11 [0, 3, 1, 4, 7, 2, 5, 6] = out1413 :=
  (fastSearch_step 0 10 [0, 3, 1, 4, 7, 2, 5, 6]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 3, 1, 4, 7, 2, 5, 6] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 0 10 (afterEvent e)).map (e :: ·)) next1413).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1, 4, 7], [2], [5], [6]] :: ·)) checked1404)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1, 4, 7], [2], [5], [6]] :: ·)) checked1405)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1, 4], [7], [2, 5], [6]] :: ·)) checked1406)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1], [4, 7], [2, 5], [6]] :: ·)) checked1407)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1, 4], [7], [2], [5, 6]] :: ·)) checked1364)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1], [4, 7], [2], [5, 6]] :: ·)) checked1408)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1], [4], [7], [2, 5, 6]] :: ·)) checked1409)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1], [4], [7], [2, 5, 6]] :: ·)) checked1410)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1, 4, 7], [2, 5, 6]] :: ·)) checked1411)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1, 4, 7], [2, 5, 6]] :: ·)) checked1412)
      (rfl : ([] : List Schedule) = [])))))))))))))

end MarkedDeterminantCoverage0
