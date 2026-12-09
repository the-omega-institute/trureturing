/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/TermPaths/Part06
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/TermPaths/Part06.checked1181
   digest: Combine exact sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark7.TermPaths.Part05

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

def out1181 : List Schedule := [] ++ (out1126.map ([[0, 3], [1, 5], [6], [2], [4], [7]] :: ·) ++
  out1170.map ([[0, 3], [1], [5, 6], [2], [4], [7]] :: ·) ++
  out1171.map ([[0], [3], [1, 5, 6], [2], [4], [7]] :: ·) ++
  out1172.map ([[0, 3], [1], [5], [6], [2, 4], [7]] :: ·) ++
  out1173.map ([[0], [3], [1, 5], [6], [2, 4], [7]] :: ·) ++
  out1174.map ([[0], [3], [1], [5, 6], [2, 4], [7]] :: ·) ++
  out1175.map ([[0, 3], [1, 5, 6], [2, 4], [7]] :: ·) ++
  out1176.map ([[0], [3], [1, 5, 6], [2], [4, 7]] :: ·) ++
  out1177.map ([[0, 3], [1, 5], [6], [2, 4, 7]] :: ·) ++
  out1178.map ([[0, 3], [1], [5, 6], [2, 4, 7]] :: ·) ++
  out1179.map ([[0], [3], [1, 5, 6], [2, 4, 7]] :: ·) ++
  out1180.map ([[0, 3], [1, 5, 6], [2, 4, 7]] :: ·) ++ [])

theorem checked1181 : fastSearch 7 11 [0, 3, 1, 5, 6, 2, 4, 7] = out1181 :=
  (fastSearch_step 7 10 [0, 3, 1, 5, 6, 2, 4, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 3, 1, 5, 6, 2, 4, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next1181).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1, 5], [6], [2], [4], [7]] :: ·)) checked1126)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1], [5, 6], [2], [4], [7]] :: ·)) checked1170)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1, 5, 6], [2], [4], [7]] :: ·)) checked1171)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1], [5], [6], [2, 4], [7]] :: ·)) checked1172)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1, 5], [6], [2, 4], [7]] :: ·)) checked1173)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1], [5, 6], [2, 4], [7]] :: ·)) checked1174)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1, 5, 6], [2, 4], [7]] :: ·)) checked1175)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1, 5, 6], [2], [4, 7]] :: ·)) checked1176)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1, 5], [6], [2, 4, 7]] :: ·)) checked1177)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1], [5, 6], [2, 4, 7]] :: ·)) checked1178)
      (congrArg₂ List.append (congrArg (List.map ([[0], [3], [1, 5, 6], [2, 4, 7]] :: ·)) checked1179)
      (congrArg₂ List.append (congrArg (List.map ([[0, 3], [1, 5, 6], [2, 4, 7]] :: ·)) checked1180)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out1192 : List Schedule := [] ++ (out798.map ([[0, 1, 5], [3], [6], [2], [4], [7]] :: ·) ++
  out1182.map ([[0, 1], [5], [3, 6], [2], [4], [7]] :: ·) ++
  out1183.map ([[0], [1, 5], [3, 6], [2], [4], [7]] :: ·) ++
  out1160.map ([[0, 1], [5], [3], [6], [2, 4], [7]] :: ·) ++
  out1184.map ([[0], [1, 5], [3], [6], [2, 4], [7]] :: ·) ++
  out1185.map ([[0], [1], [5], [3, 6], [2, 4], [7]] :: ·) ++
  out1186.map ([[0, 1, 5], [3, 6], [2, 4], [7]] :: ·) ++
  out1187.map ([[0, 1, 5], [3], [6], [2], [4, 7]] :: ·) ++
  out1188.map ([[0, 1, 5], [3], [6], [2, 4, 7]] :: ·) ++
  out1189.map ([[0, 1], [5], [3, 6], [2, 4, 7]] :: ·) ++
  out1190.map ([[0], [1, 5], [3, 6], [2, 4, 7]] :: ·) ++
  out1191.map ([[0, 1, 5], [3, 6], [2, 4, 7]] :: ·) ++ [])

theorem checked1192 : fastSearch 7 11 [0, 1, 5, 3, 6, 2, 4, 7] = out1192 :=
  (fastSearch_step 7 10 [0, 1, 5, 3, 6, 2, 4, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 5, 3, 6, 2, 4, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next1192).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 5], [3], [6], [2], [4], [7]] :: ·)) checked798)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [5], [3, 6], [2], [4], [7]] :: ·)) checked1182)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 5], [3, 6], [2], [4], [7]] :: ·)) checked1183)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [5], [3], [6], [2, 4], [7]] :: ·)) checked1160)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 5], [3], [6], [2, 4], [7]] :: ·)) checked1184)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [5], [3, 6], [2, 4], [7]] :: ·)) checked1185)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 5], [3, 6], [2, 4], [7]] :: ·)) checked1186)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 5], [3], [6], [2], [4, 7]] :: ·)) checked1187)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 5], [3], [6], [2, 4, 7]] :: ·)) checked1188)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [5], [3, 6], [2, 4, 7]] :: ·)) checked1189)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 5], [3, 6], [2, 4, 7]] :: ·)) checked1190)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 5], [3, 6], [2, 4, 7]] :: ·)) checked1191)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out1198 : List Schedule := [] ++ (out1046.map ([[0, 1, 3], [5], [2], [6], [4], [7]] :: ·) ++
  out1072.map ([[0, 1], [3, 5], [2], [6], [4], [7]] :: ·) ++
  out1156.map ([[0], [1, 3, 5], [2], [6], [4], [7]] :: ·) ++
  out1169.map ([[0, 1], [3], [5], [2, 6], [4], [7]] :: ·) ++
  out1181.map ([[0], [1, 3], [5], [2, 6], [4], [7]] :: ·) ++
  out1192.map ([[0], [1], [3, 5], [2, 6], [4], [7]] :: ·) ++
  out1193.map ([[0, 1, 3], [5], [2], [6], [4, 7]] :: ·) ++
  out1194.map ([[0], [1, 3, 5], [2], [6], [4, 7]] :: ·) ++
  out1195.map ([[0, 1, 3, 5], [2], [6], [4, 7]] :: ·) ++
  out1196.map ([[0, 1], [3, 5], [2, 6], [4, 7]] :: ·) ++
  out1197.map ([[0, 1, 3, 5], [2, 6], [4, 7]] :: ·) ++ [])

theorem checked1198 : fastSearch 7 12 [0, 1, 3, 5, 2, 6, 4, 7] = out1198 :=
  (fastSearch_step 7 11 [0, 1, 3, 5, 2, 6, 4, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 3, 5, 2, 6, 4, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 11 (afterEvent e)).map (e :: ·)) next1198).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [5], [2], [6], [4], [7]] :: ·)) checked1046)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [3, 5], [2], [6], [4], [7]] :: ·)) checked1072)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3, 5], [2], [6], [4], [7]] :: ·)) checked1156)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [3], [5], [2, 6], [4], [7]] :: ·)) checked1169)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3], [5], [2, 6], [4], [7]] :: ·)) checked1181)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3, 5], [2, 6], [4], [7]] :: ·)) checked1192)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [5], [2], [6], [4, 7]] :: ·)) checked1193)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3, 5], [2], [6], [4, 7]] :: ·)) checked1194)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3, 5], [2], [6], [4, 7]] :: ·)) checked1195)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [3, 5], [2, 6], [4, 7]] :: ·)) checked1196)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3, 5], [2, 6], [4, 7]] :: ·)) checked1197)
      (rfl : ([] : List Schedule) = []))))))))))))))

def out1205 : List Schedule := [] ++ (out1048.map ([[0, 1, 3], [2], [5], [4], [6], [7]] :: ·) ++
  out1080.map ([[0, 1], [3], [2, 5], [4], [6], [7]] :: ·) ++
  out1145.map ([[0], [1, 3], [2, 5], [4], [6], [7]] :: ·) ++
  out825.map ([[0, 1], [3], [2], [5], [4, 6], [7]] :: ·) ++
  out1155.map ([[0], [1, 3], [2], [5], [4, 6], [7]] :: ·) ++
  out1198.map ([[0], [1], [3], [2, 5], [4, 6], [7]] :: ·) ++
  out1199.map ([[0, 1, 3], [2, 5], [4, 6], [7]] :: ·) ++
  out1200.map ([[0, 1, 3], [2], [5], [4], [6, 7]] :: ·) ++
  out1201.map ([[0, 1, 3], [2], [5], [4, 6, 7]] :: ·) ++
  out1202.map ([[0, 1], [3], [2, 5], [4, 6, 7]] :: ·) ++
  out1203.map ([[0], [1, 3], [2, 5], [4, 6, 7]] :: ·) ++
  out1204.map ([[0, 1, 3], [2, 5], [4, 6, 7]] :: ·) ++ [])

theorem checked1205 : fastSearch 7 13 [0, 1, 3, 2, 5, 4, 6, 7] = out1205 :=
  (fastSearch_step 7 12 [0, 1, 3, 2, 5, 4, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 3, 2, 5, 4, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 12 (afterEvent e)).map (e :: ·)) next1205).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [2], [5], [4], [6], [7]] :: ·)) checked1048)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [3], [2, 5], [4], [6], [7]] :: ·)) checked1080)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3], [2, 5], [4], [6], [7]] :: ·)) checked1145)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [3], [2], [5], [4, 6], [7]] :: ·)) checked825)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3], [2], [5], [4, 6], [7]] :: ·)) checked1155)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [3], [2, 5], [4, 6], [7]] :: ·)) checked1198)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [2, 5], [4, 6], [7]] :: ·)) checked1199)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [2], [5], [4], [6, 7]] :: ·)) checked1200)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [2], [5], [4, 6, 7]] :: ·)) checked1201)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [3], [2, 5], [4, 6, 7]] :: ·)) checked1202)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 3], [2, 5], [4, 6, 7]] :: ·)) checked1203)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 3], [2, 5], [4, 6, 7]] :: ·)) checked1204)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out1216 : List Schedule := [] ++ (out1206.map ([[1, 5], [0, 4], [2], [3], [6], [7]] :: ·) ++
  out785.map ([[1, 5], [0], [4], [2, 3], [6], [7]] :: ·) ++
  out1207.map ([[1], [5], [0, 4], [2, 3], [6], [7]] :: ·) ++
  out1208.map ([[1, 5], [0], [4], [2], [3, 6], [7]] :: ·) ++
  out386.map ([[1], [5], [0, 4], [2], [3, 6], [7]] :: ·) ++
  out1209.map ([[1], [5], [0], [4], [2, 3, 6], [7]] :: ·) ++
  out1210.map ([[1, 5], [0, 4], [2, 3, 6], [7]] :: ·) ++
  out1211.map ([[1, 5], [0, 4], [2, 3], [6, 7]] :: ·) ++
  out1212.map ([[1, 5], [0, 4], [2], [3, 6, 7]] :: ·) ++
  out1213.map ([[1, 5], [0], [4], [2, 3, 6, 7]] :: ·) ++
  out1214.map ([[1], [5], [0, 4], [2, 3, 6, 7]] :: ·) ++
  out1215.map ([[1, 5], [0, 4], [2, 3, 6, 7]] :: ·) ++ [])

theorem checked1216 : fastSearch 7 11 [1, 5, 0, 4, 2, 3, 6, 7] = out1216 :=
  (fastSearch_step 7 10 [1, 5, 0, 4, 2, 3, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 5, 0, 4, 2, 3, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next1216).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1, 5], [0, 4], [2], [3], [6], [7]] :: ·)) checked1206)
      (congrArg₂ List.append (congrArg (List.map ([[1, 5], [0], [4], [2, 3], [6], [7]] :: ·)) checked785)
      (congrArg₂ List.append (congrArg (List.map ([[1], [5], [0, 4], [2, 3], [6], [7]] :: ·)) checked1207)
      (congrArg₂ List.append (congrArg (List.map ([[1, 5], [0], [4], [2], [3, 6], [7]] :: ·)) checked1208)
      (congrArg₂ List.append (congrArg (List.map ([[1], [5], [0, 4], [2], [3, 6], [7]] :: ·)) checked386)
      (congrArg₂ List.append (congrArg (List.map ([[1], [5], [0], [4], [2, 3, 6], [7]] :: ·)) checked1209)
      (congrArg₂ List.append (congrArg (List.map ([[1, 5], [0, 4], [2, 3, 6], [7]] :: ·)) checked1210)
      (congrArg₂ List.append (congrArg (List.map ([[1, 5], [0, 4], [2, 3], [6, 7]] :: ·)) checked1211)
      (congrArg₂ List.append (congrArg (List.map ([[1, 5], [0, 4], [2], [3, 6, 7]] :: ·)) checked1212)
      (congrArg₂ List.append (congrArg (List.map ([[1, 5], [0], [4], [2, 3, 6, 7]] :: ·)) checked1213)
      (congrArg₂ List.append (congrArg (List.map ([[1], [5], [0, 4], [2, 3, 6, 7]] :: ·)) checked1214)
      (congrArg₂ List.append (congrArg (List.map ([[1, 5], [0, 4], [2, 3, 6, 7]] :: ·)) checked1215)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out1220 : List Schedule := [] ++ (out1216.map ([[1], [0, 5], [2, 4], [3], [6], [7]] :: ·) ++
  out1217.map ([[1], [0, 5], [2], [4], [3, 6], [7]] :: ·) ++
  out1218.map ([[1], [0], [5], [2, 4], [3, 6], [7]] :: ·) ++
  out1219.map ([[1], [0, 5], [2, 4], [3, 6, 7]] :: ·) ++ [])

theorem checked1220 : fastSearch 7 12 [1, 0, 5, 2, 4, 3, 6, 7] = out1220 :=
  (fastSearch_step 7 11 [1, 0, 5, 2, 4, 3, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 5, 2, 4, 3, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 11 (afterEvent e)).map (e :: ·)) next1220).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 5], [2, 4], [3], [6], [7]] :: ·)) checked1216)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 5], [2], [4], [3, 6], [7]] :: ·)) checked1217)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [5], [2, 4], [3, 6], [7]] :: ·)) checked1218)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 5], [2, 4], [3, 6, 7]] :: ·)) checked1219)
      (rfl : ([] : List Schedule) = [])))))))

def out1225 : List Schedule := [] ++ (out1221.map ([[0, 5], [2], [1, 4], [3], [6], [7]] :: ·) ++
  out1222.map ([[0, 5], [2], [1], [4], [3, 6], [7]] :: ·) ++
  out1223.map ([[0], [5], [2], [1, 4], [3, 6], [7]] :: ·) ++
  out1224.map ([[0, 5], [2], [1, 4], [3, 6, 7]] :: ·) ++ [])

theorem checked1225 : fastSearch 7 12 [0, 5, 2, 1, 4, 3, 6, 7] = out1225 :=
  (fastSearch_step 7 11 [0, 5, 2, 1, 4, 3, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 5, 2, 1, 4, 3, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 11 (afterEvent e)).map (e :: ·)) next1225).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 5], [2], [1, 4], [3], [6], [7]] :: ·)) checked1221)
      (congrArg₂ List.append (congrArg (List.map ([[0, 5], [2], [1], [4], [3, 6], [7]] :: ·)) checked1222)
      (congrArg₂ List.append (congrArg (List.map ([[0], [5], [2], [1, 4], [3, 6], [7]] :: ·)) checked1223)
      (congrArg₂ List.append (congrArg (List.map ([[0, 5], [2], [1, 4], [3, 6, 7]] :: ·)) checked1224)
      (rfl : ([] : List Schedule) = [])))))))

def out1229 : List Schedule := [] ++ (out1226.map ([[1], [0, 2, 5], [4], [6], [3], [7]] :: ·) ++
  out776.map ([[1], [0, 2], [5], [4, 6], [3], [7]] :: ·) ++
  out1227.map ([[1], [0], [2, 5], [4, 6], [3], [7]] :: ·) ++
  out1228.map ([[1], [0, 2, 5], [4], [6], [3, 7]] :: ·) ++ [])

theorem checked1229 : fastSearch 7 12 [1, 0, 2, 5, 4, 6, 3, 7] = out1229 :=
  (fastSearch_step 7 11 [1, 0, 2, 5, 4, 6, 3, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 2, 5, 4, 6, 3, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 11 (afterEvent e)).map (e :: ·)) next1229).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2, 5], [4], [6], [3], [7]] :: ·)) checked1226)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2], [5], [4, 6], [3], [7]] :: ·)) checked776)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [2, 5], [4, 6], [3], [7]] :: ·)) checked1227)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2, 5], [4], [6], [3, 7]] :: ·)) checked1228)
      (rfl : ([] : List Schedule) = [])))))))

def out1233 : List Schedule := [] ++ (out1230.map ([[0, 2], [1, 5], [4], [6], [3], [7]] :: ·) ++
  out948.map ([[0, 2], [1], [5], [4, 6], [3], [7]] :: ·) ++
  out1231.map ([[0], [2], [1, 5], [4, 6], [3], [7]] :: ·) ++
  out1232.map ([[0, 2], [1, 5], [4, 6], [3, 7]] :: ·) ++ [])

theorem checked1233 : fastSearch 7 12 [0, 2, 1, 5, 4, 6, 3, 7] = out1233 :=
  (fastSearch_step 7 11 [0, 2, 1, 5, 4, 6, 3, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 1, 5, 4, 6, 3, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 11 (afterEvent e)).map (e :: ·)) next1233).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1, 5], [4], [6], [3], [7]] :: ·)) checked1230)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1], [5], [4, 6], [3], [7]] :: ·)) checked948)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2], [1, 5], [4, 6], [3], [7]] :: ·)) checked1231)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [1, 5], [4, 6], [3, 7]] :: ·)) checked1232)
      (rfl : ([] : List Schedule) = [])))))))

def out1239 : List Schedule := [] ++ (out1235.map ([[0, 5], [1, 4], [2], [6], [3], [7]] :: ·) ++
  out1236.map ([[0, 5], [1], [4], [2, 6], [3], [7]] :: ·) ++
  out1237.map ([[0], [5], [1, 4], [2, 6], [3], [7]] :: ·) ++
  out1238.map ([[0, 5], [1, 4], [2, 6], [3, 7]] :: ·) ++ [])

theorem checked1239 : fastSearch 7 11 [0, 5, 1, 4, 2, 6, 3, 7] = out1239 :=
  (fastSearch_step 7 10 [0, 5, 1, 4, 2, 6, 3, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 5, 1, 4, 2, 6, 3, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next1239).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 5], [1, 4], [2], [6], [3], [7]] :: ·)) checked1235)
      (congrArg₂ List.append (congrArg (List.map ([[0, 5], [1], [4], [2, 6], [3], [7]] :: ·)) checked1236)
      (congrArg₂ List.append (congrArg (List.map ([[0], [5], [1, 4], [2, 6], [3], [7]] :: ·)) checked1237)
      (congrArg₂ List.append (congrArg (List.map ([[0, 5], [1, 4], [2, 6], [3, 7]] :: ·)) checked1238)
      (rfl : ([] : List Schedule) = [])))))))

def out1246 : List Schedule := [] ++ (out1234.map ([[0, 1, 5], [2], [4], [6], [3], [7]] :: ·) ++
  out1218.map ([[0, 1], [5], [2, 4], [6], [3], [7]] :: ·) ++
  out1239.map ([[0], [1, 5], [2, 4], [6], [3], [7]] :: ·) ++
  out1227.map ([[0, 1], [5], [2], [4, 6], [3], [7]] :: ·) ++
  out1240.map ([[0], [1, 5], [2], [4, 6], [3], [7]] :: ·) ++
  out1241.map ([[0], [1], [5], [2, 4, 6], [3], [7]] :: ·) ++
  out1242.map ([[0, 1, 5], [2, 4, 6], [3], [7]] :: ·) ++
  out1243.map ([[0, 1, 5], [2], [4], [6], [3, 7]] :: ·) ++
  out1244.map ([[0], [1], [5], [2, 4, 6], [3, 7]] :: ·) ++
  out1245.map ([[0, 1, 5], [2, 4, 6], [3, 7]] :: ·) ++ [])

theorem checked1246 : fastSearch 7 12 [0, 1, 5, 2, 4, 6, 3, 7] = out1246 :=
  (fastSearch_step 7 11 [0, 1, 5, 2, 4, 6, 3, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 5, 2, 4, 6, 3, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 11 (afterEvent e)).map (e :: ·)) next1246).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 5], [2], [4], [6], [3], [7]] :: ·)) checked1234)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [5], [2, 4], [6], [3], [7]] :: ·)) checked1218)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 5], [2, 4], [6], [3], [7]] :: ·)) checked1239)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [5], [2], [4, 6], [3], [7]] :: ·)) checked1227)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 5], [2], [4, 6], [3], [7]] :: ·)) checked1240)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [5], [2, 4, 6], [3], [7]] :: ·)) checked1241)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 5], [2, 4, 6], [3], [7]] :: ·)) checked1242)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 5], [2], [4], [6], [3, 7]] :: ·)) checked1243)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [5], [2, 4, 6], [3, 7]] :: ·)) checked1244)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 5], [2, 4, 6], [3, 7]] :: ·)) checked1245)
      (rfl : ([] : List Schedule) = [])))))))))))))

def out1253 : List Schedule := [] ++ (out26.map ([[0, 1, 2], [5], [4], [3], [6], [7]] :: ·) ++
  out1220.map ([[0, 1], [2, 5], [4], [3], [6], [7]] :: ·) ++
  out1225.map ([[0], [1, 2, 5], [4], [3], [6], [7]] :: ·) ++
  out1229.map ([[0, 1], [2], [5], [4], [3, 6], [7]] :: ·) ++
  out1233.map ([[0], [1, 2], [5], [4], [3, 6], [7]] :: ·) ++
  out1246.map ([[0], [1], [2, 5], [4], [3, 6], [7]] :: ·) ++
  out41.map ([[0, 1, 2], [5], [4], [3], [6, 7]] :: ·) ++
  out1247.map ([[0], [1, 2, 5], [4], [3], [6, 7]] :: ·) ++
  out1248.map ([[0, 1, 2, 5], [4], [3], [6, 7]] :: ·) ++
  out1249.map ([[0, 1, 2], [5], [4], [3, 6, 7]] :: ·) ++
  out1250.map ([[0, 1], [2, 5], [4], [3, 6, 7]] :: ·) ++
  out1251.map ([[0], [1, 2, 5], [4], [3, 6, 7]] :: ·) ++
  out1252.map ([[0, 1, 2, 5], [4], [3, 6, 7]] :: ·) ++ [])

theorem checked1253 : fastSearch 7 13 [0, 1, 2, 5, 4, 3, 6, 7] = out1253 :=
  (fastSearch_step 7 12 [0, 1, 2, 5, 4, 3, 6, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 1, 2, 5, 4, 3, 6, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 12 (afterEvent e)).map (e :: ·)) next1253).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [5], [4], [3], [6], [7]] :: ·)) checked26)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2, 5], [4], [3], [6], [7]] :: ·)) checked1220)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 5], [4], [3], [6], [7]] :: ·)) checked1225)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2], [5], [4], [3, 6], [7]] :: ·)) checked1229)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2], [5], [4], [3, 6], [7]] :: ·)) checked1233)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1], [2, 5], [4], [3, 6], [7]] :: ·)) checked1246)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [5], [4], [3], [6, 7]] :: ·)) checked41)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 5], [4], [3], [6, 7]] :: ·)) checked1247)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 5], [4], [3], [6, 7]] :: ·)) checked1248)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2], [5], [4], [3, 6, 7]] :: ·)) checked1249)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1], [2, 5], [4], [3, 6, 7]] :: ·)) checked1250)
      (congrArg₂ List.append (congrArg (List.map ([[0], [1, 2, 5], [4], [3, 6, 7]] :: ·)) checked1251)
      (congrArg₂ List.append (congrArg (List.map ([[0, 1, 2, 5], [4], [3, 6, 7]] :: ·)) checked1252)
      (rfl : ([] : List Schedule) = []))))))))))))))))

def out1261 : List Schedule := [] ++ (out1257.map ([[1, 3], [2], [0, 4], [6], [5], [7]] :: ·) ++
  out1258.map ([[1, 3], [2], [0], [4, 6], [5], [7]] :: ·) ++
  out1259.map ([[1], [3], [2], [0, 4, 6], [5], [7]] :: ·) ++
  out1260.map ([[1], [3], [2], [0, 4, 6], [5, 7]] :: ·) ++ [])

theorem checked1261 : fastSearch 7 12 [1, 3, 2, 0, 4, 6, 5, 7] = out1261 :=
  (fastSearch_step 7 11 [1, 3, 2, 0, 4, 6, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 3, 2, 0, 4, 6, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 11 (afterEvent e)).map (e :: ·)) next1261).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [2], [0, 4], [6], [5], [7]] :: ·)) checked1257)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [2], [0], [4, 6], [5], [7]] :: ·)) checked1258)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [2], [0, 4, 6], [5], [7]] :: ·)) checked1259)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [2], [0, 4, 6], [5, 7]] :: ·)) checked1260)
      (rfl : ([] : List Schedule) = [])))))))

def out1264 : List Schedule := [] ++ (out1262.map ([[2], [1, 3], [0, 6], [4], [5], [7]] :: ·) ++
  out901.map ([[2], [1, 3], [0], [6], [4, 5], [7]] :: ·) ++
  out812.map ([[2], [1], [3], [0, 6], [4, 5], [7]] :: ·) ++
  out1263.map ([[2], [1, 3], [0, 6], [4, 5, 7]] :: ·) ++ [])

theorem checked1264 : fastSearch 7 11 [2, 1, 3, 0, 6, 4, 5, 7] = out1264 :=
  (fastSearch_step 7 10 [2, 1, 3, 0, 6, 4, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [2, 1, 3, 0, 6, 4, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next1264).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1, 3], [0, 6], [4], [5], [7]] :: ·)) checked1262)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1, 3], [0], [6], [4, 5], [7]] :: ·)) checked901)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1], [3], [0, 6], [4, 5], [7]] :: ·)) checked812)
      (congrArg₂ List.append (congrArg (List.map ([[2], [1, 3], [0, 6], [4, 5, 7]] :: ·)) checked1263)
      (rfl : ([] : List Schedule) = [])))))))

def out1278 : List Schedule := [] ++ (out1266.map ([[1, 2, 6], [3], [0], [4], [5], [7]] :: ·) ++
  out1267.map ([[1, 2], [6], [3], [0, 4], [5], [7]] :: ·) ++
  out1268.map ([[1], [2, 6], [3], [0, 4], [5], [7]] :: ·) ++
  out1269.map ([[1, 2], [6], [3], [0], [4, 5], [7]] :: ·) ++
  out1270.map ([[1], [2, 6], [3], [0], [4, 5], [7]] :: ·) ++
  out1271.map ([[1], [2], [6], [3], [0, 4, 5], [7]] :: ·) ++
  out1272.map ([[1, 2, 6], [3], [0, 4, 5], [7]] :: ·) ++
  out1273.map ([[1, 2, 6], [3], [0], [4], [5, 7]] :: ·) ++
  out1274.map ([[1, 2, 6], [3], [0], [4, 5, 7]] :: ·) ++
  out1275.map ([[1, 2], [6], [3], [0, 4, 5, 7]] :: ·) ++
  out1276.map ([[1], [2, 6], [3], [0, 4, 5, 7]] :: ·) ++
  out1277.map ([[1, 2, 6], [3], [0, 4, 5, 7]] :: ·) ++ [])

theorem checked1278 : fastSearch 7 11 [1, 2, 6, 3, 0, 4, 5, 7] = out1278 :=
  (fastSearch_step 7 10 [1, 2, 6, 3, 0, 4, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 2, 6, 3, 0, 4, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next1278).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2, 6], [3], [0], [4], [5], [7]] :: ·)) checked1266)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [6], [3], [0, 4], [5], [7]] :: ·)) checked1267)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2, 6], [3], [0, 4], [5], [7]] :: ·)) checked1268)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [6], [3], [0], [4, 5], [7]] :: ·)) checked1269)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2, 6], [3], [0], [4, 5], [7]] :: ·)) checked1270)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [6], [3], [0, 4, 5], [7]] :: ·)) checked1271)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2, 6], [3], [0, 4, 5], [7]] :: ·)) checked1272)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2, 6], [3], [0], [4], [5, 7]] :: ·)) checked1273)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2, 6], [3], [0], [4, 5, 7]] :: ·)) checked1274)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [6], [3], [0, 4, 5, 7]] :: ·)) checked1275)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2, 6], [3], [0, 4, 5, 7]] :: ·)) checked1276)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2, 6], [3], [0, 4, 5, 7]] :: ·)) checked1277)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out1282 : List Schedule := [] ++ (out1279.map ([[1, 2], [0, 6], [3], [5], [4], [7]] :: ·) ++
  out827.map ([[1, 2], [0], [6], [3, 5], [4], [7]] :: ·) ++
  out1280.map ([[1], [2], [0, 6], [3, 5], [4], [7]] :: ·) ++
  out1281.map ([[1, 2], [0, 6], [3, 5], [4, 7]] :: ·) ++ [])

theorem checked1282 : fastSearch 7 11 [1, 2, 0, 6, 3, 5, 4, 7] = out1282 :=
  (fastSearch_step 7 10 [1, 2, 0, 6, 3, 5, 4, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 2, 0, 6, 3, 5, 4, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next1282).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [0, 6], [3], [5], [4], [7]] :: ·)) checked1279)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [0], [6], [3, 5], [4], [7]] :: ·)) checked827)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [0, 6], [3, 5], [4], [7]] :: ·)) checked1280)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [0, 6], [3, 5], [4, 7]] :: ·)) checked1281)
      (rfl : ([] : List Schedule) = [])))))))

def out1289 : List Schedule := [] ++ (out1264.map ([[1, 2], [0, 3], [6], [4], [5], [7]] :: ·) ++
  out1265.map ([[1, 2], [0], [3, 6], [4], [5], [7]] :: ·) ++
  out1278.map ([[1], [2], [0, 3, 6], [4], [5], [7]] :: ·) ++
  out810.map ([[1, 2], [0], [3], [6], [4, 5], [7]] :: ·) ++
  out814.map ([[1], [2], [0, 3], [6], [4, 5], [7]] :: ·) ++
  out1282.map ([[1], [2], [0], [3, 6], [4, 5], [7]] :: ·) ++
  out1283.map ([[1, 2], [0, 3, 6], [4, 5], [7]] :: ·) ++
  out1284.map ([[1], [2], [0, 3, 6], [4], [5, 7]] :: ·) ++
  out1285.map ([[1, 2], [0, 3], [6], [4, 5, 7]] :: ·) ++
  out1286.map ([[1, 2], [0], [3, 6], [4, 5, 7]] :: ·) ++
  out1287.map ([[1], [2], [0, 3, 6], [4, 5, 7]] :: ·) ++
  out1288.map ([[1, 2], [0, 3, 6], [4, 5, 7]] :: ·) ++ [])

theorem checked1289 : fastSearch 7 12 [1, 2, 0, 3, 6, 4, 5, 7] = out1289 :=
  (fastSearch_step 7 11 [1, 2, 0, 3, 6, 4, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 2, 0, 3, 6, 4, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 11 (afterEvent e)).map (e :: ·)) next1289).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [0, 3], [6], [4], [5], [7]] :: ·)) checked1264)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [0], [3, 6], [4], [5], [7]] :: ·)) checked1265)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [0, 3, 6], [4], [5], [7]] :: ·)) checked1278)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [0], [3], [6], [4, 5], [7]] :: ·)) checked810)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [0, 3], [6], [4, 5], [7]] :: ·)) checked814)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [0], [3, 6], [4, 5], [7]] :: ·)) checked1282)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [0, 3, 6], [4, 5], [7]] :: ·)) checked1283)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [0, 3, 6], [4], [5, 7]] :: ·)) checked1284)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [0, 3], [6], [4, 5, 7]] :: ·)) checked1285)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [0], [3, 6], [4, 5, 7]] :: ·)) checked1286)
      (congrArg₂ List.append (congrArg (List.map ([[1], [2], [0, 3, 6], [4, 5, 7]] :: ·)) checked1287)
      (congrArg₂ List.append (congrArg (List.map ([[1, 2], [0, 3, 6], [4, 5, 7]] :: ·)) checked1288)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out1303 : List Schedule := [] ++ (out1291.map ([[1, 3, 6], [0], [4], [2], [5], [7]] :: ·) ++
  out1292.map ([[1, 3], [6], [0, 4], [2], [5], [7]] :: ·) ++
  out1293.map ([[1], [3, 6], [0, 4], [2], [5], [7]] :: ·) ++
  out1294.map ([[1, 3], [6], [0], [4], [2, 5], [7]] :: ·) ++
  out1295.map ([[1], [3, 6], [0], [4], [2, 5], [7]] :: ·) ++
  out1296.map ([[1], [3], [6], [0, 4], [2, 5], [7]] :: ·) ++
  out1297.map ([[1, 3, 6], [0, 4], [2, 5], [7]] :: ·) ++
  out1298.map ([[1, 3, 6], [0], [4], [2], [5, 7]] :: ·) ++
  out1299.map ([[1, 3, 6], [0], [4], [2, 5, 7]] :: ·) ++
  out1300.map ([[1, 3], [6], [0, 4], [2, 5, 7]] :: ·) ++
  out1301.map ([[1], [3, 6], [0, 4], [2, 5, 7]] :: ·) ++
  out1302.map ([[1, 3, 6], [0, 4], [2, 5, 7]] :: ·) ++ [])

theorem checked1303 : fastSearch 7 10 [1, 3, 6, 0, 4, 2, 5, 7] = out1303 :=
  (fastSearch_step 7 9 [1, 3, 6, 0, 4, 2, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 3, 6, 0, 4, 2, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 9 (afterEvent e)).map (e :: ·)) next1303).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3, 6], [0], [4], [2], [5], [7]] :: ·)) checked1291)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [6], [0, 4], [2], [5], [7]] :: ·)) checked1292)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3, 6], [0, 4], [2], [5], [7]] :: ·)) checked1293)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [6], [0], [4], [2, 5], [7]] :: ·)) checked1294)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3, 6], [0], [4], [2, 5], [7]] :: ·)) checked1295)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [6], [0, 4], [2, 5], [7]] :: ·)) checked1296)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3, 6], [0, 4], [2, 5], [7]] :: ·)) checked1297)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3, 6], [0], [4], [2], [5, 7]] :: ·)) checked1298)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3, 6], [0], [4], [2, 5, 7]] :: ·)) checked1299)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [6], [0, 4], [2, 5, 7]] :: ·)) checked1300)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3, 6], [0, 4], [2, 5, 7]] :: ·)) checked1301)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3, 6], [0, 4], [2, 5, 7]] :: ·)) checked1302)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out1313 : List Schedule := [] ++ (out1290.map ([[1, 3], [0, 6], [2], [4], [5], [7]] :: ·) ++
  out189.map ([[1, 3], [0], [6], [2, 4], [5], [7]] :: ·) ++
  out1303.map ([[1], [3], [0, 6], [2, 4], [5], [7]] :: ·) ++
  out1304.map ([[1, 3], [0], [6], [2], [4, 5], [7]] :: ·) ++
  out1305.map ([[1], [3], [0, 6], [2], [4, 5], [7]] :: ·) ++
  out1306.map ([[1], [3], [0], [6], [2, 4, 5], [7]] :: ·) ++
  out1307.map ([[1, 3], [0, 6], [2, 4, 5], [7]] :: ·) ++
  out1308.map ([[1, 3], [0, 6], [2, 4], [5, 7]] :: ·) ++
  out1309.map ([[1, 3], [0, 6], [2], [4, 5, 7]] :: ·) ++
  out1310.map ([[1, 3], [0], [6], [2, 4, 5, 7]] :: ·) ++
  out1311.map ([[1], [3], [0, 6], [2, 4, 5, 7]] :: ·) ++
  out1312.map ([[1, 3], [0, 6], [2, 4, 5, 7]] :: ·) ++ [])

theorem checked1313 : fastSearch 7 11 [1, 3, 0, 6, 2, 4, 5, 7] = out1313 :=
  (fastSearch_step 7 10 [1, 3, 0, 6, 2, 4, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 3, 0, 6, 2, 4, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next1313).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0, 6], [2], [4], [5], [7]] :: ·)) checked1290)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0], [6], [2, 4], [5], [7]] :: ·)) checked189)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0, 6], [2, 4], [5], [7]] :: ·)) checked1303)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0], [6], [2], [4, 5], [7]] :: ·)) checked1304)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0, 6], [2], [4, 5], [7]] :: ·)) checked1305)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0], [6], [2, 4, 5], [7]] :: ·)) checked1306)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0, 6], [2, 4, 5], [7]] :: ·)) checked1307)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0, 6], [2, 4], [5, 7]] :: ·)) checked1308)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0, 6], [2], [4, 5, 7]] :: ·)) checked1309)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0], [6], [2, 4, 5, 7]] :: ·)) checked1310)
      (congrArg₂ List.append (congrArg (List.map ([[1], [3], [0, 6], [2, 4, 5, 7]] :: ·)) checked1311)
      (congrArg₂ List.append (congrArg (List.map ([[1, 3], [0, 6], [2, 4, 5, 7]] :: ·)) checked1312)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out1317 : List Schedule := [] ++ (out1314.map ([[1], [0, 3, 6], [2], [5], [4], [7]] :: ·) ++
  out1157.map ([[1], [0, 3], [6], [2, 5], [4], [7]] :: ·) ++
  out1315.map ([[1], [0], [3, 6], [2, 5], [4], [7]] :: ·) ++
  out1316.map ([[1], [0, 3, 6], [2], [5], [4, 7]] :: ·) ++ [])

theorem checked1317 : fastSearch 7 11 [1, 0, 3, 6, 2, 5, 4, 7] = out1317 :=
  (fastSearch_step 7 10 [1, 0, 3, 6, 2, 5, 4, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 3, 6, 2, 5, 4, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next1317).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3, 6], [2], [5], [4], [7]] :: ·)) checked1314)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3], [6], [2, 5], [4], [7]] :: ·)) checked1157)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [3, 6], [2, 5], [4], [7]] :: ·)) checked1315)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3, 6], [2], [5], [4, 7]] :: ·)) checked1316)
      (rfl : ([] : List Schedule) = [])))))))

def out1319 : List Schedule := [] ++ (out1313.map ([[1], [0, 3], [2, 6], [4], [5], [7]] :: ·) ++
  out822.map ([[1], [0, 3], [2], [6], [4, 5], [7]] :: ·) ++
  out1317.map ([[1], [0], [3], [2, 6], [4, 5], [7]] :: ·) ++
  out1318.map ([[1], [0, 3], [2, 6], [4, 5, 7]] :: ·) ++ [])

theorem checked1319 : fastSearch 7 12 [1, 0, 3, 2, 6, 4, 5, 7] = out1319 :=
  (fastSearch_step 7 11 [1, 0, 3, 2, 6, 4, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 3, 2, 6, 4, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 11 (afterEvent e)).map (e :: ·)) next1319).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3], [2, 6], [4], [5], [7]] :: ·)) checked1313)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3], [2], [6], [4, 5], [7]] :: ·)) checked822)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [3], [2, 6], [4, 5], [7]] :: ·)) checked1317)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 3], [2, 6], [4, 5, 7]] :: ·)) checked1318)
      (rfl : ([] : List Schedule) = [])))))))

def out1325 : List Schedule := [] ++ (out1320.map ([[1], [0, 2, 6], [4], [3], [5], [7]] :: ·) ++
  out1321.map ([[1], [0, 2], [6], [4], [3, 5], [7]] :: ·) ++
  out1322.map ([[1], [0], [2, 6], [4], [3, 5], [7]] :: ·) ++
  out1323.map ([[1], [0, 2, 6], [4], [3], [5, 7]] :: ·) ++
  out1324.map ([[1], [0, 2, 6], [4], [3, 5, 7]] :: ·) ++ [])

theorem checked1325 : fastSearch 7 12 [1, 0, 2, 6, 4, 3, 5, 7] = out1325 :=
  (fastSearch_step 7 11 [1, 0, 2, 6, 4, 3, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 2, 6, 4, 3, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 11 (afterEvent e)).map (e :: ·)) next1325).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2, 6], [4], [3], [5], [7]] :: ·)) checked1320)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2], [6], [4], [3, 5], [7]] :: ·)) checked1321)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [2, 6], [4], [3, 5], [7]] :: ·)) checked1322)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2, 6], [4], [3], [5, 7]] :: ·)) checked1323)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2, 6], [4], [3, 5, 7]] :: ·)) checked1324)
      (rfl : ([] : List Schedule) = []))))))))

def out1333 : List Schedule := [] ++ (out1261.map ([[1], [0, 2, 3], [4], [6], [5], [7]] :: ·) ++
  out445.map ([[1], [0, 2], [3, 4], [6], [5], [7]] :: ·) ++
  out716.map ([[1], [0], [2, 3, 4], [6], [5], [7]] :: ·) ++
  out1289.map ([[1], [0, 2], [3], [4, 6], [5], [7]] :: ·) ++
  out1319.map ([[1], [0], [2, 3], [4, 6], [5], [7]] :: ·) ++
  out1325.map ([[1], [0], [2], [3, 4, 6], [5], [7]] :: ·) ++
  out1326.map ([[1], [0, 2, 3, 4, 6], [5], [7]] :: ·) ++
  out1327.map ([[1], [0, 2, 3], [4], [6], [5, 7]] :: ·) ++
  out1328.map ([[1], [0], [2, 3, 4], [6], [5, 7]] :: ·) ++
  out1329.map ([[1], [0, 2, 3, 4], [6], [5, 7]] :: ·) ++
  out1330.map ([[1], [0], [2], [3, 4, 6], [5, 7]] :: ·) ++
  out1331.map ([[1], [0], [2, 3, 4, 6], [5, 7]] :: ·) ++
  out1332.map ([[1], [0, 2, 3, 4, 6], [5, 7]] :: ·) ++ [])

theorem checked1333 : fastSearch 7 13 [1, 0, 2, 3, 4, 6, 5, 7] = out1333 :=
  (fastSearch_step 7 12 [1, 0, 2, 3, 4, 6, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [1, 0, 2, 3, 4, 6, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 12 (afterEvent e)).map (e :: ·)) next1333).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2, 3], [4], [6], [5], [7]] :: ·)) checked1261)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2], [3, 4], [6], [5], [7]] :: ·)) checked445)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [2, 3, 4], [6], [5], [7]] :: ·)) checked716)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2], [3], [4, 6], [5], [7]] :: ·)) checked1289)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [2, 3], [4, 6], [5], [7]] :: ·)) checked1319)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [2], [3, 4, 6], [5], [7]] :: ·)) checked1325)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2, 3, 4, 6], [5], [7]] :: ·)) checked1326)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2, 3], [4], [6], [5, 7]] :: ·)) checked1327)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [2, 3, 4], [6], [5, 7]] :: ·)) checked1328)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2, 3, 4], [6], [5, 7]] :: ·)) checked1329)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [2], [3, 4, 6], [5, 7]] :: ·)) checked1330)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0], [2, 3, 4, 6], [5, 7]] :: ·)) checked1331)
      (congrArg₂ List.append (congrArg (List.map ([[1], [0, 2, 3, 4, 6], [5, 7]] :: ·)) checked1332)
      (rfl : ([] : List Schedule) = []))))))))))))))))

def out1347 : List Schedule := [] ++ (out1336.map ([[2, 3, 4], [0], [6], [1], [5], [7]] :: ·) ++
  out1337.map ([[2, 3], [4], [0, 6], [1], [5], [7]] :: ·) ++
  out1338.map ([[2], [3, 4], [0, 6], [1], [5], [7]] :: ·) ++
  out1339.map ([[2, 3], [4], [0], [6], [1, 5], [7]] :: ·) ++
  out527.map ([[2], [3, 4], [0], [6], [1, 5], [7]] :: ·) ++
  out1340.map ([[2], [3], [4], [0, 6], [1, 5], [7]] :: ·) ++
  out1341.map ([[2, 3, 4], [0, 6], [1, 5], [7]] :: ·) ++
  out1342.map ([[2, 3, 4], [0], [6], [1], [5, 7]] :: ·) ++
  out1343.map ([[2, 3, 4], [0], [6], [1, 5, 7]] :: ·) ++
  out1344.map ([[2, 3], [4], [0, 6], [1, 5, 7]] :: ·) ++
  out1345.map ([[2], [3, 4], [0, 6], [1, 5, 7]] :: ·) ++
  out1346.map ([[2, 3, 4], [0, 6], [1, 5, 7]] :: ·) ++ [])

theorem checked1347 : fastSearch 7 10 [2, 3, 4, 0, 6, 1, 5, 7] = out1347 :=
  (fastSearch_step 7 9 [2, 3, 4, 0, 6, 1, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [2, 3, 4, 0, 6, 1, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 9 (afterEvent e)).map (e :: ·)) next1347).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[2, 3, 4], [0], [6], [1], [5], [7]] :: ·)) checked1336)
      (congrArg₂ List.append (congrArg (List.map ([[2, 3], [4], [0, 6], [1], [5], [7]] :: ·)) checked1337)
      (congrArg₂ List.append (congrArg (List.map ([[2], [3, 4], [0, 6], [1], [5], [7]] :: ·)) checked1338)
      (congrArg₂ List.append (congrArg (List.map ([[2, 3], [4], [0], [6], [1, 5], [7]] :: ·)) checked1339)
      (congrArg₂ List.append (congrArg (List.map ([[2], [3, 4], [0], [6], [1, 5], [7]] :: ·)) checked527)
      (congrArg₂ List.append (congrArg (List.map ([[2], [3], [4], [0, 6], [1, 5], [7]] :: ·)) checked1340)
      (congrArg₂ List.append (congrArg (List.map ([[2, 3, 4], [0, 6], [1, 5], [7]] :: ·)) checked1341)
      (congrArg₂ List.append (congrArg (List.map ([[2, 3, 4], [0], [6], [1], [5, 7]] :: ·)) checked1342)
      (congrArg₂ List.append (congrArg (List.map ([[2, 3, 4], [0], [6], [1, 5, 7]] :: ·)) checked1343)
      (congrArg₂ List.append (congrArg (List.map ([[2, 3], [4], [0, 6], [1, 5, 7]] :: ·)) checked1344)
      (congrArg₂ List.append (congrArg (List.map ([[2], [3, 4], [0, 6], [1, 5, 7]] :: ·)) checked1345)
      (congrArg₂ List.append (congrArg (List.map ([[2, 3, 4], [0, 6], [1, 5, 7]] :: ·)) checked1346)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out1349 : List Schedule := [] ++ (out1334.map ([[2, 3], [0, 4], [1], [6], [5], [7]] :: ·) ++
  out1335.map ([[2, 3], [0], [4], [1, 6], [5], [7]] :: ·) ++
  out1347.map ([[2], [3], [0, 4], [1, 6], [5], [7]] :: ·) ++
  out1348.map ([[2, 3], [0, 4], [1, 6], [5, 7]] :: ·) ++ [])

theorem checked1349 : fastSearch 7 11 [2, 3, 0, 4, 1, 6, 5, 7] = out1349 :=
  (fastSearch_step 7 10 [2, 3, 0, 4, 1, 6, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [2, 3, 0, 4, 1, 6, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next1349).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[2, 3], [0, 4], [1], [6], [5], [7]] :: ·)) checked1334)
      (congrArg₂ List.append (congrArg (List.map ([[2, 3], [0], [4], [1, 6], [5], [7]] :: ·)) checked1335)
      (congrArg₂ List.append (congrArg (List.map ([[2], [3], [0, 4], [1, 6], [5], [7]] :: ·)) checked1347)
      (congrArg₂ List.append (congrArg (List.map ([[2, 3], [0, 4], [1, 6], [5, 7]] :: ·)) checked1348)
      (rfl : ([] : List Schedule) = [])))))))

def out1360 : List Schedule := [] ++ (out1350.map ([[2, 3], [0, 1], [6], [4], [5], [7]] :: ·) ++
  out1351.map ([[2, 3], [0], [1, 6], [4], [5], [7]] :: ·) ++
  out1352.map ([[2], [3], [0, 1, 6], [4], [5], [7]] :: ·) ++
  out900.map ([[2, 3], [0], [1], [6], [4, 5], [7]] :: ·) ++
  out901.map ([[2], [3], [0, 1], [6], [4, 5], [7]] :: ·) ++
  out1353.map ([[2], [3], [0], [1, 6], [4, 5], [7]] :: ·) ++
  out1354.map ([[2, 3], [0, 1, 6], [4, 5], [7]] :: ·) ++
  out1355.map ([[2], [3], [0, 1, 6], [4], [5, 7]] :: ·) ++
  out1356.map ([[2, 3], [0, 1], [6], [4, 5, 7]] :: ·) ++
  out1357.map ([[2, 3], [0], [1, 6], [4, 5, 7]] :: ·) ++
  out1358.map ([[2], [3], [0, 1, 6], [4, 5, 7]] :: ·) ++
  out1359.map ([[2, 3], [0, 1, 6], [4, 5, 7]] :: ·) ++ [])

theorem checked1360 : fastSearch 7 11 [2, 3, 0, 1, 6, 4, 5, 7] = out1360 :=
  (fastSearch_step 7 10 [2, 3, 0, 1, 6, 4, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [2, 3, 0, 1, 6, 4, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next1360).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[2, 3], [0, 1], [6], [4], [5], [7]] :: ·)) checked1350)
      (congrArg₂ List.append (congrArg (List.map ([[2, 3], [0], [1, 6], [4], [5], [7]] :: ·)) checked1351)
      (congrArg₂ List.append (congrArg (List.map ([[2], [3], [0, 1, 6], [4], [5], [7]] :: ·)) checked1352)
      (congrArg₂ List.append (congrArg (List.map ([[2, 3], [0], [1], [6], [4, 5], [7]] :: ·)) checked900)
      (congrArg₂ List.append (congrArg (List.map ([[2], [3], [0, 1], [6], [4, 5], [7]] :: ·)) checked901)
      (congrArg₂ List.append (congrArg (List.map ([[2], [3], [0], [1, 6], [4, 5], [7]] :: ·)) checked1353)
      (congrArg₂ List.append (congrArg (List.map ([[2, 3], [0, 1, 6], [4, 5], [7]] :: ·)) checked1354)
      (congrArg₂ List.append (congrArg (List.map ([[2], [3], [0, 1, 6], [4], [5, 7]] :: ·)) checked1355)
      (congrArg₂ List.append (congrArg (List.map ([[2, 3], [0, 1], [6], [4, 5, 7]] :: ·)) checked1356)
      (congrArg₂ List.append (congrArg (List.map ([[2, 3], [0], [1, 6], [4, 5, 7]] :: ·)) checked1357)
      (congrArg₂ List.append (congrArg (List.map ([[2], [3], [0, 1, 6], [4, 5, 7]] :: ·)) checked1358)
      (congrArg₂ List.append (congrArg (List.map ([[2, 3], [0, 1, 6], [4, 5, 7]] :: ·)) checked1359)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out1363 : List Schedule := [] ++ (out1349.map ([[2], [0, 3], [1, 4], [6], [5], [7]] :: ·) ++
  out1360.map ([[2], [0, 3], [1], [4, 6], [5], [7]] :: ·) ++
  out1361.map ([[2], [0], [3], [1, 4, 6], [5], [7]] :: ·) ++
  out1362.map ([[2], [0], [3], [1, 4, 6], [5, 7]] :: ·) ++ [])

theorem checked1363 : fastSearch 7 12 [2, 0, 3, 1, 4, 6, 5, 7] = out1363 :=
  (fastSearch_step 7 11 [2, 0, 3, 1, 4, 6, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [2, 0, 3, 1, 4, 6, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 11 (afterEvent e)).map (e :: ·)) next1363).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 3], [1, 4], [6], [5], [7]] :: ·)) checked1349)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 3], [1], [4, 6], [5], [7]] :: ·)) checked1360)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [3], [1, 4, 6], [5], [7]] :: ·)) checked1361)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [3], [1, 4, 6], [5, 7]] :: ·)) checked1362)
      (rfl : ([] : List Schedule) = [])))))))

def out1367 : List Schedule := [] ++ (out517.map ([[2], [0, 4], [3, 6], [1], [5], [7]] :: ·) ++
  out477.map ([[2], [0, 4], [3], [6], [1, 5], [7]] :: ·) ++
  out1365.map ([[2], [0], [4], [3, 6], [1, 5], [7]] :: ·) ++
  out1366.map ([[2], [0, 4], [3, 6], [1, 5, 7]] :: ·) ++ [])

theorem checked1367 : fastSearch 7 11 [2, 0, 4, 3, 6, 1, 5, 7] = out1367 :=
  (fastSearch_step 7 10 [2, 0, 4, 3, 6, 1, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [2, 0, 4, 3, 6, 1, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next1367).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 4], [3, 6], [1], [5], [7]] :: ·)) checked517)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 4], [3], [6], [1, 5], [7]] :: ·)) checked477)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [4], [3, 6], [1, 5], [7]] :: ·)) checked1365)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 4], [3, 6], [1, 5, 7]] :: ·)) checked1366)
      (rfl : ([] : List Schedule) = [])))))))

def out1379 : List Schedule := [] ++ (out1368.map ([[0, 4], [2, 3], [6], [1], [5], [7]] :: ·) ++
  out1369.map ([[0, 4], [2], [3, 6], [1], [5], [7]] :: ·) ++
  out1370.map ([[0], [4], [2, 3, 6], [1], [5], [7]] :: ·) ++
  out1371.map ([[0, 4], [2], [3], [6], [1, 5], [7]] :: ·) ++
  out256.map ([[0], [4], [2, 3], [6], [1, 5], [7]] :: ·) ++
  out1372.map ([[0], [4], [2], [3, 6], [1, 5], [7]] :: ·) ++
  out1373.map ([[0, 4], [2, 3, 6], [1, 5], [7]] :: ·) ++
  out1374.map ([[0], [4], [2, 3, 6], [1], [5, 7]] :: ·) ++
  out1375.map ([[0, 4], [2, 3], [6], [1, 5, 7]] :: ·) ++
  out1376.map ([[0, 4], [2], [3, 6], [1, 5, 7]] :: ·) ++
  out1377.map ([[0], [4], [2, 3, 6], [1, 5, 7]] :: ·) ++
  out1378.map ([[0, 4], [2, 3, 6], [1, 5, 7]] :: ·) ++ [])

theorem checked1379 : fastSearch 7 11 [0, 4, 2, 3, 6, 1, 5, 7] = out1379 :=
  (fastSearch_step 7 10 [0, 4, 2, 3, 6, 1, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 4, 2, 3, 6, 1, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next1379).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [2, 3], [6], [1], [5], [7]] :: ·)) checked1368)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [2], [3, 6], [1], [5], [7]] :: ·)) checked1369)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [2, 3, 6], [1], [5], [7]] :: ·)) checked1370)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [2], [3], [6], [1, 5], [7]] :: ·)) checked1371)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [2, 3], [6], [1, 5], [7]] :: ·)) checked256)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [2], [3, 6], [1, 5], [7]] :: ·)) checked1372)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [2, 3, 6], [1, 5], [7]] :: ·)) checked1373)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [2, 3, 6], [1], [5, 7]] :: ·)) checked1374)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [2, 3], [6], [1, 5, 7]] :: ·)) checked1375)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [2], [3, 6], [1, 5, 7]] :: ·)) checked1376)
      (congrArg₂ List.append (congrArg (List.map ([[0], [4], [2, 3, 6], [1, 5, 7]] :: ·)) checked1377)
      (congrArg₂ List.append (congrArg (List.map ([[0, 4], [2, 3, 6], [1, 5, 7]] :: ·)) checked1378)
      (rfl : ([] : List Schedule) = [])))))))))))))))

def out1381 : List Schedule := [] ++ (out1364.map ([[0, 2, 4], [3], [1], [6], [5], [7]] :: ·) ++
  out1367.map ([[0, 2], [4], [3], [1, 6], [5], [7]] :: ·) ++
  out1379.map ([[0], [2, 4], [3], [1, 6], [5], [7]] :: ·) ++
  out1380.map ([[0, 2, 4], [3], [1], [6], [5, 7]] :: ·) ++ [])

theorem checked1381 : fastSearch 7 12 [0, 2, 4, 3, 1, 6, 5, 7] = out1381 :=
  (fastSearch_step 7 11 [0, 2, 4, 3, 1, 6, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [0, 2, 4, 3, 1, 6, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 11 (afterEvent e)).map (e :: ·)) next1381).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 4], [3], [1], [6], [5], [7]] :: ·)) checked1364)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2], [4], [3], [1, 6], [5], [7]] :: ·)) checked1367)
      (congrArg₂ List.append (congrArg (List.map ([[0], [2, 4], [3], [1, 6], [5], [7]] :: ·)) checked1379)
      (congrArg₂ List.append (congrArg (List.map ([[0, 2, 4], [3], [1], [6], [5, 7]] :: ·)) checked1380)
      (rfl : ([] : List Schedule) = [])))))))

def out1386 : List Schedule := [] ++ (out1382.map ([[2], [0, 6], [3], [1, 4], [5], [7]] :: ·) ++
  out1383.map ([[2], [0, 6], [3], [1], [4, 5], [7]] :: ·) ++
  out1384.map ([[2], [0], [6], [3], [1, 4, 5], [7]] :: ·) ++
  out1385.map ([[2], [0, 6], [3], [1, 4, 5, 7]] :: ·) ++ [])

theorem checked1386 : fastSearch 7 11 [2, 0, 6, 3, 1, 4, 5, 7] = out1386 :=
  (fastSearch_step 7 10 [2, 0, 6, 3, 1, 4, 5, 7]).trans (
    (congrArg (fun evs : List Event =>
      (if [2, 0, 6, 3, 1, 4, 5, 7] = terminalOrder then [[]] else []) ++
        evs.flatMap fun e => (fastSearch 7 10 (afterEvent e)).map (e :: ·)) next1386).trans (
      congrArg (fun tails : List Schedule => [] ++ tails)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 6], [3], [1, 4], [5], [7]] :: ·)) checked1382)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 6], [3], [1], [4, 5], [7]] :: ·)) checked1383)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0], [6], [3], [1, 4, 5], [7]] :: ·)) checked1384)
      (congrArg₂ List.append (congrArg (List.map ([[2], [0, 6], [3], [1, 4, 5, 7]] :: ·)) checked1385)
      (rfl : ([] : List Schedule) = [])))))))

end MarkedDeterminantCoverage7
