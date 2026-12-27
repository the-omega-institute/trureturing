/- GID: D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPActualSmallCapOwnerGroup0
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/PhysicalCap/CFMPActualSmallCapOwnerGroup0
   mirror-E: none(waiver:finite-literal-owner-floor-certificate)
   anchors: []
   utility: none
   digest: Literal complete actual owner floor words for owner indices 0 through 4. -/
import D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPActualSmallCapCertificate

namespace D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPActualSmallCapOwnerGroup0
open D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPActualSmallCapCertificate
open CFMPMixedSplice
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

private theorem rowCheck0_0 : ([0,81,1,82,2,80] : List Nat).map (floorActual 0 1) = [946,1135,1178,1178,1167,991] := by decide
private theorem rowCheck0 : ownerFloorWord 0 1 [0,1,2] = [946,1135,1178,1178,1167,991] := by
  change ([0,81,1,82,2,80]).map (floorActual 0 1) = [946,1135,1178,1178,1167,991]
  simp only [rowCheck0_0] <;> decide
private theorem rowCheck1_0 : ([3,95,15,109,29,94,14,105] : List Nat).map (floorActual 0 1) = [36,42,42,44,42,40,42,42] := by decide
private theorem rowCheck1_8 : ([25,116,36,119,39,114,34,108] : List Nat).map (floorActual 0 1) = [42,42,42,43,42,42,44,44] := by decide
private theorem rowCheck1_16 : ([28,91,11,104,24,86,6,100] : List Nat).map (floorActual 0 1) = [44,44,44,42,42,44,41,41] := by decide
private theorem rowCheck1_24 : ([20,117,37,87,7,93,13,85] : List Nat).map (floorActual 0 1) = [43,43,43,43,44,44,43,43] := by decide
private theorem rowCheck1_32 : ([41,122,68,131,51,144,64,126] : List Nat).map (floorActual 0 1) = [44,44,44,44,44,42,42,44] := by decide
private theorem rowCheck1_40 : ([46,140,60,157,77,127,47,133] : List Nat).map (floorActual 0 1) = [42,42,43,43,44,44,44,44] := by decide
private theorem rowCheck1_48 : ([53,125,45,155,75,153,73,129] : List Nat).map (floorActual 0 1) = [43,43,44,42,42,43,42,43] := by decide
private theorem rowCheck1_56 : ([49,136,56,130,50,150,70,124] : List Nat).map (floorActual 0 1) = [44,43,42,43,42,42,44,36] := by decide
private theorem rowCheck1_64 : ([44,158,78,151,71,139,59,146] : List Nat).map (floorActual 0 1) = [35,43,44,44,44,41,40,42] := by decide
private theorem rowCheck1_72 : ([66,147,67,142,62,152,72,128] : List Nat).map (floorActual 0 1) = [44,44,44,44,44,44,43,41] := by decide
private theorem rowCheck1_80 : ([48,132,52,141,61,143,63,137] : List Nat).map (floorActual 0 1) = [42,43,43,44,44,41,41,44] := by decide
private theorem rowCheck1_88 : ([57,138,58,123,43,135,55,149] : List Nat).map (floorActual 0 1) = [43,40,41,37,37,42,42,44] := by decide
private theorem rowCheck1_96 : ([69,134,54,145,65,156,76,159] : List Nat).map (floorActual 0 1) = [42,40,43,43,42,42,43,44] := by decide
private theorem rowCheck1_104 : ([79,154,74,148,42,120,40,121] : List Nat).map (floorActual 0 1) = [42,40,41,41,41,36,34,42] := by decide
private theorem rowCheck1_112 : ([5,115,35,113,33,89,9,96] : List Nat).map (floorActual 0 1) = [44,42,41,42,42,43,44,43] := by decide
private theorem rowCheck1_120 : ([16,90,10,110,30,84,4,118] : List Nat).map (floorActual 0 1) = [42,43,41,41,44,36,35,43] := by decide
private theorem rowCheck1_128 : ([38,111,31,99,19,106,26,107] : List Nat).map (floorActual 0 1) = [44,44,44,44,42,42,43,43] := by decide
private theorem rowCheck1_136 : ([27,102,22,112,32,88,8,92] : List Nat).map (floorActual 0 1) = [43,43,43,43,43,41,42,43] := by decide
private theorem rowCheck1_144 : ([12,101,21,103,23,97,17,98] : List Nat).map (floorActual 0 1) = [43,44,44,44,44,44,43,40] := by decide
private theorem rowCheck1_152 : ([18,83] : List Nat).map (floorActual 0 1) = [41,36] := by decide
private theorem rowCheck1 : ownerFloorWord 0 1 [3,15,29,14,25,36,39,34,28,11,24,6,20,37,7,13,41,68,51,64,46,60,77,47,53,45,75,73,49,56,50,70,44,78,71,59,66,67,62,72,48,52,61,63,57,58,43,55,69,54,65,76,79,74,42,40,5,35,33,9,16,10,30,4,38,31,19,26,27,22,32,8,12,21,23,17,18] = [36,42,42,44,42,40,42,42,42,42,42,43,42,42,44,44,44,44,44,42,42,44,41,41,43,43,43,43,44,44,43,43,44,44,44,44,44,42,42,44,42,42,43,43,44,44,44,44,43,43,44,42,42,43,42,43,44,43,42,43,42,42,44,36,35,43,44,44,44,41,40,42,44,44,44,44,44,44,43,41,42,43,43,44,44,41,41,44,43,40,41,37,37,42,42,44,42,40,43,43,42,42,43,44,42,40,41,41,41,36,34,42,44,42,41,42,42,43,44,43,42,43,41,41,44,36,35,43,44,44,44,44,42,42,43,43,43,43,43,43,43,41,42,43,43,44,44,44,44,44,43,40,41,36] := by
  change ([3,95,15,109,29,94,14,105] ++ [25,116,36,119,39,114,34,108] ++ [28,91,11,104,24,86,6,100] ++ [20,117,37,87,7,93,13,85] ++ [41,122,68,131,51,144,64,126] ++ [46,140,60,157,77,127,47,133] ++ [53,125,45,155,75,153,73,129] ++ [49,136,56,130,50,150,70,124] ++ [44,158,78,151,71,139,59,146] ++ [66,147,67,142,62,152,72,128] ++ [48,132,52,141,61,143,63,137] ++ [57,138,58,123,43,135,55,149] ++ [69,134,54,145,65,156,76,159] ++ [79,154,74,148,42,120,40,121] ++ [5,115,35,113,33,89,9,96] ++ [16,90,10,110,30,84,4,118] ++ [38,111,31,99,19,106,26,107] ++ [27,102,22,112,32,88,8,92] ++ [12,101,21,103,23,97,17,98] ++ [18,83]).map (floorActual 0 1) = [36,42,42,44,42,40,42,42,42,42,42,43,42,42,44,44,44,44,44,42,42,44,41,41,43,43,43,43,44,44,43,43,44,44,44,44,44,42,42,44,42,42,43,43,44,44,44,44,43,43,44,42,42,43,42,43,44,43,42,43,42,42,44,36,35,43,44,44,44,41,40,42,44,44,44,44,44,44,43,41,42,43,43,44,44,41,41,44,43,40,41,37,37,42,42,44,42,40,43,43,42,42,43,44,42,40,41,41,41,36,34,42,44,42,41,42,42,43,44,43,42,43,41,41,44,36,35,43,44,44,44,44,42,42,43,43,43,43,43,43,43,41,42,43,43,44,44,44,44,44,43,40,41,36]
  simp only [List.map_append, rowCheck1_0, rowCheck1_8, rowCheck1_16, rowCheck1_24, rowCheck1_32, rowCheck1_40, rowCheck1_48, rowCheck1_56, rowCheck1_64, rowCheck1_72, rowCheck1_80, rowCheck1_88, rowCheck1_96, rowCheck1_104, rowCheck1_112, rowCheck1_120, rowCheck1_128, rowCheck1_136, rowCheck1_144, rowCheck1_152] <;> decide
private theorem rowCheck2_0 : ([0,110,30,111,31,116,36,102] : List Nat).map (floorActual 0 2) = [30,43,53,53,53,51,51,53] := by decide
private theorem rowCheck2_8 : ([22,86,6,106,26,113,33,101] : List Nat).map (floorActual 0 2) = [50,50,43,43,53,51,51,53] := by decide
private theorem rowCheck2_16 : ([21,107,27,109,29,100,20,82] : List Nat).map (floorActual 0 2) = [53,53,53,53,48,48,53,44] := by decide
private theorem rowCheck2_24 : ([2,84,4,99,19,114,34,103] : List Nat).map (floorActual 0 2) = [44,43,43,53,48,48,53,53] := by decide
private theorem rowCheck2_32 : ([23,108,28,112,32,89,9,117] : List Nat).map (floorActual 0 2) = [53,53,53,53,53,53,53,53] := by decide
private theorem rowCheck2_40 : ([37,93,13,105,25,92,12,97] : List Nat).map (floorActual 0 2) = [53,53,53,51,51,51,51,53] := by decide
private theorem rowCheck2_48 : ([17,85,41,130,50,134,54,136] : List Nat).map (floorActual 0 2) = [50,50,53,53,51,49,51,51] := by decide
private theorem rowCheck2_56 : ([56,120,40,150,70,151,71,156] : List Nat).map (floorActual 0 2) = [51,44,35,43,53,53,53,51] := by decide
private theorem rowCheck2_64 : ([76,142,62,126,46,146,66,153] : List Nat).map (floorActual 0 2) = [51,53,53,53,43,43,53,51] := by decide
private theorem rowCheck2_72 : ([73,141,61,147,67,149,69,140] : List Nat).map (floorActual 0 2) = [51,53,53,53,53,53,51,51] := by decide
private theorem rowCheck2_80 : ([60,122,68,152,72,129,49,157] : List Nat).map (floorActual 0 2) = [53,53,53,53,53,53,53,53] := by decide
private theorem rowCheck2_88 : ([77,133,53,145,65,132,52,137] : List Nat).map (floorActual 0 2) = [53,53,53,51,51,51,51,53] := by decide
private theorem rowCheck2_96 : ([57,125,45,123,43,127,47,158] : List Nat).map (floorActual 0 2) = [53,53,44,36,44,53,53,53] := by decide
private theorem rowCheck2_104 : ([78,131,51,159,79,121,5,83] : List Nat).map (floorActual 0 2) = [53,53,53,53,51,51,44,36] := by decide
private theorem rowCheck2_112 : ([3,87,7,118,38,91,11,119] : List Nat).map (floorActual 0 2) = [43,53,50,50,53,53,53,53] := by decide
private theorem rowCheck2_120 : ([39,81,1,90,10,94,14,96] : List Nat).map (floorActual 0 2) = [50,42,44,53,50,49,51,51] := by decide
private theorem rowCheck2_128 : ([16,80] : List Nat).map (floorActual 0 2) = [51,40] := by decide
private theorem rowCheck2 : ownerFloorWord 0 2 [0,30,31,36,22,6,26,33,21,27,29,20,2,4,19,34,23,28,32,9,37,13,25,12,17,41,50,54,56,40,70,71,76,62,46,66,73,61,67,69,60,68,72,49,77,53,65,52,57,45,43,47,78,51,79,5,3,7,38,11,39,1,10,14,16] = [30,43,53,53,53,51,51,53,50,50,43,43,53,51,51,53,53,53,53,53,48,48,53,44,44,43,43,53,48,48,53,53,53,53,53,53,53,53,53,53,53,53,53,51,51,51,51,53,50,50,53,53,51,49,51,51,51,44,35,43,53,53,53,51,51,53,53,53,43,43,53,51,51,53,53,53,53,53,51,51,53,53,53,53,53,53,53,53,53,53,53,51,51,51,51,53,53,53,44,36,44,53,53,53,53,53,53,53,51,51,44,36,43,53,50,50,53,53,53,53,50,42,44,53,50,49,51,51,51,40] := by
  change ([0,110,30,111,31,116,36,102] ++ [22,86,6,106,26,113,33,101] ++ [21,107,27,109,29,100,20,82] ++ [2,84,4,99,19,114,34,103] ++ [23,108,28,112,32,89,9,117] ++ [37,93,13,105,25,92,12,97] ++ [17,85,41,130,50,134,54,136] ++ [56,120,40,150,70,151,71,156] ++ [76,142,62,126,46,146,66,153] ++ [73,141,61,147,67,149,69,140] ++ [60,122,68,152,72,129,49,157] ++ [77,133,53,145,65,132,52,137] ++ [57,125,45,123,43,127,47,158] ++ [78,131,51,159,79,121,5,83] ++ [3,87,7,118,38,91,11,119] ++ [39,81,1,90,10,94,14,96] ++ [16,80]).map (floorActual 0 2) = [30,43,53,53,53,51,51,53,50,50,43,43,53,51,51,53,53,53,53,53,48,48,53,44,44,43,43,53,48,48,53,53,53,53,53,53,53,53,53,53,53,53,53,51,51,51,51,53,50,50,53,53,51,49,51,51,51,44,35,43,53,53,53,51,51,53,53,53,43,43,53,51,51,53,53,53,53,53,51,51,53,53,53,53,53,53,53,53,53,53,53,51,51,51,51,53,53,53,44,36,44,53,53,53,53,53,53,53,51,51,44,36,43,53,50,50,53,53,53,53,50,42,44,53,50,49,51,51,51,40]
  simp only [List.map_append, rowCheck2_0, rowCheck2_8, rowCheck2_16, rowCheck2_24, rowCheck2_32, rowCheck2_40, rowCheck2_48, rowCheck2_56, rowCheck2_64, rowCheck2_72, rowCheck2_80, rowCheck2_88, rowCheck2_96, rowCheck2_104, rowCheck2_112, rowCheck2_120, rowCheck2_128] <;> decide
private theorem rowCheck3_0 : ([8,104,24,115,35,95,15,98] : List Nat).map (floorActual 0 2) = [663,663,663,663,663,663,663,645] := by decide
private theorem rowCheck3_8 : ([18,88] : List Nat).map (floorActual 0 2) = [645,663] := by decide
private theorem rowCheck3 : ownerFloorWord 0 2 [8,24,35,15,18] = [663,663,663,663,663,663,663,645,645,663] := by
  change ([8,104,24,115,35,95,15,98] ++ [18,88]).map (floorActual 0 2) = [663,663,663,663,663,663,663,645,645,663]
  simp only [List.map_append, rowCheck3_0, rowCheck3_8] <;> decide
private theorem rowCheck4_0 : ([42,124,44,139,59,154,74,143] : List Nat).map (floorActual 0 2) = [686,577,577,686,660,660,686,686] := by decide
private theorem rowCheck4_8 : ([63,148] : List Nat).map (floorActual 0 2) = [686,686] := by decide
private theorem rowCheck4 : ownerFloorWord 0 2 [42,44,59,74,63] = [686,577,577,686,660,660,686,686,686,686] := by
  change ([42,124,44,139,59,154,74,143] ++ [63,148]).map (floorActual 0 2) = [686,577,577,686,660,660,686,686,686,686]
  simp only [List.map_append, rowCheck4_0, rowCheck4_8] <;> decide

theorem actual_owner_group0_words :
    (ownerFloorWord 0 1 [0,1,2] = [946,1135,1178,1178,1167,991]) ∧
    (ownerFloorWord 0 1 [3,15,29,14,25,36,39,34,28,11,24,6,20,37,7,13,41,68,51,64,46,60,77,47,53,45,75,73,49,56,50,70,44,78,71,59,66,67,62,72,48,52,61,63,57,58,43,55,69,54,65,76,79,74,42,40,5,35,33,9,16,10,30,4,38,31,19,26,27,22,32,8,12,21,23,17,18] = [36,42,42,44,42,40,42,42,42,42,42,43,42,42,44,44,44,44,44,42,42,44,41,41,43,43,43,43,44,44,43,43,44,44,44,44,44,42,42,44,42,42,43,43,44,44,44,44,43,43,44,42,42,43,42,43,44,43,42,43,42,42,44,36,35,43,44,44,44,41,40,42,44,44,44,44,44,44,43,41,42,43,43,44,44,41,41,44,43,40,41,37,37,42,42,44,42,40,43,43,42,42,43,44,42,40,41,41,41,36,34,42,44,42,41,42,42,43,44,43,42,43,41,41,44,36,35,43,44,44,44,44,42,42,43,43,43,43,43,43,43,41,42,43,43,44,44,44,44,44,43,40,41,36]) ∧
    (ownerFloorWord 0 2 [0,30,31,36,22,6,26,33,21,27,29,20,2,4,19,34,23,28,32,9,37,13,25,12,17,41,50,54,56,40,70,71,76,62,46,66,73,61,67,69,60,68,72,49,77,53,65,52,57,45,43,47,78,51,79,5,3,7,38,11,39,1,10,14,16] = [30,43,53,53,53,51,51,53,50,50,43,43,53,51,51,53,53,53,53,53,48,48,53,44,44,43,43,53,48,48,53,53,53,53,53,53,53,53,53,53,53,53,53,51,51,51,51,53,50,50,53,53,51,49,51,51,51,44,35,43,53,53,53,51,51,53,53,53,43,43,53,51,51,53,53,53,53,53,51,51,53,53,53,53,53,53,53,53,53,53,53,51,51,51,51,53,53,53,44,36,44,53,53,53,53,53,53,53,51,51,44,36,43,53,50,50,53,53,53,53,50,42,44,53,50,49,51,51,51,40]) ∧
    (ownerFloorWord 0 2 [8,24,35,15,18] = [663,663,663,663,663,663,663,645,645,663]) ∧
    (ownerFloorWord 0 2 [42,44,59,74,63] = [686,577,577,686,660,660,686,686,686,686]) := by
  exact ⟨rowCheck0, rowCheck1, rowCheck2, rowCheck3, rowCheck4⟩

end D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPActualSmallCapOwnerGroup0
