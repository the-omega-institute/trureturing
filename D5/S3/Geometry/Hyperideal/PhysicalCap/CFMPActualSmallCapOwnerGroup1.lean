/- GID: D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPActualSmallCapOwnerGroup1
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/PhysicalCap/CFMPActualSmallCapOwnerGroup1
   mirror-E: none(waiver:finite-literal-owner-floor-certificate)
   anchors: []
   utility: none
   digest: Literal complete actual owner floor words for owner indices 5 through 9. -/
import D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPActualSmallCapCertificate

namespace D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPActualSmallCapOwnerGroup1
open D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPActualSmallCapCertificate
open CFMPMixedSplice
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

private theorem rowCheck5_0 : ([48,144,64,155,75,135,55,138] : List Nat).map (floorActual 0 2) = [663,663,663,663,663,663,663,645] := by decide
private theorem rowCheck5_8 : ([58,128] : List Nat).map (floorActual 0 2) = [645,663] := by decide
private theorem rowCheck5 : ownerFloorWord 0 2 [48,64,75,55,58] = [663,663,663,663,663,663,663,645,645,663] := by
  change ([48,144,64,155,75,135,55,138] ++ [58,128]).map (floorActual 0 2) = [663,663,663,663,663,663,663,645,645,663]
  simp only [List.map_append, rowCheck5_0, rowCheck5_8] <;> decide
private theorem rowCheck6_0 : ([0,83,3,84,4,80] : List Nat).map (floorActual 0 3) = [841,1052,1223,1223,1211,1045] := by decide
private theorem rowCheck6 : ownerFloorWord 0 3 [0,3,4] = [841,1052,1223,1223,1211,1045] := by
  change ([0,83,3,84,4,80]).map (floorActual 0 3) = [841,1052,1223,1223,1211,1045]
  simp only [rowCheck6_0] <;> decide
private theorem rowCheck7_0 : ([1,109,29,85,41,149,69,125] : List Nat).map (floorActual 0 3) = [47,57,53,53,57,57,56,56] := by decide
private theorem rowCheck7_8 : ([45,146,66,152,72,130,50,127] : List Nat).map (floorActual 0 3) = [47,47,57,57,56,56,57,57] := by decide
private theorem rowCheck7_16 : ([47,154,74,141,61,144,64,139] : List Nat).map (floorActual 0 3) = [57,53,53,57,57,54,54,53] := by decide
private theorem rowCheck7_24 : ([59,142,62,140,60,128,48,131] : List Nat).map (floorActual 0 3) = [53,57,57,57,56,53,54,57] := by decide
private theorem rowCheck7_32 : ([51,137,57,158,78,155,75,147] : List Nat).map (floorActual 0 3) = [57,57,56,56,57,54,54,57] := by decide
private theorem rowCheck7_40 : ([67,159,79,151,71,148,42,157] : List Nat).map (floorActual 0 3) = [57,57,57,57,57,53,53,56] := by decide
private theorem rowCheck7_48 : ([77,126,46,150,70,122,68,143] : List Nat).map (floorActual 0 3) = [57,57,47,47,57,57,57,53] := by decide
private theorem rowCheck7_56 : ([63,135,55,133,53,129,49,121] : List Nat).map (floorActual 0 3) = [53,54,54,57,56,56,57,57] := by decide
private theorem rowCheck7_64 : ([5,106,26,112,32,90,10,87] : List Nat).map (floorActual 0 3) = [47,47,56,56,56,56,56,56] := by decide
private theorem rowCheck7_72 : ([7,114,34,101,21,104,24,99] : List Nat).map (floorActual 0 3) = [53,53,57,57,57,53,53,57] := by decide
private theorem rowCheck7_80 : ([19,86,6,110,30,82,2,117] : List Nat).map (floorActual 0 3) = [53,53,46,46,57,47,46,56] := by decide
private theorem rowCheck7_88 : ([37,102,22,100,20,88,8,91] : List Nat).map (floorActual 0 3) = [56,56,53,53,56,53,53,57] := by decide
private theorem rowCheck7_96 : ([11,97,17,118,38,115,35,107] : List Nat).map (floorActual 0 3) = [57,57,53,53,57,53,52,56] := by decide
private theorem rowCheck7_104 : ([27,119,39,111,31,108,28,103] : List Nat).map (floorActual 0 3) = [56,56,57,57,57,57,57,57] := by decide
private theorem rowCheck7_112 : ([23,95,15,93,13,89,9,81] : List Nat).map (floorActual 0 3) = [57,53,53,57,56,56,57,47] := by decide
private theorem rowCheck7 : ownerFloorWord 0 3 [1,29,41,69,45,66,72,50,47,74,61,64,59,62,60,48,51,57,78,75,67,79,71,42,77,46,70,68,63,55,53,49,5,26,32,10,7,34,21,24,19,6,30,2,37,22,20,8,11,17,38,35,27,39,31,28,23,15,13,9] = [47,57,53,53,57,57,56,56,47,47,57,57,56,56,57,57,57,53,53,57,57,54,54,53,53,57,57,57,56,53,54,57,57,57,56,56,57,54,54,57,57,57,57,57,57,53,53,56,57,57,47,47,57,57,57,53,53,54,54,57,56,56,57,57,47,47,56,56,56,56,56,56,53,53,57,57,57,53,53,57,53,53,46,46,57,47,46,56,56,56,53,53,56,53,53,57,57,57,53,53,57,53,52,56,56,56,57,57,57,57,57,57,57,53,53,57,56,56,57,47] := by
  change ([1,109,29,85,41,149,69,125] ++ [45,146,66,152,72,130,50,127] ++ [47,154,74,141,61,144,64,139] ++ [59,142,62,140,60,128,48,131] ++ [51,137,57,158,78,155,75,147] ++ [67,159,79,151,71,148,42,157] ++ [77,126,46,150,70,122,68,143] ++ [63,135,55,133,53,129,49,121] ++ [5,106,26,112,32,90,10,87] ++ [7,114,34,101,21,104,24,99] ++ [19,86,6,110,30,82,2,117] ++ [37,102,22,100,20,88,8,91] ++ [11,97,17,118,38,115,35,107] ++ [27,119,39,111,31,108,28,103] ++ [23,95,15,93,13,89,9,81]).map (floorActual 0 3) = [47,57,53,53,57,57,56,56,47,47,57,57,56,56,57,57,57,53,53,57,57,54,54,53,53,57,57,57,56,53,54,57,57,57,56,56,57,54,54,57,57,57,57,57,57,53,53,56,57,57,47,47,57,57,57,53,53,54,54,57,56,56,57,57,47,47,56,56,56,56,56,56,53,53,57,57,57,53,53,57,53,53,46,46,57,47,46,56,56,56,53,53,56,53,53,57,57,57,53,53,57,53,52,56,56,56,57,57,57,57,57,57,57,53,53,57,56,56,57,47]
  simp only [List.map_append, rowCheck7_0, rowCheck7_8, rowCheck7_16, rowCheck7_24, rowCheck7_32, rowCheck7_40, rowCheck7_48, rowCheck7_56, rowCheck7_64, rowCheck7_72, rowCheck7_80, rowCheck7_88, rowCheck7_96, rowCheck7_104, rowCheck7_112] <;> decide
private theorem rowCheck8_0 : ([12,96,16,94,14,113,33,116] : List Nat).map (floorActual 0 3) = [479,479,473,473,472,472,473,473] := by decide
private theorem rowCheck8_8 : ([36,105,25,98,18,92] : List Nat).map (floorActual 0 3) = [472,472,473,448,453,479] := by decide
private theorem rowCheck8 : ownerFloorWord 0 3 [12,16,14,33,36,25,18] = [479,479,473,473,472,472,473,473,472,472,473,448,453,479] := by
  change ([12,96,16,94,14,113,33,116] ++ [36,105,25,98,18,92]).map (floorActual 0 3) = [479,479,473,473,472,472,473,473,472,472,473,448,453,479]
  simp only [List.map_append, rowCheck8_0, rowCheck8_8] <;> decide
private theorem rowCheck9_0 : ([40,123,43,124,44,120] : List Nat).map (floorActual 0 3) = [1012,1012,1176,1121,1109,1164] := by decide
private theorem rowCheck9 : ownerFloorWord 0 3 [40,43,44] = [1012,1012,1176,1121,1109,1164] := by
  change ([40,123,43,124,44,120]).map (floorActual 0 3) = [1012,1012,1176,1121,1109,1164]
  simp only [rowCheck9_0] <;> decide

theorem actual_owner_group1_words :
    (ownerFloorWord 0 2 [48,64,75,55,58] = [663,663,663,663,663,663,663,645,645,663]) ∧
    (ownerFloorWord 0 3 [0,3,4] = [841,1052,1223,1223,1211,1045]) ∧
    (ownerFloorWord 0 3 [1,29,41,69,45,66,72,50,47,74,61,64,59,62,60,48,51,57,78,75,67,79,71,42,77,46,70,68,63,55,53,49,5,26,32,10,7,34,21,24,19,6,30,2,37,22,20,8,11,17,38,35,27,39,31,28,23,15,13,9] = [47,57,53,53,57,57,56,56,47,47,57,57,56,56,57,57,57,53,53,57,57,54,54,53,53,57,57,57,56,53,54,57,57,57,56,56,57,54,54,57,57,57,57,57,57,53,53,56,57,57,47,47,57,57,57,53,53,54,54,57,56,56,57,57,47,47,56,56,56,56,56,56,53,53,57,57,57,53,53,57,53,53,46,46,57,47,46,56,56,56,53,53,56,53,53,57,57,57,53,53,57,53,52,56,56,56,57,57,57,57,57,57,57,53,53,57,56,56,57,47]) ∧
    (ownerFloorWord 0 3 [12,16,14,33,36,25,18] = [479,479,473,473,472,472,473,473,472,472,473,448,453,479]) ∧
    (ownerFloorWord 0 3 [40,43,44] = [1012,1012,1176,1121,1109,1164]) := by
  exact ⟨rowCheck5, rowCheck6, rowCheck7, rowCheck8, rowCheck9⟩

end D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPActualSmallCapOwnerGroup1
