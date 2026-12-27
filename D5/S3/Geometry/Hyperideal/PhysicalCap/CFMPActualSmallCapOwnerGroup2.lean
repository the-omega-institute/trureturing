/- GID: D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPActualSmallCapOwnerGroup2
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/PhysicalCap/CFMPActualSmallCapOwnerGroup2
   mirror-E: none(waiver:finite-literal-owner-floor-certificate)
   anchors: []
   utility: none
   digest: Literal complete actual owner floor words for owner indices 10 through 14. -/
import D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPActualSmallCapCertificate

namespace D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPActualSmallCapOwnerGroup2
open D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPActualSmallCapCertificate
open CFMPMixedSplice
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

private theorem rowCheck10_0 : ([52,136,56,134,54,153,73,156] : List Nat).map (floorActual 0 3) = [477,477,471,471,477,477,471,471] := by decide
private theorem rowCheck10_8 : ([76,145,65,138,58,132] : List Nat).map (floorActual 0 3) = [477,477,471,445,452,477] := by decide
private theorem rowCheck10 : ownerFloorWord 0 3 [52,56,54,73,76,65,58] = [477,477,471,471,477,477,471,471,477,477,471,445,452,477] := by
  change ([52,136,56,134,54,153,73,156] ++ [76,145,65,138,58,132]).map (floorActual 0 3) = [477,477,471,471,477,477,471,471,477,477,471,445,452,477]
  simp only [List.map_append, rowCheck10_0, rowCheck10_8] <;> decide
private theorem rowCheck11_0 : ([0,110,10,94,29,100,6,106] : List Nat).map (floorActual 1 2) = [389,508,608,610,577,576,508,515] := by decide
private theorem rowCheck11_8 : ([19,114,39,81] : List Nat).map (floorActual 1 2) = [584,584,616,517] := by decide
private theorem rowCheck11 : ownerFloorWord 1 2 [0,10,29,6,19,39] = [389,508,608,610,577,576,508,515,584,584,616,517] := by
  change ([0,110,10,94,29,100,6,106] ++ [19,114,39,81]).map (floorActual 1 2) = [389,508,608,610,577,576,508,515,584,584,616,517]
  simp only [List.map_append, rowCheck11_0, rowCheck11_8] <;> decide
private theorem rowCheck12_0 : ([1,90,16,80,2,84,30,111] : List Nat).map (floorActual 1 2) = [83,99,99,83,83,100,100,100] := by decide
private theorem rowCheck12_8 : ([38,91,28,112,22,86,24,115] : List Nat).map (floorActual 1 2) = [100,100,100,98,93,94,94,94] := by decide
private theorem rowCheck12_16 : ([5,83,18,88,32,89,33,101] : List Nat).map (floorActual 1 2) = [83,83,94,93,99,99,99,100] := by decide
private theorem rowCheck12_24 : ([12,97,23,108,34,103,21,107] : List Nat).map (floorActual 1 2) = [100,100,100,100,100,100,100,98] := by decide
private theorem rowCheck12_32 : ([26,113,35,95,3,87,37,93] : List Nat).map (floorActual 1 2) = [98,98,93,94,100,98,98,100] := by decide
private theorem rowCheck12_40 : ([7,118,4,99,31,116,25,92] : List Nat).map (floorActual 1 2) = [94,93,99,100,100,99,99,100] := by decide
private theorem rowCheck12_48 : ([8,104,11,119,36,102,27,109] : List Nat).map (floorActual 1 2) = [94,94,100,98,98,98,98,100] := by decide
private theorem rowCheck12_56 : ([15,98,17,85,13,105,14,96] : List Nat).map (floorActual 1 2) = [94,93,93,93,99,98,98,100] := by decide
private theorem rowCheck12_64 : ([9,117,20,82] : List Nat).map (floorActual 1 2) = [100,99,99,83] := by decide
private theorem rowCheck12 : ownerFloorWord 1 2 [1,16,2,30,38,28,22,24,5,18,32,33,12,23,34,21,26,35,3,37,7,4,31,25,8,11,36,27,15,17,13,14,9,20] = [83,99,99,83,83,100,100,100,100,100,100,98,93,94,94,94,83,83,94,93,99,99,99,100,100,100,100,100,100,100,100,98,98,98,93,94,100,98,98,100,94,93,99,100,100,99,99,100,94,94,100,98,98,98,98,100,94,93,93,93,99,98,98,100,100,99,99,83] := by
  change ([1,90,16,80,2,84,30,111] ++ [38,91,28,112,22,86,24,115] ++ [5,83,18,88,32,89,33,101] ++ [12,97,23,108,34,103,21,107] ++ [26,113,35,95,3,87,37,93] ++ [7,118,4,99,31,116,25,92] ++ [8,104,11,119,36,102,27,109] ++ [15,98,17,85,13,105,14,96] ++ [9,117,20,82]).map (floorActual 1 2) = [83,99,99,83,83,100,100,100,100,100,100,98,93,94,94,94,83,83,94,93,99,99,99,100,100,100,100,100,100,100,100,98,98,98,93,94,100,98,98,100,94,93,99,100,100,99,99,100,94,94,100,98,98,98,98,100,94,93,93,93,99,98,98,100,100,99,99,83]
  simp only [List.map_append, rowCheck12_0, rowCheck12_8, rowCheck12_16, rowCheck12_24, rowCheck12_32, rowCheck12_40, rowCheck12_48, rowCheck12_56, rowCheck12_64] <;> decide
private theorem rowCheck13_0 : ([40,150,50,134,69,140,46,146] : List Nat).map (floorActual 1 2) = [492,492,588,581,581,588,492,492] := by decide
private theorem rowCheck13_8 : ([59,154,79,121] : List Nat).map (floorActual 1 2) = [555,555,588,588] := by decide
private theorem rowCheck13 : ownerFloorWord 1 2 [40,50,69,46,59,79] = [492,492,588,581,581,588,492,492,555,555,588,588] := by
  change ([40,150,50,134,69,140,46,146] ++ [59,154,79,121]).map (floorActual 1 2) = [492,492,588,581,581,588,492,492,555,555,588,588]
  simp only [List.map_append, rowCheck13_0, rowCheck13_8] <;> decide
private theorem rowCheck14_0 : ([41,130,56,120,42,124,70,151] : List Nat).map (floorActual 1 2) = [99,98,98,98,92,93,99,99] := by decide
private theorem rowCheck14_8 : ([78,131,68,152,62,126,64,155] : List Nat).map (floorActual 1 2) = [99,99,99,99,99,99,93,93] := by decide
private theorem rowCheck14_16 : ([45,123,58,128,72,129,73,141] : List Nat).map (floorActual 1 2) = [82,82,93,92,98,98,98,99] := by decide
private theorem rowCheck14_24 : ([52,137,63,148,74,143,61,147] : List Nat).map (floorActual 1 2) = [99,99,93,93,93,93,99,99] := by decide
private theorem rowCheck14_32 : ([66,153,75,135,43,127,77,133] : List Nat).map (floorActual 1 2) = [99,99,93,93,99,99,99,99] := by decide
private theorem rowCheck14_40 : ([47,158,44,139,71,156,65,132] : List Nat).map (floorActual 1 2) = [99,98,92,93,99,98,98,99] := by decide
private theorem rowCheck14_48 : ([48,144,51,159,76,142,67,149] : List Nat).map (floorActual 1 2) = [93,93,99,99,99,99,99,99] := by decide
private theorem rowCheck14_56 : ([55,138,57,125,53,145,54,136] : List Nat).map (floorActual 1 2) = [93,92,98,98,98,99,99,99] := by decide
private theorem rowCheck14_64 : ([49,157,60,122] : List Nat).map (floorActual 1 2) = [99,98,98,99] := by decide
private theorem rowCheck14 : ownerFloorWord 1 2 [41,56,42,70,78,68,62,64,45,58,72,73,52,63,74,61,66,75,43,77,47,44,71,65,48,51,76,67,55,57,53,54,49,60] = [99,98,98,98,92,93,99,99,99,99,99,99,99,99,93,93,82,82,93,92,98,98,98,99,99,99,93,93,93,93,99,99,99,99,93,93,99,99,99,99,99,98,92,93,99,98,98,99,93,93,99,99,99,99,99,99,93,92,98,98,98,99,99,99,99,98,98,99] := by
  change ([41,130,56,120,42,124,70,151] ++ [78,131,68,152,62,126,64,155] ++ [45,123,58,128,72,129,73,141] ++ [52,137,63,148,74,143,61,147] ++ [66,153,75,135,43,127,77,133] ++ [47,158,44,139,71,156,65,132] ++ [48,144,51,159,76,142,67,149] ++ [55,138,57,125,53,145,54,136] ++ [49,157,60,122]).map (floorActual 1 2) = [99,98,98,98,92,93,99,99,99,99,99,99,99,99,93,93,82,82,93,92,98,98,98,99,99,99,93,93,93,93,99,99,99,99,93,93,99,99,99,99,99,98,92,93,99,98,98,99,93,93,99,99,99,99,99,99,93,92,98,98,98,99,99,99,99,98,98,99]
  simp only [List.map_append, rowCheck14_0, rowCheck14_8, rowCheck14_16, rowCheck14_24, rowCheck14_32, rowCheck14_40, rowCheck14_48, rowCheck14_56, rowCheck14_64] <;> decide

theorem actual_owner_group2_words :
    (ownerFloorWord 0 3 [52,56,54,73,76,65,58] = [477,477,471,471,477,477,471,471,477,477,471,445,452,477]) ∧
    (ownerFloorWord 1 2 [0,10,29,6,19,39] = [389,508,608,610,577,576,508,515,584,584,616,517]) ∧
    (ownerFloorWord 1 2 [1,16,2,30,38,28,22,24,5,18,32,33,12,23,34,21,26,35,3,37,7,4,31,25,8,11,36,27,15,17,13,14,9,20] = [83,99,99,83,83,100,100,100,100,100,100,98,93,94,94,94,83,83,94,93,99,99,99,100,100,100,100,100,100,100,100,98,98,98,93,94,100,98,98,100,94,93,99,100,100,99,99,100,94,94,100,98,98,98,98,100,94,93,93,93,99,98,98,100,100,99,99,83]) ∧
    (ownerFloorWord 1 2 [40,50,69,46,59,79] = [492,492,588,581,581,588,492,492,555,555,588,588]) ∧
    (ownerFloorWord 1 2 [41,56,42,70,78,68,62,64,45,58,72,73,52,63,74,61,66,75,43,77,47,44,71,65,48,51,76,67,55,57,53,54,49,60] = [99,98,98,98,92,93,99,99,99,99,99,99,99,99,93,93,82,82,93,92,98,98,98,99,99,99,93,93,93,93,99,99,99,99,93,93,99,99,99,99,99,98,92,93,99,98,98,99,93,93,99,99,99,99,99,99,93,92,98,98,98,99,99,99,99,98,98,99]) := by
  exact ⟨rowCheck10, rowCheck11, rowCheck12, rowCheck13, rowCheck14⟩

end D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPActualSmallCapOwnerGroup2
