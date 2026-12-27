/- GID: D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPActualSmallCapOwnerGroup3
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/PhysicalCap/CFMPActualSmallCapOwnerGroup3
   mirror-E: none(waiver:finite-literal-owner-floor-certificate)
   anchors: []
   utility: none
   digest: Literal complete actual owner floor words for owner indices 15 through 19. -/
import D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPActualSmallCapCertificate

namespace D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPActualSmallCapOwnerGroup3
open D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPActualSmallCapCertificate
open CFMPMixedSplice
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

private theorem rowCheck15_0 : ([0,83,18,92,8,91,28,103] : List Nat).map (floorActual 1 3) = [94,125,161,161,166,166,166,166] := by decide
private theorem rowCheck15_8 : ([21,104,11,97,23,95,3,84] : List Nat).map (floorActual 1 3) = [166,166,166,166,166,166,136,136] := by decide
private theorem rowCheck15_16 : ([30,82,1,109,15,93,7,114] : List Nat).map (floorActual 1 3) = [166,138,138,166,166,166,157,150] := by decide
private theorem rowCheck15_24 : ([39,111,38,115,5,106,19,86] : List Nat).map (floorActual 1 3) = [158,166,166,166,137,131,150,157] := by decide
private theorem rowCheck15_32 : ([24,99,31,108,34,101,12,96] : List Nat).map (floorActual 1 3) = [166,166,166,166,166,166,161,161] := by decide
private theorem rowCheck15_40 : ([9,81] : List Nat).map (floorActual 1 3) = [166,135] := by decide
private theorem rowCheck15 : ownerFloorWord 1 3 [0,18,8,28,21,11,23,3,30,1,15,7,39,38,5,19,24,31,34,12,9] = [94,125,161,161,166,166,166,166,166,166,166,166,166,166,136,136,166,138,138,166,166,166,157,150,158,166,166,166,137,131,150,157,166,166,166,166,166,166,161,161,166,135] := by
  change ([0,83,18,92,8,91,28,103] ++ [21,104,11,97,23,95,3,84] ++ [30,82,1,109,15,93,7,114] ++ [39,111,38,115,5,106,19,86] ++ [24,99,31,108,34,101,12,96] ++ [9,81]).map (floorActual 1 3) = [94,125,161,161,166,166,166,166,166,166,166,166,166,166,136,136,166,138,138,166,166,166,157,150,158,166,166,166,137,131,150,157,166,166,166,166,166,166,161,161,166,135]
  simp only [List.map_append, rowCheck15_0, rowCheck15_8, rowCheck15_16, rowCheck15_24, rowCheck15_32, rowCheck15_40] <;> decide
private theorem rowCheck16_0 : ([2,117,20,88,32,90,16,94] : List Nat).map (floorActual 1 3) = [291,349,349,349,349,349,340,323] := by decide
private theorem rowCheck16_8 : ([29,85,13,89,33,116,25,98] : List Nat).map (floorActual 1 3) = [315,330,349,349,340,340,340,340] := by decide
private theorem rowCheck16_16 : ([17,118,4,80] : List Nat).map (floorActual 1 3) = [330,330,287,239] := by decide
private theorem rowCheck16 : ownerFloorWord 1 3 [2,20,32,16,29,13,33,25,17,4] = [291,349,349,349,349,349,340,323,315,330,349,349,340,340,340,340,330,330,287,239] := by
  change ([2,117,20,88,32,90,16,94] ++ [29,85,13,89,33,116,25,98] ++ [17,118,4,80]).map (floorActual 1 3) = [291,349,349,349,349,349,340,323,315,330,349,349,340,340,340,340,330,330,287,239]
  simp only [List.map_append, rowCheck16_0, rowCheck16_8, rowCheck16_16] <;> decide
private theorem rowCheck17_0 : ([6,110,10,87,37,102,27,119] : List Nat).map (floorActual 1 3) = [302,302,364,381,381,381,381,381] := by decide
private theorem rowCheck17_8 : ([36,105,14,113,35,107,26,112] : List Nat).map (floorActual 1 3) = [371,371,371,371,381,381,381,381] := by decide
private theorem rowCheck17_16 : ([22,100] : List Nat).map (floorActual 1 3) = [361,344] := by decide
private theorem rowCheck17 : ownerFloorWord 1 3 [6,10,37,27,36,14,35,26,22] = [302,302,364,381,381,381,381,381,371,371,371,371,381,381,381,381,361,344] := by
  change ([6,110,10,87,37,102,27,119] ++ [36,105,14,113,35,107,26,112] ++ [22,100]).map (floorActual 1 3) = [302,302,364,381,381,381,381,381,371,371,371,371,381,381,381,381,361,344]
  simp only [List.map_append, rowCheck17_0, rowCheck17_8, rowCheck17_16] <;> decide
private theorem rowCheck18_0 : ([40,123,58,132,48,131,68,143] : List Nat).map (floorActual 1 3) = [82,87,110,110,113,113,113,113] := by decide
private theorem rowCheck18_8 : ([61,144,51,137,63,135,43,124] : List Nat).map (floorActual 1 3) = [113,113,113,113,113,113,94,94] := by decide
private theorem rowCheck18_16 : ([70,122,41,149,55,133,47,154] : List Nat).map (floorActual 1 3) = [113,113,113,113,113,113,113,109] := by decide
private theorem rowCheck18_24 : ([79,151,78,155,45,146,59,142] : List Nat).map (floorActual 1 3) = [109,113,113,113,94,90,109,113] := by decide
private theorem rowCheck18_32 : ([67,159,76,145,54,153,75,147] : List Nat).map (floorActual 1 3) = [113,113,110,110,110,110,113,113] := by decide
private theorem rowCheck18_40 : ([66,152,62,140,46,150,50,127] : List Nat).map (floorActual 1 3) = [113,113,113,109,90,90,109,113] := by decide
private theorem rowCheck18_48 : ([77,126,64,139,71,148,74,141] : List Nat).map (floorActual 1 3) = [113,113,113,113,113,113,113,113] := by decide
private theorem rowCheck18_56 : ([52,136,49,121] : List Nat).map (floorActual 1 3) = [110,110,113,109] := by decide
private theorem rowCheck18 : ownerFloorWord 1 3 [40,58,48,68,61,51,63,43,70,41,55,47,79,78,45,59,67,76,54,75,66,62,46,50,77,64,71,74,52,49] = [82,87,110,110,113,113,113,113,113,113,113,113,113,113,94,94,113,113,113,113,113,113,113,109,109,113,113,113,94,90,109,113,113,113,110,110,110,110,113,113,113,113,113,109,90,90,109,113,113,113,113,113,113,113,113,113,110,110,113,109] := by
  change ([40,123,58,132,48,131,68,143] ++ [61,144,51,137,63,135,43,124] ++ [70,122,41,149,55,133,47,154] ++ [79,151,78,155,45,146,59,142] ++ [67,159,76,145,54,153,75,147] ++ [66,152,62,140,46,150,50,127] ++ [77,126,64,139,71,148,74,141] ++ [52,136,49,121]).map (floorActual 1 3) = [82,87,110,110,113,113,113,113,113,113,113,113,113,113,94,94,113,113,113,113,113,113,113,109,109,113,113,113,94,90,109,113,113,113,110,110,110,110,113,113,113,113,113,109,90,90,109,113,113,113,113,113,113,113,113,113,110,110,113,109]
  simp only [List.map_append, rowCheck18_0, rowCheck18_8, rowCheck18_16, rowCheck18_24, rowCheck18_32, rowCheck18_40, rowCheck18_48, rowCheck18_56] <;> decide
private theorem rowCheck19_0 : ([42,157,60,128,72,130,56,134] : List Nat).map (floorActual 1 3) = [339,339,339,339,339,339,330,315] := by decide
private theorem rowCheck19_8 : ([69,125,53,129,73,156,65,138] : List Nat).map (floorActual 1 3) = [325,339,339,339,330,330,330,330] := by decide
private theorem rowCheck19_16 : ([57,158,44,120] : List Nat).map (floorActual 1 3) = [339,339,283,283] := by decide
private theorem rowCheck19 : ownerFloorWord 1 3 [42,60,72,56,69,53,73,65,57,44] = [339,339,339,339,339,339,330,315,325,339,339,339,330,330,330,330,339,339,283,283] := by
  change ([42,157,60,128,72,130,56,134] ++ [69,125,53,129,73,156,65,138] ++ [57,158,44,120]).map (floorActual 1 3) = [339,339,339,339,339,339,330,315,325,339,339,339,330,330,330,330,339,339,283,283]
  simp only [List.map_append, rowCheck19_0, rowCheck19_8, rowCheck19_16] <;> decide

theorem actual_owner_group3_words :
    (ownerFloorWord 1 3 [0,18,8,28,21,11,23,3,30,1,15,7,39,38,5,19,24,31,34,12,9] = [94,125,161,161,166,166,166,166,166,166,166,166,166,166,136,136,166,138,138,166,166,166,157,150,158,166,166,166,137,131,150,157,166,166,166,166,166,166,161,161,166,135]) ∧
    (ownerFloorWord 1 3 [2,20,32,16,29,13,33,25,17,4] = [291,349,349,349,349,349,340,323,315,330,349,349,340,340,340,340,330,330,287,239]) ∧
    (ownerFloorWord 1 3 [6,10,37,27,36,14,35,26,22] = [302,302,364,381,381,381,381,381,371,371,371,371,381,381,381,381,361,344]) ∧
    (ownerFloorWord 1 3 [40,58,48,68,61,51,63,43,70,41,55,47,79,78,45,59,67,76,54,75,66,62,46,50,77,64,71,74,52,49] = [82,87,110,110,113,113,113,113,113,113,113,113,113,113,94,94,113,113,113,113,113,113,113,109,109,113,113,113,94,90,109,113,113,113,110,110,110,110,113,113,113,113,113,109,90,90,109,113,113,113,113,113,113,113,113,113,110,110,113,109]) ∧
    (ownerFloorWord 1 3 [42,60,72,56,69,53,73,65,57,44] = [339,339,339,339,339,339,330,315,325,339,339,339,330,330,330,330,339,339,283,283]) := by
  exact ⟨rowCheck15, rowCheck16, rowCheck17, rowCheck18, rowCheck19⟩

end D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPActualSmallCapOwnerGroup3
