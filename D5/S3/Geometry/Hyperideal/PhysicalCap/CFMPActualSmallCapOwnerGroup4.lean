/- GID: D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPActualSmallCapOwnerGroup4
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/PhysicalCap/CFMPActualSmallCapOwnerGroup4
   mirror-E: none(waiver:finite-literal-owner-floor-certificate)
   anchors: []
   utility: none
   digest: Literal complete actual owner floor words for owner indices 20 through 24. -/
import D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPActualSmallCapCertificate

namespace D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPActualSmallCapOwnerGroup4
open D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPActualSmallCapCertificate
open CFMPMixedSplice
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

private theorem rowCheck20_0 : ([0,83,5,106,6,110] : List Nat).map (floorActual 2 3) = [961,1015,1194,1150,1137,1137] := by decide
private theorem rowCheck20 : ownerFloorWord 2 3 [0,5,6] = [961,1015,1194,1150,1137,1137] := by
  change ([0,83,5,106,6,110]).map (floorActual 2 3) = [961,1015,1194,1150,1137,1137]
  simp only [rowCheck20_0] <;> decide
private theorem rowCheck21_0 : ([1,109,27,119,11,97,12,96] : List Nat).map (floorActual 2 3) = [106,106,105,105,106,106,103,103] := by decide
private theorem rowCheck21_8 : ([14,113,26,112,28,103,34,101] : List Nat).map (floorActual 2 3) = [102,102,105,105,106,106,106,106] := by decide
private theorem rowCheck21_16 : ([33,116,31,108,23,95,35,107] : List Nat).map (floorActual 2 3) = [102,102,106,106,106,100,99,105] := by decide
private theorem rowCheck21_24 : ([21,104,8,91,38,115,24,99] : List Nat).map (floorActual 2 3) = [106,100,100,106,106,100,100,106] := by decide
private theorem rowCheck21_32 : ([4,80,16,94,10,87,3,84] : List Nat).map (floorActual 2 3) = [87,87,102,97,100,105,87,87] := by decide
private theorem rowCheck21_40 : ([2,117,9,81,39,111,30,82] : List Nat).map (floorActual 2 3) = [105,105,106,101,101,106,106,106] := by decide
private theorem rowCheck21_48 : ([20,88,18,92,25,98,15,93] : List Nat).map (floorActual 2 3) = [105,99,98,103,102,96,100,106] := by decide
private theorem rowCheck21_56 : ([37,102,36,105,13,89,32,90] : List Nat).map (floorActual 2 3) = [105,105,102,102,105,105,105,105] := by decide
private theorem rowCheck21 : ownerFloorWord 2 3 [1,27,11,12,14,26,28,34,33,31,23,35,21,8,38,24,4,16,10,3,2,9,39,30,20,18,25,15,37,36,13,32] = [106,106,105,105,106,106,103,103,102,102,105,105,106,106,106,106,102,102,106,106,106,100,99,105,106,100,100,106,106,100,100,106,87,87,102,97,100,105,87,87,105,105,106,101,101,106,106,106,105,99,98,103,102,96,100,106,105,105,102,102,105,105,105,105] := by
  change ([1,109,27,119,11,97,12,96] ++ [14,113,26,112,28,103,34,101] ++ [33,116,31,108,23,95,35,107] ++ [21,104,8,91,38,115,24,99] ++ [4,80,16,94,10,87,3,84] ++ [2,117,9,81,39,111,30,82] ++ [20,88,18,92,25,98,15,93] ++ [37,102,36,105,13,89,32,90]).map (floorActual 2 3) = [106,106,105,105,106,106,103,103,102,102,105,105,106,106,106,106,102,102,106,106,106,100,99,105,106,100,100,106,106,100,100,106,87,87,102,97,100,105,87,87,105,105,106,101,101,106,106,106,105,99,98,103,102,96,100,106,105,105,102,102,105,105,105,105]
  simp only [List.map_append, rowCheck21_0, rowCheck21_8, rowCheck21_16, rowCheck21_24, rowCheck21_32, rowCheck21_40, rowCheck21_48, rowCheck21_56] <;> decide
private theorem rowCheck22_0 : ([7,114,19,86,22,100,29,85] : List Nat).map (floorActual 2 3) = [676,646,646,676,666,638,639,668] := by decide
private theorem rowCheck22_8 : ([17,118] : List Nat).map (floorActual 2 3) = [668,668] := by decide
private theorem rowCheck22 : ownerFloorWord 2 3 [7,19,22,29,17] = [676,646,646,676,666,638,639,668,668,668] := by
  change ([7,114,19,86,22,100,29,85] ++ [17,118]).map (floorActual 2 3) = [676,646,646,676,666,638,639,668,668,668]
  simp only [List.map_append, rowCheck22_0, rowCheck22_8] <;> decide
private theorem rowCheck23_0 : ([40,123,45,146,46,150] : List Nat).map (floorActual 2 3) = [970,1017,1181,1142,1142,1142] := by decide
private theorem rowCheck23 : ownerFloorWord 2 3 [40,45,46] = [970,1017,1181,1142,1142,1142] := by
  change ([40,123,45,146,46,150]).map (floorActual 2 3) = [970,1017,1181,1142,1142,1142]
  simp only [rowCheck23_0] <;> decide
private theorem rowCheck24_0 : ([41,149,67,159,51,137,52,136] : List Nat).map (floorActual 2 3) = [92,92,92,92,92,92,89,89] := by decide
private theorem rowCheck24_8 : ([54,153,66,152,68,143,74,141] : List Nat).map (floorActual 2 3) = [89,89,92,92,92,87,87,92] := by decide
private theorem rowCheck24_16 : ([73,156,71,148,63,135,75,147] : List Nat).map (floorActual 2 3) = [88,88,92,87,87,87,87,92] := by decide
private theorem rowCheck24_24 : ([61,144,48,131,78,155,64,139] : List Nat).map (floorActual 2 3) = [92,87,87,92,92,87,87,87] := by decide
private theorem rowCheck24_32 : ([44,120,56,134,50,127,43,124] : List Nat).map (floorActual 2 3) = [72,76,88,84,88,92,76,72] := by decide
private theorem rowCheck24_40 : ([42,157,49,121,79,151,70,122] : List Nat).map (floorActual 2 3) = [85,91,92,88,88,92,92,92] := by decide
private theorem rowCheck24_48 : ([60,128,58,132,65,138,55,133] : List Nat).map (floorActual 2 3) = [91,86,85,89,88,83,87,92] := by decide
private theorem rowCheck24_56 : ([77,126,62,140,69,125,57,158] : List Nat).map (floorActual 2 3) = [92,92,92,88,87,91,91,91] := by decide
private theorem rowCheck24_64 : ([47,154,59,142,76,145,53,129] : List Nat).map (floorActual 2 3) = [92,84,84,92,89,89,91,91] := by decide
private theorem rowCheck24_72 : ([72,130] : List Nat).map (floorActual 2 3) = [91,91] := by decide
private theorem rowCheck24 : ownerFloorWord 2 3 [41,67,51,52,54,66,68,74,73,71,63,75,61,48,78,64,44,56,50,43,42,49,79,70,60,58,65,55,77,62,69,57,47,59,76,53,72] = [92,92,92,92,92,92,89,89,89,89,92,92,92,87,87,92,88,88,92,87,87,87,87,92,92,87,87,92,92,87,87,87,72,76,88,84,88,92,76,72,85,91,92,88,88,92,92,92,91,86,85,89,88,83,87,92,92,92,92,88,87,91,91,91,92,84,84,92,89,89,91,91,91,91] := by
  change ([41,149,67,159,51,137,52,136] ++ [54,153,66,152,68,143,74,141] ++ [73,156,71,148,63,135,75,147] ++ [61,144,48,131,78,155,64,139] ++ [44,120,56,134,50,127,43,124] ++ [42,157,49,121,79,151,70,122] ++ [60,128,58,132,65,138,55,133] ++ [77,126,62,140,69,125,57,158] ++ [47,154,59,142,76,145,53,129] ++ [72,130]).map (floorActual 2 3) = [92,92,92,92,92,92,89,89,89,89,92,92,92,87,87,92,88,88,92,87,87,87,87,92,92,87,87,92,92,87,87,87,72,76,88,84,88,92,76,72,85,91,92,88,88,92,92,92,91,86,85,89,88,83,87,92,92,92,92,88,87,91,91,91,92,84,84,92,89,89,91,91,91,91]
  simp only [List.map_append, rowCheck24_0, rowCheck24_8, rowCheck24_16, rowCheck24_24, rowCheck24_32, rowCheck24_40, rowCheck24_48, rowCheck24_56, rowCheck24_64, rowCheck24_72] <;> decide


theorem actual_owner_group4_words :
    (ownerFloorWord 2 3 [0,5,6] = [961,1015,1194,1150,1137,1137]) ∧
    (ownerFloorWord 2 3 [1,27,11,12,14,26,28,34,33,31,23,35,21,8,38,24,4,16,10,3,2,9,39,30,20,18,25,15,37,36,13,32] = [106,106,105,105,106,106,103,103,102,102,105,105,106,106,106,106,102,102,106,106,106,100,99,105,106,100,100,106,106,100,100,106,87,87,102,97,100,105,87,87,105,105,106,101,101,106,106,106,105,99,98,103,102,96,100,106,105,105,102,102,105,105,105,105]) ∧
    (ownerFloorWord 2 3 [7,19,22,29,17] = [676,646,646,676,666,638,639,668,668,668]) ∧
    (ownerFloorWord 2 3 [40,45,46] = [970,1017,1181,1142,1142,1142]) ∧
    (ownerFloorWord 2 3 [41,67,51,52,54,66,68,74,73,71,63,75,61,48,78,64,44,56,50,43,42,49,79,70,60,58,65,55,77,62,69,57,47,59,76,53,72] = [92,92,92,92,92,92,89,89,89,89,92,92,92,87,87,92,88,88,92,87,87,87,87,92,92,87,87,92,92,87,87,87,72,76,88,84,88,92,76,72,85,91,92,88,88,92,92,92,91,86,85,89,88,83,87,92,92,92,92,88,87,91,91,91,92,84,84,92,89,89,91,91,91,91]) := by
  exact ⟨rowCheck20, rowCheck21, rowCheck22, rowCheck23, rowCheck24⟩

end D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPActualSmallCapOwnerGroup4
