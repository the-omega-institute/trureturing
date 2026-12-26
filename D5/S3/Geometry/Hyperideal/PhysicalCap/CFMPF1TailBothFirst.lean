/- GID: D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPF1TailBothFirst
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/PhysicalCap/CFMPF1TailBothFirst
   mirror-E: none(waiver:literal-marked-flat-tail-certificate)
   anchors: []
   utility: none
   digest: Actual two-cut compulsory closure prefix band 0 through 8. -/
import D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPF1TailClosureData

namespace D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPF1TailBothFirst
set_option autoImplicit false
open D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPF1TailClosureData (bothPart firstBand)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part0_exact : bothPart 0 = [1576,988,1574,986,1573,1011,1009] := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part1_exact : bothPart 1 = [1596,1008,1593,2183,2181] := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part2_exact : bothPart 2 = [1584,1022,2174,1582,1018,2170,1605] := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part3_exact : bothPart 3 = [1674,1086,1672,1084,1671,1107,1109,498,1478,890,496,1476,888,495,1475,911,913] := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part4_exact : bothPart 4 = [1694,1106,1691,2279,2281,518,1498,910,515,1495,2083,2085] := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part5_exact : bothPart 5 = [1682,1120,2272,1680,1116,2268,1703,506,1486,924,2076,504,1484,920,2072,1507,1679,1681] := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part6_exact : bothPart 6 = [1625,1037,1623,1035,1622,1058,1060,449,1429,841,447,1427,839,446,1426,864] := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part7_exact : bothPart 7 = [1645,1057,1642,2230,2232,469,1449,861,466,1446,2036] := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part8_exact : bothPart 8 = [1633,1071,2223,1631,1067,2219,1654,457,1437,875,2027,455,1435,1632] := by decide +kernel

def firstBandTable : List Nat := [
  1576,988,1574,986,1573,1011,1009,1596,1008,1593,2183,2181,1584,1022,2174,1582,
  1018,2170,1605,1674,1086,1672,1084,1671,1107,1109,498,1478,890,496,1476,888,
  495,1475,911,913,1694,1106,1691,2279,2281,518,1498,910,515,1495,2083,2085,
  1682,1120,2272,1680,1116,2268,1703,506,1486,924,2076,504,1484,920,2072,1507,
  1679,1681,1625,1037,1623,1035,1622,1058,1060,449,1429,841,447,1427,839,446,
  1426,864,1645,1057,1642,2230,2232,469,1449,861,466,1446,2036,1633,1071,2223,
  1631,1067,2219,1654,457,1437,875,2027,455,1435,1632]

set_option maxRecDepth 16384 in
theorem firstBand_exact : firstBand = firstBandTable := by
  unfold firstBand
  rw [part0_exact,part1_exact,part2_exact,part3_exact,part4_exact,part5_exact,part6_exact,part7_exact,part8_exact] <;> rfl

#print axioms firstBand_exact
end D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPF1TailBothFirst
