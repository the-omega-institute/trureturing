/- GID: D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPF1TailBothThird
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/PhysicalCap/CFMPF1TailBothThird
   mirror-E: none(waiver:literal-marked-flat-tail-certificate)
   anchors: []
   utility: none
   digest: Actual two-cut compulsory closure prefix band 18 through 26. -/
import D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPF1TailClosureData

namespace D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPF1TailBothThird
set_option autoImplicit false
open D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPF1TailClosureData (bothPart thirdBand)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part18_exact : bothPart 18 = [1576,1014,1574,1010,1597,1599,400,1380,818,398,1378,1403] := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part19_exact : bothPart 19 = [1596,2186,420,1400,1990,1595] := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part20_exact : bothPart 20 = [1606,1610,1414,1586] := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part21_exact : bothPart 21 = [498,1478,916,496,1476,912,1499,1501] := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part22_exact : bothPart 22 = [518,1498,2088,1691,1693] := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part23_exact : bothPart 23 = [1508,1512,1680,1684] := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part24_exact : bothPart 24 = [449,1429,867,447,1427,863,1450,1452,253,1233,671,251,1231,1256] := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part25_exact : bothPart 25 = [469,1449,2039,1642,1644,273,1253,1843,1448] := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part26_exact : bothPart 26 = [1459,1463,1267,1631,1635,1439] := by decide +kernel

def thirdBandTable : List Nat := [
  1576,1014,1574,1010,1597,1599,400,1380,818,398,1378,1403,1596,2186,420,1400,
  1990,1595,1606,1610,1414,1586,498,1478,916,496,1476,912,1499,1501,518,1498,
  2088,1691,1693,1508,1512,1680,1684,449,1429,867,447,1427,863,1450,1452,253,
  1233,671,251,1231,1256,469,1449,2039,1642,1644,273,1253,1843,1448,1459,1463,
  1267,1631,1635,1439]

set_option maxRecDepth 16384 in
theorem thirdBand_exact : thirdBand = thirdBandTable := by
  unfold thirdBand
  rw [part18_exact,part19_exact,part20_exact,part21_exact,part22_exact,part23_exact,part24_exact,part25_exact,part26_exact] <;> rfl

#print axioms thirdBand_exact
end D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPF1TailBothThird
