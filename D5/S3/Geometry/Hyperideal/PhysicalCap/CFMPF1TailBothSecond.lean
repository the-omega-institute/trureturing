/- GID: D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPF1TailBothSecond
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/PhysicalCap/CFMPF1TailBothSecond
   mirror-E: none(waiver:literal-marked-flat-tail-certificate)
   anchors: []
   utility: none
   digest: Actual two-cut compulsory closure prefix band 9 through 17. -/
import D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPF1TailClosureData

namespace D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPF1TailBothSecond
set_option autoImplicit false
open D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPF1TailClosureData (bothPart secondBand)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part9_exact : bothPart 9 = [988,986,1011,400,792,398,790,397,815] := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part10_exact : bothPart 10 = [1008,2183,420,812,417,1987] := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part11_exact : bothPart 11 = [1022,2174,408,826,1978,406,1583] := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part12_exact : bothPart 12 = [498,890,496,888,495,913,302,694,300,692,299,717] := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part13_exact : bothPart 13 = [518,910,515,2085,322,714,319,1889] := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part14_exact : bothPart 14 = [506,924,2076,504,1681,310,728,1880,308,1485] := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part15_exact : bothPart 15 = [449,841,447,839,446,864] := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part16_exact : bothPart 16 = [469,861,466,2036] := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part17_exact : bothPart 17 = [457,875,2027,455,1632] := by decide +kernel

def secondBandTable : List Nat := [
  988,986,1011,400,792,398,790,397,815,1008,2183,420,812,417,1987,1022,
  2174,408,826,1978,406,1583,498,890,496,888,495,913,302,694,300,692,
  299,717,518,910,515,2085,322,714,319,1889,506,924,2076,504,1681,310,
  728,1880,308,1485,449,841,447,839,446,864,469,861,466,2036,457,875,
  2027,455,1632]

set_option maxRecDepth 16384 in
theorem secondBand_exact : secondBand = secondBandTable := by
  unfold secondBand
  rw [part9_exact,part10_exact,part11_exact,part12_exact,part13_exact,part14_exact,part15_exact,part16_exact,part17_exact] <;> rfl

#print axioms secondBand_exact
end D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPF1TailBothSecond
