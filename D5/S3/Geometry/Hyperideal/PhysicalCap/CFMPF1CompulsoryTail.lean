/- GID: D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPF1CompulsoryTail
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/PhysicalCap/CFMPF1CompulsoryTail
   mirror-E: none(waiver:literal-marked-flat-tail-certificate)
   anchors: []
   utility: none
   digest: Actual complete unselected F1 count graph and minimal continuation obstruction. -/
import D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPF1TailBothFirst
import D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPF1TailBothSecond
import D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPF1TailBothThird

namespace D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPF1CompulsoryTail
set_option autoImplicit false
open D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPF1TailClosureData
open D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPF1TailBothFirst (firstBandTable firstBand_exact)
open D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPF1TailBothSecond (secondBandTable secondBand_exact)
open D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPF1TailBothThird (thirdBandTable thirdBand_exact)

private def negativeBoth : List Nat := [
  1576,988,1574,986,1573,1011,1009,1596,1008,1593,2183,2181,1584,1022,2174,1582,
  1018,2170,1605,1674,1086,1672,1084,1671,1107,1109,498,1478,890,496,1476,888,
  495,1475,911,913,1694,1106,1691,2279,2281,518,1498,910,515,1495,2083,2085,
  1682,1120,2272,1680,1116,2268,1703,506,1486,924,2076,504,1484,920,2072,1507,
  1679,1681,1625,1037,1623,1035,1622,1058,1060,449,1429,841,447,1427,839,446,
  1426,864,1645,1057,1642,2230,2232,469,1449,861,466,1446,2036,1633,1071,2223,
  1631,1067,2219,1654,457,1437,875,2027,455,1435,1632,400,792,398,790,397,
  815,420,812,417,1987,408,826,1978,406,1583,302,694,300,692,299,717,
  322,714,319,1889,310,728,1880,308,1485,1014,1010,1597,1599,1380,818,1378,
  1403,2186,1400,1990,1595,1606,1610,1414,1586,916,912,1499,1501,2088,1693,1508,
  1512,1684,867,863,1450,1452,253,1233,671,251,1231,1256,2039,1644,273,1253,
  1843,1448,1459,1463,1267,1635,1439]
private def positiveBoth : List Nat := [
  424,412,326,314,277,1539,1441,1404,1392,1257,1367,1269,816,2078,926,718,
  1882,730,1845,426,414,328,316,279,1443,1541,402,422,410,304,324,312,
  255,275,1439,1537,1406,1394,1259,1271,1369,1382,1402,1390,1235,1255,1267,1365,
  818,2080,928,720,1884,732,1847,794,814,2076,924,696,716,1880,728,1843,
  671,769,425,413,327,315,278,1442,1540,401,421,409,303,323,311,254,
  274,1536,1405,1393,1258,1270,1368,1381,1401,1389,1234,1254,1364,817,2079,927,
  719,1883,731,1846,793,813,2075,923,695,715,768,400,408,302,310,253,
  1535,1380,1388,1233,1363,792,2074,922,694,767,398,406,300,308,251,1533,
  1378,1386,1231,1361,790,2072,920,692,765,1686,1490,1453,1551,420,1682,322,
  1547,1514,1400,1510,1355,1894,2090,2086,914,1684,1488,1451,1549,1512,1357,1892,
  2088,916,1683,1487,1450,1548,397,417,1679,299,319,1544,1511,1356,1377,1397,
  1507,1352,1891,2087,2083,915,911]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem negativeBoth_exact : actualTailCodes false true = negativeBoth := by
  have h : bothCodes = negativeBoth := by
    unfold bothCodes
    rw [firstBand_exact,secondBand_exact,thirdBand_exact]
    decide +kernel
  simpa only [actualTailCodes] using h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem positiveBoth_exact : actualTailCodes true true = positiveBoth := by
  have h : bothCodes = negativeBoth := by
    simpa only [actualTailCodes] using negativeBoth_exact
  simp only [actualTailCodes]
  rw [h]
  decide +kernel

private def decode (s : Nat) : List Nat :=
  [s%2,(s/2)%2,(s/4)%3,(s/12)%2,(s/24)%2]

/-- The actual 38-of-48 law: the middle count is from owner 20, and the
remaining four are the forbidden-root wide occurrence counts. -/
def permitted (s : Nat) : Bool :=
  let a := s%2
  let b := (s/2)%2
  let n := (s/4)%3
  let c := (s/12)%2
  let d := (s/24)%2
  n==0 || (n==1 && !(a==1 && b==1 && c==1 && d==1)) ||
    (n==2 && ((a==0 && d==0) || (b==0 && c==0)))

private def compatible (s i : Nat) : Bool :=
  let A := decode s
  let B := decode i
  (List.range 5).all fun j =>
    if j == 2 then A[j]!+B[j]! == 2 else A[j]!+B[j]! ≤ 1
private def successors (codes : List Nat) (s : Nat) : List Nat :=
  ((codes.filter fun z => compatible s (z/49)).map (·%49)).eraseDups

/-- Terminal compatibility and impossible count-signature test on the
actual optional-seeded finite graph. The sole exceptional code 34
is a unique self-loop; intrinsic-width geometry excludes this case in
the companion written argument, not in this finite arithmetic. -/
def countAudit (codes : List Nat) : Bool :=
  (List.range 48).all fun s =>
    let S := successors codes s
    (S.contains 48 == permitted s) &&
    (if permitted s then true else S == (if s==34 then [34] else []))

theorem actual_f1_unselected_count_graph :
    countAudit (actualTailCodes false false ++ actualTailCodes false true) = true ∧
    countAudit (actualTailCodes true false ++ actualTailCodes true true) = true := by
  rw [actual_minimal_seed_tables.1,negativeBoth_exact,actual_minimal_seed_tables.2,positiveBoth_exact]
  decide +kernel

/-- Continuing edges from actual permitted incoming-only seed variants.
Both endpoints satisfy the finite count law, prior to actual geometry. -/
def continuing (codes : List Nat) : List (Nat × Nat) :=
  (List.range 48).flatMap fun s =>
    if permitted s then
      ((successors codes s).filter fun t => t < 48 && permitted t).map (fun t => (s,t))
    else []

theorem actual_f1_minimal_continuing_graph :
    continuing (actualTailCodes false false) = [] ∧
    continuing (actualTailCodes true false) = [(8,33),(32,33)] := by
  rw [actual_minimal_seed_tables.1,actual_minimal_seed_tables.2]
  decide +kernel

/-- No two consecutive continuing edges in either actual minimal
compulsory count graph, after the permitted-count restriction.
The interpretation as one or two outward geometric slabs uses the
separate marked flat-orbit and intrinsic-width proofs. -/
theorem actual_f1_minimal_no_two_steps (d : Bool) (a b c : Nat)
    (h₁ : (a,b) ∈ continuing (actualTailCodes d false))
    (h₂ : (b,c) ∈ continuing (actualTailCodes d false)) : False := by
  cases d
  · rw [actual_f1_minimal_continuing_graph.1] at h₁
    simp at h₁
  · rw [actual_f1_minimal_continuing_graph.2] at h₁ h₂
    simp at h₁ h₂
    rcases h₁ with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> rcases h₂ with ⟨hc,hd⟩ | ⟨hc,hd⟩ <;> omega

#print axioms actual_f1_unselected_count_graph
#print axioms actual_f1_minimal_continuing_graph
#print axioms actual_f1_minimal_no_two_steps
end D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPF1CompulsoryTail
