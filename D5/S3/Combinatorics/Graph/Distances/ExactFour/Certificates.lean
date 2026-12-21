/- GID: D5/S3/Combinatorics/Graph/Distances/ExactFour/Certificates
   generality: I
   mirror-B: none(waiver:covered-by-exact-four-result-blueprint)
   mirror-E: none(waiver:proof-only)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Distances/ExactFour/BudgetSeven.excessValues_isGreatest_seven; instance=D5/S3/Combinatorics/Graph/Distances/ExactFour/Certificates.orderTen_deletion
   digest: Kernel-checked representative certificates bound the outside set and verify deletion at order ten. -/

module

public import D5.S3.Combinatorics.Graph.Distances.ExactFour.BasisCoverage
public import D5.S3.Combinatorics.Graph.Distances.ExactFour.RelabelMasks
public import Mathlib.Data.Fin.Tuple.Sort
public import D5.S3.Combinatorics.Graph.Distances.ExactFour.OrderTenRelabel

/-! # Representative certificates and graph-level soundness -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimension.ExactFour.Census

private def representativeBlock0 : List Nat := [1420680, 892296, 595080, 464064, 366656, 232448, 166912,
  99328, 66560, 32768, 0, 98304, 133184, 101376, 165952, 202816, 199744, 197632, 201920, 230400, 229376,
  231488, 299144, 236544, 234688, 232512, 235584, 236736, 236608, 236992, 333888, 301448, 300224, 332992,
  365704, 364680, 365760, 429120, 396288, 367808, 367680, 367616, 366984, 367752, 368064, 368008, 395328,
  399560, 396480, 396352, 398472, 428096, 400576, 429056, 437696, 433288, 431240, 429248, 432328, 437384,
  433344, 437640, 439496, 439432]

private theorem checkedBlock0 (code : Nat) (h : code ∈ representativeBlock0) :
    violatesOutsideBound 7 4 code = false ∧
      (let A := rowsOfCode (t := 7) (BitVec.ofNat 21 code);
       !basisOK A || (outsideTriples A).all (checkExtension A)) = true := by
  have outside : representativeBlock0.all (fun c => !violatesOutsideBound 7 4 c) = true := by decide +kernel
  have extension : representativeBlock0.all (fun c =>
      let A := rowsOfCode (t := 7) (BitVec.ofNat 21 c)
      !basisOK A || (outsideTriples A).all (checkExtension A)) = true := by decide +kernel
  exact ⟨by simpa using List.all_eq_true.mp outside code h, List.all_eq_true.mp extension code h⟩

private def representativeBlock1 : List Nat := [437704, 439488, 461888, 459776, 464008, 502920, 494656,
  472264, 466120, 465984, 465096, 464960, 466056, 470472, 466376, 472256, 491520, 473152, 472280, 473288,
  493632, 492544, 494592, 498688, 496832, 495752, 494784, 496776, 497864, 497728, 498056, 498888, 498824,
  498752, 498880, 499136, 499080, 499144, 507072, 505048, 504000, 503232, 503176, 503240, 505024, 504968,
  505032, 506312, 505920, 505544, 506056, 506944, 506880, 507016, 507592, 507272, 507096, 507080, 507224,
  507336, 507328, 507352, 559168, 507848]

private theorem checkedBlock1 (code : Nat) (h : code ∈ representativeBlock1) :
    violatesOutsideBound 7 4 code = false ∧
      (let A := rowsOfCode (t := 7) (BitVec.ofNat 21 code);
       !basisOK A || (outsideTriples A).all (checkExtension A)) = true := by
  have outside : representativeBlock1.all (fun c => !violatesOutsideBound 7 4 c) = true := by decide +kernel
  have extension : representativeBlock1.all (fun c =>
      let A := rowsOfCode (t := 7) (BitVec.ofNat 21 c)
      !basisOK A || (outsideTriples A).all (checkExtension A)) = true := by decide +kernel
  exact ⟨by simpa using List.all_eq_true.mp outside code h, List.all_eq_true.mp extension code h⟩

private def representativeBlock2 : List Nat := [507840, 507864, 571456, 563264, 592960, 765064, 726208,
  638144, 631944, 627904, 625728, 624704, 599176, 627848, 629824, 628800, 629952, 636104, 635072, 633992,
  636096, 637128, 636992, 638016, 695496, 691264, 642112, 638152, 690240, 694472, 691392, 695488, 703680,
  699736, 698706, 702664, 724032, 707648, 726152, 756800, 732504, 730248, 728264, 728128, 727240, 728456,
  732296, 730504, 732360, 734408, 734344, 732552, 734400, 736648, 734424, 755776, 761032, 759872, 758920,
  756928, 758976, 760896, 760008, 761024]

private theorem checkedBlock2 (code : Nat) (h : code ∈ representativeBlock2) :
    violatesOutsideBound 7 4 code = false ∧
      (let A := rowsOfCode (t := 7) (BitVec.ofNat 21 code);
       !basisOK A || (outsideTriples A).all (checkExtension A)) = true := by
  have outside : representativeBlock2.all (fun c => !violatesOutsideBound 7 4 c) = true := by decide +kernel
  have extension : representativeBlock2.all (fun c =>
      let A := rowsOfCode (t := 7) (BitVec.ofNat 21 c)
      !basisOK A || (outsideTriples A).all (checkExtension A)) = true := by decide +kernel
  exact ⟨by simpa using List.all_eq_true.mp outside code h, List.all_eq_true.mp extension code h⟩

private def representativeBlock3 : List Nat := [763016, 761280, 761224, 761288, 764104, 763272, 764242,
  773184, 768344, 767112, 765376, 765272, 765266, 765128, 765320, 765400, 765384, 766144, 767442, 767176,
  767168, 767192, 768064, 767448, 768200, 769362, 769160, 769024, 768456, 769088, 769224, 769216, 769240,
  769480, 769416, 769368, 769472, 769496, 769490, 769528, 857280, 826368, 777608, 777408, 777280, 777416,
  825408, 824512, 825544, 826760, 826504, 826432, 826560, 834952, 830600, 843144, 891224, 889992, 863432,
  859200, 888968, 890944, 890048, 891080]

private theorem checkedBlock3 (code : Nat) (h : code ∈ representativeBlock3) :
    violatesOutsideBound 7 4 code = false ∧
      (let A := rowsOfCode (t := 7) (BitVec.ofNat 21 code);
       !basisOK A || (outsideTriples A).all (checkExtension A)) = true := by
  have outside : representativeBlock3.all (fun c => !violatesOutsideBound 7 4 c) = true := by decide +kernel
  have extension : representativeBlock3.all (fun c =>
      let A := rowsOfCode (t := 7) (BitVec.ofNat 21 c)
      !basisOK A || (outsideTriples A).all (checkExtension A)) = true := by decide +kernel
  exact ⟨by simpa using List.all_eq_true.mp outside code h, List.all_eq_true.mp extension code h⟩

private def representativeBlock4 : List Nat := [892040, 891904, 891272, 891968, 892104, 892096, 892248,
  1026386, 965848, 912584, 900296, 896712, 896136, 894088, 892360, 892352, 895176, 896392, 896200, 896456,
  898760, 898248, 898184, 898264, 899416, 899272, 900232, 900562, 900488, 900434, 900312, 900440, 900544,
  900506, 900552, 908480, 900808, 900568, 908352, 908680, 908488, 912520, 957632, 933056, 920576, 912840,
  912776, 912600, 912968, 924808, 922816, 924864, 953536, 953344, 952384, 953408, 956616, 955584, 957576,
  961992, 961736, 957912, 957640, 961672]

private theorem checkedBlock4 (code : Nat) (h : code ∈ representativeBlock4) :
    violatesOutsideBound 7 4 code = false ∧
      (let A := rowsOfCode (t := 7) (BitVec.ofNat 21 code);
       !basisOK A || (outsideTriples A).all (checkExtension A)) = true := by
  have outside : representativeBlock4.all (fun c => !violatesOutsideBound 7 4 c) = true := by decide +kernel
  have extension : representativeBlock4.all (fun c =>
      let A := rowsOfCode (t := 7) (BitVec.ofNat 21 c)
      !basisOK A || (outsideTriples A).all (checkExtension A)) = true := by decide +kernel
  exact ⟨by simpa using List.all_eq_true.mp outside code h, List.all_eq_true.mp extension code h⟩

private def representativeBlock5 : List Nat := [961928, 961880, 961984, 963784, 962248, 962002, 963776,
  965824, 965768, 965832, 998744, 988352, 978264, 969792, 966104, 966098, 965976, 966344, 974024, 974016,
  974162, 980160, 978376, 978312, 978504, 986176, 984064, 988296, 994642, 990552, 990272, 989384, 990408,
  990664, 990600, 994504, 996544, 994760, 994648, 994770, 998464, 996552, 998600, 1022152, 1017920, 1011032,
  998874, 998856, 1006984, 1015808, 1012928, 1016832, 1020040, 1018944, 1018880, 1019072, 1021120, 1021064,
  1022016, 1023320, 1023040, 1022344, 1022296, 1022976]

private theorem checkedBlock5 (code : Nat) (h : code ∈ representativeBlock5) :
    violatesOutsideBound 7 4 code = false ∧
      (let A := rowsOfCode (t := 7) (BitVec.ofNat 21 code);
       !basisOK A || (outsideTriples A).all (checkExtension A)) = true := by
  have outside : representativeBlock5.all (fun c => !violatesOutsideBound 7 4 c) = true := by decide +kernel
  have extension : representativeBlock5.all (fun c =>
      let A := rowsOfCode (t := 7) (BitVec.ofNat 21 c)
      !basisOK A || (outsideTriples A).all (checkExtension A)) = true := by decide +kernel
  exact ⟨by simpa using List.all_eq_true.mp outside code h, List.all_eq_true.mp extension code h⟩

private def representativeBlock6 : List Nat := [1023168, 1023112, 1023176, 1023448, 1023424, 1023368, 1023432,
  1025416, 1025160, 1026248, 1045976, 1031578, 1029592, 1027544, 1027464, 1027410, 1027272, 1027208, 1027416,
  1027528, 1027520, 1027538, 1029312, 1028288, 1027784, 1029256, 1029336, 1029320, 1029586, 1031232, 1030488,
  1030208, 1029832, 1030344, 1030618, 1030600, 1031168, 1031384, 1031360, 1031304, 1031368, 1031512, 1031506,
  1031560, 1039552, 1032128, 1031640, 1031624, 1031616, 1031634, 1031672, 1031642, 1031880, 1032154, 1032146,
  1032136, 1032152, 1035328, 1032170, 1039424, 1043672, 1041800, 1039698, 1039560]

private theorem checkedBlock6 (code : Nat) (h : code ∈ representativeBlock6) :
    violatesOutsideBound 7 4 code = false ∧
      (let A := rowsOfCode (t := 7) (BitVec.ofNat 21 code);
       !basisOK A || (outsideTriples A).all (checkExtension A)) = true := by
  have outside : representativeBlock6.all (fun c => !violatesOutsideBound 7 4 c) = true := by decide +kernel
  have extension : representativeBlock6.all (fun c =>
      let A := rowsOfCode (t := 7) (BitVec.ofNat 21 c)
      !basisOK A || (outsideTriples A).all (checkExtension A)) = true := by decide +kernel
  exact ⟨by simpa using List.all_eq_true.mp outside code h, List.all_eq_true.mp extension code h⟩

private def representativeBlock7 : List Nat := [1039752, 1043592, 1041864, 1043656, 1043928, 1043848, 1043800,
  1043912, 1044040, 1043930, 1045696, 1278976, 1048056, 1047896, 1047744, 1047616, 1047552, 1046872, 1047688,
  1047768, 1047752, 1047890, 1048008, 1047962, 1047944, 1048000, 1048024, 1048018, 1048026, 1082368, 1048280,
  1048136, 1048058, 1048264, 1048408, 1048282, 1048426, 1215488, 1149952, 1147904, 1150016, 1217672, 1215552,
  1251392, 1382464, 1285256, 1284160, 1281088, 1281024, 1283208, 1285120, 1284296, 1285184, 1350792, 1285320,
  1285312, 1285512, 1352840, 1351048, 1353096, 1416536, 1416256, 1415368, 1415232]

private theorem checkedBlock7 (code : Nat) (h : code ∈ representativeBlock7) :
    violatesOutsideBound 7 4 code = false ∧
      (let A := rowsOfCode (t := 7) (BitVec.ofNat 21 code);
       !basisOK A || (outsideTriples A).all (checkExtension A)) = true := by
  have outside : representativeBlock7.all (fun c => !violatesOutsideBound 7 4 c) = true := by decide +kernel
  have extension : representativeBlock7.all (fun c =>
      let A := rowsOfCode (t := 7) (BitVec.ofNat 21 c)
      !basisOK A || (outsideTriples A).all (checkExtension A)) = true := by decide +kernel
  exact ⟨by simpa using List.all_eq_true.mp outside code h, List.all_eq_true.mp extension code h⟩

private def representativeBlock8 : List Nat := [1416192, 1416384, 1416328, 1416392, 1420424, 1418376, 1416584,
  1418632, 1420626, 1420488, 1420632, 1949120, 1783000, 1555592, 1521864, 1486296, 1481864, 1477632, 1444864,
  1420760, 1420744, 1449152, 1479816, 1477696, 1480904, 1485960, 1481928, 1481920, 1483912, 1486216, 1486024,
  1486280, 1514888, 1488088, 1488064, 1488008, 1488072, 1514560, 1513536, 1514632, 1520840, 1519048, 1518936,
  1520832, 1521112, 1520856, 1521728, 1551560, 1547400, 1546304, 1543232, 1543168, 1541120, 1545352, 1547264,
  1546440, 1547328, 1547656, 1547464, 1547456, 1547608, 1549704, 1549448, 1551496]

private theorem checkedBlock8 (code : Nat) (h : code ∈ representativeBlock8) :
    violatesOutsideBound 7 4 code = false ∧
      (let A := rowsOfCode (t := 7) (BitVec.ofNat 21 code);
       !basisOK A || (outsideTriples A).all (checkExtension A)) = true := by
  have outside : representativeBlock8.all (fun c => !violatesOutsideBound 7 4 c) = true := by decide +kernel
  have extension : representativeBlock8.all (fun c =>
      let A := rowsOfCode (t := 7) (BitVec.ofNat 21 c)
      !basisOK A || (outsideTriples A).all (checkExtension A)) = true := by decide +kernel
  exact ⟨by simpa using List.all_eq_true.mp outside code h, List.all_eq_true.mp extension code h⟩

private def representativeBlock9 : List Nat := [1553608, 1551816, 1551704, 1551698, 1551752, 1553544, 1551832,
  1553600, 1554632, 1553880, 1553624, 1554496, 1555456, 1554776, 1555520, 1684672, 1620032, 1555912, 1555800,
  1555672, 1555656, 1555648, 1555794, 1555866, 1555848, 1555904, 1555960, 1555928, 1555922, 1555930, 1611840,
  1556168, 1612864, 1677376, 1674304, 1623104, 1621056, 1673280, 1676424, 1674432, 1676480, 1678536, 1678400,
  1677512, 1678528, 1682632, 1682568, 1683648, 1752256, 1690688, 1686592, 1685568, 1684680, 1685704, 1686728,
  1686720, 1688640, 1749184, 1690824, 1690816, 1744064, 1750216, 1750208, 1751240]

private theorem checkedBlock9 (code : Nat) (h : code ∈ representativeBlock9) :
    violatesOutsideBound 7 4 code = false ∧
      (let A := rowsOfCode (t := 7) (BitVec.ofNat 21 code);
       !basisOK A || (outsideTriples A).all (checkExtension A)) = true := by
  have outside : representativeBlock9.all (fun c => !violatesOutsideBound 7 4 c) = true := by decide +kernel
  have extension : representativeBlock9.all (fun c =>
      let A := rowsOfCode (t := 7) (BitVec.ofNat 21 c)
      !basisOK A || (outsideTriples A).all (checkExtension A)) = true := by decide +kernel
  exact ⟨by simpa using List.all_eq_true.mp outside code h, List.all_eq_true.mp extension code h⟩

private def representativeBlock10 : List Nat := [1776008, 1756352, 1752402, 1752264, 1756224, 1758546,
  1756360, 1774784, 1781128, 1777032, 1776704, 1780872, 1782976, 1782920, 1782984, 1826264, 1817032, 1809864,
  1808448, 1805376, 1792392, 1791168, 1785224, 1804352, 1807496, 1805504, 1807552, 1809600, 1808776, 1808584,
  1809472, 1809800, 1809608, 1809856, 1814720, 1813896, 1813640, 1809880, 1813704, 1813960, 1813952, 1813970,
  1815768, 1815744, 1815688, 1815752, 1816640, 1816018, 1816776, 1819712, 1817944, 1817792, 1817664, 1817600,
  1817736, 1817816, 1817800, 1817938, 1818056, 1818010, 1817992, 1818048, 1818072, 1818066]

private theorem checkedBlock10 (code : Nat) (h : code ∈ representativeBlock10) :
    violatesOutsideBound 7 4 code = false ∧
      (let A := rowsOfCode (t := 7) (BitVec.ofNat 21 code);
       !basisOK A || (outsideTriples A).all (checkExtension A)) = true := by
  have outside : representativeBlock10.all (fun c => !violatesOutsideBound 7 4 c) = true := by decide +kernel
  have extension : representativeBlock10.all (fun c =>
      let A := rowsOfCode (t := 7) (BitVec.ofNat 21 c)
      !basisOK A || (outsideTriples A).all (checkExtension A)) = true := by decide +kernel
  exact ⟨by simpa using List.all_eq_true.mp outside code h, List.all_eq_true.mp extension code h⟩

private def representativeBlock11 : List Nat := [1818074, 1825856, 1823936, 1821888, 1821760, 1821896,
  1824082, 1823944, 1825160, 1826184, 1825992, 1825984, 1826130, 1826248, 1826240, 1826258, 1940544, 1883528,
  1875400, 1875008, 1873984, 1873088, 1826266, 1874944, 1875136, 1875080, 1875336, 1879496, 1879176, 1877384,
  1879432, 1882568, 1881288, 1883336, 1893832, 1890696, 1887432, 1883592, 1889472, 1891784, 1891720, 1893768,
  1922240, 1905856, 1893960, 1907776, 1939520, 1938624, 1940480, 1946760, 1943752, 1940928, 1940672, 1940616,
  1940872, 1942664, 1940936, 1942920, 1944968, 1944776, 1944712, 1944920, 1945048, 1945032]

private theorem checkedBlock11 (code : Nat) (h : code ∈ representativeBlock11) :
    violatesOutsideBound 7 4 code = false ∧
      (let A := rowsOfCode (t := 7) (BitVec.ofNat 21 code);
       !basisOK A || (outsideTriples A).all (checkExtension A)) = true := by
  have outside : representativeBlock11.all (fun c => !violatesOutsideBound 7 4 c) = true := by decide +kernel
  have extension : representativeBlock11.all (fun c =>
      let A := rowsOfCode (t := 7) (BitVec.ofNat 21 c)
      !basisOK A || (outsideTriples A).all (checkExtension A)) = true := by decide +kernel
  exact ⟨by simpa using List.all_eq_true.mp outside code h, List.all_eq_true.mp extension code h⟩

private def representativeBlock12 : List Nat := [1945288, 1948104, 1947096, 1946840, 1946824, 1947090,
  1947848, 1947336, 1947992, 1949010, 1948872, 1948808, 1948888, 1949064, 1949016, 1949082, 2074824, 2022866,
  1973384, 1959304, 1957056, 1952968, 1949144, 1949138, 1949128, 1949384, 1956232, 1955008, 1956928, 1957320,
  1957256, 1957064, 1957312, 1957336, 1957330, 1957338, 1961416, 1961160, 1959496, 1959368, 1961096, 1961304,
  1961176, 1961352, 1961672, 1961434, 1961432, 1961544, 1961690, 1961688, 1969152, 2012360, 2010248, 1989824,
  1981632, 1979584, 1973440, 1985728, 2006152, 2001920, 2006208, 2010568, 2010504, 2010456]

private theorem checkedBlock12 (code : Nat) (h : code ∈ representativeBlock12) :
    violatesOutsideBound 7 4 code = false ∧
      (let A := rowsOfCode (t := 7) (BitVec.ofNat 21 code);
       !basisOK A || (outsideTriples A).all (checkExtension A)) = true := by
  have outside : representativeBlock12.all (fun c => !violatesOutsideBound 7 4 c) = true := by decide +kernel
  have extension : representativeBlock12.all (fun c =>
      let A := rowsOfCode (t := 7) (BitVec.ofNat 21 c)
      !basisOK A || (outsideTriples A).all (checkExtension A)) = true := by decide +kernel
  exact ⟨by simpa using List.all_eq_true.mp outside code h, List.all_eq_true.mp extension code h⟩

private def representativeBlock13 : List Nat := [2010560, 2010824, 2010584, 2012352, 2014680, 2014408,
  2014344, 2013528, 2014400, 2014552, 2014424, 2014674, 2018504, 2018368, 2014920, 2018496, 2022600, 2022592,
  2022738, 2059608, 2036928, 2027080, 2026944, 2026840, 2022874, 2022872, 2026888, 2026962, 2026952, 2026968,
  2028736, 2027224, 2027208, 2027226, 2029272, 2029016, 2029418, 2045400, 2043224, 2039176, 2038848, 2039240,
  2045120, 2043336, 2045128, 2047432, 2047176, 2047040, 2047320, 2055560, 2053312, 2055624, 2070728, 2066496,
  2062040, 2061504, 2059720, 2061784, 2064384, 2062680, 2065408, 2068616, 2067520, 2067456]

private theorem checkedBlock13 (code : Nat) (h : code ∈ representativeBlock13) :
    violatesOutsideBound 7 4 code = false ∧
      (let A := rowsOfCode (t := 7) (BitVec.ofNat 21 code);
       !basisOK A || (outsideTriples A).all (checkExtension A)) = true := by
  have outside : representativeBlock13.all (fun c => !violatesOutsideBound 7 4 c) = true := by decide +kernel
  have extension : representativeBlock13.all (fun c =>
      let A := rowsOfCode (t := 7) (BitVec.ofNat 21 c)
      !basisOK A || (outsideTriples A).all (checkExtension A)) = true := by decide +kernel
  exact ⟨by simpa using List.all_eq_true.mp outside code h, List.all_eq_true.mp extension code h⟩

private def representativeBlock14 : List Nat := [2067648, 2069696, 2069640, 2070592, 2071896, 2071616,
  2070920, 2070872, 2071552, 2071744, 2071688, 2071752, 2072024, 2072000, 2071944, 2072008, 2073736, 2072056,
  2073992, 2088402, 2080136, 2078162, 2076114, 2075992, 2075848, 2075784, 2074962, 2075986, 2076096, 2076040,
  2076104, 2077832, 2076360, 2076120, 2076864, 2077896, 2077888, 2077912, 2079744, 2078920, 2078408, 2078168,
  2078784, 2079176, 2079064, 2079194, 2079944, 2079880, 2079808, 2079936, 2080082, 2079960, 2080088, 2080746,
  2080250, 2080210, 2080192, 2080154, 2080200, 2080218, 2080216, 2080248, 2080722, 2080704]

private theorem checkedBlock14 (code : Nat) (h : code ∈ representativeBlock14) :
    violatesOutsideBound 7 4 code = false ∧
      (let A := rowsOfCode (t := 7) (BitVec.ofNat 21 code);
       !basisOK A || (outsideTriples A).all (checkExtension A)) = true := by
  have outside : representativeBlock14.all (fun c => !violatesOutsideBound 7 4 c) = true := by decide +kernel
  have extension : representativeBlock14.all (fun c =>
      let A := rowsOfCode (t := 7) (BitVec.ofNat 21 c)
      !basisOK A || (outsideTriples A).all (checkExtension A)) = true := by decide +kernel
  exact ⟨by simpa using List.all_eq_true.mp outside code h, List.all_eq_true.mp extension code h⟩

private def representativeBlock15 : List Nat := [2080456, 2080712, 2080730, 2080728, 2080734, 2087304,
  2084040, 2083904, 2081856, 2084032, 2086088, 2086080, 2086226, 2088274, 2088128, 2088000, 2088136, 2088384,
  2088328, 2088392, 2096264, 2092744, 2092376, 2090568, 2090376, 2088410, 2088408, 2090440, 2092232, 2092168,
  2092248, 2092498, 2092480, 2092424, 2092488, 2092506, 2092504, 2092616, 2094808, 2094272, 2092762, 2092760,
  2093248, 2094552, 2094546, 2094792, 2095560, 2094954, 2094810, 2095448, 2096128, 2095960, 2096192, 2096840,
  2096576, 2096466, 2096328, 2096320, 2096344, 2096520, 2096472, 2096538, 2096602, 2096594]

private theorem checkedBlock15 (code : Nat) (h : code ∈ representativeBlock15) :
    violatesOutsideBound 7 4 code = false ∧
      (let A := rowsOfCode (t := 7) (BitVec.ofNat 21 code);
       !basisOK A || (outsideTriples A).all (checkExtension A)) = true := by
  have outside : representativeBlock15.all (fun c => !violatesOutsideBound 7 4 c) = true := by decide +kernel
  have extension : representativeBlock15.all (fun c =>
      let A := rowsOfCode (t := 7) (BitVec.ofNat 21 c)
      !basisOK A || (outsideTriples A).all (checkExtension A)) = true := by decide +kernel
  exact ⟨by simpa using List.all_eq_true.mp outside code h, List.all_eq_true.mp extension code h⟩

private def representativeBlock16 : List Nat := [2096584, 2096600, 2096634, 2096632, 2096712, 2097112,
  2097002, 2096858, 2096856, 2096984, 2097096, 2097088, 2097106, 2097144, 2097118, 2097114, 2097130, 2097150,
  2097146, 2097151]

private theorem checkedBlock16 (code : Nat) (h : code ∈ representativeBlock16) :
    violatesOutsideBound 7 4 code = false ∧
      (let A := rowsOfCode (t := 7) (BitVec.ofNat 21 code);
       !basisOK A || (outsideTriples A).all (checkExtension A)) = true := by
  have outside : representativeBlock16.all (fun c => !violatesOutsideBound 7 4 c) = true := by decide +kernel
  have extension : representativeBlock16.all (fun c =>
      let A := rowsOfCode (t := 7) (BitVec.ofNat 21 c)
      !basisOK A || (outsideTriples A).all (checkExtension A)) = true := by decide +kernel
  exact ⟨by simpa using List.all_eq_true.mp outside code h, List.all_eq_true.mp extension code h⟩

private theorem checkedRepresentatives (code : Nat) (h : code ∈ tree7.codes) :
    violatesOutsideBound 7 4 code = false ∧
      (let A := rowsOfCode (t := 7) (BitVec.ofNat 21 code);
       !basisOK A || (outsideTriples A).all (checkExtension A)) = true := by
  have partition : tree7.codes =
    representativeBlock0 ++ (representativeBlock1 ++ (representativeBlock2 ++ (representativeBlock3 ++
      (representativeBlock4 ++ (representativeBlock5 ++ (representativeBlock6 ++ (representativeBlock7 ++
      (representativeBlock8 ++ (representativeBlock9 ++ (representativeBlock10 ++ (representativeBlock11 ++
      (representativeBlock12 ++ (representativeBlock13 ++ (representativeBlock14 ++ (representativeBlock15 ++
      (representativeBlock16)))))))))))))))) := by
    decide +kernel
  rw [partition] at h
  simp only [List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact checkedBlock0 code h
  · exact checkedBlock1 code h
  · exact checkedBlock2 code h
  · exact checkedBlock3 code h
  · exact checkedBlock4 code h
  · exact checkedBlock5 code h
  · exact checkedBlock6 code h
  · exact checkedBlock7 code h
  · exact checkedBlock8 code h
  · exact checkedBlock9 code h
  · exact checkedBlock10 code h
  · exact checkedBlock11 code h
  · exact checkedBlock12 code h
  · exact checkedBlock13 code h
  · exact checkedBlock14 code h
  · exact checkedBlock15 code h
  · exact checkedBlock16 code h

/-- The original outside-mask predicate holds for the entire labeled code space. -/
private theorem seven_range (code : Nat) (hc : code < 2 ^ edgeCount 7) :
    violatesOutsideBound 7 4 code = false := by
  apply transfer_representatives (fun c => violatesOutsideBound 7 4 c = false)
    (fun rep hrep => (checkedRepresentatives rep hrep).1) _ code hc
  intro code rep hc hrange hrel hsafe
  obtain ⟨p, hp⟩ := hrel
  have hrows := codedRows_eq_pullRows hc hrange hp
  change (basisOK (codedRows 7 rep) &&
    hasSeparated 4 (admissibleMasks (codedRows 7 rep))) = false at hsafe
  change (basisOK (codedRows 7 code) &&
    hasSeparated 4 (admissibleMasks (codedRows 7 code))) = false
  cases hb : basisOK (codedRows 7 code)
  · rfl
  · cases hm : hasSeparated 4 (admissibleMasks (codedRows 7 code))
    · rfl
    · have hbc := basisCompatible_pullRows p _ ((basisOK_iff _).mp hb)
      have hm' := hasSeparated_pullRows p _ hm
      rw [← hrows] at hbc hm'
      rw [(basisOK_iff _).mpr hbc, hm'] at hsafe
      contradiction

/-- A seven-element four-generator allows at most three outside vertices. -/
theorem card_outside_lt_four {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {S : Finset V}
    (hcard : S.card = 7) (hS : Generator H 4 S) : Fintype.card V - 7 < 4 := by
  have seven_full_range : checkRange 7 4 0 (2 ^ edgeCount 7) = true := by
    unfold checkRange
    apply List.all_eq_true.mpr
    intro code hm
    have hc : code < 2 ^ edgeCount 7 := by
      obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hm
      simpa using hi
    rw [seven_range code hc]
    rfl
  exact card_outside_lt_of_check H hcard (fun code hc =>
    checkRange_sound seven_full_range (Nat.zero_le code)
      (by simpa only [Nat.zero_add] using hc)) hS


private theorem fullRows_basis_basis (A : Fin 7 → Mask 7) (B : Fin 3 → Mask 7)
    (C : Fin 3 → Mask 3) (i j : Fin 7) :
    (fullRows A B C (Fin.castAdd 3 i)).getLsbD (Fin.castAdd 3 j) = (A i).getLsbD j := by
  simp only [fullRows, Fin.val_castAdd, dite_eq_left i.isLt, BitVec.getLsbD_append,
    ite_eq_left j.isLt]

private theorem fullRows_basis_outside (A : Fin 7 → Mask 7) (B : Fin 3 → Mask 7)
    (C : Fin 3 → Mask 3) (i : Fin 7) (j : Fin 3) :
    (fullRows A B C (Fin.castAdd 3 i)).getLsbD (Fin.natAdd 7 j) = (B j).getLsbD i := by
  simp only [fullRows, Fin.val_castAdd, dite_eq_left i.isLt, BitVec.getLsbD_append, Fin.val_natAdd,
    ite_eq_right (show ¬7 + j.val < 7 by omega), Nat.add_sub_cancel_left, encode_bit]

private theorem fullRows_outside_basis (A : Fin 7 → Mask 7) (B : Fin 3 → Mask 7)
    (C : Fin 3 → Mask 3) (i : Fin 3) (j : Fin 7) :
    (fullRows A B C (Fin.natAdd 7 i)).getLsbD (Fin.castAdd 3 j) = (B i).getLsbD j := by
  simp only [fullRows, Fin.val_natAdd, Fin.val_castAdd,
    dite_eq_right (show ¬7 + i.val < 7 by omega),
    BitVec.getLsbD_append, ite_eq_left j.isLt, Nat.add_sub_cancel_left]

private theorem fullRows_outside_outside (A : Fin 7 → Mask 7) (B : Fin 3 → Mask 7)
    (C : Fin 3 → Mask 3) (i j : Fin 3) :
    (fullRows A B C (Fin.natAdd 7 i)).getLsbD (Fin.natAdd 7 j) = (C i).getLsbD j := by
  simp only [fullRows, Fin.val_natAdd, dite_eq_right (show ¬7 + i.val < 7 by omega),
    BitVec.getLsbD_append, ite_eq_right (show ¬7 + j.val < 7 by omega), Nat.add_sub_cancel_left]

private theorem fullRows_pull (A : Fin 7 → Mask 7) (B : Fin 3 → Mask 7)
    (C : Fin 3 → Mask 3) (p : Equiv.Perm (Fin 7)) (q : Equiv.Perm (Fin 3)) :
    fullRows (pullRows p A) (fun i => pullMask p (B (q i))) (pullRows q C) =
      pullRows (blockPerm p q) (fullRows A B C) := by
  funext i
  apply pullMask_eq_of_bits
  intro j
  refine Fin.addCases (m := 7) (n := 3) (fun i => ?_) (fun i => ?_) i <;>
    refine Fin.addCases (m := 7) (n := 3) (fun j => ?_) (fun j => ?_) j
  · rw [pullRows_bit, blockPerm_left, blockPerm_left, fullRows_basis_basis, fullRows_basis_basis,
      pullRows_bit]
  · rw [pullRows_bit, blockPerm_left, blockPerm_right, fullRows_basis_outside, fullRows_basis_outside,
      pullMask_bit]
  · rw [pullRows_bit, blockPerm_right, blockPerm_left, fullRows_outside_basis, fullRows_outside_basis,
      pullMask_bit]
  · rw [pullRows_bit, blockPerm_right, blockPerm_right, fullRows_outside_outside,
      fullRows_outside_outside, pullRows_bit]

private def tripleMasks (triple : Mask 7 × Mask 7 × Mask 7) (i : Fin 3) : Mask 7 :=
  if i.val = 0 then triple.1 else if i.val = 1 then triple.2.1 else triple.2.2

private theorem tripleMasks_of_fn (B : Fin 3 → Mask 7) :
    tripleMasks (B 0, B 1, B 2) = B := by
  funext i
  fin_cases i <;> rfl

private theorem checkExtension_apply {A : Fin 7 → Mask 7} {B : Fin 3 → Mask 7}
    (h : checkExtension A (B 0, B 1, B 2) = true) (C : Fin 3 → Mask 3)
    (hd : ∀ i : Fin 3, (C i).getLsbD i = false)
    (hs : ∀ i j : Fin 3, (C i).getLsbD j = (C j).getLsbD i) :
    deletionOK (fullRows A B C) = true := by
  obtain ⟨c, hc⟩ := rowsOfCode_covers C hd hs
  change (List.range 8).all (fun k =>
    deletionOK (fullRows A (tripleMasks (B 0, B 1, B 2)) (rowsOfCode (BitVec.ofNat 3 k)))) =
      true at h
  rw [tripleMasks_of_fn] at h
  have hcode := List.all_eq_true.mp h c.toNat (List.mem_range.mpr c.isLt)
  have hcast : (BitVec.ofNat 3 c.toNat : Mask (edgeCount 3)) = c := by
    exact BitVec.ofNat_toNat 3 c
  have hrows : rowsOfCode (t := 3) (BitVec.ofNat 3 c.toNat) = C :=
    (congrArg (rowsOfCode (t := 3)) hcast).trans hc
  exact (congrArg (fun X : Fin 3 → Mask 3 => deletionOK (fullRows A B X)) hrows).symm.trans hcode

private theorem lift_basis_certificate {A : Fin 7 → Mask 7}
    (hcheck : ∀ tri ∈ outsideTriples A, checkExtension A tri = true)
    (B : Fin 3 → Mask 7) (C : Fin 3 → Mask 3)
    (hb : ∀ i, maskCompatible A (B i))
    (hsep : ∀ i j, i ≠ j → separated (B i) (B j))
    (hd : ∀ i : Fin 3, (C i).getLsbD i = false)
    (hs : ∀ i j : Fin 3, (C i).getLsbD j = (C j).getLsbD i) :
    deletionOK (fullRows A B C) = true := by
  let q : Equiv.Perm (Fin 3) := Tuple.sort fun i => (B i).toNat
  have hmono : Monotone (fun i => (B (q i)).toNat) := Tuple.monotone_sort (fun i : Fin 3 => (B i).toNat)
  have hstrict : StrictMono (fun i => (B (q i)).toNat) := by
    intro i j hij
    apply lt_of_le_of_ne (hmono hij.le)
    intro heq
    exact separated_ne (hsep _ _ (fun h => hij.ne (q.injective h))) (BitVec.eq_of_toNat_eq heq)
  let B' : Fin 3 → Mask 7 := fun i => B (q i)
  let C' := pullRows q C
  have h01 : (0 : Fin 3) < 1 := by decide
  have h12 : (1 : Fin 3) < 2 := by decide
  have h02 := h01.trans h12
  have htriple : (B' 0, B' 1, B' 2) ∈ outsideTriples A := (mem_outsideTriples _ _ _ _).mpr
    ⟨hb _, hb _, hb _, BitVec.lt_def.mpr (hstrict h01), BitVec.lt_def.mpr (hstrict h12),
      hsep _ _ (fun h => h01.ne (q.injective h)), hsep _ _ (fun h => h02.ne (q.injective h)),
      hsep _ _ (fun h => h12.ne (q.injective h))⟩
  have hd' (i : Fin 3) : (C' i).getLsbD i = false := by
    rw [show C' = pullRows q C from rfl, pullRows_bit]
    exact hd (q i)
  have hs' (i j : Fin 3) : (C' i).getLsbD j = (C' j).getLsbD i := by
    rw [show C' = pullRows q C from rfl, pullRows_bit, pullRows_bit]
    exact hs (q i) (q j)
  have hok := checkExtension_apply (hcheck _ htriple) C' hd' hs'
  have hback := deletionOK_pullRows (blockPerm (.refl (Fin 7)) q.symm) _ hok
  have hR :
      pullRows (blockPerm (.refl (Fin 7)) q.symm) (fullRows A B' C') = fullRows A B C := by
    rw [← fullRows_pull]
    congr 1
    · funext i
      apply pullMask_eq_of_bits
      intro j
      rw [pullRows_bit, Equiv.refl_apply, Equiv.refl_apply]
    · funext i
      apply pullMask_eq_of_bits
      intro j
      rw [pullMask_bit, Equiv.refl_apply]
      change (B (q (q.symm i))).getLsbD j = _
      rw [Equiv.apply_symm_apply]
    · funext i
      apply pullMask_eq_of_bits
      intro j
      rw [pullRows_bit]
      change (pullRows q C (q.symm i)).getLsbD (q.symm j) = _
      rw [pullRows_bit, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact hR ▸ hback

/-- The extension census holds for every compatible basis and separated outside
triple over all loopless, symmetric outside edge assignments. -/
private theorem deletionOK_of_compatible_basis {code : Nat} (hc : code < 2 ^ edgeCount 7)
    (hbasis : basisCompatible (codedRows 7 code))
    (B : Fin 3 → Mask 7) (C : Fin 3 → Mask 3)
    (hb : ∀ i, maskCompatible (codedRows 7 code) (B i))
    (hsep : ∀ i j, i ≠ j → separated (B i) (B j))
    (hd : ∀ i : Fin 3, (C i).getLsbD i = false)
    (hs : ∀ i j : Fin 3, (C i).getLsbD j = (C j).getLsbD i) :
    deletionOK (fullRows (codedRows 7 code) B C) = true := by
  let P (c : Nat) : Prop :=
    ∀ (B : Fin 3 → Mask 7) (C : Fin 3 → Mask 3),
      basisCompatible (codedRows 7 c) →
      (∀ i, maskCompatible (codedRows 7 c) (B i)) →
      (∀ i j, i ≠ j → separated (B i) (B j)) →
      (∀ i : Fin 3, (C i).getLsbD i = false) →
      (∀ i j : Fin 3, (C i).getLsbD j = (C j).getLsbD i) →
      deletionOK (fullRows (codedRows 7 c) B C) = true
  have hP : P code := by
    apply transfer_representatives P _ _ code hc
    · intro rep hrep B C hbasis hb hsep hd hs
      have hcheck := (checkedRepresentatives rep hrep).2
      change (!basisOK (codedRows 7 rep) ||
        (outsideTriples (codedRows 7 rep)).all (checkExtension (codedRows 7 rep))) = true at hcheck
      rw [(basisOK_iff _).mpr hbasis, Bool.not_true, Bool.false_or] at hcheck
      exact lift_basis_certificate (List.all_eq_true.mp hcheck) B C hb hsep hd hs
    · intro code rep hc hrange hrel hrep B C hbasis hb hsep hd hs
      obtain ⟨p, hp⟩ := hrel
      have hrows := codedRows_eq_pullRows hc hrange hp
      let A' := codedRows 7 rep
      let B' : Fin 3 → Mask 7 := fun i => pullMask p (B i)
      have hcompat : basisCompatible A' := by
        rw [show A' = _ from hrows]
        exact basisCompatible_pullRows p _ hbasis
      have hmem (i : Fin 3) : maskCompatible A' (B' i) := by
        rw [show A' = _ from hrows]
        exact maskCompatible_pullMask p _ _ (hb i)
      have hsep' (i j : Fin 3) (hij : i ≠ j) : separated (B' i) (B' j) :=
        separated_pullMask p _ _ (hsep i j hij)
      have hok := hrep B' C hcompat hmem hsep' hd hs
      have hback := deletionOK_pullRows (blockPerm p.symm (.refl (Fin 3))) _ hok
      have hR :
          pullRows (blockPerm p.symm (.refl (Fin 3))) (fullRows A' B' C) =
            fullRows (codedRows 7 code) B C := by
        rw [← fullRows_pull]
        congr 1
        · funext i
          apply pullMask_eq_of_bits
          intro j
          rw [pullRows_bit, show A' = _ from hrows, pullRows_bit,
            Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        · funext i
          apply pullMask_eq_of_bits
          intro j
          rw [pullMask_bit]
          change (pullMask p (B i)).getLsbD (p.symm j) = _
          rw [pullMask_bit, Equiv.apply_symm_apply]
        · funext i
          apply pullMask_eq_of_bits
          intro j
          rw [pullRows_bit, Equiv.refl_apply, Equiv.refl_apply]
      exact hR ▸ hback
  exact hP B C hbasis hb hsep hd hs

private theorem triple_masks_compatible {A : Fin 7 → Mask 7}
    {triple : Mask 7 × Mask 7 × Mask 7} (h : triple ∈ outsideTriples A) :
    (∀ i, maskCompatible A (tripleMasks triple i)) ∧
      (∀ i j, i ≠ j → separated (tripleMasks triple i) (tripleMasks triple j)) := by
  obtain ⟨a, b, c⟩ := triple
  obtain ⟨ha, hb, hc, _, _, hab, hac, hbc⟩ := (mem_outsideTriples _ _ _ _).mp h
  have swap {m n : Mask 7} (hs : separated m n) : separated n m := by
    unfold separated at *
    rwa [BitVec.xor_comm]
  constructor
  · intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact (hij rfl).elim
      | exact hab
      | exact hac
      | exact hbc
      | exact swap hab
      | exact swap hac
      | exact swap hbc

/-- Exact original extension checker, on each compatible labeled basis code
and each triple produced by the original sorted enumeration. -/
private theorem orderTen_extension {code : Nat} (hc : code < 2 ^ edgeCount 7)
    (hb : basisCompatible (codedRows 7 code)) {triple : Mask 7 × Mask 7 × Mask 7}
    (ht : triple ∈ outsideTriples (codedRows 7 code)) :
    checkExtension (codedRows 7 code) triple = true := by
  obtain ⟨hm, hsep⟩ := triple_masks_compatible ht
  unfold checkExtension
  apply List.all_eq_true.mpr
  intro c _
  let C : Fin 3 → Mask 3 := rowsOfCode (BitVec.ofNat (edgeCount 3) c)
  change deletionOK (fullRows (codedRows 7 code) (tripleMasks triple) C) = true
  apply deletionOK_of_compatible_basis hc hb (tripleMasks triple) C hm hsep
  · intro i
    change (rowsOfCode (t := 3) (BitVec.ofNat (edgeCount 3) c) i).getLsbD i = false
    rw [rowsOfCode_bit (t := 3) _ i i]
    simp only [lt_irrefl, ↓reduceIte]
  · intro i j
    change (rowsOfCode (t := 3) (BitVec.ofNat (edgeCount 3) c) i).getLsbD j =
      (rowsOfCode (t := 3) (BitVec.ofNat (edgeCount 3) c) j).getLsbD i
    rw [rowsOfCode_bit (t := 3) _ i j, rowsOfCode_bit (t := 3) _ j i]
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, not_lt_of_ge h.le]
    · rfl
    · simp [h, not_lt_of_ge h.le]

/-- The checked order-ten census gives an actual safe deletion in every eligible join
with a seven-element generator. -/
theorem orderTen_deletion {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hcard : Fintype.card V = 10) (hf : Generator (joinOne H) 4 Finset.univ)
    {S : Finset V} (hScard : S.card = 7) (hS : Generator H 4 S) :
    ∃ v : Option V, Generator (joinOne H) 4 (Finset.univ.erase v) := by
  have orderTen_full_range : checkOrderTenRange 0 (2 ^ edgeCount 7) = true := by
    unfold checkOrderTenRange
    apply List.all_eq_true.mpr
    intro code hm
    have hc : code < 2 ^ edgeCount 7 := by
      obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hm
      simpa using hi
    let A := codedRows 7 code
    change (!basisOK A || (outsideTriples A).all (checkExtension A)) = true
    cases h : basisOK A
    · rfl
    · rw [Bool.not_true, Bool.false_or]
      apply List.all_eq_true.mpr
      intro triple ht
      exact orderTen_extension hc ((basisOK_iff A).mp h) ht
  exact orderTen_deletion_of_check orderTen_full_range H hcard hf hScard hS


end D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimension.ExactFour.Census
