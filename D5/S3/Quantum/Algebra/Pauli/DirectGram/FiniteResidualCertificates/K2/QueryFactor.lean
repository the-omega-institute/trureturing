import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K2.QueryBase

/- All 784 actual K2 cells, after one complete list correspondence. -/

namespace PauliDirectGramDraft.FiniteResidualCertificates.K2Queries

local instance : NeZero IntegerResidualGenerated.K2.dimension := ⟨by decide⟩

/- Mirror the actual producer's 13 balanced chunks. The complete correspondence
   below is proved in Lean; generated values are not trusted as facts. -/

private def factorLiteralChunk000 : Array Int :=
  #[16977729, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    (-2420763), 16454365, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    (-759487), 57494, 8410960, 0,
    0, 0, 0, 0]

private def factorLiteralChunk001 : Array Int :=
  #[0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    (-759487), 57494, 4596361, 7043984,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    (-759487), 57494, 4596361, 2489113,
    6589539, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0]

private def factorLiteralChunk002 : Array Int :=
  #[0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    (-759487), 57494, 1878424, 1017242,
    703146, 8104725, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    (-759487), 57494, 1878424, 1017242,
    703146, 4145993, 6964001, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0]

private def factorLiteralChunk003 : Array Int :=
  #[0, 0, 0, 0,
    (-759487), 57494, 1878424, 1017242,
    703146, 4145993, 2356817, 6553070,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    16311909, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0]

private def factorLiteralChunk004 : Array Int :=
  #[0, 0, 0, 0,
    (-10987069), 12056645, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    (-2420763), (-13269521), 1527009, 826936,
    571601, 1077412, 612462, 430596,
    0, 0, 9465848, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    (-759487), 734194, (-6549030), (-269376),
    (-186200), (-133163), (-75697), (-53219),
    0, 0, 2242883, 4706875]

private def factorLiteralChunk005 : Array Int :=
  #[0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    (-759487), 734194, (-3804463), (-5337454),
    (-186200), (-133163), (-75697), (-53219),
    0, 0, 2242883, 1419044,
    4487871, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    (-759487), 734194, (-3804463), (-2060269),
    (-4927310), (-133163), (-75697), (-53219),
    0, 0, 2242883, 1419044,
    1039597, 4365801, 0, 0,
    0, 0, 0, 0]

private def factorLiteralChunk006 : Array Int :=
  #[0, 0, 0, 0,
    0, 0, 0, 0,
    (-759487), 734194, (-1639058), (-887615),
    (-613544), (-6251964), (-239145), (-168133),
    0, 0, 2242883, (-364163),
    (-266787), (-210719), 4680436, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    (-759487), 734194, (-1639058), (-887615),
    (-613544), (-3403694), (-5249677), (-168133),
    0, 0, 2242883, (-364163),
    (-266787), (-210719), 1374032, 4474205,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0]

private def factorLiteralChunk007 : Array Int :=
  #[(-759487), 734194, (-1639058), (-887615),
    (-613544), (-3403694), (-1934852), (-4883003),
    0, 0, 2242883, (-364163),
    (-266787), (-210719), 1374032, 1015399,
    4357462, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    (-9131903), (-3841244), (-2331372), (-1262531),
    (-872696), (-1644947), (-935081), (-657415),
    0, 0, (-11245240), (-1674909),
    (-1227044), (-969166), (-1928262), (-1424971),
    (-1131094), 6289627, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0]

private def factorLiteralChunk008 : Array Int :=
  #[(-9798177), (-2130325), 0, 0,
    0, 0, 0, 0,
    0, 0, 12866429, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    5025082, (-8677046), 0, 0,
    0, 0, 0, 0,
    0, 0, (-11539919), 5689926,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    8796381, (-3884938), 0, 0,
    0, 0, 0, 0]

private def factorLiteralChunk009 : Array Int :=
  #[0, 0, (-5686319), 1325669,
    11811761, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    (-9261634), 4090418, 0, 0,
    0, 0, 0, 0,
    0, 0, 4775772, (-1113390),
    (-2864480), 11459725, 0, 0,
    0, 0, 0, 0,
    3177764, (-1761734), (-974828), (-527908),
    (-364905), (-687809), (-390990), (-274888),
    0, 0, (-5190554), (-445181),
    (-326141), (-257598), (-512520), (-378749),
    (-300638), 1531903, 0, 0,
    0, 0, 18264317, 0]

private def factorLiteralChunk010 : Array Int :=
  #[0, 0, 0, 0,
    (-3177764), 1761734, 974828, 527908,
    364905, 687809, 390990, 274888,
    0, 0, 5190554, 445181,
    326141, 257598, 512520, 378749,
    300638, (-1531903), 0, 0,
    0, 0, (-408490), 18259748,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    (-8796381), 3884938, 0, 0,
    0, 0, 0, 0,
    0, 0, 5686319, (-1325669),
    (-4458217), (-4955985), 0, 0,
    9750908, 0, 0, 0,
    0, 0, 0, 0]

private def factorLiteralChunk011 : Array Int :=
  #[0, 0, 0, 0,
    9261634, (-4090418), 0, 0,
    0, 0, 0, 0,
    0, 0, (-4775772), 1113390,
    (-3727112), (-5527922), 0, 0,
    (-7983577), 5598549, 0, 0,
    (-3177764), 1761734, 974828, 527908,
    364905, 687809, 390990, 274888,
    0, 0, 5190554, 445181,
    326141, 257598, 512520, 378749,
    300638, (-1531903), 0, 0,
    0, 0, (-408490), (-16967947),
    0, 0, 6745901, 0,
    3177764, (-1761734), (-974828), (-527908),
    (-364905), (-687809), (-390990), (-274888),
    0, 0, (-5190554), (-445181)]

private def factorLiteralChunk012 : Array Int :=
  #[(-326141), (-257598), (-512520), (-378749),
    (-300638), 1531903, 0, 0,
    0, 0, (-16954567), (-787884),
    0, 0, (-4114398), 5345924]

private def factorFlat : List Int :=
  #[16977729, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    (-2420763), 16454365, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    (-759487), 57494, 8410960, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    (-759487), 57494, 4596361, 7043984,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    (-759487), 57494, 4596361, 2489113,
    6589539, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    (-759487), 57494, 1878424, 1017242,
    703146, 8104725, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    (-759487), 57494, 1878424, 1017242,
    703146, 4145993, 6964001, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    (-759487), 57494, 1878424, 1017242,
    703146, 4145993, 2356817, 6553070,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    16311909, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    (-10987069), 12056645, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    (-2420763), (-13269521), 1527009, 826936,
    571601, 1077412, 612462, 430596,
    0, 0, 9465848, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    (-759487), 734194, (-6549030), (-269376),
    (-186200), (-133163), (-75697), (-53219),
    0, 0, 2242883, 4706875,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    (-759487), 734194, (-3804463), (-5337454),
    (-186200), (-133163), (-75697), (-53219),
    0, 0, 2242883, 1419044,
    4487871, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    (-759487), 734194, (-3804463), (-2060269),
    (-4927310), (-133163), (-75697), (-53219),
    0, 0, 2242883, 1419044,
    1039597, 4365801, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    (-759487), 734194, (-1639058), (-887615),
    (-613544), (-6251964), (-239145), (-168133),
    0, 0, 2242883, (-364163),
    (-266787), (-210719), 4680436, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    (-759487), 734194, (-1639058), (-887615),
    (-613544), (-3403694), (-5249677), (-168133),
    0, 0, 2242883, (-364163),
    (-266787), (-210719), 1374032, 4474205,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    (-759487), 734194, (-1639058), (-887615),
    (-613544), (-3403694), (-1934852), (-4883003),
    0, 0, 2242883, (-364163),
    (-266787), (-210719), 1374032, 1015399,
    4357462, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    (-9131903), (-3841244), (-2331372), (-1262531),
    (-872696), (-1644947), (-935081), (-657415),
    0, 0, (-11245240), (-1674909),
    (-1227044), (-969166), (-1928262), (-1424971),
    (-1131094), 6289627, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    (-9798177), (-2130325), 0, 0,
    0, 0, 0, 0,
    0, 0, 12866429, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    5025082, (-8677046), 0, 0,
    0, 0, 0, 0,
    0, 0, (-11539919), 5689926,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    8796381, (-3884938), 0, 0,
    0, 0, 0, 0,
    0, 0, (-5686319), 1325669,
    11811761, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    (-9261634), 4090418, 0, 0,
    0, 0, 0, 0,
    0, 0, 4775772, (-1113390),
    (-2864480), 11459725, 0, 0,
    0, 0, 0, 0,
    3177764, (-1761734), (-974828), (-527908),
    (-364905), (-687809), (-390990), (-274888),
    0, 0, (-5190554), (-445181),
    (-326141), (-257598), (-512520), (-378749),
    (-300638), 1531903, 0, 0,
    0, 0, 18264317, 0,
    0, 0, 0, 0,
    (-3177764), 1761734, 974828, 527908,
    364905, 687809, 390990, 274888,
    0, 0, 5190554, 445181,
    326141, 257598, 512520, 378749,
    300638, (-1531903), 0, 0,
    0, 0, (-408490), 18259748,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    (-8796381), 3884938, 0, 0,
    0, 0, 0, 0,
    0, 0, 5686319, (-1325669),
    (-4458217), (-4955985), 0, 0,
    9750908, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    9261634, (-4090418), 0, 0,
    0, 0, 0, 0,
    0, 0, (-4775772), 1113390,
    (-3727112), (-5527922), 0, 0,
    (-7983577), 5598549, 0, 0,
    (-3177764), 1761734, 974828, 527908,
    364905, 687809, 390990, 274888,
    0, 0, 5190554, 445181,
    326141, 257598, 512520, 378749,
    300638, (-1531903), 0, 0,
    0, 0, (-408490), (-16967947),
    0, 0, 6745901, 0,
    3177764, (-1761734), (-974828), (-527908),
    (-364905), (-687809), (-390990), (-274888),
    0, 0, (-5190554), (-445181),
    (-326141), (-257598), (-512520), (-378749),
    (-300638), 1531903, 0, 0,
    0, 0, (-16954567), (-787884),
    0, 0, (-4114398), 5345924].toList

private theorem factor_actual_toList :
    IntegerResidualGenerated.K2.factorNumerators.toList = factorFlat := by
  change ((((factorLiteralChunk000 ++ (factorLiteralChunk001 ++ factorLiteralChunk002)) ++
  (factorLiteralChunk003 ++ (factorLiteralChunk004 ++ factorLiteralChunk005))) ++
  ((factorLiteralChunk006 ++ (factorLiteralChunk007 ++ factorLiteralChunk008)) ++
  ((factorLiteralChunk009 ++ factorLiteralChunk010) ++ (factorLiteralChunk011 ++
  factorLiteralChunk012))))).toList = factorFlat
  simp only [Array.toList_append] <;> rfl

private def factorRow00 : Index → Int :=
  ![16977729, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

private def factorRow01 : Index → Int :=
  ![(-2420763), 16454365, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

private def factorRow02 : Index → Int :=
  ![(-759487), 57494, 8410960,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

private def factorRow03 : Index → Int :=
  ![(-759487), 57494, 4596361,
    7043984, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

private def factorRow04 : Index → Int :=
  ![(-759487), 57494, 4596361,
    2489113, 6589539, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

private def factorRow05 : Index → Int :=
  ![(-759487), 57494, 1878424,
    1017242, 703146, 8104725,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

private def factorRow06 : Index → Int :=
  ![(-759487), 57494, 1878424,
    1017242, 703146, 4145993,
    6964001, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

private def factorRow07 : Index → Int :=
  ![(-759487), 57494, 1878424,
    1017242, 703146, 4145993,
    2356817, 6553070, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

private def factorRow08 : Index → Int :=
  ![0, 0, 0,
    0, 0, 0,
    0, 0, 16311909,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

private def factorRow09 : Index → Int :=
  ![0, 0, 0,
    0, 0, 0,
    0, 0, (-10987069),
    12056645, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

private def factorRow10 : Index → Int :=
  ![(-2420763), (-13269521), 1527009,
    826936, 571601, 1077412,
    612462, 430596, 0,
    0, 9465848, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

private def factorRow11 : Index → Int :=
  ![(-759487), 734194, (-6549030),
    (-269376), (-186200), (-133163),
    (-75697), (-53219), 0,
    0, 2242883, 4706875,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

private def factorRow12 : Index → Int :=
  ![(-759487), 734194, (-3804463),
    (-5337454), (-186200), (-133163),
    (-75697), (-53219), 0,
    0, 2242883, 1419044,
    4487871, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

private def factorRow13 : Index → Int :=
  ![(-759487), 734194, (-3804463),
    (-2060269), (-4927310), (-133163),
    (-75697), (-53219), 0,
    0, 2242883, 1419044,
    1039597, 4365801, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

private def factorRow14 : Index → Int :=
  ![(-759487), 734194, (-1639058),
    (-887615), (-613544), (-6251964),
    (-239145), (-168133), 0,
    0, 2242883, (-364163),
    (-266787), (-210719), 4680436,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

private def factorRow15 : Index → Int :=
  ![(-759487), 734194, (-1639058),
    (-887615), (-613544), (-3403694),
    (-5249677), (-168133), 0,
    0, 2242883, (-364163),
    (-266787), (-210719), 1374032,
    4474205, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

private def factorRow16 : Index → Int :=
  ![(-759487), 734194, (-1639058),
    (-887615), (-613544), (-3403694),
    (-1934852), (-4883003), 0,
    0, 2242883, (-364163),
    (-266787), (-210719), 1374032,
    1015399, 4357462, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

private def factorRow17 : Index → Int :=
  ![(-9131903), (-3841244), (-2331372),
    (-1262531), (-872696), (-1644947),
    (-935081), (-657415), 0,
    0, (-11245240), (-1674909),
    (-1227044), (-969166), (-1928262),
    (-1424971), (-1131094), 6289627,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

private def factorRow18 : Index → Int :=
  ![0, 0, 0,
    0, 0, 0,
    0, 0, (-9798177),
    (-2130325), 0, 0,
    0, 0, 0,
    0, 0, 0,
    12866429, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

private def factorRow19 : Index → Int :=
  ![0, 0, 0,
    0, 0, 0,
    0, 0, 5025082,
    (-8677046), 0, 0,
    0, 0, 0,
    0, 0, 0,
    (-11539919), 5689926, 0,
    0, 0, 0,
    0, 0, 0,
    0]

private def factorRow20 : Index → Int :=
  ![0, 0, 0,
    0, 0, 0,
    0, 0, 8796381,
    (-3884938), 0, 0,
    0, 0, 0,
    0, 0, 0,
    (-5686319), 1325669, 11811761,
    0, 0, 0,
    0, 0, 0,
    0]

private def factorRow21 : Index → Int :=
  ![0, 0, 0,
    0, 0, 0,
    0, 0, (-9261634),
    4090418, 0, 0,
    0, 0, 0,
    0, 0, 0,
    4775772, (-1113390), (-2864480),
    11459725, 0, 0,
    0, 0, 0,
    0]

private def factorRow22 : Index → Int :=
  ![3177764, (-1761734), (-974828),
    (-527908), (-364905), (-687809),
    (-390990), (-274888), 0,
    0, (-5190554), (-445181),
    (-326141), (-257598), (-512520),
    (-378749), (-300638), 1531903,
    0, 0, 0,
    0, 18264317, 0,
    0, 0, 0,
    0]

private def factorRow23 : Index → Int :=
  ![(-3177764), 1761734, 974828,
    527908, 364905, 687809,
    390990, 274888, 0,
    0, 5190554, 445181,
    326141, 257598, 512520,
    378749, 300638, (-1531903),
    0, 0, 0,
    0, (-408490), 18259748,
    0, 0, 0,
    0]

private def factorRow24 : Index → Int :=
  ![0, 0, 0,
    0, 0, 0,
    0, 0, (-8796381),
    3884938, 0, 0,
    0, 0, 0,
    0, 0, 0,
    5686319, (-1325669), (-4458217),
    (-4955985), 0, 0,
    9750908, 0, 0,
    0]

private def factorRow25 : Index → Int :=
  ![0, 0, 0,
    0, 0, 0,
    0, 0, 9261634,
    (-4090418), 0, 0,
    0, 0, 0,
    0, 0, 0,
    (-4775772), 1113390, (-3727112),
    (-5527922), 0, 0,
    (-7983577), 5598549, 0,
    0]

private def factorRow26 : Index → Int :=
  ![(-3177764), 1761734, 974828,
    527908, 364905, 687809,
    390990, 274888, 0,
    0, 5190554, 445181,
    326141, 257598, 512520,
    378749, 300638, (-1531903),
    0, 0, 0,
    0, (-408490), (-16967947),
    0, 0, 6745901,
    0]

private def factorRow27 : Index → Int :=
  ![3177764, (-1761734), (-974828),
    (-527908), (-364905), (-687809),
    (-390990), (-274888), 0,
    0, (-5190554), (-445181),
    (-326141), (-257598), (-512520),
    (-378749), (-300638), 1531903,
    0, 0, 0,
    0, (-16954567), (-787884),
    0, 0, (-4114398),
    5345924]

def factorValues : Index → Index → Int :=
  ![factorRow00, factorRow01, factorRow02, factorRow03, factorRow04,
    factorRow05, factorRow06, factorRow07, factorRow08, factorRow09,
    factorRow10, factorRow11, factorRow12, factorRow13, factorRow14,
    factorRow15, factorRow16, factorRow17, factorRow18, factorRow19,
    factorRow20, factorRow21, factorRow22, factorRow23, factorRow24,
    factorRow25, factorRow26, factorRow27]

private theorem factor_row00_query (j : Index) :
    IntegerResidualGenerated.K2.cnum 0 j = factorRow00 j := by
  unfold IntegerResidualBlock.cnum
  rw [← Array.getElem!_toList, factor_actual_toList]
  fin_cases j <;> decide +kernel

private theorem factor_row01_query (j : Index) :
    IntegerResidualGenerated.K2.cnum 1 j = factorRow01 j := by
  unfold IntegerResidualBlock.cnum
  rw [← Array.getElem!_toList, factor_actual_toList]
  fin_cases j <;> decide +kernel

private theorem factor_row02_query (j : Index) :
    IntegerResidualGenerated.K2.cnum 2 j = factorRow02 j := by
  unfold IntegerResidualBlock.cnum
  rw [← Array.getElem!_toList, factor_actual_toList]
  fin_cases j <;> decide +kernel

private theorem factor_row03_query (j : Index) :
    IntegerResidualGenerated.K2.cnum 3 j = factorRow03 j := by
  unfold IntegerResidualBlock.cnum
  rw [← Array.getElem!_toList, factor_actual_toList]
  fin_cases j <;> decide +kernel

private theorem factor_row04_query (j : Index) :
    IntegerResidualGenerated.K2.cnum 4 j = factorRow04 j := by
  unfold IntegerResidualBlock.cnum
  rw [← Array.getElem!_toList, factor_actual_toList]
  fin_cases j <;> decide +kernel

private theorem factor_row05_query (j : Index) :
    IntegerResidualGenerated.K2.cnum 5 j = factorRow05 j := by
  unfold IntegerResidualBlock.cnum
  rw [← Array.getElem!_toList, factor_actual_toList]
  fin_cases j <;> decide +kernel

private theorem factor_row06_query (j : Index) :
    IntegerResidualGenerated.K2.cnum 6 j = factorRow06 j := by
  unfold IntegerResidualBlock.cnum
  rw [← Array.getElem!_toList, factor_actual_toList]
  fin_cases j <;> decide +kernel

private theorem factor_row07_query (j : Index) :
    IntegerResidualGenerated.K2.cnum 7 j = factorRow07 j := by
  unfold IntegerResidualBlock.cnum
  rw [← Array.getElem!_toList, factor_actual_toList]
  fin_cases j <;> decide +kernel

private theorem factor_row08_query (j : Index) :
    IntegerResidualGenerated.K2.cnum 8 j = factorRow08 j := by
  unfold IntegerResidualBlock.cnum
  rw [← Array.getElem!_toList, factor_actual_toList]
  fin_cases j <;> decide +kernel

private theorem factor_row09_query (j : Index) :
    IntegerResidualGenerated.K2.cnum 9 j = factorRow09 j := by
  unfold IntegerResidualBlock.cnum
  rw [← Array.getElem!_toList, factor_actual_toList]
  fin_cases j <;> decide +kernel

private theorem factor_row10_query (j : Index) :
    IntegerResidualGenerated.K2.cnum 10 j = factorRow10 j := by
  unfold IntegerResidualBlock.cnum
  rw [← Array.getElem!_toList, factor_actual_toList]
  fin_cases j <;> decide +kernel

private theorem factor_row11_query (j : Index) :
    IntegerResidualGenerated.K2.cnum 11 j = factorRow11 j := by
  unfold IntegerResidualBlock.cnum
  rw [← Array.getElem!_toList, factor_actual_toList]
  fin_cases j <;> decide +kernel

private theorem factor_row12_query (j : Index) :
    IntegerResidualGenerated.K2.cnum 12 j = factorRow12 j := by
  unfold IntegerResidualBlock.cnum
  rw [← Array.getElem!_toList, factor_actual_toList]
  fin_cases j <;> decide +kernel

private theorem factor_row13_query (j : Index) :
    IntegerResidualGenerated.K2.cnum 13 j = factorRow13 j := by
  unfold IntegerResidualBlock.cnum
  rw [← Array.getElem!_toList, factor_actual_toList]
  fin_cases j <;> decide +kernel

private theorem factor_row14_query (j : Index) :
    IntegerResidualGenerated.K2.cnum 14 j = factorRow14 j := by
  unfold IntegerResidualBlock.cnum
  rw [← Array.getElem!_toList, factor_actual_toList]
  fin_cases j <;> decide +kernel

private theorem factor_row15_query (j : Index) :
    IntegerResidualGenerated.K2.cnum 15 j = factorRow15 j := by
  unfold IntegerResidualBlock.cnum
  rw [← Array.getElem!_toList, factor_actual_toList]
  fin_cases j <;> decide +kernel

private theorem factor_row16_query (j : Index) :
    IntegerResidualGenerated.K2.cnum 16 j = factorRow16 j := by
  unfold IntegerResidualBlock.cnum
  rw [← Array.getElem!_toList, factor_actual_toList]
  fin_cases j <;> decide +kernel

private theorem factor_row17_query (j : Index) :
    IntegerResidualGenerated.K2.cnum 17 j = factorRow17 j := by
  unfold IntegerResidualBlock.cnum
  rw [← Array.getElem!_toList, factor_actual_toList]
  fin_cases j <;> decide +kernel

private theorem factor_row18_query (j : Index) :
    IntegerResidualGenerated.K2.cnum 18 j = factorRow18 j := by
  unfold IntegerResidualBlock.cnum
  rw [← Array.getElem!_toList, factor_actual_toList]
  fin_cases j <;> decide +kernel

private theorem factor_row19_query (j : Index) :
    IntegerResidualGenerated.K2.cnum 19 j = factorRow19 j := by
  unfold IntegerResidualBlock.cnum
  rw [← Array.getElem!_toList, factor_actual_toList]
  fin_cases j <;> decide +kernel

private theorem factor_row20_query (j : Index) :
    IntegerResidualGenerated.K2.cnum 20 j = factorRow20 j := by
  unfold IntegerResidualBlock.cnum
  rw [← Array.getElem!_toList, factor_actual_toList]
  fin_cases j <;> decide +kernel

private theorem factor_row21_query (j : Index) :
    IntegerResidualGenerated.K2.cnum 21 j = factorRow21 j := by
  unfold IntegerResidualBlock.cnum
  rw [← Array.getElem!_toList, factor_actual_toList]
  fin_cases j <;> decide +kernel

private theorem factor_row22_query (j : Index) :
    IntegerResidualGenerated.K2.cnum 22 j = factorRow22 j := by
  unfold IntegerResidualBlock.cnum
  rw [← Array.getElem!_toList, factor_actual_toList]
  fin_cases j <;> decide +kernel

private theorem factor_row23_query (j : Index) :
    IntegerResidualGenerated.K2.cnum 23 j = factorRow23 j := by
  unfold IntegerResidualBlock.cnum
  rw [← Array.getElem!_toList, factor_actual_toList]
  fin_cases j <;> decide +kernel

private theorem factor_row24_query (j : Index) :
    IntegerResidualGenerated.K2.cnum 24 j = factorRow24 j := by
  unfold IntegerResidualBlock.cnum
  rw [← Array.getElem!_toList, factor_actual_toList]
  fin_cases j <;> decide +kernel

private theorem factor_row25_query (j : Index) :
    IntegerResidualGenerated.K2.cnum 25 j = factorRow25 j := by
  unfold IntegerResidualBlock.cnum
  rw [← Array.getElem!_toList, factor_actual_toList]
  fin_cases j <;> decide +kernel

private theorem factor_row26_query (j : Index) :
    IntegerResidualGenerated.K2.cnum 26 j = factorRow26 j := by
  unfold IntegerResidualBlock.cnum
  rw [← Array.getElem!_toList, factor_actual_toList]
  fin_cases j <;> decide +kernel

private theorem factor_row27_query (j : Index) :
    IntegerResidualGenerated.K2.cnum 27 j = factorRow27 j := by
  unfold IntegerResidualBlock.cnum
  rw [← Array.getElem!_toList, factor_actual_toList]
  fin_cases j <;> decide +kernel

theorem factor_query (i j : Index) :
    IntegerResidualGenerated.K2.cnum i j = factorValues i j := by
  fin_cases i
  · exact factor_row00_query j
  · exact factor_row01_query j
  · exact factor_row02_query j
  · exact factor_row03_query j
  · exact factor_row04_query j
  · exact factor_row05_query j
  · exact factor_row06_query j
  · exact factor_row07_query j
  · exact factor_row08_query j
  · exact factor_row09_query j
  · exact factor_row10_query j
  · exact factor_row11_query j
  · exact factor_row12_query j
  · exact factor_row13_query j
  · exact factor_row14_query j
  · exact factor_row15_query j
  · exact factor_row16_query j
  · exact factor_row17_query j
  · exact factor_row18_query j
  · exact factor_row19_query j
  · exact factor_row20_query j
  · exact factor_row21_query j
  · exact factor_row22_query j
  · exact factor_row23_query j
  · exact factor_row24_query j
  · exact factor_row25_query j
  · exact factor_row26_query j
  · exact factor_row27_query j

end PauliDirectGramDraft.FiniteResidualCertificates.K2Queries
