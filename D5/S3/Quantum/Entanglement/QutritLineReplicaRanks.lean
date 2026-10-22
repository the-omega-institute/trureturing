/- GID: D5/S3/Quantum/Entanglement/QutritLineReplicaRanks
   generality: I
   mirror-B: D5/B/S3/Quantum/Entanglement/QutritLineReplicaRanks
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Quantum/Entanglement/QutritLabelledCutObstruction.claim; result=D5/S3/Quantum/Entanglement/QutritLabelledCutObstruction.result; claim=D5/S3/Quantum/Entanglement/QutritLabelledCutObstruction.claim
   digest: Actual qutrit line constraints for the seven cuts and six mergers. -/

import D5.S3.Quantum.Entanglement.PrimeLineReplica

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
namespace D5.S3.Quantum.Entanglement.QutritLabelledCutObstruction
open D5.S3.Quantum.Entanglement.PrimeBipartiteReplica Matrix
open scoped BigOperators Classical

/-- The seven unordered bipartitions of four labelled parties. -/
abbrev Cut4 := Fin 7

/-- The four singleton cuts followed by AB:CD, AC:BD and AD:BC. -/
def cutAllocation : Cut4 → Fin 4 → Fin 2 :=
  ![![0, 1, 1, 1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1],
    ![0, 0, 1, 1], ![0, 1, 0, 1], ![0, 1, 1, 0]]

/-- The distinct mergers AB, AC, AD, BC, BD and CD, each counted once. -/
def mergerAllocation : Fin 6 → Fin 4 → Fin 3 :=
  ![![0, 0, 1, 2], ![0, 1, 0, 2], ![0, 1, 2, 0],
    ![0, 1, 1, 2], ![0, 1, 2, 1], ![0, 1, 2, 2]]

def bellDirection : Fin 4 → ZMod 3 := ![1, 1, 0, 0]
def ghzDirection : Fin 4 → ZMod 3 := fun _ => 1

theorem rank_from_columns {F : Type*} [Field F] {m n r : ℕ}
    (M : Matrix (Fin m) (Fin n) F) (cols : Fin r → Fin n)
    (Q : Matrix (Fin r) (Fin n) F) (U : Matrix (Fin r) (Fin m) F)
    (hf : M = M.submatrix id cols * Q) (hi : U * M.submatrix id cols = 1) :
    M.rank = r := by
  apply le_antisymm
  · calc M.rank = (M.submatrix id cols * Q).rank := congrArg Matrix.rank hf
         _ ≤ (M.submatrix id cols).rank := Matrix.rank_mul_le_left _ _
         _ ≤ r := Matrix.rank_le_width _
  · calc r = (1 : Matrix (Fin r) (Fin r) F).rank := by simp
         _ = (U * M.submatrix id cols).rank := congrArg Matrix.rank hi.symm
         _ ≤ (M.submatrix id cols).rank := Matrix.rank_mul_le_right _ _
         _ ≤ M.rank := Matrix.rank_submatrix_le _ _ _

private def rankEntry {m n : ℕ} (rows : Fin m → ℕ) : Matrix (Fin m) (Fin n) (ZMod 3) :=
  fun i j => (rows i / 3 ^ j.val : ℕ)

private def lineIndex2 : Fin 3 ≃ Replica 3 2 where
  toFun i j := (i.val / 3 ^ j.val : ℕ)
  invFun r := ⟨(r 0).val, by
    have h0 := (r 0).val_lt
    norm_num at h0
    omega⟩
  left_inv := by decide
  right_inv := by decide

private def lineIndex3 : Fin 9 ≃ Replica 3 3 where
  toFun i j := (i.val / 3 ^ j.val : ℕ)
  invFun r := ⟨(r 0).val + 3 * (r 1).val, by
    have h0 := (r 0).val_lt
    have h1 := (r 1).val_lt
    norm_num at h0 h1
    omega⟩
  left_inv := by decide
  right_inv := by decide

private def lineIndex4 : Fin 27 ≃ Replica 3 4 where
  toFun i j := (i.val / 3 ^ j.val : ℕ)
  invFun r := ⟨(r 0).val + 3 * (r 1).val + 9 * (r 2).val, by
    have h0 := (r 0).val_lt
    have h1 := (r 1).val_lt
    have h2 := (r 2).val_lt
    norm_num at h0 h1 h2
    omega⟩
  left_inv := by decide
  right_inv := by decide

private def lineRowIndex {m k : ℕ} (e : Fin m ≃ Replica 3 k) :
    Fin (m * 4) ≃ Replica 3 k × Fin 4 :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr e (Equiv.refl (Fin 4)))

private def bellFullMRows : Fin 1 → Fin 108 → ℕ :=
  ![![0, 33, 0, 0, 0, 99, 0, 0, 0, 245, 0, 0, 0, 891, 0, 0, 0, 2673, 0, 0, 0, 6615, 0, 0, 0, 4375, 0, 0, 0, 13125, 0, 0, 0, 1467, 0, 0, 0, 649539, 0, 0, 0, 1948617, 0, 0, 0, 4822335, 0, 0, 0, 17537553, 0, 0, 0, 52612659, 0, 0, 0, 130203045, 0, 0, 0, 86113125, 0, 0, 0, 258339375, 0, 0, 0, 28874961, 0, 0, 0, 12784876137, 0, 0, 0, 38354628411, 0, 0, 0, 94918019805, 0, 0, 0, 345191655699, 0, 0, 0, 1035574967097, 0, 0, 0, 2562786534735, 0, 0, 0, 1694964639375, 0, 0, 0, 5084893918125, 0, 0, 0, 568345857363, 0, 0]]

private def bellFullQRows : Fin 1 → Fin 18 → ℕ :=
  ![![4375, 13125, 1467, 13149, 1539, 4617, 86113125, 258339375, 28874961, 258811767, 30292137, 90876411, 1694964639375, 5084893918125, 568345857363, 5094192009861, 596240132571, 1788720397713]]

private def bellFullURows : Fin 1 → Fin 18 → ℕ :=
  ![![258319692, 20920706412, 3189132, 20920706406, 3188646, 258280326, 38772399960773141460990732, 3140085799064731035063063852, 478671604453989400752972, 3140085798164163223281069126, 478598658461235059180166, 38766491335360039793593446, 5819529231701627692800828152245723193146572, 471310032811906868267770510362784163610874092, 71846039897550959170380594472169422137612, 471310032676736470998135463891743276362238246, 71835091095372118731616440160302282634086, 5818642378725141617260931652984484893360966]]

private def bellFullColumns : Fin 1 → Fin 18 → Fin 27 :=
  ![![0, 1, 2, 3, 4, 5, 9, 10, 11, 12, 13, 14, 18, 19, 20, 21, 22, 23]]

private def bellFullM (i : Fin 1) : Matrix (Fin 108) (Fin 27) (ZMod 3) := rankEntry (bellFullMRows i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem bellFull_factor : ∀ i : Fin 1,
    bellFullM i = (bellFullM i).submatrix id (bellFullColumns i) * rankEntry (bellFullQRows i) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem bellFull_leftInverse : ∀ i : Fin 1,
    rankEntry (n := 108) (bellFullURows i) * (bellFullM i).submatrix id (bellFullColumns i) = 1 := by
  intro i
  fin_cases i <;> ext u v <;> fin_cases u <;> fin_cases v <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem bellFull_bridge (i : Fin 1) :
    bellFullM i = (lineConstraint (p := 3) (n := 3) 4 0 (id) bellDirection).submatrix
      (lineRowIndex lineIndex4) lineIndex4 := by
  fin_cases i <;> ext u v <;> fin_cases u <;> fin_cases v <;> decide +kernel

private theorem bellFull_rank (i : Fin 1) :
    (lineConstraint (p := 3) (n := 3) 4 0 (id) bellDirection).rank = 18 := by
  have h := rank_from_columns (bellFullM i) (bellFullColumns i)
    (rankEntry (bellFullQRows i)) (rankEntry (bellFullURows i)) (bellFull_factor i) (bellFull_leftInverse i)
  rw [bellFull_bridge, Matrix.rank_submatrix] at h
  exact h

private def ghzFullMRows : Fin 1 → Fin 108 → ℕ :=
  ![![0, 33, 19689, 7, 0, 99, 59067, 21, 0, 245, 177149, 11, 0, 891, 531603, 189, 0, 2673, 1594809, 567, 0, 6615, 4783023, 297, 0, 4375, 14353281, 5103, 0, 13125, 43059843, 15309, 0, 1467, 129141621, 8019, 0, 649539, 387538587, 137781, 0, 1948617, 1162615761, 413343, 0, 4822335, 3486823767, 216513, 0, 17537553, 10463541849, 3720087, 0, 52612659, 31390625547, 11160261, 0, 130203045, 94144241709, 5845851, 0, 86113125, 282515629923, 100442349, 0, 258339375, 847546889769, 301327047, 0, 28874961, 2541894526143, 157837977, 0, 12784876137, 2324522935, 2711943423, 0, 38354628411, 6973568805, 8135830269, 0, 94918019805, 774840987, 4261625379, 0, 345191655699, 62762119245, 73222472421, 0, 1035574967097, 188286357735, 219667417263, 0, 2562786534735, 20920706649, 115063885233, 0, 1694964639375, 1694577219615, 1977006755367, 0, 5084893918125, 5083731658845, 5931020266101, 0, 568345857363, 564859079523, 3106724901291]]

private def ghzFullQRows : Fin 1 → Fin 26 → ℕ :=
  ![![5083731656659, 5083731656661, 5083731656667, 5083731656685, 5083731656739, 5083731656901, 5083731657387, 5083731658845, 5083731663219, 5083731676341, 5083731715707, 5083731833805, 5083732188099, 5083733250981, 5083736439627, 5083746005565, 5083774703379, 5083860796821, 5084119077147, 5084893918125, 5087218441059, 5094192009861, 5115112716267, 5177874835485, 5366161193139, 5931020266101]]

private def ghzFullURows : Fin 1 → Fin 26 → ℕ :=
  ![![5006311009986483202636227962148048, 5006311009986483202636227962148102, 5006311009986483202636227962325195, 5006311009986483202636227962148105, 5006311009986483202636227962325438, 5006311009986483202636227962108682, 5006311009986483202636227963919761, 5006311009986483202636227703828356, 5006311009986483202636238422501308, 5006311009986483202636227962148111, 5006311009986483202636227962325924, 5006311009986483202636227962207097, 5006311009986483202636227967108407, 5006311009986483202636228349529171, 5006311009986483202636259343207714, 5006311009986483202631143972171698, 5006311009986483202842129554595957, 5006311009986483219313409663586330, 5006311009986484553487945635318013, 5006311009986592621625359474566306, 5006311009995346140755880463244040, 5006311010704381190328080938299420, 5006311068136220205676319033597883, 5006315720115180448881062888712096, 5006692530410960148673758204494766, 5037214164369115831675330305389859]]

private def ghzFullColumns : Fin 1 → Fin 26 → Fin 27 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25]]

private def ghzFullM (i : Fin 1) : Matrix (Fin 108) (Fin 27) (ZMod 3) := rankEntry (ghzFullMRows i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem ghzFull_factor : ∀ i : Fin 1,
    ghzFullM i = (ghzFullM i).submatrix id (ghzFullColumns i) * rankEntry (ghzFullQRows i) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem ghzFull_leftInverse : ∀ i : Fin 1,
    rankEntry (n := 108) (ghzFullURows i) * (ghzFullM i).submatrix id (ghzFullColumns i) = 1 := by
  intro i
  fin_cases i <;> ext u v <;> fin_cases u <;> fin_cases v <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem ghzFull_bridge (i : Fin 1) :
    ghzFullM i = (lineConstraint (p := 3) (n := 3) 4 0 (id) ghzDirection).submatrix
      (lineRowIndex lineIndex4) lineIndex4 := by
  fin_cases i <;> ext u v <;> fin_cases u <;> fin_cases v <;> decide +kernel

private theorem ghzFull_rank (i : Fin 1) :
    (lineConstraint (p := 3) (n := 3) 4 0 (id) ghzDirection).rank = 26 := by
  have h := rank_from_columns (ghzFullM i) (ghzFullColumns i)
    (rankEntry (ghzFullQRows i)) (rankEntry (ghzFullURows i)) (ghzFull_factor i) (ghzFull_leftInverse i)
  rw [ghzFull_bridge, Matrix.rank_submatrix] at h
  exact h

private def bellMergerMRows : Fin 5 → Fin 36 → ℕ :=
  ![![0, 33, 0, 0, 0, 99, 0, 0, 0, 245, 0, 0, 0, 891, 0, 0, 0, 2673, 0, 0, 0, 6615, 0, 0, 0, 4375, 0, 0, 0, 13125, 0, 0, 0, 1467, 0, 0],
    ![0, 33, 0, 0, 0, 99, 0, 0, 0, 245, 0, 0, 0, 891, 0, 0, 0, 2673, 0, 0, 0, 6615, 0, 0, 0, 4375, 0, 0, 0, 13125, 0, 0, 0, 1467, 0, 0],
    ![0, 33, 0, 0, 0, 99, 0, 0, 0, 245, 0, 0, 0, 891, 0, 0, 0, 2673, 0, 0, 0, 6615, 0, 0, 0, 4375, 0, 0, 0, 13125, 0, 0, 0, 1467, 0, 0],
    ![0, 33, 0, 0, 0, 99, 0, 0, 0, 245, 0, 0, 0, 891, 0, 0, 0, 2673, 0, 0, 0, 6615, 0, 0, 0, 4375, 0, 0, 0, 13125, 0, 0, 0, 1467, 0, 0],
    ![0, 33, 0, 0, 0, 99, 0, 0, 0, 245, 0, 0, 0, 891, 0, 0, 0, 2673, 0, 0, 0, 6615, 0, 0, 0, 4375, 0, 0, 0, 13125, 0, 0, 0, 1467, 0, 0]]

private def bellMergerQRows : Fin 5 → Fin 6 → ℕ :=
  ![![4375, 13125, 1467, 13149, 1539, 4617],
    ![4375, 13125, 1467, 13149, 1539, 4617],
    ![4375, 13125, 1467, 13149, 1539, 4617],
    ![4375, 13125, 1467, 13149, 1539, 4617],
    ![4375, 13125, 1467, 13149, 1539, 4617]]

private def bellMergerURows : Fin 5 → Fin 6 → ℕ :=
  ![![258319692, 20920706412, 3189132, 20920706406, 3188646, 258280326],
    ![258319692, 20920706412, 3189132, 20920706406, 3188646, 258280326],
    ![258319692, 20920706412, 3189132, 20920706406, 3188646, 258280326],
    ![258319692, 20920706412, 3189132, 20920706406, 3188646, 258280326],
    ![258319692, 20920706412, 3189132, 20920706406, 3188646, 258280326]]

private def bellMergerColumns : Fin 5 → Fin 6 → Fin 9 :=
  ![![0, 1, 2, 3, 4, 5],
    ![0, 1, 2, 3, 4, 5],
    ![0, 1, 2, 3, 4, 5],
    ![0, 1, 2, 3, 4, 5],
    ![0, 1, 2, 3, 4, 5]]

private def bellMergerM (i : Fin 5) : Matrix (Fin 36) (Fin 9) (ZMod 3) := rankEntry (bellMergerMRows i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem bellMerger_factor : ∀ i : Fin 5,
    bellMergerM i = (bellMergerM i).submatrix id (bellMergerColumns i) * rankEntry (bellMergerQRows i) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem bellMerger_leftInverse : ∀ i : Fin 5,
    rankEntry (n := 36) (bellMergerURows i) * (bellMergerM i).submatrix id (bellMergerColumns i) = 1 := by
  intro i
  fin_cases i <;> ext u v <;> fin_cases u <;> fin_cases v <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem bellMerger_bridge (i : Fin 5) :
    bellMergerM i = (lineConstraint (p := 3) (n := 3) 3 0 (mergerAllocation i.succ) bellDirection).submatrix
      (lineRowIndex lineIndex3) lineIndex3 := by
  fin_cases i <;> ext u v <;> fin_cases u <;> fin_cases v <;> decide +kernel

private theorem bellMerger_rank (i : Fin 5) :
    (lineConstraint (p := 3) (n := 3) 3 0 (mergerAllocation i.succ) bellDirection).rank = 6 := by
  have h := rank_from_columns (bellMergerM i) (bellMergerColumns i)
    (rankEntry (bellMergerQRows i)) (rankEntry (bellMergerURows i)) (bellMerger_factor i) (bellMerger_leftInverse i)
  rw [bellMerger_bridge, Matrix.rank_submatrix] at h
  exact h

private def ghzMergerMRows : Fin 6 → Fin 36 → ℕ :=
  ![![0, 0, 33, 7, 0, 0, 99, 21, 0, 0, 245, 11, 0, 0, 891, 189, 0, 0, 2673, 567, 0, 0, 6615, 297, 0, 0, 4375, 5103, 0, 0, 13125, 15309, 0, 0, 1467, 8019],
    ![0, 33, 0, 7, 0, 99, 0, 21, 0, 245, 0, 11, 0, 891, 0, 189, 0, 2673, 0, 567, 0, 6615, 0, 297, 0, 4375, 0, 5103, 0, 13125, 0, 15309, 0, 1467, 0, 8019],
    ![0, 33, 7, 0, 0, 99, 21, 0, 0, 245, 11, 0, 0, 891, 189, 0, 0, 2673, 567, 0, 0, 6615, 297, 0, 0, 4375, 5103, 0, 0, 13125, 15309, 0, 0, 1467, 8019, 0],
    ![0, 33, 33, 7, 0, 99, 99, 21, 0, 245, 245, 11, 0, 891, 891, 189, 0, 2673, 2673, 567, 0, 6615, 6615, 297, 0, 4375, 4375, 5103, 0, 13125, 13125, 15309, 0, 1467, 1467, 8019],
    ![0, 33, 7, 33, 0, 99, 21, 99, 0, 245, 11, 245, 0, 891, 189, 891, 0, 2673, 567, 2673, 0, 6615, 297, 6615, 0, 4375, 5103, 4375, 0, 13125, 15309, 13125, 0, 1467, 8019, 1467],
    ![0, 33, 7, 7, 0, 99, 21, 21, 0, 245, 11, 11, 0, 891, 189, 189, 0, 2673, 567, 567, 0, 6615, 297, 297, 0, 4375, 5103, 5103, 0, 13125, 15309, 15309, 0, 1467, 8019, 8019]]

private def ghzMergerQRows : Fin 6 → Fin 8 → ℕ :=
  ![![13123, 13125, 13131, 13149, 13203, 13365, 13851, 15309],
    ![13123, 13125, 13131, 13149, 13203, 13365, 13851, 15309],
    ![13123, 13125, 13131, 13149, 13203, 13365, 13851, 15309],
    ![13123, 13125, 13131, 13149, 13203, 13365, 13851, 15309],
    ![13123, 13125, 13131, 13149, 13203, 13365, 13851, 15309],
    ![13123, 13125, 13131, 13149, 13203, 13365, 13851, 15309]]

private def ghzMergerURows : Fin 6 → Fin 8 → ℕ :=
  ![![62762119263, 62762119236, 62762123610, 62762119218, 62762124339, 62762178312, 62766907308, 63149598801],
    ![20920706439, 20920706412, 20920710786, 20920706406, 20920711029, 20920726122, 20922305352, 21049866285],
    ![20920706421, 20920706412, 20920707870, 20920706406, 20920708113, 20920726104, 20922302436, 21049866267],
    ![20920706439, 20920706412, 20920710786, 20920706406, 20920711029, 20920726122, 20922305352, 21049866285],
    ![20920706421, 20920706412, 20920707870, 20920706406, 20920708113, 20920726104, 20922302436, 21049866267],
    ![20920706421, 20920706412, 20920707870, 20920706406, 20920708113, 20920726104, 20922302436, 21049866267]]

private def ghzMergerColumns : Fin 6 → Fin 8 → Fin 9 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7],
    ![0, 1, 2, 3, 4, 5, 6, 7],
    ![0, 1, 2, 3, 4, 5, 6, 7],
    ![0, 1, 2, 3, 4, 5, 6, 7],
    ![0, 1, 2, 3, 4, 5, 6, 7],
    ![0, 1, 2, 3, 4, 5, 6, 7]]

private def ghzMergerM (i : Fin 6) : Matrix (Fin 36) (Fin 9) (ZMod 3) := rankEntry (ghzMergerMRows i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem ghzMerger_factor : ∀ i : Fin 6,
    ghzMergerM i = (ghzMergerM i).submatrix id (ghzMergerColumns i) * rankEntry (ghzMergerQRows i) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem ghzMerger_leftInverse : ∀ i : Fin 6,
    rankEntry (n := 36) (ghzMergerURows i) * (ghzMergerM i).submatrix id (ghzMergerColumns i) = 1 := by
  intro i
  fin_cases i <;> ext u v <;> fin_cases u <;> fin_cases v <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem ghzMerger_bridge (i : Fin 6) :
    ghzMergerM i = (lineConstraint (p := 3) (n := 3) 3 0 (mergerAllocation i) ghzDirection).submatrix
      (lineRowIndex lineIndex3) lineIndex3 := by
  fin_cases i <;> ext u v <;> fin_cases u <;> fin_cases v <;> decide +kernel

private theorem ghzMerger_rank (i : Fin 6) :
    (lineConstraint (p := 3) (n := 3) 3 0 (mergerAllocation i) ghzDirection).rank = 8 := by
  have h := rank_from_columns (ghzMergerM i) (ghzMergerColumns i)
    (rankEntry (ghzMergerQRows i)) (rankEntry (ghzMergerURows i)) (ghzMerger_factor i) (ghzMerger_leftInverse i)
  rw [ghzMerger_bridge, Matrix.rank_submatrix] at h
  exact h

private def bellCutMRows : Fin 4 → Fin 12 → ℕ :=
  ![![0, 7, 0, 0, 0, 21, 0, 0, 0, 11, 0, 0],
    ![0, 7, 0, 0, 0, 21, 0, 0, 0, 11, 0, 0],
    ![0, 7, 0, 0, 0, 21, 0, 0, 0, 11, 0, 0],
    ![0, 7, 0, 0, 0, 21, 0, 0, 0, 11, 0, 0]]

private def bellCutQRows : Fin 4 → Fin 2 → ℕ :=
  ![![19, 21],
    ![19, 21],
    ![19, 21],
    ![19, 21]]

private def bellCutURows : Fin 4 → Fin 2 → ℕ :=
  ![![246, 243],
    ![246, 243],
    ![246, 243],
    ![246, 243]]

private def bellCutColumns : Fin 4 → Fin 2 → Fin 3 :=
  ![![0, 1],
    ![0, 1],
    ![0, 1],
    ![0, 1]]

private def bellCutM (i : Fin 4) : Matrix (Fin 12) (Fin 3) (ZMod 3) := rankEntry (bellCutMRows i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem bellCut_factor : ∀ i : Fin 4,
    bellCutM i = (bellCutM i).submatrix id (bellCutColumns i) * rankEntry (bellCutQRows i) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem bellCut_leftInverse : ∀ i : Fin 4,
    rankEntry (n := 12) (bellCutURows i) * (bellCutM i).submatrix id (bellCutColumns i) = 1 := by
  intro i
  fin_cases i <;> ext u v <;> fin_cases u <;> fin_cases v <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem bellCut_bridge (i : Fin 4) :
    bellCutM i = (lineConstraint (p := 3) (n := 3) 2 0 (cutAllocation ((![0, 1, 5, 6] : Fin 4 → Cut4) i)) bellDirection).submatrix
      (lineRowIndex lineIndex2) lineIndex2 := by
  fin_cases i <;> ext u v <;> fin_cases u <;> fin_cases v <;> decide +kernel

private theorem bellCut_rank (i : Fin 4) :
    (lineConstraint (p := 3) (n := 3) 2 0 (cutAllocation ((![0, 1, 5, 6] : Fin 4 → Cut4) i)) bellDirection).rank = 2 := by
  have h := rank_from_columns (bellCutM i) (bellCutColumns i)
    (rankEntry (bellCutQRows i)) (rankEntry (bellCutURows i)) (bellCut_factor i) (bellCut_leftInverse i)
  rw [bellCut_bridge, Matrix.rank_submatrix] at h
  exact h

private def ghzCutMRows : Fin 7 → Fin 12 → ℕ :=
  ![![0, 7, 7, 7, 0, 21, 21, 21, 0, 11, 11, 11],
    ![0, 7, 0, 0, 0, 21, 0, 0, 0, 11, 0, 0],
    ![0, 0, 7, 0, 0, 0, 21, 0, 0, 0, 11, 0],
    ![0, 0, 0, 7, 0, 0, 0, 21, 0, 0, 0, 11],
    ![0, 0, 7, 7, 0, 0, 21, 21, 0, 0, 11, 11],
    ![0, 7, 0, 7, 0, 21, 0, 21, 0, 11, 0, 11],
    ![0, 7, 7, 0, 0, 21, 21, 0, 0, 11, 11, 0]]

private def ghzCutQRows : Fin 7 → Fin 2 → ℕ :=
  ![![19, 21],
    ![19, 21],
    ![19, 21],
    ![19, 21],
    ![19, 21],
    ![19, 21],
    ![19, 21]]

private def ghzCutURows : Fin 7 → Fin 2 → ℕ :=
  ![![246, 243],
    ![246, 243],
    ![738, 729],
    ![2214, 2187],
    ![738, 729],
    ![246, 243],
    ![246, 243]]

private def ghzCutColumns : Fin 7 → Fin 2 → Fin 3 :=
  ![![0, 1],
    ![0, 1],
    ![0, 1],
    ![0, 1],
    ![0, 1],
    ![0, 1],
    ![0, 1]]

private def ghzCutM (i : Fin 7) : Matrix (Fin 12) (Fin 3) (ZMod 3) := rankEntry (ghzCutMRows i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem ghzCut_factor : ∀ i : Fin 7,
    ghzCutM i = (ghzCutM i).submatrix id (ghzCutColumns i) * rankEntry (ghzCutQRows i) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem ghzCut_leftInverse : ∀ i : Fin 7,
    rankEntry (n := 12) (ghzCutURows i) * (ghzCutM i).submatrix id (ghzCutColumns i) = 1 := by
  intro i
  fin_cases i <;> ext u v <;> fin_cases u <;> fin_cases v <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem ghzCut_bridge (i : Fin 7) :
    ghzCutM i = (lineConstraint (p := 3) (n := 3) 2 0 (cutAllocation i) ghzDirection).submatrix
      (lineRowIndex lineIndex2) lineIndex2 := by
  fin_cases i <;> ext u v <;> fin_cases u <;> fin_cases v <;> decide +kernel

private theorem ghzCut_rank (i : Fin 7) :
    (lineConstraint (p := 3) (n := 3) 2 0 (cutAllocation i) ghzDirection).rank = 2 := by
  have h := rank_from_columns (ghzCutM i) (ghzCutColumns i)
    (rankEntry (ghzCutQRows i)) (rankEntry (ghzCutURows i)) (ghzCut_factor i) (ghzCut_leftInverse i)
  rw [ghzCut_bridge, Matrix.rank_submatrix] at h
  exact h

/-- The line ranks belong to the actual full allocation, six mergers and seven cuts. -/
theorem lineRanks :
    (lineConstraint (p := 3) (n := 3) 4 0 id bellDirection).rank = 18 ∧
    (∀ i : Fin 6, (lineConstraint (p := 3) (n := 3) 3 0 (mergerAllocation i) bellDirection).rank =
      if i = 0 then 0 else 6) ∧
    (∀ i : Cut4, (lineConstraint (p := 3) (n := 3) 2 0 (cutAllocation i) bellDirection).rank =
      (![2, 2, 0, 0, 0, 2, 2] : Cut4 → ℕ) i) ∧
    (lineConstraint (p := 3) (n := 3) 4 0 id ghzDirection).rank = 26 ∧
    (∀ i : Fin 6, (lineConstraint (p := 3) (n := 3) 3 0 (mergerAllocation i) ghzDirection).rank = 8) ∧
    (∀ i : Cut4, (lineConstraint (p := 3) (n := 3) 2 0 (cutAllocation i) ghzDirection).rank = 2) := by
  refine ⟨bellFull_rank 0, ?_, ?_, ghzFull_rank 0, ghzMerger_rank, ghzCut_rank⟩
  · intro i
    fin_cases i
    · have h : lineConstraint (p := 3) (n := 3) 3 0 (mergerAllocation 0) bellDirection = 0 := by
        ext ⟨r, j⟩ s
        fin_cases j <;> simp [lineConstraint, mergerAllocation, bellDirection]
      simp [h]
    · simpa using bellMerger_rank 0
    · simpa using bellMerger_rank 1
    · simpa using bellMerger_rank 2
    · simpa using bellMerger_rank 3
    · simpa using bellMerger_rank 4
  · intro i
    fin_cases i
    · simpa using bellCut_rank 0
    · simpa using bellCut_rank 1
    · have h : lineConstraint (p := 3) (n := 3) 2 0 (cutAllocation 2) bellDirection = 0 := by
        ext ⟨r, j⟩ t
        fin_cases j <;> simp [lineConstraint, cutAllocation, bellDirection]
      simp [h]
    · have h : lineConstraint (p := 3) (n := 3) 2 0 (cutAllocation 3) bellDirection = 0 := by
        ext ⟨r, j⟩ t
        fin_cases j <;> simp [lineConstraint, cutAllocation, bellDirection]
      simp [h]
    · have h : lineConstraint (p := 3) (n := 3) 2 0 (cutAllocation 4) bellDirection = 0 := by
        ext ⟨r, j⟩ t
        fin_cases j <;> simp [lineConstraint, cutAllocation, bellDirection]
      simp [h]
    · simpa using bellCut_rank 2
    · simpa using bellCut_rank 3

end D5.S3.Quantum.Entanglement.QutritLabelledCutObstruction
