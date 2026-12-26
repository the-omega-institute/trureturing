/- GID: D5/S3/Combinatorics/Polycubes/ThresholdSevenCommonAxes
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/ThresholdSevenCommonAxes
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Data.Finset.Card]
   utility: none
   digest: Threshold exchanges exclude a tied pair when the covering anchors share two axes. -/

import D5.S3.Combinatorics.Polycubes.ThresholdComplementRows

/-! Exchanges at the odd-radius boundary when the covering anchors share two axes. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.ThresholdSevenCommonAxes

open Finset
open IntervalThresholdObstruction IntervalRowFiber ThresholdPairCarriers ThresholdComplementRows
private abbrev weight {k : ℕ} (w : Fin k → ℕ) (S : Finset (Fin k)) := ∑ i ∈ S, w i
private theorem against_inside {k : ℕ} {B S T : Finset (Fin k)} {i : Fin k}
    (inB : i ∈ B) (inT : i ∈ T) (outS : i ∉ S) : ¬ towardComplement B S T :=
  fun h => outS (mem_inter.mp (h.1 (mem_inter.mpr ⟨inT, inB⟩))).1

private theorem against_outside {k : ℕ} {B S T : Finset (Fin k)} {i : Fin k}
    (outB : i ∉ B) (inS : i ∈ S) (outT : i ∉ T) : ¬ towardComplement B S T :=
  fun h => outT (mem_sdiff.mp (h.2 (mem_sdiff.mpr ⟨inS, outB⟩))).1

private theorem replacement_minimum_contains_core {k r : ℕ} {w : Fin k → ℕ} {q : ℕ}
    {K A S W : Finset (Fin k)}
    (minimum : ∀ T U, minimalWinner w q T → minimalWinner w q U →
      k + r * K.card ≤ carrierCost r T U)
    (aMin : minimalWinner w q A) (wMin : minimalWinner w q W) (inside : W ⊆ S)
    {x : Fin k} (outside : x ∉ S ∪ A)
    (overlap : ∀ z ∈ K, (S.erase z ∩ A).card ≤ K.card) : K ⊆ W := by
  intro z zK
  by_contra absent
  have retain : W ⊆ S.erase z := fun i hi => mem_erase.mpr
    ⟨fun eq => absent (eq ▸ hi), inside hi⟩
  have xOutside : x ∉ W ∪ A := fun hx =>
    outside (union_subset_union inside Subset.rfl hx)
  have proper : W ∪ A ⊂ univ :=
    Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, fun e => xOutside (e.symm ▸ mem_univ x)⟩
  have size := card_lt_card proper
  rw [card_univ,Fintype.card_fin] at size
  have near := (card_le_card (inter_subset_inter retain Subset.rfl)).trans (overlap z zK)
  have fee := Nat.mul_le_mul_left r near
  have lower := minimum W A wMin aMin
  unfold carrierCost at lower
  omega

private theorem core_small_companion {k n r : ℕ} {w : Fin k → ℕ} {q : ℕ}
    (rows : Fin (n + 1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    {B D C K : Finset (Fin k)} {t a : Fin k}
    (core : B ∩ D = K) (cover : B ∪ D = univ)
    (tB : t ∈ B) (tD : t ∉ D) (aB : a ∉ B)
    (mB : minimalWinner w q B) (mD : minimalWinner w q D)
    (mA : minimalWinner w q (insert t (insert a K))) (mC : minimalWinner w q C)
    (meet : insert t (insert a K) ∩ C = insert t K)
    (large : K.card + 2 < C.card) (cB : C ≠ B)
    (lower : ∀ U V, minimalWinner w q U → minimalWinner w q V →
      k + r * K.card ≤ carrierCost r U V) : False := by
  classical
  let A := insert t (insert a K)
  have kB : K ⊆ B := core ▸ inter_subset_left
  have kD : K ⊆ D := core ▸ inter_subset_right
  have tK : t ∉ K := fun h => tD (kD h)
  have aK : a ∉ K := fun h => aB (kB h)
  have ta : t ≠ a := fun e => aB (e ▸ tB)
  have aA : a ∈ A := mem_insert_of_mem (mem_insert_self _ _)
  have tA : t ∈ A := mem_insert_self _ _
  have tC : t ∈ C := (mem_inter.mp (meet.symm ▸ mem_insert_self t K)).2
  have kC : K ⊆ C := fun i hi => (mem_inter.mp (meet.symm ▸ mem_insert_of_mem hi)).2
  have cD : C ≠ D := fun e => tD (e ▸ tC)
  have bD : B ≠ D := fun e => tD (e ▸ tB)
  have sizeA : A.card = K.card + 2 := by
    simp [A,card_insert_of_notMem,ta,tK,aK,Nat.add_assoc]
  have cA : C ≠ A := fun e => by rw [e,sizeA] at large; omega
  have incomparable {W : Finset (Fin k)} (kW : K ⊆ W)
      (mW : minimalWinner w q W) (wB : W ≠ B) (wD : W ≠ D) (wA : W ≠ A) :
      (¬ towardComplement B W A) ∧ (¬ towardComplement B A W) := by
    constructor
    · rintro ⟨left,right⟩
      have tW := (mem_inter.mp (left (mem_inter.mpr ⟨tA,tB⟩))).1
      by_cases aW : a ∈ W
      · exact wA (minimal_same_of_subset mW (insert_subset_iff.mpr ⟨tW,insert_subset_iff.mpr ⟨aW,kW⟩⟩)
          mA.1).symm
      · apply wB (minimal_same_of_subset mB ?_ mW.1)
        intro i hi
        by_contra iB
        have iA := (mem_sdiff.mp (right (mem_sdiff.mpr ⟨hi,iB⟩))).1
        rcases mem_insert.mp iA with rfl | h
        · exact iB tB
        rcases mem_insert.mp h with rfl | hK
        · exact aW hi
        · exact iB (kB hK)
    · rintro ⟨left,right⟩
      have aW := (mem_sdiff.mp (right (mem_sdiff.mpr ⟨aA,aB⟩))).1
      by_cases tW : t ∈ W
      · exact wA (minimal_same_of_subset mW (insert_subset_iff.mpr ⟨tW,insert_subset_iff.mpr ⟨aW,kW⟩⟩)
          mA.1).symm
      · apply wD (minimal_same_of_subset mD ?_ mW.1)
        intro i hi
        by_cases iB : i ∈ B
        · have iA := (mem_inter.mp (left (mem_inter.mpr ⟨hi,iB⟩))).1
          rcases mem_insert.mp iA with rfl | h
          · exact (tW hi).elim
          rcases mem_insert.mp h with rfl | hK
          · exact (aB iB).elim
          · exact kD hK
        · exact (mem_union.mp (cover.symm ▸ mem_univ i)).resolve_left iB
  obtain ⟨d,dC,dB⟩ : ∃ d ∈ C, d ∉ B := by
    by_contra! sub
    exact cB (minimal_same_of_subset mB sub mC.1)
  have dD : d ∈ D := (mem_union.mp (cover.symm ▸ mem_univ d)).resolve_left dB
  have dA : d ∉ A := by
    intro h
    have i : d ∈ insert t K := meet ▸ mem_inter.mpr ⟨h,dC⟩
    exact dB (insert_subset_iff.mpr ⟨tB,kB⟩ i)
  let R := (B \ K).erase t
  let S := D.erase d
  let T := S ∪ R
  have tRest : t ∈ B \ K := mem_sdiff.mpr ⟨tB,tK⟩
  have sep : Disjoint S R := disjoint_left.mpr fun i iS iR =>
    (mem_sdiff.mp (mem_of_mem_erase iR)).2
      (core ▸ mem_inter.mpr ⟨(mem_sdiff.mp (mem_of_mem_erase iR)).1,mem_of_mem_erase iS⟩)
  have splitB : weight w R + w t + weight w K = weight w B := by
    rw [sum_erase_add _ _ tRest,sum_sdiff kB]
  have splitD : weight w S + w d = weight w D := sum_erase_add _ _ dD
  by_cases le : weight w R < w d
  · have sub : insert t (insert d K) ⊆ C :=
      insert_subset_iff.mpr ⟨tC,insert_subset_iff.mpr ⟨dC,kC⟩⟩
    have win : winning w q (insert t (insert d K)) := by
      have bWin : q ≤ weight w B := mB.1
      have dt : d ≠ t := fun e => dB (e ▸ tB)
      have dK : d ∉ K := fun h => dB (kB h)
      change q ≤ ∑ i ∈ insert t (insert d K), w i
      rw [sum_insert (by simp [dt.symm,tK]),sum_insert dK]
      change q ≤ w t + (w d + weight w K)
      omega
    have equal := minimal_same_of_subset mC sub win
    rw [← equal] at large
    have u := card_insert_le t (insert d K)
    have v := card_insert_le d K
    omega
  · have win : winning w q T := by
      have dWin : q ≤ weight w D := mD.1
      change q ≤ ∑ i ∈ S ∪ R, w i
      rw [sum_union sep]
      change q ≤ weight w S + weight w R
      omega
    obtain ⟨W,sub,mW⟩ := minimal_inside win
    have nott : t ∉ T := by
      rintro ht
      exact (mem_union.mp ht).elim (fun h => tD (mem_of_mem_erase h))
        (fun h => (mem_erase.mp h).1 rfl)
    have notd : d ∉ T := by
      rintro hd
      exact (mem_union.mp hd).elim (fun h => (mem_erase.mp h).1 rfl)
        (fun h => dB (mem_sdiff.mp (mem_of_mem_erase h)).1)
    have kW : K ⊆ W := by
      apply replacement_minimum_contains_core lower mA mW sub (x := d)
      · exact fun h => (mem_union.mp h).elim notd dA
      · intro z zK
        have inside : T.erase z ∩ A ⊆ insert a (K.erase z) := by
          intro i h
          obtain ⟨iT,iA⟩ := mem_inter.mp h
          rcases mem_insert.mp iA with rfl | rest
          · exact (nott (mem_of_mem_erase iT)).elim
          rcases mem_insert.mp rest with rfl | iK
          · exact mem_insert_self _ _
          · exact mem_insert_of_mem (mem_erase.mpr ⟨(mem_erase.mp iT).1,iK⟩)
        have c := card_le_card inside
        change (T.erase z ∩ A).card ≤ K.card
        have v := card_insert_le a (K.erase z)
        rw [card_erase_of_mem zK] at v
        have nonempty := card_pos.mpr (show K.Nonempty from ⟨z,zK⟩)
        omega
    have wB : W ≠ B := fun e => nott (sub (e.symm ▸ tB))
    have wD : W ≠ D := fun e => notd (sub (e.symm ▸ dD))
    have wA : W ≠ A := fun e => nott (sub (e.symm ▸ tA))
    have noWA := incomparable kW mW wB wD wA
    have noCA := incomparable kC mC cB cD cA
    have noWC : ¬ towardComplement B W C := fun h =>
      nott (sub (mem_inter.mp (h.1 (mem_inter.mpr ⟨tC,tB⟩))).1)
    have noCW : ¬ towardComplement B C W := fun h =>
      notd (sub (mem_sdiff.mp (h.2 (mem_sdiff.mpr ⟨dC,dB⟩))).1)
    apply covering_anchors_avoid_three_incomparable rows complete bound mB mD cover bD ![A,C,W]
    · intro i
      fin_cases i <;> first | exact mA | exact mC | exact mW
    · rw [core]
      intro i
      fin_cases i <;> first | exact kC | exact kW | exact fun _ hi => mem_insert_of_mem (mem_insert_of_mem hi)
    · intro i j ne
      fin_cases i <;> fin_cases j <;>
        first | exact (ne rfl).elim | exact noCA.1 | exact noCA.2 |
          exact noWA.1 | exact noWA.2 | exact noWC | exact noCW

private theorem smaller_witness_at_a_common_core {k n r : ℕ} {w : Fin k → ℕ} {q : ℕ}
    (rows : Fin (n + 1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    {A B C D K : Finset (Fin k)} {t : Fin k}
    (core : B ∩ D = K) (cover : B ∪ D = univ)
    (tK : t ∉ K) (meet : A ∩ C = insert t K) (aSize : A.card = K.card + 2) (cSize : C.card = K.card + 4)
    (bOdd : B.card % 2 ≠ A.card % 2) (dOdd : D.card % 2 ≠ A.card % 2)
    (mA : minimalWinner w q A) (mB : minimalWinner w q B)
    (mC : minimalWinner w q C) (mD : minimalWinner w q D)
    (lower : ∀ U V, minimalWinner w q U → minimalWinner w q V →
      k + r * K.card ≤ carrierCost r U V) : False := by
  classical
  have shared : insert t K ⊆ A := meet ▸ inter_subset_left
  have sharedSize : (insert t K).card = K.card + 1 := card_insert_of_notMem tK
  have one : (A \ insert t K).card = 1 := by
    have h := card_sdiff_add_card_eq_card shared
    omega
  obtain ⟨a,ha⟩ := card_eq_one.mp one
  have aOutside : a ∉ insert t K := (mem_sdiff.mp (ha.symm ▸ mem_singleton_self a)).2
  have ae : A = insert t (insert a K) := by
    have h := sdiff_union_of_subset shared
    rw [ha,singleton_union,insert_comm] at h
    exact h.symm
  have side {B D : Finset (Fin k)} (core : B ∩ D = K) (cover : B ∪ D = univ)
      (tB : t ∈ B) (bOdd : B.card % 2 ≠ A.card % 2)
      (mB : minimalWinner w q B) (mD : minimalWinner w q D) : False := by
    have tD : t ∉ D := fun h => tK (core ▸ mem_inter.mpr ⟨tB,h⟩)
    have kB : K ⊆ B := core ▸ inter_subset_left
    have aB : a ∉ B := by
      intro h
      have sub : A ⊆ B := by
        rw [ae]
        exact insert_subset_iff.mpr ⟨tB,insert_subset_iff.mpr ⟨h,kB⟩⟩
      exact bOdd (congrArg (fun S : Finset (Fin k) => S.card % 2) (minimal_same_of_subset mB sub mA.1).symm)
    have cB : C ≠ B := by
      intro e
      apply bOdd
      rw [← e,cSize,aSize]
      omega
    exact core_small_companion rows complete bound core cover tB tD aB mB mD
      (ae ▸ mA) mC (ae ▸ meet) (by omega) cB lower
  by_cases tB : t ∈ B
  · exact side core cover tB bOdd mB mD
  · have tD := (mem_union.mp (cover.symm ▸ mem_univ t)).resolve_left tB
    exact side (by rwa [inter_comm]) (by rwa [union_comm]) tD dOdd mD mB

private theorem no_small_winner_at_core_width {k r coreSize : ℕ}
    {w : Fin k → ℕ} {q : ℕ} (width : k = r + coreSize + 5) (radius : 1 ≤ r)
    (minimum : ∀ S T, minimalWinner w q S → minimalWinner w q T →
      k + r * coreSize ≤ carrierCost r S T)
    {A S : Finset (Fin k)} (aMin : minimalWinner w q A)
    (sizeA : A.card = coreSize + 3) (sizeS : S.card ≤ coreSize + 2) :
    ¬ winning w q S := by
  intro win
  obtain ⟨V, subset, vMin⟩ := minimal_inside win
  have sizeV := (card_le_card subset).trans sizeS
  have meet : (V ∩ A).card ≤ coreSize + 1 := by
    by_contra! large
    have eq : V ∩ A = V := eq_of_subset_of_card_le inter_subset_left (by omega)
    have sub : V ⊆ A := eq ▸ inter_subset_right
    have ne : V ≠ A := by
      intro same
      rw [same,sizeA] at sizeV
      omega
    exact aMin.2 V (Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩) vMin.1
  have cardinal := card_union_add_card_inter V A
  have fee := Nat.mul_le_mul_left (r - 1) meet
  rw [Nat.mul_add, Nat.mul_one] at fee
  have balance : r * (V ∩ A).card = (r - 1) * (V ∩ A).card + (V ∩ A).card := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
  have split : r * coreSize = (r - 1) * coreSize + coreSize := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
  have lower := minimum V A vMin aMin
  unfold carrierCost at lower
  rw [balance, split] at lower
  omega

private theorem equal_side_exchange_excluded {k n r : ℕ} {w : Fin k → ℕ} {q : ℕ}
    (rows : Fin (n + 1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    {B D K L : Finset (Fin k)} {a b c d : Fin k}
    (core : B ∩ D = K) (cover : B ∪ D = univ) (bD : B ≠ D)
    (width : k = r + K.card + 5) (radius : 1 ≤ r)
    (minimum : ∀ U V, minimalWinner w q U → minimalWinner w q V →
      k + r * K.card ≤ carrierCost r U V)
    (mB : minimalWinner w q B) (mD : minimalWinner w q D)
    (kL : K ⊆ L) (sizeL : L.card = K.card + 1)
    (aL : a ∉ L) (bL : b ∉ L) (cL : c ∉ L) (dL : d ∉ L)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (same : b ∈ B ↔ d ∈ B) (sameOther : a ∈ B ↔ c ∈ B)
    (mA : minimalWinner w q (insert a (insert b L)))
    (mC : minimalWinner w q (insert c (insert d L))) : False := by
  classical
  have size_for {x y : Fin k} (xL : x ∉ L) (yL : y ∉ L) (xy : x ≠ y) :
      (insert x (insert y L)).card = K.card + 3 := by
    rw [card_insert_of_notMem (by simp [xL,xy]),card_insert_of_notMem yL,sizeL]
  have noSmall {T : Finset (Fin k)} (small : T.card ≤ K.card + 2) : ¬ winning w q T :=
    no_small_winner_at_core_width width radius minimum mA (size_for aL bL ab) small
  have weights {x y : Fin k} (xL : x ∉ L) (yL : y ∉ L) (xy : x ≠ y) :
      weight w (insert x (insert y L)) = w x + w y + weight w L := by
    unfold weight
    rw [sum_insert (by simp [xL,xy]),sum_insert yL]
    omega
  have against {S T : Finset (Fin k)} (size : S.card = T.card)
      (inside : (S ∩ B).card = (T ∩ B).card) (different : S ≠ T) :
      ¬ towardComplement B S T := by
    intro compare
    have s := card_sdiff_add_card_inter S B
    have t := card_sdiff_add_card_inter T B
    have outside : (S \ B).card = (T \ B).card := by omega
    have i : T ∩ B = S ∩ B := eq_of_subset_of_card_le compare.1 inside.le
    have o : S \ B = T \ B := eq_of_subset_of_card_le compare.2 outside.ge
    apply different
    ext j
    by_cases jB : j ∈ B
    · simpa [jB] using (Finset.ext_iff.mp i j).symm
    · simpa [jB] using (Finset.ext_iff.mp o j)
  have sides {x y : Fin k} (xL : x ∉ L) (yL : y ∉ L) (xy : x ≠ y) :
      ((insert x (insert y L)) ∩ B).card =
        (L ∩ B).card + (if x ∈ B then 1 else 0) + (if y ∈ B then 1 else 0) := by
    have xY : x ∉ insert y L := by simp [xL,xy]
    by_cases xB : x ∈ B <;> by_cases yB : y ∈ B
    · have xI : x ∉ insert y L ∩ B := fun h => xY (mem_inter.mp h).1
      have yI : y ∉ L ∩ B := fun h => yL (mem_inter.mp h).1
      rw [insert_inter_of_mem xB,card_insert_of_notMem xI,
        insert_inter_of_mem yB,card_insert_of_notMem yI]
      simp [xB,yB]
    · have xI : x ∉ insert y L ∩ B := fun h => xY (mem_inter.mp h).1
      rw [insert_inter_of_mem xB,card_insert_of_notMem xI,insert_inter_of_notMem yB]
      simp [xB,yB]
    · have yI : y ∉ L ∩ B := fun h => yL (mem_inter.mp h).1
      rw [insert_inter_of_notMem xB, insert_inter_of_mem yB,card_insert_of_notMem yI]
      simp [xB,yB]
    · simp [insert_inter_of_notMem xB,insert_inter_of_notMem yB,xB,yB]
  let A := insert a (insert b L)
  let C := insert c (insert d L)
  have sizeA := size_for aL bL ab
  have sizeC := size_for cL dL cd
  have splitAC : (A ∩ B).card = (C ∩ B).card := by
    dsimp [A,C]
    simp only [sides aL bL ab,sides cL dL cd,same,sameOther]
  have aNeC : A ≠ C := by
    intro e
    have h : a ∈ C := e ▸ mem_insert_self a _
    simp [C,ac,ad,aL] at h
  have close (W : Finset (Fin k)) (kw : K ⊆ W) (sizeW : W.card = K.card + 3)
      (win : winning w q W) (sw : (A ∩ B).card = (W ∩ B).card)
      (aNeW : A ≠ W) (cNeW : C ≠ W) : False := by
    have mW : minimalWinner w q W :=
      ⟨win, fun T proper => noSmall (by have s := card_lt_card proper; omega)⟩
    have nAC := against (sizeA.trans sizeC.symm) splitAC aNeC
    have nCA := against (sizeC.trans sizeA.symm) splitAC.symm aNeC.symm
    have nAW := against (sizeA.trans sizeW.symm) sw aNeW
    have nWA := against (sizeW.trans sizeA.symm) sw.symm aNeW.symm
    have nCW := against (sizeC.trans sizeW.symm) (splitAC.symm.trans sw) cNeW
    have nWC := against (sizeW.trans sizeC.symm) (sw.symm.trans splitAC) cNeW.symm
    apply covering_anchors_avoid_three_incomparable rows complete bound mB mD cover bD ![A,C,W]
    · intro i
      fin_cases i <;> first | exact mA | exact mC | exact mW
    · rw [core]
      intro i
      fin_cases i <;> first | exact kw | exact fun _ hi => mem_insert_of_mem (mem_insert_of_mem (kL hi))
    · intro i j ne
      fin_cases i <;> fin_cases j <;>
        first | exact (ne rfl).elim | exact nAC | exact nCA | exact nAW |
          exact nWA | exact nCW | exact nWC
  have winA : q ≤ weight w A := mA.1
  have winC : q ≤ weight w C := mC.1
  dsimp only [A] at winA
  dsimp only [C] at winC
  rw [weights aL bL ab] at winA
  rw [weights cL dL cd] at winC
  by_cases cross : q ≤ w a + w d + weight w L
  · apply close (insert a (insert d L)) (fun _ hi => mem_insert_of_mem (mem_insert_of_mem (kL hi)))
      (size_for aL dL ad)
    · change q ≤ weight w (insert a (insert d L))
      rwa [weights aL dL ad]
    · dsimp [A]
      simp only [sides aL bL ab,sides aL dL ad,same]
    · intro e
      have h : b ∈ insert a (insert d L) := e ▸ mem_insert_of_mem (mem_insert_self b L)
      simp [ab.symm,bd,bL] at h
    · intro e
      have h : c ∈ insert a (insert d L) := e ▸ mem_insert_self c _
      simp [ac.symm,cd,cL] at h
  · apply close (insert c (insert b L)) (fun _ hi => mem_insert_of_mem (mem_insert_of_mem (kL hi)))
      (size_for cL bL bc.symm)
    · change q ≤ weight w (insert c (insert b L))
      rw [weights cL bL bc.symm]
      omega
    · dsimp [A]
      simp only [sides aL bL ab,sides cL bL bc.symm,sameOther]
    · intro e
      have h : a ∈ insert c (insert b L) := e ▸ mem_insert_self a _
      simp [ac,ab,aL] at h
    · intro e
      have h : d ∈ insert c (insert b L) := e ▸ mem_insert_of_mem (mem_insert_self d L)
      simp [cd.symm,bd.symm,dL] at h

private theorem mixed_side_exchange_excluded {k n r : ℕ} {w : Fin k → ℕ} {q : ℕ}
    (rows : Fin (n + 1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    {B D K : Finset (Fin k)} {t x a b c d : Fin k}
    (core : B ∩ D = K) (cover : B ∪ D = univ)
    (width : k = r + K.card + 5) (radius : 1 ≤ r)
    (minimum : ∀ U V, minimalWinner w q U → minimalWinner w q V →
      k + r * K.card ≤ carrierCost r U V)
    (mB : minimalWinner w q B) (mD : minimalWinner w q D)
    (tB : t ∈ B) (xB : x ∈ B) (tK : t ∉ K) (xK : x ∉ K)
    (dD : d ∈ D) (aB : a ∉ B) (bB : b ∉ B) (cB : c ∉ B) (dB : d ∉ B)
    (tx : t ≠ x) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (mA : minimalWinner w q (insert a (insert b (insert t K))))
    (mC : minimalWinner w q (insert c (insert x (insert t K)))) : False := by
  classical
  have kB : K ⊆ B := core ▸ inter_subset_left
  have tD : t ∉ D := fun h => tK (core ▸ mem_inter.mpr ⟨tB,h⟩)
  have xD : x ∉ D := fun h => xK (core ▸ mem_inter.mpr ⟨xB,h⟩)
  have bD : B ≠ D := fun e => tD (e ▸ tB)
  have aK : a ∉ K := fun h => aB (kB h)
  have bK : b ∉ K := fun h => bB (kB h)
  have cK : c ∉ K := fun h => cB (kB h)
  have dK : d ∉ K := fun h => dB (kB h)
  have at' : a ≠ t := fun e => aB (e.symm ▸ tB)
  have bt' : b ≠ t := fun e => bB (e.symm ▸ tB)
  have ct' : c ≠ t := fun e => cB (e.symm ▸ tB)
  have dt' : d ≠ t := fun e => dB (e.symm ▸ tB)
  have ax : a ≠ x := fun e => aB (e.symm ▸ xB)
  have cx : c ≠ x := fun e => cB (e.symm ▸ xB)
  have dx : d ≠ x := fun e => dB (e.symm ▸ xB)
  let A := insert a (insert b (insert t K))
  let C := insert c (insert x (insert t K))
  have sizeA : A.card = K.card + 3 := by
    dsimp only [A]
    rw [card_insert_of_notMem (by simp [ab,at',aK]),card_insert_of_notMem (by simp [bt',bK]),
      card_insert_of_notMem tK]
  have noSmall {T : Finset (Fin k)} (small : T.card ≤ K.card + 2) : ¬ winning w q T :=
    no_small_winner_at_core_width width radius minimum mA sizeA small
  have nAC : ¬ towardComplement B A C :=
    against_outside (i := a) aB (by simp [A]) (by simp [C,ac,ax,at',aK])
  have nCA : ¬ towardComplement B C A :=
    against_outside (i := c) cB (by simp [C]) (by simp [A,ac.symm,bc.symm,ct',cK])
  have three (W : Finset (Fin k)) (mW : minimalWinner w q W) (kW : K ⊆ W)
      (aw : ¬ towardComplement B A W) (wa : ¬ towardComplement B W A)
      (cw : ¬ towardComplement B C W) (wc : ¬ towardComplement B W C) : False := by
    apply covering_anchors_avoid_three_incomparable rows complete bound mB mD cover bD ![A,C,W]
    · intro i
      fin_cases i <;> first | exact mA | exact mC | exact mW
    · rw [core]
      intro i
      fin_cases i <;> first | exact kW |
        exact fun _ hi => mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hi))
    · intro i j ne
      fin_cases i <;> fin_cases j <;>
        first | exact (ne rfl).elim | exact nAC | exact nCA | exact aw | exact wa | exact cw | exact wc
  by_cases cross : q ≤ w d + w x + w t + weight w K
  · let W := insert d (insert x (insert t K))
    have xt : x ∉ insert t K := by simp [tx.symm,xK]
    have dt : d ∉ insert x (insert t K) := by simp [dx,dt',dK]
    have sizeW : W.card = K.card + 3 := by
      dsimp only [W]
      rw [card_insert_of_notMem dt,card_insert_of_notMem xt,card_insert_of_notMem tK]
    have win : winning w q W := by
      change q ≤ ∑ i ∈ insert d (insert x (insert t K)), w i
      rw [sum_insert dt,sum_insert xt,sum_insert tK]
      change q ≤ w d + (w x + (w t + weight w K))
      omega
    have mW : minimalWinner w q W :=
      ⟨win, fun T proper => noSmall (by have h := card_lt_card proper; omega)⟩
    exact three W mW (fun _ hi => mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hi)))
      (against_outside (i := a) aB (by simp [A]) (by simp [W,da.symm,ax,at',aK]))
      (against_outside (i := d) dB (by simp [W]) (by simp [A,da,db,dt',dK]))
      (against_outside (i := c) cB (by simp [C]) (by simp [W,dc.symm,cx,ct',cK]))
      (against_outside (i := d) dB (by simp [W]) (by simp [C,dc,dx,dt',dK]))
  · let R := ((B \ K).erase t).erase x
    let S := D.erase d
    let T := S ∪ R
    have xr : x ∈ (B \ K).erase t := by simp [mem_erase,tx.symm,xB,xK]
    have tr : t ∈ B \ K := by simp [tB,tK]
    have sep : Disjoint S R := by
      apply disjoint_left.mpr
      intro i iS iR
      have iBk := mem_sdiff.mp (mem_of_mem_erase (mem_of_mem_erase iR))
      exact iBk.2 (core ▸ mem_inter.mpr ⟨iBk.1,mem_of_mem_erase iS⟩)
    have splitB : weight w R + w x + w t + weight w K = weight w B := by
      unfold R weight
      rw [sum_erase_add _ _ xr,sum_erase_add _ _ tr,sum_sdiff kB]
    have splitD : weight w S + w d = weight w D := sum_erase_add _ _ dD
    have win : winning w q T := by
      have bWin : q ≤ weight w B := mB.1
      have dWin : q ≤ weight w D := mD.1
      change q ≤ ∑ i ∈ S ∪ R, w i
      rw [sum_union sep]
      change q ≤ weight w S + weight w R
      omega
    obtain ⟨W,sub,mW⟩ := minimal_inside win
    have noT : t ∉ T := by simp [T,R,S,tD]
    have noX : x ∉ T := by simp [T,R,S,xD]
    have noD : d ∉ T := by simp [T,R,S,dB]
    have dC : d ∉ C := by simp [C,dc,dx,dt',dK]
    have kW : K ⊆ W := by
      apply replacement_minimum_contains_core minimum mC mW sub (x := d)
      · exact fun h => (mem_union.mp h).elim noD dC
      · intro z zK
        change (T.erase z ∩ C).card ≤ K.card
        have inside : T.erase z ∩ C ⊆ insert c (K.erase z) := by
          intro i h
          obtain ⟨iT,iC⟩ := mem_inter.mp h
          rcases mem_insert.mp iC with rfl | rest
          · exact mem_insert_self _ _
          rcases mem_insert.mp rest with rfl | rest
          · exact (noX (mem_of_mem_erase iT)).elim
          rcases mem_insert.mp rest with rfl | iK
          · exact (noT (mem_of_mem_erase iT)).elim
          · exact mem_insert_of_mem (mem_erase.mpr ⟨(mem_erase.mp iT).1,iK⟩)
        have u := card_le_card inside
        have v := card_insert_le c (K.erase z)
        rw [card_erase_of_mem zK] at v
        have positive := card_pos.mpr (show K.Nonempty from ⟨z,zK⟩)
        omega
    obtain ⟨u,uW,uR⟩ : ∃ u ∈ W, u ∈ R := by
      by_contra! none
      have inS : W ⊆ S := fun j hj => (mem_union.mp (sub hj)).resolve_right (none j hj)
      exact mD.2 W (inS.trans_ssubset (erase_ssubset dD)) mW.1
    have all : u ≠ x ∧ u ≠ t ∧ u ∈ B ∧ u ∉ K := by
      simpa [R,mem_erase,mem_sdiff,and_assoc] using uR
    obtain ⟨ux,ut,uB,uK⟩ := all
    have ua : u ≠ a := fun e => aB (e ▸ uB)
    have ub : u ≠ b := fun e => bB (e ▸ uB)
    have uc : u ≠ c := fun e => cB (e ▸ uB)
    exact three W mW kW
      (against_inside (i := u) uB uW (by simp [A,ua,ub,ut,uK]))
      (against_inside (i := t) tB (by simp [A]) (fun h => noT (sub h)))
      (against_inside (i := u) uB uW (by simp [C,uc,ux,ut,uK]))
      (against_inside (i := t) tB (by simp [C]) (fun h => noT (sub h)))

private theorem equal_witness_sizes_at_a_common_core {k n r : ℕ} {w : Fin k → ℕ} {q : ℕ}
    (rows : Fin (n + 1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    {A B C D K : Finset (Fin k)} {t : Fin k}
    (core : B ∩ D = K) (cover : B ∪ D = univ)
    (width : k = r + K.card + 5) (radius : 1 ≤ r)
    (tK : t ∉ K) (meet : A ∩ C = insert t K) (aSize : A.card = K.card + 3) (cSize : C.card = K.card + 3)
    (bEven : B.card % 2 ≠ A.card % 2) (dEven : D.card % 2 ≠ A.card % 2)
    (mA : minimalWinner w q A) (mB : minimalWinner w q B)
    (mC : minimalWinner w q C) (mD : minimalWinner w q D)
    (lower : ∀ U V, minimalWinner w q U → minimalWinner w q V →
      k + r * K.card ≤ carrierCost r U V) : False := by
  classical
  let L := insert t K
  have sizeL : L.card = K.card + 1 := card_insert_of_notMem tK
  have lA : L ⊆ A := by dsimp [L]; rw [← meet]; exact inter_subset_left
  have lC : L ⊆ C := by dsimp [L]; rw [← meet]; exact inter_subset_right
  have kL : K ⊆ L := subset_insert _ _
  have width' : k = r + K.card + 5 := by omega
  have noSmall {T : Finset (Fin k)} (small : T.card ≤ K.card + 2) : ¬ winning w q T :=
    no_small_winner_at_core_width width' radius lower mA (by omega) (by omega)
  have side {B D : Finset (Fin k)} (core : B ∩ D = K) (cover : B ∪ D = univ) (tB : t ∈ B)
      (bEven : B.card % 2 ≠ A.card % 2) (dEven : D.card % 2 ≠ A.card % 2)
      (mB : minimalWinner w q B) (mD : minimalWinner w q D) : False := by
    have kB : K ⊆ B := core ▸ inter_subset_left
    have kD : K ⊆ D := core ▸ inter_subset_right
    have lB : L ⊆ B := insert_subset_iff.mpr ⟨tB,kB⟩
    have tD : t ∉ D := fun h => tK (core ▸ mem_inter.mpr ⟨tB,h⟩)
    have different : B ≠ D := fun e => tD (e ▸ tB)
    have largeD : K.card + 3 < D.card := by
      by_contra! small
      apply noSmall ?_ mD.1
      by_contra! large
      have equal : D.card = A.card := by omega
      exact dEven (congrArg (fun z : ℕ => z % 2) equal)
    have decompose {S : Finset (Fin k)} (lS : L ⊆ S) (sSize : S.card = K.card + 3)
        (mS : minimalWinner w q S) :
        ∃ a b, a ≠ b ∧ a ∉ L ∧ b ∉ L ∧ b ∉ B ∧ S = insert a (insert b L) := by
      have two : (S \ L).card = 2 := by
        have h := card_sdiff_add_card_eq_card lS
        omega
      obtain ⟨a,b,ab,gap⟩ := card_eq_two.mp two
      have ar : a ∈ S \ L := by rw [gap]; simp
      have br : b ∈ S \ L := by rw [gap]; simp
      have aL := (mem_sdiff.mp ar).2
      have bL := (mem_sdiff.mp br).2
      have eq : S = insert a (insert b L) := by
        have h := sdiff_union_of_subset lS
        rw [gap, insert_union, singleton_union] at h
        exact h.symm
      by_cases bB : b ∈ B
      · have aB : a ∉ B := by
          intro h
          have sub : S ⊆ B := by
            rw [eq]
            exact insert_subset_iff.mpr ⟨h,insert_subset_iff.mpr ⟨bB,lB⟩⟩
          have e := minimal_same_of_subset mB sub mS.1
          exact bEven (by rw [← e,sSize,aSize])
        exact ⟨b,a,ab.symm,bL,aL,aB,eq.trans (insert_comm a b L)⟩
      · exact ⟨a,b,ab,aL,bL,bB,eq⟩
    obtain ⟨a,b,ab,aL',bL',bB,aEq⟩ := decompose lA aSize mA
    obtain ⟨c,d,cd,cL',dL',dB,cEq⟩ := decompose lC cSize mC
    have apart {i j : Fin k} (iA : i ∈ A) (jC : j ∈ C) (iL : i ∉ L) :
        i ≠ j := fun e => iL (show i ∈ insert t K from meet ▸ mem_inter.mpr ⟨iA,e.symm ▸ jC⟩)
    have aA : a ∈ A := aEq.symm ▸ mem_insert_self _ _
    have bA : b ∈ A := aEq.symm ▸ mem_insert_of_mem (mem_insert_self _ _)
    have cC : c ∈ C := cEq.symm ▸ mem_insert_self _ _
    have dC : d ∈ C := cEq.symm ▸ mem_insert_of_mem (mem_insert_self _ _)
    have ac := apart aA cC aL'
    have ad := apart aA dC aL'
    have bc := apart bA cC bL'
    have bd := apart bA dC bL'
    have ma := aEq ▸ mA
    have mc := cEq ▸ mC
    by_cases sameSides : a ∈ B ↔ c ∈ B
    · exact equal_side_exchange_excluded rows complete bound core cover different width' radius lower
        mB mD kL sizeL aL' bL' cL' dL' ab ac ad bc bd cd
        ⟨fun h => (bB h).elim, fun h => (dB h).elim⟩ sameSides ma mc
    have mixed {a b x c : Fin k}
        (aB : a ∉ B) (bB : b ∉ B) (cB : c ∉ B) (xB : x ∈ B)
        (xL : x ∉ L) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
        (ma : minimalWinner w q (insert a (insert b L)))
        (mc : minimalWinner w q (insert c (insert x L))) : False := by
      obtain ⟨d,dD,dout⟩ : ∃ d ∈ D, d ∉ insert a (insert b (insert c K)) := by
        by_contra! h
        have le := card_le_card h
        have aBound := card_insert_le a (insert b (insert c K))
        have bBound := card_insert_le b (insert c K)
        have cBound := card_insert_le c K
        omega
      have dB : d ∉ B := fun h => dout
        (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (core ▸ mem_inter.mpr ⟨h,dD⟩))))
      have xK : x ∉ K := fun h => xL (kL h)
      have tx : t ≠ x := fun e => xL (e ▸ mem_insert_self t K)
      exact mixed_side_exchange_excluded rows complete bound core cover width' radius lower mB mD
        tB xB tK xK dD aB bB cB dB tx ab ac bc
        (fun e => dout (e.symm ▸ mem_insert_self a _))
        (fun e => dout (e.symm ▸ mem_insert_of_mem (mem_insert_self b _)))
        (fun e => dout (e.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_self c _))))
        ma ((insert_comm x c L) ▸ mc)
    by_cases aB : a ∈ B
    · have cB : c ∉ B := fun h => sameSides ⟨fun _ => h,fun _ => aB⟩
      exact mixed cB dB bB aB aL' cd bc.symm bd.symm mc ((insert_comm a b L) ▸ ma)
    · have cB : c ∈ B := by by_contra h; exact sameSides ⟨fun u => (aB u).elim,fun u => (h u).elim⟩
      exact mixed aB bB dB cB cL' ab ad bd ma ((insert_comm c d L) ▸ mc)
  by_cases tB : t ∈ B
  · exact side core cover tB bEven dEven mB mD
  · have tD := (mem_union.mp (cover.symm ▸ mem_univ t)).resolve_left tB
    exact side (by rwa [inter_comm]) (by rwa [union_comm]) tD dEven bEven mD mB

/-- Four private axes force an exchange contradiction for a covering pair with a common core. -/
theorem four_private_axes_with_common_core_obstruction {k n r : ℕ} {w : Fin k → ℕ} {q : ℕ}
    (rows : Fin (n + 1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    {A B C D K : Finset (Fin k)} {t : Fin k}
    (core : B ∩ D = K) (cover : B ∪ D = univ)
    (width : k = r + K.card + 5) (radius : 1 ≤ r) (tK : t ∉ K)
    (meet : A ∩ C = insert t K) (sizeSum : A.card + C.card = 2 * K.card + 6)
    (acPar : A.card % 2 = C.card % 2)
    (bOpp : B.card % 2 ≠ A.card % 2) (dOpp : D.card % 2 ≠ A.card % 2)
    (mA : minimalWinner w q A) (mB : minimalWinner w q B)
    (mC : minimalWinner w q C) (mD : minimalWinner w q D)
    (lower : ∀ U V, minimalWinner w q U → minimalWinner w q V →
      k + r * K.card ≤ carrierCost r U V) : False := by
  classical
  have iSize : (A ∩ C).card = K.card + 1 := by rw [meet,card_insert_of_notMem tK]
  have strict {S T : Finset (Fin k)} (mS : minimalWinner w q S) (mT : minimalWinner w q T)
      (ne : S ≠ T) : S ∩ T ⊂ S :=
    Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left,fun h =>
      ne (minimal_same_of_subset mT (h ▸ inter_subset_right) mS.1)⟩
  have ne : A ≠ C := fun h => by
    rw [h, inter_self] at iSize
    rw [h] at sizeSum
    omega
  have aLarge := card_lt_card (strict mA mC ne)
  have cLarge := card_lt_card (strict mC mA ne.symm)
  rw [inter_comm C A] at cLarge
  by_cases aFour : A.card = K.card + 2
  · exact smaller_witness_at_a_common_core rows complete bound core cover tK meet
      aFour (by omega) (by omega) (by omega) mA mB mC mD lower
  by_cases cFour : C.card = K.card + 2
  · exact smaller_witness_at_a_common_core rows complete bound core cover tK
      (by rwa [inter_comm]) cFour (by omega) (by omega) (by omega) mC mB mA mD lower
  exact equal_witness_sizes_at_a_common_core rows complete bound core cover width radius
    tK meet (by omega) (by omega) (by omega) (by omega) mA mB mC mD lower

/-- A minimal row with one private axis obstructs a larger companion with five private axes. -/
theorem three_seven_single_core_exclusion {k n r : ℕ} {w : Fin k → ℕ} {q : ℕ}
    (rows : Fin (n + 1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    {A B C D K : Finset (Fin k)} {t : Fin k}
    (core : B ∩ D = K) (cover : B ∪ D = univ)
    (tK : t ∉ K) (meet : A ∩ C = insert t K) (aSize : A.card = K.card + 2) (cSize : C.card = K.card + 6)
    (bOdd : B.card % 2 ≠ A.card % 2) (dOdd : D.card % 2 ≠ A.card % 2)
    (mA : minimalWinner w q A) (mB : minimalWinner w q B)
    (mC : minimalWinner w q C) (mD : minimalWinner w q D)
    (lower : ∀ U V, minimalWinner w q U → minimalWinner w q V →
      k + r * K.card ≤ carrierCost r U V) : False := by
  classical
  have shared : insert t K ⊆ A := meet ▸ inter_subset_left
  have sharedSize : (insert t K).card = K.card + 1 := card_insert_of_notMem tK
  have one : (A \ insert t K).card = 1 := by
    have h := card_sdiff_add_card_eq_card shared
    omega
  obtain ⟨a,ha⟩ := card_eq_one.mp one
  have aOutside : a ∉ insert t K := (mem_sdiff.mp (ha.symm ▸ mem_singleton_self a)).2
  have ae : A = insert t (insert a K) := by
    have h := sdiff_union_of_subset shared
    rw [ha,singleton_union,insert_comm] at h
    exact h.symm
  have side {B D : Finset (Fin k)} (core : B ∩ D = K) (cover : B ∪ D = univ)
      (tB : t ∈ B) (bOdd : B.card % 2 ≠ A.card % 2)
      (mB : minimalWinner w q B) (mD : minimalWinner w q D) : False := by
    have tD : t ∉ D := fun h => tK (core ▸ mem_inter.mpr ⟨tB,h⟩)
    have kB : K ⊆ B := core ▸ inter_subset_left
    have aB : a ∉ B := by
      intro h
      have sub : A ⊆ B := by
        rw [ae]
        exact insert_subset_iff.mpr ⟨tB,insert_subset_iff.mpr ⟨h,kB⟩⟩
      exact bOdd (congrArg (fun S : Finset (Fin k) => S.card % 2) (minimal_same_of_subset mB sub mA.1).symm)
    have cB : C ≠ B := by
      intro e
      apply bOdd
      rw [← e,cSize,aSize]
      omega
    exact core_small_companion rows complete bound core cover tB tD aB mB mD
      (ae ▸ mA) mC (ae ▸ meet) (by omega) cB lower
  by_cases tB : t ∈ B
  · exact side core cover tB bOdd mB mD
  · have tD := (mem_union.mp (cover.symm ▸ mem_univ t)).resolve_left tB
    exact side (by rwa [inter_comm]) (by rwa [union_comm]) tD dOdd mD mB

/-- Two shared covering-anchor axes exclude a smaller tied pair of the opposite parity. -/
theorem two_common_axes_obstruction {k n r : ℕ} {w : Fin k → ℕ} {q : ℕ}
    (rows : Fin (n + 1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    {A B C D K : Finset (Fin k)} {t : Fin k}
    (core : B ∩ D = K) (cover : B ∪ D = univ) (coreSize : K.card = 2)
    (width : k = r + 7) (radius : 1 ≤ r) (tK : t ∉ K)
    (meet : A ∩ C = insert t K) (sizeSum : A.card + C.card = 10)
    (acPar : A.card % 2 = C.card % 2)
    (bOpp : B.card % 2 ≠ A.card % 2) (dOpp : D.card % 2 ≠ A.card % 2)
    (mA : minimalWinner w q A) (mB : minimalWinner w q B)
    (mC : minimalWinner w q C) (mD : minimalWinner w q D)
    (lower : ∀ U V, minimalWinner w q U → minimalWinner w q V →
      k + r * K.card ≤ carrierCost r U V) : False := by
  exact four_private_axes_with_common_core_obstruction rows complete bound core cover (by omega) radius
    tK meet (by omega) acPar bOpp dOpp mA mB mC mD lower

end D5.S3.Combinatorics.Polycubes.ThresholdSevenCommonAxes
