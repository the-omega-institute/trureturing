/- GID: D5/S3/Combinatorics/Polycubes/ThresholdTwoGainPrivateRows
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/ThresholdTwoGainPrivateRows
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Data.Finset.Card]
   utility: none
   digest: Threshold pair exchanges exclude covering two-gain optima with larger private parts. -/

import D5.S3.Combinatorics.Polycubes.ThresholdCoveringExchanges

open Finset
open D5.S3.Combinatorics.Polycubes
open IntervalThresholdObstruction ThresholdPairCarriers IntervalRowFiber ThresholdComplementRows

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.ThresholdTwoGainPrivateRows

open ThresholdCoveringExchanges

private theorem same_side_at_least_two_private_axes_excluded {k n r privateBound : ℕ}
    {w : Fin k → ℕ} {q : ℕ}
    (rows : Fin (n + 1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    {A B C D K L : Finset (Fin k)} {t : Fin k}
    (mA : minimalWinner w q A) (mB : minimalWinner w q B)
    (mC : minimalWinner w q C) (mD : minimalWinner w q D)
    (core : B ∩ D = K) (cover : B ∪ D = univ)
    (meet : A ∩ C = L) (common : K ⊆ L) (sharedOnB : L ⊆ B)
    (tL : t ∈ L) (tK : t ∉ K)
    (aPrivate : 2 ≤ (A \ C).card) (cPrivate : 2 ≤ (C \ A).card)
    (aUpper : (A \ C).card ≤ privateBound) (cUpper : (C \ A).card ≤ privateBound)
    (aParity : A.card % 2 ≠ B.card % 2) (cParity : C.card % 2 ≠ B.card % 2)
    (dLarge : K.card + privateBound + 1 < D.card) (positive : 1 ≤ r)
    (achievable : carrierCost r A C = k+r*K.card)
    (minimum : ∀ U V, minimalWinner w q U → minimalWinner w q V →
      k+r*K.card ≤ carrierCost r U V) : False := by
  classical
  have tB := sharedOnB tL
  have tD : t ∉ D := fun h => tK (core ▸ mem_inter.mpr ⟨tB, h⟩)
  have bd : B ≠ D := fun e => tD (e ▸ tB)
  have oneSide : A ∩ C ⊆ B := meet ▸ sharedOnB
  have core' : B ∩ D ⊆ A ∩ C := by rw [core, meet]; exact common
  have outside {P Q : Finset (Fin k)} (side : P ∩ Q ⊆ B) (parity : P.card % 2 ≠ B.card % 2)
      (mP : minimalWinner w q P) : ((P \ Q) \ B).Nonempty := by
    by_contra! empty
    have sub : P ⊆ B := by
      intro i hi
      by_contra iB
      have iQ : i ∉ Q := fun iQ => iB (side (mem_inter.mpr ⟨hi,iQ⟩))
      exact notMem_empty i (empty ▸ mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hi,iQ⟩,iB⟩)
    have eq := minimal_same_of_subset mB sub mP.1
    exact parity (congrArg (fun S : Finset (Fin k) => S.card % 2) eq)
  have pure {P Q : Finset (Fin k)} (mP : minimalWinner w q P) (mQ : minimalWinner w q Q)
      (meet : P ∩ Q = L) (pPr : 2 ≤ (P \ Q).card) (pUpper : (P \ Q).card ≤ privateBound) (cost : carrierCost r P Q = k+r*K.card)
      (pure : ¬ ((P \ Q) ∩ B).Nonempty) (qOut : ((Q \ P) \ B).Nonempty) : False := by
    have oneSide : P ∩ Q ⊆ B := meet ▸ sharedOnB
    have core' : B ∩ D ⊆ P ∩ Q := by rw [core, meet]; exact common
    have face : P ∩ B = L := by
      apply Subset.antisymm
      · intro i hi
        obtain ⟨iP,iB⟩ := mem_inter.mp hi
        have iQ : i ∈ Q := by
          by_contra no
          exact pure ⟨i,mem_inter.mpr ⟨mem_sdiff.mpr ⟨iP,no⟩,iB⟩⟩
        exact meet ▸ mem_inter.mpr ⟨iP,iQ⟩
      · intro i hi
        have members := mem_inter.mp (meet.symm ▸ hi)
        exact mem_inter.mpr ⟨members.1,oneSide (mem_inter.mpr members)⟩
    have pOutside : (P \ Q) \ B = P \ Q := by
      apply Subset.antisymm sdiff_subset
      intro i hi
      exact mem_sdiff.mpr ⟨hi,fun iB => pure ⟨i,mem_inter.mpr ⟨hi,iB⟩⟩⟩
    have qOutside : (Q \ P) \ B = Q \ B := by
      ext i
      constructor
      · intro h
        exact mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp h).1).1,(mem_sdiff.mp h).2⟩
      · intro h
        obtain ⟨iQ,iB⟩ := mem_sdiff.mp h
        exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨iQ,fun iP => iB (oneSide (mem_inter.mpr ⟨iP,iQ⟩))⟩,iB⟩
    by_cases qMany : 1 < (Q \ B).card
    · obtain ⟨a,b,ha,hb,ab⟩ := one_lt_card_iff.mp (show 1 < ((P \ Q) \ B).card by rw [pOutside]; omega)
      obtain ⟨c,d,hc,hd,cd⟩ := one_lt_card_iff.mp (show 1 < ((Q \ P) \ B).card by rwa [qOutside])
      obtain ⟨apriv,aB⟩ := mem_sdiff.mp ha
      obtain ⟨bpriv,bB⟩ := mem_sdiff.mp hb
      obtain ⟨cpriv,cB⟩ := mem_sdiff.mp hc
      obtain ⟨dpriv,dB⟩ := mem_sdiff.mp hd
      obtain ⟨aP,aQ⟩ := mem_sdiff.mp apriv
      obtain ⟨bP,bQ⟩ := mem_sdiff.mp bpriv
      obtain ⟨cQ,cP⟩ := mem_sdiff.mp cpriv
      obtain ⟨dQ,dP⟩ := mem_sdiff.mp dpriv
      exact two_private_axes_on_same_side_excluded rows complete bound mP mB mQ mD core' cover bd
        aP aQ bP bQ cQ cP dQ dP ab cd (iff_of_false aB bB) (iff_of_false aB cB) (iff_of_false aB dB)
        positive cost minimum
    · rw [qOutside] at qOut
      have one : (Q \ B).card = 1 := by have pos := card_pos.mpr qOut; omega
      obtain ⟨z,hz⟩ := card_eq_one.mp one
      have pEq : P \ B = P \ Q := by
        ext i
        constructor
        · intro h
          obtain ⟨iP,iB⟩ := mem_sdiff.mp h
          exact mem_sdiff.mpr ⟨iP,fun iQ => iB (oneSide (mem_inter.mpr ⟨iP,iQ⟩))⟩
        · intro h
          obtain ⟨iP,iQ⟩ := mem_sdiff.mp h
          exact mem_sdiff.mpr ⟨iP,fun iB => pure ⟨i,mem_inter.mpr ⟨h,iB⟩⟩⟩
      have missing : ∃ d ∈ D, d ∉ B ∧ d ∉ P ∧ d ∉ Q := by
        by_contra! all
        have sub : D ⊆ K ∪ ((P \ B) ∪ (Q \ B)) := by
          intro i iD
          by_cases iB : i ∈ B
          · exact mem_union_left _ (core ▸ mem_inter.mpr ⟨iB, iD⟩)
          · apply mem_union_right
            by_cases iP : i ∈ P
            · exact mem_union_left _ (mem_sdiff.mpr ⟨iP, iB⟩)
            · exact mem_union_right _ (mem_sdiff.mpr ⟨all i iD iB iP, iB⟩)
        have lo := card_le_card sub
        have up := card_union_le (P \ B) (Q \ B)
        have outer := card_union_le K ((P \ B) ∪ (Q \ B))
        rw [pEq] at lo up outer
        rw [one] at up
        omega
      obtain ⟨d, dD, _, dP, dQ⟩ := missing
      exact single_outside_axis_exchange_with_shared_core_excluded (r := r) rows complete bound
        mP mB mQ mD core cover tL tK meet face common hz dD dP dQ
        (fun _ => minimum)
  have ao := outside oneSide aParity mA
  have co := outside (Q := A) (by simpa only [inter_comm C A] using oneSide) cParity mC
  by_cases ai : ((A \ C) ∩ B).Nonempty
  · by_cases ci : ((C \ A) ∩ B).Nonempty
    · exact crossing_pairs_excluded_on_shared_anchor rows complete bound mA mB mC mD core' cover bd
        positive oneSide ai ao ci co achievable minimum
    · exact pure mC mA (by rwa [inter_comm C A]) cPrivate cUpper
        (by simpa only [carrierCost,inter_comm C A,union_comm C A] using achievable) ci ao
  · exact pure mA mC meet aPrivate aUpper achievable ai co

private theorem split_two_gains_with_small_anchor {k n r rowBound : ℕ}
    {w : Fin k → ℕ} {q : ℕ}
    (rows : Fin (n+1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    {A B C D K : Finset (Fin k)} {t x : Fin k}
    (mA : minimalWinner w q A) (mB : minimalWinner w q B)
    (mC : minimalWinner w q C) (mD : minimalWinner w q D)
    (core : B ∩ D = K) (cover : B ∪ D = univ) (meet : A ∩ C = insert t (insert x K))
    (tB : t ∈ B) (tD : t ∉ D) (xD : x ∈ D) (xB : x ∉ B)
    (aSize : A.card ≤ rowBound) (cSize : C.card ≤ rowBound) (radius : 1 ≤ r)
    (short : B.card + rowBound + r ≤ k + K.card)
    (minimum : ∀ U V, minimalWinner w q U → minimalWinner w q V → k + r * K.card ≤ carrierCost r U V) :
    False := by
  classical
  have bd : B ≠ D := fun e => tD (e ▸ tB)
  have tx : t ≠ x := fun e => xB (e ▸ tB)
  have tK : t ∉ K := fun h => tD (mem_inter.mp (core.symm ▸ h)).2
  have xK : x ∉ K := fun h => xB (mem_inter.mp (core.symm ▸ h)).1
  obtain ⟨tA,tC⟩ := mem_inter.mp (meet.symm ▸ mem_insert_self t (insert x K))
  obtain ⟨xA,xC⟩ := mem_inter.mp (meet.symm ▸ mem_insert_of_mem (mem_insert_self x K))
  have coreSub : K ⊆ A ∩ C := fun i hi => meet.symm ▸ mem_insert_of_mem (mem_insert_of_mem hi)
  have tooCheap {U P : Finset (Fin k)} (uSize : U.card ≤ B.card)
      (pSize : P.card ≤ rowBound) (inter : (U ∩ P).card ≤ K.card + 1)
      (mU : minimalWinner w q U) (mP : minimalWinner w q P) : False := by
    have count := card_union_add_card_inter U P
    have low := minimum U P mU mP
    unfold carrierCost at low
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    have times := Nat.mul_le_mul_left r' inter
    rw [Nat.mul_add, Nat.mul_one] at times
    simp only [Nat.add_mul, Nat.one_mul] at low
    omega
  have privatePart {P : Finset (Fin k)} (sizeP : P.card ≤ rowBound)
      (mP : minimalWinner w q P) : ∃ i ∈ P, i ∈ B ∧ i ≠ t ∧ i ∉ K := by
    by_contra! absent
    have sub : B ∩ P ⊆ insert t K := by
      intro i h
      obtain ⟨ib, ip⟩ := mem_inter.mp h
      by_cases it : i = t
      · exact mem_insert.mpr (Or.inl it)
      · exact mem_insert_of_mem (absent i ip ib it)
    have hi := card_le_card sub
    rw [card_insert_of_notMem tK] at hi
    exact tooCheap le_rfl sizeP hi mB mP
  obtain ⟨a,aA,aB,at',ag⟩ := privatePart aSize mA
  obtain ⟨c,cC,cB,ct',cg⟩ := privatePart cSize mC
  have aC : a ∉ C := fun h => (mem_insert.mp (meet ▸ mem_inter.mpr ⟨aA,h⟩)).elim at'
    (fun h => (mem_insert.mp h).elim (fun e => xB ((show a = x from e) ▸ aB)) ag)
  have cA : c ∉ A := fun h => (mem_insert.mp (meet ▸ mem_inter.mpr ⟨h,cC⟩)).elim ct'
    (fun h => (mem_insert.mp h).elim (fun e => xB ((show c = x from e) ▸ cB)) cg)
  have inside {S T : Finset (Fin k)} {i : Fin k}
      (iB : i ∈ B) (iT : i ∈ T) (iS : i ∉ S) : ¬ towardComplement B S T :=
    fun h => iS (mem_inter.mp (h.1 (mem_inter.mpr ⟨iT,iB⟩))).1
  have outside {S T : Finset (Fin k)} {i : Fin k}
      (iB : i ∉ B) (iS : i ∈ S) (iT : i ∉ T) : ¬ towardComplement B S T :=
    fun h => iT (mem_sdiff.mp (h.2 (mem_sdiff.mpr ⟨iS,iB⟩))).1
  have close {W : Finset (Fin k)} (mW : minimalWinner w q W) (hasCore : K ⊆ W)
      (aw : ¬ towardComplement B A W) (wa : ¬ towardComplement B W A)
      (cw : ¬ towardComplement B C W) (wc : ¬ towardComplement B W C) : False := by
    have ac := inside cB cC cA
    have ca := inside aB aA aC
    apply covering_anchors_avoid_three_incomparable rows complete bound mB mD cover bd ![A,C,W]
    · intro i
      fin_cases i <;> first | exact mA | exact mC | exact mW
    · rw [core]
      intro i
      fin_cases i
      · exact coreSub.trans inter_subset_left
      · exact coreSub.trans inter_subset_right
      · exact hasCore
    · intro i j ne
      fin_cases i <;> fin_cases j <;> first
      | exact (ne rfl).elim | exact ac | exact ca | exact aw | exact wa | exact cw | exact wc
  have replace {S : Finset (Fin k)} {i j : Fin k}
      (iS : i ∈ S) (jS : j ∉ S) (le : w i ≤ w j) (mS : minimalWinner w q S) :
      winning w q (insert j (S.erase i)) := by
    have parts := sum_erase_add S w iS
    have win := mS.1
    unfold winning at win ⊢
    rw [sum_insert (fun h => jS (mem_of_mem_erase h))]
    omega
  rcases le_total (w t) (w x) with le | ge
  · obtain ⟨W,sub,mW⟩ := minimal_inside (replace tB xB le mB)
    have noT : t ∉ W := fun h => by simpa [tx] using sub h
    have hasCore : K ⊆ W := by
      intro g gK
      by_contra lack
      have inc : W ∩ D ⊆ insert x K := by
        intro j hj
        obtain ⟨jW, jOther⟩ := mem_inter.mp hj
        rcases mem_insert.mp (sub jW) with rfl | old
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (core ▸ mem_inter.mpr ⟨mem_of_mem_erase old, jOther⟩)
      have properMeet : W ∩ D ⊂ insert x K :=
        Finset.ssubset_iff_subset_ne.mpr ⟨inc, fun eq =>
          lack (mem_inter.mp (eq.symm ▸ mem_insert_of_mem gK)).1⟩
      have inter := card_lt_card properMeet
      rw [card_insert_of_notMem xK] at inter
      have proper : W ∪ D ⊂ univ := Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,fun eq =>
        notMem_union.mpr ⟨noT,tD⟩ (eq.symm ▸ mem_univ t)⟩
      have su := card_lt_card proper
      rw [card_univ,Fintype.card_fin] at su
      have times := Nat.mul_le_mul_left r (show (W ∩ D).card ≤ K.card by omega)
      have low := minimum W D mW mD
      unfold carrierCost at low
      omega
    have wSize : W.card ≤ B.card := by
      have count := card_le_card sub
      rw [card_insert_of_notMem (fun h => xB (mem_of_mem_erase h)),card_erase_of_mem tB] at count
      have bPos := card_pos.mpr ⟨t, tB⟩
      omega
    have fresh {P Q : Finset (Fin k)} (mP : minimalWinner w q P) (sizeP : P.card ≤ rowBound)
        (meet' : P ∩ Q = insert t (insert x K)) : ∃ u ∈ W, u ∈ P ∧ u ∉ Q ∧ u ∈ B := by
      by_contra! h
      have inc : W ∩ P ⊆ insert x K := by
        intro i hi
        obtain ⟨iW,iP⟩ := mem_inter.mp hi
        rcases mem_insert.mp (sub iW) with rfl | fromB
        · exact mem_insert_self _ _
        have iB := mem_of_mem_erase fromB
        have iQ := Classical.not_not.mp (fun iQ => h i iW iP iQ iB)
        exact (mem_insert.mp (meet' ▸ mem_inter.mpr ⟨iP,iQ⟩)).resolve_left
          (fun it => noT ((show i = t from it) ▸ iW))
      have inter := card_le_card inc
      rw [card_insert_of_notMem xK] at inter
      exact tooCheap wSize sizeP inter mW mP
    obtain ⟨u,uW,uA,uC,uB⟩ := fresh mA aSize meet
    obtain ⟨v,vW,vC,vA,vB⟩ := fresh mC cSize (by rwa [inter_comm C A])
    exact close mW hasCore (inside vB vW vA) (inside tB tA noT)
      (inside uB uW uC) (inside tB tC noT)
  · obtain ⟨W,sub,mW⟩ := minimal_inside (replace xD tD ge mD)
    have noX : x ∉ W := fun h => by simpa [tx.symm] using sub h
    have hasCore : K ⊆ W := by
      intro g gK
      by_contra lack
      have inc : W ∩ B ⊆ insert t K := by
        intro j hj
        obtain ⟨jW,jOther⟩ := mem_inter.mp hj
        rcases mem_insert.mp (sub jW) with rfl | old
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (core ▸ mem_inter.mpr ⟨jOther, mem_of_mem_erase old⟩)
      have properMeet : W ∩ B ⊂ insert t K :=
        Finset.ssubset_iff_subset_ne.mpr ⟨inc, fun eq =>
          lack (mem_inter.mp (eq.symm ▸ mem_insert_of_mem gK)).1⟩
      have inter := card_lt_card properMeet
      rw [card_insert_of_notMem tK] at inter
      have proper : W ∪ B ⊂ univ := Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,fun eq =>
        notMem_union.mpr ⟨noX,xB⟩ (eq.symm ▸ mem_univ x)⟩
      have su := card_lt_card proper
      rw [card_univ,Fintype.card_fin] at su
      have times := Nat.mul_le_mul_left r (show (W ∩ B).card ≤ K.card by omega)
      have low := minimum W B mW mB
      unfold carrierCost at low
      omega
    have noPrivate {i : Fin k} (iB : i ∈ B) (it : i ≠ t) (iG : i ∉ K) : i ∉ W := by
      intro h
      have iD := mem_of_mem_erase ((mem_insert.mp (sub h)).resolve_left it)
      exact iG (core ▸ mem_inter.mpr ⟨iB,iD⟩)
    exact close mW hasCore (outside xB xA noX) (inside aB aA (noPrivate aB at' ag))
      (outside xB xC noX) (inside cB cC (noPrivate cB ct' cg))

private theorem one_anchor_replacement_from_short_witness {k n r : ℕ}
    {w : Fin k → ℕ} {q : ℕ}
    (rows : Fin (n + 1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    {A B C D K : Finset (Fin k)} {t x a b : Fin k}
    (mA : minimalWinner w q A) (mB : minimalWinner w q B)
    (mC : minimalWinner w q C) (mD : minimalWinner w q D)
    (core : B ∩ D = K) (cover : B ∪ D = univ)
    (meet : A ∩ C = insert t (insert x K)) (smallSide : A ∩ B ⊆ insert a (insert t K))
    (tB : t ∈ B) (tD : t ∉ D) (xD : x ∈ D) (xB : x ∉ B)
    (aB : a ∈ B) (aA : a ∈ A) (aC : a ∉ C)
    (bB : b ∉ B) (bA : b ∈ A) (bC : b ∉ C)
    (radius : 1 ≤ r) (short : B.card + A.card + r ≤ k + K.card)
    (dominance : w t ≤ w x)
    (minimum : ∀ U V, minimalWinner w q U → minimalWinner w q V →
      k + r * K.card ≤ carrierCost r U V) : False := by
  classical
  have bd : B ≠ D := fun eq => tD (eq ▸ tB)
  have tx : t ≠ x := fun eq => xB (eq ▸ tB)
  have xK : x ∉ K := fun h => xB (mem_inter.mp (core.symm ▸ h)).1
  obtain ⟨tA,tC⟩ := mem_inter.mp (meet.symm ▸ mem_insert_self t (insert x K))
  obtain ⟨xA,xC⟩ := mem_inter.mp (meet.symm ▸ mem_insert_of_mem (mem_insert_self x K))
  have coreSub : K ⊆ A ∩ C := fun i hi => meet.symm ▸ mem_insert_of_mem (mem_insert_of_mem hi)
  have replaced : winning w q (insert x (B.erase t)) := by
    have parts := sum_erase_add B w tB
    have win := mB.1
    unfold winning at win ⊢
    rw [sum_insert (fun h => xB (mem_of_mem_erase h))]
    omega
  obtain ⟨W,sub,mW⟩ := minimal_inside replaced
  have noT : t ∉ W := fun h => by simpa [tx] using sub h
  have hasCore : K ⊆ W := by
    intro g gK
    by_contra lack
    have inc : W ∩ D ⊆ insert x K := by
      intro j hj
      obtain ⟨jW, jD⟩ := mem_inter.mp hj
      rcases mem_insert.mp (sub jW) with rfl | old
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (core ▸ mem_inter.mpr ⟨mem_of_mem_erase old, jD⟩)
    have properMeet : W ∩ D ⊂ insert x K :=
      Finset.ssubset_iff_subset_ne.mpr ⟨inc, fun eq =>
        lack (mem_inter.mp (eq.symm ▸ mem_insert_of_mem gK)).1⟩
    have inter := card_lt_card properMeet
    rw [card_insert_of_notMem xK] at inter
    have proper : W ∪ D ⊂ univ := Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,fun eq =>
      notMem_union.mpr ⟨noT,tD⟩ (eq.symm ▸ mem_univ t)⟩
    have su := card_lt_card proper
    rw [card_univ,Fintype.card_fin] at su
    have times := Nat.mul_le_mul_left r (show (W ∩ D).card ≤ K.card by omega)
    have low := minimum W D mW mD
    unfold carrierCost at low
    omega
  have wSize : W.card ≤ B.card := by
    have count := card_le_card sub
    rw [card_insert_of_notMem (fun h => xB (mem_of_mem_erase h)),card_erase_of_mem tB] at count
    have bPos := card_pos.mpr ⟨t, tB⟩
    omega
  have aW : a ∈ W := by
    by_contra absent
    have inc : W ∩ A ⊆ insert x K := by
      intro i hi
      obtain ⟨iW,iA⟩ := mem_inter.mp hi
      rcases mem_insert.mp (sub iW) with rfl | fromB
      · exact mem_insert_self _ _
      have result := smallSide (mem_inter.mpr ⟨iA, mem_of_mem_erase fromB⟩)
      rcases mem_insert.mp result with rfl | it
      · exact (absent iW).elim
      rcases mem_insert.mp it with rfl | iK
      · exact (noT iW).elim
      · exact mem_insert_of_mem iK
    have inter := card_le_card inc
    rw [card_insert_of_notMem xK] at inter
    have count := card_union_add_card_inter W A
    have low := minimum W A mW mA
    unfold carrierCost at low
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    have times := Nat.mul_le_mul_left r' inter
    rw [Nat.mul_add, Nat.mul_one] at times
    simp only [Nat.add_mul, Nat.one_mul] at low
    omega
  have bW : b ∉ W := fun h =>
    (mem_insert.mp (sub h)).elim (fun eq => bC (eq ▸ xC))
      (fun old => bB (mem_of_mem_erase old))
  have inside {S T : Finset (Fin k)} {i : Fin k}
      (iB : i ∈ B) (iT : i ∈ T) (iS : i ∉ S) : ¬ towardComplement B S T :=
    fun h => iS (mem_inter.mp (h.1 (mem_inter.mpr ⟨iT,iB⟩))).1
  have outside {S T : Finset (Fin k)} {i : Fin k}
      (iB : i ∉ B) (iS : i ∈ S) (iT : i ∉ T) : ¬ towardComplement B S T :=
    fun h => iT (mem_sdiff.mp (h.2 (mem_sdiff.mpr ⟨iS,iB⟩))).1
  have ac := outside bB bA bC
  have ca := inside aB aA aC
  have aw := outside bB bA bW
  have cw := inside aB aW aC
  have wa := inside tB tA noT
  have wc := inside tB tC noT
  apply covering_anchors_avoid_three_incomparable rows complete bound mB mD cover bd ![A,C,W]
  · intro i
    fin_cases i <;> first | exact mA | exact mC | exact mW
  · rw [core]
    intro i
    fin_cases i
    · exact coreSub.trans inter_subset_left
    · exact coreSub.trans inter_subset_right
    · exact hasCore
  · intro i j ne
    fin_cases i <;> fin_cases j <;> first
    | exact (ne rfl).elim | exact ac | exact ca | exact aw | exact wa | exact cw | exact wc

private theorem anchor_intersection_bounds {k r target : ℕ} {w : Fin k → ℕ} {q : ℕ}
    {A B D : Finset (Fin k)}
    (cover : B ∪ D = univ) (core : B ∩ D ⊆ A)
    (mA : minimalWinner w q A) (mB : minimalWinner w q B) (mD : minimalWinner w q D)
    (bParity : B.card % 2 ≠ A.card % 2) (dParity : D.card % 2 ≠ A.card % 2)
    (minCost : ∀ S T, minimalWinner w q S → minimalWinner w q T → target ≤ carrierCost r S T) :
    let aB := (A ∩ B).card
    let aD := (A ∩ D).card
    aB + aD = A.card + (B ∩ D).card ∧
    B.card + D.card = k + (B ∩ D).card ∧
    aB < A.card ∧ aD < A.card ∧
    target + aB ≤ A.card + B.card + r*aB ∧
    target + aD ≤ A.card + D.card + r*aD := by
  have union : A ∩ B ∪ A ∩ D = A := by rw [← inter_union_distrib_left, cover, inter_univ]
  have meet : A ∩ B ∩ (A ∩ D) = B ∩ D := by
    ext i
    simp only [mem_inter]
    exact ⟨fun h => ⟨h.1.2,h.2.2⟩, fun h => ⟨⟨core (mem_inter.mpr h),h.1⟩,
      core (mem_inter.mpr h),h.2⟩⟩
  have aTotal := card_union_add_card_inter (A ∩ B) (A ∩ D)
  rw [union,meet] at aTotal
  have bTotal := card_union_add_card_inter B D
  rw [cover,card_univ,Fintype.card_fin] at bTotal
  have proper {T : Finset (Fin k)} (mT : minimalWinner w q T)
      (parity : T.card % 2 ≠ A.card % 2) : (A ∩ T).card < A.card := by
    apply card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left,?_⟩
    intro eq
    have sub : A ⊆ T := eq ▸ inter_subset_right
    exact parity (congrArg (fun S : Finset (Fin k) => S.card % 2)
      (minimal_same_of_subset mT sub mA.1).symm)
  have pairCost {T : Finset (Fin k)} (mT : minimalWinner w q T) :
      target + (A ∩ T).card ≤ A.card + T.card + r*(A ∩ T).card := by
    have sum := card_union_add_card_inter A T
    have cost := minCost A T mA mT
    unfold carrierCost at cost
    omega
  exact ⟨aTotal.symm,bTotal.symm,proper mB bParity,proper mD dParity,pairCost mB,pairCost mD⟩

private theorem split_gains_with_a_balanced_short_witness {k n r : ℕ}
    {w : Fin k → ℕ} {q : ℕ} (rows : Fin (n + 1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    {A B C D K : Finset (Fin k)} {t x : Fin k}
    (mA : minimalWinner w q A) (mB : minimalWinner w q B)
    (mC : minimalWinner w q C) (mD : minimalWinner w q D)
    (core : B ∩ D = K) (cover : B ∪ D = univ)
    (meet : A ∩ C = insert t (insert x K))
    (tB : t ∈ B) (tD : t ∉ D) (xD : x ∈ D) (xB : x ∉ B)
    (meetB : (A ∩ B).card = K.card + 2) (meetD : (A ∩ D).card = K.card + 2)
    (shortB : B.card + A.card + r ≤ k + K.card) (shortD : D.card + A.card + r ≤ k + K.card)
    (radius : 1 ≤ r)
    (minimum : ∀ U V, minimalWinner w q U → minimalWinner w q V → k + r*K.card ≤ carrierCost r U V) :
    False := by
  classical
  have orient {B D : Finset (Fin k)} {t x : Fin k}
      (mB : minimalWinner w q B) (mD : minimalWinner w q D)
      (core : B ∩ D = K) (cover : B ∪ D = univ)
      (meet : A ∩ C = insert t (insert x K))
      (tB : t ∈ B) (tD : t ∉ D) (xD : x ∈ D) (xB : x ∉ B)
      (meetB : (A ∩ B).card = K.card + 2) (meetD : (A ∩ D).card = K.card + 2)
      (short : B.card + A.card + r ≤ k + K.card) (dominance : w t ≤ w x) : False := by
    have tK : t ∉ K := fun h => tD (mem_inter.mp (core.symm ▸ h)).2
    have xK : x ∉ K := fun h => xB (mem_inter.mp (core.symm ▸ h)).1
    have tx : t ≠ x := fun eq => xB (eq ▸ tB)
    have choose {E : Finset (Fin k)} {u : Fin k}
        (meetE : (A ∩ E).card = K.card + 2) (uK : u ∉ K) :
        ∃ e ∈ A ∩ E, e ≠ u ∧ e ∉ K := by
      by_contra! absent
      have fits : A ∩ E ⊆ insert u K := by
        intro i hi
        by_cases eq : i = u
        · exact mem_insert.mpr (Or.inl eq)
        · exact mem_insert_of_mem (absent i hi eq)
      have sz := card_le_card fits
      rw [meetE,card_insert_of_notMem uK] at sz
      omega
    obtain ⟨a,ha,aNe,aK⟩ := choose meetB tK
    obtain ⟨b,hb,bNe,bK⟩ := choose meetD xK
    obtain ⟨aA,aB⟩ := mem_inter.mp ha
    obtain ⟨bA,bD⟩ := mem_inter.mp hb
    have bB : b ∉ B := fun h => bK (core ▸ mem_inter.mpr ⟨h,bD⟩)
    have aC : a ∉ C := fun h => (mem_insert.mp (meet ▸ mem_inter.mpr ⟨aA,h⟩)).elim aNe
      (fun h => (mem_insert.mp h).elim (fun e : a = x => xB (e ▸ aB)) aK)
    have bC : b ∉ C := fun h => (mem_insert.mp (meet ▸ mem_inter.mpr ⟨bA,h⟩)).elim
      (fun e : b = t => tD (e ▸ bD)) (fun h => (mem_insert.mp h).elim bNe bK)
    have kAB : K ⊆ A ∩ B := fun i iK =>
      mem_inter.mpr ⟨(mem_inter.mp (meet.symm ▸ mem_insert_of_mem (mem_insert_of_mem iK))).1,
        (mem_inter.mp (core.symm ▸ iK)).1⟩
    have tAB : t ∈ A ∩ B :=
      mem_inter.mpr ⟨(mem_inter.mp (meet.symm ▸ mem_insert_self t (insert x K))).1,tB⟩
    have exactly : A ∩ B ⊆ insert a (insert t K) := by
      have sub : insert a (insert t K) ⊆ A ∩ B := insert_subset_iff.mpr
        ⟨ha,insert_subset_iff.mpr ⟨tAB,kAB⟩⟩
      exact (eq_of_subset_of_card_le sub (by rw [meetB,
        card_insert_of_notMem (by simp [aNe,aK]),card_insert_of_notMem tK])).ge
    exact one_anchor_replacement_from_short_witness rows complete bound mA mB mC mD
      core cover meet exactly tB tD xD xB aB aA aC bB bA bC radius short dominance minimum
  rcases le_total (w t) (w x) with le | ge
  · exact orient mB mD core cover meet tB tD xD xB meetB meetD shortB le
  · exact orient mD mB (by rwa [inter_comm D B]) (by rwa [union_comm D B])
      (by rwa [insert_comm]) xD xB tB tD meetD meetB shortD ge

private theorem trade_with_an_outside_axis_of_the_larger_witness {k n r : ℕ}
    {w : Fin k → ℕ} {q : ℕ}
    (rows : Fin (n + 1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    {A B C D K L : Finset (Fin k)} {t a d : Fin k}
    (mA : minimalWinner w q A) (mB : minimalWinner w q B)
    (mC : minimalWinner w q C) (mD : minimalWinner w q D)
    (core : B ∩ D = K) (cover : B ∪ D = univ)
    (meet : A ∩ C = L) (shared : K ⊆ L) (lB : L ⊆ B)
    (tL : t ∈ L) (tK : t ∉ K) (aEq : A = insert a L) (aB : a ∉ B)
    (dC : d ∈ C) (dD : d ∈ D) (dB : d ∉ B) (proper : insert d L ⊂ C)
    (minimum : ∀ U V, minimalWinner w q U → minimalWinner w q V →
      k + r*K.card ≤ carrierCost r U V) : False := by
  classical
  obtain ⟨tA,tC⟩ := mem_inter.mp (meet.symm ▸ tL)
  have tB := lB tL
  have tD : t ∉ D := fun h => tK (core ▸ mem_inter.mpr ⟨tB,h⟩)
  have bd : B ≠ D := fun e => tD (e ▸ tB)
  have aA : a ∈ A := aEq.symm ▸ mem_insert_self _ _
  have aC : a ∉ C := fun h => aB (lB (meet ▸ mem_inter.mpr ⟨aA,h⟩))
  have dA : d ∉ A := fun h => dB (lB (meet ▸ mem_inter.mpr ⟨h,dC⟩))
  have dL : d ∉ L := fun h => dB (lB h)
  have no : ¬ winning w q (insert d L) := mC.2 _ proper
  let R := B \ L
  let T := D.erase d
  have disj : Disjoint T R := by
    apply disjoint_left.mpr
    intro i hi hr
    exact (mem_sdiff.mp hr).2 (shared (core ▸ mem_inter.mpr ⟨(mem_sdiff.mp hr).1,mem_of_mem_erase hi⟩))
  have sumB := sum_sdiff (f := w) lB
  have sumD := sum_erase_add D w dD
  have wB := mB.1
  have wD := mD.1
  unfold winning at wB wD no
  rw [sum_insert dL] at no
  have wins : winning w q (T ∪ R) := by
    unfold winning
    rw [sum_union disj]
    change (∑ i ∈ T,w i) + w d = _ at sumD
    change (∑ i ∈ R,w i) + (∑ i ∈ L,w i) = _ at sumB
    omega
  obtain ⟨W,sub,mW⟩ := minimal_inside wins
  have dW : d ∉ W := fun h =>
    (mem_union.mp (sub h)).elim (notMem_erase _ _) (fun hr => dB (mem_sdiff.mp hr).1)
  have tW : t ∉ W := fun h => (mem_union.mp (sub h)).elim
    (fun ht => tD (mem_of_mem_erase ht)) (fun hr => (mem_sdiff.mp hr).2 tL)
  have hasCore : K ⊆ W := by
    intro i iK
    by_contra lack
    have incl : W ∩ A ⊆ insert a K := by
      intro j h
      obtain ⟨jW,jA⟩ := mem_inter.mp h
      rcases mem_insert.mp (aEq ▸ jA) with rfl | jL
      · exact mem_insert_self _ _
      · rcases mem_union.mp (sub jW) with hj | hj
        · exact mem_insert_of_mem (core ▸ mem_inter.mpr ⟨lB jL,mem_of_mem_erase hj⟩)
        · exact ((mem_sdiff.mp hj).2 jL).elim
    have pMeet : W ∩ A ⊂ insert a K := Finset.ssubset_iff_subset_ne.mpr ⟨incl, fun e =>
      lack (mem_inter.mp (e.symm ▸ mem_insert_of_mem iK)).1⟩
    have hMeet := card_lt_card pMeet
    have aK : a ∉ K := fun h => aB (lB (shared h))
    rw [card_insert_of_notMem aK] at hMeet
    have pUnion : W ∪ A ⊂ univ := Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, fun e =>
      notMem_union.mpr ⟨dW,dA⟩ (e.symm ▸ mem_univ d)⟩
    have hUnion := card_lt_card pUnion
    rw [card_univ,Fintype.card_fin] at hUnion
    have times := Nat.mul_le_mul_left r (show (W ∩ A).card ≤ K.card by omega)
    have cost := minimum W A mW mA
    unfold carrierCost at cost
    omega
  obtain ⟨u,uW,uR⟩ : ∃ u ∈ W, u ∈ R := by
    by_contra! no
    have inc : W ⊆ T := fun i hi => (mem_union.mp (sub hi)).resolve_right (no i hi)
    exact mD.2 W (inc.trans_ssubset (erase_ssubset dD)) mW.1
  obtain ⟨uB,uL⟩ := mem_sdiff.mp uR
  have uA : u ∉ A := by rw [aEq]; exact fun h => (mem_insert.mp h).elim (fun e => aB (e ▸ uB)) uL
  have inside {S T : Finset (Fin k)} {i : Fin k}
      (iB : i ∈ B) (iT : i ∈ T) (iS : i ∉ S) : ¬ towardComplement B S T :=
    fun h => iS (mem_inter.mp (h.1 (mem_inter.mpr ⟨iT,iB⟩))).1
  have outside {S T : Finset (Fin k)} {i : Fin k}
      (iB : i ∉ B) (iS : i ∈ S) (iT : i ∉ T) : ¬ towardComplement B S T :=
    fun h => iT (mem_sdiff.mp (h.2 (mem_sdiff.mpr ⟨iS,iB⟩))).1
  have ac := outside aB aA aC
  have ca := outside dB dC dA
  have aw := inside uB uW uA
  have wa := inside tB tA tW
  have cw := outside dB dC dW
  have wc := inside tB tC tW
  apply covering_anchors_avoid_three_incomparable rows complete bound mB mD cover bd ![A,C,W]
  · intro i
    fin_cases i <;> first | exact mA | exact mC | exact mW
  · rw [core]
    intro i
    fin_cases i
    · exact shared.trans (meet ▸ inter_subset_left)
    · exact shared.trans (meet ▸ inter_subset_right)
    · exact hasCore
  · intro i j ne
    fin_cases i <;> fin_cases j <;> first
    | exact (ne rfl).elim | exact ac | exact ca | exact aw | exact wa | exact cw | exact wc

theorem covering_two_gains_four_private_axes_excluded {k n r : ℕ}
    {w : Fin k → ℕ} {q : ℕ}
    (rows : Fin (n+1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    {A B C D K : Finset (Fin k)} {t x : Fin k}
    (mA : minimalWinner w q A) (mB : minimalWinner w q B)
    (mC : minimalWinner w q C) (mD : minimalWinner w q D)
    (core : B ∩ D = K) (cover : B ∪ D = univ)
    (width : k = K.card+2*r+6) (radius : 3 ≤ r) (odd : r % 2 = 1)
    (meet : A ∩ C = insert t (insert x K)) (tK : t ∉ K) (xK : x ∉ K) (tx : t ≠ x)
    (sizeA : K.card+3 ≤ A.card) (sizeC : K.card+3 ≤ C.card)
    (total : A.card + C.card = 2*K.card+8)
    (bOpp : B.card % 2 ≠ A.card % 2) (dOpp : D.card % 2 ≠ A.card % 2)
    (minimum : ∀ U V, minimalWinner w q U → minimalWinner w q V →
      k+r*K.card ≤ carrierCost r U V) : False := by
  classical
  have common : K ⊆ A ∩ C := by rw [meet]; exact (subset_insert x K).trans (subset_insert t _)
  have meetSize : (A ∩ C).card = K.card + 2 := by
    rw [meet,card_insert_of_notMem (by simp [tx,tK]),card_insert_of_notMem xK]
  have estimate {P Q : Finset (Fin k)} {extra : ℕ} (mP : minimalWinner w q P)
      (mQ : minimalWinner w q Q) (inter : (P ∩ Q).card ≤ K.card + extra) :
      2*K.card+2*r+6 ≤ P.card+Q.card+(r-1)*extra := by
    have total := card_union_add_card_inter P Q
    have cost := minimum P Q mP mQ
    unfold carrierCost at cost
    obtain ⟨r',rfl⟩ : ∃ r', r = r'+1 := ⟨r-1,by omega⟩
    have times := Nat.mul_le_mul_left r' inter
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.add_sub_cancel] at cost times ⊢
    omega
  have enough {P : Finset (Fin k)} (mP : minimalWinner w q P) : K.card+3 ≤ P.card := by
    by_contra! small
    have price := estimate (extra := 2) mP mP (by simpa using (show P.card ≤ K.card + 2 by omega))
    omega
  have cost : carrierCost r A C = k+r*K.card := by
    have count := card_union_add_card_inter A C
    unfold carrierCost
    rw [meetSize] at count ⊢
    rw [Nat.mul_add,Nat.mul_two]
    omega
  have aParts := card_sdiff_add_card_inter A C
  have cParts := card_sdiff_add_card_inter C A
  rw [inter_comm C A] at cParts
  have sizeAnchors : B.card+D.card = k+K.card := by
    have h := card_union_add_card_inter B D
    rw [core,cover,card_univ,Fintype.card_fin] at h
    exact h.symm
  have reverseCore : D ∩ B = K := by rwa [inter_comm D B]
  have reverseCover : D ∪ B = univ := by rwa [union_comm D B]
  have swapped : A ∩ C = insert x (insert t K) := by rwa [insert_comm] at meet
  have locate {B D : Finset (Fin k)} (core : B ∩ D = K) (cover : B ∪ D = univ)
      (i : Fin k) (away : i ∉ K) : (i ∈ B ∧ i ∉ D) ∨ (i ∈ D ∧ i ∉ B) := by
    rcases mem_union.mp (cover.symm ▸ mem_univ i) with h | h
    · exact Or.inl ⟨h,fun h' => away (core ▸ mem_inter.mpr ⟨h,h'⟩)⟩
    · exact Or.inr ⟨h,fun h' => away (core ▸ mem_inter.mpr ⟨h',h⟩)⟩
  by_cases balanced : A.card = K.card+4
  · have cSize : C.card = K.card+4 := by omega
    have large {P : Finset (Fin k)} (mP : minimalWinner w q P) (opp : P.card % 2 ≠ A.card % 2) :
        K.card+5 ≤ P.card := by
      by_contra! small
      have pMin := enough mP
      have pSize : P.card = K.card+3 := by omega
      have full : P.card ≤ (P ∩ A).card := by
        by_contra! notFull
        have h := estimate (extra := 2) mP mA (by omega)
        omega
      have eq := eq_of_subset_of_card_le inter_subset_left full
      exact opp (congrArg (fun U : Finset (Fin k) => U.card % 2)
        (minimal_same_of_subset mA (eq ▸ inter_subset_right) mP.1))
    have bLarge := large mB bOpp
    have dLarge := large mD dOpp
    have same {B D : Finset (Fin k)} (mB : minimalWinner w q B) (mD : minimalWinner w q D)
        (core : B ∩ D = K) (cover : B ∪ D = univ)
        (bOpp : B.card % 2 ≠ A.card % 2) (dLarge : K.card+5 ≤ D.card)
        (tB : t ∈ B) (xB : x ∈ B) : False := by
      have inside : insert t (insert x K) ⊆ B :=
        insert_subset_iff.mpr ⟨tB,insert_subset_iff.mpr ⟨xB,core ▸ inter_subset_left⟩⟩
      exact same_side_at_least_two_private_axes_excluded (privateBound := 2)
        rows complete bound mA mB mC mD core cover meet (common.trans (meet ▸ subset_rfl)) inside
        (mem_insert_self _ _) tK (by omega) (by omega) (by omega) (by omega)
        bOpp.symm (by omega) (by omega) (by omega) cost minimum
    have split {B D : Finset (Fin k)} {t x : Fin k}
        (mB : minimalWinner w q B) (mD : minimalWinner w q D)
        (core : B ∩ D = K) (cover : B ∪ D = univ)
        (meet : A ∩ C = insert t (insert x K)) (small : B.card ≤ K.card+r+2)
        (tB : t ∈ B) (tD : t ∉ D) (xD : x ∈ D) (xB : x ∉ B) : False :=
      split_two_gains_with_small_anchor (r := r) (rowBound := K.card+4) rows complete bound
        mA mB mC mD core cover meet tB tD xD xB (by omega) (by omega) (by omega) (by omega) minimum
    rcases locate core cover t tK with ⟨tB,tD⟩ | ⟨tD,tB⟩ <;>
      rcases locate core cover x xK with ⟨xB,xD⟩ | ⟨xD,xB⟩
    · exact same mB mD core cover bOpp dLarge tB xB
    · by_cases small : B.card ≤ K.card+r+2
      · exact split mB mD core cover meet small tB tD xD xB
      · exact split mD mB reverseCore reverseCover swapped (by omega) xD xB tB tD
    · by_cases small : B.card ≤ K.card+r+2
      · exact split mB mD core cover swapped small xB xD tD tB
      · exact split mD mB reverseCore reverseCover meet (by omega) tD tB xB xD
    · exact same mD mB reverseCore reverseCover dOpp bLarge tD xD
  · have short {P Q B D : Finset (Fin k)} (mP : minimalWinner w q P) (mQ : minimalWinner w q Q)
        (mB : minimalWinner w q B) (mD : minimalWinner w q D)
        (core : B ∩ D = K) (cover : B ∪ D = univ) (sizeBD : B.card+D.card = k+K.card)
        (pMeet : P ∩ Q = insert t (insert x K)) (pSmall : P.card = K.card+3)
        (qLarge : Q.card = K.card+5) (bOpp : B.card % 2 ≠ P.card % 2)
        (dOpp : D.card % 2 ≠ P.card % 2)
        (lowOverlap : (P ∩ D).card = K.card+1) (highOverlap : (P ∩ B).card = K.card+2) :
        False := by
      have low := estimate (extra := 1) mP mD (by omega)
      have dLarge : K.card+r+5 ≤ D.card := by
        simp only [mul_one] at low
        omega
      have bSmall : B.card ≤ K.card+r+1 := by omega
      let L := insert t (insert x K)
      have Lsize : L.card = K.card+2 := by
        dsimp [L]
        rw [card_insert_of_notMem (by simp [tx,tK]),card_insert_of_notMem xK]
      have pSide : L ⊆ P := by dsimp [L]; rw [← pMeet]; exact inter_subset_left
      have qSide : L ⊆ Q := by dsimp [L]; rw [← pMeet]; exact inter_subset_right
      have coreSide : K ⊆ L := (subset_insert x K).trans (subset_insert t _)
      have split {t x : Fin k} (meet : P ∩ Q = insert t (insert x K))
          (tB : t ∈ B) (tD : t ∉ D) (xD : x ∈ D) (xB : x ∉ B) : False :=
        split_two_gains_with_small_anchor (r := r) (rowBound := K.card+5) rows complete bound
          mP mB mQ mD core cover meet tB tD xD xB (by omega) (by omega) (by omega) (by omega) minimum
      rcases locate core cover t tK with ⟨tB,tD⟩ | ⟨tD,tB⟩ <;>
        rcases locate core cover x xK with ⟨xB,xD⟩ | ⟨xD,xB⟩
      · have lB : L ⊆ B := insert_subset_iff.mpr ⟨tB,insert_subset_iff.mpr ⟨xB,core ▸ inter_subset_left⟩⟩
        have pB : L = P ∩ B := eq_of_subset_of_card_le (subset_inter pSide lB) (by omega)
        have pDiff := card_sdiff_add_card_eq_card pSide
        obtain ⟨a,aDiff⟩ := card_eq_one.mp (show (P \ L).card = 1 by omega)
        obtain ⟨aP,aL⟩ := mem_sdiff.mp (aDiff.symm ▸ (mem_singleton_self a : a ∈ ({a} : Finset (Fin k))))
        have aB : a ∉ B := fun h => aL (pB.symm ▸ mem_inter.mpr ⟨aP,h⟩)
        have pEq : P = insert a L := by
          have eq := sdiff_union_of_subset pSide
          rw [aDiff,singleton_union] at eq
          exact eq.symm
        obtain ⟨d,dQ,dB⟩ : ∃ d ∈ Q, d ∉ B := by
          by_contra! all
          have eq := minimal_same_of_subset mB all mQ.1
          have sameSize := congrArg Finset.card eq
          omega
        have dD := (mem_union.mp (cover.symm ▸ mem_univ d)).resolve_left dB
        have smaller : insert d L ⊂ Q := by
          have sub : insert d L ⊆ Q := insert_subset_iff.mpr ⟨dQ,qSide⟩
          refine Finset.ssubset_iff_subset_ne.mpr ⟨sub, ?_⟩
          have size : (insert d L).card = K.card+3 := by
            rw [card_insert_of_notMem (fun h => dB (lB h)),Lsize]
          intro e
          rw [e,qLarge] at size
          omega
        exact trade_with_an_outside_axis_of_the_larger_witness rows complete bound mP mB mQ mD
          core cover pMeet coreSide lB (mem_insert_self _ _) tK pEq aB dQ dD dB smaller minimum
      · exact split pMeet tB tD xD xB
      · exact split (by rwa [insert_comm]) xB xD tD tB
      · have lD : L ⊆ D := insert_subset_iff.mpr ⟨tD,insert_subset_iff.mpr ⟨xD,core ▸ inter_subset_right⟩⟩
        have size := card_le_card (subset_inter pSide lD : L ⊆ P ∩ D)
        omega
    have orient {P Q : Finset (Fin k)} (mP : minimalWinner w q P) (mQ : minimalWinner w q Q)
        (meet : P ∩ Q = insert t (insert x K)) (pSmall : P.card = K.card+3)
        (qLarge : Q.card = K.card+5) (bOpp : B.card % 2 ≠ P.card % 2)
        (dOpp : D.card % 2 ≠ P.card % 2) : False := by
      have pCommon : B ∩ D ⊆ P := by
        rw [core]
        exact (subset_insert x K).trans
          ((subset_insert t (insert x K)).trans (meet ▸ inter_subset_left))
      obtain ⟨inter,_,bProper,dProper,_,_⟩ :=
        anchor_intersection_bounds cover pCommon mP mB mD bOpp dOpp minimum
      rw [core] at inter
      by_cases bHigh : (P ∩ B).card = K.card+2
      · exact short mP mQ mB mD core cover sizeAnchors meet pSmall qLarge
          bOpp dOpp (by omega) bHigh
      · exact short mP mQ mD mB reverseCore reverseCover (by omega) meet pSmall qLarge
          dOpp bOpp (by omega) (by omega)
    by_cases aSmall : A.card = K.card+3
    · exact orient mA mC meet aSmall (by omega) bOpp dOpp
    · exact orient mC mA (by rwa [inter_comm C A]) (by omega) (by omega) (by omega) (by omega)

private theorem covering_two_gains_six_private_axes_short_row_excluded {k n r : ℕ}
    {w : Fin k → ℕ} {q : ℕ}
    (rows : Fin (n+1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    {A B C D K : Finset (Fin k)} {t x : Fin k}
    (mA : minimalWinner w q A) (mB : minimalWinner w q B)
    (mC : minimalWinner w q C) (mD : minimalWinner w q D)
    (core : B ∩ D = K) (cover : B ∪ D = univ)
    (width : k = K.card+2*r+8) (radius : 3 ≤ r) (odd : r % 2 = 1)
    (meet : A ∩ C = insert t (insert x K)) (tK : t ∉ K) (xK : x ∉ K) (tx : t ≠ x)
    (sizeA : A.card = K.card+4) (sizeC : C.card = K.card+6)
    (bOpp : B.card % 2 ≠ A.card % 2) (dOpp : D.card % 2 ≠ A.card % 2)
    (minimum : ∀ U V, minimalWinner w q U → minimalWinner w q V →
      k+r*K.card ≤ carrierCost r U V) : False := by
  classical
  have common : K ⊆ A ∩ C := by rw [meet]; exact (subset_insert x K).trans (subset_insert t _)
  have meetSize : (A ∩ C).card = K.card+2 := by
    rw [meet,card_insert_of_notMem (by simp [tx,tK]),card_insert_of_notMem xK]
  have estimate {P Q : Finset (Fin k)} {extra : ℕ} (mP : minimalWinner w q P)
      (mQ : minimalWinner w q Q) (inter : (P ∩ Q).card ≤ K.card+extra) :
      2*K.card+2*r+8 ≤ P.card+Q.card+(r-1)*extra := by
    have total := card_union_add_card_inter P Q
    have cost := minimum P Q mP mQ
    unfold carrierCost at cost
    obtain ⟨r',rfl⟩ : ∃ r', r = r'+1 := ⟨r-1,by omega⟩
    have times := Nat.mul_le_mul_left r' inter
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.add_sub_cancel] at cost times ⊢
    omega
  have enough {P : Finset (Fin k)} (mP : minimalWinner w q P) : K.card+3 ≤ P.card := by
    by_contra! small
    have price := estimate (extra := 2) mP mP (by simpa using (show P.card ≤ K.card+2 by omega))
    omega
  have large {P : Finset (Fin k)} (mP : minimalWinner w q P) (opp : P.card % 2 ≠ A.card % 2) :
      K.card+5 ≤ P.card := by
    by_contra! small
    have pMin := enough mP
    have pSize : P.card = K.card+3 := by omega
    have full : P.card ≤ (P ∩ A).card := by
      by_contra! notFull
      have h := estimate (extra := 2) mP mA (by omega)
      omega
    have eq := eq_of_subset_of_card_le inter_subset_left full
    exact opp (congrArg (fun U : Finset (Fin k) => U.card % 2)
      (minimal_same_of_subset mA (eq ▸ inter_subset_right) mP.1))
  have bLarge := large mB bOpp
  have dLarge := large mD dOpp
  have cost : carrierCost r A C = k+r*K.card := by
    have count := card_union_add_card_inter A C
    unfold carrierCost
    rw [meetSize] at count ⊢
    rw [Nat.mul_add,Nat.mul_two]
    omega
  have aParts := card_sdiff_add_card_inter A C
  have cParts := card_sdiff_add_card_inter C A
  rw [inter_comm C A] at cParts
  have total : B.card+D.card = k+K.card := by
    have h := card_union_add_card_inter B D
    rw [core,cover,card_univ,Fintype.card_fin] at h
    exact h.symm
  have reverseCore : D ∩ B = K := by rwa [inter_comm D B]
  have reverseCover : D ∪ B = univ := by rwa [union_comm D B]
  have swapped : A ∩ C = insert x (insert t K) := by rwa [insert_comm] at meet
  have locate (i : Fin k) (away : i ∉ K) : (i ∈ B ∧ i ∉ D) ∨ (i ∈ D ∧ i ∉ B) := by
    rcases mem_union.mp (cover.symm ▸ mem_univ i) with h | h
    · exact Or.inl ⟨h,fun h' => away (core ▸ mem_inter.mpr ⟨h,h'⟩)⟩
    · exact Or.inr ⟨h,fun h' => away (core ▸ mem_inter.mpr ⟨h',h⟩)⟩
  have same {B D : Finset (Fin k)} (mB : minimalWinner w q B) (mD : minimalWinner w q D)
      (core : B ∩ D = K) (cover : B ∪ D = univ) (bOpp : B.card % 2 ≠ A.card % 2)
      (tB : t ∈ B) (xB : x ∈ B) : False := by
    have inside : insert t (insert x K) ⊆ B :=
      insert_subset_iff.mpr ⟨tB,insert_subset_iff.mpr ⟨xB,core ▸ inter_subset_left⟩⟩
    have meetB : A ∩ C ⊆ B := meet ▸ inside
    have enough : K.card+5 < D.card := by
      by_contra! small
      have share : (A ∩ D) ∩ (A ∩ C) = K := by
        ext i
        rw [mem_inter,mem_inter]
        exact ⟨fun h => core ▸ mem_inter.mpr ⟨meetB h.2,h.1.2⟩,
          fun h => ⟨⟨(mem_inter.mp (common h)).1,(mem_inter.mp (core.symm ▸ h)).2⟩,common h⟩⟩
      have parts := card_union_add_card_inter (A ∩ D) (A ∩ C)
      rw [share,meetSize] at parts
      have fit := card_le_card (union_subset inter_subset_left inter_subset_left :
        (A ∩ D) ∪ (A ∩ C) ⊆ A)
      have low := estimate (extra := 2) mA mD (by omega)
      omega
    exact same_side_at_least_two_private_axes_excluded (privateBound := 4) rows complete bound
      mA mB mC mD core cover meet (common.trans (meet ▸ subset_rfl)) inside
      (mem_insert_self _ _) tK (by omega) (by omega) (by omega) (by omega)
      bOpp.symm (by omega) (by omega) (by omega) cost minimum
  have split {B D : Finset (Fin k)} {t x : Fin k}
      (mB : minimalWinner w q B) (mD : minimalWinner w q D)
      (core : B ∩ D = K) (cover : B ∪ D = univ)
      (meet : A ∩ C = insert t (insert x K)) (small : B.card ≤ K.card+r+2)
      (tB : t ∈ B) (tD : t ∉ D) (xD : x ∈ D) (xB : x ∉ B) : False :=
    split_two_gains_with_small_anchor (r := r) (rowBound := K.card+6) rows complete bound
      mA mB mC mD core cover meet tB tD xD xB (by omega) (by omega) (by omega) (by omega) minimum
  have eitherOrientation (tB : t ∈ B) (tD : t ∉ D) (xD : x ∈ D) (xB : x ∉ B) : False := by
    by_cases bSmall : B.card ≤ K.card+r+2
    · exact split mB mD core cover meet bSmall tB tD xD xB
    by_cases dSmall : D.card ≤ K.card+r+2
    · exact split mD mB reverseCore reverseCover swapped dSmall xD xB tB tD
    have bExact : B.card = K.card+r+4 := by omega
    have dExact : D.card = K.card+r+4 := by omega
    have enoughInter {P : Finset (Fin k)} (mP : minimalWinner w q P)
        (exact : P.card = K.card+r+4) : K.card+2 ≤ (A ∩ P).card := by
      by_contra! small
      have lower := estimate (extra := 1) mA mP (by omega)
      simp only [mul_one] at lower
      omega
    obtain ⟨parts,_,_,_,_,_⟩ := anchor_intersection_bounds cover
      (core ▸ common.trans inter_subset_left) mA mB mD bOpp dOpp minimum
    rw [core] at parts
    have capB := enoughInter mB bExact
    have capD := enoughInter mD dExact
    exact split_gains_with_a_balanced_short_witness (r := r) rows complete bound mA mB mC mD
      core cover meet tB tD xD xB (by omega) (by omega) (by omega) (by omega) (by omega) minimum
  rcases locate t tK with ⟨tB,tD⟩ | ⟨tD,tB⟩ <;>
    rcases locate x xK with ⟨xB,xD⟩ | ⟨xD,xB⟩
  · exact same mB mD core cover bOpp tB xB
  · exact eitherOrientation tB tD xD xB
  · 
    by_cases bSmall : B.card ≤ K.card+r+2
    · exact split mB mD core cover swapped bSmall xB xD tD tB
    by_cases dSmall : D.card ≤ K.card+r+2
    · exact split mD mB reverseCore reverseCover meet dSmall tD tB xB xD
    have bExact : B.card = K.card+r+4 := by omega
    have dExact : D.card = K.card+r+4 := by omega
    have enoughInter {P : Finset (Fin k)} (mP : minimalWinner w q P)
        (exact : P.card = K.card+r+4) : K.card+2 ≤ (A ∩ P).card := by
      by_contra! small
      have lower := estimate (extra := 1) mA mP (by omega)
      simp only [mul_one] at lower
      omega
    obtain ⟨parts,_,_,_,_,_⟩ := anchor_intersection_bounds cover
      (core ▸ common.trans inter_subset_left) mA mB mD bOpp dOpp minimum
    rw [core] at parts
    have capB := enoughInter mB bExact
    have capD := enoughInter mD dExact
    exact split_gains_with_a_balanced_short_witness (r := r) rows complete bound mA mB mC mD
      core cover swapped xB xD tD tB (by omega) (by omega) (by omega) (by omega) (by omega) minimum
  · exact same mD mB reverseCore reverseCover dOpp tD xD

private theorem covering_two_gains_six_private_axes_balanced_excluded {k n r : ℕ}
    {w : Fin k → ℕ} {q : ℕ}
    (rows : Fin (n+1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    {A B C D K : Finset (Fin k)} {t x : Fin k}
    (mA : minimalWinner w q A) (mB : minimalWinner w q B)
    (mC : minimalWinner w q C) (mD : minimalWinner w q D)
    (core : B ∩ D = K) (cover : B ∪ D = univ)
    (width : k = K.card+2*r+8) (radius : 3 ≤ r) (odd : r % 2 = 1)
    (meet : A ∩ C = insert t (insert x K)) (tK : t ∉ K) (xK : x ∉ K) (tx : t ≠ x)
    (sizeA : A.card = K.card+5) (sizeC : C.card = K.card+5)
    (bOpp : B.card % 2 ≠ A.card % 2) (dOpp : D.card % 2 ≠ A.card % 2)
    (minimum : ∀ U V, minimalWinner w q U → minimalWinner w q V →
      k+r*K.card ≤ carrierCost r U V) : False := by
  classical
  have common : K ⊆ A ∩ C := by rw [meet]; exact (subset_insert x K).trans (subset_insert t _)
  have meetSize : (A ∩ C).card = K.card+2 := by
    rw [meet,card_insert_of_notMem (by simp [tx,tK]),card_insert_of_notMem xK]
  have cost : carrierCost r A C = k+r*K.card := by
    have count := card_union_add_card_inter A C
    unfold carrierCost
    rw [meetSize] at count ⊢
    rw [Nat.mul_add,Nat.mul_two]
    omega
  have aParts := card_sdiff_add_card_inter A C
  have cParts := card_sdiff_add_card_inter C A
  rw [inter_comm C A] at cParts
  have total : B.card+D.card = k+K.card := by
    have h := card_union_add_card_inter B D
    rw [core,cover,card_univ,Fintype.card_fin] at h
    exact h.symm
  have reverseCore : D ∩ B = K := by rwa [inter_comm D B]
  have reverseCover : D ∪ B = univ := by rwa [union_comm D B]
  have swapped : A ∩ C = insert x (insert t K) := by rwa [insert_comm] at meet
  have locate (i : Fin k) (away : i ∉ K) : (i ∈ B ∧ i ∉ D) ∨ (i ∈ D ∧ i ∉ B) := by
    rcases mem_union.mp (cover.symm ▸ mem_univ i) with h | h
    · exact Or.inl ⟨h,fun h' => away (core ▸ mem_inter.mpr ⟨h,h'⟩)⟩
    · exact Or.inr ⟨h,fun h' => away (core ▸ mem_inter.mpr ⟨h',h⟩)⟩
  have same {B D : Finset (Fin k)} (mB : minimalWinner w q B) (mD : minimalWinner w q D)
      (core : B ∩ D = K) (cover : B ∪ D = univ) (bOpp : B.card % 2 ≠ A.card % 2)
      (tB : t ∈ B) (xB : x ∈ B) : False := by
    have inside : insert t (insert x K) ⊆ B :=
      insert_subset_iff.mpr ⟨tB,insert_subset_iff.mpr ⟨xB,core ▸ inter_subset_left⟩⟩
    have meetB : A ∩ C ⊆ B := meet ▸ inside
    have enough : K.card+4 < D.card := by
      by_contra! small
      have enoughInter {P : Finset (Fin k)} (mP : minimalWinner w q P) (size : P.card = K.card+5) :
          K.card+3 ≤ (P ∩ D).card := by
        by_contra! fewer
        have count := card_union_add_card_inter P D
        have low := minimum P D mP mD
        unfold carrierCost at low
        obtain ⟨r', rfl⟩ : ∃ r', r = r'+1 := ⟨r-1,by omega⟩
        have multi := Nat.mul_le_mul_left r' (show (P ∩ D).card ≤ K.card+2 by omega)
        simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_two] at low multi
        omega
      have a := enoughInter mA sizeA
      have c := enoughInter mC sizeC
      have shared : (A ∩ D) ∩ (C ∩ D) = K := by
        ext i
        rw [mem_inter,mem_inter,mem_inter]
        exact ⟨fun h => core ▸ mem_inter.mpr ⟨meetB (mem_inter.mpr ⟨h.1.1,h.2.1⟩),h.1.2⟩,
          fun h => by
            have iD := (mem_inter.mp (core.symm ▸ h)).2
            have ⟨iA,iC⟩ := mem_inter.mp (common h)
            exact ⟨⟨iA,iD⟩,⟨iC,iD⟩⟩⟩
      have price := card_union_add_card_inter (A ∩ D) (C ∩ D)
      have fits := card_le_card (union_subset inter_subset_right inter_subset_right :
        (A ∩ D) ∪ (C ∩ D) ⊆ D)
      rw [shared] at price
      omega
    exact same_side_at_least_two_private_axes_excluded (privateBound := 3) rows complete bound
      mA mB mC mD core cover meet (common.trans (meet ▸ subset_rfl)) inside
      (mem_insert_self _ _) tK (by omega) (by omega) (by omega) (by omega)
      bOpp.symm (by omega) (by omega) (by omega) cost minimum
  have split {B D : Finset (Fin k)} {t x : Fin k}
      (mB : minimalWinner w q B) (mD : minimalWinner w q D)
      (core : B ∩ D = K) (cover : B ∪ D = univ)
      (meet : A ∩ C = insert t (insert x K)) (small : B.card ≤ K.card+r+3)
      (tB : t ∈ B) (tD : t ∉ D) (xD : x ∈ D) (xB : x ∉ B) : False :=
    split_two_gains_with_small_anchor (r := r) (rowBound := K.card+5) rows complete bound
      mA mB mC mD core cover meet tB tD xD xB (by omega) (by omega) (by omega) (by omega) minimum
  have choose : B.card ≤ K.card+r+3 ∨ D.card ≤ K.card+r+3 := by omega
  rcases locate t tK with ⟨tB,tD⟩ | ⟨tD,tB⟩ <;>
    rcases locate x xK with ⟨xB,xD⟩ | ⟨xD,xB⟩
  · exact same mB mD core cover bOpp tB xB
  · rcases choose with small | small
    · exact split mB mD core cover meet small tB tD xD xB
    · exact split mD mB reverseCore reverseCover swapped small xD xB tB tD
  · rcases choose with small | small
    · exact split mB mD core cover swapped small xB xD tD tB
    · exact split mD mB reverseCore reverseCover meet small tD tB xB xD
  · exact same mD mB reverseCore reverseCover dOpp tD xD

theorem covering_two_gains_six_private_axes_small_radius_excluded {k n r : ℕ}
    {w : Fin k → ℕ} {q : ℕ}
    (rows : Fin (n+1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    {A B C D K : Finset (Fin k)} {t x : Fin k}
    (mA : minimalWinner w q A) (mB : minimalWinner w q B)
    (mC : minimalWinner w q C) (mD : minimalWinner w q D)
    (core : B ∩ D = K) (cover : B ∪ D = univ)
    (width : k = K.card+2*r+8) (radiusBound : r ≤ 5)
    (radius : 3 ≤ r) (odd : r % 2 = 1)
    (meet : A ∩ C = insert t (insert x K)) (tK : t ∉ K) (xK : x ∉ K) (tx : t ≠ x)
    (total : A.card+C.card = 2*K.card+10)
    (bOpp : B.card % 2 ≠ A.card % 2) (dOpp : D.card % 2 ≠ A.card % 2)
    (minimum : ∀ U V, minimalWinner w q U → minimalWinner w q V →
      k+r*K.card ≤ carrierCost r U V) : False := by
  classical
  have meetSize : (A ∩ C).card = K.card+2 := by
    rw [meet,card_insert_of_notMem (by simp [tx,tK]),card_insert_of_notMem xK]
  have different : A ≠ C := by
    intro eq
    have sizes := congrArg Finset.card eq
    rw [eq,inter_self] at meetSize
    omega
  have common : K ⊆ A ∩ C := by
    rw [meet]
    exact (subset_insert x K).trans (subset_insert t _)
  have aBase : K.card+3 ≤ A.card := by
    have proper : A ∩ C ⊂ A :=
      Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left, fun h =>
        different (minimal_same_of_subset mC (h ▸ inter_subset_right) mA.1)⟩
    have := card_lt_card proper
    omega
  have cBase : K.card+3 ≤ C.card := by
    have proper : A ∩ C ⊂ C :=
      Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_right, fun h =>
        different ((minimal_same_of_subset mA (h ▸ inter_subset_left) mC.1).symm)⟩
    have := card_lt_card proper
    omega
  have cBOpp : B.card % 2 ≠ C.card % 2 := by omega
  have cDOpp : D.card % 2 ≠ C.card % 2 := by omega
  have notThree {S : Finset (Fin k)} (sCore : K ⊆ S) (mS : minimalWinner w q S)
      (bDiff : B.card % 2 ≠ S.card % 2) (dDiff : D.card % 2 ≠ S.card % 2)
      (small : S.card = K.card+3) : False := by
    obtain ⟨parts,anchors,_,_,boundB,boundD⟩ :=
      anchor_intersection_bounds cover (core ▸ sCore) mS mB mD bDiff dDiff minimum
    rw [core] at parts anchors
    rcases (show r = 3 ∨ r = 5 by omega) with hr | hr
    · subst r
      omega
    · subst r
      omega
  have aFour : K.card+4 ≤ A.card := by
    by_contra! h
    exact notThree (common.trans inter_subset_left) mA bOpp dOpp (by omega)
  have cFour : K.card+4 ≤ C.card := by
    by_contra! h
    exact notThree (common.trans inter_subset_right) mC cBOpp cDOpp (by omega)
  by_cases aSmall : A.card = K.card+4
  · exact covering_two_gains_six_private_axes_short_row_excluded rows complete bound
      mA mB mC mD core cover width radius odd meet tK xK tx aSmall (by omega) bOpp dOpp minimum
  by_cases cSmall : C.card = K.card+4
  · exact covering_two_gains_six_private_axes_short_row_excluded rows complete bound
      mC mB mA mD core cover width radius odd (by rwa [inter_comm]) tK xK tx cSmall
      (by omega) cBOpp cDOpp minimum
  exact covering_two_gains_six_private_axes_balanced_excluded rows complete bound
    mA mB mC mD core cover width radius odd meet tK xK tx (by omega) (by omega) bOpp dOpp minimum

end D5.S3.Combinatorics.Polycubes.ThresholdTwoGainPrivateRows
