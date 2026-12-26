/- GID: D5/S3/Combinatorics/Polycubes/ThresholdTwelveAxisRows
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/ThresholdTwelveAxisRows
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Data.Finset.Card]
   utility: none
   digest: At twelve axes the complementary two-gain case contradicts the two-change order. -/

import D5.S3.Combinatorics.Polycubes.ThresholdCoveringExchanges

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.ThresholdTwelveAxisRows

open Finset
open IntervalThresholdObstruction IntervalRowFiber ThresholdPairCarriers ThresholdComplementRows

open ThresholdCoveringExchanges

private theorem complementary_pure_outside_exchange {n : ℕ}
    {w : Fin 12 → ℕ} {q : ℕ}
    (rows : Fin (n+1) → Finset (Fin 12))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    {A B C D L : Finset (Fin 12)} {t z d : Fin 12}
    (mA : minimalWinner w q A) (mB : minimalWinner w q B)
    (mC : minimalWinner w q C) (mD : minimalWinner w q D)
    (core : B ∩ D = ∅) (cover : B ∪ D = univ)
    (tL : t ∈ L) (meet : A ∩ C = L) (aB : A ∩ B = L)
    (cOut : C \ B = {z}) (outsideA : (A \ B).Nonempty)
    (dD : d ∈ D) (dB : d ∉ B) (dA : d ∉ A) (dC : d ∉ C) : False := by
  classical
  have onB : L ⊆ B := aB ▸ inter_subset_right
  have tB := onB tL
  have tD : t ∉ D := fun h => notMem_empty t (core ▸ mem_inter.mpr ⟨tB,h⟩)
  have bd : B ≠ D := fun eq => tD (eq ▸ tB)
  obtain ⟨tA,tC⟩ := mem_inter.mp (meet.symm ▸ tL)
  have zLoc : z ∈ C \ B := cOut.symm ▸ mem_singleton_self z
  obtain ⟨zC,zB⟩ := mem_sdiff.mp zLoc
  have zA : z ∉ A := fun h => zB (onB (meet ▸ mem_inter.mpr ⟨h,zC⟩))
  obtain ⟨a,aLoc⟩ := outsideA
  obtain ⟨aA,notAB⟩ := mem_sdiff.mp aLoc
  have aC : a ∉ C := fun h => notAB (onB (meet ▸ mem_inter.mpr ⟨aA,h⟩))
  have outside {S T : Finset (Fin 12)} {i : Fin 12}
      (iB : i ∉ B) (iS : i ∈ S) (iT : i ∉ T) : ¬ towardComplement B S T :=
    fun h => iT (mem_sdiff.mp (h.2 (mem_sdiff.mpr ⟨iS,iB⟩))).1
  have inside {S T : Finset (Fin 12)} {i : Fin 12}
      (iB : i ∈ B) (iT : i ∈ T) (iS : i ∉ S) : ¬ towardComplement B S T :=
    fun h => iS (mem_inter.mp (h.1 (mem_inter.mpr ⟨iT,iB⟩))).1
  have close {W : Finset (Fin 12)} (mW : minimalWinner w q W)
      (aw : ¬ towardComplement B A W) (wa : ¬ towardComplement B W A)
      (cw : ¬ towardComplement B C W) (wc : ¬ towardComplement B W C) : False := by
    have ac := outside notAB aA aC
    have ca := outside zB zC zA
    apply covering_anchors_avoid_three_incomparable rows complete bound mB mD cover bd ![A,C,W]
    · intro i
      fin_cases i <;> first | exact mA | exact mC | exact mW
    · rw [core]
      exact fun _ => empty_subset _
    · intro i j ne
      fin_cases i <;> fin_cases j <;> first
      | exact (ne rfl).elim | exact ac | exact ca | exact aw | exact wa | exact cw | exact wc
  by_cases crossed : winning w q (insert d (C.erase z))
  · obtain ⟨W,sub,mW⟩ := minimal_inside crossed
    have dW : d ∈ W := by
      by_contra lack
      have small : W ⊆ C.erase z := fun i hi => (mem_insert.mp (sub hi)).resolve_left
        (fun eq => lack (eq ▸ hi))
      exact mC.2 W (small.trans_ssubset (erase_ssubset zC)) mW.1
    have zW : z ∉ W := by
      intro h
      rcases mem_insert.mp (sub h) with eq | hz
      · exact dC (eq ▸ zC)
      · exact (mem_erase.mp hz).1 rfl
    have aW : a ∉ W := by
      intro h
      rcases mem_insert.mp (sub h) with eq | hz
      · exact dA (eq ▸ aA)
      · exact aC (mem_of_mem_erase hz)
    exact close mW (outside notAB aA aW) (outside dB dW dA)
      (outside zB zC zW) (outside dB dW dC)
  · let R := B \ C
    let S := D.erase d
    have disj : Disjoint S R := disjoint_left.mpr fun i iS iR => notMem_empty i
      (core ▸ mem_inter.mpr ⟨(mem_sdiff.mp iR).1,mem_of_mem_erase iS⟩)
    have dFresh : d ∉ C.erase z := fun h => dC (mem_of_mem_erase h)
    have eraseZ : C.erase z = C ∩ B := by
      ext i
      constructor
      · intro h
        refine mem_inter.mpr ⟨mem_of_mem_erase h,?_⟩
        by_contra ib
        exact (mem_erase.mp h).1 (mem_singleton.mp (cOut ▸ mem_sdiff.mpr ⟨mem_of_mem_erase h,ib⟩))
      · intro h
        obtain ⟨ic,ib⟩ := mem_inter.mp h
        exact mem_erase.mpr ⟨fun eq => zB (eq ▸ ib),ic⟩
    have splitB : (∑ i ∈ R,w i) + ∑ i ∈ C ∩ B,w i = ∑ i ∈ B,w i := by
      have h := sum_sdiff (f := w) (inter_subset_right : C ∩ B ⊆ B)
      have diff : B \ (C ∩ B) = R := by ext i; simp [R]
      rwa [diff] at h
    have splitD := sum_erase_add D w dD
    have lose : (∑ i ∈ C ∩ B,w i) + w d < q := by
      unfold winning at crossed
      rw [sum_insert dFresh,eraseZ] at crossed
      omega
    have win : winning w q (S ∪ R) := by
      unfold winning
      rw [sum_union disj]
      have wb : q ≤ ∑ i ∈ B,w i := mB.1
      have wd : q ≤ ∑ i ∈ D,w i := mD.1
      change (∑ i ∈ S,w i) + w d = _ at splitD
      omega
    obtain ⟨W,sub,mW⟩ := minimal_inside win
    have tW : t ∉ W := fun h => (mem_union.mp (sub h)).elim
      (fun i => tD (mem_of_mem_erase i)) (fun i => (mem_sdiff.mp i).2 tC)
    obtain ⟨u,uW,uR⟩ : ∃ u ∈ W, u ∈ R := by
      by_contra! none
      have inc : W ⊆ S := fun i hi => (mem_union.mp (sub hi)).resolve_right (none i hi)
      exact mD.2 W (inc.trans_ssubset (erase_ssubset dD)) mW.1
    obtain ⟨uB,uC⟩ := mem_sdiff.mp uR
    have uA : u ∉ A := fun h => uC (mem_inter.mp (meet.symm ▸ (aB ▸ mem_inter.mpr ⟨h,uB⟩))).2
    exact close mW (inside uB uW uA) (inside tB tA tW)
      (inside uB uW uC) (inside tB tC tW)

private theorem complementary_twelve_split_gains {n : ℕ}
    {w : Fin 12 → ℕ} {q : ℕ}
    (rows : Fin (n+1) → Finset (Fin 12))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    {A B C D : Finset (Fin 12)} {t x : Fin 12}
    (mA : minimalWinner w q A) (mB : minimalWinner w q B)
    (mC : minimalWinner w q C) (mD : minimalWinner w q D)
    (core : B ∩ D = ∅) (cover : B ∪ D = univ) (meet : A ∩ C = {t,x})
    (tB : t ∈ B) (tD : t ∉ D) (xD : x ∈ D) (xB : x ∉ B)
    (aSize : A.card = 4) (cSize : C.card = 4) (bSize : B.card = 5)
    (minimum : ∀ U V, minimalWinner w q U → minimalWinner w q V → 12 ≤ carrierCost 3 U V) :
    False := by
  classical
  have bd : B ≠ D := fun e => tD (e ▸ tB)
  have tx : t ≠ x := fun e => xB (e ▸ tB)
  obtain ⟨tA,tC⟩ := mem_inter.mp (meet.symm ▸ mem_insert_self t {x})
  obtain ⟨xA,xC⟩ := mem_inter.mp (meet.symm ▸ mem_insert_of_mem (mem_singleton_self x))
  have privatePart {P : Finset (Fin 12)} (sizeP : P.card = 4) (mP : minimalWinner w q P)
      (tP : t ∈ P) : ∃ i ∈ P, i ∈ B ∧ i ≠ t := by
    by_contra! absent
    have sub : B ∩ P ⊆ {t} := fun i h => mem_singleton.mpr
      (absent i (mem_inter.mp h).2 (mem_inter.mp h).1)
    have hi := card_le_card sub
    rw [card_singleton] at hi
    have count := card_union_add_card_inter B P
    have low := minimum B P mB mP
    unfold carrierCost at low
    omega
  obtain ⟨a,aA,aB,at'⟩ := privatePart aSize mA tA
  obtain ⟨c,cC,cB,ct'⟩ := privatePart cSize mC tC
  have aC : a ∉ C := fun h => (mem_insert.mp (meet ▸ mem_inter.mpr ⟨aA,h⟩)).elim
    at' (fun h => xB ((show a = x from mem_singleton.mp h) ▸ aB))
  have cA : c ∉ A := fun h => (mem_insert.mp (meet ▸ mem_inter.mpr ⟨h,cC⟩)).elim
    ct' (fun h => xB ((show c = x from mem_singleton.mp h) ▸ cB))
  have inside {S T : Finset (Fin 12)} {i : Fin 12}
      (iB : i ∈ B) (iT : i ∈ T) (iS : i ∉ S) : ¬ towardComplement B S T :=
    fun h => iS (mem_inter.mp (h.1 (mem_inter.mpr ⟨iT,iB⟩))).1
  have outside {S T : Finset (Fin 12)} {i : Fin 12}
      (iB : i ∉ B) (iS : i ∈ S) (iT : i ∉ T) : ¬ towardComplement B S T :=
    fun h => iT (mem_sdiff.mp (h.2 (mem_sdiff.mpr ⟨iS,iB⟩))).1
  have close {W : Finset (Fin 12)} (mW : minimalWinner w q W)
      (aw : ¬ towardComplement B A W) (wa : ¬ towardComplement B W A)
      (cw : ¬ towardComplement B C W) (wc : ¬ towardComplement B W C) : False := by
    have ac := inside cB cC cA
    have ca := inside aB aA aC
    apply covering_anchors_avoid_three_incomparable rows complete bound mB mD cover bd ![A,C,W]
    · intro i
      fin_cases i <;> first | exact mA | exact mC | exact mW
    · rw [core]
      exact fun _ => empty_subset _
    · intro i j ne
      fin_cases i <;> fin_cases j <;> first
      | exact (ne rfl).elim | exact ac | exact ca | exact aw | exact wa | exact cw | exact wc
  have replace {S : Finset (Fin 12)} {i j : Fin 12}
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
    have wSize : W.card ≤ 5 := by
      have count := card_le_card sub
      rw [card_insert_of_notMem (fun h => xB (mem_of_mem_erase h)),card_erase_of_mem tB,bSize] at count
      omega
    have fresh {P Q : Finset (Fin 12)} (mP : minimalWinner w q P) (sizeP : P.card = 4)
        (meet' : P ∩ Q = {t,x}) : ∃ u ∈ W, u ∈ P ∧ u ∉ Q ∧ u ∈ B := by
      by_contra! h
      have inc : W ∩ P ⊆ {x} := by
        intro i hi
        obtain ⟨iW,iP⟩ := mem_inter.mp hi
        rcases mem_insert.mp (sub iW) with rfl | fromB
        · exact mem_singleton_self _
        have iB := mem_of_mem_erase fromB
        have iQ := Classical.not_not.mp (fun iQ => h i iW iP iQ iB)
        rcases mem_insert.mp (meet' ▸ mem_inter.mpr ⟨iP,iQ⟩) with rfl | rest
        · exact (noT iW).elim
        · exact rest
      have inter := card_le_card inc
      rw [card_singleton] at inter
      have count := card_union_add_card_inter W P
      have low := minimum W P mW mP
      unfold carrierCost at low
      omega
    obtain ⟨u,uW,uA,uC,uB⟩ := fresh mA aSize meet
    obtain ⟨v,vW,vC,vA,vB⟩ := fresh mC cSize (by rwa [inter_comm C A])
    exact close mW (inside vB vW vA) (inside tB tA noT)
      (inside uB uW uC) (inside tB tC noT)
  · obtain ⟨W,sub,mW⟩ := minimal_inside (replace xD tD ge mD)
    have noX : x ∉ W := fun h => by simpa [tx.symm] using sub h
    have noPrivate {i : Fin 12} (iB : i ∈ B) (it : i ≠ t) : i ∉ W := by
      intro h
      have iD := mem_of_mem_erase ((mem_insert.mp (sub h)).resolve_left it)
      exact notMem_empty i (core ▸ mem_inter.mpr ⟨iB,iD⟩)
    exact close mW (outside xB xA noX) (inside aB aA (noPrivate aB at'))
      (outside xB xC noX) (inside cB cC (noPrivate cB ct'))

private theorem complementary_twelve_same_side_gains {n : ℕ}
    {w : Fin 12 → ℕ} {q : ℕ}
    (rows : Fin (n+1) → Finset (Fin 12))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    {A B C D : Finset (Fin 12)} {t x : Fin 12}
    (mA : minimalWinner w q A) (mB : minimalWinner w q B)
    (mC : minimalWinner w q C) (mD : minimalWinner w q D)
    (core : B ∩ D = ∅) (cover : B ∪ D = univ) (meet : A ∩ C = {t,x})
    (tB : t ∈ B) (xB : x ∈ B) (tx : t ≠ x)
    (aSize : A.card = 4) (cSize : C.card = 4) (bOdd : B.card % 2 = 1) (dLarge : 5 ≤ D.card)
    (minimum : ∀ U V, minimalWinner w q U → minimalWinner w q V → 12 ≤ carrierCost 3 U V) :
    False := by
  classical
  have meetSize : (A ∩ C).card = 2 := by rw [meet,card_pair tx]
  have aParts := card_sdiff_add_card_inter A C
  have cParts := card_sdiff_add_card_inter C A
  rw [inter_comm C A,meetSize] at cParts
  have oneSide : A ∩ C ⊆ B := meet ▸ insert_subset_iff.mpr ⟨tB,singleton_subset_iff.mpr xB⟩
  have achievable : carrierCost 3 A C = 12 := by
    have pair := card_union_add_card_inter A C
    unfold carrierCost
    omega
  have tD : t ∉ D := fun h => notMem_empty t (core ▸ mem_inter.mpr ⟨tB,h⟩)
  have bd : B ≠ D := fun e => tD (e ▸ tB)
  have core' : B ∩ D ⊆ A ∩ C := by rw [core]; exact empty_subset _
  have outside {P Q : Finset (Fin 12)} (side : P ∩ Q ⊆ B) (sz : P.card = 4)
      (mP : minimalWinner w q P) : ((P \ Q) \ B).Nonempty := by
    by_contra! empty
    have sub : P ⊆ B := by
      intro i hi
      by_contra iB
      have iQ : i ∉ Q := fun iQ => iB (side (mem_inter.mpr ⟨hi,iQ⟩))
      exact notMem_empty i (empty ▸ mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hi,iQ⟩,iB⟩)
    have eq := minimal_same_of_subset mB sub mP.1
    have equal := congrArg Finset.card eq
    have win : B.card = 4 := by omega
    omega
  have pure {P Q : Finset (Fin 12)} (mP : minimalWinner w q P) (mQ : minimalWinner w q Q)
      (meet : P ∩ Q = {t,x}) (pPr : (P \ Q).card = 2) (cost : carrierCost 3 P Q = 12)
      (pure : ¬ ((P \ Q) ∩ B).Nonempty) (qOut : ((Q \ P) \ B).Nonempty) : False := by
    have oneSide : P ∩ Q ⊆ B := meet ▸ insert_subset_iff.mpr ⟨tB,singleton_subset_iff.mpr xB⟩
    have core' : B ∩ D ⊆ P ∩ Q := by rw [core]; exact empty_subset _
    have face : P ∩ B = {t,x} := by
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
    · obtain ⟨a,b,ha,hb,ab⟩ := one_lt_card_iff.mp (show 1 < ((P \ Q) \ B).card by rw [pOutside,pPr]; decide)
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
        (by decide) cost minimum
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
        have sub : D ⊆ (P \ B) ∪ (Q \ B) := by
          intro i iD
          have iB : i ∉ B := fun h => notMem_empty i (core ▸ mem_inter.mpr ⟨h,iD⟩)
          by_cases iP : i ∈ P
          · exact mem_union_left _ (mem_sdiff.mpr ⟨iP,iB⟩)
          · exact mem_union_right _ (mem_sdiff.mpr ⟨all i iD iB iP,iB⟩)
        have lo := card_le_card sub
        have up := card_union_le (P \ B) (Q \ B)
        rw [pEq] at lo up
        rw [pPr,one] at up
        omega
      obtain ⟨d,dD,dB,dP,dQ⟩ := missing
      exact complementary_pure_outside_exchange rows complete bound mP mB mQ mD core cover
        (mem_insert_self t {x}) meet face hz (by rw [pEq]; exact card_pos.mp (by omega)) dD dB dP dQ
  have ao := outside oneSide aSize mA
  have co := outside (Q := A) (by simpa only [inter_comm C A] using oneSide) cSize mC
  by_cases ai : ((A \ C) ∩ B).Nonempty
  · by_cases ci : ((C \ A) ∩ B).Nonempty
    · exact crossing_pairs_excluded_on_shared_anchor rows complete bound mA mB mC mD core' cover bd
        (by decide) oneSide ai ao ci co achievable minimum
    · exact pure mC mA (by rwa [inter_comm C A]) (by omega)
        (by simpa only [carrierCost,inter_comm C A,union_comm C A] using achievable) ci ao
  · exact pure mA mC meet (by omega) achievable ai co

theorem complementary_twelve_excludes_two_gains {n : ℕ}
    {w : Fin 12 → ℕ} {q : ℕ}
    (rows : Fin (n+1) → Finset (Fin 12))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    {A B C D : Finset (Fin 12)} {t x : Fin 12}
    (mA : minimalWinner w q A) (mB : minimalWinner w q B)
    (mC : minimalWinner w q C) (mD : minimalWinner w q D)
    (core : B ∩ D = ∅) (cover : B ∪ D = univ) (meet : A ∩ C = {t,x}) (tx : t ≠ x)
    (sizeA : 3 ≤ A.card) (sizeC : 3 ≤ C.card) (total : A.card + C.card = 8)
    (acPar : A.card % 2 = C.card % 2)
    (bOpp : B.card % 2 ≠ A.card % 2) (_dOpp : D.card % 2 ≠ A.card % 2)
    (minimum : ∀ U V, minimalWinner w q U → minimalWinner w q V → 12 ≤ carrierCost 3 U V) :
    False := by
  classical
  have anchors : B.card + D.card = 12 := by
    have h := card_union_add_card_inter B D
    rw [core,cover,card_empty,card_univ,Fintype.card_fin] at h
    omega
  have partition (P : Finset (Fin 12)) : (P ∩ B).card + (P ∩ D).card = P.card := by
    have parts : (P ∩ B) ∪ (P ∩ D) = P := by rw [← inter_union_distrib_left,cover,inter_univ]
    have disj : Disjoint (P ∩ B) (P ∩ D) := disjoint_left.mpr fun i hi hj =>
      notMem_empty i (core ▸ mem_inter.mpr ⟨(mem_inter.mp hi).2,(mem_inter.mp hj).2⟩)
    rw [← card_union_of_disjoint disj,parts]
  have anchorMin {T : Finset (Fin 12)} (mT : minimalWinner w q T) : 3 ≤ T.card := by
    have cost := minimum T T mT mT
    simp [carrierCost] at cost
    omega
  have triple {P : Finset (Fin 12)} (mP : minimalWinner w q P) (size : P.card = 3)
      (bEven : B.card % 2 = 0) (dEven : D.card % 2 = 0) : False := by
    have smallerAxis {T : Finset (Fin 12)} (mT : minimalWinner w q T)
        (tSize : T.card ≤ 4) (even : T.card % 2 = 0) : False := by
      have sum := card_union_add_card_inter P T
      have cost := minimum P T mP mT
      unfold carrierCost at cost
      have meetSize : 3 ≤ (P ∩ T).card := by omega
      have inc : P ∩ T = P := eq_of_subset_of_card_le inter_subset_left (by omega)
      have same := minimal_same_of_subset mT (inc ▸ inter_subset_right) mP.1
      rw [← same,size] at even
      omega
    by_cases bSmall : B.card ≤ 4
    · exact smallerAxis mB bSmall bEven
    by_cases dSmall : D.card ≤ 4
    · exact smallerAxis mD dSmall dEven
    have each {T : Finset (Fin 12)} (mT : minimalWinner w q T) (tSize : T.card = 6) :
        2 ≤ (P ∩ T).card := by
      have sum := card_union_add_card_inter P T
      have cost := minimum P T mP mT
      unfold carrierCost at cost
      omega
    have b := each mB (by omega)
    have d := each mD (by omega)
    have h := partition P
    omega
  by_cases aThree : A.card = 3
  · exact triple mA aThree (by omega) (by omega)
  by_cases cThree : C.card = 3
  · exact triple mC cThree (by omega) (by omega)
  have aFour : A.card = 4 := by omega
  have cFour : C.card = 4 := by omega
  have bOdd : B.card % 2 = 1 := by omega
  have dOdd : D.card % 2 = 1 := by omega
  have noThree {T : Finset (Fin 12)} (mT : minimalWinner w q T)
      (tSize : T.card = 3) : False := by
    have sum := card_union_add_card_inter T A
    have cost := minimum T A mT mA
    unfold carrierCost at cost
    have lower : 3 ≤ (T ∩ A).card := by omega
    have intersection : T ∩ A = T := eq_of_subset_of_card_le inter_subset_left (by omega)
    have eq := minimal_same_of_subset mA (intersection ▸ inter_subset_right) mT.1
    have h := congrArg Finset.card eq
    omega
  have bLarge : 5 ≤ B.card := by have h := anchorMin mB; by_contra! b; exact noThree mB (by omega)
  have dLarge : 5 ≤ D.card := by have h := anchorMin mD; by_contra! d; exact noThree mD (by omega)
  have orient {B D : Finset (Fin 12)} (core : B ∩ D = ∅) (cover : B ∪ D = univ)
      (bSize : B.card = 5) (dSize : D.card = 7)
      (mB : minimalWinner w q B) (mD : minimalWinner w q D) : False := by
    have side (i : Fin 12) : (i ∈ B ∧ i ∉ D) ∨ (i ∈ D ∧ i ∉ B) := by
      rcases mem_union.mp (cover.symm ▸ mem_univ i) with b | d
      · exact Or.inl ⟨b,fun d => notMem_empty i (core ▸ mem_inter.mpr ⟨b,d⟩)⟩
      · exact Or.inr ⟨d,fun b => notMem_empty i (core ▸ mem_inter.mpr ⟨b,d⟩)⟩
    rcases side t with ⟨tB,tD⟩ | ⟨tD,tB⟩ <;> rcases side x with ⟨xB,xD⟩ | ⟨xD,xB⟩
    · exact complementary_twelve_same_side_gains rows complete bound mA mB mC mD
        core cover meet tB xB tx aFour cFour (by omega) (by omega) minimum
    · exact complementary_twelve_split_gains rows complete bound mA mB mC mD
        core cover meet tB tD xD xB aFour cFour bSize minimum
    · exact complementary_twelve_split_gains rows complete bound mA mB mC mD
        core cover (by simpa only [pair_comm] using meet) xB xD tD tB aFour cFour bSize minimum
    · exact complementary_twelve_same_side_gains rows complete bound mA mD mC mB
        (by rwa [inter_comm D B]) (by rwa [union_comm D B]) meet tD xD tx
        aFour cFour (by omega) (by omega) minimum
  by_cases bSmall : B.card = 5
  · exact orient core cover bSmall (by omega) mB mD
  · exact orient (by rwa [inter_comm D B]) (by rwa [union_comm D B]) (by omega) (by omega) mD mB

end D5.S3.Combinatorics.Polycubes.ThresholdTwelveAxisRows
