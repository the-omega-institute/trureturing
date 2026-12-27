/- GID: D5/S3/Combinatorics/Polycubes/ThresholdThirteenAxisRows
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/ThresholdThirteenAxisRows
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Data.Finset.Card]
   utility: none
   digest: Covering anchors with one common axis exclude two gained intersection axes at thirteen axes. -/

import D5.S3.Combinatorics.Polycubes.ThresholdCoveringExchanges

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.ThresholdThirteenAxisRows

open Finset
open IntervalThresholdObstruction ThresholdPairCarriers IntervalRowFiber ThresholdComplementRows
open ThresholdCoveringExchanges

private theorem thirteen_split_gains {n : ℕ}
    {w : Fin 13 → ℕ} {q : ℕ}
    (rows : Fin (n+1) → Finset (Fin 13))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    {A B C D : Finset (Fin 13)} {g t x : Fin 13}
    (mA : minimalWinner w q A) (mB : minimalWinner w q B)
    (mC : minimalWinner w q C) (mD : minimalWinner w q D)
    (core : B ∩ D = {g}) (cover : B ∪ D = univ) (meet : A ∩ C = {g,t,x})
    (tB : t ∈ B) (tD : t ∉ D) (xD : x ∈ D) (xB : x ∉ B)
    (aSize : A.card = 5) (cSize : C.card = 5) (bSize : B.card = 6)
    (minimum : ∀ U V, minimalWinner w q U → minimalWinner w q V → 16 ≤ carrierCost 3 U V) :
    False := by
  classical
  have bd : B ≠ D := fun e => tD (e ▸ tB)
  have tx : t ≠ x := fun e => xB (e ▸ tB)
  obtain ⟨gB,gD⟩ := mem_inter.mp (core.symm ▸ mem_singleton_self g)
  have gt : g ≠ t := fun e => tD (e ▸ gD)
  have gx : g ≠ x := fun e => xB (e ▸ gB)
  obtain ⟨gA,gC⟩ := mem_inter.mp (meet.symm ▸ mem_insert_self g {t,x})
  obtain ⟨tA,tC⟩ := mem_inter.mp (meet.symm ▸ mem_insert_of_mem (mem_insert_self t {x}))
  obtain ⟨xA,xC⟩ := mem_inter.mp (meet.symm ▸ mem_insert_of_mem
    (mem_insert_of_mem (mem_singleton_self x)))
  have privatePart {P : Finset (Fin 13)} (sizeP : P.card = 5) (mP : minimalWinner w q P) :
      ∃ i ∈ P, i ∈ B ∧ i ≠ t ∧ i ≠ g := by
    by_contra! absent
    have sub : B ∩ P ⊆ {g,t} := by
      intro i h
      obtain ⟨ib,ip⟩ := mem_inter.mp h
      by_cases it : i = t
      · exact it.symm ▸ mem_insert_of_mem (mem_singleton_self t)
      · exact (absent i ip ib it).symm ▸ mem_insert_self g {t}
    have hi := card_le_card sub
    rw [card_pair gt] at hi
    have count := card_union_add_card_inter B P
    have low := minimum B P mB mP
    unfold carrierCost at low
    omega
  obtain ⟨a,aA,aB,at',ag⟩ := privatePart aSize mA
  obtain ⟨c,cC,cB,ct',cg⟩ := privatePart cSize mC
  have aC : a ∉ C := fun h => (mem_insert.mp (meet ▸ mem_inter.mpr ⟨aA,h⟩)).elim ag
    (fun h => (mem_insert.mp h).elim at' (fun u => xB ((show a = x from mem_singleton.mp u) ▸ aB)))
  have cA : c ∉ A := fun h => (mem_insert.mp (meet ▸ mem_inter.mpr ⟨h,cC⟩)).elim cg
    (fun h => (mem_insert.mp h).elim ct' (fun u => xB ((show c = x from mem_singleton.mp u) ▸ cB)))
  have inside {S T : Finset (Fin 13)} {i : Fin 13}
      (iB : i ∈ B) (iT : i ∈ T) (iS : i ∉ S) : ¬ towardComplement B S T :=
    fun h => iS (mem_inter.mp (h.1 (mem_inter.mpr ⟨iT,iB⟩))).1
  have outside {S T : Finset (Fin 13)} {i : Fin 13}
      (iB : i ∉ B) (iS : i ∈ S) (iT : i ∉ T) : ¬ towardComplement B S T :=
    fun h => iT (mem_sdiff.mp (h.2 (mem_sdiff.mpr ⟨iS,iB⟩))).1
  have close {W : Finset (Fin 13)} (mW : minimalWinner w q W) (gW : g ∈ W)
      (aw : ¬ towardComplement B A W) (wa : ¬ towardComplement B W A)
      (cw : ¬ towardComplement B C W) (wc : ¬ towardComplement B W C) : False := by
    have ac := inside cB cC cA
    have ca := inside aB aA aC
    apply covering_anchors_avoid_three_incomparable rows complete bound mB mD cover bd ![A,C,W]
    · intro i
      fin_cases i <;> first | exact mA | exact mC | exact mW
    · rw [core]
      intro i
      fin_cases i <;> apply singleton_subset_iff.mpr <;> first | exact gA | exact gC | exact gW
    · intro i j ne
      fin_cases i <;> fin_cases j <;> first
      | exact (ne rfl).elim | exact ac | exact ca | exact aw | exact wa | exact cw | exact wc
  have replace {S : Finset (Fin 13)} {i j : Fin 13}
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
    have hasCore : g ∈ W := by
      by_contra lack
      have inc : W ∩ D ⊆ {x} := by
        intro j hj
        obtain ⟨jW,jOther⟩ := mem_inter.mp hj
        rcases mem_insert.mp (sub jW) with rfl | old
        · exact mem_singleton_self _
        have eq := mem_singleton.mp (core ▸ mem_inter.mpr ⟨mem_of_mem_erase old,jOther⟩)
        exact (lack (eq ▸ jW)).elim
      have inter := card_le_card inc
      rw [card_singleton] at inter
      have proper : W ∪ D ⊂ univ := Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,fun eq =>
        notMem_union.mpr ⟨noT,tD⟩ (eq.symm ▸ mem_univ t)⟩
      have su := card_lt_card proper
      rw [card_univ,Fintype.card_fin] at su
      have low := minimum W D mW mD
      unfold carrierCost at low
      omega
    have wSize : W.card ≤ 6 := by
      have count := card_le_card sub
      rw [card_insert_of_notMem (fun h => xB (mem_of_mem_erase h)),card_erase_of_mem tB,bSize] at count
      omega
    have fresh {P Q : Finset (Fin 13)} (mP : minimalWinner w q P) (sizeP : P.card = 5)
        (meet' : P ∩ Q = {g,t,x}) : ∃ u ∈ W, u ∈ P ∧ u ∉ Q ∧ u ∈ B := by
      by_contra! h
      have inc : W ∩ P ⊆ {g,x} := by
        intro i hi
        obtain ⟨iW,iP⟩ := mem_inter.mp hi
        rcases mem_insert.mp (sub iW) with rfl | fromB
        · exact mem_insert_of_mem (mem_singleton_self _)
        have iB := mem_of_mem_erase fromB
        have iQ := Classical.not_not.mp (fun iQ => h i iW iP iQ iB)
        rcases mem_insert.mp (meet' ▸ mem_inter.mpr ⟨iP,iQ⟩) with rfl | rest
        · exact mem_insert_self _ _
        rcases mem_insert.mp rest with rfl | rx
        · exact (noT iW).elim
        · exact mem_insert_of_mem rx
      have inter := card_le_card inc
      rw [card_pair gx] at inter
      have count := card_union_add_card_inter W P
      have low := minimum W P mW mP
      unfold carrierCost at low
      omega
    obtain ⟨u,uW,uA,uC,uB⟩ := fresh mA aSize meet
    obtain ⟨v,vW,vC,vA,vB⟩ := fresh mC cSize (by rwa [inter_comm C A])
    exact close mW hasCore (inside vB vW vA) (inside tB tA noT)
      (inside uB uW uC) (inside tB tC noT)
  · obtain ⟨W,sub,mW⟩ := minimal_inside (replace xD tD ge mD)
    have noX : x ∉ W := fun h => by simpa [tx.symm] using sub h
    have hasCore : g ∈ W := by
      by_contra lack
      have inc : W ∩ B ⊆ {t} := by
        intro j hj
        obtain ⟨jW,jOther⟩ := mem_inter.mp hj
        rcases mem_insert.mp (sub jW) with rfl | old
        · exact mem_singleton_self _
        have eq := mem_singleton.mp ((by simpa only [inter_comm D B] using core : D ∩ B = {g}) ▸ mem_inter.mpr ⟨mem_of_mem_erase old,jOther⟩)
        exact (lack (eq ▸ jW)).elim
      have inter := card_le_card inc
      rw [card_singleton] at inter
      have proper : W ∪ B ⊂ univ := Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,fun eq =>
        notMem_union.mpr ⟨noX,xB⟩ (eq.symm ▸ mem_univ x)⟩
      have su := card_lt_card proper
      rw [card_univ,Fintype.card_fin] at su
      have low := minimum W B mW mB
      unfold carrierCost at low
      omega
    have noPrivate {i : Fin 13} (iB : i ∈ B) (it : i ≠ t) (iG : i ≠ g) : i ∉ W := by
      intro h
      have iD := mem_of_mem_erase ((mem_insert.mp (sub h)).resolve_left it)
      exact iG (mem_singleton.mp (core ▸ mem_inter.mpr ⟨iB,iD⟩))
    exact close mW hasCore (outside xB xA noX) (inside aB aA (noPrivate aB at' ag))
      (outside xB xC noX) (inside cB cC (noPrivate cB ct' cg))

private theorem thirteen_same_side_gains {n : ℕ}
    {w : Fin 13 → ℕ} {q : ℕ}
    (rows : Fin (n+1) → Finset (Fin 13))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    {A B C D : Finset (Fin 13)} {g t x : Fin 13}
    (mA : minimalWinner w q A) (mB : minimalWinner w q B)
    (mC : minimalWinner w q C) (mD : minimalWinner w q D)
    (core : B ∩ D = {g}) (cover : B ∪ D = univ) (meet : A ∩ C = {g,t,x})
    (tB : t ∈ B) (xB : x ∈ B) (tx : t ≠ x) (gt : g ≠ t) (gx : g ≠ x)
    (aSize : A.card = 5) (cSize : C.card = 5) (bEven : B.card % 2 = 0) (dLarge : 6 ≤ D.card)
    (minimum : ∀ U V, minimalWinner w q U → minimalWinner w q V → 16 ≤ carrierCost 3 U V) :
    False := by
  classical
  have gB : g ∈ B := (mem_inter.mp (core.symm ▸ mem_singleton_self g)).1
  have tD : t ∉ D := fun h => gt (mem_singleton.mp (core ▸ mem_inter.mpr ⟨tB,h⟩)).symm
  have sharedOnB : ({g,t,x} : Finset (Fin 13)) ⊆ B :=
    insert_subset_iff.mpr ⟨gB,insert_subset_iff.mpr ⟨tB,singleton_subset_iff.mpr xB⟩⟩
  have meetSize : (A ∩ C).card = 3 := by
    rw [meet,card_insert_of_notMem (by simp [gt,gx]),card_pair tx]
  have aParts := card_sdiff_add_card_inter A C
  have cParts := card_sdiff_add_card_inter C A
  rw [inter_comm C A,meetSize] at cParts
  have oneSide : A ∩ C ⊆ B := meet ▸ sharedOnB
  have achievable : carrierCost 3 A C = 16 := by
    have pair := card_union_add_card_inter A C
    unfold carrierCost
    omega
  have bd : B ≠ D := fun e => tD (e ▸ tB)
  have core' : B ∩ D ⊆ A ∩ C := by rw [core,meet]; exact singleton_subset_iff.mpr (mem_insert_self _ _)
  have outside {P Q : Finset (Fin 13)} (side : P ∩ Q ⊆ B) (sz : P.card = 5)
      (mP : minimalWinner w q P) : ((P \ Q) \ B).Nonempty := by
    by_contra! empty
    have sub : P ⊆ B := by
      intro i hi
      by_contra iB
      have iQ : i ∉ Q := fun iQ => iB (side (mem_inter.mpr ⟨hi,iQ⟩))
      exact notMem_empty i (empty ▸ mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hi,iQ⟩,iB⟩)
    have eq := minimal_same_of_subset mB sub mP.1
    have equal := congrArg Finset.card eq
    have win : B.card = 5 := by omega
    omega
  have pure {P Q : Finset (Fin 13)} (mP : minimalWinner w q P) (mQ : minimalWinner w q Q)
      (meet : P ∩ Q = {g,t,x}) (pPr : (P \ Q).card = 2) (cost : carrierCost 3 P Q = 16)
      (pure : ¬ ((P \ Q) ∩ B).Nonempty) (qOut : ((Q \ P) \ B).Nonempty) : False := by
    have oneSide : P ∩ Q ⊆ B := meet ▸ sharedOnB
    have core' : B ∩ D ⊆ P ∩ Q := by rw [core,meet]; exact singleton_subset_iff.mpr (mem_insert_self _ _)
    have face : P ∩ B = {g,t,x} := by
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
        have sub : D ⊆ insert g ((P \ B) ∪ (Q \ B)) := by
          intro i iD
          by_cases ig : i = g
          · exact mem_insert.mpr (Or.inl ig)
          have iB : i ∉ B := fun h => ig (mem_singleton.mp (core ▸ mem_inter.mpr ⟨h,iD⟩))
          by_cases iP : i ∈ P
          · exact mem_insert_of_mem (mem_union_left _ (mem_sdiff.mpr ⟨iP,iB⟩))
          · exact mem_insert_of_mem (mem_union_right _ (mem_sdiff.mpr ⟨all i iD iB iP,iB⟩))
        have lo := card_le_card sub
        have up := card_union_le (P \ B) (Q \ B)
        have outer := card_insert_le g ((P \ B) ∪ (Q \ B))
        rw [pEq] at lo up outer
        rw [pPr,one] at up
        omega
      obtain ⟨d, dD, _, dP, dQ⟩ := missing
      exact single_outside_axis_exchange_with_shared_core_excluded (r := 3) rows complete bound
        mP mB mQ mD core cover (t := t)
        (mem_insert_of_mem (mem_insert_self _ _))
        (fun ht => gt (mem_singleton.mp ht).symm)
        meet face (singleton_subset_iff.mpr (mem_insert_self _ _)) hz dD dP dQ
        (fun _ U V mU mV => by simpa using minimum U V mU mV)
  have ao := outside oneSide aSize mA
  have co := outside (Q := A) (by simpa only [inter_comm C A] using oneSide) cSize mC
  by_cases ai : ((A \ C) ∩ B).Nonempty
  · by_cases ci : ((C \ A) ∩ B).Nonempty
    · exact crossing_pairs_excluded_on_shared_anchor rows complete bound mA mB mC mD core' cover bd
        (by decide) oneSide ai ao ci co achievable minimum
    · exact pure mC mA (by rwa [inter_comm C A]) (by omega)
        (by simpa only [carrierCost,inter_comm C A,union_comm C A] using achievable) ci ao
  · exact pure mA mC meet (by omega) achievable ai co

theorem thirteen_axis_four_private_axes_excluded {n : ℕ}
    {w : Fin 13 → ℕ} {q : ℕ}
    (rows : Fin (n+1) → Finset (Fin 13))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    {A B C D : Finset (Fin 13)} {g t x : Fin 13}
    (mA : minimalWinner w q A) (mB : minimalWinner w q B)
    (mC : minimalWinner w q C) (mD : minimalWinner w q D)
    (core : B ∩ D = {g}) (cover : B ∪ D = univ) (meet : A ∩ C = {g,t,x})
    (gt : g ≠ t) (gx : g ≠ x) (tx : t ≠ x)
    (total : A.card + C.card = 10) (bOpp : B.card % 2 ≠ A.card % 2)
    (minimum : ∀ U V, minimalWinner w q U → minimalWinner w q V → 16 ≤ carrierCost 3 U V) :
    False := by
  classical
  obtain ⟨gB,gD⟩ := mem_inter.mp (core.symm ▸ mem_singleton_self g)
  have gA := (mem_inter.mp (meet.symm ▸ mem_insert_self g ({t,x} : Finset (Fin 13)))).1
  have gC := (mem_inter.mp (meet.symm ▸ mem_insert_self g ({t,x} : Finset (Fin 13)))).2
  have anchorTotal : B.card + D.card = 14 := by
    have h := card_union_add_card_inter B D
    rw [core,cover,card_singleton,card_univ,Fintype.card_fin] at h
    omega
  have anchorMin {T : Finset (Fin 13)} (mT : minimalWinner w q T) : 4 ≤ T.card := by
    have low := minimum T T mT mT
    simp [carrierCost] at low
    omega
  have sizeA := anchorMin mA
  have sizeC := anchorMin mC
  have sizeB := anchorMin mB
  have sizeD := anchorMin mD
  have small {P : Finset (Fin 13)} (mP : minimalWinner w q P) (gP : g ∈ P) (sz : P.card = 4)
      (bOdd : B.card % 2 = 1) (dOdd : D.card % 2 = 1) : False := by
    have noFive {T : Finset (Fin 13)} (mT : minimalWinner w q T) (tSize : T.card = 5) : False := by
      have count := card_union_add_card_inter P T
      have low := minimum P T mP mT
      unfold carrierCost at low
      have inter : 4 ≤ (P ∩ T).card := by omega
      have eq : P ∩ T = P := eq_of_subset_of_card_le inter_subset_left (by omega)
      have equal := minimal_same_of_subset mT (eq ▸ inter_subset_right) mP.1
      rw [← equal,sz] at tSize
      omega
    have bLarge : 7 ≤ B.card := by by_contra! h; exact noFive mB (by omega)
    have dLarge : 7 ≤ D.card := by by_contra! h; exact noFive mD (by omega)
    have many {T : Finset (Fin 13)} (mT : minimalWinner w q T) (tSize : T.card = 7) : 3 ≤ (P ∩ T).card := by
      have count := card_union_add_card_inter P T
      have low := minimum P T mP mT
      unfold carrierCost at low
      omega
    have nB := many mB (by omega)
    have nD := many mD (by omega)
    have all : (P ∩ B) ∪ (P ∩ D) = P := by rw [← inter_union_distrib_left,cover,inter_univ]
    have shared : (P ∩ B) ∩ (P ∩ D) = {g} := by
      ext i
      rw [mem_inter,mem_inter,mem_inter]
      constructor
      · intro h
        exact core ▸ mem_inter.mpr ⟨h.1.2,h.2.2⟩
      · intro h
        have eq := mem_singleton.mp h
        exact eq.symm ▸ ⟨⟨gP,gB⟩,⟨gP,gD⟩⟩
    have count := card_union_add_card_inter (P ∩ B) (P ∩ D)
    rw [all,shared,card_singleton,sz] at count
    omega
  by_cases aFour : A.card = 4
  · exact small mA gA aFour (by omega) (by omega)
  by_cases cFour : C.card = 4
  · exact small mC gC cFour (by omega) (by omega)
  have aFive : A.card = 5 := by omega
  have cFive : C.card = 5 := by omega
  have bEven : B.card % 2 = 0 := by omega
  have dEven : D.card % 2 = 0 := by omega
  have notFour {T : Finset (Fin 13)} (mT : minimalWinner w q T) (sz : T.card = 4) : False := by
    have count := card_union_add_card_inter T A
    have low := minimum T A mT mA
    unfold carrierCost at low
    have many : 4 ≤ (T ∩ A).card := by omega
    have eq : T ∩ A = T := eq_of_subset_of_card_le inter_subset_left (by omega)
    have sound := minimal_same_of_subset mA (eq ▸ inter_subset_right) mT.1
    rw [sound,aFive] at sz
    omega
  have bLarge : 6 ≤ B.card := by by_contra! h; exact notFour mB (by omega)
  have dLarge : 6 ≤ D.card := by by_contra! h; exact notFour mD (by omega)
  have orient {B D : Finset (Fin 13)} (core : B ∩ D = {g}) (cover : B ∪ D = univ)
      (bSize : B.card = 6) (dSize : D.card = 8) (mB : minimalWinner w q B) (mD : minimalWinner w q D) :
      False := by
    have side {i : Fin 13} (gi : g ≠ i) : (i ∈ B ∧ i ∉ D) ∨ (i ∈ D ∧ i ∉ B) := by
      rcases mem_union.mp (cover.symm ▸ mem_univ i) with ib | id
      · exact Or.inl ⟨ib,fun id => gi (mem_singleton.mp (core ▸ mem_inter.mpr ⟨ib,id⟩)).symm⟩
      · exact Or.inr ⟨id,fun ib => gi (mem_singleton.mp (core ▸ mem_inter.mpr ⟨ib,id⟩)).symm⟩
    rcases side gt with ⟨tB,tD⟩ | ⟨tD,tB⟩ <;> rcases side gx with ⟨xB,xD⟩ | ⟨xD,xB⟩
    · exact thirteen_same_side_gains rows complete bound mA mB mC mD core cover meet
        tB xB tx gt gx aFive cFive (by omega) (by omega) minimum
    · exact thirteen_split_gains rows complete bound mA mB mC mD core cover meet
        tB tD xD xB aFive cFive bSize minimum
    · have swapped : A ∩ C = {g,x,t} := by
        rw [meet]
        ext i
        simp [or_comm]
      exact thirteen_split_gains rows complete bound mA mB mC mD core cover swapped
        xB xD tD tB aFive cFive bSize minimum
    · exact thirteen_same_side_gains rows complete bound mA mD mC mB (by rwa [inter_comm D B])
        (by rwa [union_comm D B]) meet tD xD tx gt gx aFive cFive (by omega) (by omega) minimum
  by_cases smallB : B.card = 6
  · exact orient core cover smallB (by omega) mB mD
  · exact orient (by rwa [inter_comm D B]) (by rwa [union_comm D B]) (by omega) (by omega) mD mB

end D5.S3.Combinatorics.Polycubes.ThresholdThirteenAxisRows
