/- GID: D5/S3/Combinatorics/Polycubes/ThresholdEightSingleAxis
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/ThresholdEightSingleAxis
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Data.Finset.Card]
   utility: none
   digest: Threshold exchanges exclude tied covers with one shared axis. -/

import D5.S3.Combinatorics.Polycubes.ThresholdComplementRows

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.ThresholdEightSingleAxis

open Finset
open IntervalThresholdObstruction IntervalRowFiber ThresholdPairCarriers ThresholdComplementRows

private theorem not_comparable_of_same_side_exchange {k : ℕ}
    {B S T : Finset (Fin k)} {a b : Fin k}
    (as : a ∈ S) (at' : a ∉ T) (bt : b ∈ T) (bs : b ∉ S)
    (same : a ∈ B ↔ b ∈ B) :
    ¬ towardComplement B S T ∧ ¬ towardComplement B T S := by
  by_cases aB : a ∈ B
  · have bB := same.mp aB
    exact ⟨fun h => bs (mem_inter.mp (h.1 (mem_inter.mpr ⟨bt,bB⟩))).1,
      fun h => at' (mem_inter.mp (h.1 (mem_inter.mpr ⟨as,aB⟩))).1⟩
  · have bB : b ∉ B := fun h => aB (same.mpr h)
    exact ⟨fun h => at' (mem_sdiff.mp (h.2 (mem_sdiff.mpr ⟨as,aB⟩))).1,
      fun h => bs (mem_sdiff.mp (h.2 (mem_sdiff.mpr ⟨bt,bB⟩))).1⟩

private theorem winning_cross_exchange_keeps_inserted_and_shared {k r : ℕ}
    {w : Fin k → ℕ} {q : ℕ} {A C : Finset (Fin k)} {a c : Fin k}
    (mC : minimalWinner w q C)
    (aA : a ∈ A) (aC : a ∉ C) (cC : c ∈ C) (cA : c ∉ A)
    (total : A.card + C.card = 10) (sizeI : (A ∩ C).card = 2)
    (radius : 1 ≤ r)
    (minimum : ∀ S T, minimalWinner w q S → minimalWinner w q T →
      2*r+8 ≤ carrierCost r S T)
    (cross : winning w q (insert c (A.erase a))) :
    ∃ W ⊆ insert c (A.erase a), minimalWinner w q W ∧ insert c (A ∩ C) ⊆ W := by
  classical
  let V := insert c (A.erase a)
  have sizeV : V.card = A.card := by
    dsimp [V]
    rw [card_insert_of_notMem (fun h => cA (mem_of_mem_erase h)),card_erase_of_mem aA]
    have nonempty := card_pos.mpr ⟨a,aA⟩
    omega
  have shared : V ∩ C = insert c (A ∩ C) := by
    dsimp [V]
    rw [insert_inter_of_mem cC,erase_inter,erase_eq_of_notMem (fun h => aC (mem_inter.mp h).2)]
  have sharedSize : (V ∩ C).card = 3 := by
    rw [shared,card_insert_of_notMem (fun h => cA (mem_inter.mp h).1),sizeI]
  obtain ⟨W,sub,mW⟩ := minimal_inside cross
  have sharedW : V ∩ C ⊆ W := by
    by_cases eq : W = V
    · exact eq.symm ▸ inter_subset_left
    have small : W.card < A.card := by
      have h : W.card < V.card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,eq⟩)
      omega
    have wc := minimum W C mW mC
    have contained : W ∩ C ⊆ V ∩ C := inter_subset_inter sub Subset.rfl
    have interCard : (W ∩ C).card ≤ (V ∩ C).card := card_le_card contained
    have exactSize : (W ∩ C).card = 3 := by
      by_contra! diff
      have atMost : (W ∩ C).card ≤ 2 := by omega
      have fee := Nat.mul_le_mul_left (r-1) atMost
      have relation := card_union_add_card_inter W C
      unfold carrierCost at wc
      have e : r * (W ∩ C).card = (r-1) * (W ∩ C).card + (W ∩ C).card := by
        calc
          _ = ((r-1)+1) * (W ∩ C).card := by rw [Nat.sub_add_cancel radius]
          _ = _ := by rw [Nat.add_mul,Nat.one_mul]
      rw [e] at wc
      have maxFee : (r-1) * 2 + 2 = 2 * r := by omega
      omega
    exact (eq_of_subset_of_card_le contained (by omega)).symm ▸ inter_subset_left
  exact ⟨W,sub,mW,shared ▸ sharedW⟩

private theorem winning_cross_exchange_obstructed {k n r : ℕ}
    {w : Fin k → ℕ} {q : ℕ}
    (rows : Fin (n+1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    {A B C D : Finset (Fin k)} {a c : Fin k}
    (mA : minimalWinner w q A) (mB : minimalWinner w q B)
    (mC : minimalWinner w q C) (mD : minimalWinner w q D)
    (core : B ∩ D ⊆ A ∩ C) (cover : B ∪ D = univ) (bd : B ≠ D)
    (aA : a ∈ A) (aC : a ∉ C) (cC : c ∈ C) (cA : c ∉ A)
    (same : a ∈ B ↔ c ∈ B)
    (total : A.card + C.card = 10) (sizeI : (A ∩ C).card = 2)
    (radius : 1 ≤ r)
    (matched : ∀ W ⊆ insert c (A.erase a), minimalWinner w q W →
      ∃ z ∈ W, z ∉ C ∧ ∃ y ∈ C.erase c \ A, z ∈ B ↔ y ∈ B)
    (minimum : ∀ S T, minimalWinner w q S → minimalWinner w q T →
      2*r+8 ≤ carrierCost r S T)
    (cross : winning w q (insert c (A.erase a))) : False := by
  classical
  obtain ⟨W,sub,mW,common⟩ := winning_cross_exchange_keeps_inserted_and_shared
    mC aA aC cC cA total sizeI radius minimum cross
  have cW : c ∈ W := common (mem_insert_self _ _)
  have aW : a ∉ W := by
    have ac : a ≠ c := fun e => aC (e ▸ cC)
    exact fun h => (show a ∉ insert c (A.erase a) by simp [ac]) (sub h)
  have kW : B ∩ D ⊆ W := core.trans ((subset_insert _ _).trans common)
  obtain ⟨z,zW,zC,y,hy,zy⟩ := matched W sub mW
  have yC := mem_of_mem_erase (mem_sdiff.mp hy).1
  have yW : y ∉ W := by
    intro h
    rcases mem_insert.mp (sub h) with eq | inside
    · exact (mem_erase.mp (mem_sdiff.mp hy).1).1 eq
    · exact (mem_sdiff.mp hy).2 (mem_of_mem_erase inside)
  have ac := not_comparable_of_same_side_exchange aA aC cC cA same
  have aw := not_comparable_of_same_side_exchange aA aW cW cA same
  have wc := not_comparable_of_same_side_exchange zW zC yC yW zy
  apply covering_anchors_avoid_three_incomparable rows complete bound mB mD cover bd ![A,C,W]
  · intro i
    fin_cases i <;> first | exact mA | exact mC | exact mW
  · intro i
    fin_cases i <;> first | exact core.trans inter_subset_left | exact core.trans inter_subset_right | exact kW
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first
    | exact (hij rfl).elim
    | exact ac.1 | exact ac.2 | exact aw.1 | exact aw.2 | exact wc.1 | exact wc.2

private theorem wide_pair_crossing_excluded_on_shared_anchor {k n r : ℕ}
    {w : Fin k → ℕ} {q : ℕ}
    (rows : Fin (n+1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    {A B C D : Finset (Fin k)}
    (mA : minimalWinner w q A) (mB : minimalWinner w q B)
    (mC : minimalWinner w q C) (mD : minimalWinner w q D)
    (core : B ∩ D ⊆ A ∩ C) (cover : B ∪ D = univ) (bd : B ≠ D)
    (total : A.card + C.card = 10) (sizeI : (A ∩ C).card = 2)
    (radius : 1 ≤ r) (onB : A ∩ C ⊆ B)
    (insideA : ((A \ C) ∩ B).Nonempty) (outsideA : ((A \ C) \ B).Nonempty)
    (insideC : ((C \ A) ∩ B).Nonempty) (outsideC : ((C \ A) \ B).Nonempty)
    (minimum : ∀ S T, minimalWinner w q S → minimalWinner w q T →
      2*r+8 ≤ carrierCost r S T) : False := by
  classical
  obtain ⟨a,ha⟩ := insideA
  obtain ⟨c,hc⟩ := insideC
  obtain ⟨aa,aB⟩ := mem_inter.mp ha
  obtain ⟨cc,cB⟩ := mem_inter.mp hc
  obtain ⟨aA,aC⟩ := mem_sdiff.mp aa
  obtain ⟨cC,cA⟩ := mem_sdiff.mp cc
  have matched {S T : Finset (Fin k)} {s t : Fin k}
      (sS : s ∈ S) (sB : s ∈ B) (tB : t ∈ B) (tS : t ∉ S)
      (inB : S ∩ T ⊆ B) (outside : ((T \ S) \ B).Nonempty)
      (W : Finset (Fin k)) (sub : W ⊆ insert t (S.erase s)) (win : minimalWinner w q W) :
      ∃ z ∈ W, z ∉ T ∧ ∃ y ∈ T.erase t \ S, z ∈ B ↔ y ∈ B := by
    have st : s ≠ t := fun eq => tS (eq ▸ sS)
    obtain ⟨z,zW,zB⟩ : ∃ z ∈ W, z ∉ B := by
      by_contra! only
      have eq := minimal_same_of_subset mB (show W ⊆ B from only) win.1
      have found := sub (eq.symm ▸ sB)
      exact (show s ∉ insert t (S.erase s) by simp [st]) found
    have zS := mem_of_mem_erase ((mem_insert.mp (sub zW)).resolve_left (fun eq => zB (eq.symm ▸ tB)))
    have zT : z ∉ T := fun tz => zB (inB (mem_inter.mpr ⟨zS,tz⟩))
    obtain ⟨y,hy⟩ := outside
    obtain ⟨yTS,yB⟩ := mem_sdiff.mp hy
    obtain ⟨yT,yS⟩ := mem_sdiff.mp yTS
    exact ⟨z,zW,zT,y,mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun eq => yB (eq.symm ▸ tB),yT⟩,yS⟩,
      iff_of_false zB yB⟩
  by_cases exchange : winning w q (insert c (A.erase a))
  · exact winning_cross_exchange_obstructed rows complete bound mA mB mC mD core cover bd aA aC cC cA
      (iff_of_true aB cB) total sizeI radius (matched aA aB cB cA onB outsideC) minimum exchange
  · apply winning_cross_exchange_obstructed rows complete bound mC mB mA mD
      (by simpa only [inter_comm C A]) cover bd cC cA aA aC
      (iff_of_true cB aB) (by omega) (by rwa [inter_comm]) radius
      (matched cC cB aB aC (by simpa only [inter_comm C A]) outsideA) minimum
    unfold winning at exchange ⊢
    rw [sum_insert (fun h => cA (mem_of_mem_erase h))] at exchange
    rw [sum_insert (fun h => aC (mem_of_mem_erase h))]
    have sumA := sum_erase_add A w aA
    have sumC := sum_erase_add C w cC
    have winA : q ≤ ∑ x ∈ A, w x := mA.1
    have winC : q ≤ ∑ x ∈ C, w x := mC.1
    omega

private theorem two_winning_cross_exchanges_impossible {k n r : ℕ}
    {w : Fin k → ℕ} {q : ℕ}
    (rows : Fin (n+1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    {A B C D : Finset (Fin k)} {a c d : Fin k}
    (mA : minimalWinner w q A) (mB : minimalWinner w q B)
    (mC : minimalWinner w q C) (mD : minimalWinner w q D)
    (core : B ∩ D ⊆ A ∩ C) (cover : B ∪ D = univ) (bd : B ≠ D)
    (aA : a ∈ A) (aC : a ∉ C) (cC : c ∈ C) (cA : c ∉ A)
    (dC : d ∈ C) (dA : d ∉ A) (cd : c ≠ d)
    (acSide : a ∈ B ↔ c ∈ B) (adSide : a ∈ B ↔ d ∈ B)
    (total : A.card + C.card = 10) (sizeI : (A ∩ C).card = 2)
    (radius : 1 ≤ r)
    (minimum : ∀ S T, minimalWinner w q S → minimalWinner w q T →
      2*r+8 ≤ carrierCost r S T)
    (wc : winning w q (insert c (A.erase a))) (wd : winning w q (insert d (A.erase a))) : False := by
  classical
  obtain ⟨W,inW,mW,wCommon⟩ := winning_cross_exchange_keeps_inserted_and_shared mC
    aA aC cC cA total sizeI radius minimum wc
  obtain ⟨Z,inZ,mZ,zCommon⟩ := winning_cross_exchange_keeps_inserted_and_shared mC
    aA aC dC dA total sizeI radius minimum wd
  have ac : a ≠ c := fun eq => aC (eq ▸ cC)
  have ad : a ≠ d := fun eq => aC (eq ▸ dC)
  have aW : a ∉ W := fun h => (show a ∉ insert c (A.erase a) by simp [ac]) (inW h)
  have aZ : a ∉ Z := fun h => (show a ∉ insert d (A.erase a) by simp [ad]) (inZ h)
  have cW : c ∈ W := wCommon (mem_insert_self _ _)
  have dZ : d ∈ Z := zCommon (mem_insert_self _ _)
  have cZ : c ∉ Z := fun h => (show c ∉ insert d (A.erase a) by simp [cd,cA]) (inZ h)
  have dW : d ∉ W := fun h => (show d ∉ insert c (A.erase a) by simp [cd.symm,dA]) (inW h)
  have aw := not_comparable_of_same_side_exchange aA aW cW cA acSide
  have az := not_comparable_of_same_side_exchange aA aZ dZ dA adSide
  have wz := not_comparable_of_same_side_exchange cW cZ dZ dW (acSide.symm.trans adSide)
  apply covering_anchors_avoid_three_incomparable rows complete bound mB mD cover bd ![A,W,Z]
  · intro i
    fin_cases i <;> first | exact mA | exact mW | exact mZ
  · intro i
    fin_cases i <;> first
    | exact core.trans inter_subset_left
    | exact core.trans ((subset_insert _ _).trans wCommon)
    | exact core.trans ((subset_insert _ _).trans zCommon)
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first
    | exact (hij rfl).elim
    | exact aw.1 | exact aw.2 | exact az.1 | exact az.2 | exact wz.1 | exact wz.2

private theorem wide_pair_two_private_axes_on_same_side_excluded {k n r : ℕ}
    {w : Fin k → ℕ} {q : ℕ}
    (rows : Fin (n+1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    {A B C D : Finset (Fin k)} {a b c d : Fin k}
    (mA : minimalWinner w q A) (mB : minimalWinner w q B)
    (mC : minimalWinner w q C) (mD : minimalWinner w q D)
    (core : B ∩ D ⊆ A ∩ C) (cover : B ∪ D = univ) (bd : B ≠ D)
    (aA : a ∈ A) (aC : a ∉ C) (bA : b ∈ A) (bC : b ∉ C)
    (cC : c ∈ C) (cA : c ∉ A) (dC : d ∈ C) (dA : d ∉ A)
    (ab : a ≠ b) (cd : c ≠ d)
    (abSide : a ∈ B ↔ b ∈ B) (acSide : a ∈ B ↔ c ∈ B) (adSide : a ∈ B ↔ d ∈ B)
    (total : A.card + C.card = 10) (sizeI : (A ∩ C).card = 2)
    (radius : 1 ≤ r)
    (minimum : ∀ S T, minimalWinner w q S → minimalWinner w q T →
      2*r+8 ≤ carrierCost r S T) : False := by
  classical
  have replaces {S : Finset (Fin k)} {x y : Fin k} (win : winning w q S)
      (xS : x ∈ S) (yS : y ∉ S) (better : w x ≤ w y) :
      winning w q (insert y (S.erase x)) := by
    unfold winning at win ⊢
    rw [sum_insert (fun h => yS (mem_of_mem_erase h))]
    have recovers := sum_erase_add S w xS
    omega
  have each {a b c d : Fin k}
      (aA : a ∈ A) (aC : a ∉ C) (bA : b ∈ A) (bC : b ∉ C)
      (cC : c ∈ C) (cA : c ∉ A) (dC : d ∈ C) (dA : d ∉ A)
      (ab : a ≠ b) (cd : c ≠ d)
      (abSide : a ∈ B ↔ b ∈ B) (acSide : a ∈ B ↔ c ∈ B) (adSide : a ∈ B ↔ d ∈ B)
      (wa : w a ≤ w b) (wc : w c ≤ w d) : False := by
    by_cases order : w a ≤ w c
    · exact two_winning_cross_exchanges_impossible rows complete bound mA mB mC mD core cover bd
        aA aC cC cA dC dA cd acSide adSide total sizeI radius minimum
        (replaces mA.1 aA cA order) (replaces mA.1 aA dA (order.trans wc))
    · have order' : w c ≤ w a := by omega
      exact two_winning_cross_exchanges_impossible rows complete bound mC mB mA mD
        (by simpa [inter_comm C A]) cover bd cC cA aA aC bA bC ab
        acSide.symm (acSide.symm.trans abSide) (by omega) (by rwa [inter_comm])
        radius minimum (replaces mC.1 cC aC order') (replaces mC.1 cC bC (order'.trans wa))
  by_cases wa : w a ≤ w b <;> by_cases wc : w c ≤ w d
  · exact each aA aC bA bC cC cA dC dA ab cd abSide acSide adSide wa wc
  · exact each aA aC bA bC dC dA cC cA ab cd.symm abSide adSide acSide wa (by omega)
  · exact each bA bC aA aC cC cA dC dA ab.symm cd abSide.symm
      (abSide.symm.trans acSide) (abSide.symm.trans adSide) (by omega) wc
  · exact each bA bC aA aC dC dA cC cA ab.symm cd.symm abSide.symm
      (abSide.symm.trans adSide) (abSide.symm.trans acSide) (by omega) (by omega)

private theorem wide_pair_three_against_one_outside_excluded {k n r : ℕ}
    {w : Fin k → ℕ} {q : ℕ}
    (rows : Fin (n+1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    {A B C D : Finset (Fin k)} {g t z d : Fin k}
    (mA : minimalWinner w q A) (mB : minimalWinner w q B)
    (mC : minimalWinner w q C) (mD : minimalWinner w q D)
    (core : B ∩ D = {g}) (cover : B ∪ D = univ)
    (tB : t ∈ B) (tg : t ≠ g) (meet : A ∩ C = {g,t})
    (aB : A ∩ B = {g,t}) (cOut : C \ B = {z})
    (dD : d ∈ D) (dB : d ∉ B) (dA : d ∉ A) (dC : d ∉ C)
    (minimum : ∀ S T, minimalWinner w q S → minimalWinner w q T →
      k + r ≤ carrierCost r S T) : False := by
  classical
  have gB : g ∈ B := (mem_inter.mp (core.symm ▸ mem_singleton_self g)).1
  have gD : g ∈ D := (mem_inter.mp (core.symm ▸ mem_singleton_self g)).2
  have tD : t ∉ D := fun h => tg (mem_singleton.mp (core ▸ mem_inter.mpr ⟨tB,h⟩))
  have bd : B ≠ D := fun eq => tD (eq ▸ tB)
  have tA : t ∈ A := (mem_inter.mp (meet.symm ▸ mem_insert_of_mem (mem_singleton_self t))).1
  have tC : t ∈ C := (mem_inter.mp (meet.symm ▸ mem_insert_of_mem (mem_singleton_self t))).2
  have gA : g ∈ A := (mem_inter.mp (meet.symm ▸ mem_insert_self g {t})).1
  have gC : g ∈ C := (mem_inter.mp (meet.symm ▸ mem_insert_self g {t})).2
  have loc : z ∈ C \ B := cOut.symm ▸ mem_singleton_self z
  have zC := (mem_sdiff.mp loc).1
  have zB := (mem_sdiff.mp loc).2
  have zA : z ∉ A := fun h => by
    have zz : z ∈ ({g,t} : Finset (Fin k)) := meet ▸ mem_inter.mpr ⟨h,zC⟩
    have bz := (insert_subset_iff.mpr ⟨gB,singleton_subset_iff.mpr tB⟩ : ({g,t} : Finset (Fin k)) ⊆ B) zz
    exact zB bz
  have missingInside (anchor : Finset (Fin k)) {S T : Finset (Fin k)} {i : Fin k}
      (ib : i ∈ anchor) (it : i ∈ T) (out : i ∉ S) : ¬ towardComplement anchor S T :=
    fun h => out (mem_inter.mp (h.1 (mem_inter.mpr ⟨it,ib⟩))).1
  have missingOutside (anchor : Finset (Fin k)) {S T : Finset (Fin k)} {i : Fin k}
      (ib : i ∉ anchor) (is : i ∈ S) (out : i ∉ T) : ¬ towardComplement anchor S T :=
    fun h => out (mem_sdiff.mp (h.2 (mem_sdiff.mpr ⟨is,ib⟩))).1
  obtain ⟨x,xA,xB⟩ : ∃ x ∈ A, x ∉ B := by
    by_contra! all
    have eq := minimal_same_of_subset mB all mA.1
    have aCore : A ⊆ ({g,t} : Finset (Fin k)) := by
      intro i hi
      exact aB ▸ mem_inter.mpr ⟨hi,all i hi⟩
    have bC : B ⊆ C := by
      intro i hi
      have h : i ∈ ({g,t} : Finset (Fin k)) := aCore (eq.symm ▸ hi)
      exact (mem_inter.mp (meet.symm ▸ h)).2
    exact zB ((minimal_same_of_subset mC bC mB.1).symm ▸ zC)
  have xC : x ∉ C := fun hx => by
    have h : x ∈ ({g,t} : Finset (Fin k)) := meet ▸ mem_inter.mpr ⟨xA,hx⟩
    exact xB ((insert_subset_iff.mpr ⟨gB,singleton_subset_iff.mpr tB⟩) h)
  have excluded (W : Finset (Fin k)) (mW : minimalWinner w q W) (gW : g ∈ W)
      (aw : ¬ towardComplement B A W) (wa : ¬ towardComplement B W A)
      (cw : ¬ towardComplement B C W) (wc : ¬ towardComplement B W C) : False := by
    apply covering_anchors_avoid_three_incomparable rows complete bound mB mD cover bd ![A,C,W]
    · intro i
      fin_cases i <;> first | exact mA | exact mC | exact mW
    · rw [core]
      intro i
      fin_cases i <;> apply singleton_subset_iff.mpr <;> first | exact gA | exact gC | exact gW
    · intro i j ne
      fin_cases i <;> fin_cases j <;> first
      | exact (ne rfl).elim
      | exact missingOutside B xB xA xC | exact missingOutside B zB zC zA
      | exact aw | exact wa | exact cw | exact wc
  have cost_forces_g {S W : Finset (Fin k)} (mS : minimalWinner w q S)
      (mW : minimalWinner w q W)
      (missAxis : ∃ i, i ∉ W ∪ S)
      (atMost : ((W ∩ S).erase g).card ≤ 1) : g ∈ W := by
    by_contra no
    have noBoth : g ∉ W ∩ S := fun h => no (mem_inter.mp h).1
    rw [erase_eq_of_notMem noBoth] at atMost
    obtain ⟨i,hi⟩ := missAxis
    have proper : W ∪ S ⊂ univ := Finset.ssubset_iff_subset_ne.mpr
      ⟨subset_univ _,fun h => hi (h.symm ▸ mem_univ i)⟩
    have sz := card_lt_card proper
    rw [card_univ,Fintype.card_fin] at sz
    have mul := Nat.mul_le_mul_left r atMost
    rw [Nat.mul_one] at mul
    have low := minimum W S mW mS
    unfold carrierCost at low
    omega
  let R := B \ C
  let S := D.erase d
  let T := S ∪ R
  by_cases crossed : winning w q (insert d (C.erase z))
  · obtain ⟨W,inc,mW⟩ := minimal_inside crossed
    have dW : d ∈ W := by
      by_contra lack
      have small : W ⊆ C.erase z := fun i hi => (mem_insert.mp (inc hi)).resolve_left
        (fun eq => lack (eq ▸ hi))
      exact mC.2 W (small.trans_ssubset (erase_ssubset zC)) mW.1
    have subB : ∀ i ∈ W, i ≠ d → i ∈ B := by
      intro i hi neq
      have h := (mem_insert.mp (inc hi)).resolve_left neq
      by_contra nb
      exact (mem_erase.mp h).1 (mem_singleton.mp (cOut ▸ mem_sdiff.mpr ⟨mem_of_mem_erase h,nb⟩))
    have rW : W ∩ B ⊆ C := by
      intro i hi
      obtain ⟨iW,iB⟩ := mem_inter.mp hi
      exact mem_of_mem_erase ((mem_insert.mp (inc iW)).resolve_left (fun h => dB (h ▸ iB)))
    have missing : ∃ i, i ∉ W ∪ A := by
      obtain ⟨i,hi⟩ : ∃ i ∈ B, i ∉ C := by
        by_contra! h
        exact zB ((minimal_same_of_subset mC h mB.1).symm ▸ zC)
      refine ⟨i,fun h => ?_⟩
      rcases mem_union.mp h with hiW | hiA
      · exact hi.2 (rW (mem_inter.mpr ⟨hiW,hi.1⟩))
      · have h : i ∈ ({g,t} : Finset (Fin k)) := aB ▸ mem_inter.mpr ⟨hiA,hi.1⟩
        exact hi.2 (mem_inter.mp (meet.symm ▸ h)).2
    have shared : (W ∩ A).erase g ⊆ {t} := by
      intro i hi
      have iW := (mem_inter.mp (mem_of_mem_erase hi)).1
      have iA := (mem_inter.mp (mem_of_mem_erase hi)).2
      have iB := subB i iW (fun e => dA (e ▸ iA))
      have h : i ∈ ({g,t} : Finset (Fin k)) := aB ▸ mem_inter.mpr ⟨iA,iB⟩
      exact (mem_insert.mp h).resolve_left (mem_erase.mp hi).1
    have ret := cost_forces_g mA mW missing ((card_le_card shared).trans (by simp))
    have zW : z ∉ W := fun h => by
      rcases mem_insert.mp (inc h) with eq | hz
      · exact dC (eq ▸ zC)
      · exact (mem_erase.mp hz).1 rfl
    have xW : x ∉ W := fun h => by
      rcases mem_insert.mp (inc h) with eq | h
      · exact dA (eq ▸ xA)
      · exact xC (mem_of_mem_erase h)
    exact excluded W mW ret (missingOutside B xB xA xW) (missingOutside B dB dW dA)
      (missingOutside B zB zC zW) (missingOutside B dB dW dC)
  · have dZ : d ∉ C.erase z := fun h => dC (mem_of_mem_erase h)
    have noCross : ∑ i ∈ C.erase z, w i + w d < q := by
      unfold winning at crossed
      rw [sum_insert dZ] at crossed
      omega
    have disj : Disjoint S R := by
      apply disjoint_left.mpr
      intro i iS iR
      obtain ⟨iB,iC⟩ := mem_sdiff.mp iR
      have gEq := mem_singleton.mp (core ▸ mem_inter.mpr ⟨iB,mem_of_mem_erase iS⟩)
      exact iC (gEq.symm ▸ gC)
    have bEq : (∑ i ∈ R,w i) + ∑ i ∈ C ∩ B,w i = ∑ i ∈ B,w i := by
      have h := sum_sdiff (f := w) (inter_subset_right : C ∩ B ⊆ B)
      have diff : B \ (C ∩ B) = R := by ext i; simp [R]
      rwa [diff] at h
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
    have dEq := sum_erase_add D w dD
    have winT : winning w q T := by
      have wb : q ≤ ∑ i ∈ B,w i := mB.1
      have wd : q ≤ ∑ i ∈ D,w i := mD.1
      unfold winning T
      rw [sum_union disj]
      rw [eraseZ] at noCross
      change (∑ i ∈ S,w i) + w d = _ at dEq
      omega
    obtain ⟨W,sub,mW⟩ := minimal_inside winT
    have tT : t ∉ T := fun h => (mem_union.mp h).elim
      (fun q => tD (mem_of_mem_erase q)) (fun q => (mem_sdiff.mp q).2 tC)
    have dT : d ∉ T := fun h => (mem_union.mp h).elim
      (notMem_erase _ _) (fun q => dB (mem_sdiff.mp q).1)
    have ret : g ∈ W := by
      apply cost_forces_g mC mW ⟨d,fun h => (mem_union.mp h).elim (fun hd => dT (sub hd)) dC⟩
      have inter : (W ∩ C).erase g ⊆ {z} := by
        intro i hi
        obtain ⟨iW,iC⟩ := mem_inter.mp (mem_of_mem_erase hi)
        obtain iS | iR := mem_union.mp (sub iW)
        · have iD := mem_of_mem_erase iS
          have ib : i ∉ B := fun ib =>
            (mem_erase.mp hi).1 (mem_singleton.mp (core ▸ mem_inter.mpr ⟨ib,iD⟩))
          exact cOut ▸ mem_sdiff.mpr ⟨iC,ib⟩
        · exact ((mem_sdiff.mp iR).2 iC).elim
      exact (card_le_card inter).trans (by simp)
    obtain ⟨u,uW,uR⟩ : ∃ u ∈ W, u ∈ R := by
      by_contra! none
      have inc : W ⊆ S := fun i hi => (mem_union.mp (sub hi)).resolve_right (none i hi)
      exact mD.2 W (inc.trans_ssubset (erase_ssubset dD)) mW.1
    have uB := (mem_sdiff.mp uR).1
    have uC := (mem_sdiff.mp uR).2
    have uA : u ∉ A := fun h => by
      have hh : u ∈ ({g,t} : Finset (Fin k)) := aB ▸ mem_inter.mpr ⟨h,uB⟩
      exact uC (mem_inter.mp (meet.symm ▸ hh)).2
    have tW : t ∉ W := fun h => tT (sub h)
    exact excluded W mW ret (missingInside B uB uW uA) (missingInside B tB tA tW)
      (missingInside B uB uW uC) (missingInside B tB tC tW)


/-- Two covering anchors sharing one axis exclude a tied pair of total row size ten at the new width. -/
theorem wide_pair_single_common_axis_excluded {k n r : ℕ}
    {w : Fin k → ℕ} {q : ℕ}
    (rows : Fin (n+1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    {A B C D : Finset (Fin k)} {g t : Fin k}
    (mA : minimalWinner w q A) (mB : minimalWinner w q B)
    (mC : minimalWinner w q C) (mD : minimalWinner w q D)
    (core : B ∩ D = {g}) (cover : B ∪ D = univ) (tg : t ≠ g)
    (meet : A ∩ C = {g,t}) (sizeA : 4 ≤ A.card) (sizeC : 4 ≤ C.card)
    (total : A.card + C.card = 10) (acPar : A.card % 2 = C.card % 2)
    (oppB : B.card % 2 ≠ A.card % 2) (oppD : D.card % 2 ≠ A.card % 2)
    (width : k = r+8) (radius : 1 ≤ r)
    (minimum : ∀ S T, minimalWinner w q S → minimalWinner w q T →
      k+r ≤ carrierCost r S T) : False := by
  classical
  have support {B D : Finset (Fin k)} (core : B ∩ D = {g}) (cover : B ∪ D = univ)
      (tB : t ∈ B) (oppB : B.card % 2 ≠ A.card % 2) (oppD : D.card % 2 ≠ A.card % 2)
      (mB : minimalWinner w q B) (mD : minimalWinner w q D) : False := by
    have gb : g ∈ B := (mem_inter.mp (core.symm ▸ mem_singleton_self g)).1
    have gD : g ∈ D := (mem_inter.mp (core.symm ▸ mem_singleton_self g)).2
    have side : ({g,t} : Finset (Fin k)) ⊆ B :=
      insert_subset_iff.mpr ⟨gb,singleton_subset_iff.mpr tB⟩
    have bd : B ≠ D := fun eq => tg (mem_singleton.mp (core ▸ mem_inter.mpr ⟨tB,eq ▸ tB⟩))
    have coreIn : B ∩ D ⊆ A ∩ C := by rw [core,meet]; simp
    have sizeI : (A ∩ C).card = 2 := by rw [meet,card_insert_of_notMem (by simpa using tg.symm)]; simp
    have min' (S T) (s : minimalWinner w q S) (t : minimalWinner w q T) :
        2*r+8 ≤ carrierCost r S T := by have fee := minimum S T s t; omega
    have outside {X Y : Finset (Fin k)}
        (same : X ∩ Y = {g,t}) (parity : B.card % 2 ≠ X.card % 2) (win : minimalWinner w q X) :
        ((X \ Y) \ B).Nonempty := by
      by_contra! h
      have xs : X ⊆ B := by
        intro i hi
        by_cases iY : i ∈ Y
        · exact side (same ▸ mem_inter.mpr ⟨hi,iY⟩)
        · by_contra iB
          exact notMem_empty i (h ▸ mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hi,iY⟩,iB⟩)
      have eq := minimal_same_of_subset mB xs win.1
      exact parity (by rw [← eq])
    have ao := outside meet oppB mA
    have co := outside (by rwa [inter_comm C A]) (by simpa [acPar] using oppB) mC
    have solve {A C : Finset (Fin k)} (mA : minimalWinner w q A) (mC : minimalWinner w q C)
        (meet : A ∩ C = {g,t}) (sizeA : 4 ≤ A.card) (total : A.card + C.card = 10)
        (oppD : D.card % 2 ≠ A.card % 2)
        (pureA : ¬ ((A \ C) ∩ B).Nonempty) (co : ((C \ A) \ B).Nonempty) : False := by
      have inner := meet.symm ▸ side
      have aFace : A ∩ B = {g,t} := by
        apply Subset.antisymm
        · intro i hi
          obtain ⟨iA,iB⟩ := mem_inter.mp hi
          have iC : i ∈ C := by
            by_contra h
            exact pureA ⟨i,mem_inter.mpr ⟨mem_sdiff.mpr ⟨iA,h⟩,iB⟩⟩
          exact meet ▸ mem_inter.mpr ⟨iA,iC⟩
        · intro i hi
          exact mem_inter.mpr ⟨(mem_inter.mp (meet.symm ▸ hi)).1,side hi⟩
      have pure_eq : (A \ C) \ B = A \ B := by
        ext i
        constructor
        · intro h
          exact mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp h).1).1,(mem_sdiff.mp h).2⟩
        · intro h
          obtain ⟨iA,iB⟩ := mem_sdiff.mp h
          refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨iA,?_⟩,iB⟩
          exact fun iC => iB (inner (mem_inter.mpr ⟨iA,iC⟩))
      have other_eq : (C \ A) \ B = C \ B := by
        ext i
        constructor
        · intro h
          exact mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp h).1).1,(mem_sdiff.mp h).2⟩
        · intro h
          obtain ⟨iC,iB⟩ := mem_sdiff.mp h
          refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨iC,?_⟩,iB⟩
          exact fun iA => iB (inner (mem_inter.mpr ⟨iA,iC⟩))
      have aOut : (A \ B).card + 2 = A.card := by
        have eq := card_sdiff_add_card_inter A B
        rw [aFace] at eq
        have two : ({g,t} : Finset (Fin k)).card = 2 := by rw [card_insert_of_notMem (by simpa using tg.symm)]; simp
        omega
      by_cases cMany : 1 < (C \ B).card
      · have aa : 1 < ((A \ C) \ B).card := by rw [pure_eq]; omega
        have cc : 1 < ((C \ A) \ B).card := by rwa [other_eq]
        obtain ⟨a,b,ha,hb,ab⟩ := one_lt_card_iff.mp aa
        obtain ⟨c,d,hc,hd,cd⟩ := one_lt_card_iff.mp cc
        obtain ⟨apriv,aB⟩ := mem_sdiff.mp ha
        obtain ⟨aA,aC⟩ := mem_sdiff.mp apriv
        obtain ⟨bpriv,bB⟩ := mem_sdiff.mp hb
        obtain ⟨bA,bC⟩ := mem_sdiff.mp bpriv
        obtain ⟨cpriv,cB⟩ := mem_sdiff.mp hc
        obtain ⟨cC,cA⟩ := mem_sdiff.mp cpriv
        obtain ⟨dpriv,dB⟩ := mem_sdiff.mp hd
        obtain ⟨dC,dA⟩ := mem_sdiff.mp dpriv
        exact wide_pair_two_private_axes_on_same_side_excluded rows complete bound mA mB mC mD
          (by rw [core,meet]; simp) cover bd aA aC bA bC cC cA dC dA ab cd
          (iff_of_false aB bB) (iff_of_false aB cB) (iff_of_false aB dB) total
          (by rw [meet,card_insert_of_notMem (by simpa using tg.symm)]; simp) radius min'
      · have one : (C \ B).card = 1 := by
          rw [other_eq] at co
          have pos := card_pos.mpr co
          omega
        obtain ⟨z,hz⟩ := card_eq_one.mp one
        obtain ⟨d,dD,dB,dA,dC⟩ : ∃ d ∈ D, d ∉ B ∧ d ∉ A ∧ d ∉ C := by
          by_contra! h
          have decomposition : D = insert g ((A \ B) ∪ (C \ B)) := by
            ext x
            constructor
            · intro xD
              by_cases xB : x ∈ B
              · exact mem_insert.mpr (Or.inl (mem_singleton.mp (core ▸ mem_inter.mpr ⟨xB,xD⟩)))
              · by_cases xA : x ∈ A
                · exact mem_insert_of_mem (mem_union_left _ (mem_sdiff.mpr ⟨xA,xB⟩))
                · exact mem_insert_of_mem (mem_union_right _ (mem_sdiff.mpr ⟨h x xD xB xA,xB⟩))
            · intro hx
              rcases mem_insert.mp hx with eq | both
              · exact eq.symm ▸ gD
              · have xb : x ∉ B := (mem_union.mp both).elim
                  (fun h => (mem_sdiff.mp h).2) (fun h => (mem_sdiff.mp h).2)
                exact (mem_union.mp (cover.symm ▸ mem_univ x)).resolve_left xb
          have disj : Disjoint (A \ B) (C \ B) := disjoint_left.mpr fun i ha hc =>
            (mem_sdiff.mp ha).2 (inner (mem_inter.mpr ⟨(mem_sdiff.mp ha).1,(mem_sdiff.mp hc).1⟩))
          have ng : g ∉ (A \ B) ∪ (C \ B) := by simp [gb]
          rw [decomposition,card_insert_of_notMem ng,card_union_of_disjoint disj,one] at oppD
          omega
        exact wide_pair_three_against_one_outside_excluded rows complete bound mA mB mC mD
          core cover tB tg meet aFace hz dD dB dA dC minimum
    by_cases ai : ((A \ C) ∩ B).Nonempty
    · by_cases ci : ((C \ A) ∩ B).Nonempty
      · exact wide_pair_crossing_excluded_on_shared_anchor rows complete bound mA mB mC mD
          coreIn cover bd total sizeI radius (meet.symm ▸ side) ai ao ci co min'
      · exact solve mC mA (by rwa [inter_comm C A]) sizeC (by omega) (by simpa [acPar] using oppD) ci ao
    · by_cases ci : ((C \ A) ∩ B).Nonempty
      · exact solve mA mC meet sizeA total oppD ai co
      · have outside_count {A C : Finset (Fin k)} (same : A ∩ C = {g,t})
            (no : ¬ ((A \ C) ∩ B).Nonempty) (size : 4 ≤ A.card) :
            1 < ((A \ C) \ B).card := by
          have overlap : (A ∩ C).card = 2 := by
            rw [same,card_insert_of_notMem (by simpa using tg.symm)]
            simp
          have cardDiff := card_sdiff_add_card_inter A C
          have cardSide := card_sdiff_add_card_inter (A \ C) B
          have zero : ((A \ C) ∩ B).card = 0 := by simpa [card_pos] using no
          omega
        obtain ⟨a,b,ha,hb,ab⟩ := one_lt_card_iff.mp (outside_count meet ai sizeA)
        obtain ⟨c,d,hc,hd,cd⟩ := one_lt_card_iff.mp (outside_count (by rwa [inter_comm C A]) ci sizeC)
        obtain ⟨apriv,aB⟩ := mem_sdiff.mp ha
        obtain ⟨bpriv,bB⟩ := mem_sdiff.mp hb
        obtain ⟨cpriv,cB⟩ := mem_sdiff.mp hc
        obtain ⟨dpriv,dB⟩ := mem_sdiff.mp hd
        obtain ⟨aA,aC⟩ := mem_sdiff.mp apriv
        obtain ⟨bA,bC⟩ := mem_sdiff.mp bpriv
        obtain ⟨cC,cA⟩ := mem_sdiff.mp cpriv
        obtain ⟨dC,dA⟩ := mem_sdiff.mp dpriv
        exact wide_pair_two_private_axes_on_same_side_excluded rows complete bound mA mB mC mD
          coreIn cover bd aA aC bA bC cC cA dC dA ab cd
          (iff_of_false aB bB) (iff_of_false aB cB) (iff_of_false aB dB)
          total sizeI radius min'
  by_cases tB : t ∈ B
  · exact support core cover tB oppB oppD mB mD
  · have tD := (mem_union.mp (cover.symm ▸ mem_univ t)).resolve_left tB
    exact support (by rwa [inter_comm D B]) (by rwa [union_comm D B]) tD oppD oppB mD mB

end D5.S3.Combinatorics.Polycubes.ThresholdEightSingleAxis
