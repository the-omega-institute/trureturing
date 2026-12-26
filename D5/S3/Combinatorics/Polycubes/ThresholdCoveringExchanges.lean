/- GID: D5/S3/Combinatorics/Polycubes/ThresholdCoveringExchanges
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/ThresholdCoveringExchanges
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Data.Finset.Card]
   utility: none
   digest: Crossed minimal threshold winners force the required shared and inserted axes. -/

import D5.S3.Combinatorics.Polycubes.ThresholdComplementRows

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.ThresholdCoveringExchanges

open Finset
open IntervalThresholdObstruction IntervalRowFiber ThresholdPairCarriers ThresholdComplementRows

private theorem carrierCost_of_sizes {k r : ℕ} (positive : 1 ≤ r)
    (S T : Finset (Fin k)) :
    carrierCost r S T = S.card + T.card + (r-1) * (S ∩ T).card := by
  have total := card_union_add_card_inter S T
  have weight : r * (S ∩ T).card = (r-1)*(S ∩ T).card + (S ∩ T).card := by
    calc
      _ = ((r-1)+1) * (S ∩ T).card := by rw [Nat.sub_add_cancel positive]
      _ = _ := by rw [Nat.add_mul,Nat.one_mul]
  unfold carrierCost
  omega

private theorem minimal_winner_in_crossed_row_retains_shared_axes {k r : ℕ}
    {w : Fin k → ℕ} {q : ℕ} {A C : Finset (Fin k)} {a c : Fin k}
    (positive : 1 ≤ r) (mC : minimalWinner w q C)
    (minimum : ∀ S T, minimalWinner w q S → minimalWinner w q T →
      carrierCost r A C ≤ carrierCost r S T)
    (aA : a ∈ A) (aC : a ∉ C) (cC : c ∈ C) (cA : c ∉ A)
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
  have sharedSize : (V ∩ C).card = (A ∩ C).card + 1 := by
    rw [shared,card_insert_of_notMem (fun h => cA (mem_inter.mp h).1)]
  obtain ⟨W,sub,mW⟩ := minimal_inside cross
  refine ⟨W,sub,mW,?_⟩
  rw [← shared]
  by_cases eq : W = V
  · exact eq.symm ▸ inter_subset_left
  have small : W.card < A.card := by
    rw [← sizeV]
    exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,eq⟩)
  have contained : W ∩ C ⊆ V ∩ C := inter_subset_inter sub Subset.rfl
  have same : W ∩ C = V ∩ C := by
    by_contra! different
    have less := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨contained,different⟩)
    have overlap : (W ∩ C).card ≤ (A ∩ C).card := by omega
    have fee := Nat.mul_le_mul_left (r-1) overlap
    have bound := minimum W C mW mC
    rw [carrierCost_of_sizes positive A C,carrierCost_of_sizes positive W C] at bound
    omega
  exact same.symm ▸ inter_subset_left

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

private theorem winning_cross_exchange_obstructed {k n r : ℕ}
    {w : Fin k → ℕ} {q target : ℕ}
    (rows : Fin (n+1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    {A B C D : Finset (Fin k)} {a c : Fin k}
    (mA : minimalWinner w q A) (mB : minimalWinner w q B)
    (mC : minimalWinner w q C) (mD : minimalWinner w q D)
    (core : B ∩ D ⊆ A ∩ C) (cover : B ∪ D = univ) (bd : B ≠ D)
    (aA : a ∈ A) (aC : a ∉ C) (cC : c ∈ C) (cA : c ∉ A)
    (same : a ∈ B ↔ c ∈ B)
    (radius : 1 ≤ r)
    (matched : ∀ W ⊆ insert c (A.erase a), minimalWinner w q W →
      ∃ z ∈ W, z ∉ C ∧ ∃ y ∈ C.erase c \ A, z ∈ B ↔ y ∈ B)
    (attains : carrierCost r A C = target)
    (minimum : ∀ S T, minimalWinner w q S → minimalWinner w q T →
      target ≤ carrierCost r S T)
    (cross : winning w q (insert c (A.erase a))) : False := by
  classical
  obtain ⟨W,sub,mW,common⟩ := minimal_winner_in_crossed_row_retains_shared_axes
    radius mC (by simpa only [attains] using minimum) aA aC cC cA cross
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

theorem crossing_pairs_excluded_on_shared_anchor {k n r : ℕ}
    {w : Fin k → ℕ} {q target : ℕ}
    (rows : Fin (n+1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    {A B C D : Finset (Fin k)}
    (mA : minimalWinner w q A) (mB : minimalWinner w q B)
    (mC : minimalWinner w q C) (mD : minimalWinner w q D)
    (core : B ∩ D ⊆ A ∩ C) (cover : B ∪ D = univ) (bd : B ≠ D)
    (radius : 1 ≤ r) (onB : A ∩ C ⊆ B)
    (insideA : ((A \ C) ∩ B).Nonempty) (outsideA : ((A \ C) \ B).Nonempty)
    (insideC : ((C \ A) ∩ B).Nonempty) (outsideC : ((C \ A) \ B).Nonempty)
    (attains : carrierCost r A C = target)
    (minimum : ∀ S T, minimalWinner w q S → minimalWinner w q T →
      target ≤ carrierCost r S T) : False := by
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
      (iff_of_true aB cB) radius (matched aA aB cB cA onB outsideC) attains minimum exchange
  · apply winning_cross_exchange_obstructed rows complete bound mC mB mA mD
      (by simpa only [inter_comm C A]) cover bd cC cA aA aC
      (iff_of_true cB aB) radius
      (matched cC cB aB aC (by simpa only [inter_comm C A]) outsideA) (by simpa only [carrierCost,union_comm C A,inter_comm C A] using attains) minimum
    unfold winning at exchange ⊢
    rw [sum_insert (fun h => cA (mem_of_mem_erase h))] at exchange
    rw [sum_insert (fun h => aC (mem_of_mem_erase h))]
    have sumA := sum_erase_add A w aA
    have sumC := sum_erase_add C w cC
    have winA : q ≤ ∑ x ∈ A, w x := mA.1
    have winC : q ≤ ∑ x ∈ C, w x := mC.1
    omega

private theorem two_winning_cross_exchanges_impossible {k n r : ℕ}
    {w : Fin k → ℕ} {q target : ℕ}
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
    (radius : 1 ≤ r)
    (attains : carrierCost r A C = target)
    (minimum : ∀ S T, minimalWinner w q S → minimalWinner w q T →
      target ≤ carrierCost r S T)
    (wc : winning w q (insert c (A.erase a))) (wd : winning w q (insert d (A.erase a))) : False := by
  classical
  obtain ⟨W,inW,mW,wCommon⟩ := minimal_winner_in_crossed_row_retains_shared_axes radius mC
    (by simpa only [attains] using minimum) aA aC cC cA wc
  obtain ⟨Z,inZ,mZ,zCommon⟩ := minimal_winner_in_crossed_row_retains_shared_axes radius mC
    (by simpa only [attains] using minimum) aA aC dC dA wd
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

theorem two_private_axes_on_same_side_excluded {k n r : ℕ}
    {w : Fin k → ℕ} {q target : ℕ}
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
    (radius : 1 ≤ r)
    (attains : carrierCost r A C = target)
    (minimum : ∀ S T, minimalWinner w q S → minimalWinner w q T →
      target ≤ carrierCost r S T) : False := by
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
        aA aC cC cA dC dA cd acSide adSide radius attains minimum
        (replaces mA.1 aA cA order) (replaces mA.1 aA dA (order.trans wc))
    · have order' : w c ≤ w a := by omega
      exact two_winning_cross_exchanges_impossible rows complete bound mC mB mA mD
        (by simpa [inter_comm C A]) cover bd cC cA aA aC bA bC ab
        acSide.symm (acSide.symm.trans abSide) radius (by simpa only [carrierCost,union_comm C A,inter_comm C A] using attains) minimum (replaces mC.1 cC aC order') (replaces mC.1 cC bC (order'.trans wa))
  by_cases wa : w a ≤ w b <;> by_cases wc : w c ≤ w d
  · exact each aA aC bA bC cC cA dC dA ab cd abSide acSide adSide wa wc
  · exact each aA aC bA bC dC dA cC cA ab cd.symm abSide adSide acSide wa (by omega)
  · exact each bA bC aA aC cC cA dC dA ab.symm cd abSide.symm
      (abSide.symm.trans acSide) (abSide.symm.trans adSide) (by omega) wc
  · exact each bA bC aA aC dC dA cC cA ab.symm cd.symm abSide.symm
      (abSide.symm.trans adSide) (abSide.symm.trans acSide) (by omega) (by omega)

end D5.S3.Combinatorics.Polycubes.ThresholdCoveringExchanges
