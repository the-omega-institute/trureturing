/- GID: D5/S3/Combinatorics/Polycubes/ThresholdOddRadiusTick
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/ThresholdOddRadiusTick
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Data.Finset.Card]
   utility: none
   digest: Threshold winners determine the grouped tick at every odd radius. -/

import D5.S3.Combinatorics.Polycubes.ThresholdCoveringExchanges
import D5.S3.Combinatorics.Polycubes.ThresholdCoveringOneGain
import D5.S3.Combinatorics.Polycubes.ThresholdCoveringTwoGain
import D5.S3.Combinatorics.Polycubes.ThresholdExtendedTick

/-! The grouped floor for complete two-change threshold orders at odd radius. -/

open Finset

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.ThresholdOddRadiusTick

open IntervalThresholdObstruction ThresholdPairCarriers IntervalRowFiber ThresholdComplementRows
open ThresholdPairOptima ThresholdExtendedTick ThresholdRelaxedTick
open IntervalGroupedScore GroupedFillTick
open ThresholdCoveringOneGain ThresholdCoveringExchanges

/-- Covering anchors and tied witnesses in opposite row-size parities force the
witnesses to be incomparable in the order determined by the first anchor. -/
private theorem covering_tied_witnesses_incomparable {k r : ℕ} {w : Fin k → ℕ} {q target : ℕ}
    {A B C D : Finset (Fin k)} (odd : r % 2 = 1)
    (cover : B ∪ D = univ) (core : B ∩ D ⊆ A ∩ C)
    (opt : oppositeParityPairsAtCost (r := r) w q target A B C D)
    (minimum : ∀ S T, minimalWinner w q S → minimalWinner w q T →
      target ≤ carrierCost r S T) :
    ¬ towardComplement B A C ∧ ¬ towardComplement B C A := by
  obtain ⟨mA, mB, mC, mD, costAC, costBD, acPar, bdPar, abPar⟩ := opt
  have positive : 1 ≤ r := by omega
  have oneDirection {S T : Finset (Fin k)} (mS : minimalWinner w q S) (mT : minimalWinner w q T)
      (core : B ∩ D ⊆ S ∩ T) (cost : carrierCost r S T = target)
      (parity : S.card % 2 = T.card % 2) (sb : S.card % 2 ≠ B.card % 2) :
      ¬ towardComplement B S T := by
    intro relation
    have leftSub : S ∩ D ⊆ S ∩ T := by
      intro i hi
      obtain ⟨iS, iD⟩ := mem_inter.mp hi
      by_cases iB : i ∈ B
      · exact core (mem_inter.mpr ⟨iB, iD⟩)
      · exact mem_inter.mpr ⟨iS, (mem_sdiff.mp (relation.2 (mem_sdiff.mpr ⟨iS, iB⟩))).1⟩
    have rightSub : T ∩ B ⊆ S ∩ T := fun i hi =>
      mem_inter.mpr ⟨(mem_inter.mp (relation.1 hi)).1, (mem_inter.mp hi).1⟩
    have total : (S ∩ D) ∪ (T ∩ B) = S ∩ T := by
      apply Subset.antisymm (union_subset leftSub rightSub)
      intro i hi
      obtain ⟨iS, iT⟩ := mem_inter.mp hi
      rcases mem_union.mp (cover.symm ▸ mem_univ i) with iB | iD
      · exact mem_union_right _ (mem_inter.mpr ⟨iT, iB⟩)
      · exact mem_union_left _ (mem_inter.mpr ⟨iS, iD⟩)
    have shared : (S ∩ D) ∩ (T ∩ B) = B ∩ D := by
      ext i
      simp only [mem_inter]
      exact ⟨fun h => ⟨h.2.2,h.1.2⟩, fun h => by
        have ⟨iS, iT⟩ := mem_inter.mp (core (mem_inter.mpr h))
        exact ⟨⟨iS,h.2⟩,⟨iT,h.1⟩⟩⟩
    have sum := card_union_add_card_inter (S ∩ D) (T ∩ B)
    rw [total, shared] at sum
    have counts := congrArg ((r - 1) * ·) sum
    simp only [Nat.mul_add] at counts
    have mixedSum : carrierCost r S D + carrierCost r T B =
        carrierCost r S T + carrierCost r B D := by
      rw [carrierCost_of_sizes positive S D, carrierCost_of_sizes positive T B,
        carrierCost_of_sizes positive S T, carrierCost_of_sizes positive B D]
      omega
    have lowSD := mixed_cost_higher odd cost parity (show S.card % 2 ≠ D.card % 2 by omega)
      (minimum S D mS mD)
    have lowTB := mixed_cost_higher odd cost parity (show T.card % 2 ≠ B.card % 2 by omega)
      (minimum T B mT mB)
    omega
  exact ⟨oneDirection mA mC core costAC acPar abPar,
    oneDirection mC mA (by simpa only [inter_comm C A] using core)
      (by simpa only [carrierCost, union_comm C A, inter_comm C A] using costAC)
      acPar.symm (by omega)⟩

/-- Two incomparable witnesses meeting both covering anchors force at least
one anchor to be contained in the witnesses' union. -/
private theorem incomparable_winners_cover_an_anchor_with_core {k n r : ℕ} {w : Fin k → ℕ} {q : ℕ}
    (rows : Fin (n + 1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    {A B C D : Finset (Fin k)}
    (mA : minimalWinner w q A) (mB : minimalWinner w q B)
    (mC : minimalWinner w q C) (mD : minimalWinner w q D)
    (cover : B ∪ D = univ) (core : B ∩ D ⊆ A ∩ C)
    (minimum : ∀ S T, minimalWinner w q S → minimalWinner w q T →
      k + r * (B ∩ D).card ≤ carrierCost r S T)
    (aB : ((A ∩ B) \ (B ∩ D)).Nonempty) (cB : ((C ∩ B) \ (B ∩ D)).Nonempty)
    (aD : ((A ∩ D) \ (B ∩ D)).Nonempty) (cD : ((C ∩ D) \ (B ∩ D)).Nonempty)
    (ac : ¬ towardComplement B A C) (ca : ¬ towardComplement B C A) :
    B ⊆ A ∪ C ∨ D ⊆ A ∪ C := by
  classical
  have orient {B D : Finset (Fin k)} {b d : Fin k}
      (mB : minimalWinner w q B) (mD : minimalWinner w q D)
      (cover : B ∪ D = univ) (core : B ∩ D ⊆ A ∩ C)
      (minimum : ∀ S T, minimalWinner w q S → minimalWinner w q T →
        k + r * (B ∩ D).card ≤ carrierCost r S T)
      (aB : ((A ∩ B) \ (B ∩ D)).Nonempty) (cB : ((C ∩ B) \ (B ∩ D)).Nonempty)
      (ac : ¬ towardComplement B A C) (ca : ¬ towardComplement B C A)
      (bIn : b ∈ B) (dIn : d ∈ D) (bOut : b ∉ A ∪ C) (dOut : d ∉ A ∪ C)
      (weight : w d ≤ w b) : False := by
    have bNotD : b ∉ D := fun hi =>
      bOut (mem_union_left _ (mem_inter.mp (core (mem_inter.mpr ⟨bIn, hi⟩))).1)
    have dNotB : d ∉ B := fun hi =>
      dOut (mem_union_left _ (mem_inter.mp (core (mem_inter.mpr ⟨hi, dIn⟩))).1)
    obtain ⟨X, sub, mX⟩ := minimal_inside (winning_replacement dIn bNotD weight mD.1)
    have bX : b ∈ X := by
      by_contra notIn
      have erased : X ⊆ D.erase d := by
        intro i hi
        exact (mem_insert.mp (sub hi)).resolve_left (fun eq => notIn (eq ▸ hi))
      have proper : X ⊂ D := ssubset_iff_exists_subset_erase.mpr ⟨d, dIn, erased⟩
      exact mD.2 X proper mX.1
    have overlap : X ∩ B ⊆ insert b (B ∩ D) := by
      intro i hi
      obtain ⟨iX, iB⟩ := mem_inter.mp hi
      rcases mem_insert.mp (sub iX) with eq | fromD
      · exact mem_insert.mpr (Or.inl eq)
      · exact mem_insert_of_mem (mem_inter.mpr ⟨iB, mem_of_mem_erase fromD⟩)
    have retained : B ∩ D ⊆ X := by
      intro i iCore
      by_contra missing
      have interProper : X ∩ B ⊂ insert b (B ∩ D) :=
        Finset.ssubset_iff_subset_ne.mpr ⟨overlap, fun eq =>
          missing (mem_inter.mp (eq.symm ▸ mem_insert_of_mem iCore)).1⟩
      have interBound := card_lt_card interProper
      rw [card_insert_of_notMem (fun h => bNotD (mem_inter.mp h).2)] at interBound
      have noD : d ∉ X := by
        intro h
        rcases mem_insert.mp (sub h) with eq | hd
        · exact dNotB (eq.symm ▸ bIn)
        · exact (mem_erase.mp hd).1 rfl
      have unionProper : X ∪ B ⊂ univ :=
        Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, fun eq =>
          (notMem_union.mpr ⟨noD, dNotB⟩) (eq.symm ▸ mem_univ d)⟩
      have unionBound := card_lt_card unionProper
      rw [card_univ, Fintype.card_fin] at unionBound
      have scaled := Nat.mul_le_mul_left r (show (X ∩ B).card ≤ (B ∩ D).card by omega)
      have lower := minimum X B mX mB
      unfold carrierCost at lower
      omega
    have separate {S : Finset (Fin k)} (inB : ((S ∩ B) \ (B ∩ D)).Nonempty) (absent : b ∉ S) :
        ¬ towardComplement B S X ∧ ¬ towardComplement B X S := by
      obtain ⟨i, hi⟩ := inB
      obtain ⟨iSB, iCore⟩ := mem_sdiff.mp hi
      constructor
      · intro h
        exact absent (mem_inter.mp (h.1 (mem_inter.mpr ⟨bX, bIn⟩))).1
      · intro h
        have eq : i = b := (mem_insert.mp (overlap (h.1 iSB))).resolve_right iCore
        exact absent (eq ▸ (mem_inter.mp iSB).1)
    obtain ⟨ax, xa⟩ := separate aB (fun h => bOut (mem_union_left _ h))
    obtain ⟨cx, xc⟩ := separate cB (fun h => bOut (mem_union_right _ h))
    apply covering_anchors_avoid_three_incomparable rows complete bound mB mD cover
      (fun eq => bNotD (eq ▸ bIn)) ![A, C, X]
    · intro i
      fin_cases i <;> first | exact mA | exact mC | exact mX
    · intro i
      fin_cases i <;> first | exact core.trans inter_subset_left | exact core.trans inter_subset_right | exact retained
    · intro i j ne
      fin_cases i <;> fin_cases j <;> first
      | exact (ne rfl).elim | exact ac | exact ca
      | exact ax | exact xa | exact cx | exact xc
  have reverse {S T : Finset (Fin k)} (sCore : B ∩ D ⊆ S) (tCore : B ∩ D ⊆ T)
      (comparison : towardComplement D S T) :
      towardComplement B T S := by

    have opposite {i : Fin k} (iB : i ∉ B) : i ∈ D :=
      (mem_union.mp (cover.symm ▸ mem_univ i)).resolve_left iB
    constructor
    · intro i hi
      obtain ⟨iS, iB⟩ := mem_inter.mp hi
      by_cases iD : i ∈ D
      · exact mem_inter.mpr ⟨tCore (mem_inter.mpr ⟨iB, iD⟩), iB⟩
      · exact mem_inter.mpr ⟨(mem_sdiff.mp (comparison.2 (mem_sdiff.mpr ⟨iS, iD⟩))).1, iB⟩
    · intro i hi
      obtain ⟨iT, iB⟩ := mem_sdiff.mp hi
      exact mem_sdiff.mpr ⟨(mem_inter.mp (comparison.1 (mem_inter.mpr ⟨iT, opposite iB⟩))).1, iB⟩
  by_contra! excluded
  have extra {S : Finset (Fin k)} (h : ¬ S ⊆ A ∪ C) : (S \ (A ∪ C)).Nonempty := by
    by_contra! absent
    exact h (sdiff_eq_empty_iff_subset.mp absent)
  obtain ⟨b, hb⟩ := extra excluded.1
  obtain ⟨d, hd⟩ := extra excluded.2
  obtain ⟨bIn, bOut⟩ := mem_sdiff.mp hb
  obtain ⟨dIn, dOut⟩ := mem_sdiff.mp hd
  by_cases order : w d ≤ w b
  · exact orient mB mD cover core minimum aB cB ac ca bIn dIn bOut dOut order
  · have aCore := core.trans inter_subset_left
    have cCore := core.trans inter_subset_right
    exact orient mD mB (by rwa [union_comm]) (by rwa [inter_comm])
      (by simpa only [inter_comm D B] using minimum)
      (by simpa only [inter_comm D B] using aD)
      (by simpa only [inter_comm D B] using cD)
      (fun h => ca (reverse aCore cCore h)) (fun h => ac (reverse cCore aCore h))
      dIn bIn dOut bOut (by omega)

private theorem same_side_multiple_gains_excluded {k n r : ℕ}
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
    (aParity : A.card % 2 ≠ B.card % 2) (cParity : C.card % 2 ≠ B.card % 2)
    (twoGains : K.card + 1 < L.card) (positive : 1 ≤ r)
    (achievable : carrierCost r A C = k + r * K.card)
    (minimum : ∀ U V, minimalWinner w q U → minimalWinner w q V →
      k + r * K.card ≤ carrierCost r U V) : False := by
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
      (meet : P ∩ Q = L) (pPr : 2 ≤ (P \ Q).card) (cost : carrierCost r P Q = k + r * K.card)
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
      obtain ⟨c,d,hc,hd,cd⟩ := one_lt_card_iff.mp
        (show 1 < ((Q \ P) \ B).card by rwa [qOutside])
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
        have zOutside : z ∈ Q \ B := hz.symm ▸ mem_singleton_self z
        have zQ := (mem_sdiff.mp zOutside).1
        have zB := (mem_sdiff.mp zOutside).2
        have zD := (mem_union.mp (cover.symm ▸ mem_univ z)).resolve_left zB
        have zK : z ∉ K := fun hi => zB (mem_inter.mp (core.symm ▸ hi)).1
        have kQ : K ⊆ Q := common.trans (meet ▸ inter_subset_right)
        have kD : K ⊆ D := core ▸ inter_subset_right
        have dEq : D = K ∪ ((P \ B) ∪ (Q \ B)) := by
          apply Subset.antisymm sub
          intro i hi
          rcases mem_union.mp hi with hi | hi
          · exact kD hi
          · rcases mem_union.mp hi with hi | hi
            · exact (mem_union.mp (cover.symm ▸ mem_univ i)).resolve_left (mem_sdiff.mp hi).2
            · exact (mem_union.mp (cover.symm ▸ mem_univ i)).resolve_left (mem_sdiff.mp hi).2
        have unionEq : Q ∪ D = P ∪ Q := by
          rw [dEq, pEq]
          ext i
          simp only [mem_union, mem_sdiff]
          constructor
          · rintro (iQ | iK | iP | iQ)
            · exact Or.inr iQ
            · exact Or.inr (kQ iK)
            · exact Or.inl iP.1
            · exact Or.inr iQ.1
          · rintro (iP | iQ)
            · by_cases iQ : i ∈ Q
              · exact Or.inl iQ
              · exact Or.inr (Or.inr (Or.inl ⟨iP, iQ⟩))
            · exact Or.inl iQ
        have interEq : Q ∩ D = insert z K := by
          ext i
          constructor
          · intro hi
            obtain ⟨iQ, iD⟩ := mem_inter.mp hi
            rw [dEq, pEq, hz] at iD
            rcases mem_union.mp iD with iK | iOther
            · exact mem_insert_of_mem iK
            · rcases mem_union.mp iOther with iP | iz
              · exact ((mem_sdiff.mp iP).2 iQ).elim
              · exact mem_insert.mpr (Or.inl (mem_singleton.mp iz))
          · intro hi
            rcases mem_insert.mp hi with rfl | hi
            · exact mem_inter.mpr ⟨zQ, zD⟩
            · exact mem_inter.mpr ⟨kQ hi, kD hi⟩
        have smaller : carrierCost r Q D < carrierCost r P Q := by
          unfold carrierCost
          rw [unionEq, interEq, meet, card_insert_of_notMem zK]
          exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left twoGains positive) _
        exact (not_lt_of_ge (minimum Q D mQ mD)) (cost ▸ smaller)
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
    · exact pure mC mA (by rwa [inter_comm C A]) cPrivate
        (by simpa only [carrierCost,inter_comm C A,union_comm C A] using achievable) ci ao
  · exact pure mA mC meet aPrivate achievable ai co

/-- The mixed cost at a covered anchor forces the shared gains into it
when one witness has at most one private axis on the anchor. -/
private theorem covered_anchor_contains_gains {k r g a c b x y u v t z p s : ℕ}
    (witnessCost : a + c + (r - 1) * g = k)
    (aParts : x + u = a) (cParts : y + v = c)
    (bothParts : t + z = g) (covered : b + t = x + y)
    (za : z ≤ u) (zc : z ≤ v)
    (ab : x < a) (cb : y < c) (ba : x < b) (bc : y < b)
    (priceAB : k + 1 ≤ b + a + (r - 1) * x)
    (priceCB : k + 1 ≤ b + c + (r - 1) * y)
    (aCut : p + t = x) (cCut : s + t = y) (noBoth : p ≤ 1 ∨ s ≤ 1) :
    t = g ∧ g + 2 ≤ a ∧ g + 2 ≤ c := by
  have pPos : 1 ≤ p := by omega
  have sPos : 1 ≤ s := by omega
  have zZero : z = 0 := by
    by_contra! hz
    have fee := Nat.mul_le_mul_left (r - 1) (show 1 ≤ z by omega)
    rw [Nat.mul_one] at fee
    rw [← bothParts, Nat.mul_add] at witnessCost
    rcases noBoth with hp | hs
    · have xEq : x = t + 1 := by omega
      rw [xEq, Nat.mul_add, Nat.mul_one] at priceAB
      omega
    · have yEq : y = t + 1 := by omega
      rw [yEq, Nat.mul_add, Nat.mul_one] at priceCB
      omega
  omega

set_option maxHeartbeats 3000000 in -- Finite-set reductions and mixed-cost inequalities.
/-- At odd radius, no globally minimal opposite-parity tie is possible for covering
anchors retaining a common core and gaining at least two axes. -/
private theorem odd_radius_covering_tie_excluded
    {k n r : ℕ} {w : Fin k → ℕ} {q target : ℕ} {A B C D K : Finset (Fin k)}
    (rows : Fin (n + 1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (changesBound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    (radius : 3 ≤ r) (odd : r % 2 = 1)
    (cover : B ∪ D = univ) (coreEq : B ∩ D = K) (core : K ⊆ A ∩ C)
    (gains : 2 ≤ (A ∩ C).card - K.card)
    (opt : oppositeParityPairsAtCost (r := r) w q target A B C D)
    (minimum : ∀ S T, minimalWinner w q S → minimalWinner w q T →
      target ≤ carrierCost r S T) : False := by
  classical
  have positive : 1 ≤ r := by omega
  have ⟨ac, ca⟩ := covering_tied_witnesses_incomparable odd cover (coreEq.symm ▸ core) opt minimum
  obtain ⟨mA, mB, mC, mD, costAC, costBD, acPar, bdPar, abPar⟩ := opt
  have coverCount : k + K.card = B.card + D.card := by
    simpa [cover, coreEq] using card_union_add_card_inter B D
  have even : (k - K.card) % 2 = 0 := by omega
  have targetEq : target = k + r * K.card := by
    simpa [carrierCost, cover, coreEq] using costBD.symm
  have aCore : K ⊆ A := core.trans inter_subset_left
  have cCore : K ⊆ C := core.trans inter_subset_right
  let reduced := k - K.card
  let g := (A ∩ C).card - K.card
  let a := A.card - K.card
  let c := C.card - K.card
  have kBound : K.card ≤ k := by simpa using (card_le_univ K)
  have meetBound := card_le_card core
  have aBound := card_le_card aCore
  have cBound := card_le_card cCore
  have radiusStep : r - 1 + 1 = r := by omega
  have distributive {x : ℕ} (bound : K.card ≤ x) :
      (r - 1) * (x - K.card) + (r - 1) * K.card = (r - 1) * x := by
    rw [← Nat.mul_add, Nat.sub_add_cancel bound]
  have coreCost : (r - 1) * K.card + K.card = r * K.card := by
    calc
      _ = (r - 1 + 1) * K.card := by rw [Nat.add_mul, Nat.one_mul]
      _ = _ := by rw [radiusStep]
  have sumWitness : a + c + (r - 1) * g = reduced := by
    have gainCost := distributive meetBound
    rw [carrierCost_of_sizes positive, targetEq] at costAC
    dsimp [a, c, g, reduced]
    omega
  have mixed {S T : Finset (Fin k)} (mS : minimalWinner w q S)
      (mT : minimalWinner w q T) (sCore : K ⊆ S) (tCore : K ⊆ T)
      (opp : S.card % 2 ≠ T.card % 2) :
      reduced + 1 ≤ (S.card - K.card) + (T.card - K.card) +
        (r - 1) * ((S ∩ T).card - K.card) := by
    have lower := minimum S T mS mT
    rw [targetEq, carrierCost_of_sizes positive S T] at lower
    have sBound := card_le_card sCore
    have tBound := card_le_card tCore
    have stCore : K ⊆ S ∩ T := subset_inter (sCore) (tCore)
    have stBound := card_le_card stCore
    have splitCost := distributive stBound
    have productEven : ((r - 1) * ((S ∩ T).card - K.card)) % 2 = 0 := by
      have predEven : (r - 1) % 2 = 0 := by omega
      simp [Nat.mul_mod, predEven]
    dsimp [reduced]
    omega
  have acNe : A ≠ C := by
    intro eq
    exact ac (by simp [eq, towardComplement])
  have split {T U S : Finset (Fin k)} (tCover : T ∪ U = univ) (tCore : T ∩ U = K)
      (sCore : K ⊆ S) : (S ∩ T).card - K.card + ((S ∩ U).card - K.card) = S.card - K.card := by
    have whole : S ∩ T ∪ S ∩ U = S := by
      rw [← inter_union_distrib_left, tCover, inter_univ]
    have overlap : S ∩ T ∩ (S ∩ U) = K := by
      calc
        _ = S ∩ (T ∩ U) := by
          ext i
          simp only [mem_inter]
          tauto
        _ = K := by rw [tCore, inter_eq_right.mpr sCore]
    have balance := card_union_add_card_inter (S ∩ T) (S ∩ U)
    rw [whole, overlap] at balance
    have firstCore : K ⊆ S ∩ T := subset_inter (sCore) (tCore ▸ inter_subset_left)
    have secondCore : K ⊆ S ∩ U := subset_inter (sCore) (tCore ▸ inter_subset_right)
    have first := card_le_card firstCore
    have second := card_le_card secondCore
    omega
  have proper {S T : Finset (Fin k)} (mS : minimalWinner w q S)
      (mT : minimalWinner w q T) (opp : S.card % 2 ≠ T.card % 2) :
      (S ∩ T).card < S.card ∧ (S ∩ T).card < T.card := by
    have left : S ∩ T ⊂ S := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left, ?_⟩
      intro eq
      have same := minimal_same_of_subset mT (eq ▸ inter_subset_right) mS.1
      exact opp (by rw [same])
    have right : S ∩ T ⊂ T := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_right, ?_⟩
      intro eq
      have same := minimal_same_of_subset mS (eq ▸ inter_subset_left) mT.1
      exact opp (by rw [same])
    exact ⟨card_lt_card left, card_lt_card right⟩
  have bCore : K ⊆ B := coreEq ▸ inter_subset_left
  have dCore : K ⊆ D := coreEq ▸ inter_subset_right
  have meets {S : Finset (Fin k)} (mS : minimalWinner w q S) (sCore : K ⊆ S)
      (opp : S.card % 2 ≠ B.card % 2) :
      ((S ∩ B) \ K).Nonempty ∧ ((S ∩ D) \ K).Nonempty := by
    have cuts := split cover coreEq sCore
    have bProper := (proper mS mB opp).1
    have dProper := (proper mS mD (by omega)).1
    have bDiff := card_sdiff_add_card_eq_card (subset_inter (sCore) (bCore))
    have dDiff := card_sdiff_add_card_eq_card (subset_inter (sCore) (dCore))
    exact ⟨card_pos.mp (by omega), card_pos.mp (by omega)⟩
  obtain ⟨aB, aD⟩ := meets mA aCore abPar
  obtain ⟨cB, cD⟩ := meets mC cCore (by omega)
  have covered := incomparable_winners_cover_an_anchor_with_core rows complete changesBound
    mA mB mC mD cover (coreEq.symm ▸ core)
    (by simpa [coreEq, targetEq] using minimum)
    (by simpa [coreEq] using aB) (by simpa [coreEq] using cB)
    (by simpa [coreEq] using aD) (by simpa [coreEq] using cD) ac ca
  have orient {T U : Finset (Fin k)} (mT : minimalWinner w q T)
      (mU : minimalWinner w q U) (oppT : A.card % 2 ≠ T.card % 2)
      (tCover : T ∪ U = univ)
      (tCore : T ∩ U = K) (inside : T ⊆ A ∪ C) : False := by
    have coreT : K ⊆ T := tCore ▸ inter_subset_left
    have coreU : K ⊆ U := tCore ▸ inter_subset_right
    have tBound := card_le_card coreT
    have capA := proper mA mT oppT
    have capC := proper mC mT (by omega)
    have tCostA := mixed mA mT aCore coreT oppT
    have tCostC := mixed mC mT cCore coreT (by omega)
    let b := T.card - K.card
    let x := (A ∩ T).card - K.card
    let y := (C ∩ T).card - K.card
    let u := (A ∩ U).card - K.card
    let v := (C ∩ U).card - K.card
    let t := (A ∩ C ∩ T).card - K.card
    let z := (A ∩ C ∩ U).card - K.card
    have splitA : x + u = a := split tCover tCore aCore
    have splitC : y + v = c := split tCover tCore cCore
    have splitBoth : t + z = g := split tCover tCore core
    have uBothA : z ≤ u := Nat.sub_le_sub_right (card_le_card (fun _ hi =>
      mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hi).1).1, (mem_inter.mp hi).2⟩)) _
    have uBothC : z ≤ v := Nat.sub_le_sub_right (card_le_card (fun _ hi =>
      mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hi).1).2, (mem_inter.mp hi).2⟩)) _
    have unionT : A ∩ T ∪ C ∩ T = T := by
      ext i
      simp only [mem_union, mem_inter]
      exact ⟨fun h => h.elim And.right And.right, fun h => by
        rcases mem_union.mp (inside h) with hi | hi
        · exact Or.inl ⟨hi, h⟩
        · exact Or.inr ⟨hi, h⟩⟩
    have meetT : A ∩ T ∩ (C ∩ T) = A ∩ C ∩ T := by
      ext i
      simp only [mem_inter]
      exact ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2⟩,
        fun h => ⟨⟨h.1.1, h.2⟩, h.1.2, h.2⟩⟩
    have total := card_union_add_card_inter (A ∩ T) (C ∩ T)
    rw [unionT, meetT] at total
    have tNeU : T ≠ U := by
      intro eq
      rw [eq] at oppT
      have full : U = univ := by simpa [eq] using tCover
      have sub : A ⊆ U := by rw [full]; exact subset_univ _
      have equal := minimal_same_of_subset mU sub mA.1
      exact oppT (by rw [equal])
    have noBoth : ((A \ C) ∩ T).card ≤ 1 ∨ ((C \ A) ∩ T).card ≤ 1 := by
      by_contra! h
      obtain ⟨a, aIn, b, bIn, ab⟩ := one_lt_card.mp h.1
      obtain ⟨c, cIn, d, dIn, cd⟩ := one_lt_card.mp h.2
      obtain ⟨⟨aA, aC⟩, aT⟩ := (mem_inter.mp aIn).imp_left mem_sdiff.mp
      obtain ⟨⟨bA, bC⟩, bT⟩ := (mem_inter.mp bIn).imp_left mem_sdiff.mp
      obtain ⟨⟨cC, cA⟩, cT⟩ := (mem_inter.mp cIn).imp_left mem_sdiff.mp
      obtain ⟨⟨dC, dA⟩, dT⟩ := (mem_inter.mp dIn).imp_left mem_sdiff.mp
      exact two_private_axes_on_same_side_excluded rows complete changesBound
        mA mT mC mU (by simpa [tCore] using core) tCover tNeU aA aC bA bC cC cA dC dA ab cd
        (iff_of_true aT bT) (iff_of_true aT cT) (iff_of_true aT dT)
        positive costAC minimum
    have aPartition (S V : Finset (Fin k)) :
        ((S \ V) ∩ T).card + (S ∩ V ∩ T).card = (S ∩ T).card := by
      have inc : S ∩ V ∩ T ⊆ S ∩ T := fun _ h =>
        mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp h).1).1, (mem_inter.mp h).2⟩
      have eq : (S ∩ T) \ (S ∩ V ∩ T) = (S \ V) ∩ T := by
        ext i
        simp only [mem_sdiff, mem_inter]
        tauto
      have card := card_sdiff_add_card_eq_card inc
      simpa only [eq] using card
    have aParts := aPartition A C
    have cParts := aPartition C A
    rw [inter_comm C A] at cParts
    have xBound := card_le_card (subset_inter (aCore) (coreT))
    have yBound := card_le_card (subset_inter (cCore) (coreT))
    have tCoreBound := card_le_card (subset_inter (core) (coreT))
    have aCut : ((A \ C) ∩ T).card + t = x := by dsimp [t, x]; omega
    have cCut : ((C \ A) ∩ T).card + t = y := by dsimp [t, y]; omega
    have coveredBalance : b + t = x + y := by
      dsimp [b, t, x, y]
      omega
    obtain ⟨allGains, aSize, cSize⟩ := covered_anchor_contains_gains sumWitness
      splitA splitC splitBoth coveredBalance uBothA uBothC
      (show x < a by dsimp [x, a]; omega) (show y < c by dsimp [y, c]; omega)
      (show x < b by dsimp [x, b]; omega) (show y < b by dsimp [y, b]; omega)
      (show reduced + 1 ≤ b + a + (r - 1) * x by simpa only [b, a, x, Nat.add_comm a] using tCostA)
      (show reduced + 1 ≤ b + c + (r - 1) * y by simpa only [b, c, y, Nat.add_comm c] using tCostC)
      aCut cCut noBoth
    have allInside : A ∩ C ⊆ T := by
      have interEq : A ∩ C ∩ T = A ∩ C :=
        eq_of_subset_of_card_le inter_subset_left (by dsimp [t, g] at allGains; omega)
      exact interEq ▸ inter_subset_right
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < ((A ∩ C) \ K).card by
      have eq := card_sdiff_add_card_eq_card core
      omega)
    have aGap := card_sdiff_add_card_inter A C
    have cGap := card_sdiff_add_card_inter C A
    rw [inter_comm C A] at cGap
    have aPrivate : 2 ≤ (A \ C).card := by dsimp [a, g] at aSize; omega
    have cPrivate : 2 ≤ (C \ A).card := by dsimp [c, g] at cSize; omega
    have count : K.card + 1 < (A ∩ C).card := by omega
    exact same_side_multiple_gains_excluded (r := r) rows complete changesBound mA mT mC mU
      tCore tCover rfl core allInside (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2
      aPrivate cPrivate oppT (by omega) count positive
      (costAC.trans targetEq) (by simpa [targetEq] using minimum)
  rcases covered with b | d
  · exact orient mB mD abPar cover coreEq b
  · exact orient mD mB (by omega) (by rwa [union_comm]) (by rwa [inter_comm]) d

private theorem covered_nested_pair_excluded {k n r : ℕ} {w : Fin k → ℕ} {q target : ℕ}
    (rows : Fin (n + 1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    (minimum : ∀ S T, minimalWinner w q S → minimalWinner w q T →
      target ≤ carrierCost r S T)
    (radius : 3 ≤ r) (odd : r % 2 = 1)
    {A B C D : Finset (Fin k)} (opt : oppositeParityPairsAtCost (r := r) w q target A B C D)
    (distinct : A ≠ C) (cover : B ∪ D = univ) (nested : B ∩ D ⊂ A ∩ C) : False := by
  classical
  let K := B ∩ D
  have balance := card_sdiff_add_card_eq_card nested.subset
  have larger := card_lt_card nested
  have gainPos : 1 ≤ ((A ∩ C) \ K).card := by dsimp [K]; omega
  rcases eq_or_lt_of_le gainPos with one | many
  · obtain ⟨i, iden⟩ := card_eq_one.mp one.symm
    have iK : i ∉ K := (mem_sdiff.mp (iden.symm ▸ mem_singleton_self i)).2
    have increased := sdiff_union_of_subset nested.subset
    change ((A ∩ C) \ K) ∪ K = A ∩ C at increased
    rw [iden, singleton_union] at increased
    obtain ⟨mA, mB, mC, mD, costAC, costBD, acPar, bdPar, abPar⟩ := opt
    have targetEq : target = k + r * K.card := by
      simpa [carrierCost, cover, K] using costBD.symm
    exact covering_one_gain_excludes_opposite_optima rows complete bound rfl cover iK
      increased.symm distinct mA mB mC mD acPar abPar.symm (by omega) (by omega)
      (costAC.trans targetEq) (by simpa [targetEq] using minimum)
  · exact odd_radius_covering_tie_excluded rows complete bound radius odd
      cover rfl nested.subset (by dsimp [K] at many ⊢; omega) opt minimum

private theorem odd_radius_axis_exclusion {k n r : ℕ} (w : Fin k → ℕ) (q target : ℕ)
    (rows : Fin (n + 1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    (minimum : ∀ S T, minimalWinner w q S → minimalWinner w q T →
      target ≤ carrierCost r S T)
    (radius : 3 ≤ r) (odd : r % 2 = 1)
    (opt : ∃ A B C D, oppositeParityPairsAtCost (r := r) w q target A B C D) : False := by
  classical
  induction k using Nat.strong_induction_on generalizing n with
  | h k ih =>
    have reject {A B C D : Finset (Fin k)}
        (tie : oppositeParityPairsAtCost (r := r) w q target A B C D)
        (distinct : A ≠ C) (unions : A ∪ C ⊆ B ∪ D) (nested : B ∩ D ⊂ A ∩ C) : False := by
      by_cases cover : B ∪ D = univ
      · exact covered_nested_pair_excluded rows complete bound minimum radius odd
          tie distinct cover nested
      · obtain ⟨x, hx⟩ : ∃ x : Fin k, x ∉ B ∪ D := by
          by_contra! all
          exact cover (eq_univ_of_forall all)
        have positiveWidth := Nat.zero_lt_of_lt x.isLt
        have missing : x ∉ (A ∪ C) ∪ (B ∪ D) :=
          fun h => hx ((mem_union.mp h).elim (fun h' => unions h') id)
        exact no_opposite_optima_with_missing_axis (limit := k - 1) w q target rows
          complete bound minimum (by omega)
          (fun h m size weights selected all two lower witness =>
            ih h (by omega) weights selected all two lower witness)
          missing tie
    have lower := lower_bound_for_opposite_parity_minimal_winner_pairs (lower := k + 1)
      w q target rows complete bound minimum opt radius odd
      (fun _ _ _ _ witness distinct unions nested => (reject witness distinct unions nested).elim)
    omega

/-- The real grouped maximum gives the same floored tick at every odd radius. -/
theorem threshold_equal_floored_tick_at_odd_radius {k m r : ℕ}
    (w : Fin k → ℕ) (q D : ℕ)
    {M : Finset (Finset (Fin k))} (rows : Fin (m + 1) → ↥M) (onto : Function.Surjective rows)
    (threshold : ∀ S, S ∈ M ↔ minimalWinner w q S)
    (bound : ∀ g, (changes (groupMember rows) g).card ≤ 2)
    (odd : r % 2 = 1) :
    ∃ s : ℝ, IsGreatest (realScores M r rows) s ∧
      rectangleTick D r M rows = some (⌊(2 * ((r : ℝ) + 1) * D - (k : ℝ) * r + s) / 2⌋.toNat) := by
  apply threshold_equal_floored_tick_of_pair_exclusion w q D rows onto threshold bound odd
  intro target minimum opt
  by_cases one : r = 1
  · subst r
    obtain ⟨A, B, C, E, mA, mB, mC, mE, costAC, costBE, acPar, bePar, abPar⟩ := opt
    have a := minimum A A mA mA
    have b := minimum B B mB mB
    have c := minimum C C mC mC
    have e := minimum E E mE mE
    simp only [carrierCost_of_sizes (by decide : 1 ≤ 1), Nat.sub_self, zero_mul, Nat.add_zero]
      at a b c e costAC costBE
    omega
  · let R i := (rows i).val
    have complete (S : Finset (Fin k)) : minimalWinner w q S ↔ ∃ i, R i = S := by
      rw [← threshold]
      constructor
      · intro h
        obtain ⟨i, hi⟩ := onto ⟨S, h⟩
        exact ⟨i, congrArg Subtype.val hi⟩
      · rintro ⟨i, rfl⟩
        exact (rows i).property
    exact odd_radius_axis_exclusion w q target R complete (axis_changes_of_group_changes rows bound)
      minimum (by omega) odd opt

end D5.S3.Combinatorics.Polycubes.ThresholdOddRadiusTick
