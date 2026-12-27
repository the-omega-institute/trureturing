/- GID: D5/S3/Combinatorics/Polycubes/ThresholdBalancedPrivateRows
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/ThresholdBalancedPrivateRows
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Data.Finset.Card]
   utility: none
   digest: An anchor exchange retains a private axis of a short witness across a split gain. -/

import D5.S3.Combinatorics.Polycubes.ThresholdCoveringExchanges

/-! An exchange with a short witness whose intersections with the anchors have equal size. -/

open Finset
open D5.S3.Combinatorics.Polycubes
open IntervalThresholdObstruction ThresholdPairCarriers IntervalRowFiber ThresholdComplementRows

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.ThresholdBalancedPrivateRows

open ThresholdCoveringExchanges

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

theorem split_gains_with_a_balanced_short_witness {k n r : ℕ}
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
    (minimum : ∀ U V, minimalWinner w q U → minimalWinner w q V → k + r * K.card ≤ carrierCost r U V) :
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

end D5.S3.Combinatorics.Polycubes.ThresholdBalancedPrivateRows
