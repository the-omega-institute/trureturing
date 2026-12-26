/- GID: D5/S3/Combinatorics/Polycubes/ThresholdCoveringOneGain
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/ThresholdCoveringOneGain
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Data.Finset.Card]
   utility: none
   digest: A covering pair with one gained intersection axis cannot tie the opposite parity. -/

import D5.S3.Combinatorics.Polycubes.ThresholdCoveringExchanges
import D5.S3.Combinatorics.Polycubes.ThresholdSevenCommonAxes

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.ThresholdCoveringOneGain

open Finset
open IntervalThresholdObstruction IntervalRowFiber ThresholdPairCarriers ThresholdComplementRows

open ThresholdCoveringExchanges ThresholdSevenCommonAxes

private theorem private_part_on_opposite_anchor_forces_exchange {k n r : ℕ}
    {w : Fin k → ℕ} {q : ℕ}
    (rows : Fin (n+1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    {A B C D K : Finset (Fin k)} {t z : Fin k}
    (mA : minimalWinner w q A) (mB : minimalWinner w q B)
    (mC : minimalWinner w q C) (mD : minimalWinner w q D)
    (core : B ∩ D = K) (cover : B ∪ D = univ)
    (tB : t ∈ B) (tK : t ∉ K) (meet : A ∩ C = insert t K)
    (aB : A ∩ B = insert t K) (cOut : C \ B = {z})
    (oppD : D.card % 2 ≠ A.card % 2)
    (lower : ∀ S T, minimalWinner w q S → minimalWinner w q T →
      k+r*K.card ≤ carrierCost r S T) : False := by
  classical
  have kB : K ⊆ B := core ▸ inter_subset_left
  have kD : K ⊆ D := core ▸ inter_subset_right
  have common : A ∩ C ⊆ B := meet ▸ insert_subset_iff.mpr ⟨tB,kB⟩
  have loc := cOut.symm ▸ (mem_singleton_self z : z ∈ ({z} : Finset (Fin k)))
  have zC := (mem_sdiff.mp loc).1
  have zB := (mem_sdiff.mp loc).2
  have missing : ∃ d ∈ D, d ∉ B ∧ d ∉ A ∧ d ∉ C := by
    by_contra! all
    have parts : D = K ∪ (A \ B) ∪ {z} := by
      ext d
      constructor
      · intro dD
        by_cases dB : d ∈ B
        · exact mem_union_left _ (mem_union_left _ (core ▸ mem_inter.mpr ⟨dB,dD⟩))
        · by_cases dA : d ∈ A
          · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨dA,dB⟩))
          · exact mem_union_right _ (cOut ▸ mem_sdiff.mpr ⟨all d dD dB dA,dB⟩)
      · intro h
        rcases mem_union.mp h with hKA | singleton
        · rcases mem_union.mp hKA with hK | hAB
          · exact kD hK
          · exact (mem_union.mp (cover.symm ▸ mem_univ d)).resolve_left (mem_sdiff.mp hAB).2
        · exact (mem_union.mp (cover.symm ▸ mem_univ d)).resolve_left
            (fun dB => zB (mem_singleton.mp singleton ▸ dB))
    have disj : Disjoint K (A \ B) :=
      disjoint_left.mpr (fun _ hK hAB => (mem_sdiff.mp hAB).2 (kB hK))
    have zAway : z ∉ K ∪ A \ B := by
      intro h
      rcases mem_union.mp h with hK | hAB
      · exact zB (kB hK)
      · exact zB (common (mem_inter.mpr ⟨(mem_sdiff.mp hAB).1,zC⟩))
    have disjZ : Disjoint (K ∪ A \ B) {z} := disjoint_singleton_right.mpr zAway
    have size := card_sdiff_add_card_inter A B
    rw [aB,card_insert_of_notMem tK] at size
    have same : D.card = A.card := by
      rw [parts,card_union_of_disjoint disjZ,card_union_of_disjoint disj,card_singleton]
      omega
    exact oppD (congrArg (fun x : ℕ => x % 2) same)
  obtain ⟨d,hd,dB,dA,dC⟩ := missing
  exact single_outside_axis_exchange_excluded rows complete bound mA mB mC mD
    core cover (subset_insert _ _) (mem_insert_self _ _) tK meet aB (Or.inr rfl) cOut hd dB dA dC lower

private theorem covering_one_gain_excluded_with_two_private_axes {k n r : ℕ}
    {w : Fin k → ℕ} {q : ℕ}
    (rows : Fin (n+1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    {A B C D K : Finset (Fin k)} {t : Fin k}
    (mA : minimalWinner w q A) (mB : minimalWinner w q B)
    (mC : minimalWinner w q C) (mD : minimalWinner w q D)
    (core : B ∩ D = K) (cover : B ∪ D = univ) (tK : t ∉ K)
    (meet : A ∩ C = insert t K)
    (privateA : 2 ≤ (A \ C).card) (privateC : 2 ≤ (C \ A).card)
    (acPar : A.card % 2 = C.card % 2)
    (bOpp : B.card % 2 ≠ A.card % 2) (dOpp : D.card % 2 ≠ A.card % 2)
    (radius : 1 ≤ r) (achieved : carrierCost r A C = k+r*K.card)
    (lower : ∀ S T, minimalWinner w q S → minimalWinner w q T →
      k+r*K.card ≤ carrierCost r S T) : False := by
  classical
  have coreIn : K ⊆ A ∩ C := meet.symm ▸ subset_insert t K
  have equalityTarget : carrierCost r C A = k+r*K.card := by
    simpa only [carrierCost,inter_comm C A,union_comm C A] using achieved
  have side {B D : Finset (Fin k)} (mB : minimalWinner w q B) (mD : minimalWinner w q D)
      (core : B ∩ D = K) (cover : B ∪ D = univ) (tB : t ∈ B)
      (bOpp : B.card % 2 ≠ A.card % 2) (dOpp : D.card % 2 ≠ A.card % 2) : False := by
    have kB : K ⊆ B := core ▸ inter_subset_left
    have onB : A ∩ C ⊆ B := meet ▸ insert_subset_iff.mpr ⟨tB,kB⟩
    have bd : B ≠ D := fun eq => tK (core ▸ mem_inter.mpr ⟨tB,eq ▸ tB⟩)
    have core' : B ∩ D ⊆ A ∩ C := core.symm ▸ coreIn
    have outside {X Y : Finset (Fin k)} (onB : X ∩ Y ⊆ B)
        (opposite : B.card % 2 ≠ X.card % 2) (mX : minimalWinner w q X) :
        ((X \ Y) \ B).Nonempty := by
      by_contra! empty
      have sub : X ⊆ B := by
        intro i hi
        by_contra iB
        have iY : i ∉ Y := fun iY => iB (onB (mem_inter.mpr ⟨hi,iY⟩))
        exact notMem_empty i (empty ▸ mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hi,iY⟩,iB⟩)
      have eq := minimal_same_of_subset mB sub mX.1
      exact opposite (congrArg (fun S : Finset (Fin k) => S.card % 2) eq.symm)
    have ao := outside onB bOpp mA
    have co := outside (Y := A) (by simpa only [inter_comm C A] using onB) (by rwa [← acPar]) mC
    have pure {A C : Finset (Fin k)} (mA : minimalWinner w q A) (mC : minimalWinner w q C)
        (meet : A ∩ C = insert t K) (privateA : 2 ≤ (A \ C).card)
        (dOpp : D.card % 2 ≠ A.card % 2) (cost : carrierCost r A C = k+r*K.card)
        (pureA : ¬ ((A \ C) ∩ B).Nonempty) (co : ((C \ A) \ B).Nonempty) : False := by
      have onB : A ∩ C ⊆ B := meet ▸ insert_subset_iff.mpr ⟨tB,kB⟩
      have core' : B ∩ D ⊆ A ∩ C := by rw [core,meet]; exact subset_insert _ _
      have aFace : A ∩ B = insert t K := by
        apply Subset.antisymm
        · intro i hi
          obtain ⟨iA,iB⟩ := mem_inter.mp hi
          have iC : i ∈ C := by
            by_contra h
            exact pureA ⟨i,mem_inter.mpr ⟨mem_sdiff.mpr ⟨iA,h⟩,iB⟩⟩
          exact meet ▸ mem_inter.mpr ⟨iA,iC⟩
        · intro i hi
          have each := mem_inter.mp (meet.symm ▸ hi)
          exact mem_inter.mpr ⟨each.1,onB (mem_inter.mpr each)⟩
      have pure_eq : (A \ C) \ B = A \ C := by
        apply Subset.antisymm sdiff_subset
        intro i hi
        exact mem_sdiff.mpr ⟨hi,fun iB => pureA ⟨i,mem_inter.mpr ⟨hi,iB⟩⟩⟩
      have other_eq : (C \ A) \ B = C \ B := by
        ext i
        constructor
        · intro h
          exact mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp h).1).1,(mem_sdiff.mp h).2⟩
        · intro h
          obtain ⟨iC,iB⟩ := mem_sdiff.mp h
          exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨iC,fun iA => iB (onB (mem_inter.mpr ⟨iA,iC⟩))⟩,iB⟩
      by_cases cMany : 1 < (C \ B).card
      · have aa : 1 < ((A \ C) \ B).card := by rw [pure_eq]; omega
        have cc : 1 < ((C \ A) \ B).card := by rwa [other_eq]
        obtain ⟨a,b,ha,hb,ab⟩ := one_lt_card_iff.mp aa
        obtain ⟨c,d,hc,hd,cd⟩ := one_lt_card_iff.mp cc
        obtain ⟨apriv,aB⟩ := mem_sdiff.mp ha
        obtain ⟨bpriv,bB⟩ := mem_sdiff.mp hb
        obtain ⟨cpriv,cB⟩ := mem_sdiff.mp hc
        obtain ⟨dpriv,dB⟩ := mem_sdiff.mp hd
        obtain ⟨aA,aC⟩ := mem_sdiff.mp apriv
        obtain ⟨bA,bC⟩ := mem_sdiff.mp bpriv
        obtain ⟨cC,cA⟩ := mem_sdiff.mp cpriv
        obtain ⟨dC,dA⟩ := mem_sdiff.mp dpriv
        exact two_private_axes_on_same_side_excluded rows complete bound mA mB mC mD
          core' cover bd aA aC bA bC cC cA dC dA ab cd
          (iff_of_false aB bB) (iff_of_false aB cB) (iff_of_false aB dB) radius cost lower
      · rw [other_eq] at co
        have one : (C \ B).card = 1 := by have pos := card_pos.mpr co; omega
        obtain ⟨z,hz⟩ := card_eq_one.mp one
        exact private_part_on_opposite_anchor_forces_exchange rows complete bound mA mB mC mD
          core cover tB tK meet aFace hz dOpp lower
    by_cases ai : ((A \ C) ∩ B).Nonempty
    · by_cases ci : ((C \ A) ∩ B).Nonempty
      · exact crossing_pairs_excluded_on_shared_anchor rows complete bound mA mB mC mD
          core' cover bd radius onB ai ao ci co achieved lower
      · exact pure mC mA (by simpa only [inter_comm C A] using meet)
          privateC (by rwa [← acPar]) equalityTarget ci ao
    · exact pure mA mC meet privateA dOpp achieved ai co
  by_cases tB : t ∈ B
  · exact side mB mD core cover tB bOpp dOpp
  · have tD := (mem_union.mp (cover.symm ▸ mem_univ t)).resolve_left tB
    exact side mD mB (by simpa only [inter_comm D B] using core)
      (by simpa only [union_comm D B] using cover) tD dOpp bOpp


theorem covering_one_gain_excludes_opposite_optima {k n r : ℕ} {w : Fin k → ℕ} {q : ℕ}
    (rows : Fin (n+1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    {A B C D K : Finset (Fin k)} {t : Fin k}
    (core : B ∩ D = K) (cover : B ∪ D = univ) (tK : t ∉ K)
    (meet : A ∩ C = insert t K) (hne : A ≠ C)
    (mA : minimalWinner w q A) (mB : minimalWinner w q B)
    (mC : minimalWinner w q C) (mD : minimalWinner w q D)
    (acPar : A.card % 2 = C.card % 2)
    (bOpp : B.card % 2 ≠ A.card % 2) (dOpp : D.card % 2 ≠ A.card % 2)
    (radius : 1 ≤ r) (achieved : carrierCost r A C = k+r*K.card)
    (lower : ∀ S T, minimalWinner w q S → minimalWinner w q T →
      k+r*K.card ≤ carrierCost r S T) : False := by
  classical
  have privateAxes (X Y : Finset (Fin k)) (ne : X ≠ Y)
      (mX : minimalWinner w q X) (mY : minimalWinner w q Y) : 0 < (X \ Y).card := by
    apply card_pos.mpr
    by_contra! empty
    exact ne (minimal_same_of_subset mY (sdiff_eq_empty_iff_subset.mp empty) mX.1)
  have pa := privateAxes A C hne mA mC
  have pc := privateAxes C A hne.symm mC mA
  have ca := card_sdiff_add_card_inter A C
  have cc := card_sdiff_add_card_inter C A
  rw [inter_comm C A,meet,card_insert_of_notMem tK] at cc
  rw [meet,card_insert_of_notMem tK] at ca
  by_cases smallA : (A \ C).card = 1
  · by_cases smallC : (C \ A).card = 1
    · have gained : ((A ∩ C) \ (B ∩ D)).card = 1 := by
        rw [core,meet]
        have diff : insert t K \ K = {t} := by ext i; simp [tK]
        rw [diff,card_singleton]
      exact singleton_carriers_impossible w q rows complete bound A B C D
        (cover.symm ▸ subset_univ _) (by rw [core,meet]; exact subset_insert _ _)
        gained smallA smallC bOpp dOpp mA mB mC mD
    · exact smaller_witness_at_a_common_core rows complete bound core cover tK meet
        (by omega) (by omega) acPar bOpp dOpp mA mB mC mD lower
  · by_cases smallC : (C \ A).card = 1
    · exact smaller_witness_at_a_common_core rows complete bound core cover tK
        (by rwa [inter_comm C A]) (by omega) (by omega) acPar.symm
        (by rwa [← acPar]) (by rwa [← acPar]) mC mB mA mD lower
    · exact covering_one_gain_excluded_with_two_private_axes rows complete bound mA mB mC mD
        core cover tK meet (by omega) (by omega) acPar bOpp dOpp radius achieved lower

end D5.S3.Combinatorics.Polycubes.ThresholdCoveringOneGain
