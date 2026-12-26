/- GID: D5/S3/Combinatorics/Polycubes/ThresholdEightSingleAxis
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/ThresholdEightSingleAxis
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Data.Finset.Card]
   utility: none
   digest: Threshold exchanges exclude tied covers with one shared axis. -/

import D5.S3.Combinatorics.Polycubes.ThresholdCoveringExchanges

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.ThresholdEightSingleAxis

open Finset
open IntervalThresholdObstruction IntervalRowFiber ThresholdPairCarriers ThresholdComplementRows
open ThresholdCoveringExchanges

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
    have attained : carrierCost r A C = k+r := by
      have sizes := card_union_add_card_inter A C
      simp only [carrierCost, sizeI, Nat.mul_two]
      omega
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
        (meet : A ∩ C = {g,t}) (sizeA : 4 ≤ A.card)
        (oppD : D.card % 2 ≠ A.card % 2) (attained : carrierCost r A C = k+r)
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
        exact two_private_axes_on_same_side_excluded rows complete bound mA mB mC mD
          (by rw [core,meet]; simp) cover bd aA aC bA bC cC cA dC dA ab cd
          (iff_of_false aB bB) (iff_of_false aB cB) (iff_of_false aB dB) radius attained minimum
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
        exact single_outside_axis_exchange_excluded rows complete bound mA mB mC mD
          (t := t) core cover (by simp) (by simp) (by simpa using tg) meet aFace
          (Or.inr (by rw [pair_comm])) hz dD dB dA dC (by simpa using minimum)
    by_cases ai : ((A \ C) ∩ B).Nonempty
    · by_cases ci : ((C \ A) ∩ B).Nonempty
      · exact crossing_pairs_excluded_on_shared_anchor rows complete bound mA mB mC mD
          coreIn cover bd radius (meet.symm ▸ side) ai ao ci co attained minimum
      · exact solve mC mA (by rwa [inter_comm C A]) sizeC (by simpa [acPar] using oppD)
          (by simpa only [carrierCost, union_comm C A, inter_comm C A] using attained) ci ao
    · by_cases ci : ((C \ A) ∩ B).Nonempty
      · exact solve mA mC meet sizeA oppD attained ai co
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
        exact two_private_axes_on_same_side_excluded rows complete bound mA mB mC mD
          coreIn cover bd aA aC bA bC cC cA dC dA ab cd
          (iff_of_false aB bB) (iff_of_false aB cB) (iff_of_false aB dB)
          radius attained minimum
  by_cases tB : t ∈ B
  · exact support core cover tB oppB oppD mB mD
  · have tD := (mem_union.mp (cover.symm ▸ mem_univ t)).resolve_left tB
    exact support (by rwa [inter_comm D B]) (by rwa [union_comm D B]) tD oppD oppB mD mB

end D5.S3.Combinatorics.Polycubes.ThresholdEightSingleAxis
