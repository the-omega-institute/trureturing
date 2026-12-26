/- GID: D5/S3/Combinatorics/Polycubes/ThresholdCommonAxisRows
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/ThresholdCommonAxisRows
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Data.Finset.Card]
   utility: none
   digest: Two covering threshold anchors with a common axis exclude opposite parity minima. -/

import D5.S3.Combinatorics.Polycubes.ThresholdComplementRows

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.ThresholdCommonAxisRows

open Finset
open IntervalRowFiber IntervalThresholdObstruction ThresholdPairCarriers
open ThresholdComplementRows

private def weight {k : ℕ} (w : Fin k → ℕ) (S : Finset (Fin k)) :=
  ∑ i ∈ S, w i

private theorem wins_with_disjoint_core {k : ℕ} {w : Fin k → ℕ} {q : ℕ}
    {K S : Finset (Fin k)} (apart : Disjoint K S) :
    winning w (q - weight w K) S ↔ winning w q (K ∪ S) := by
  unfold winning
  rw [sum_union apart]
  change (q - weight w K ≤ weight w S) ↔ q ≤ weight w K + weight w S
  omega

private theorem absent_core_replacement_cannot_win {k r : ℕ} {w : Fin k → ℕ} {q : ℕ}
    (minimum : ∀ S T, minimalWinner w q S → minimalWinner w q T →
      k + r ≤ carrierCost r S T)
    {A S : Finset (Fin k)} (mA : minimalWinner w q A)
    (overlap : (S ∩ A).card ≤ 1)
    {x : Fin k} (missing : x ∉ S ∪ A) : ¬ winning w q S := by
  intro win
  obtain ⟨V, sub, mV⟩ := minimal_inside win
  have outside : x ∉ V ∪ A := fun hx => missing (union_subset_union sub Subset.rfl hx)
  have sup := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨subset_univ (V ∪ A), fun e => outside (e.symm ▸ mem_univ x)⟩)
  rw [card_univ, Fintype.card_fin] at sup
  have inter : (V ∩ A).card ≤ 1 :=
    (card_le_card (inter_subset_inter sub Subset.rfl)).trans overlap
  have product := Nat.mul_le_mul_left r inter
  have lower := minimum V A mV mA
  unfold carrierCost at lower
  omega

private theorem replacement_minimum_retains_core {k r : ℕ} {w : Fin k → ℕ} {q : ℕ}
    (minimum : ∀ S T, minimalWinner w q S → minimalWinner w q T →
      k + r ≤ carrierCost r S T)
    {A S W : Finset (Fin k)} (mA : minimalWinner w q A)
    (inside : W ⊆ S) (mW : minimalWinner w q W)
    {t x : Fin k} (outside : x ∉ S ∪ A)
    (overlap : (S.erase t ∩ A).card ≤ 1) : t ∈ W := by
  by_contra missing
  have sub : W ⊆ S.erase t := fun i hi => mem_erase.mpr
    ⟨fun eq => missing (eq ▸ hi),inside hi⟩
  have outside' : x ∉ S.erase t ∪ A :=
    fun h => outside (union_subset_union (erase_subset t S) Subset.rfl h)
  have lose := absent_core_replacement_cannot_win minimum mA overlap outside'
  exact lose (mW.1.trans (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)))

private theorem no_three_axis_winner_of_four_axis_optimum {k r : ℕ}
    {w : Fin k → ℕ} {q : ℕ} (width : k = r + 6) (positive : 1 ≤ r)
    (minimum : ∀ S T, minimalWinner w q S → minimalWinner w q T → k + r ≤ carrierCost r S T)
    {A S : Finset (Fin k)} (mA : minimalWinner w q A) (sizeA : A.card = 4)
    (sizeS : S.card ≤ 3) : ¬ winning w q S := by
  intro win
  obtain ⟨V, sub, mV⟩ := minimal_inside win
  have sizeV : V.card ≤ 3 := (card_le_card sub).trans sizeS
  have intSize : (V ∩ A).card ≤ 2 := by
    by_contra! large
    have interV : V ∩ A = V := eq_of_subset_of_card_le inter_subset_left (sizeV.trans large)
    have vA : V ⊆ A := interV ▸ inter_subset_right
    have vNe : V ≠ A := by
      intro eq
      rw [eq, sizeA] at sizeV
      omega
    exact mA.2 V (Finset.ssubset_iff_subset_ne.mpr ⟨vA,vNe⟩) mV.1
  have count := card_union_add_card_inter V A
  have cost := minimum V A mV mA
  unfold carrierCost at cost
  have select : (V ∩ A).card = 0 ∨ (V ∩ A).card = 1 ∨ (V ∩ A).card = 2 := by omega
  rcases select with h | h | h
  · rw [h, Nat.mul_zero] at cost
    omega
  · rw [h, Nat.mul_one] at cost
    omega
  · rw [h, Nat.mul_two] at cost
    omega

private theorem reduced_triple_lifts {k r : ℕ} {w : Fin k → ℕ} {q : ℕ}
    (width : k = r + 6) (positive : 1 ≤ r)
    (minimum : ∀ S T, minimalWinner w q S → minimalWinner w q T → k + r ≤ carrierCost r S T)
    {A S : Finset (Fin k)} (mA : minimalWinner w q A) (sizeA : A.card = 4)
    {t : Fin k} (tS : t ∉ S) (sizeS : S.card = 3) (win : winning w (q - w t) S) :
    minimalWinner w q (insert t S) := by
  classical
  have apart : Disjoint ({t} : Finset (Fin k)) S := disjoint_singleton_left.mpr tS
  have size : (insert t S).card = 4 := by rw [card_insert_of_notMem tS, sizeS]
  have win_original := (wins_with_disjoint_core (w := w) (q := q) apart).mp
    (by simpa [weight] using win)
  refine ⟨by simpa using win_original, fun R sub => ?_⟩
  have less := card_lt_card sub
  exact no_three_axis_winner_of_four_axis_optimum width positive minimum mA sizeA (by omega)

private theorem lifted_small_anchor_incomparable {k : ℕ} {w : Fin k → ℕ} {q : ℕ}
    {B D S : Finset (Fin k)} {z t a : Fin k}
    (zB : z ∈ B) (zD : z ∈ D) (tB : t ∈ B) (aB : a ∉ B)
    (cover : B ∪ D = univ) (zS : z ∈ S)
    (minB : minimalWinner w q B) (minD : minimalWinner w q D)
    (minA : minimalWinner w q ({z,t,a} : Finset (Fin k))) (minS : minimalWinner w q S)
    (neB : S ≠ B) (neD : S ≠ D) (neA : S ≠ {z,t,a}) :
    (¬ towardComplement B S {z,t,a}) ∧ (¬ towardComplement B {z,t,a} S) := by
  constructor
  · rintro ⟨left, right⟩
    have tS : t ∈ S := (mem_inter.mp (left (mem_inter.mpr ⟨by simp,tB⟩))).1
    by_cases aS : a ∈ S
    · exact neA (minimal_same_of_subset minS
        (insert_subset_iff.mpr ⟨zS,insert_subset_iff.mpr ⟨tS,singleton_subset_iff.mpr aS⟩⟩)
        minA.1).symm
    · apply neB (minimal_same_of_subset minB ?_ minS.1)
      intro i hi
      by_contra ib
      have im := (mem_sdiff.mp (right (mem_sdiff.mpr ⟨hi,ib⟩))).1
      rcases mem_insert.mp im with rfl | rest
      · exact ib zB
      rcases mem_insert.mp rest with rfl | last
      · exact ib tB
      · exact aS (mem_singleton.mp last ▸ hi)
  · rintro ⟨left, right⟩
    have aS : a ∈ S := (mem_sdiff.mp (right (mem_sdiff.mpr ⟨by simp,aB⟩))).1
    by_cases tS : t ∈ S
    · exact neA (minimal_same_of_subset minS
        (insert_subset_iff.mpr ⟨zS,insert_subset_iff.mpr ⟨tS,singleton_subset_iff.mpr aS⟩⟩)
        minA.1).symm
    · apply neD (minimal_same_of_subset minD ?_ minS.1)
      intro i hi
      by_cases ib : i ∈ B
      · have im := (mem_inter.mp (left (mem_inter.mpr ⟨hi,ib⟩))).1
        rcases mem_insert.mp im with rfl | rest
        · exact zD
        rcases mem_insert.mp rest with rfl | last
        · exact (tS hi).elim
        · exact (aB (mem_singleton.mp last ▸ ib)).elim
      · have all : i ∈ B ∪ D := cover.symm ▸ mem_univ i
        exact (mem_union.mp all).resolve_left ib

private theorem lifted_small_anchor_blocks_large_companion {k n r : ℕ}
    {w : Fin k → ℕ} {q : ℕ}
    (rows : Fin (n + 1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    (minimum : ∀ S T, minimalWinner w q S → minimalWinner w q T →
      k + r ≤ carrierCost r S T)
    {B D C : Finset (Fin k)} {z t a : Fin k}
    (core : B ∩ D = {z}) (cover : B ∪ D = univ)
    (tB : t ∈ B) (tD : t ∉ D) (aB : a ∉ B)
    (meet : ({z,t,a} : Finset (Fin k)) ∩ C = {z,t}) (large : 3 < C.card)
    (minB : minimalWinner w q B) (minD : minimalWinner w q D)
    (minA : minimalWinner w q ({z,t,a} : Finset (Fin k))) (minC : minimalWinner w q C)
    (cB : C ≠ B) : False := by
  classical
  have zCore : z ∈ B ∩ D := by rw [core]; simp
  obtain ⟨zB,zD⟩ := mem_inter.mp zCore
  have zt : z ≠ t := fun eq => tD (eq ▸ zD)
  have zC : z ∈ C := by
    have hz : z ∈ ({z,t,a} : Finset (Fin k)) ∩ C := by rw [meet]; simp
    exact (mem_inter.mp hz).2
  have tC : t ∈ C := by
    have ht : t ∈ ({z,t,a} : Finset (Fin k)) ∩ C := by rw [meet]; simp
    exact (mem_inter.mp ht).2
  have cD : C ≠ D := fun eq => tD (eq ▸ tC)
  have cA : C ≠ {z,t,a} := by
    intro eq
    rw [eq] at large
    have outer := card_insert_le z ({t,a} : Finset (Fin k))
    have inner := card_insert_le t ({a} : Finset (Fin k))
    simp only [card_singleton] at inner
    omega
  have bNe : B ≠ D := fun eq => tD (eq ▸ tB)
  have core_sub {S : Finset (Fin k)} (mem : z ∈ S) : B ∩ D ⊆ S := by
    rw [core]
    exact singleton_subset_iff.mpr mem
  obtain ⟨d,dC,dB⟩ : ∃ d ∈ C, d ∉ B := by
    by_contra! sub
    exact cB (minimal_same_of_subset minB sub minC.1)
  have dD : d ∈ D := by
    have all : d ∈ B ∪ D := cover.symm ▸ mem_univ d
    exact (mem_union.mp all).resolve_left dB
  have dz : d ≠ z := fun eq => dB (eq.symm ▸ zB)
  have dt : d ≠ t := fun eq => dB (eq.symm ▸ tB)
  have da : d ≠ a := by
    intro eq
    have inside : d ∈ ({z,t,a} : Finset (Fin k)) ∩ C := mem_inter.mpr ⟨by simp [eq],dC⟩
    rw [meet] at inside
    simpa [dz,dt] using inside
  let R := (B.erase t).erase z
  let S := D.erase d
  have separate : Disjoint S R := by
    apply disjoint_left.mpr
    intro i iS iR
    have iz := (mem_erase.mp iR).1
    have both : i ∈ B ∩ D := mem_inter.mpr ⟨mem_of_mem_erase (mem_of_mem_erase iR),mem_of_mem_erase iS⟩
    rw [core] at both
    exact iz (mem_singleton.mp both)
  have splitB : weight w R + w z + w t = weight w B := by
    unfold weight
    rw [sum_erase_add _ w (mem_erase.mpr ⟨zt,zB⟩),sum_erase_add _ w tB]
  have splitD : weight w S + w d = weight w D := sum_erase_add D w dD
  have fall : weight w R < w d := by
    by_contra! grow
    have win : winning w q (S ∪ R) := by
      have dWin : q ≤ weight w D := minD.1
      unfold winning
      rw [sum_union separate]
      change q ≤ weight w S + weight w R
      omega
    obtain ⟨W,sub,minW⟩ := minimal_inside win
    have nott : t ∉ S ∪ R := by
      intro h
      rcases mem_union.mp h with hs | hr
      · exact tD (mem_of_mem_erase hs)
      · exact (mem_erase.mp (mem_of_mem_erase hr)).1 rfl
    have notd : d ∉ S ∪ R := by
      intro h
      rcases mem_union.mp h with hs | hr
      · exact (mem_erase.mp hs).1 rfl
      · exact dB (mem_of_mem_erase (mem_of_mem_erase hr))
    have missing : d ∉ (S ∪ R) ∪ ({z,t,a} : Finset (Fin k)) := by
      simp [notd,dz,dt,da]
    have overlap : (((S ∪ R).erase z) ∩ ({z,t,a} : Finset (Fin k))).card ≤ 1 := by
      have subA : ((S ∪ R).erase z) ∩ ({z,t,a} : Finset (Fin k)) ⊆ {a} := by
        intro i hi
        obtain ⟨hz,ha⟩ := mem_inter.mp hi
        rcases mem_insert.mp ha with eq | ht
        · exact ((mem_erase.mp hz).1 eq).elim
        rcases mem_insert.mp ht with rfl | last
        · exact (nott (mem_of_mem_erase hz)).elim
        · exact last
      simpa using card_le_card subA
    have zW := replacement_minimum_retains_core minimum minA sub minW missing overlap
    have wB : W ≠ B := fun eq => nott (sub (eq.symm ▸ tB))
    have wD : W ≠ D := fun eq => notd (sub (eq.symm ▸ dD))
    have wA : W ≠ {z,t,a} := fun eq => nott (sub (eq.symm ▸ (by simp : t ∈ ({z,t,a} : Finset _))))
    have nWA := lifted_small_anchor_incomparable zB zD tB aB cover zW minB minD minA minW wB wD wA
    have nCA := lifted_small_anchor_incomparable zB zD tB aB cover zC minB minD minA minC cB cD cA
    have nWC : ¬ towardComplement B W C := fun h =>
      nott (sub (mem_inter.mp (h.1 (mem_inter.mpr ⟨tC,tB⟩))).1)
    have nCW : ¬ towardComplement B C W := fun h =>
      notd (sub (mem_sdiff.mp (h.2 (mem_sdiff.mpr ⟨dC,dB⟩))).1)
    apply covering_anchors_avoid_three_incomparable rows complete bound minB minD cover bNe ![{z,t,a},C,W]
    · intro i
      fin_cases i <;> first | exact minA | exact minC | exact minW
    · intro i
      fin_cases i <;> apply core_sub <;> first | exact zC | exact zW | simp
    · intro i j ne
      fin_cases i <;> fin_cases j <;>
        first | exact (ne rfl).elim | exact nWA.1 | exact nWA.2 |
          exact nCA.1 | exact nCA.2 | exact nWC | exact nCW
  have tripleWin : winning w q ({z,t,d} : Finset (Fin k)) := by
    have bWin : q ≤ weight w B := minB.1
    unfold winning
    rw [sum_insert (by simp [zt,dz.symm]), sum_insert (by simp [dt.symm]), sum_singleton]
    omega
  have sub : ({z,t,d} : Finset (Fin k)) ⊆ C :=
    insert_subset_iff.mpr ⟨zC,insert_subset_iff.mpr ⟨tC,singleton_subset_iff.mpr dC⟩⟩
  have eq := minimal_same_of_subset minC sub tripleWin
  rw [← eq] at large
  have outer := card_insert_le z ({t,d} : Finset (Fin k))
  have inner := card_insert_le t ({d} : Finset (Fin k))
  simp only [card_singleton] at inner
  omega

private theorem shared_core_comparison_iff {k : ℕ} {B S T : Finset (Fin k)} {z : Fin k}
    (zB : z ∈ B) (zS : z ∉ S) (zT : z ∉ T) :
    towardComplement B (insert z S) (insert z T) ↔ towardComplement B S T := by
  classical
  have outside : ∀ U : Finset (Fin k), insert z U \ B = U \ B := by
    intro U
    ext x
    simp only [mem_sdiff,mem_insert]
    constructor
    · rintro ⟨rfl | mem, notB⟩
      · exact (notB zB).elim
      · exact ⟨mem,notB⟩
    · rintro ⟨mem,notB⟩
      exact ⟨Or.inr mem,notB⟩
  unfold towardComplement
  rw [outside S, outside T]
  constructor
  · rintro ⟨incl,out⟩
    refine ⟨?_,out⟩
    intro x hx
    obtain ⟨xt,xb⟩ := mem_inter.mp hx
    have mem := mem_inter.mp (incl (mem_inter.mpr ⟨mem_insert_of_mem xt,xb⟩))
    refine mem_inter.mpr ⟨(mem_insert.mp mem.1).resolve_left ?_,xb⟩
    exact fun eq => zT (eq ▸ xt)
  · rintro ⟨incl,out⟩
    refine ⟨?_,out⟩
    intro x hx
    obtain ⟨xt,xb⟩ := mem_inter.mp hx
    rcases mem_insert.mp xt with rfl | mem
    · exact mem_inter.mpr ⟨mem_insert_self _ _, zB⟩
    · exact mem_inter.mpr ⟨mem_insert_of_mem (mem_inter.mp (incl (mem_inter.mpr ⟨mem,xb⟩))).1,xb⟩

private theorem shared_core_triple_exchange {k n r : ℕ} {w : Fin k → ℕ} {q : ℕ}
    (rows : Fin (n + 1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    (width : k = r + 6) (positive : 1 ≤ r)
    (minimum : ∀ S T, minimalWinner w q S → minimalWinner w q T →
      k + r ≤ carrierCost r S T)
    {B D A C W : Finset (Fin k)} {z : Fin k}
    (core : B ∩ D = {z}) (cover : B ∪ D = univ) (bNe : B ≠ D)
    (minB : minimalWinner w q B) (minD : minimalWinner w q D)
    (zA : z ∉ A) (zC : z ∉ C) (zW : z ∉ W)
    (sizeA : A.card = 3) (sizeW : W.card = 3)
    (minA : minimalWinner w q (insert z A)) (minC : minimalWinner w q (insert z C))
    (winW : winning w (q - w z) W)
    (ac : ¬ towardComplement B A C) (ca : ¬ towardComplement B C A)
    (aw : ¬ towardComplement B A W) (wa : ¬ towardComplement B W A)
    (cw : ¬ towardComplement B C W) (wc : ¬ towardComplement B W C) : False := by
  classical
  have zCore : z ∈ B ∩ D := by rw [core]; simp
  have zB := (mem_inter.mp zCore).1
  have fullA : (insert z A).card = 4 := by rw [card_insert_of_notMem zA,sizeA]
  have minW := reduced_triple_lifts width positive minimum minA fullA zW sizeW winW
  have act := ac ∘ (shared_core_comparison_iff zB zA zC).mp
  have cat := ca ∘ (shared_core_comparison_iff zB zC zA).mp
  have awt := aw ∘ (shared_core_comparison_iff zB zA zW).mp
  have wat := wa ∘ (shared_core_comparison_iff zB zW zA).mp
  have cwt := cw ∘ (shared_core_comparison_iff zB zC zW).mp
  have wct := wc ∘ (shared_core_comparison_iff zB zW zC).mp
  apply covering_anchors_avoid_three_incomparable rows complete bound minB minD cover bNe
    ![insert z A, insert z C, insert z W]
  · intro i
    fin_cases i <;> first | exact minA | exact minC | exact minW
  · intro i
    rw [core]
    apply singleton_subset_iff.mpr
    fin_cases i <;> simp
  · intro i j ne
    fin_cases i <;> fin_cases j <;> first
      | exact (ne rfl).elim
      | exact act | exact cat | exact awt | exact wat | exact cwt | exact wct

private theorem mixed_core_replacement {k r : ℕ} {w : Fin k → ℕ} {q : ℕ}
    (minimum : ∀ S T, minimalWinner w q S → minimalWinner w q T →
      k + r ≤ carrierCost r S T)
    {B D : Finset (Fin k)} {z t x c d : Fin k}
    (core : B ∩ D = {z})
    (minB : minimalWinner w q B) (minD : minimalWinner w q D)
    (minC : minimalWinner w q ({z,t,x,c} : Finset (Fin k)))
    (tB : t ∈ B) (xB : x ∈ B) (dD : d ∈ D)
    (cB : c ∉ B) (dB : d ∉ B)
    (zt : z ≠ t) (zx : z ≠ x) (tx : t ≠ x) (dc : d ≠ c)
    (loss : w z + w t + w x + w d < q) :
    ∃ W, minimalWinner w q W ∧ z ∈ W ∧ t ∉ W ∧
      ∃ u ∈ W, u ∈ B ∧ u ≠ z ∧ u ≠ t ∧ u ≠ x := by
  classical
  have zB : z ∈ B := by
    have h : z ∈ B ∩ D := by rw [core]; exact mem_singleton_self z
    exact (mem_inter.mp h).1
  let R := ((B.erase z).erase t).erase x
  let S := D.erase d
  have disj : Disjoint S R := by
    apply disjoint_left.mpr
    intro i iS iR
    have ir : i ∈ B ∧ i ≠ z ∧ i ≠ t ∧ i ≠ x := by
      simpa [R, mem_erase, and_assoc, and_left_comm, and_comm] using iR
    have common := mem_inter.mpr ⟨ir.1, mem_of_mem_erase iS⟩
    rw [core] at common
    exact ir.2.1 (mem_singleton.mp common)
  have splitB : weight w R + w x + w t + w z = weight w B := by
    unfold R weight
    rw [sum_erase_add _ w (by simp [mem_erase, zx.symm, tx.symm, xB]),
      sum_erase_add _ w (by simp [mem_erase, zt.symm, tB]), sum_erase_add _ w zB]
  have splitD : weight w S + w d = weight w D := sum_erase_add _ w dD
  have winB : q ≤ weight w B := minB.1
  have winD : q ≤ weight w D := minD.1
  have win : winning w q (S ∪ R) := by
    change q ≤ ∑ i ∈ S ∪ R, w i
    rw [sum_union disj]
    change q ≤ weight w S + weight w R
    omega
  obtain ⟨W, sub, minW⟩ := minimal_inside win
  have tD : t ∉ D := by
    intro ht
    have common := mem_inter.mpr ⟨tB, ht⟩
    rw [core] at common
    exact zt (mem_singleton.mp common).symm
  have xD : x ∉ D := by
    intro hx
    have common := mem_inter.mpr ⟨xB, hx⟩
    rw [core] at common
    exact zx (mem_singleton.mp common).symm
  have nott : t ∉ W := by
    intro ht
    rcases mem_union.mp (sub ht) with hS | hR
    · exact tD (mem_of_mem_erase hS)
    · simpa [R, mem_erase] using hR
  have missing : d ∉ (S ∪ R) ∪ ({z,t,x,c} : Finset (Fin k)) := by
    have dz : d ≠ z := fun h => dB (h.symm ▸ zB)
    have dt : d ≠ t := fun h => dB (h.symm ▸ tB)
    have dx : d ≠ x := fun h => dB (h.symm ▸ xB)
    simp [R, S, dz, dt, dx, dc, dB]
  have overlap : (((S ∪ R).erase z) ∩ ({z,t,x,c} : Finset (Fin k))).card ≤ 1 := by
    have only : ((S ∪ R).erase z) ∩ ({z,t,x,c} : Finset (Fin k)) ⊆ {c} := by
      intro i hi
      obtain ⟨inReplacement, inC⟩ := mem_inter.mp hi
      obtain ⟨neZ, inUnion⟩ := mem_erase.mp inReplacement
      simp only [mem_insert, mem_singleton] at inC ⊢
      rcases inC with rfl | rfl | rfl | eq
      · exact (neZ rfl).elim
      · exact (by simpa [R, S, tD] using inUnion : False).elim
      · exact (by simpa [R, S, xD] using inUnion : False).elim
      · exact eq
    simpa using card_le_card only
  have zW := replacement_minimum_retains_core minimum minC sub minW missing overlap
  obtain ⟨u, uW, uR⟩ : ∃ u ∈ W, u ∈ R := by
    by_contra! none
    have inS : W ⊆ S := fun j hj => (mem_union.mp (sub hj)).resolve_right (none j hj)
    exact minD.2 W (inS.trans_ssubset (erase_ssubset dD)) minW.1
  have all : u ∈ B ∧ u ≠ z ∧ u ≠ t ∧ u ≠ x := by
    simpa [R, mem_erase, and_assoc, and_left_comm, and_comm] using uR
  exact ⟨W, minW, zW, nott, u, uW, all⟩

private theorem against_inside {k : ℕ} {B S T : Finset (Fin k)} {i : Fin k}
    (inB : i ∈ B) (inT : i ∈ T) (outS : i ∉ S) : ¬ towardComplement B S T :=
  fun h => outS (mem_inter.mp (h.1 (mem_inter.mpr ⟨inT, inB⟩))).1

private theorem against_outside {k : ℕ} {B S T : Finset (Fin k)} {i : Fin k}
    (outB : i ∉ B) (inS : i ∈ S) (outT : i ∉ T) : ¬ towardComplement B S T :=
  fun h => outT (mem_sdiff.mp (h.2 (mem_sdiff.mpr ⟨inS, outB⟩))).1

private theorem mixed_core_triples_obstruction {k n r : ℕ} {w : Fin k → ℕ} {q : ℕ}
    (rows : Fin (n + 1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    (width : k = r + 6) (positive : 1 ≤ r)
    (minimum : ∀ S T, minimalWinner w q S → minimalWinner w q T →
      k + r ≤ carrierCost r S T)
    {B D : Finset (Fin k)} {z t x a b c d : Fin k}
    (core : B ∩ D = {z}) (cover : B ∪ D = univ) (bNe : B ≠ D)
    (minB : minimalWinner w q B) (minD : minimalWinner w q D)
    (minA : minimalWinner w q ({z,t,a,b} : Finset (Fin k)))
    (minC : minimalWinner w q ({z,t,x,c} : Finset (Fin k)))
    (tB : t ∈ B) (xB : x ∈ B) (dD : d ∈ D)
    (aB : a ∉ B) (bB : b ∉ B) (cB : c ∉ B) (dB : d ∉ B)
    (zt : z ≠ t) (zx : z ≠ x) (tx : t ≠ x) (ab : a ≠ b)
    (ac : a ≠ c) (bc : b ≠ c) (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c) :
    False := by
  classical
  have zB : z ∈ B := by
    have h : z ∈ B ∩ D := by rw [core]; simp
    exact (mem_inter.mp h).1
  have za : z ≠ a := fun e => aB (e ▸ zB)
  have zb : z ≠ b := fun e => bB (e ▸ zB)
  have zc : z ≠ c := fun e => cB (e ▸ zB)
  have zd : z ≠ d := fun e => dB (e ▸ zB)
  have ta : t ≠ a := fun e => aB (e ▸ tB)
  have tb : t ≠ b := fun e => bB (e ▸ tB)
  have tc : t ≠ c := fun e => cB (e ▸ tB)
  have td : t ≠ d := fun e => dB (e ▸ tB)
  have xa : x ≠ a := fun e => aB (e ▸ xB)
  have xc : x ≠ c := fun e => cB (e ▸ xB)
  have xd : x ≠ d := fun e => dB (e ▸ xB)
  let A : Finset (Fin k) := {z,t,a,b}
  let C : Finset (Fin k) := {z,t,x,c}
  have sizeA : A.card = 4 := by
    rw [card_insert_of_notMem (by simp [zt,za,zb]), card_insert_of_notMem (by simp [ta,tb]),
      card_pair ab]
  have nAC : ¬ towardComplement B A C :=
    against_outside (i := a) aB (by simp [A]) (by simp [C,za.symm,ta.symm,xa.symm,ac])
  have nCA : ¬ towardComplement B C A :=
    against_outside (i := c) cB (by simp [C]) (by simp [A,zc.symm,tc.symm,ac.symm,bc.symm])
  have three (W : Finset (Fin k)) (minW : minimalWinner w q W) (zW : z ∈ W)
      (aw : ¬ towardComplement B A W) (wa : ¬ towardComplement B W A)
      (cw : ¬ towardComplement B C W) (wc : ¬ towardComplement B W C) : False := by
    apply covering_anchors_avoid_three_incomparable rows complete bound minB minD cover bNe ![A,C,W]
    · intro i
      fin_cases i <;> first | exact minA | exact minC | exact minW
    · intro i
      rw [core]
      apply singleton_subset_iff.mpr
      fin_cases i <;> simp [A,C,zW]
    · intro i j ne
      fin_cases i <;> fin_cases j <;> first
        | exact (ne rfl).elim
        | exact nAC | exact nCA | exact aw | exact wa | exact cw | exact wc
  by_cases cross : q ≤ w z + w t + w x + w d
  · let W : Finset (Fin k) := {z,t,x,d}
    have sizeW : W.card = 4 := by
      rw [card_insert_of_notMem (by simp [zt,zx,zd]), card_insert_of_notMem (by simp [tx,td]),
        card_pair xd]
    have minW : minimalWinner w q W := by
      refine ⟨?_, fun S proper => no_three_axis_winner_of_four_axis_optimum width positive
        minimum minA sizeA (by have lt := card_lt_card proper; omega)⟩
      change q ≤ weight w W
      unfold W weight
      rw [sum_insert (by simp [zt,zx,zd]), sum_insert (by simp [tx,td]),
        sum_insert (by simp [xd]), sum_singleton]
      omega
    exact three W minW (by simp [W])
      (against_outside (i := a) aB (by simp [A]) (by simp [W,za.symm,ta.symm,xa.symm,da.symm]))
      (against_outside (i := d) dB (by simp [W]) (by simp [A,zd.symm,td.symm,da,db]))
      (against_outside (i := c) cB (by simp [C]) (by simp [W,zc.symm,tc.symm,xc.symm,dc.symm]))
      (against_outside (i := d) dB (by simp [W]) (by simp [C,zd.symm,td.symm,xd.symm,dc]))
  · obtain ⟨W,minW,zW,tW,u,uW,uB,uz,ut,ux⟩ := mixed_core_replacement minimum core minB
      minD minC tB xB dD cB dB zt zx tx dc (Nat.lt_of_not_ge cross)
    have ua : u ≠ a := fun e => aB (e ▸ uB)
    have ub : u ≠ b := fun e => bB (e ▸ uB)
    have uc : u ≠ c := fun e => cB (e ▸ uB)
    exact three W minW zW
      (against_inside (i := u) uB uW (by simp [A,uz,ut,ua,ub]))
      (against_inside (i := t) tB (by simp [A]) tW)
      (against_inside (i := u) uB uW (by simp [C,uz,ut,ux,uc]))
      (against_inside (i := t) tB (by simp [C]) tW)

private theorem anchor_comparison_eq_of_equal_sizes {k : ℕ} {B S T : Finset (Fin k)}
    (inside : (S ∩ B).card = (T ∩ B).card) (outside : (S \ B).card = (T \ B).card)
    (compare : towardComplement B S T) : S = T := by
  have sameInside : T ∩ B = S ∩ B := eq_of_subset_of_card_le compare.1 inside.le
  have sameOutside : S \ B = T \ B := eq_of_subset_of_card_le compare.2 outside.ge
  ext j
  by_cases hB : j ∈ B
  · have h := Finset.ext_iff.mp sameInside j
    simpa [mem_inter, hB] using h.symm
  · have h := Finset.ext_iff.mp sameOutside j
    simpa [mem_sdiff, hB] using h

private theorem same_core_triples_obstruction {k n r : ℕ} {w : Fin k → ℕ} {q : ℕ}
    (rows : Fin (n + 1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    (width : k = r + 6) (positive : 1 ≤ r)
    (minimum : ∀ S T, minimalWinner w q S → minimalWinner w q T →
      k + r ≤ carrierCost r S T)
    {B D : Finset (Fin k)} {z t a b c d : Fin k}
    (core : B ∩ D = {z}) (cover : B ∪ D = univ) (bNe : B ≠ D)
    (minB : minimalWinner w q B) (minD : minimalWinner w q D)
    (minA : minimalWinner w q (insert z ({t,a,b} : Finset (Fin k))))
    (minC : minimalWinner w q (insert z ({t,c,d} : Finset (Fin k))))
    (sameClass : a ∈ B ↔ c ∈ B) (bB : b ∉ B) (dB : d ∉ B)
    (distinct : Function.Injective (![z,t,a,b,c,d] : Fin 6 → Fin k)) : False := by
  classical
  have neq {i j : Fin 6} (h : i ≠ j) : (![z,t,a,b,c,d] : Fin 6 → Fin k) i ≠
      (![z,t,a,b,c,d] : Fin 6 → Fin k) j := fun eq => h (distinct eq)
  have zt : z ≠ t := neq (i := 0) (j := 1) (by decide)
  have za : z ≠ a := neq (i := 0) (j := 2) (by decide)
  have zb : z ≠ b := neq (i := 0) (j := 3) (by decide)
  have zc : z ≠ c := neq (i := 0) (j := 4) (by decide)
  have zd : z ≠ d := neq (i := 0) (j := 5) (by decide)
  have ta : t ≠ a := neq (i := 1) (j := 2) (by decide)
  have tb : t ≠ b := neq (i := 1) (j := 3) (by decide)
  have tc : t ≠ c := neq (i := 1) (j := 4) (by decide)
  have td : t ≠ d := neq (i := 1) (j := 5) (by decide)
  have ab : a ≠ b := neq (i := 2) (j := 3) (by decide)
  have ac : a ≠ c := neq (i := 2) (j := 4) (by decide)
  have ad : a ≠ d := neq (i := 2) (j := 5) (by decide)
  have bc : b ≠ c := neq (i := 3) (j := 4) (by decide)
  have bd : b ≠ d := neq (i := 3) (j := 5) (by decide)
  have cd : c ≠ d := neq (i := 4) (j := 5) (by decide)
  let A : Finset (Fin k) := {t,a,b}
  let C : Finset (Fin k) := {t,c,d}
  have zA : z ∉ A := by simp [A,zt,za,zb]
  have zC : z ∉ C := by simp [C,zt,zc,zd]
  have tripleCard {i j : Fin k} (ti : t ≠ i) (tj : t ≠ j) (ij : i ≠ j) :
      ({t,i,j} : Finset (Fin k)).card = 3 := by
    rw [card_insert_of_notMem (by simp [ti,tj]), card_pair ij]
  have insideEq {i j p s : Fin k} (ti : t ≠ i) (tp : t ≠ p)
      (jB : j ∉ B) (sB : s ∉ B) (same : i ∈ B ↔ p ∈ B) :
      (({t,i,j} : Finset (Fin k)) ∩ B).card = (({t,p,s} : Finset (Fin k)) ∩ B).card := by
    have inter {i j : Fin k} (jB : j ∉ B) :
        ({t,i,j} : Finset (Fin k)) ∩ B = ({t,i} : Finset (Fin k)) ∩ B := by
      ext x
      simp only [mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hx⟩
        · exact ⟨Or.inl rfl, hx⟩
        · exact ⟨Or.inr rfl, hx⟩
        · exact (jB hx).elim
      · rintro ⟨h, hx⟩
        exact ⟨h.imp id Or.inl, hx⟩
    rw [inter jB, inter sB]
    by_cases tB : t ∈ B <;> by_cases iB : i ∈ B
    · have pB := same.mp iB
      rw [insert_inter_of_mem tB, singleton_inter_of_mem iB,
        insert_inter_of_mem tB, singleton_inter_of_mem pB, card_pair ti, card_pair tp]
    · have pB := fun h => iB (same.mpr h)
      simp [insert_inter_of_mem tB, singleton_inter_of_notMem iB,
        singleton_inter_of_notMem pB]
    · have pB := same.mp iB
      simp [insert_inter_of_notMem tB, singleton_inter_of_mem iB, singleton_inter_of_mem pB]
    · have pB := fun h => iB (same.mpr h)
      simp [insert_inter_of_notMem tB, singleton_inter_of_notMem iB,
        singleton_inter_of_notMem pB]
  have comparison {S T : Finset (Fin k)} (sizeS : S.card = 3) (sizeT : T.card = 3)
      (sameInside : (S ∩ B).card = (T ∩ B).card) (different : S ≠ T) :
      ¬ towardComplement B S T := by
    intro h
    apply different (anchor_comparison_eq_of_equal_sizes sameInside ?_ h)
    have s := card_sdiff_add_card_inter S B
    have t := card_sdiff_add_card_inter T B
    omega
  have weightTriple {i j : Fin k} (ti : t ≠ i) (tj : t ≠ j) (ij : i ≠ j) :
      weight w {t,i,j} = w t + w i + w j := by
    unfold weight
    rw [sum_insert (by simp [ti,tj]), sum_insert (by simp [ij]), sum_singleton]
    omega
  have winA := (wins_with_disjoint_core (w := w) (q := q) (disjoint_singleton_left.mpr zA)).mpr
    (by simpa using minA.1)
  have winC := (wins_with_disjoint_core (w := w) (q := q) (disjoint_singleton_left.mpr zC)).mpr
    (by simpa using minC.1)
  change q - w z ≤ weight w {t,a,b} at winA
  change q - w z ≤ weight w {t,c,d} at winC
  rw [weightTriple ta tb ab] at winA
  rw [weightTriple tc td cd] at winC
  have sizeA := tripleCard ta tb ab
  have sizeC := tripleCard tc td cd
  have acSizes : (A ∩ B).card = (C ∩ B).card := insideEq ta tc bB dB sameClass
  have acNe : A ≠ C := by
    intro e
    have h : a ∈ C := e ▸ (by simp [A] : a ∈ A)
    simpa [C,ta.symm,ac,ad] using h
  have close {W : Finset (Fin k)} (zW : z ∉ W) (sizeW : W.card = 3)
      (win : winning w (q - w z) W) (wSizes : (A ∩ B).card = (W ∩ B).card)
      (awNe : A ≠ W) (cwNe : C ≠ W) : False :=
    shared_core_triple_exchange rows complete bound width positive minimum core cover bNe
      minB minD zA zC zW sizeA sizeW minA minC win
      (comparison sizeA sizeC acSizes acNe) (comparison sizeC sizeA acSizes.symm acNe.symm)
      (comparison sizeA sizeW wSizes awNe) (comparison sizeW sizeA wSizes.symm awNe.symm)
      (comparison sizeC sizeW (acSizes.symm.trans wSizes) cwNe)
      (comparison sizeW sizeC (wSizes.symm.trans acSizes) cwNe.symm)
  by_cases cross : q - w z ≤ w t + w a + w d
  · have sizeW := tripleCard ta td ad
    apply close (W := {t,a,d}) (by simp [zt,za,zd]) sizeW
    · change q - w z ≤ weight w {t,a,d}
      rwa [weightTriple ta td ad]
    · exact insideEq ta ta bB dB Iff.rfl
    · intro e
      have h : b ∈ ({t,a,d} : Finset (Fin k)) := e ▸ (by simp [A] : b ∈ A)
      simpa [tb.symm,ab.symm,bd] using h
    · intro e
      have h : c ∈ ({t,a,d} : Finset (Fin k)) := e ▸ (by simp [C] : c ∈ C)
      simpa [tc.symm,ac.symm,cd] using h
  · have other : q - w z ≤ w t + w c + w b := by omega
    have sizeW := tripleCard tc tb bc.symm
    apply close (W := {t,c,b}) (by simp [zt,zc,zb]) sizeW
    · change q - w z ≤ weight w {t,c,b}
      rwa [weightTriple tc tb bc.symm]
    · exact insideEq ta tc bB bB sameClass
    · intro e
      have h : a ∈ ({t,c,b} : Finset (Fin k)) := e ▸ (by simp [A] : a ∈ A)
      simpa [ta.symm,ac,ab] using h
    · intro e
      have h : d ∈ ({t,c,b} : Finset (Fin k)) := e ▸ (by simp [C] : d ∈ C)
      simpa [td.symm,cd.symm,bd.symm] using h

private theorem four_axis_rows_with_common_core_obstruction
    {k n r : ℕ} {w : Fin k → ℕ} {q : ℕ}
    (rows : Fin (n + 1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    (width : k = r + 6) (positive : 1 ≤ r)
    (minimum : ∀ S T, minimalWinner w q S → minimalWinner w q T →
      k + r ≤ carrierCost r S T)
    {A B C D : Finset (Fin k)} {z t : Fin k}
    (core : B ∩ D = {z}) (cover : B ∪ D = univ) (zt : z ≠ t)
    (meet : A ∩ C = {z,t}) (sizeA : A.card = 4) (sizeC : C.card = 4)
    (minA : minimalWinner w q A) (minB : minimalWinner w q B)
    (minC : minimalWinner w q C) (minD : minimalWinner w q D)
    (oddB : B.card % 2 = 1) (oddD : D.card % 2 = 1) : False := by
  classical
  have zm : z ∈ A ∩ C := by rw [meet]; simp
  have tm : t ∈ A ∩ C := by rw [meet]; simp
  obtain ⟨zA,zC⟩ := mem_inter.mp zm
  obtain ⟨tA,tC⟩ := mem_inter.mp tm
  have compare (B D : Finset (Fin k)) (core : B ∩ D = {z}) (cover : B ∪ D = univ)
      (tB : t ∈ B) (minB : minimalWinner w q B) (minD : minimalWinner w q D)
      (oddB : B.card % 2 = 1) (oddD : D.card % 2 = 1) : False := by
    have zm : z ∈ B ∩ D := by rw [core]; simp
    have zB := (mem_inter.mp zm).1
    have bNe : B ≠ D := by
      intro e
      have ht : t ∈ B ∩ D := mem_inter.mpr ⟨tB,e ▸ tB⟩
      rw [core] at ht
      exact zt (mem_singleton.mp ht).symm
    have dLarge : 4 < D.card := by
      by_contra! small
      have sizes : D.card ≤ 3 := by omega
      exact no_three_axis_winner_of_four_axis_optimum width positive minimum minA sizeA sizes minD.1
    have decompose (S : Finset (Fin k)) (zS : z ∈ S) (tS : t ∈ S) (size : S.card = 4)
        (ms : minimalWinner w q S) :
        ∃ a b, z ≠ a ∧ z ≠ b ∧ t ≠ a ∧ t ≠ b ∧ a ≠ b ∧ b ∉ B ∧ S = {z,t,a,b} := by
      have tRest : t ∈ S.erase z := mem_erase.mpr ⟨zt.symm,tS⟩
      have sizeRest := card_erase_of_mem tRest
      rw [card_erase_of_mem zS, size] at sizeRest
      obtain ⟨a,b,ab,pair⟩ := card_eq_two.mp sizeRest
      have aRest : a ∈ (S.erase z).erase t := by rw [pair]; simp
      have bRest : b ∈ (S.erase z).erase t := by rw [pair]; simp
      have za := (mem_erase.mp (mem_of_mem_erase aRest)).1.symm
      have zb := (mem_erase.mp (mem_of_mem_erase bRest)).1.symm
      have ta := (mem_erase.mp aRest).1.symm
      have tb := (mem_erase.mp bRest).1.symm
      have eq : S = {z,t,a,b} := by rw [← pair, insert_erase tRest, insert_erase zS]
      by_cases bB : b ∈ B
      · have aB : a ∉ B := by
          intro aB
          have sub : S ⊆ B := by rw [eq]; simp [insert_subset_iff,zB,tB,aB,bB]
          have same : S = B := by
            by_contra different
            exact minB.2 S (Finset.ssubset_iff_subset_ne.mpr ⟨sub,different⟩) ms.1
          rw [same] at size
          omega
        have swapped : ({z,t,a,b} : Finset (Fin k)) = {z,t,b,a} := by
          rw [show ({a,b} : Finset (Fin k)) = {b,a} from insert_comm a b ∅]
        exact ⟨b,a,zb,za,tb,ta,ab.symm,aB,eq.trans swapped⟩
      · exact ⟨a,b,za,zb,ta,tb,ab,bB,eq⟩
    obtain ⟨a,b,za,zb,ta,tb,ab,bB,aEq⟩ := decompose A zA tA sizeA minA
    obtain ⟨c,d,zc,zd,tc,td,cd,dB,cEq⟩ := decompose C zC tC sizeC minC
    have apart {i j : Fin k} (iA : i ∈ A) (jC : j ∈ C) (iz : i ≠ z) (it : i ≠ t) :
        i ≠ j := by
      intro e
      have h := mem_inter.mpr ⟨iA, e.symm ▸ jC⟩
      rw [meet] at h
      simpa [iz,it] using h
    have aA : a ∈ A := by rw [aEq]; simp
    have bA : b ∈ A := by rw [aEq]; simp
    have cC : c ∈ C := by rw [cEq]; simp
    have dC : d ∈ C := by rw [cEq]; simp
    have ac := apart aA cC za.symm ta.symm
    have ad := apart aA dC za.symm ta.symm
    have bc := apart bA cC zb.symm tb.symm
    have bd := apart bA dC zb.symm tb.symm
    rw [aEq] at minA
    rw [cEq] at minC
    by_cases same : a ∈ B ↔ c ∈ B
    · have inj : Function.Injective (![z,t,a,b,c,d] : Fin 6 → Fin k) := by
        intro i j h
        fin_cases i <;> fin_cases j <;> first
          | rfl
          | exact (zt h).elim | exact (za h).elim | exact (zb h).elim
          | exact (zc h).elim | exact (zd h).elim | exact (ta h).elim
          | exact (tb h).elim | exact (tc h).elim | exact (td h).elim
          | exact (ab h).elim | exact (ac h).elim | exact (ad h).elim
          | exact (bc h).elim | exact (bd h).elim | exact (cd h).elim
          | exact (zt h.symm).elim | exact (za h.symm).elim | exact (zb h.symm).elim
          | exact (zc h.symm).elim | exact (zd h.symm).elim | exact (ta h.symm).elim
          | exact (tb h.symm).elim | exact (tc h.symm).elim | exact (td h.symm).elim
          | exact (ab h.symm).elim | exact (ac h.symm).elim | exact (ad h.symm).elim
          | exact (bc h.symm).elim | exact (bd h.symm).elim | exact (cd h.symm).elim
      exact same_core_triples_obstruction rows complete bound width positive minimum core cover bNe
        minB minD minA minC same bB dB inj
    have mixed {a b x c : Fin k}
        (aB : a ∉ B) (bB : b ∉ B) (xB : x ∈ B) (cB : c ∉ B)
        (zx : z ≠ x) (tx : t ≠ x) (ab : a ≠ b)
        (ac : a ≠ c) (bc : b ≠ c)
        (minA : minimalWinner w q ({z,t,a,b} : Finset (Fin k)))
        (minC : minimalWinner w q ({z,t,x,c} : Finset (Fin k))) : False := by
      obtain ⟨d,dD,dout⟩ : ∃ d ∈ D, d ∉ ({z,a,b,c} : Finset (Fin k)) := by
        by_contra! h
        have le := card_le_card h
        have s₁ := card_insert_le z ({a,b,c} : Finset (Fin k))
        have s₂ := card_insert_le a ({b,c} : Finset (Fin k))
        have s₃ := card_insert_le b ({c} : Finset (Fin k))
        simp only [card_singleton] at s₃
        omega
      have dB : d ∉ B := by
        intro hd
        have h := mem_inter.mpr ⟨hd,dD⟩
        rw [core] at h
        exact dout (by simp [mem_singleton.mp h])
      exact mixed_core_triples_obstruction rows complete bound width positive minimum core cover bNe
        minB minD minA minC tB xB dD aB bB cB dB zt zx tx ab ac bc
        (fun eq => dout (by simp [eq])) (fun eq => dout (by simp [eq])) (fun eq => dout (by simp [eq]))
    by_cases aB : a ∈ B
    · have cB : c ∉ B := fun h => same ⟨fun _ => h,fun _ => aB⟩
      exact mixed cB dB aB bB za ta cd bc.symm bd.symm minC minA
    · have cB : c ∈ B := by by_contra h; exact same ⟨fun x => (aB x).elim,fun x => (h x).elim⟩
      exact mixed aB bB cB dB zc tc ab ad bd minA minC
  by_cases tB : t ∈ B
  · exact compare B D core cover tB minB minD oddB oddD
  · have tD := (mem_union.mp (cover.symm ▸ mem_univ t)).resolve_left tB
    exact compare D B (by rwa [inter_comm]) (by rwa [union_comm]) tD minD minB oddD oddB

/-- A one-axis anchor intersection rules out equal-cost pairs of opposite row-size parity
when two further winners have two common axes and four private axes in total. -/
theorem common_axis_boundary_obstruction {k n r : ℕ}
    {w : Fin k → ℕ} {q : ℕ} (rows : Fin (n + 1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    (width : k = r + 6) (rge : 3 ≤ r)
    (minimum : ∀ S T, minimalWinner w q S → minimalWinner w q T → k + r ≤ carrierCost r S T)
    {A B C D : Finset (Fin k)} {z t : Fin k}
    (core : B ∩ D = {z}) (cover : B ∪ D = univ) (zt : z ≠ t)
    (meet : A ∩ C = {z,t}) (aSize : 3 ≤ A.card) (cSize : 3 ≤ C.card)
    (sizeSum : A.card + C.card = 8)
    (minA : minimalWinner w q A) (minB : minimalWinner w q B)
    (minC : minimalWinner w q C) (minD : minimalWinner w q D)
    (acParity : A.card % 2 = C.card % 2)
    (bPar : B.card % 2 ≠ A.card % 2) (dPar : D.card % 2 ≠ A.card % 2) : False := by
  classical
  have smallCase {X Y : Finset (Fin k)} (meetXY : X ∩ Y = {z,t})
      (sizeX : X.card = 3) (sizeY : Y.card = 5)
      (minX : minimalWinner w q X) (minY : minimalWinner w q Y)
      (bY : B.card % 2 ≠ Y.card % 2) (dY : D.card % 2 ≠ Y.card % 2) : False := by
    have anchor (B D : Finset (Fin k)) (core : B ∩ D = {z}) (cover : B ∪ D = univ)
        (tB : t ∈ B) (minB : minimalWinner w q B) (minD : minimalWinner w q D)
        (bY : B.card % 2 ≠ Y.card % 2) : False := by
      have zB : z ∈ B := by
        have hz : z ∈ B ∩ D := by rw [core]; simp
        exact (mem_inter.mp hz).1
      have tD : t ∉ D := by
        intro ht
        have h := mem_inter.mpr ⟨tB,ht⟩
        rw [core] at h
        exact zt (mem_singleton.mp h).symm
      have zX : z ∈ X := by
        have hz : z ∈ X ∩ Y := by rw [meetXY]; simp
        exact (mem_inter.mp hz).1
      have tX : t ∈ X := by
        have ht : t ∈ X ∩ Y := by rw [meetXY]; simp
        exact (mem_inter.mp ht).1
      have tRest : t ∈ X.erase z := mem_erase.mpr ⟨zt.symm,tX⟩
      have count := card_erase_of_mem tRest
      rw [card_erase_of_mem zX,sizeX] at count
      obtain ⟨a,ha⟩ := card_eq_one.mp count
      have eq : X = {z,t,a} := by rw [← ha,insert_erase tRest,insert_erase zX]
      have aB : a ∉ B := by
        intro aB
        have sub : X ⊆ B := by rw [eq]; simp [insert_subset_iff,zB,tB,aB]
        have same : X = B := by
          by_contra ne
          exact minB.2 X (Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩) minX.1
        have contradict := bY
        rw [← same,sizeX,sizeY] at contradict
        exact contradict rfl
      have different : Y ≠ B := fun eq => bY
        (congrArg (fun S : Finset (Fin k) => S.card % 2) eq.symm)
      exact lifted_small_anchor_blocks_large_companion rows complete bound minimum
        core cover tB tD aB (eq ▸ meetXY) (by omega) minB minD (eq ▸ minX) minY different
    by_cases tB : t ∈ B
    · exact anchor B D core cover tB minB minD bY
    · have tD := (mem_union.mp (cover.symm ▸ mem_univ t)).resolve_left tB
      exact anchor D B (by rwa [inter_comm]) (by rwa [union_comm]) tD minD minB dY
  by_cases aSmall : A.card = 3
  · exact smallCase meet aSmall (by omega) minA minC
      (by simpa only [← acParity] using bPar) (by simpa only [← acParity] using dPar)
  by_cases cSmall : C.card = 3
  · exact smallCase (by rwa [inter_comm]) cSmall (by omega) minC minA bPar dPar
  have aFour : A.card = 4 := by omega
  have cFour : C.card = 4 := by omega
  exact four_axis_rows_with_common_core_obstruction rows complete bound width (by omega)
    minimum core cover zt meet aFour cFour minA minB minC minD (by omega) (by omega)

end D5.S3.Combinatorics.Polycubes.ThresholdCommonAxisRows
