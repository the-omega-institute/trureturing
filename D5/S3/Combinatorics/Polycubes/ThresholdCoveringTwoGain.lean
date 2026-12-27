/- GID: D5/S3/Combinatorics/Polycubes/ThresholdCoveringTwoGain
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/ThresholdCoveringTwoGain
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Data.Finset.Card]
   utility: none
   digest: Two gained intersection axes and singleton private parts contradict the two-change order. -/

import D5.S3.Combinatorics.Polycubes.ThresholdComplementRows

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.ThresholdCoveringTwoGain

open Finset
open IntervalThresholdObstruction IntervalRowFiber ThresholdPairCarriers ThresholdComplementRows

private theorem carrier_cost_upper {k r c α β γ : ℕ} {S T : Finset (Fin k)}
    (radius : 1 ≤ r) (s : S.card ≤ c+α) (t : T.card ≤ c+β) (i : (S ∩ T).card ≤ c+γ) :
    carrierCost r S T ≤ (r+1)*c+α+β+(r-1)*γ := by
  have count := card_union_add_card_inter S T
  have equal : r * (S ∩ T).card = (r - 1) * (S ∩ T).card + (S ∩ T).card := by
    conv_lhs => rw [← Nat.sub_add_cancel radius]
    rw [Nat.add_mul,Nat.one_mul]
  have bound := Nat.mul_le_mul_left (r-1) i
  rw [Nat.mul_add] at bound
  have coeff : (r+1)*c = (r-1)*c+c+c := by
    conv_lhs => rw [← Nat.sub_add_cancel radius]
    rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
  unfold carrierCost
  rw [equal,coeff]
  omega

private theorem winning_replacement {k : ℕ} {w : Fin k → ℕ} {q : ℕ} {S : Finset (Fin k)}
    {a b : Fin k} (aS : a ∈ S) (bS : b ∉ S) (ge : w a ≤ w b)
    (win : winning w q S) : winning w q (insert b (S.erase a)) := by
  have split := sum_erase_add S w aS
  unfold winning at win ⊢
  rw [sum_insert (fun h => bS (mem_of_mem_erase h))]
  omega

private theorem covering_split_two_gains_with_singleton_private_parts {k n r : ℕ} {w : Fin k → ℕ} {q : ℕ}
    (rows : Fin (n + 1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    {A B C D K : Finset (Fin k)} {t x a c : Fin k}
    (core : B ∩ D = K) (cover : B ∪ D = univ)
    (radius : 3 ≤ r) (minimum : ∀ U V, minimalWinner w q U → minimalWinner w q V →
      (r + 1) * K.card + 2*r + 4 ≤ carrierCost r U V)
    (bSize : B.card ≤ K.card+r+1) (dSize : D.card ≤ K.card+2*r)
    (tB : t ∈ B) (tD : t ∉ D) (xD : x ∈ D) (xB : x ∉ B)
    (aEq : A = insert a (insert t (insert x K))) (cEq : C = insert c (insert t (insert x K)))
    (aSize : A.card = K.card+3) (cSize : C.card = K.card+3) (ac : a ≠ c)
    (mA : minimalWinner w q A) (mB : minimalWinner w q B)
    (mC : minimalWinner w q C) (mD : minimalWinner w q D) : False := by
  classical
  have kB : K ⊆ B := core ▸ inter_subset_left
  have tK : t ∉ K := fun h => tD (mem_inter.mp (core.symm ▸ h)).2
  have xK : x ∉ K := fun h => xB (kB h)
  have tx : t ≠ x := fun e => xB (e ▸ tB)
  have sizeTx : (insert t (insert x K)).card = K.card+2 := by
    rw [card_insert_of_notMem (by simp [tx,tK]),card_insert_of_notMem xK]
  have distinct {P : Finset (Fin k)} {u : Fin k}
      (pEq : P = insert u (insert t (insert x K))) (pSize : P.card = K.card+3) :
      u ∉ K ∧ u ≠ t ∧ u ≠ x := by
    have outside : u ∉ insert t (insert x K) := by
      intro hu
      rw [pEq,insert_eq_of_mem hu,sizeTx] at pSize
      omega
    simpa only [mem_insert,not_or] using
      (show ¬ (u ∈ K ∨ u = t ∨ u = x) from fun h => outside (by
        rcases h with hk | ht | hx
        · exact mem_insert_of_mem (mem_insert_of_mem hk)
        · exact mem_insert.mpr (Or.inl ht)
        · exact mem_insert_of_mem (mem_insert.mpr (Or.inl hx))))
  obtain ⟨ak,at',ax⟩ := distinct aEq aSize
  obtain ⟨ck,ct',cx⟩ := distinct cEq cSize
  have overlap {P W : Finset (Fin k)} (pSize : P.card = K.card+3)
      (wSize : W.card ≤ K.card+r+1)
      (mP : minimalWinner w q P) (mW : minimalWinner w q W) :
      K.card+2 ≤ (W ∩ P).card := by
    by_contra! insufficient
    have bound := carrier_cost_upper (r := r) (c := K.card) (α := r+1) (β := 3) (γ := 1)
      (by omega) wSize (by omega : P.card ≤ K.card+3) (by omega : (W ∩ P).card ≤ K.card+1)
    have lower := minimum W P mW mP
    have weighted : (r - 1)*1 = r-1 := Nat.mul_one _
    rw [weighted] at bound
    omega
  have privateAxisInB {P : Finset (Fin k)} {u : Fin k}
      (pEq : P = insert u (insert t (insert x K))) (pSize : P.card = K.card+3)
      (mP : minimalWinner w q P) : u ∈ B := by
    by_contra uB
    have sub : B ∩ P ⊆ insert t K := by
      intro i h
      obtain ⟨hiB,hiP⟩ := mem_inter.mp h
      rw [pEq] at hiP
      rcases mem_insert.mp hiP with rfl | rest
      · exact (uB hiB).elim
      rcases mem_insert.mp rest with rfl | rest
      · exact mem_insert_self _ _
      rcases mem_insert.mp rest with rfl | hK
      · exact (xB hiB).elim
      · exact mem_insert_of_mem hK
    have count := card_le_card sub
    rw [card_insert_of_notMem tK] at count
    have res := overlap pSize bSize mP mB
    omega
  have aB := privateAxisInB aEq aSize mA
  have cB := privateAxisInB cEq cSize mC
  have aA : a ∈ A := aEq.symm ▸ mem_insert_self _ _
  have cC : c ∈ C := cEq.symm ▸ mem_insert_self _ _
  have aC : a ∉ C := by rw [cEq]; simp [ac,at',ax,ak]
  have cA : c ∉ A := by rw [aEq]; simp [ac.symm,ct',cx,ck]
  have tA : t ∈ A := aEq.symm ▸ mem_insert_of_mem (mem_insert_self _ _)
  have tC : t ∈ C := cEq.symm ▸ mem_insert_of_mem (mem_insert_self _ _)
  have xA : x ∈ A := aEq.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
  have xC : x ∈ C := cEq.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
  have kA : K ⊆ A := aEq.symm ▸ fun _ h => mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem h))
  have kC : K ⊆ C := cEq.symm ▸ fun _ h => mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem h))
  have bd : B ≠ D := fun e => tD (e ▸ tB)
  have inside {S T : Finset (Fin k)} {i : Fin k}
      (iB : i ∈ B) (iT : i ∈ T) (iS : i ∉ S) : ¬ towardComplement B S T :=
    fun h => iS (mem_inter.mp (h.1 (mem_inter.mpr ⟨iT,iB⟩))).1
  have outside {S T : Finset (Fin k)} {i : Fin k}
      (iB : i ∉ B) (iS : i ∈ S) (iT : i ∉ T) : ¬ towardComplement B S T :=
    fun h => iT (mem_sdiff.mp (h.2 (mem_sdiff.mpr ⟨iS,iB⟩))).1
  have close {W : Finset (Fin k)} (mW : minimalWinner w q W) (kW : K ⊆ W)
      (aw : ¬ towardComplement B A W) (wa : ¬ towardComplement B W A)
      (cw : ¬ towardComplement B C W) (wc : ¬ towardComplement B W C) : False := by
    have nAC := inside cB cC cA
    have nCA := inside aB aA aC
    apply covering_anchors_avoid_three_incomparable rows complete bound mB mD cover bd ![A,C,W]
    · intro i
      fin_cases i <;> first | exact mA | exact mC | exact mW
    · rw [core]
      intro i
      fin_cases i <;> first | exact kA | exact kC | exact kW
    · intro i j ne
      fin_cases i <;> fin_cases j <;> first
      | exact (ne rfl).elim | exact nAC | exact nCA | exact aw | exact wa | exact cw | exact wc
  rcases le_total (w t) (w x) with le | ge
  · obtain ⟨W,sub,mW⟩ := minimal_inside (winning_replacement tB xB le mB.1)
    have noT : t ∉ W := fun h => by simpa [tx] using sub h
    have wSize : W.card ≤ K.card+r+1 := by
      have count := card_le_card sub
      rw [card_insert_of_notMem (fun h => xB (mem_of_mem_erase h)),card_erase_of_mem tB] at count
      omega
    have retained {P : Finset (Fin k)} {u : Fin k}
        (pEq : P = insert u (insert t (insert x K))) (pSize : P.card = K.card+3)
        (mP : minimalWinner w q P) : K ⊆ W ∧ u ∈ W := by
      have enough := overlap pSize wSize mP mW
      have sub' : W ∩ P ⊆ insert u (insert x K) := by
        intro i hi
        obtain ⟨iW,iP⟩ := mem_inter.mp hi
        rw [pEq] at iP
        rcases mem_insert.mp iP with rfl | rest
        · exact mem_insert_self _ _
        rcases mem_insert.mp rest with rfl | rest
        · exact (noT iW).elim
        · exact mem_insert_of_mem rest
      have ceiling := card_insert_le u (insert x K)
      rw [card_insert_of_notMem xK] at ceiling
      have same := eq_of_subset_of_card_le sub' (by omega)
      refine ⟨fun i hi => (mem_inter.mp (same.symm ▸ mem_insert_of_mem (mem_insert_of_mem hi))).1,?_⟩
      exact (mem_inter.mp (same.symm ▸ mem_insert_self _ _)).1
    obtain ⟨kW,aW⟩ := retained aEq aSize mA
    have cW := (retained cEq cSize mC).2
    exact close mW kW (inside cB cW cA) (inside tB tA noT) (inside aB aW aC) (inside tB tC noT)
  · obtain ⟨W,sub,mW⟩ := minimal_inside (winning_replacement xD tD ge mD.1)
    have noX : x ∉ W := fun h => by simpa [tx.symm] using sub h
    have wSize : W.card ≤ K.card+2*r := by
      have count := card_le_card sub
      rw [card_insert_of_notMem (fun h => tD (mem_of_mem_erase h)),card_erase_of_mem xD] at count
      omega
    have noPrivate {i : Fin k} (iB : i ∈ B) (iK : i ∉ K) (it : i ≠ t) : i ∉ W := by
      intro h
      have iD := mem_of_mem_erase ((mem_insert.mp (sub h)).resolve_left it)
      exact iK (core ▸ mem_inter.mpr ⟨iB,iD⟩)
    have na := noPrivate aB ak at'
    have nc := noPrivate cB ck ct'
    have kW : K ⊆ W := by
      intro j jK
      by_contra jW
      have sub' : W ∩ A ⊆ insert t K := by
        intro i hi
        obtain ⟨iW,iA⟩ := mem_inter.mp hi
        rw [aEq] at iA
        rcases mem_insert.mp iA with rfl | rest
        · exact (na iW).elim
        rcases mem_insert.mp rest with rfl | rest
        · exact mem_insert_self _ _
        rcases mem_insert.mp rest with rfl | hK
        · exact (noX iW).elim
        · exact mem_insert_of_mem hK
      have strict : W ∩ A ⊂ insert t K := Finset.ssubset_iff_subset_ne.mpr ⟨sub',fun h =>
        jW (mem_inter.mp (h.symm ▸ mem_insert_of_mem jK)).1⟩
      have enough := card_lt_card strict
      rw [card_insert_of_notMem tK] at enough
      have upper := carrier_cost_upper (r := r) (c := K.card) (α := 2*r) (β := 3) (γ := 0)
        (by omega) wSize (by omega : A.card ≤ K.card+3) (by omega : (W ∩ A).card ≤ K.card+0)
      have low := minimum W A mW mA
      rw [Nat.mul_zero] at upper
      omega
    exact close mW kW (outside xB xA noX) (inside aB aA na) (outside xB xC noX) (inside cB cC nc)

private abbrev wt {k : ℕ} (w : Fin k → ℕ) (S : Finset (Fin k)) := ∑ i ∈ S, w i

private theorem against_inside {k : ℕ} {B S T : Finset (Fin k)} {i : Fin k}
    (inB : i ∈ B) (inT : i ∈ T) (outS : i ∉ S) : ¬ towardComplement B S T :=
  fun h => outS (mem_inter.mp (h.1 (mem_inter.mpr ⟨inT,inB⟩))).1

private theorem against_outside {k : ℕ} {B S T : Finset (Fin k)} {i : Fin k}
    (outB : i ∉ B) (inS : i ∈ S) (outT : i ∉ T) : ¬ towardComplement B S T :=
  fun h => outT (mem_sdiff.mp (h.2 (mem_sdiff.mpr ⟨inS,outB⟩))).1

private theorem no_small_at_two_gains {k r : ℕ} {w : Fin k → ℕ} {q : ℕ} {A S K : Finset (Fin k)}
    (radius : 3 ≤ r) (minimum : ∀ U V, minimalWinner w q U → minimalWinner w q V →
      (r+1)*K.card+2*r+4 ≤ carrierCost r U V)
    (mA : minimalWinner w q A) (aSize : A.card = K.card+3) (small : S.card ≤ K.card+2) :
    ¬ winning w q S := by
  intro wins
  obtain ⟨T,sub,mT⟩ := minimal_inside wins
  have tSize := (card_le_card sub).trans small
  have bound : (T ∩ A).card ≤ K.card+1 := by
    by_contra! large
    have equal : T ∩ A = T := eq_of_subset_of_card_le inter_subset_left (by omega)
    have same := minimal_same_of_subset mA (equal ▸ inter_subset_right) mT.1
    rw [same,aSize] at tSize
    omega
  have upper := carrier_cost_upper (r := r) (c := K.card) (α := 2) (β := 3) (γ := 1)
    (by omega) tSize (by omega : A.card ≤ K.card+3) bound
  have low := minimum T A mT mA
  rw [Nat.mul_one] at upper
  omega

private theorem covering_same_side_two_gains_with_singleton_private_parts {k n r : ℕ} {w : Fin k → ℕ} {q : ℕ}
    (rows : Fin (n + 1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    {A B C D K : Finset (Fin k)} {t x a c : Fin k}
    (core : B ∩ D = K) (cover : B ∪ D = univ) (width : k = K.card+2*r+4)
    (radius : 3 ≤ r) (minimum : ∀ U V, minimalWinner w q U → minimalWinner w q V →
      (r+1)*K.card+2*r+4 ≤ carrierCost r U V)
    (dLarge : K.card+3 ≤ D.card)
    (tB : t ∈ B) (tD : t ∉ D) (xB : x ∈ B) (xD : x ∉ D)
    (aB : a ∉ B) (cB : c ∉ B)
    (aEq : A = insert a (insert t (insert x K))) (cEq : C = insert c (insert t (insert x K)))
    (aSize : A.card = K.card+3) (tx : t ≠ x) (ac : a ≠ c)
    (mA : minimalWinner w q A) (mB : minimalWinner w q B)
    (mC : minimalWinner w q C) (mD : minimalWinner w q D) : False := by
  classical
  have kB : K ⊆ B := core ▸ inter_subset_left
  have kD : K ⊆ D := core ▸ inter_subset_right
  have tK : t ∉ K := fun h => tD (kD h)
  have xK : x ∉ K := fun h => xD (kD h)
  have ak : a ∉ K := fun h => aB (kB h)
  have ck : c ∉ K := fun h => cB (kB h)
  have at' : a ≠ t := fun e => aB (e.symm ▸ tB)
  have ax : a ≠ x := fun e => aB (e.symm ▸ xB)
  have ct' : c ≠ t := fun e => cB (e.symm ▸ tB)
  have cx : c ≠ x := fun e => cB (e.symm ▸ xB)
  have bNeD : B ≠ D := fun e => tD (e ▸ tB)
  have aA : a ∈ A := by rw [aEq]; simp
  have cC : c ∈ C := by rw [cEq]; simp
  have aC : a ∉ C := by rw [cEq]; simp [ak,at',ax,ac]
  have cA : c ∉ A := by rw [aEq]; simp [ck,ct',cx,ac.symm]
  have tA : t ∈ A := by rw [aEq]; simp
  have tC : t ∈ C := by rw [cEq]; simp
  have coreA : B ∩ D ⊆ A := by
    rw [core,aEq]
    exact fun _ h => mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem h))
  have coreC : B ∩ D ⊆ C := by
    rw [core,cEq]
    exact fun _ h => mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem h))
  have close {W : Finset (Fin k)} (mW : minimalWinner w q W) (kW : K ⊆ W)
      (aw : ¬ towardComplement B A W) (wa : ¬ towardComplement B W A)
      (cw : ¬ towardComplement B C W) (wc : ¬ towardComplement B W C) : False := by
    have nAC := against_outside aB aA aC
    have nCA := against_outside cB cC cA
    apply covering_anchors_avoid_three_incomparable rows complete bound mB mD cover bNeD ![A,C,W]
    · intro i
      fin_cases i <;> first | exact mA | exact mC | exact mW
    · intro i
      fin_cases i <;> first | exact coreA | exact coreC | exact core ▸ kW
    · intro i j ne
      fin_cases i <;> fin_cases j <;>
        first | exact (ne rfl).elim | exact nAC | exact nCA | exact aw |
          exact wa | exact cw | exact wc
  obtain ⟨d,dD,dFresh⟩ : ∃ d ∈ D, d ∉ insert a (insert c K) := by
    by_contra! all
    have h := card_le_card all
    have up := card_insert_le a (insert c K)
    have up' := card_insert_le c K
    omega
  have dk : d ∉ K := fun h => dFresh (mem_insert_of_mem (mem_insert_of_mem h))
  have da : d ≠ a := fun e => dFresh (e.symm ▸ mem_insert_self _ _)
  have dc : d ≠ c := fun e => dFresh (e.symm ▸ mem_insert_of_mem (mem_insert_self _ _))
  have dB : d ∉ B := fun h => dk (core ▸ mem_inter.mpr ⟨h,dD⟩)
  have dt : d ≠ t := fun e => dB (e.symm ▸ tB)
  have dx : d ≠ x := fun e => dB (e.symm ▸ xB)
  let S : Finset (Fin k) := insert d (insert t (insert x K))
  by_cases win : winning w q S
  · have sizeS : S.card = K.card+3 := by
      dsimp only [S]
      rw [card_insert_of_notMem (by simp [dt,dx,dk]),card_insert_of_notMem (by simp [tx,tK]),
        card_insert_of_notMem xK]
    have mS : minimalWinner w q S :=
      ⟨win, fun P proper => no_small_at_two_gains (K := K) radius minimum mA aSize
        (by have h := card_lt_card proper; omega)⟩
    exact close mS (fun _ hi => mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hi)))
      (against_outside aB aA (by simp [S,ak,at',ax,da.symm]))
      (against_outside dB (by simp [S]) (by rw [aEq]; simp [dk,dt,dx,da]))
      (against_outside cB cC (by simp [S,ck,ct',cx,dc.symm]))
      (against_outside dB (by simp [S]) (by rw [cEq]; simp [dk,dt,dx,dc]))
  · let R := ((B \ K).erase t).erase x
    let T := D.erase d
    have disj : Disjoint T R := by
      apply disjoint_left.mpr
      intro i hi hj
      have h := mem_sdiff.mp (mem_of_mem_erase (mem_of_mem_erase hj))
      exact h.2 (core ▸ mem_inter.mpr ⟨h.1,mem_of_mem_erase hi⟩)
    have splitB : wt w R + w x + w t + wt w K = wt w B := by
      unfold R wt
      rw [sum_erase_add _ _ (by simp [mem_erase,tx.symm,xB,xK]),
        sum_erase_add _ _ (by simp [tB,tK]),sum_sdiff kB]
    have splitD : wt w T + w d = wt w D := sum_erase_add _ _ dD
    have lose : wt w S < q := Nat.lt_of_not_ge win
    have five : wt w S = w d + w t + w x + wt w K := by
      unfold S wt
      rw [sum_insert (by simp [dt,dx,dk]),sum_insert (by simp [tx,tK]),sum_insert xK]
      omega
    have combined : winning w q (T ∪ R) := by
      have wB : q ≤ wt w B := mB.1
      have wD : q ≤ wt w D := mD.1
      change q ≤ ∑ i ∈ T ∪ R, w i
      rw [sum_union disj]
      change q ≤ wt w T + wt w R
      omega
    obtain ⟨W,sub,mW⟩ := minimal_inside combined
    have noT : t ∉ W := fun h => by simpa [T,R,tD] using sub h
    have noX : x ∉ W := fun h => by simpa [T,R,xD] using sub h
    have noD : d ∉ W := fun h => by simpa [T,R,dB] using sub h
    have dA : d ∉ A := by rw [aEq]; simp [dk,dt,dx,da]
    have kW : K ⊆ W := by
      intro j jK
      by_contra jW
      have outside : W ∪ A ⊂ univ := Finset.ssubset_iff_subset_ne.mpr
        ⟨subset_univ _, fun e => (notMem_union.mpr ⟨noD,dA⟩) (e.symm ▸ mem_univ d)⟩
      have join := card_lt_card outside
      rw [card_univ,Fintype.card_fin] at join
      have sub' : W ∩ A ⊆ insert a K := by
        intro i hi
        obtain ⟨iW,iA⟩ := mem_inter.mp hi
        rw [aEq] at iA
        rcases mem_insert.mp iA with rfl | rest
        · exact mem_insert_self _ _
        rcases mem_insert.mp rest with rfl | rest
        · exact (noT iW).elim
        rcases mem_insert.mp rest with rfl | iK
        · exact (noX iW).elim
        · exact mem_insert_of_mem iK
      have strict : W ∩ A ⊂ insert a K := Finset.ssubset_iff_subset_ne.mpr ⟨sub',fun e =>
        jW (mem_inter.mp (e.symm ▸ mem_insert_of_mem jK)).1⟩
      have up := card_lt_card strict
      rw [card_insert_of_notMem ak] at up
      have h := minimum W A mW mA
      have mul := Nat.mul_le_mul_left r (show (W ∩ A).card ≤ K.card by omega)
      have coeff : (r+1)*K.card = r*K.card+K.card := by rw [Nat.add_mul,Nat.one_mul]
      unfold carrierCost at h
      omega
    obtain ⟨u,uW,uR⟩ : ∃ u ∈ W, u ∈ R := by
      by_contra! none
      have inT : W ⊆ T := fun i hi => (mem_union.mp (sub hi)).resolve_right (none i hi)
      exact mD.2 W (inT.trans_ssubset (erase_ssubset dD)) mW.1
    have bits : u ≠ x ∧ u ≠ t ∧ u ∈ B ∧ u ∉ K := by
      simpa [R,mem_erase,and_assoc] using uR
    obtain ⟨ux,ut,uB,uk⟩ := bits
    have ua : u ≠ a := fun e => aB (e ▸ uB)
    have uc : u ≠ c := fun e => cB (e ▸ uB)
    exact close mW kW (against_inside uB uW (by rw [aEq]; simp [uk,ut,ux,ua]))
      (against_inside tB tA noT) (against_inside uB uW (by rw [cEq]; simp [uk,ut,ux,uc]))
      (against_inside tB tC noT)


theorem covering_two_gains_with_singleton_private_parts {k n r : ℕ}
    {w : Fin k → ℕ} {q : ℕ}
    (rows : Fin (n + 1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    {A B C D K : Finset (Fin k)} {t x : Fin k}
    (core : B ∩ D = K) (cover : B ∪ D = univ) (width : k = K.card+2*r+4)
    (radius : 3 ≤ r) (odd : r % 2 = 1)
    (minimum : ∀ U V, minimalWinner w q U → minimalWinner w q V →
      (r+1)*K.card+2*r+4 ≤ carrierCost r U V)
    (tK : t ∉ K) (xK : x ∉ K) (tx : t ≠ x) (meet : A ∩ C = insert t (insert x K))
    (aSize : A.card = K.card+3) (cSize : C.card = K.card+3)
    (bOpp : B.card % 2 ≠ (K.card+3) % 2)
    (mA : minimalWinner w q A) (mB : minimalWinner w q B)
    (mC : minimalWinner w q C) (mD : minimalWinner w q D) : False := by
  classical
  let L := insert t (insert x K)
  have lSize : L.card = K.card+2 := by
    dsimp [L]
    rw [card_insert_of_notMem (by simp [tx,tK]),card_insert_of_notMem xK]
  have decompose {P : Finset (Fin k)} (sub : L ⊆ P) (size : P.card = K.card+3) :
      ∃ a, P = insert a L := by
    have add := card_sdiff_add_card_eq_card sub
    obtain ⟨a,e⟩ := card_eq_one.mp (show (P \ L).card = 1 by omega)
    have rest := sdiff_union_of_subset sub
    rw [e,singleton_union] at rest
    exact ⟨a,rest.symm⟩
  have lA : L ⊆ A := by dsimp [L]; rw [← meet]; exact inter_subset_left
  have lC : L ⊆ C := by dsimp [L]; rw [← meet]; exact inter_subset_right
  obtain ⟨a,aEq⟩ := decompose lA aSize
  obtain ⟨c,cEq⟩ := decompose lC cSize
  have ac : a ≠ c := by
    intro e
    have aL : a ∈ L := by
      dsimp [L]
      rw [← meet]
      exact mem_inter.mpr ⟨aEq.symm ▸ mem_insert_self _ _,e.symm ▸ (cEq.symm ▸ mem_insert_self _ _)⟩
    have le := card_insert_of_mem aL
    rw [← aEq,aSize,lSize] at le
    omega
  have total : B.card + D.card = 2*K.card+2*r+4 := by
    have h := card_union_add_card_inter B D
    rw [core,cover,card_univ,Fintype.card_fin] at h
    omega
  have large {T : Finset (Fin k)} (mT : minimalWinner w q T) (opp : T.card % 2 ≠ (K.card+3)%2) :
      K.card+4 ≤ T.card := by
    by_contra! small
    have lower := minimum T A mT mA
    have tLt : T.card ≤ K.card+2 := by omega
    have inter : (T ∩ A).card ≤ K.card+1 := by
      by_contra! h
      have eq : T ∩ A = T := eq_of_subset_of_card_le inter_subset_left (by omega)
      have same := minimal_same_of_subset mA (eq ▸ inter_subset_right) mT.1
      rw [same,aSize] at tLt
      omega
    have upper := carrier_cost_upper (r := r) (c := K.card) (α := 2) (β := 3) (γ := 1)
      (by omega) tLt (by omega : A.card ≤ K.card+3) inter
    rw [Nat.mul_one] at upper
    omega
  have bLarge := large mB bOpp
  have dOpp : D.card % 2 ≠ (K.card + 3) % 2 := by omega
  have dLarge := large mD dOpp
  have orient {B D : Finset (Fin k)} (core : B ∩ D = K) (cover : B ∪ D = univ)
      (bSize : B.card ≤ K.card+r+1) (dSize : D.card ≤ K.card+2*r)
      (bBig : K.card+4 ≤ B.card) (dBig : K.card+4 ≤ D.card)
      (mB : minimalWinner w q B) (mD : minimalWinner w q D) : False := by
    have side {i : Fin k} (iK : i ∉ K) : (i ∈ B ∧ i ∉ D) ∨ (i ∈ D ∧ i ∉ B) := by
      rcases mem_union.mp (cover.symm ▸ mem_univ i) with hB | hD
      · exact Or.inl ⟨hB, fun hD => iK (core ▸ mem_inter.mpr ⟨hB,hD⟩)⟩
      · exact Or.inr ⟨hD, fun hB => iK (core ▸ mem_inter.mpr ⟨hB,hD⟩)⟩
    have same {B D : Finset (Fin k)} (core : B ∩ D = K) (cover : B ∪ D = univ)
        (bb : K.card+4 ≤ B.card) (dd : K.card+4 ≤ D.card)
        (mB : minimalWinner w q B) (mD : minimalWinner w q D)
        (tB : t ∈ B) (tD : t ∉ D) (xB : x ∈ B) (xD : x ∉ D) : False := by
      have lB : L ⊆ B := insert_subset_iff.mpr ⟨tB,insert_subset_iff.mpr ⟨xB,core ▸ inter_subset_left⟩⟩
      have aB : a ∉ B := by
        intro h
        have eq := minimal_same_of_subset mB (aEq.symm ▸ insert_subset_iff.mpr ⟨h,lB⟩) mA.1
        rw [← eq,aSize] at bb
        omega
      have cB : c ∉ B := by
        intro h
        have eq := minimal_same_of_subset mB (cEq.symm ▸ insert_subset_iff.mpr ⟨h,lB⟩) mC.1
        rw [← eq,cSize] at bb
        omega
      exact covering_same_side_two_gains_with_singleton_private_parts rows complete bound
        core cover width radius minimum (by omega) tB tD xB xD aB cB aEq cEq aSize tx ac mA mB mC mD
    rcases side tK with ⟨tB,tD⟩ | ⟨tD,tB⟩ <;> rcases side xK with ⟨xB,xD⟩ | ⟨xD,xB⟩
    · exact same core cover bBig dBig mB mD tB tD xB xD
    · exact covering_split_two_gains_with_singleton_private_parts rows complete bound core cover radius minimum
        bSize dSize tB tD xD xB aEq cEq aSize cSize ac mA mB mC mD
    · have aEq' : A = insert a (insert x (insert t K)) := by simpa only [L,insert_comm t x] using aEq
      have cEq' : C = insert c (insert x (insert t K)) := by simpa only [L,insert_comm t x] using cEq
      exact covering_split_two_gains_with_singleton_private_parts rows complete bound core cover radius minimum
        bSize dSize xB xD tD tB aEq' cEq' aSize cSize ac mA mB mC mD
    · exact same (by rwa [inter_comm D B]) (by rwa [union_comm D B]) dBig bBig mD mB tD tB xD xB
  by_cases bSmall : B.card ≤ K.card+r+1
  · exact orient core cover bSmall (by omega) bLarge dLarge mB mD
  · exact orient (by rwa [inter_comm D B]) (by rwa [union_comm D B]) (by omega) (by omega)
      dLarge bLarge mD mB

end D5.S3.Combinatorics.Polycubes.ThresholdCoveringTwoGain

namespace D5.S3.Combinatorics.Polycubes

export ThresholdCoveringTwoGain (winning_replacement)

end D5.S3.Combinatorics.Polycubes
