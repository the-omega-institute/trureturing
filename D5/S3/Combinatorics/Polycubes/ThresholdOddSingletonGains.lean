/- GID: D5/S3/Combinatorics/Polycubes/ThresholdOddSingletonGains
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/ThresholdOddSingletonGains
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Data.Finset.Card]
   utility: none
   digest: A covering pair cannot tie an odd-radius pair that has one private axis per winner. -/

import D5.S3.Combinatorics.Polycubes.ThresholdCoveringExchanges
import D5.S3.Combinatorics.Polycubes.ThresholdCoveringTwoGain

import Batteries.Tactic.OpenPrivate

/-! Covering exchanges with singleton private parts at odd radius. -/

open Finset
open D5.S3.Combinatorics.Polycubes
open IntervalThresholdObstruction ThresholdPairCarriers IntervalRowFiber ThresholdComplementRows

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.ThresholdOddSingletonGains

open ThresholdCoveringExchanges ThresholdCoveringTwoGain

open private carrierCost_of_sizes from D5.S3.Combinatorics.Polycubes.ThresholdCoveringExchanges
open private winning_replacement from D5.S3.Combinatorics.Polycubes.ThresholdCoveringTwoGain

private theorem split_gains_with_singleton_private_parts_at_odd_radius {k n r : ℕ} {w : Fin k → ℕ} {q : ℕ}
    (rows : Fin (n + 1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    {A B C D K L : Finset (Fin k)} {t x a c : Fin k}
    (mA : minimalWinner w q A) (mB : minimalWinner w q B)
    (mC : minimalWinner w q C) (mD : minimalWinner w q D)
    (core : B ∩ D = K) (cover : B ∪ D = univ) (common : K ⊆ L)
    (meet : A ∩ C = L) (aEq : A = insert a L) (cEq : C = insert c L)
    (aL : a ∉ L) (cL : c ∉ L)
    (aB : a ∈ B) (cB : c ∈ B)
    (tB : t ∈ B) (tD : t ∉ D) (tL : t ∈ L) (xD : x ∈ D) (xB : x ∉ B) (xL : x ∈ L)
    (positive : 1 ≤ r)
    (minimum : ∀ U V, minimalWinner w q U → minimalWinner w q V → k + r * K.card ≤ carrierCost r U V)
    (capacity : B.card + (L.card + 1) + (r - 1) * ((L ∩ B).card) < k + r * K.card) :
    False := by
  classical
  have tx : t ≠ x := fun e => xB (e ▸ tB)
  have bd : B ≠ D := fun e => tD (e ▸ tB)
  have aA : a ∈ A := aEq.symm ▸ mem_insert_self _ _
  have cC : c ∈ C := cEq.symm ▸ mem_insert_self _ _
  have aC : a ∉ C := fun h => aL (meet ▸ mem_inter.mpr ⟨aA,h⟩)
  have cA : c ∉ A := fun h => cL (meet ▸ mem_inter.mpr ⟨h,cC⟩)
  obtain ⟨tA,tC⟩ := mem_inter.mp (meet.symm ▸ tL)
  obtain ⟨xA,xC⟩ := mem_inter.mp (meet.symm ▸ xL)
  have inside {S T : Finset (Fin k)} {i : Fin k}
      (iB : i ∈ B) (iT : i ∈ T) (iS : i ∉ S) : ¬ towardComplement B S T :=
    fun h => iS (mem_inter.mp (h.1 (mem_inter.mpr ⟨iT,iB⟩))).1
  have outside {S T : Finset (Fin k)} {i : Fin k}
      (iB : i ∉ B) (iS : i ∈ S) (iT : i ∉ T) : ¬ towardComplement B S T :=
    fun h => iT (mem_sdiff.mp (h.2 (mem_sdiff.mpr ⟨iS,iB⟩))).1
  have coreMeet : K ⊆ A ∩ C := meet.symm ▸ common
  have close {W : Finset (Fin k)} (mW : minimalWinner w q W) (gW : K ⊆ W)
      (aw : ¬ towardComplement B A W) (wa : ¬ towardComplement B W A)
      (cw : ¬ towardComplement B C W) (wc : ¬ towardComplement B W C) : False := by
    have ac := inside cB cC cA
    have ca := inside aB aA aC
    apply covering_anchors_avoid_three_incomparable rows complete bound mB mD cover bd ![A,C,W]
    · intro i
      fin_cases i <;> first | exact mA | exact mC | exact mW
    · rw [core]
      intro i
      fin_cases i
      · exact coreMeet.trans inter_subset_left
      · exact coreMeet.trans inter_subset_right
      · exact gW
    · intro i j ne
      fin_cases i <;> fin_cases j <;> first
      | exact (ne rfl).elim | exact ac | exact ca | exact aw | exact wa | exact cw | exact wc
  have hasCore {P Q W : Finset (Fin k)} {i j : Fin k}
      (pq : P ∩ Q = K) (iQ : i ∉ Q) (jP : j ∉ P) (ji : j ≠ i)
      (sub : W ⊆ insert j (P.erase i)) (mW : minimalWinner w q W)
      (mQ : minimalWinner w q Q) : K ⊆ W := by
    intro g gK
    by_contra lack
    have jK : j ∉ K := fun h => jP (mem_inter.mp (pq.symm ▸ h)).1
    have inside : W ∩ Q ⊆ insert j K := by
      intro u hu
      obtain ⟨uW,uQ⟩ := mem_inter.mp hu
      rcases mem_insert.mp (sub uW) with rfl | old
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (pq ▸ mem_inter.mpr ⟨mem_of_mem_erase old,uQ⟩)
    have proper : W ∩ Q ⊂ insert j K := Finset.ssubset_iff_subset_ne.mpr
      ⟨inside,fun eq => lack (mem_inter.mp (eq.symm ▸ mem_insert_of_mem gK)).1⟩
    have noI : i ∉ W := fun h => (mem_insert.mp (sub h)).elim
      (fun eq => ji eq.symm) (notMem_erase _ _)
    have su := card_lt_card (show W ∪ Q ⊂ univ from Finset.ssubset_iff_subset_ne.mpr
      ⟨subset_univ _,fun eq => notMem_union.mpr ⟨noI,iQ⟩ (eq.symm ▸ mem_univ i)⟩)
    rw [card_univ,Fintype.card_fin] at su
    have hi := card_lt_card proper
    rw [card_insert_of_notMem jK] at hi
    have mul := Nat.mul_le_mul_left r (show (W ∩ Q).card ≤ K.card by omega)
    have low := minimum W Q mW mQ
    unfold carrierCost at low
    omega
  rcases le_total (w t) (w x) with le | ge
  · obtain ⟨W,sub,mW⟩ := minimal_inside (winning_replacement tB xB le mB.1)
    have noT : t ∉ W := fun h => by simpa [tx] using sub h
    have wSize : W.card ≤ B.card := by
      have bPos := card_pos.mpr ⟨t,tB⟩
      have count := card_le_card sub
      rw [card_insert_of_notMem (fun h => xB (mem_of_mem_erase h)),card_erase_of_mem tB] at count
      omega
    have retained {P : Finset (Fin k)} {u : Fin k}
        (pEq : P = insert u L) (pSize : P.card = L.card + 1) (mP : minimalWinner w q P) :
        u ∈ W := by
      by_contra away
      have left : W ∩ P ⊆ insert x ((L ∩ B).erase t) := by
        intro i hi
        obtain ⟨iW,iP⟩ := mem_inter.mp hi
        have iL : i ∈ L := (mem_insert.mp (pEq ▸ iP)).resolve_left (fun e => away ((show i = u from e) ▸ iW))
        rcases mem_insert.mp (sub iW) with rfl | h
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_erase.mpr ⟨(mem_erase.mp h).1,mem_inter.mpr ⟨iL,mem_of_mem_erase h⟩⟩)
      have cost := minimum W P mW mP
      have hi := card_le_card left
      rw [card_insert_of_notMem (fun h => xB (mem_inter.mp (mem_of_mem_erase h)).2),
        card_erase_of_mem (mem_inter.mpr ⟨tL,tB⟩)] at hi
      have pos := card_pos.mpr ⟨t,mem_inter.mpr ⟨tL,tB⟩⟩
      rw [Nat.sub_add_cancel pos] at hi
      rw [carrierCost_of_sizes positive] at cost
      have mul := Nat.mul_le_mul_left (r - 1) hi
      omega
    have aW := retained aEq (by rw [aEq,card_insert_of_notMem aL]) mA
    have cW := retained cEq (by rw [cEq,card_insert_of_notMem cL]) mC
    exact close mW (hasCore core tD xB tx.symm sub mW mD) (inside cB cW cA) (inside tB tA noT)
      (inside aB aW aC) (inside tB tC noT)
  · obtain ⟨W,sub,mW⟩ := minimal_inside (winning_replacement xD tD ge mD.1)
    have noX : x ∉ W := fun h => by simpa [tx.symm] using sub h
    have notPrivate {i : Fin k} (iB : i ∈ B) (it : i ∉ L) : i ∉ W := by
      intro h
      have iD := mem_of_mem_erase ((mem_insert.mp (sub h)).resolve_left (fun e => it (e.symm ▸ tL)))
      exact it (common (core ▸ mem_inter.mpr ⟨iB,iD⟩))
    exact close mW (hasCore (by rwa [inter_comm D B]) xB tD tx sub mW mB) (outside xB xA noX) (inside aB aA (notPrivate aB aL))
      (outside xB xC noX) (inside cB cC (notPrivate cB cL))

private theorem same_anchor_gains_with_singleton_private_parts_at_odd_radius {k n r : ℕ} {w : Fin k → ℕ} {q : ℕ}
    (rows : Fin (n + 1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    {A B C D K L : Finset (Fin k)} {a c : Fin k}
    (mA : minimalWinner w q A) (mB : minimalWinner w q B)
    (mC : minimalWinner w q C) (mD : minimalWinner w q D)
    (core : B ∩ D = K) (cover : B ∪ D = univ) (common : K ⊆ L)
    (minimum : ∀ U V, minimalWinner w q U → minimalWinner w q V → k + r * K.card ≤ carrierCost r U V)
    (meet : A ∩ C = L) (lB : L ⊆ B) (gain : K.card < L.card)
    (belowCut : (r + 1) * L.card < k + r * K.card)
    (aEq : A = insert a L) (cEq : C = insert c L)
    (dSize : K.card + 3 ≤ D.card)
    (aB : a ∉ B) (cB : c ∉ B) : False := by
  classical
  have aA : a ∈ A := aEq.symm ▸ mem_insert_self _ _
  have cC : c ∈ C := cEq.symm ▸ mem_insert_self _ _
  have aC : a ∉ C := fun h => aB (lB (meet ▸ mem_inter.mpr ⟨aA,h⟩))
  have cA : c ∉ A := fun h => cB (lB (meet ▸ mem_inter.mpr ⟨h,cC⟩))
  have noSmall {P : Finset (Fin k)} (small : P.card ≤ L.card) : ¬ winning w q P := by
    intro win
    obtain ⟨W,sub,mW⟩ := minimal_inside win
    have tiny := (card_le_card sub).trans small
    have low := minimum W W mW mW
    change k + r * K.card ≤ carrierCost r W W at low
    simp only [carrierCost,union_self,inter_self] at low
    have scaled := Nat.mul_le_mul_left (r + 1) tiny
    simp only [Nat.add_mul,Nat.one_mul] at scaled belowCut
    omega
  obtain ⟨t,tL,tNe⟩ : ∃ t ∈ L, t ∉ K := by
    by_contra! h
    have small := card_le_card (show L ⊆ K from h)
    omega
  have tB := lB tL
  have tD : t ∉ D := fun h => tNe (core ▸ mem_inter.mpr ⟨tB,h⟩)
  have bd : B ≠ D := fun e => tD (e ▸ tB)
  have inside {S T : Finset (Fin k)} {i : Fin k}
      (iB : i ∈ B) (iT : i ∈ T) (iS : i ∉ S) : ¬ towardComplement B S T :=
    fun h => iS (mem_inter.mp (h.1 (mem_inter.mpr ⟨iT,iB⟩))).1
  have outside {S T : Finset (Fin k)} {i : Fin k}
      (iB : i ∉ B) (iS : i ∈ S) (iT : i ∉ T) : ¬ towardComplement B S T :=
    fun h => iT (mem_sdiff.mp (h.2 (mem_sdiff.mpr ⟨iS,iB⟩))).1
  have coreMeet : K ⊆ A ∩ C := meet.symm ▸ common
  have close {W : Finset (Fin k)} (mW : minimalWinner w q W) (gW : K ⊆ W)
      (aw : ¬ towardComplement B A W) (wa : ¬ towardComplement B W A)
      (cw : ¬ towardComplement B C W) (wc : ¬ towardComplement B W C) : False := by
    have ac := outside aB aA aC
    have ca := outside cB cC cA
    apply covering_anchors_avoid_three_incomparable rows complete bound mB mD cover bd ![A,C,W]
    · intro i
      fin_cases i <;> first | exact mA | exact mC | exact mW
    · rw [core]
      intro i
      fin_cases i
      · exact coreMeet.trans inter_subset_left
      · exact coreMeet.trans inter_subset_right
      · exact gW
    · intro i j ne
      fin_cases i <;> fin_cases j <;> first
      | exact (ne rfl).elim | exact ac | exact ca | exact aw | exact wa | exact cw | exact wc
  obtain ⟨d,dD,dFresh⟩ : ∃ d ∈ D, d ∉ insert a (insert c K) := by
    by_contra! h
    have low := card_le_card h
    have high := card_insert_le a (insert c K)
    have more := card_insert_le c K
    omega
  have dB : d ∉ B := fun h => dFresh (mem_insert_of_mem (mem_insert_of_mem (core ▸ mem_inter.mpr ⟨h,dD⟩)))
  have dL : d ∉ L := fun h => dB (lB h)
  have da : d ≠ a := fun h => dFresh (h.symm ▸ mem_insert_self _ _)
  have dc : d ≠ c := fun h => dFresh (h.symm ▸ mem_insert_of_mem (mem_insert_self _ _))
  have aNoL : a ∉ L := fun h => aB (lB h)
  have cNoL : c ∉ L := fun h => cB (lB h)
  let X := insert d L
  by_cases wins : winning w q X
  · have sx : X.card = L.card + 1 := by dsimp [X]; rw [card_insert_of_notMem dL]
    have mX : minimalWinner w q X := ⟨wins, fun P proper => noSmall (by have h := card_lt_card proper; omega)⟩
    have dX : d ∈ X := mem_insert_self _ _
    exact close mX (fun i hi => mem_insert_of_mem (common hi)) (outside aB aA (by simp [X,da.symm,aNoL]))
      (outside dB dX (by simp [aEq,da,dL]))
      (outside cB cC (by simp [X,dc.symm,cNoL]))
      (outside dB dX (by simp [cEq,dc,dL]))
  · let R := B \ L
    let T := D.erase d
    have disj : Disjoint T R := disjoint_left.mpr fun i hi hr =>
      (mem_sdiff.mp hr).2 (common (core ▸ mem_inter.mpr
        ⟨(mem_sdiff.mp hr).1,mem_of_mem_erase hi⟩))
    have sumB := sum_sdiff (f := w) lB
    have sumD := sum_erase_add D w dD
    have wB := mB.1
    have wD := mD.1
    unfold winning at wB wD wins
    rw [sum_insert dL] at wins
    have win : winning w q (T ∪ R) := by
      unfold winning
      rw [sum_union disj]
      change (∑ i ∈ T,w i) + w d = _ at sumD
      change (∑ i ∈ R,w i) + (∑ i ∈ L,w i) = _ at sumB
      omega
    obtain ⟨W,sub,mW⟩ := minimal_inside win
    have gW : K ⊆ W := by
      intro g gK
      by_contra lack
      have overlap : W ∩ A ⊆ insert a K := by
        intro i hi
        obtain ⟨iW,iA⟩ := mem_inter.mp hi
        rcases mem_insert.mp (aEq ▸ iA) with rfl | iL
        · exact mem_insert_self _ _
        rcases mem_union.mp (sub iW) with fromD | fromB
        · exact mem_insert_of_mem (core ▸ mem_inter.mpr ⟨lB iL,mem_of_mem_erase fromD⟩)
        · exact ((mem_sdiff.mp fromB).2 iL).elim
      have proper : W ∩ A ⊂ insert a K := Finset.ssubset_iff_subset_ne.mpr
        ⟨overlap,fun eq => lack (mem_inter.mp (eq.symm ▸ mem_insert_of_mem gK)).1⟩
      have overlapSize := card_lt_card proper
      have aK : a ∉ K := fun h => aB (lB (common h))
      rw [card_insert_of_notMem aK] at overlapSize
      have dW : d ∉ W := fun h =>
        (mem_union.mp (sub h)).elim (notMem_erase _ _) (fun dR => dB (mem_sdiff.mp dR).1)
      have dA : d ∉ A := by rw [aEq]; simp [da,dL]
      have unionSize := card_lt_card (show W ∪ A ⊂ univ from Finset.ssubset_iff_subset_ne.mpr
        ⟨subset_univ _, fun eq => notMem_union.mpr ⟨dW,dA⟩ (eq.symm ▸ mem_univ d)⟩)
      rw [card_univ,Fintype.card_fin] at unionSize
      have scaled := Nat.mul_le_mul_left r (show (W ∩ A).card ≤ K.card by omega)
      have low := minimum W A mW mA
      unfold carrierCost at low
      omega
    obtain ⟨u,uW,uR⟩ : ∃ u ∈ W, u ∈ R := by
      by_contra! no
      have inc : W ⊆ T := fun i hi => (mem_union.mp (sub hi)).resolve_right (no i hi)
      exact mD.2 W (inc.trans_ssubset (erase_ssubset dD)) mW.1
    obtain ⟨uB,uL⟩ := mem_sdiff.mp uR
    have uA : u ∉ A := by rw [aEq]; exact fun h => (mem_insert.mp h).elim (fun e => aB (e ▸ uB)) uL
    have uC : u ∉ C := by rw [cEq]; exact fun h => (mem_insert.mp h).elim (fun e => cB (e ▸ uB)) uL
    have tW : t ∉ W := fun h => (mem_union.mp (sub h)).elim
      (fun h => tD (mem_of_mem_erase h)) (fun h => (mem_sdiff.mp h).2 tL)
    obtain ⟨tA,tC⟩ := mem_inter.mp (meet.symm ▸ tL)
    exact close mW gW (inside uB uW uA) (inside tB tA tW) (inside uB uW uC) (inside tB tC tW)

theorem covering_gains_with_singleton_private_parts_odd_radius_excluded {k n g r : ℕ} {w : Fin k → ℕ} {q : ℕ}
    (rows : Fin (n + 1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    {A B C D K L : Finset (Fin k)}
    (mA : minimalWinner w q A) (mB : minimalWinner w q B)
    (mC : minimalWinner w q C) (mD : minimalWinner w q D)
    (core : B ∩ D = K) (cover : B ∪ D = univ)
    (meet : A ∩ C = L) (lSize : L.card = K.card + g) (common : K ⊆ L) (width : k = K.card + (r + 1) * g + 2) (enoughGains : 2 ≤ g) (radius : 3 ≤ r) (odd : r % 2 = 1)
    (total : A.card + C.card = 2 * (K.card + g + 1))
    (bOdd : B.card % 2 ≠ A.card % 2) (dOdd : D.card % 2 ≠ A.card % 2)
    (minimum : ∀ U V, minimalWinner w q U → minimalWinner w q V → k + r * K.card ≤ carrierCost r U V) : False := by
  classical
  have positive : 1 ≤ r := by omega
  have rStep : r - 1 + 1 = r := Nat.sub_add_cancel positive
  have belowCut : (r + 1) * L.card < k + r * K.card := by
    rw [lSize,Nat.mul_add,Nat.add_mul,Nat.one_mul]
    omega
  have noSmall {T : Finset (Fin k)} (mT : minimalWinner w q T) : K.card + g + 1 ≤ T.card := by
    have cost := minimum T T mT mT
    simp only [carrierCost,union_self,inter_self] at cost
    have greater : L.card < T.card := by
      by_contra! h
      have scaled := Nat.mul_le_mul_left (r + 1) h
      simp only [Nat.add_mul,Nat.one_mul] at scaled belowCut
      omega
    omega
  have aSize : A.card = K.card + g + 1 := by have pa := noSmall mA; have pc := noSmall mC; omega
  have cSize : C.card = K.card + g + 1 := by omega
  have decompose {P : Finset (Fin k)} (sub : L ⊆ P) (sz : P.card = K.card + g + 1) :
      ∃ u, u ∉ L ∧ P = insert u L := by
    have add := card_sdiff_add_card_eq_card sub
    obtain ⟨u,e⟩ := card_eq_one.mp (show (P \ L).card = 1 by omega)
    have hu := mem_sdiff.mp (e.symm ▸ (mem_singleton_self u : u ∈ ({u} : Finset (Fin k))))
    have rest := sdiff_union_of_subset sub
    rw [e,singleton_union] at rest
    exact ⟨u,hu.2,rest.symm⟩
  obtain ⟨a,aL,aEq⟩ := decompose (meet ▸ inter_subset_left) aSize
  obtain ⟨c,cL,cEq⟩ := decompose (meet ▸ inter_subset_right) cSize
  have bLarge := noSmall mB
  have dLarge := noSmall mD
  have qFull {B D : Finset (Fin k)} (core : B ∩ D = K) (cover : B ∪ D = univ)
      (bOdd : B.card % 2 ≠ A.card % 2) (dLarge : K.card + g + 1 ≤ D.card)
      (mB : minimalWinner w q B) (mD : minimalWinner w q D) (lB : L ⊆ B) : False := by
    have outside {P : Finset (Fin k)} {p : Fin k} (pEq : P = insert p L)
        (pSize : P.card = K.card + g + 1) (mP : minimalWinner w q P) : p ∉ B := by
      intro h
      have sub : P ⊆ B := pEq.symm ▸ insert_subset_iff.mpr ⟨h,lB⟩
      have same := minimal_same_of_subset mB sub mP.1
      rw [← same,pSize] at bOdd
      omega
    exact same_anchor_gains_with_singleton_private_parts_at_odd_radius rows complete bound
      mA mB mC mD core cover common minimum meet lB (by omega) belowCut aEq cEq (by omega)
      (outside aEq aSize mA) (outside cEq cSize mC)
  by_cases allB : L ⊆ B
  · exact qFull core cover bOdd dLarge mB mD allB
  by_cases allD : L ⊆ D
  · exact qFull (by rwa [inter_comm D B]) (by rwa [union_comm D B]) dOdd bLarge mD mB allD
  have anchorTotal : B.card + D.card = k + K.card := by
    have counts := card_union_add_card_inter B D
    rw [core,cover,card_univ,Fintype.card_fin] at counts
    omega
  have parts : (L ∩ B).card + (L ∩ D).card = 2 * K.card + g := by
    have all : (L ∩ B) ∪ (L ∩ D) = L := by rw [← inter_union_distrib_left, cover, inter_univ]
    have shared : (L ∩ B) ∩ (L ∩ D) = K := by
      ext i
      rw [mem_inter,mem_inter,mem_inter]
      constructor
      · intro h
        exact core ▸ mem_inter.mpr ⟨h.1.2,h.2.2⟩
      · intro h
        obtain ⟨iB,iD⟩ := mem_inter.mp (core.symm ▸ h)
        exact ⟨⟨common h,iB⟩,⟨common h,iD⟩⟩
    have counts := card_union_add_card_inter (L ∩ B) (L ∩ D)
    rw [all,shared,lSize] at counts
    omega
  have each {B D : Finset (Fin k)} (core : B ∩ D = K) (cover : B ∪ D = univ)
      (mB : minimalWinner w q B) (mD : minimalWinner w q D)
      (notAllB : ¬ L ⊆ B) (notAllD : ¬ L ⊆ D) (tight : B.card + (K.card + g + 1) + (r - 1) * (L ∩ B).card < k + r * K.card) :
      False := by
    have privateInB {P : Finset (Fin k)} {u : Fin k}
        (pEq : P = insert u L) (pSize : P.card = K.card + g + 1) (mP : minimalWinner w q P) : u ∈ B := by
      by_contra uB
      have sub : P ∩ B ⊆ L ∩ B := by
        intro i hi
        obtain ⟨iP,iB⟩ := mem_inter.mp hi
        have iL : i ∈ L :=
          (mem_insert.mp (pEq ▸ iP)).resolve_left (fun e => uB ((show i = u from e) ▸ iB))
        exact mem_inter.mpr ⟨iL,iB⟩
      have cap := card_le_card sub
      have low := minimum P B mP mB
      rw [carrierCost_of_sizes positive] at low
      have scaled := Nat.mul_le_mul_left (r - 1) cap
      omega
    obtain ⟨t,tL,tD⟩ : ∃ i ∈ L, i ∉ D := by
      by_contra! all
      exact notAllD all
    obtain ⟨x,xL,xB⟩ : ∃ i ∈ L, i ∉ B := by
      by_contra! all
      exact notAllB all
    have tB := (mem_union.mp (cover.symm ▸ mem_univ t)).resolve_right tD
    have xD := (mem_union.mp (cover.symm ▸ mem_univ x)).resolve_left xB
    exact split_gains_with_singleton_private_parts_at_odd_radius rows complete bound mA mB mC mD
      core cover common meet aEq cEq aL cL (privateInB aEq aSize mA)
      (privateInB cEq cSize mC) tB tD tL xD xB xL positive minimum (by simpa only [lSize] using tight)
  have sumIntersections :
      (r - 1) * (L ∩ B).card + (r - 1) * (L ∩ D).card = (r - 1) * (2 * K.card + g) := by
    rw [← Nat.mul_add,parts]
  have atCore : (r - 1) * (2 * K.card) + 2 * K.card = 2 * (r * K.card) := by
    have merged : (r - 1) * K.card + K.card = r * K.card := by
      calc
        _ = (r - 1 + 1) * K.card := by rw [Nat.add_mul,Nat.one_mul]
        _ = _ := by rw [rStep]
    rw [Nat.mul_left_comm,← Nat.mul_add,merged]
  have atGains : (r - 1) * g + 2 * g = (r + 1) * g := by
    rw [← Nat.add_mul]
    have h : r - 1 + 2 = r + 1 := by omega
    rw [h]
  rw [Nat.mul_add] at sumIntersections
  have bothSum :
      B.card + (K.card + g + 1) + (r - 1) * (L ∩ B).card +
      (D.card + (K.card + g + 1) + (r - 1) * (L ∩ D).card) = 2 * (k + r * K.card) := by omega
  have predEven : (r - 1) % 2 = 0 := by omega
  have productEven : (r + 1) * g % 2 = 0 := by
    have even : (r + 1) % 2 = 0 := by omega
    simp [Nat.mul_mod,even]
  have coreParity : (r * K.card) % 2 = K.card % 2 := by
    rw [Nat.mul_mod,odd,one_mul,Nat.mod_mod]
  have floorEven : (k + r * K.card) % 2 = 0 := by omega
  have capacityOdd : (B.card + (K.card + g + 1) + (r - 1) * (L ∩ B).card) % 2 = 1 := by
    have extraEven : ((r - 1) * (L ∩ B).card) % 2 = 0 := by simp [Nat.mul_mod,predEven]
    omega
  have oneSmall : B.card + (K.card + g + 1) + (r - 1) * (L ∩ B).card < k + r * K.card ∨
      D.card + (K.card + g + 1) + (r - 1) * (L ∩ D).card < k + r * K.card := by omega
  rcases oneSmall with smallB | smallD
  · exact each core cover mB mD allB allD smallB
  · exact each (by rwa [inter_comm D B]) (by rwa [union_comm D B]) mD mB allD allB smallD

end D5.S3.Combinatorics.Polycubes.ThresholdOddSingletonGains
