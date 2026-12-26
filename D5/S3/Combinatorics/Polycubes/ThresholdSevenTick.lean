/- GID: D5/S3/Combinatorics/Polycubes/ThresholdSevenTick
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/ThresholdSevenTick
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Data.Finset.Card]
   utility: none
   digest: Threshold winners determine the odd-radius grouped tick through seven extra axes. -/

import D5.S3.Combinatorics.Polycubes.ThresholdExtendedTick

/-! At radius plus seven, nested carriers with no unused axis have complementary anchors
or two common anchor axes. Threshold exchanges exclude both possibilities. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.ThresholdSevenTick

open Finset
open IntervalThresholdObstruction IntervalRowFiber ThresholdPairCarriers ThresholdComplementRows
open ThresholdPairOptima ThresholdExtendedTick ThresholdBoundaryTick ThresholdRelaxedTick
open IntervalGroupedScore GroupedFillTick

private abbrev weight {k : ℕ} (w : Fin k → ℕ) (S : Finset (Fin k)) := ∑ i ∈ S, w i
private theorem against_inside {k : ℕ} {B S T : Finset (Fin k)} {i : Fin k}
    (inB : i ∈ B) (inT : i ∈ T) (outS : i ∉ S) : ¬ towardComplement B S T :=
  fun h => outS (mem_inter.mp (h.1 (mem_inter.mpr ⟨inT, inB⟩))).1

private theorem against_outside {k : ℕ} {B S T : Finset (Fin k)} {i : Fin k}
    (outB : i ∉ B) (inS : i ∈ S) (outT : i ∉ T) : ¬ towardComplement B S T :=
  fun h => outT (mem_sdiff.mp (h.2 (mem_sdiff.mpr ⟨inS, outB⟩))).1

private theorem complementary_anchors_exclude_private_axis_on_same_side
    {k n : ℕ} {w : Fin k → ℕ} {q : ℕ}
    (rows : Fin (n + 1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    {A B C : Finset (Fin k)}
    (mA : minimalWinner w q A) (mC : minimalWinner w q C)
    (mB : minimalWinner w q B) (mD : minimalWinner w q Bᶜ)
    (bD : B ≠ Bᶜ) (aB : A ≠ B) (cB : C ≠ B)
    (aPrivate : ∃ i, i ∈ A ∧ i ∈ B ∧ i ∉ C)
    (cPrivate : ∃ i, i ∈ C ∧ i ∈ B ∧ i ∉ A)
    (outside : Disjoint (A \ B) (C \ B)) : False := by
  classical
  have cover : B ∪ Bᶜ = univ := by simp
  have nAC : ¬ towardComplement B A C := by
    obtain ⟨i,iC,iB,iA⟩ := cPrivate
    exact against_inside iB iC iA
  have nCA : ¬ towardComplement B C A := by
    obtain ⟨i,iA,iB,iC⟩ := aPrivate
    exact against_inside iB iA iC
  have cross {S T : Finset (Fin k)} (mS : minimalWinner w q S) (mT : minimalWinner w q T)
      (sB : S ≠ B)
      (tPrivate : ∃ i, i ∈ T ∧ i ∈ B ∧ i ∉ S)
      (out : Disjoint (S \ B) (T \ B))
      (win : winning w q ((S ∩ B) ∪ (T \ B))) :
      ∃ W, minimalWinner w q W ∧
        ¬ towardComplement B S W ∧ ¬ towardComplement B W S ∧
        ¬ towardComplement B T W ∧ ¬ towardComplement B W T := by
    obtain ⟨W,sub,mW⟩ := minimal_inside win
    obtain ⟨t,tT,tB,ntS⟩ := tPrivate
    have inS {i : Fin k} (hi : i ∈ W) (ib : i ∈ B) : i ∈ S :=
      (mem_union.mp (sub hi)).elim (fun h => (mem_inter.mp h).1)
        (fun h => ((mem_sdiff.mp h).2 ib).elim)
    have inT {i : Fin k} (hi : i ∈ W) (ib : i ∉ B) : i ∈ T :=
      (mem_union.mp (sub hi)).elim (fun h => (ib (mem_inter.mp h).2).elim)
        (fun h => (mem_sdiff.mp h).1)
    have Woutside : ∃ i, i ∈ W ∧ i ∉ B := by
      by_contra! all
      have eq := minimal_same_of_subset mB all mW.1
      apply sB
      exact (minimal_same_of_subset mS (fun i hi => inS (eq.symm ▸ hi) hi) mB.1).symm
    have Soutside : ∃ i, i ∈ S ∧ i ∉ B := by
      by_contra! all
      exact sB (minimal_same_of_subset mB all mS.1)
    obtain ⟨u,uS,uB⟩ := Soutside
    obtain ⟨v,vW,vB⟩ := Woutside
    have uW : u ∉ W := fun h =>
      disjoint_left.mp out (mem_sdiff.mpr ⟨uS,uB⟩) (mem_sdiff.mpr ⟨inT h uB,uB⟩)
    have vS : v ∉ S := fun h =>
      disjoint_left.mp out (mem_sdiff.mpr ⟨h,vB⟩) (mem_sdiff.mpr ⟨inT vW vB,vB⟩)
    have tW : t ∉ W := fun h => ntS (inS h tB)
    refine ⟨W,mW,against_outside uB uS uW,against_outside vB vW vS,?_,
      against_inside tB tT tW⟩
    intro h
    have wT : W ⊆ T := fun i hi => by
      by_cases ib : i ∈ B
      · exact (mem_inter.mp (h.1 (mem_inter.mpr ⟨hi,ib⟩))).1
      · exact inT hi ib
    exact tW ((minimal_same_of_subset mT wT mW.1).symm ▸ tT)
  have finish (W : Finset (Fin k)) (mW : minimalWinner w q W)
      (aw : ¬ towardComplement B A W) (wa : ¬ towardComplement B W A)
      (cw : ¬ towardComplement B C W) (wc : ¬ towardComplement B W C) : False := by
    apply covering_anchors_avoid_three_incomparable rows complete bound mB mD cover bD ![A,C,W]
    · intro i
      fin_cases i <;> first | exact mA | exact mC | exact mW
    · simp
    · intro i j ne
      fin_cases i <;> fin_cases j <;>
        first | exact (ne rfl).elim | exact nAC | exact nCA | exact aw | exact wa | exact cw | exact wc
  have weight_union {S T : Finset (Fin k)} :
      (∑ i ∈ (S ∩ B) ∪ (T \ B), w i) =
        (∑ i ∈ S ∩ B, w i) + (∑ i ∈ T \ B, w i) := by
    apply sum_union
    exact disjoint_left.mpr fun i hi hj => (mem_sdiff.mp hj).2 (mem_inter.mp hi).2
  have winA : q ≤ ∑ i ∈ A, w i := mA.1
  have winC : q ≤ ∑ i ∈ C, w i := mC.1
  have splitA := sum_sdiff (f := w) (show A ∩ B ⊆ A from inter_subset_left)
  have splitC := sum_sdiff (f := w) (show C ∩ B ⊆ C from inter_subset_left)
  have aEq : A \ (A ∩ B) = A \ B := by ext i; simp
  have cEq : C \ (C ∩ B) = C \ B := by ext i; simp
  rw [aEq] at splitA
  rw [cEq] at splitC
  by_cases win : winning w q ((A ∩ B) ∪ (C \ B))
  · obtain ⟨W,mW,aw,wa,cw,wc⟩ := cross mA mC aB cPrivate outside win
    exact finish W mW aw wa cw wc
  · have other : winning w q ((C ∩ B) ∪ (A \ B)) := by
      change ¬ q ≤ ∑ i ∈ (A ∩ B) ∪ (C \ B), w i at win
      change q ≤ ∑ i ∈ (C ∩ B) ∪ (A \ B), w i
      rw [weight_union] at win ⊢
      omega
    obtain ⟨W,mW,cw,wc,aw,wa⟩ := cross mC mA cB aPrivate outside.symm other
    exact finish W mW aw wa cw wc

private theorem complementary_anchors_exclude_all_private_axes_outside
    {k n : ℕ} {w : Fin k → ℕ} {q : ℕ}
    (rows : Fin (n + 1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    {U V B : Finset (Fin k)} {t : Fin k}
    (tB : t ∈ B) (uB : Disjoint U B) (vB : Disjoint V B) (sep : Disjoint U V)
    (uSize : 2 ≤ U.card) (vSize : 2 ≤ V.card)
    (mU : minimalWinner w q (insert t U)) (mV : minimalWinner w q (insert t V))
    (mB : minimalWinner w q B) (mD : minimalWinner w q Bᶜ)
    (bD : B ≠ Bᶜ) : False := by
  classical
  have cover : B ∪ Bᶜ = univ := by simp
  have cross {U V : Finset (Fin k)} (uB : Disjoint U B) (vB : Disjoint V B) (sep : Disjoint U V)
      (uSize : 2 ≤ U.card) (vSize : 2 ≤ V.card)
      (mU : minimalWinner w q (insert t U)) (mV : minimalWinner w q (insert t V))
      {u v : Fin k} (uU : u ∈ U) (vV : v ∈ V) (wide : w u ≤ w v) : False := by
    have tU : t ∉ U := fun h => disjoint_left.mp uB h tB
    have tV : t ∉ V := fun h => disjoint_left.mp vB h tB
    have uV : u ∉ V := fun h => disjoint_left.mp sep uU h
    have vU : v ∉ U := fun h => disjoint_left.mp sep h vV
    have ut : u ≠ t := fun e => tU (e ▸ uU)
    have vt : v ≠ t := fun e => tV (e ▸ vV)
    have un : u ∉ B := fun h => disjoint_left.mp uB uU h
    have vn : v ∉ B := fun h => disjoint_left.mp vB vV h
    have uv : u ≠ v := fun h => uV (h.symm ▸ vV)
    let A := insert t U
    let C := insert t V
    let T := insert t (insert v (U.erase u))
    have win : winning w q T := by
      have winU : q ≤ ∑ i ∈ A, w i := mU.1
      dsimp only [A] at winU
      rw [sum_insert tU] at winU
      have split := sum_erase_add U w uU
      change q ≤ ∑ i ∈ insert t (insert v (U.erase u)), w i
      rw [sum_insert (by simp [vt.symm,tU]),sum_insert (by simp [vU])]
      omega
    obtain ⟨W,sub,mW⟩ := minimal_inside win
    have uW : u ∉ W := fun h => (by simpa [T,ut,uv] using sub h : False)
    have vW : v ∈ W := by
      by_contra absent
      have wA : W ⊆ A := by
        intro i hi
        have it := sub hi
        rcases mem_insert.mp it with rfl | rest
        · exact mem_insert_self _ _
        rcases mem_insert.mp rest with rfl | inU
        · exact (absent hi).elim
        · exact mem_insert_of_mem (mem_of_mem_erase inU)
      exact uW ((minimal_same_of_subset mU wA mW.1).symm ▸ mem_insert_of_mem uU)
    obtain ⟨s,sW,sU⟩ : ∃ s ∈ W, s ∈ U := by
      by_contra! none
      have only : W ⊆ insert t ({v} : Finset (Fin k)) := by
        intro i hi
        rcases mem_insert.mp (sub hi) with rfl | hi'
        · exact mem_insert_self _ _
        rcases mem_insert.mp hi' with rfl | hi'
        · exact mem_insert_of_mem (mem_singleton_self _)
        · exact (none i hi (mem_of_mem_erase hi')).elim
      have wC : W ⊆ C := only.trans (insert_subset_iff.mpr
        ⟨mem_insert_self _ _,singleton_subset_iff.mpr (mem_insert_of_mem vV)⟩)
      have mem : ∃ x ∈ V, x ≠ v := by
        by_contra! all
        have vSmall : V ⊆ {v} := fun i hi => mem_singleton.mpr (all i hi)
        have h := card_le_card vSmall
        simp at h
        omega
      obtain ⟨x,xV,xv⟩ := mem
      have xt : x ≠ t := fun h => tV (h ▸ xV)
      have xW : x ∉ W := fun h => by simpa [xt,xv] using only h
      exact xW ((minimal_same_of_subset mV wC mW.1).symm ▸ mem_insert_of_mem xV)
    obtain ⟨y,yV,yv⟩ : ∃ y ∈ V, y ≠ v := by
      by_contra! all
      have h := card_le_card (show V ⊆ {v} from fun i hi => mem_singleton.mpr (all i hi))
      simp at h
      omega
    have yt : y ≠ t := fun e => tV (e ▸ yV)
    have yU : y ∉ U := fun h => disjoint_left.mp sep h yV
    have yW : y ∉ W := fun h => by simpa [T,yt,yv,yU] using sub h
    have sn : s ∉ B := fun h => disjoint_left.mp uB sU h
    have st : s ≠ t := fun e => tU (e ▸ sU)
    have sV : s ∉ V := fun h => disjoint_left.mp sep sU h
    have yn : y ∉ B := fun h => disjoint_left.mp vB yV h
    have nAC : ¬ towardComplement B A C :=
      against_outside un (mem_insert_of_mem uU) (by simp [C,ut,uV])
    have nCA : ¬ towardComplement B C A :=
      against_outside vn (mem_insert_of_mem vV) (by simp [A,vt,vU])
    have nAW : ¬ towardComplement B A W := against_outside un (mem_insert_of_mem uU) uW
    have nWA : ¬ towardComplement B W A := against_outside vn vW (by simp [A,vt,vU])
    have nCW : ¬ towardComplement B C W := against_outside yn (mem_insert_of_mem yV) yW
    have nWC : ¬ towardComplement B W C := against_outside sn sW (by simp [C,st,sV])
    apply covering_anchors_avoid_three_incomparable rows complete bound mB mD cover bD ![A,C,W]
    · intro i
      fin_cases i <;> first | exact mU | exact mV | exact mW
    · simp
    · intro i j ne
      fin_cases i <;> fin_cases j <;>
        first | exact (ne rfl).elim | exact nAC | exact nCA | exact nAW |
          exact nWA | exact nCW | exact nWC
  obtain ⟨u,uU⟩ := card_pos.mp (show 0 < U.card by omega)
  obtain ⟨v,vV⟩ := card_pos.mp (show 0 < V.card by omega)
  rcases le_total (w u) (w v) with le | ge
  · exact cross uB vB sep uSize vSize mU mV uU vV le
  · exact cross vB uB sep.symm vSize uSize mV mU vV uU ge

private theorem complementary_anchors_exclude_one_private_inside
    {k n : ℕ} {w : Fin k → ℕ} {q : ℕ}
    (rows : Fin (n + 1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    {A B C : Finset (Fin k)} {t : Fin k}
    (tB : t ∈ B) (tA : t ∈ A) (tC : t ∈ C) (meet : A ∩ C = {t})
    (aSide : A ∩ B = {t}) (aOutside : 2 ≤ (A \ B).card)
    (cSide : ∃ i, i ∈ C ∧ i ∈ B ∧ i ≠ t)
    (cNeB : C ≠ B)
    (mA : minimalWinner w q A) (mC : minimalWinner w q C)
    (mB : minimalWinner w q B) (mD : minimalWinner w q Bᶜ) : False := by
  classical
  have cover : B ∪ Bᶜ = univ := by simp
  have bD : B ≠ Bᶜ := fun e => (mem_compl.mp (e ▸ tB)) tB
  obtain ⟨x,xC,xB,xt⟩ := cSide
  have xA : x ∉ A := fun h => xt (mem_singleton.mp (meet ▸ mem_inter.mpr ⟨h,xC⟩))
  have nAC := against_inside (S := A) (T := C) xB xC xA
  have cOutside : ∃ j, j ∈ C ∧ j ∉ B := by
    by_contra! sub
    exact cNeB (minimal_same_of_subset mB sub mC.1)
  obtain ⟨c,cC,cB⟩ := cOutside
  have cA : c ∉ A := fun h =>
    (fun e : c = t => cB (e ▸ tB)) (mem_singleton.mp (meet ▸ mem_inter.mpr ⟨h,cC⟩))
  have incomparableCA : ¬ towardComplement B C A := against_outside cB cC cA
  have close (W : Finset (Fin k)) (mW : minimalWinner w q W)
      (aw : ¬ towardComplement B A W) (wa : ¬ towardComplement B W A)
      (cw : ¬ towardComplement B C W) (wc : ¬ towardComplement B W C) : False := by
    apply covering_anchors_avoid_three_incomparable rows complete bound mB mD cover bD ![A,C,W]
    · intro i
      fin_cases i <;> first | exact mA | exact mC | exact mW
    · simp
    · intro i j ne
      fin_cases i <;> fin_cases j <;>
        first | exact (ne rfl).elim | exact nAC | exact incomparableCA |
          exact aw | exact wa | exact cw | exact wc
  let X := C ∩ B
  have single_winning (d : Fin k) (dB : d ∉ B) : winning w q (insert d X) := by
    by_contra win
    have dX : d ∉ X := fun h => dB (mem_inter.mp h).2
    let R := B \ X
    let S := Bᶜ.erase d
    have dD : d ∈ Bᶜ := mem_compl.mpr dB
    have disj : Disjoint S R := disjoint_left.mpr fun i hi hj =>
      (mem_compl.mp (mem_of_mem_erase hi)) (mem_sdiff.mp hj).1
    have splitB := sum_sdiff (f := w) (show X ⊆ B from inter_subset_right)
    have splitD := sum_erase_add Bᶜ w dD
    have bWin : q ≤ ∑ i ∈ B, w i := mB.1
    have dWin : q ≤ ∑ i ∈ Bᶜ, w i := mD.1
    change ¬ q ≤ ∑ i ∈ insert d X, w i at win
    rw [sum_insert dX] at win
    have replace : winning w q (S ∪ R) := by
      unfold winning
      rw [sum_union disj]
      change q ≤ (∑ i ∈ Bᶜ.erase d, w i) + ∑ i ∈ B \ X, w i
      omega
    obtain ⟨W,sub,mW⟩ := minimal_inside replace
    have omitted {i : Fin k} (h : i ∈ X) : i ∉ W := fun hw =>
      (mem_union.mp (sub hw)).elim
        (fun hs => (mem_compl.mp (mem_of_mem_erase hs)) (mem_inter.mp h).2)
        (fun hr => (mem_sdiff.mp hr).2 h)
    have tW := omitted (mem_inter.mpr ⟨tC,tB⟩)
    obtain ⟨u,uW,uR⟩ : ∃ i ∈ W, i ∈ R := by
      by_contra! missing
      have subS : W ⊆ S := fun i hi => (mem_union.mp (sub hi)).resolve_right (missing i hi)
      exact mD.2 W (subS.trans_ssubset (erase_ssubset dD)) mW.1
    obtain ⟨uB,uX⟩ := mem_sdiff.mp uR
    have uC : u ∉ C := fun h => uX (mem_inter.mpr ⟨h,uB⟩)
    have uA : u ∉ A := fun h =>
      uX (mem_inter.mpr ⟨(mem_singleton.mp (aSide ▸ mem_inter.mpr ⟨h,uB⟩)).symm ▸ tC,uB⟩)
    exact close W mW (against_inside uB uW uA) (against_inside tB tA tW)
      (against_inside uB uW uC) (against_inside tB tC tW)

  have lift (d : Fin k) (dB : d ∉ B) (dC : d ∉ C) :
      ∃ W, minimalWinner w q W ∧ d ∈ W ∧ W ⊆ insert d X := by
    obtain ⟨W,sub,mW⟩ := minimal_inside (single_winning d dB)
    refine ⟨W,mW,?_,sub⟩
    by_contra absent
    have subC : W ⊆ C := fun i hi =>
      (mem_inter.mp ((mem_insert.mp (sub hi)).resolve_left (fun e => absent (e ▸ hi)))).1
    have eq := minimal_same_of_subset mC subC mW.1
    have cin : c ∈ insert d X := sub (eq.symm ▸ cC)
    exact (mem_insert.mp cin).elim
      (fun e => dC (e ▸ cC)) (fun h => cB (mem_inter.mp h).2)
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (A \ B).card by omega)
  have bigger := card_erase_of_mem ha
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < ((A \ B).erase a).card by omega)
  obtain ⟨ba,hb⟩ := mem_erase.mp hb
  obtain ⟨aA,aB⟩ := mem_sdiff.mp ha
  obtain ⟨bA,bB⟩ := mem_sdiff.mp hb
  have aC : a ∉ C := fun h => aB ((mem_singleton.mp (meet ▸ mem_inter.mpr ⟨aA,h⟩)).symm ▸ tB)
  have bC : b ∉ C := fun h => bB ((mem_singleton.mp (meet ▸ mem_inter.mpr ⟨bA,h⟩)).symm ▸ tB)
  obtain ⟨W,mW,aW,subW⟩ := lift a aB aC
  obtain ⟨Z,mZ,bZ,subZ⟩ := lift b bB bC
  have unique {P : Finset (Fin k)} {d u : Fin k} (sub : P ⊆ insert d X)
      (uB : u ∉ B) (ud : u ≠ d) : u ∉ P := fun h =>
    (mem_insert.mp (sub h)).elim ud (fun j => uB (mem_inter.mp j).2)
  have ca : c ≠ a := fun h => aC (h ▸ cC)
  have cb : c ≠ b := fun h => bC (h ▸ cC)
  have nCW := against_outside cB cC (unique subW cB ca)
  have nWC := against_outside aB aW aC
  have nCZ := against_outside cB cC (unique subZ cB cb)
  have nZC := against_outside bB bZ bC
  have nWZ := against_outside aB aW (unique subZ aB ba.symm)
  have nZW := against_outside bB bZ (unique subW bB ba)
  apply covering_anchors_avoid_three_incomparable rows complete bound mB mD cover bD ![C,W,Z]
  · intro i
    fin_cases i <;> first | exact mC | exact mW | exact mZ
  · simp
  · intro i j ne
    fin_cases i <;> fin_cases j <;>
      first | exact (ne rfl).elim | exact nCW | exact nWC | exact nCZ |
        exact nZC | exact nWZ | exact nZW

private theorem complementary_anchors_exclude_single_axis_intersection
    {k n : ℕ} {w : Fin k → ℕ} {q : ℕ}
    (rows : Fin (n + 1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    {A B C : Finset (Fin k)} {t : Fin k}
    (meet : A ∩ C = {t}) (aB : A ≠ B) (aD : A ≠ Bᶜ)
    (cB : C ≠ B) (cD : C ≠ Bᶜ) (aSize : 3 ≤ A.card) (cSize : 3 ≤ C.card)
    (mA : minimalWinner w q A) (mC : minimalWinner w q C)
    (mB : minimalWinner w q B) (mD : minimalWinner w q Bᶜ) : False := by
  classical
  have tA : t ∈ A := (mem_inter.mp (meet.symm ▸ mem_singleton_self t)).1
  have tC : t ∈ C := (mem_inter.mp (meet.symm ▸ mem_singleton_self t)).2
  have main {B : Finset (Fin k)} (tB : t ∈ B)
      (aB : A ≠ B) (cB : C ≠ B)
      (mB : minimalWinner w q B) (mD : minimalWinner w q Bᶜ) : False := by
    have bD : B ≠ Bᶜ := fun e => (mem_compl.mp (e ▸ tB)) tB
    have outside : Disjoint (A \ B) (C \ B) := by
      apply disjoint_left.mpr
      intro i ia ic
      have it := mem_singleton.mp (meet ▸ mem_inter.mpr ⟨(mem_sdiff.mp ia).1,(mem_sdiff.mp ic).1⟩)
      exact (mem_sdiff.mp ia).2 (it.symm ▸ tB)
    have tOnly {S : Finset (Fin k)} (tS : t ∈ S)
        (no : ¬ ∃ i, i ∈ S ∧ i ∈ B ∧ i ≠ t) : S ∩ B = {t} := by
      ext i
      constructor
      · intro hi
        have h := mem_inter.mp hi
        exact mem_singleton.mpr (by by_contra nott; exact no ⟨i,h.1,h.2,nott⟩)
      · intro h
        rw [mem_singleton.mp h]
        exact mem_inter.mpr ⟨tS,tB⟩
    have large {S : Finset (Fin k)} (one : S ∩ B = {t}) (card : 3 ≤ S.card) :
        2 ≤ (S \ B).card := by
      have h := card_sdiff_add_card_inter S B
      rw [one,card_singleton] at h
      omega
    by_cases aInside : ∃ i, i ∈ A ∧ i ∈ B ∧ i ≠ t <;>
      by_cases cInside : ∃ i, i ∈ C ∧ i ∈ B ∧ i ≠ t
    · have private_axis {S T : Finset (Fin k)} (iST : S ∩ T = {t})
          (yes : ∃ i, i ∈ S ∧ i ∈ B ∧ i ≠ t) : ∃ i, i ∈ S ∧ i ∈ B ∧ i ∉ T := by
        obtain ⟨i,iS,iB,ne⟩ := yes
        exact ⟨i,iS,iB,fun iT => ne (mem_singleton.mp (iST ▸ mem_inter.mpr ⟨iS,iT⟩))⟩
      exact complementary_anchors_exclude_private_axis_on_same_side rows complete bound
        mA mC mB mD bD aB cB (private_axis meet aInside) (private_axis (by rwa [inter_comm]) cInside) outside
    · have one := tOnly tC cInside
      exact complementary_anchors_exclude_one_private_inside rows complete bound tB tC tA
        (by rwa [inter_comm]) one (large one cSize) aInside aB mC mA mB mD
    · have one := tOnly tA aInside
      exact complementary_anchors_exclude_one_private_inside rows complete bound tB tA tC
        meet one (large one aSize) cInside cB mA mC mB mD
    · have oneA := tOnly tA aInside
      have oneC := tOnly tC cInside
      have reconstructed {S : Finset (Fin k)} (tS : t ∈ S) (one : S ∩ B = {t}) :
          insert t (S \ B) = S := by
        ext i
        constructor
        · intro h
          exact (mem_insert.mp h).elim (fun e => e.symm ▸ tS) (fun j => (mem_sdiff.mp j).1)
        · intro h
          by_cases iB : i ∈ B
          · exact mem_insert.mpr (Or.inl (mem_singleton.mp (one ▸ mem_inter.mpr ⟨h,iB⟩)))
          · exact mem_insert_of_mem (mem_sdiff.mpr ⟨h,iB⟩)
      exact complementary_anchors_exclude_all_private_axes_outside rows complete bound tB
        (disjoint_left.mpr fun i hi hb => (mem_sdiff.mp hi).2 hb)
        (disjoint_left.mpr fun i hi hb => (mem_sdiff.mp hi).2 hb)
        outside (large oneA aSize) (large oneC cSize)
        ((reconstructed tA oneA).symm ▸ mA) ((reconstructed tC oneC).symm ▸ mC) mB mD bD
  by_cases tB : t ∈ B
  · exact main tB aB cB mB mD
  · exact main (mem_compl.mpr tB) aD cD mD (by simpa)

private theorem replacement_minimum_contains_core {k r : ℕ} {w : Fin k → ℕ} {q : ℕ}
    {K A S W : Finset (Fin k)}
    (minimum : ∀ T U, minimalWinner w q T → minimalWinner w q U →
      k + r * K.card ≤ carrierCost r T U)
    (aMin : minimalWinner w q A) (wMin : minimalWinner w q W) (inside : W ⊆ S)
    {x : Fin k} (outside : x ∉ S ∪ A)
    (overlap : ∀ z ∈ K, (S.erase z ∩ A).card ≤ K.card) : K ⊆ W := by
  intro z zK
  by_contra absent
  have retain : W ⊆ S.erase z := fun i hi => mem_erase.mpr
    ⟨fun eq => absent (eq ▸ hi), inside hi⟩
  have xOutside : x ∉ W ∪ A := fun hx =>
    outside (union_subset_union inside Subset.rfl hx)
  have proper : W ∪ A ⊂ univ :=
    Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, fun e => xOutside (e.symm ▸ mem_univ x)⟩
  have size := card_lt_card proper
  rw [card_univ,Fintype.card_fin] at size
  have near := (card_le_card (inter_subset_inter retain Subset.rfl)).trans (overlap z zK)
  have fee := Nat.mul_le_mul_left r near
  have lower := minimum W A wMin aMin
  unfold carrierCost at lower
  omega

private theorem core_small_companion {k n r : ℕ} {w : Fin k → ℕ} {q : ℕ}
    (rows : Fin (n + 1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    {B D C K : Finset (Fin k)} {t a : Fin k}
    (core : B ∩ D = K) (cover : B ∪ D = univ)
    (tB : t ∈ B) (tD : t ∉ D) (aB : a ∉ B)
    (mB : minimalWinner w q B) (mD : minimalWinner w q D)
    (mA : minimalWinner w q (insert t (insert a K))) (mC : minimalWinner w q C)
    (meet : insert t (insert a K) ∩ C = insert t K)
    (large : K.card + 2 < C.card) (cB : C ≠ B)
    (lower : ∀ U V, minimalWinner w q U → minimalWinner w q V →
      k + r * K.card ≤ carrierCost r U V) : False := by
  classical
  let A := insert t (insert a K)
  have kB : K ⊆ B := core ▸ inter_subset_left
  have kD : K ⊆ D := core ▸ inter_subset_right
  have tK : t ∉ K := fun h => tD (kD h)
  have aK : a ∉ K := fun h => aB (kB h)
  have ta : t ≠ a := fun e => aB (e ▸ tB)
  have aA : a ∈ A := mem_insert_of_mem (mem_insert_self _ _)
  have tA : t ∈ A := mem_insert_self _ _
  have tC : t ∈ C := (mem_inter.mp (meet.symm ▸ mem_insert_self t K)).2
  have kC : K ⊆ C := fun i hi => (mem_inter.mp (meet.symm ▸ mem_insert_of_mem hi)).2
  have cD : C ≠ D := fun e => tD (e ▸ tC)
  have bD : B ≠ D := fun e => tD (e ▸ tB)
  have sizeA : A.card = K.card + 2 := by
    simp [A,card_insert_of_notMem,ta,tK,aK,Nat.add_assoc]
  have cA : C ≠ A := fun e => by rw [e,sizeA] at large; omega
  have incomparable {W : Finset (Fin k)} (kW : K ⊆ W)
      (mW : minimalWinner w q W) (wB : W ≠ B) (wD : W ≠ D) (wA : W ≠ A) :
      (¬ towardComplement B W A) ∧ (¬ towardComplement B A W) := by
    constructor
    · rintro ⟨left,right⟩
      have tW := (mem_inter.mp (left (mem_inter.mpr ⟨tA,tB⟩))).1
      by_cases aW : a ∈ W
      · exact wA (minimal_same_of_subset mW (insert_subset_iff.mpr ⟨tW,insert_subset_iff.mpr ⟨aW,kW⟩⟩)
          mA.1).symm
      · apply wB (minimal_same_of_subset mB ?_ mW.1)
        intro i hi
        by_contra iB
        have iA := (mem_sdiff.mp (right (mem_sdiff.mpr ⟨hi,iB⟩))).1
        rcases mem_insert.mp iA with rfl | h
        · exact iB tB
        rcases mem_insert.mp h with rfl | hK
        · exact aW hi
        · exact iB (kB hK)
    · rintro ⟨left,right⟩
      have aW := (mem_sdiff.mp (right (mem_sdiff.mpr ⟨aA,aB⟩))).1
      by_cases tW : t ∈ W
      · exact wA (minimal_same_of_subset mW (insert_subset_iff.mpr ⟨tW,insert_subset_iff.mpr ⟨aW,kW⟩⟩)
          mA.1).symm
      · apply wD (minimal_same_of_subset mD ?_ mW.1)
        intro i hi
        by_cases iB : i ∈ B
        · have iA := (mem_inter.mp (left (mem_inter.mpr ⟨hi,iB⟩))).1
          rcases mem_insert.mp iA with rfl | h
          · exact (tW hi).elim
          rcases mem_insert.mp h with rfl | hK
          · exact (aB iB).elim
          · exact kD hK
        · exact (mem_union.mp (cover.symm ▸ mem_univ i)).resolve_left iB
  obtain ⟨d,dC,dB⟩ : ∃ d ∈ C, d ∉ B := by
    by_contra! sub
    exact cB (minimal_same_of_subset mB sub mC.1)
  have dD : d ∈ D := (mem_union.mp (cover.symm ▸ mem_univ d)).resolve_left dB
  have dA : d ∉ A := by
    intro h
    have i : d ∈ insert t K := meet ▸ mem_inter.mpr ⟨h,dC⟩
    exact dB (insert_subset_iff.mpr ⟨tB,kB⟩ i)
  let R := (B \ K).erase t
  let S := D.erase d
  let T := S ∪ R
  have tRest : t ∈ B \ K := mem_sdiff.mpr ⟨tB,tK⟩
  have sep : Disjoint S R := disjoint_left.mpr fun i iS iR =>
    (mem_sdiff.mp (mem_of_mem_erase iR)).2
      (core ▸ mem_inter.mpr ⟨(mem_sdiff.mp (mem_of_mem_erase iR)).1,mem_of_mem_erase iS⟩)
  have splitB : weight w R + w t + weight w K = weight w B := by
    rw [sum_erase_add _ _ tRest,sum_sdiff kB]
  have splitD : weight w S + w d = weight w D := sum_erase_add _ _ dD
  by_cases le : weight w R < w d
  · have sub : insert t (insert d K) ⊆ C :=
      insert_subset_iff.mpr ⟨tC,insert_subset_iff.mpr ⟨dC,kC⟩⟩
    have win : winning w q (insert t (insert d K)) := by
      have bWin : q ≤ weight w B := mB.1
      have dt : d ≠ t := fun e => dB (e ▸ tB)
      have dK : d ∉ K := fun h => dB (kB h)
      change q ≤ ∑ i ∈ insert t (insert d K), w i
      rw [sum_insert (by simp [dt.symm,tK]),sum_insert dK]
      change q ≤ w t + (w d + weight w K)
      omega
    have equal := minimal_same_of_subset mC sub win
    rw [← equal] at large
    have u := card_insert_le t (insert d K)
    have v := card_insert_le d K
    omega
  · have win : winning w q T := by
      have dWin : q ≤ weight w D := mD.1
      change q ≤ ∑ i ∈ S ∪ R, w i
      rw [sum_union sep]
      change q ≤ weight w S + weight w R
      omega
    obtain ⟨W,sub,mW⟩ := minimal_inside win
    have nott : t ∉ T := by
      rintro ht
      exact (mem_union.mp ht).elim (fun h => tD (mem_of_mem_erase h))
        (fun h => (mem_erase.mp h).1 rfl)
    have notd : d ∉ T := by
      rintro hd
      exact (mem_union.mp hd).elim (fun h => (mem_erase.mp h).1 rfl)
        (fun h => dB (mem_sdiff.mp (mem_of_mem_erase h)).1)
    have kW : K ⊆ W := by
      apply replacement_minimum_contains_core lower mA mW sub (x := d)
      · exact fun h => (mem_union.mp h).elim notd dA
      · intro z zK
        have inside : T.erase z ∩ A ⊆ insert a (K.erase z) := by
          intro i h
          obtain ⟨iT,iA⟩ := mem_inter.mp h
          rcases mem_insert.mp iA with rfl | rest
          · exact (nott (mem_of_mem_erase iT)).elim
          rcases mem_insert.mp rest with rfl | iK
          · exact mem_insert_self _ _
          · exact mem_insert_of_mem (mem_erase.mpr ⟨(mem_erase.mp iT).1,iK⟩)
        have c := card_le_card inside
        change (T.erase z ∩ A).card ≤ K.card
        have v := card_insert_le a (K.erase z)
        rw [card_erase_of_mem zK] at v
        have nonempty := card_pos.mpr (show K.Nonempty from ⟨z,zK⟩)
        omega
    have wB : W ≠ B := fun e => nott (sub (e.symm ▸ tB))
    have wD : W ≠ D := fun e => notd (sub (e.symm ▸ dD))
    have wA : W ≠ A := fun e => nott (sub (e.symm ▸ tA))
    have noWA := incomparable kW mW wB wD wA
    have noCA := incomparable kC mC cB cD cA
    have noWC : ¬ towardComplement B W C := fun h =>
      nott (sub (mem_inter.mp (h.1 (mem_inter.mpr ⟨tC,tB⟩))).1)
    have noCW : ¬ towardComplement B C W := fun h =>
      notd (sub (mem_sdiff.mp (h.2 (mem_sdiff.mpr ⟨dC,dB⟩))).1)
    apply covering_anchors_avoid_three_incomparable rows complete bound mB mD cover bD ![A,C,W]
    · intro i
      fin_cases i <;> first | exact mA | exact mC | exact mW
    · rw [core]
      intro i
      fin_cases i <;> first | exact kC | exact kW | exact fun _ hi => mem_insert_of_mem (mem_insert_of_mem hi)
    · intro i j ne
      fin_cases i <;> fin_cases j <;>
        first | exact (ne rfl).elim | exact noCA.1 | exact noCA.2 |
          exact noWA.1 | exact noWA.2 | exact noWC | exact noCW

private theorem four_six_rows_blocked_at_two_axis_core {k n r : ℕ} {w : Fin k → ℕ} {q : ℕ}
    (rows : Fin (n + 1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    {A B C D K : Finset (Fin k)} {t : Fin k}
    (core : B ∩ D = K) (cover : B ∪ D = univ) (coreSize : K.card = 2)
    (tK : t ∉ K) (meet : A ∩ C = insert t K) (aSize : A.card = 4) (cSize : C.card = 6)
    (bOdd : B.card % 2 = 1) (dOdd : D.card % 2 = 1)
    (mA : minimalWinner w q A) (mB : minimalWinner w q B)
    (mC : minimalWinner w q C) (mD : minimalWinner w q D)
    (lower : ∀ U V, minimalWinner w q U → minimalWinner w q V →
      k + r * K.card ≤ carrierCost r U V) : False := by
  classical
  have shared : insert t K ⊆ A := meet ▸ inter_subset_left
  have sharedSize : (insert t K).card = 3 := by rw [card_insert_of_notMem tK,coreSize]
  have one : (A \ insert t K).card = 1 := by
    have h := card_sdiff_add_card_eq_card shared
    omega
  obtain ⟨a,ha⟩ := card_eq_one.mp one
  have aOutside : a ∉ insert t K := (mem_sdiff.mp (ha.symm ▸ mem_singleton_self a)).2
  have ae : A = insert t (insert a K) := by
    have h := sdiff_union_of_subset shared
    rw [ha,singleton_union,insert_comm] at h
    exact h.symm
  have side {B D : Finset (Fin k)} (core : B ∩ D = K) (cover : B ∪ D = univ)
      (tB : t ∈ B) (bOdd : B.card % 2 = 1)
      (mB : minimalWinner w q B) (mD : minimalWinner w q D) : False := by
    have tD : t ∉ D := fun h => tK (core ▸ mem_inter.mpr ⟨tB,h⟩)
    have kB : K ⊆ B := core ▸ inter_subset_left
    have aB : a ∉ B := by
      intro h
      have sub : A ⊆ B := by
        rw [ae]
        exact insert_subset_iff.mpr ⟨tB,insert_subset_iff.mpr ⟨h,kB⟩⟩
      rw [← minimal_same_of_subset mB sub mA.1,aSize] at bOdd
      omega
    have cB : C ≠ B := by
      intro e
      rw [← e,cSize] at bOdd
      omega
    exact core_small_companion rows complete bound core cover tB tD aB mB mD
      (ae ▸ mA) mC (ae ▸ meet) (by omega) cB lower
  by_cases tB : t ∈ B
  · exact side core cover tB bOdd mB mD
  · have tD := (mem_union.mp (cover.symm ▸ mem_univ t)).resolve_left tB
    exact side (by rwa [inter_comm]) (by rwa [union_comm]) tD dOdd mD mB

private theorem no_small_winner_at_core_width {k r coreSize : ℕ}
    {w : Fin k → ℕ} {q : ℕ} (width : k = r + coreSize + 5) (radius : 1 ≤ r)
    (minimum : ∀ S T, minimalWinner w q S → minimalWinner w q T →
      k + r * coreSize ≤ carrierCost r S T)
    {A S : Finset (Fin k)} (aMin : minimalWinner w q A)
    (sizeA : A.card = coreSize + 3) (sizeS : S.card ≤ coreSize + 2) :
    ¬ winning w q S := by
  intro win
  obtain ⟨V, subset, vMin⟩ := minimal_inside win
  have sizeV := (card_le_card subset).trans sizeS
  have meet : (V ∩ A).card ≤ coreSize + 1 := by
    by_contra! large
    have eq : V ∩ A = V := eq_of_subset_of_card_le inter_subset_left (by omega)
    have sub : V ⊆ A := eq ▸ inter_subset_right
    have ne : V ≠ A := by
      intro same
      rw [same,sizeA] at sizeV
      omega
    exact aMin.2 V (Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩) vMin.1
  have cardinal := card_union_add_card_inter V A
  have fee := Nat.mul_le_mul_left (r - 1) meet
  rw [Nat.mul_add, Nat.mul_one] at fee
  have balance : r * (V ∩ A).card = (r - 1) * (V ∩ A).card + (V ∩ A).card := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
  have split : r * coreSize = (r - 1) * coreSize + coreSize := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
  have lower := minimum V A vMin aMin
  unfold carrierCost at lower
  rw [balance, split] at lower
  omega

private theorem equal_side_exchange_excluded {k n r : ℕ} {w : Fin k → ℕ} {q : ℕ}
    (rows : Fin (n + 1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    {B D K L : Finset (Fin k)} {a b c d : Fin k}
    (core : B ∩ D = K) (cover : B ∪ D = univ) (bD : B ≠ D)
    (width : k = r + K.card + 5) (radius : 1 ≤ r)
    (minimum : ∀ U V, minimalWinner w q U → minimalWinner w q V →
      k + r * K.card ≤ carrierCost r U V)
    (mB : minimalWinner w q B) (mD : minimalWinner w q D)
    (kL : K ⊆ L) (sizeL : L.card = K.card + 1)
    (aL : a ∉ L) (bL : b ∉ L) (cL : c ∉ L) (dL : d ∉ L)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (same : b ∈ B ↔ d ∈ B) (sameOther : a ∈ B ↔ c ∈ B)
    (mA : minimalWinner w q (insert a (insert b L)))
    (mC : minimalWinner w q (insert c (insert d L))) : False := by
  classical
  have size_for {x y : Fin k} (xL : x ∉ L) (yL : y ∉ L) (xy : x ≠ y) :
      (insert x (insert y L)).card = K.card + 3 := by
    rw [card_insert_of_notMem (by simp [xL,xy]),card_insert_of_notMem yL,sizeL]
  have noSmall {T : Finset (Fin k)} (small : T.card ≤ K.card + 2) : ¬ winning w q T :=
    no_small_winner_at_core_width width radius minimum mA (size_for aL bL ab) small
  have weights {x y : Fin k} (xL : x ∉ L) (yL : y ∉ L) (xy : x ≠ y) :
      weight w (insert x (insert y L)) = w x + w y + weight w L := by
    unfold weight
    rw [sum_insert (by simp [xL,xy]),sum_insert yL]
    omega
  have against {S T : Finset (Fin k)} (size : S.card = T.card)
      (inside : (S ∩ B).card = (T ∩ B).card) (different : S ≠ T) :
      ¬ towardComplement B S T := by
    intro compare
    have s := card_sdiff_add_card_inter S B
    have t := card_sdiff_add_card_inter T B
    have outside : (S \ B).card = (T \ B).card := by omega
    have i : T ∩ B = S ∩ B := eq_of_subset_of_card_le compare.1 inside.le
    have o : S \ B = T \ B := eq_of_subset_of_card_le compare.2 outside.ge
    apply different
    ext j
    by_cases jB : j ∈ B
    · simpa [jB] using (Finset.ext_iff.mp i j).symm
    · simpa [jB] using (Finset.ext_iff.mp o j)
  have sides {x y : Fin k} (xL : x ∉ L) (yL : y ∉ L) (xy : x ≠ y) :
      ((insert x (insert y L)) ∩ B).card =
        (L ∩ B).card + (if x ∈ B then 1 else 0) + (if y ∈ B then 1 else 0) := by
    have xY : x ∉ insert y L := by simp [xL,xy]
    by_cases xB : x ∈ B <;> by_cases yB : y ∈ B
    · have xI : x ∉ insert y L ∩ B := fun h => xY (mem_inter.mp h).1
      have yI : y ∉ L ∩ B := fun h => yL (mem_inter.mp h).1
      rw [insert_inter_of_mem xB,card_insert_of_notMem xI,
        insert_inter_of_mem yB,card_insert_of_notMem yI]
      simp [xB,yB]
    · have xI : x ∉ insert y L ∩ B := fun h => xY (mem_inter.mp h).1
      rw [insert_inter_of_mem xB,card_insert_of_notMem xI,insert_inter_of_notMem yB]
      simp [xB,yB]
    · have yI : y ∉ L ∩ B := fun h => yL (mem_inter.mp h).1
      rw [insert_inter_of_notMem xB, insert_inter_of_mem yB,card_insert_of_notMem yI]
      simp [xB,yB]
    · simp [insert_inter_of_notMem xB,insert_inter_of_notMem yB,xB,yB]
  let A := insert a (insert b L)
  let C := insert c (insert d L)
  have sizeA := size_for aL bL ab
  have sizeC := size_for cL dL cd
  have splitAC : (A ∩ B).card = (C ∩ B).card := by
    dsimp [A,C]
    simp only [sides aL bL ab,sides cL dL cd,same,sameOther]
  have aNeC : A ≠ C := by
    intro e
    have h : a ∈ C := e ▸ mem_insert_self a _
    simpa [C,ac,ad,aL] using h
  have close (W : Finset (Fin k)) (kw : K ⊆ W) (sizeW : W.card = K.card + 3)
      (win : winning w q W) (sw : (A ∩ B).card = (W ∩ B).card)
      (aNeW : A ≠ W) (cNeW : C ≠ W) : False := by
    have mW : minimalWinner w q W :=
      ⟨win, fun T proper => noSmall (by have s := card_lt_card proper; omega)⟩
    have nAC := against (sizeA.trans sizeC.symm) splitAC aNeC
    have nCA := against (sizeC.trans sizeA.symm) splitAC.symm aNeC.symm
    have nAW := against (sizeA.trans sizeW.symm) sw aNeW
    have nWA := against (sizeW.trans sizeA.symm) sw.symm aNeW.symm
    have nCW := against (sizeC.trans sizeW.symm) (splitAC.symm.trans sw) cNeW
    have nWC := against (sizeW.trans sizeC.symm) (sw.symm.trans splitAC) cNeW.symm
    apply covering_anchors_avoid_three_incomparable rows complete bound mB mD cover bD ![A,C,W]
    · intro i
      fin_cases i <;> first | exact mA | exact mC | exact mW
    · rw [core]
      intro i
      fin_cases i <;> first | exact kw | exact fun _ hi => mem_insert_of_mem (mem_insert_of_mem (kL hi))
    · intro i j ne
      fin_cases i <;> fin_cases j <;>
        first | exact (ne rfl).elim | exact nAC | exact nCA | exact nAW |
          exact nWA | exact nCW | exact nWC
  have winA : q ≤ weight w A := mA.1
  have winC : q ≤ weight w C := mC.1
  dsimp only [A] at winA
  dsimp only [C] at winC
  rw [weights aL bL ab] at winA
  rw [weights cL dL cd] at winC
  by_cases cross : q ≤ w a + w d + weight w L
  · apply close (insert a (insert d L)) (fun _ hi => mem_insert_of_mem (mem_insert_of_mem (kL hi)))
      (size_for aL dL ad)
    · change q ≤ weight w (insert a (insert d L))
      rwa [weights aL dL ad]
    · dsimp [A]
      simp only [sides aL bL ab,sides aL dL ad,same]
    · intro e
      have h : b ∈ insert a (insert d L) := e ▸ mem_insert_of_mem (mem_insert_self b L)
      simpa [ab.symm,bd,bL] using h
    · intro e
      have h : c ∈ insert a (insert d L) := e ▸ mem_insert_self c _
      simpa [ac.symm,cd,cL] using h
  · apply close (insert c (insert b L)) (fun _ hi => mem_insert_of_mem (mem_insert_of_mem (kL hi)))
      (size_for cL bL bc.symm)
    · change q ≤ weight w (insert c (insert b L))
      rw [weights cL bL bc.symm]
      omega
    · dsimp [A]
      simp only [sides aL bL ab,sides cL bL bc.symm,sameOther]
    · intro e
      have h : a ∈ insert c (insert b L) := e ▸ mem_insert_self a _
      simpa [ac,ab,aL] using h
    · intro e
      have h : d ∈ insert c (insert b L) := e ▸ mem_insert_of_mem (mem_insert_self d L)
      simpa [cd.symm,bd.symm,dL] using h

private theorem mixed_side_exchange_excluded {k n r : ℕ} {w : Fin k → ℕ} {q : ℕ}
    (rows : Fin (n + 1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    {B D K : Finset (Fin k)} {t x a b c d : Fin k}
    (core : B ∩ D = K) (cover : B ∪ D = univ)
    (width : k = r + K.card + 5) (radius : 1 ≤ r)
    (minimum : ∀ U V, minimalWinner w q U → minimalWinner w q V →
      k + r * K.card ≤ carrierCost r U V)
    (mB : minimalWinner w q B) (mD : minimalWinner w q D)
    (tB : t ∈ B) (xB : x ∈ B) (tK : t ∉ K) (xK : x ∉ K)
    (dD : d ∈ D) (aB : a ∉ B) (bB : b ∉ B) (cB : c ∉ B) (dB : d ∉ B)
    (tx : t ≠ x) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (mA : minimalWinner w q (insert a (insert b (insert t K))))
    (mC : minimalWinner w q (insert c (insert x (insert t K)))) : False := by
  classical
  have kB : K ⊆ B := core ▸ inter_subset_left
  have tD : t ∉ D := fun h => tK (core ▸ mem_inter.mpr ⟨tB,h⟩)
  have xD : x ∉ D := fun h => xK (core ▸ mem_inter.mpr ⟨xB,h⟩)
  have bD : B ≠ D := fun e => tD (e ▸ tB)
  have aK : a ∉ K := fun h => aB (kB h)
  have bK : b ∉ K := fun h => bB (kB h)
  have cK : c ∉ K := fun h => cB (kB h)
  have dK : d ∉ K := fun h => dB (kB h)
  have at' : a ≠ t := fun e => aB (e.symm ▸ tB)
  have bt' : b ≠ t := fun e => bB (e.symm ▸ tB)
  have ct' : c ≠ t := fun e => cB (e.symm ▸ tB)
  have dt' : d ≠ t := fun e => dB (e.symm ▸ tB)
  have ax : a ≠ x := fun e => aB (e.symm ▸ xB)
  have cx : c ≠ x := fun e => cB (e.symm ▸ xB)
  have dx : d ≠ x := fun e => dB (e.symm ▸ xB)
  let A := insert a (insert b (insert t K))
  let C := insert c (insert x (insert t K))
  have sizeA : A.card = K.card + 3 := by
    dsimp only [A]
    rw [card_insert_of_notMem (by simp [ab,at',aK]),card_insert_of_notMem (by simp [bt',bK]),
      card_insert_of_notMem tK]
  have noSmall {T : Finset (Fin k)} (small : T.card ≤ K.card + 2) : ¬ winning w q T :=
    no_small_winner_at_core_width width radius minimum mA sizeA small
  have nAC : ¬ towardComplement B A C :=
    against_outside (i := a) aB (by simp [A]) (by simp [C,ac,ax,at',aK])
  have nCA : ¬ towardComplement B C A :=
    against_outside (i := c) cB (by simp [C]) (by simp [A,ac.symm,bc.symm,ct',cK])
  have three (W : Finset (Fin k)) (mW : minimalWinner w q W) (kW : K ⊆ W)
      (aw : ¬ towardComplement B A W) (wa : ¬ towardComplement B W A)
      (cw : ¬ towardComplement B C W) (wc : ¬ towardComplement B W C) : False := by
    apply covering_anchors_avoid_three_incomparable rows complete bound mB mD cover bD ![A,C,W]
    · intro i
      fin_cases i <;> first | exact mA | exact mC | exact mW
    · rw [core]
      intro i
      fin_cases i <;> first | exact kW |
        exact fun _ hi => mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hi))
    · intro i j ne
      fin_cases i <;> fin_cases j <;>
        first | exact (ne rfl).elim | exact nAC | exact nCA | exact aw | exact wa | exact cw | exact wc
  by_cases cross : q ≤ w d + w x + w t + weight w K
  · let W := insert d (insert x (insert t K))
    have xt : x ∉ insert t K := by simp [tx.symm,xK]
    have dt : d ∉ insert x (insert t K) := by simp [dx,dt',dK]
    have sizeW : W.card = K.card + 3 := by
      dsimp only [W]
      rw [card_insert_of_notMem dt,card_insert_of_notMem xt,card_insert_of_notMem tK]
    have win : winning w q W := by
      change q ≤ ∑ i ∈ insert d (insert x (insert t K)), w i
      rw [sum_insert dt,sum_insert xt,sum_insert tK]
      change q ≤ w d + (w x + (w t + weight w K))
      omega
    have mW : minimalWinner w q W :=
      ⟨win, fun T proper => noSmall (by have h := card_lt_card proper; omega)⟩
    exact three W mW (fun _ hi => mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hi)))
      (against_outside (i := a) aB (by simp [A]) (by simp [W,da.symm,ax,at',aK]))
      (against_outside (i := d) dB (by simp [W]) (by simp [A,da,db,dt',dK]))
      (against_outside (i := c) cB (by simp [C]) (by simp [W,dc.symm,cx,ct',cK]))
      (against_outside (i := d) dB (by simp [W]) (by simp [C,dc,dx,dt',dK]))
  · let R := ((B \ K).erase t).erase x
    let S := D.erase d
    let T := S ∪ R
    have xr : x ∈ (B \ K).erase t := by simp [mem_erase,tx.symm,xB,xK]
    have tr : t ∈ B \ K := by simp [tB,tK]
    have sep : Disjoint S R := by
      apply disjoint_left.mpr
      intro i iS iR
      have iBk := mem_sdiff.mp (mem_of_mem_erase (mem_of_mem_erase iR))
      exact iBk.2 (core ▸ mem_inter.mpr ⟨iBk.1,mem_of_mem_erase iS⟩)
    have splitB : weight w R + w x + w t + weight w K = weight w B := by
      unfold R weight
      rw [sum_erase_add _ _ xr,sum_erase_add _ _ tr,sum_sdiff kB]
    have splitD : weight w S + w d = weight w D := sum_erase_add _ _ dD
    have win : winning w q T := by
      have bWin : q ≤ weight w B := mB.1
      have dWin : q ≤ weight w D := mD.1
      change q ≤ ∑ i ∈ S ∪ R, w i
      rw [sum_union sep]
      change q ≤ weight w S + weight w R
      omega
    obtain ⟨W,sub,mW⟩ := minimal_inside win
    have noT : t ∉ T := by simp [T,R,S,tD]
    have noX : x ∉ T := by simp [T,R,S,xD]
    have noD : d ∉ T := by simp [T,R,S,dB]
    have dC : d ∉ C := by simp [C,dc,dx,dt',dK]
    have kW : K ⊆ W := by
      apply replacement_minimum_contains_core minimum mC mW sub (x := d)
      · exact fun h => (mem_union.mp h).elim noD dC
      · intro z zK
        change (T.erase z ∩ C).card ≤ K.card
        have inside : T.erase z ∩ C ⊆ insert c (K.erase z) := by
          intro i h
          obtain ⟨iT,iC⟩ := mem_inter.mp h
          rcases mem_insert.mp iC with rfl | rest
          · exact mem_insert_self _ _
          rcases mem_insert.mp rest with rfl | rest
          · exact (noX (mem_of_mem_erase iT)).elim
          rcases mem_insert.mp rest with rfl | iK
          · exact (noT (mem_of_mem_erase iT)).elim
          · exact mem_insert_of_mem (mem_erase.mpr ⟨(mem_erase.mp iT).1,iK⟩)
        have u := card_le_card inside
        have v := card_insert_le c (K.erase z)
        rw [card_erase_of_mem zK] at v
        have positive := card_pos.mpr (show K.Nonempty from ⟨z,zK⟩)
        omega
    obtain ⟨u,uW,uR⟩ : ∃ u ∈ W, u ∈ R := by
      by_contra! none
      have inS : W ⊆ S := fun j hj => (mem_union.mp (sub hj)).resolve_right (none j hj)
      exact mD.2 W (inS.trans_ssubset (erase_ssubset dD)) mW.1
    have all : u ≠ x ∧ u ≠ t ∧ u ∈ B ∧ u ∉ K := by
      simpa [R,mem_erase,mem_sdiff,and_assoc] using uR
    obtain ⟨ux,ut,uB,uK⟩ := all
    have ua : u ≠ a := fun e => aB (e ▸ uB)
    have ub : u ≠ b := fun e => bB (e ▸ uB)
    have uc : u ≠ c := fun e => cB (e ▸ uB)
    exact three W mW kW
      (against_inside (i := u) uB uW (by simp [A,ua,ub,ut,uK]))
      (against_inside (i := t) tB (by simp [A]) (fun h => noT (sub h)))
      (against_inside (i := u) uB uW (by simp [C,uc,ux,ut,uK]))
      (against_inside (i := t) tB (by simp [C]) (fun h => noT (sub h)))

private theorem five_five_rows_blocked_at_two_axis_core {k n r : ℕ} {w : Fin k → ℕ} {q : ℕ}
    (rows : Fin (n + 1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    {A B C D K : Finset (Fin k)} {t : Fin k}
    (core : B ∩ D = K) (cover : B ∪ D = univ) (coreSize : K.card = 2)
    (width : k = r + 7) (radius : 1 ≤ r)
    (tK : t ∉ K) (meet : A ∩ C = insert t K) (aSize : A.card = 5) (cSize : C.card = 5)
    (bEven : B.card % 2 = 0) (dEven : D.card % 2 = 0)
    (mA : minimalWinner w q A) (mB : minimalWinner w q B)
    (mC : minimalWinner w q C) (mD : minimalWinner w q D)
    (lower : ∀ U V, minimalWinner w q U → minimalWinner w q V →
      k + r * K.card ≤ carrierCost r U V) : False := by
  classical
  let L := insert t K
  have sizeL : L.card = K.card + 1 := card_insert_of_notMem tK
  have lA : L ⊆ A := by dsimp [L]; rw [← meet]; exact inter_subset_left
  have lC : L ⊆ C := by dsimp [L]; rw [← meet]; exact inter_subset_right
  have kL : K ⊆ L := subset_insert _ _
  have width' : k = r + K.card + 5 := by omega
  have noSmall {T : Finset (Fin k)} (small : T.card ≤ 4) : ¬ winning w q T :=
    no_small_winner_at_core_width width' radius lower mA (by omega) (by omega)
  have side {B D : Finset (Fin k)} (core : B ∩ D = K) (cover : B ∪ D = univ) (tB : t ∈ B)
      (bEven : B.card % 2 = 0) (dEven : D.card % 2 = 0)
      (mB : minimalWinner w q B) (mD : minimalWinner w q D) : False := by
    have kB : K ⊆ B := core ▸ inter_subset_left
    have kD : K ⊆ D := core ▸ inter_subset_right
    have lB : L ⊆ B := insert_subset_iff.mpr ⟨tB,kB⟩
    have tD : t ∉ D := fun h => tK (core ▸ mem_inter.mpr ⟨tB,h⟩)
    have different : B ≠ D := fun e => tD (e ▸ tB)
    have largeD : 5 < D.card := by
      by_contra! small
      exact noSmall (by omega) mD.1
    have decompose {S : Finset (Fin k)} (lS : L ⊆ S) (sSize : S.card = 5)
        (mS : minimalWinner w q S) :
        ∃ a b, a ≠ b ∧ a ∉ L ∧ b ∉ L ∧ b ∉ B ∧ S = insert a (insert b L) := by
      have two : (S \ L).card = 2 := by
        have h := card_sdiff_add_card_eq_card lS
        omega
      obtain ⟨a,b,ab,gap⟩ := card_eq_two.mp two
      have ar : a ∈ S \ L := by rw [gap]; simp
      have br : b ∈ S \ L := by rw [gap]; simp
      have aL := (mem_sdiff.mp ar).2
      have bL := (mem_sdiff.mp br).2
      have eq : S = insert a (insert b L) := by
        have h := sdiff_union_of_subset lS
        rw [gap, insert_union, singleton_union] at h
        exact h.symm
      by_cases bB : b ∈ B
      · have aB : a ∉ B := by
          intro h
          have sub : S ⊆ B := by
            rw [eq]
            exact insert_subset_iff.mpr ⟨h,insert_subset_iff.mpr ⟨bB,lB⟩⟩
          have e := minimal_same_of_subset mB sub mS.1
          rw [← e,sSize] at bEven
          omega
        exact ⟨b,a,ab.symm,bL,aL,aB,eq.trans (insert_comm a b L)⟩
      · exact ⟨a,b,ab,aL,bL,bB,eq⟩
    obtain ⟨a,b,ab,aL',bL',bB,aEq⟩ := decompose lA aSize mA
    obtain ⟨c,d,cd,cL',dL',dB,cEq⟩ := decompose lC cSize mC
    have apart {i j : Fin k} (iA : i ∈ A) (jC : j ∈ C) (iL : i ∉ L) :
        i ≠ j := fun e => iL (show i ∈ insert t K from meet ▸ mem_inter.mpr ⟨iA,e.symm ▸ jC⟩)
    have aA : a ∈ A := aEq.symm ▸ mem_insert_self _ _
    have bA : b ∈ A := aEq.symm ▸ mem_insert_of_mem (mem_insert_self _ _)
    have cC : c ∈ C := cEq.symm ▸ mem_insert_self _ _
    have dC : d ∈ C := cEq.symm ▸ mem_insert_of_mem (mem_insert_self _ _)
    have ac := apart aA cC aL'
    have ad := apart aA dC aL'
    have bc := apart bA cC bL'
    have bd := apart bA dC bL'
    have ma := aEq ▸ mA
    have mc := cEq ▸ mC
    by_cases sameSides : a ∈ B ↔ c ∈ B
    · exact equal_side_exchange_excluded rows complete bound core cover different width' radius lower
        mB mD kL sizeL aL' bL' cL' dL' ab ac ad bc bd cd
        ⟨fun h => (bB h).elim, fun h => (dB h).elim⟩ sameSides ma mc
    have mixed {a b x c : Fin k}
        (aB : a ∉ B) (bB : b ∉ B) (cB : c ∉ B) (xB : x ∈ B)
        (xL : x ∉ L) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
        (ma : minimalWinner w q (insert a (insert b L)))
        (mc : minimalWinner w q (insert c (insert x L))) : False := by
      obtain ⟨d,dD,dout⟩ : ∃ d ∈ D, d ∉ insert a (insert b (insert c K)) := by
        by_contra! h
        have le := card_le_card h
        have aBound := card_insert_le a (insert b (insert c K))
        have bBound := card_insert_le b (insert c K)
        have cBound := card_insert_le c K
        omega
      have dB : d ∉ B := fun h => dout
        (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (core ▸ mem_inter.mpr ⟨h,dD⟩))))
      have xK : x ∉ K := fun h => xL (kL h)
      have tx : t ≠ x := fun e => xL (e ▸ mem_insert_self t K)
      exact mixed_side_exchange_excluded rows complete bound core cover width' radius lower mB mD
        tB xB tK xK dD aB bB cB dB tx ab ac bc
        (fun e => dout (e.symm ▸ mem_insert_self a _))
        (fun e => dout (e.symm ▸ mem_insert_of_mem (mem_insert_self b _)))
        (fun e => dout (e.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_self c _))))
        ma ((insert_comm x c L) ▸ mc)
    by_cases aB : a ∈ B
    · have cB : c ∉ B := fun h => sameSides ⟨fun _ => h,fun _ => aB⟩
      exact mixed cB dB bB aB aL' cd bc.symm bd.symm mc ((insert_comm a b L) ▸ ma)
    · have cB : c ∈ B := by by_contra h; exact sameSides ⟨fun u => (aB u).elim,fun u => (h u).elim⟩
      exact mixed aB bB dB cB cL' ab ad bd ma ((insert_comm c d L) ▸ mc)
  by_cases tB : t ∈ B
  · exact side core cover tB bEven dEven mB mD
  · have tD := (mem_union.mp (cover.symm ▸ mem_univ t)).resolve_left tB
    exact side (by rwa [inter_comm]) (by rwa [union_comm]) tD dEven bEven mD mB

private theorem two_common_axes_obstruction {k n r : ℕ} {w : Fin k → ℕ} {q : ℕ}
    (rows : Fin (n + 1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    {A B C D K : Finset (Fin k)} {t : Fin k}
    (core : B ∩ D = K) (cover : B ∪ D = univ) (coreSize : K.card = 2)
    (width : k = r + 7) (radius : 1 ≤ r) (tK : t ∉ K)
    (meet : A ∩ C = insert t K) (sizeSum : A.card + C.card = 10)
    (acPar : A.card % 2 = C.card % 2)
    (bOpp : B.card % 2 ≠ A.card % 2) (dOpp : D.card % 2 ≠ A.card % 2)
    (mA : minimalWinner w q A) (mB : minimalWinner w q B)
    (mC : minimalWinner w q C) (mD : minimalWinner w q D)
    (lower : ∀ U V, minimalWinner w q U → minimalWinner w q V →
      k + r * K.card ≤ carrierCost r U V) : False := by
  classical
  have iSize : (A ∩ C).card = 3 := by rw [meet,card_insert_of_notMem tK,coreSize]
  have strict {S T : Finset (Fin k)} (mS : minimalWinner w q S) (mT : minimalWinner w q T)
      (ne : S ≠ T) : S ∩ T ⊂ S :=
    Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left,fun h =>
      ne (minimal_same_of_subset mT (h ▸ inter_subset_right) mS.1)⟩
  have ne : A ≠ C := fun h => by
    rw [h, inter_self] at iSize
    rw [h] at sizeSum
    omega
  have aLarge := card_lt_card (strict mA mC ne)
  have cLarge := card_lt_card (strict mC mA ne.symm)
  rw [inter_comm C A] at cLarge
  by_cases aFour : A.card = 4
  · exact four_six_rows_blocked_at_two_axis_core rows complete bound core cover coreSize tK meet
      aFour (by omega) (by omega) (by omega) mA mB mC mD lower
  by_cases cFour : C.card = 4
  · exact four_six_rows_blocked_at_two_axis_core rows complete bound core cover coreSize tK
      (by rwa [inter_comm]) cFour (by omega) (by omega) (by omega) mC mB mA mD lower
  exact five_five_rows_blocked_at_two_axis_core rows complete bound core cover coreSize width radius
    tK meet (by omega) (by omega) (by omega) (by omega) mA mB mC mD lower

private theorem two_shared_axes_on_one_anchor {k n : ℕ} {w : Fin k → ℕ} {q : ℕ}
    (rows : Fin (n+1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    (noSmall : ∀ S : Finset (Fin k), S.card ≤ 2 → ¬ winning w q S)
    {B : Finset (Fin k)} {u v a c : Fin k}
    (uB : u ∈ B) (vB : v ∈ B) (aB : a ∉ B) (cB : c ∉ B)
    (uv : u ≠ v) (ac : a ≠ c)
    (minB : minimalWinner w q B) (minD : minimalWinner w q Bᶜ)
    (minA : minimalWinner w q ({u,v,a} : Finset (Fin k)))
    (minC : minimalWinner w q ({u,v,c} : Finset (Fin k))) : False := by
  classical
  have ua : u ≠ a := fun he => aB (he ▸ uB)
  have va : v ≠ a := fun he => aB (he ▸ vB)
  have uc : u ≠ c := fun he => cB (he ▸ uB)
  have vc : v ≠ c := fun he => cB (he ▸ vB)
  have bNe : B ≠ Bᶜ := fun h => (mem_compl.mp (h ▸ uB)) uB
  let A : Finset (Fin k) := {u,v,a}
  let C : Finset (Fin k) := {u,v,c}
  have ins {S T : Finset (Fin k)} {i : Fin k} (bi : i ∈ B) (ti : i ∈ T) (si : i ∉ S) :
      ¬ towardComplement B S T :=
    fun h => si (mem_inter.mp (h.1 (mem_inter.mpr ⟨ti,bi⟩))).1
  have out {S T : Finset (Fin k)} {i : Fin k} (bi : i ∉ B) (si : i ∈ S) (ti : i ∉ T) :
      ¬ towardComplement B S T :=
    fun h => ti (mem_sdiff.mp (h.2 (mem_sdiff.mpr ⟨si,bi⟩))).1
  have nAC : ¬ towardComplement B A C := out aB (by simp [A]) (by simp [C,ua.symm,va.symm,ac])
  have nCA : ¬ towardComplement B C A := out cB (by simp [C]) (by simp [A,uc.symm,vc.symm,ac.symm])
  have three (W : Finset (Fin k)) (minW : minimalWinner w q W)
      (aw : ¬ towardComplement B A W) (wa : ¬ towardComplement B W A)
      (cw : ¬ towardComplement B C W) (wc : ¬ towardComplement B W C) : False := by
    apply covering_anchors_avoid_three_incomparable rows complete bound minB minD
      (union_compl B) bNe ![A,C,W]
    · intro j
      fin_cases j <;> first | exact minA | exact minC | exact minW
    · simp
    · intro i j ne
      fin_cases i <;> fin_cases j <;> first
      | exact (ne rfl).elim | exact nAC | exact nCA | exact aw | exact wa | exact cw | exact wc
  obtain ⟨d,dD,dOther⟩ : ∃ d ∈ Bᶜ, d ∉ ({a,c} : Finset (Fin k)) := by
    by_contra! sub
    apply noSmall Bᶜ ?_ minD.1
    exact (card_le_card sub).trans (card_insert_le a {c} |>.trans (by simp))
  have dB := mem_compl.mp dD
  have ud : u ≠ d := fun h => dB (h ▸ uB)
  have vd : v ≠ d := fun h => dB (h ▸ vB)
  have da : d ≠ a := fun h => dOther (by simp [h])
  have dc : d ≠ c := fun h => dOther (by simp [h])
  by_cases cross : q ≤ w u + w v + w d
  · have win := winner_of_triple_weight noSmall uv ud vd cross
    exact three {u,v,d} win
      (out aB (by simp [A]) (by simp [ua.symm,va.symm,da.symm]))
      (out dB (by simp) (by simp [A,ud.symm,vd.symm,da]))
      (out cB (by simp [C]) (by simp [uc.symm,vc.symm,dc.symm]))
      (out dB (by simp) (by simp [C,ud.symm,vd.symm,dc]))
  · let R := (B.erase u).erase v
    let S := Bᶜ.erase d
    have apart : Disjoint S R := disjoint_left.mpr fun j jS jR =>
      (mem_compl.mp (mem_of_mem_erase jS)) (mem_of_mem_erase (mem_of_mem_erase jR))
    have splitB :
        (∑ i ∈ R, w i) + w v + w u = ∑ i ∈ B, w i := by
      rw [sum_erase_add _ w (mem_erase.mpr ⟨uv.symm,vB⟩),sum_erase_add _ w uB]
    have splitD :
        (∑ i ∈ S, w i) + w d = ∑ i ∈ Bᶜ, w i := sum_erase_add _ w dD
    have winB : q ≤ ∑ i ∈ B, w i := minB.1
    have winD : q ≤ ∑ i ∈ Bᶜ, w i := minD.1
    have win : winning w q (S ∪ R) := by
      change q ≤ ∑ i ∈ S ∪ R, w i
      rw [sum_union apart]
      omega
    obtain ⟨W,sub,minW⟩ := minimal_inside win
    have uW : u ∉ W := by
      intro hu
      rcases mem_union.mp (sub hu) with hS | hR
      · exact (mem_compl.mp (mem_of_mem_erase hS)) uB
      · exact (mem_erase.mp (mem_of_mem_erase hR)).1 rfl
    obtain ⟨x,xW,xR⟩ : ∃ x ∈ W, x ∈ R := by
      by_contra! none
      have inS : W ⊆ S := fun j hj => (mem_union.mp (sub hj)).resolve_right (none j hj)
      exact minD.2 W (inS.trans_ssubset (erase_ssubset dD)) minW.1
    have xB := mem_of_mem_erase (mem_of_mem_erase xR)
    have xu := (mem_erase.mp (mem_of_mem_erase xR)).1
    have xv := (mem_erase.mp xR).1
    have xa : x ≠ a := fun h => aB (h ▸ xB)
    have xc : x ≠ c := fun h => cB (h ▸ xB)
    exact three W minW
      (ins xB xW (by simp [A,xu,xv,xa])) (ins uB (by simp [A]) uW)
      (ins xB xW (by simp [C,xu,xv,xc])) (ins uB (by simp [C]) uW)

private theorem split_anchor_two_shared_axes {k n : ℕ} {w : Fin k → ℕ} {q : ℕ}
    (rows : Fin (n+1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    (noSmall : ∀ S : Finset (Fin k), S.card ≤ 2 → ¬ winning w q S)
    {B : Finset (Fin k)} {u v a c : Fin k}
    (uB : u ∈ B) (vB : v ∉ B) (aB : a ∈ B) (cB : c ∈ B)
    (ua : u ≠ a) (uc : u ≠ c) (ac : a ≠ c)
    (minB : minimalWinner w q B) (minD : minimalWinner w q Bᶜ)
    (minA : minimalWinner w q ({u,v,a} : Finset (Fin k)))
    (minC : minimalWinner w q ({u,v,c} : Finset (Fin k))) : False := by
  classical
  have uv : u ≠ v := fun h => vB (h ▸ uB)
  have av : a ≠ v := fun h => vB (h ▸ aB)
  have cv : c ≠ v := fun h => vB (h ▸ cB)
  have vD := mem_compl.mpr vB
  have bNe : B ≠ Bᶜ := fun h => (mem_compl.mp (h ▸ uB)) uB
  let A : Finset (Fin k) := {u,v,a}
  let C : Finset (Fin k) := {u,v,c}
  have ins {S T : Finset (Fin k)} {i : Fin k} (bi : i ∈ B) (ti : i ∈ T) (si : i ∉ S) :
      ¬ towardComplement B S T :=
    fun h => si (mem_inter.mp (h.1 (mem_inter.mpr ⟨ti,bi⟩))).1
  have out {S T : Finset (Fin k)} {i : Fin k} (bi : i ∉ B) (si : i ∈ S) (ti : i ∉ T) :
      ¬ towardComplement B S T :=
    fun h => ti (mem_sdiff.mp (h.2 (mem_sdiff.mpr ⟨si,bi⟩))).1
  have nAC : ¬ towardComplement B A C := ins cB (by simp [C]) (by simp [A,uc.symm,cv,ac.symm])
  have nCA : ¬ towardComplement B C A := ins aB (by simp [A]) (by simp [C,ua.symm,av,ac])
  have three (W : Finset (Fin k)) (minW : minimalWinner w q W)
      (aw : ¬ towardComplement B A W) (wa : ¬ towardComplement B W A)
      (cw : ¬ towardComplement B C W) (wc : ¬ towardComplement B W C) : False := by
    apply covering_anchors_avoid_three_incomparable rows complete bound minB minD
      (union_compl B) bNe ![A,C,W]
    · intro j
      fin_cases j <;> first | exact minA | exact minC | exact minW
    · simp
    · intro i j ne
      fin_cases i <;> fin_cases j <;> first
      | exact (ne rfl).elim | exact nAC | exact nCA | exact aw | exact wa | exact cw | exact wc
  have swap_wins {S : Finset (Fin k)} {x y : Fin k} (xS : x ∈ S) (yS : y ∉ S)
      (higher : w x ≤ w y) (win : winning w q S) : winning w q (insert y (S.erase x)) := by
    have weights := sum_erase_add S w xS
    change q ≤ ∑ i ∈ S, w i at win
    change q ≤ ∑ i ∈ insert y (S.erase x), w i
    rw [sum_insert (fun hy => yS (mem_of_mem_erase hy))]
    omega
  rcases le_total (w v) (w u) with vu | uvWeight
  · obtain ⟨W,sub,minW⟩ := minimal_inside (swap_wins vD (fun h => (mem_compl.mp h) uB) vu minD.1)
    have noV : v ∉ W := fun hv => by
      have ht := sub hv
      simp [uv.symm] at ht
    have noA : a ∉ W := fun ha => by
      have ht := sub ha
      simp [ua.symm,aB] at ht
    have noC : c ∉ W := fun hc => by
      have ht := sub hc
      simp [uc.symm,cB] at ht
    exact three W minW
      (out vB (by simp [A]) noV) (ins aB (by simp [A]) noA)
      (out vB (by simp [C]) noV) (ins cB (by simp [C]) noC)
  · obtain ⟨W,sub,minW⟩ := minimal_inside (swap_wins uB vB uvWeight minB.1)
    have noU : u ∉ W := fun hu => by
      have ht := sub hu
      simp [uv] at ht
    have incomparable (x : Fin k) : ¬ towardComplement B {u,v,x} W := by
      intro order
      have subPair : W ⊆ {v,x} := by
        intro i hi
        rcases mem_insert.mp (sub hi) with e | h
        · exact mem_insert.mpr (Or.inl e)
        · have bi := mem_of_mem_erase h
          have iX := (mem_inter.mp (order.1 (mem_inter.mpr ⟨hi,bi⟩))).1
          rcases mem_insert.mp iX with eq | tail
          · exact (noU (eq ▸ hi)).elim
          · exact tail
      have count : W.card ≤ 2 := (card_le_card subPair).trans <|
        (card_insert_le v ({x} : Finset (Fin k))).trans (by simp)
      exact noSmall W count minW.1
    exact three W minW (incomparable a) (ins uB (by simp [A]) noU)
      (incomparable c) (ins uB (by simp [C]) noU)

/-- Complementary optimal anchors cannot coexist with two triples sharing two axes at radius three. -/
private theorem ten_axis_two_shared_axes_excluded {n : ℕ} {w : Fin 10 → ℕ} {q : ℕ}
    (rows : Fin (n+1) → Finset (Fin 10))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    (minimum : ∀ S T, minimalWinner w q S → minimalWinner w q T → 10 ≤ carrierCost 3 S T)
    {A B C : Finset (Fin 10)}
    (minA : minimalWinner w q A) (minB : minimalWinner w q B)
    (minC : minimalWinner w q C) (minD : minimalWinner w q Bᶜ)
    (sA : A.card = 3) (sC : C.card = 3) (share : (A ∩ C).card = 2)
    (evenB : B.card % 2 = 0) (evenD : Bᶜ.card % 2 = 0) : False := by
  classical
  have noSmall (S : Finset (Fin 10)) (size : S.card ≤ 2) : ¬ winning w q S := by
    intro win
    obtain ⟨T,sub,minT⟩ := minimal_inside win
    have tiny := (card_le_card sub).trans size
    have inter := card_le_card (inter_subset_left : T ∩ A ⊆ T)
    have sum := card_union_add_card_inter T A
    have cost := minimum T A minT minA
    unfold carrierCost at cost
    omega
  have largeB : 3 ≤ B.card := by by_contra! h; exact noSmall B (by omega) minB.1
  have largeD : 3 ≤ Bᶜ.card := by by_contra! h; exact noSmall Bᶜ (by omega) minD.1
  have total : B.card + Bᶜ.card = 10 := by simpa using card_add_card_compl B
  obtain ⟨u,v,uv,meet⟩ := card_eq_two.mp share
  have inA (i) (h : i ∈ ({u,v} : Finset (Fin 10))) : i ∈ A := (mem_inter.mp (meet ▸ h)).1
  have inC (i) (h : i ∈ ({u,v} : Finset (Fin 10))) : i ∈ C := (mem_inter.mp (meet ▸ h)).2
  have decompose (S : Finset (Fin 10)) (sS : S.card = 3) (uS : u ∈ S) (vS : v ∈ S) :
      ∃ a, u ≠ a ∧ v ≠ a ∧ S = {u,v,a} := by
    have vRest : v ∈ S.erase u := mem_erase.mpr ⟨uv.symm,vS⟩
    have count := card_erase_of_mem vRest
    rw [card_erase_of_mem uS,sS] at count
    obtain ⟨a,eq⟩ := card_eq_one.mp count
    have aMem : a ∈ (S.erase u).erase v := by rw [eq]; simp
    exact ⟨a,(mem_erase.mp (mem_of_mem_erase aMem)).1.symm,
      (mem_erase.mp aMem).1.symm,by rw [← eq,insert_erase vRest,insert_erase uS]⟩
  obtain ⟨a,ua,va,eqA⟩ := decompose A sA (inA u (by simp)) (inA v (by simp))
  obtain ⟨c,uc,vc,eqC⟩ := decompose C sC (inC u (by simp)) (inC v (by simp))
  have ac : a ≠ c := by
    intro eq
    have mem : a ∈ A ∩ C := mem_inter.mpr ⟨by simp [eqA],by simp [eqC,eq]⟩
    rw [meet] at mem
    simpa [ua.symm,va.symm] using mem
  rw [eqA] at minA
  rw [eqC] at minC
  /- Choose the direction of the orientation after fixing the smaller anchor. -/
  have eliminate (T : Finset (Fin 10))
      (small : T.card = 4) (big : 4 ≤ Tᶜ.card)
      (mT : minimalWinner w q T) (mOther : minimalWinner w q Tᶜ) : False := by
    have outside {S : Finset (Fin 10)} (size : 4 ≤ S.card)
        (minS : minimalWinner w q S) {x y j : Fin 10}
        (xS : x ∈ S) (yS : y ∈ S)
        (m : minimalWinner w q ({x,y,j} : Finset (Fin 10))) : j ∉ S := by
      intro jS
      have sub : ({x,y,j} : Finset (Fin 10)) ⊆ S := by simp [insert_subset_iff,xS,yS,jS]
      have eq := minimal_same_of_subset minS sub m.1
      have a := card_insert_le x ({y,j} : Finset (Fin 10))
      have b := card_insert_le y ({j} : Finset (Fin 10))
      simp at b
      rw [eq] at a
      omega
    have mustInside {x y j : Fin 10} (xT : x ∈ T) (yT : y ∉ T) (xy : x ≠ y)
        (xj : x ≠ j) (yj : y ≠ j)
        (m : minimalWinner w q ({x,y,j} : Finset (Fin 10))) : j ∈ T := by
      by_contra jT
      have size : ({x,y,j} : Finset (Fin 10)).card = 3 := by
        rw [card_insert_of_notMem (by simp [xy,xj]),card_pair yj]
      have inter : ({x,y,j} : Finset (Fin 10)) ∩ T = {x} := by
        simp [insert_inter_of_mem xT, insert_inter_of_notMem yT,singleton_inter_of_notMem jT]
      have cost := minimum _ T m mT
      have sum := card_union_add_card_inter ({x,y,j} : Finset (Fin 10)) T
      unfold carrierCost at cost
      rw [inter,card_singleton] at cost sum
      omega
    by_cases uT : u ∈ T <;> by_cases vT : v ∈ T
    · exact two_shared_axes_on_one_anchor rows complete bound noSmall uT vT
        (outside (by omega) mT uT vT minA) (outside (by omega) mT uT vT minC)
        uv ac mT mOther minA minC
    · exact split_anchor_two_shared_axes rows complete bound noSmall uT vT
        (mustInside uT vT uv ua va minA) (mustInside uT vT uv uc vc minC)
        ua uc ac mT mOther minA minC
    · have swap (j : Fin 10) : ({u,v,j} : Finset (Fin 10)) = {v,u,j} := insert_comm u v _
      rw [swap a] at minA
      rw [swap c] at minC
      exact split_anchor_two_shared_axes rows complete bound noSmall vT uT
        (mustInside vT uT uv.symm va ua minA) (mustInside vT uT uv.symm vc uc minC)
        va vc ac mT mOther minA minC
    · have uOther := mem_compl.mpr uT
      have vOther := mem_compl.mpr vT
      exact two_shared_axes_on_one_anchor rows complete bound noSmall uOther vOther
        (outside big mOther uOther vOther minA) (outside big mOther uOther vOther minC)
        uv ac mOther (by simpa) minA minC
  by_cases sm : B.card = 4
  · exact eliminate B sm (by omega) minB minD
  · have bd : Bᶜ.card = 4 := by omega
    exact eliminate Bᶜ bd (by simpa using (show 4 ≤ B.card by omega)) minD (by simpa)

private theorem one_more_width_count {k r : ℕ} {w : Fin k → ℕ} {q : ℕ}
    {A B C D : Finset (Fin k)} (radius : 3 ≤ r) (width : k = r + 7)
    (acNe : A ≠ C) (mA : minimalWinner w q A) (mC : minimalWinner w q C)
    (parity : A.card % 2 = C.card % 2) (cost : carrierCost r A C = carrierCost r B D)
    (unions : A ∪ C ⊆ B ∪ D) (intersections : B ∩ D ⊂ A ∩ C) :
    let I := ((A ∩ C) \ (B ∩ D)).card
    let P := (A \ C).card + (C \ A).card
    let remainder := (B ∩ D).card + (B ∪ D)ᶜ.card
    (I = 1 ∧ (P = 2 ∨ (P = 4 ∧ remainder = 2) ∨ (P = 6 ∧ remainder = 0))) ∨
      (r = 3 ∧ I = 2 ∧ P = 2 ∧ remainder = 0) := by
  classical
  let I := ((A ∩ C) \ (B ∩ D)).card
  let P := (A \ C).card + (C \ A).card
  let remainder := (B ∩ D).card + (B ∪ D)ᶜ.card
  change (I = 1 ∧ (P = 2 ∨ (P = 4 ∧ remainder = 2) ∨ (P = 6 ∧ remainder = 0))) ∨
    (r = 3 ∧ I = 2 ∧ P = 2 ∧ remainder = 0)
  have iPos : 0 < I := by
    have proper := card_lt_card intersections
    have balance := card_sdiff_add_card_eq_card intersections.subset
    omega
  have aGap := card_lt_card (show A ∩ C ⊂ A from Finset.ssubset_iff_subset_ne.mpr
    ⟨inter_subset_left, fun eq => mC.2 A
      (Finset.ssubset_iff_subset_ne.mpr ⟨eq ▸ inter_subset_right, acNe⟩) mA.1⟩)
  have cGap := card_lt_card (show A ∩ C ⊂ C from Finset.ssubset_iff_subset_ne.mpr
    ⟨inter_subset_right, fun eq => mA.2 C
      (Finset.ssubset_iff_subset_ne.mpr ⟨eq ▸ inter_subset_left, acNe.symm⟩) mC.1⟩)
  have common := card_sdiff_add_card_eq_card intersections.subset
  have a := card_sdiff_add_card_inter A C
  have c : (C \ A).card + (A ∩ C).card = C.card := by
    simpa only [inter_comm C A] using card_sdiff_add_card_inter C A
  have count := card_union_add_card_inter A C
  have gap := card_sdiff_add_card_eq_card unions
  rw [card_pair_optima_of_nested_carriers unions intersections.subset cost] at gap
  have rest : (B ∪ D).card + (B ∪ D)ᶜ.card = k := by
    simpa using card_add_card_compl (B ∪ D)
  change r * I + (A ∪ C).card = (B ∪ D).card at gap
  have total : (r + 1) * I + P + remainder = k := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have size : I ≤ 2 := by
    by_contra! hi
    have large := Nat.mul_le_mul_left (r + 1) hi
    rw [Nat.mul_comm (r + 1) 3, show 3 * (r + 1) = r + r + r + 3 by omega] at large
    omega
  by_cases iOne : I = 1
  · rw [iOne, Nat.mul_one] at total
    exact Or.inl ⟨iOne, by omega⟩
  · have iTwo : I = 2 := by omega
    rw [iTwo, Nat.mul_two] at total
    exact Or.inr ⟨by omega, iTwo, by omega, by omega⟩

private theorem previous_width_exclusion {k n r : ℕ}
    (w : Fin k → ℕ) (q target : ℕ) (rows : Fin (n + 1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    (minimum : ∀ S T, minimalWinner w q S → minimalWinner w q T → target ≤ carrierCost r S T)
    (width : k ≤ r + 6) (radius : 3 ≤ r) (odd : r % 2 = 1)
    (opt : ∃ A B C D, oppositeParityPairsAtCost (r := r) w q target A B C D) : False := by
  by_cases earlier : k ≤ r + 5
  · exact boundary_threshold_excludes_opposite_pairs w q target rows complete bound minimum earlier radius odd opt
  have eq : k = r + 6 := by omega
  have lower := lower_bound_for_opposite_parity_minimal_winner_pairs
    (lower := r + 7) w q target rows complete bound minimum opt radius odd
    (fun _ _ _ _ witness distinct unions intersections =>
      (next_width_nested_obstruction rows complete bound eq radius odd minimum witness
        distinct unions intersections).elim)
  omega

private theorem complementary_single_gained_exclusion {k n : ℕ} {w : Fin k → ℕ} {q : ℕ}
    (rows : Fin (n + 1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    {A B C : Finset (Fin k)} {t : Fin k} (meet : A ∩ C = {t})
    (aSize : 2 ≤ A.card) (cSize : 2 ≤ C.card)
    (mA : minimalWinner w q A) (mC : minimalWinner w q C)
    (mB : minimalWinner w q B) (mD : minimalWinner w q Bᶜ)
    (acPar : A.card % 2 = C.card % 2)
    (bOpp : B.card % 2 ≠ A.card % 2) (dOpp : Bᶜ.card % 2 ≠ A.card % 2) : False := by
  classical
  have ne₁ : A ≠ B := fun e => bOpp (congrArg (fun S : Finset (Fin k) => S.card % 2) e.symm)
  have ne₂ : A ≠ Bᶜ := fun e => dOpp (congrArg (fun S : Finset (Fin k) => S.card % 2) e.symm)
  have ne₃ : C ≠ B := fun e => bOpp ((congrArg (fun S : Finset (Fin k) => S.card % 2) e.symm).trans acPar.symm)
  have ne₄ : C ≠ Bᶜ := fun e => dOpp ((congrArg (fun S : Finset (Fin k) => S.card % 2) e.symm).trans acPar.symm)
  have small {A B C : Finset (Fin k)} (meet : A ∩ C = {t})
      (sizeA : A.card = 2) (sizeC : 2 < C.card)
      (mA : minimalWinner w q A) (mB : minimalWinner w q B)
      (mC : minimalWinner w q C) (mD : minimalWinner w q Bᶜ)
      (neA : A ≠ B) (neC : C ≠ B) (neD : A ≠ Bᶜ) (neE : C ≠ Bᶜ) : False := by
    by_cases tB : t ∈ B
    · exact two_axis_row_pair_obstruction rows complete bound mB mD tB meet sizeA sizeC mA mC neA neC
    · exact two_axis_row_pair_obstruction rows complete bound mD (by simpa) (mem_compl.mpr tB)
        meet sizeA sizeC mA mC neD neE
  by_cases sizeA : A.card = 2
  · by_cases sizeC : C.card = 2
    · have bad : False := by
        have row (x : Fin k) : ({x} : Finset (Fin k)).card = 1 := card_singleton _
        have l : (A \ C).card = 1 := by
          have h := card_sdiff_add_card_inter A C
          rw [meet,sizeA,row] at h
          omega
        have rr : (C \ A).card = 1 := by
          have h := card_sdiff_add_card_inter C A
          rw [inter_comm,meet,sizeC,row] at h
          omega
        have empty : B ∩ Bᶜ = ∅ := by simp
        exact singleton_carriers_impossible w q rows complete bound A B C Bᶜ (by simp) (by simp)
          (by simp [empty,meet]) l rr bOpp dOpp mA mB mC mD
      exact bad
    · exact small meet sizeA (by omega) mA mB mC mD ne₁ ne₃ ne₂ ne₄
  by_cases sizeC : C.card = 2
  · exact small (by rwa [inter_comm]) sizeC (by omega) mC mB mA mD ne₃ ne₁ ne₄ ne₂
  exact complementary_anchors_exclude_single_axis_intersection rows complete bound meet
    ne₁ ne₂ ne₃ ne₄ (by omega) (by omega) mA mC mB mD

private theorem next_seven_nested_obstruction {k n r : ℕ}
    {w : Fin k → ℕ} {q target : ℕ} (rows : Fin (n + 1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    (width : k = r + 7) (rge : 3 ≤ r) (odd : r % 2 = 1)
    (minimum : ∀ S T, minimalWinner w q S → minimalWinner w q T → target ≤ carrierCost r S T)
    {A B C D : Finset (Fin k)} (opt : oppositeParityPairsAtCost (r := r) w q target A B C D)
    (acNe : A ≠ C) (unions : A ∪ C ⊆ B ∪ D) (intersections : B ∩ D ⊂ A ∩ C) : False := by
  classical
  by_cases cover : B ∪ D = univ
  swap
  · have notFull : ¬ univ ⊆ B ∪ D := fun all => cover (subset_antisymm (subset_univ _) all)
    obtain ⟨x,missing⟩ : ∃ x, x ∉ B ∪ D := by
      by_contra! all
      exact notFull (fun j _ => all j)
    have missAll : x ∉ (A ∪ C) ∪ (B ∪ D) := fun hx =>
      missing ((mem_union.mp hx).elim (fun h => unions h) id)
    exact no_opposite_optima_with_missing_axis (limit := r + 6) w q target rows complete bound minimum (by omega)
      (fun _ _ size weights listed every two least p =>
        previous_width_exclusion weights q target listed every two least size rge odd p)
      missAll opt
  obtain ⟨mA,mB,mC,mD,costAC,costBD,acPar,bdPar,abPar⟩ := opt
  have bOpp := abPar.symm
  have dOpp : D.card % 2 ≠ A.card % 2 := by simpa only [← bdPar] using bOpp
  have aGap := card_lt_card (show A ∩ C ⊂ A from Finset.ssubset_iff_subset_ne.mpr
    ⟨inter_subset_left, fun eq => acNe (minimal_same_of_subset mC (eq ▸ inter_subset_right) mA.1)⟩)
  have cGap := card_lt_card (show A ∩ C ⊂ C from Finset.ssubset_iff_subset_ne.mpr
    ⟨inter_subset_right, fun eq => acNe.symm (minimal_same_of_subset mA (eq ▸ inter_subset_left) mC.1)⟩)
  have l := card_sdiff_add_card_inter A C
  have rr : (C \ A).card + (A ∩ C).card = C.card := by
    simpa only [inter_comm C A] using card_sdiff_add_card_inter C A
  have coreCount := card_sdiff_add_card_eq_card intersections.subset
  have count := one_more_width_count rge width acNe mA mC acPar
    (costAC.trans costBD.symm) unions intersections
  simp [cover] at count
  have qMinimum : ∀ S T, minimalWinner w q S → minimalWinner w q T →
      k + r * (B ∩ D).card ≤ carrierCost r S T := by
    have value : carrierCost r B D = k + r * (B ∩ D).card := by simp [carrierCost,cover]
    rw [costBD] at value
    simpa only [← value] using minimum
  have complement (empty : B ∩ D = ∅) : D = Bᶜ := by
    ext i
    rw [mem_compl]
    constructor
    · exact fun iD iB => notMem_empty i (empty ▸ mem_inter.mpr ⟨iB,iD⟩)
    · exact fun iB => (mem_union.mp (cover.symm ▸ mem_univ i)).resolve_left iB
  rcases count with ⟨gain,cases⟩ | ⟨rThree,gain,priv,core0⟩
  · rcases cases with small | ⟨four,coreTwo⟩ | ⟨six,core0⟩
    · exact singleton_carriers_impossible w q rows complete bound A B C D unions intersections.subset
        gain (by omega) (by omega) bOpp dOpp mA mB mC mD
    · obtain ⟨t,ht⟩ := card_eq_one.mp gain
      have tm : t ∈ (A ∩ C) \ (B ∩ D) := ht.symm ▸ mem_singleton_self t
      have meet : A ∩ C = insert t (B ∩ D) := by
        have h := sdiff_union_of_subset intersections.subset
        rw [ht,singleton_union] at h
        exact h.symm
      exact two_common_axes_obstruction rows complete bound rfl cover coreTwo width (by omega)
        (mem_sdiff.mp tm).2 meet (by omega) acPar bOpp dOpp mA mB mC mD qMinimum
    · have eq := complement core0
      have zero : (B ∩ D).card = 0 := by simp [core0]
      have one : (A ∩ C).card = 1 := by omega
      obtain ⟨t,meet⟩ := card_eq_one.mp one
      exact complementary_single_gained_exclusion rows complete bound meet (by omega) (by omega)
        mA mC mB (eq ▸ mD) acPar bOpp (eq ▸ dOpp)
  · have eq := complement core0
    have zero : (B ∩ D).card = 0 := by simp [core0]
    have k10 : k = 10 := by omega
    have two : (A ∩ C).card = 2 := by omega
    have sizeA : A.card = 3 := by omega
    have sizeC : C.card = 3 := by omega
    have evenB : B.card % 2 = 0 := by omega
    have evenD : D.card % 2 = 0 := by omega
    subst r
    subst k
    have minimum' : ∀ S T, minimalWinner w q S → minimalWinner w q T → 10 ≤ carrierCost 3 S T := by
      simpa [core0] using qMinimum
    exact ten_axis_two_shared_axes_excluded rows complete bound minimum'
      mA mB mC (eq ▸ mD) sizeA sizeC two evenB (eq ▸ evenD)

private theorem seven_axis_exclusion {k n r : ℕ} (w : Fin k → ℕ) (q target : ℕ)
    (rows : Fin (n + 1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    (minimum : ∀ S T, minimalWinner w q S → minimalWinner w q T → target ≤ carrierCost r S T)
    (width : k ≤ r + 7) (radius : 3 ≤ r) (odd : r % 2 = 1)
    (opt : ∃ A B C D, oppositeParityPairsAtCost (r := r) w q target A B C D) : False := by
  by_cases previous : k ≤ r + 6
  · exact previous_width_exclusion w q target rows complete bound minimum previous radius odd opt
  have eq : k = r + 7 := by omega
  have lower := lower_bound_for_opposite_parity_minimal_winner_pairs
    (lower := r + 8) w q target rows complete bound minimum opt radius odd
    (fun _ _ _ _ witness distinct unions intersections =>
      (next_seven_nested_obstruction rows complete bound eq radius odd minimum witness
        distinct unions intersections).elim)
  omega

/-- The real grouped maximum gives the same floored tick through radius plus seven axes. -/
theorem threshold_equal_floored_tick_through_seven {k m r : ℕ}
    (w : Fin k → ℕ) (q D : ℕ)
    {M : Finset (Finset (Fin k))} (rows : Fin (m + 1) → ↥M) (onto : Function.Surjective rows)
    (threshold : ∀ S, S ∈ M ↔ minimalWinner w q S)
    (bound : ∀ g, (changes (groupMember rows) g).card ≤ 2)
    (radius : 3 ≤ r) (odd : r % 2 = 1) (width : k ≤ r + 7) :
    ∃ s : ℝ, IsGreatest (realScores M r rows) s ∧
      rectangleTick D r M rows = some (⌊(2 * ((r : ℝ) + 1) * D - (k : ℝ) * r + s) / 2⌋.toNat) := by
  apply threshold_equal_floored_tick_of_pair_exclusion w q D rows onto threshold bound odd
  intro target minimum opt
  let R i := (rows i).val
  have complete (S : Finset (Fin k)) : minimalWinner w q S ↔ ∃ i, R i = S := by
    rw [← threshold]
    constructor
    · intro h
      obtain ⟨i, hi⟩ := onto ⟨S, h⟩
      exact ⟨i, congrArg Subtype.val hi⟩
    · rintro ⟨i, rfl⟩
      exact (rows i).property
  exact seven_axis_exclusion w q target R complete (axis_changes_of_group_changes rows bound)
    minimum width radius odd opt

end D5.S3.Combinatorics.Polycubes.ThresholdSevenTick
