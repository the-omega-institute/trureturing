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

private theorem single_outside_axis_exchange_excluded {k n r : ℕ}
    {w : Fin k → ℕ} {q : ℕ}
    (rows : Fin (n+1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    {A B C D K : Finset (Fin k)} {t z d : Fin k}
    (mA : minimalWinner w q A) (mB : minimalWinner w q B)
    (mC : minimalWinner w q C) (mD : minimalWinner w q D)
    (core : B ∩ D = K) (cover : B ∪ D = univ)
    (tB : t ∈ B) (tK : t ∉ K) (meet : A ∩ C = insert t K)
    (aB : A ∩ B = insert t K) (cOut : C \ B = {z})
    (dD : d ∈ D) (dB : d ∉ B) (dA : d ∉ A) (dC : d ∉ C)
    (minimum : ∀ S T, minimalWinner w q S → minimalWinner w q T →
      k + r * K.card ≤ carrierCost r S T) : False := by
  classical
  have kB : K ⊆ B := core ▸ inter_subset_left
  have sharedOnB : insert t K ⊆ B := insert_subset_iff.mpr ⟨tB,kB⟩
  have tD : t ∉ D := fun h => tK (core ▸ mem_inter.mpr ⟨tB,h⟩)
  have bd : B ≠ D := fun eq => tD (eq ▸ tB)
  have tA : t ∈ A := (mem_inter.mp (meet.symm ▸ mem_insert_self t K)).1
  have tC : t ∈ C := (mem_inter.mp (meet.symm ▸ mem_insert_self t K)).2
  have kA : K ⊆ A := (subset_insert _ _).trans (meet ▸ inter_subset_left)
  have kC : K ⊆ C := (subset_insert _ _).trans (meet ▸ inter_subset_right)
  have loc : z ∈ C \ B := cOut.symm ▸ mem_singleton_self z
  have zC := (mem_sdiff.mp loc).1
  have zB := (mem_sdiff.mp loc).2
  have zA : z ∉ A := fun h => by
    have zz : z ∈ (insert t K : Finset (Fin k)) := meet ▸ mem_inter.mpr ⟨h,zC⟩
    exact zB (sharedOnB zz)
  have missingInside (anchor : Finset (Fin k)) {S T : Finset (Fin k)} {i : Fin k}
      (ib : i ∈ anchor) (it : i ∈ T) (out : i ∉ S) : ¬ towardComplement anchor S T :=
    fun h => out (mem_inter.mp (h.1 (mem_inter.mpr ⟨it,ib⟩))).1
  have missingOutside (anchor : Finset (Fin k)) {S T : Finset (Fin k)} {i : Fin k}
      (ib : i ∉ anchor) (is : i ∈ S) (out : i ∉ T) : ¬ towardComplement anchor S T :=
    fun h => out (mem_sdiff.mp (h.2 (mem_sdiff.mpr ⟨is,ib⟩))).1
  obtain ⟨x,xA,xB⟩ : ∃ x ∈ A, x ∉ B := by
    by_contra! all
    have eq := minimal_same_of_subset mB all mA.1
    have aCore : A ⊆ (insert t K : Finset (Fin k)) := by
      intro i hi
      exact aB ▸ mem_inter.mpr ⟨hi,all i hi⟩
    have bC : B ⊆ C := by
      intro i hi
      have h : i ∈ (insert t K : Finset (Fin k)) := aCore (eq.symm ▸ hi)
      exact (mem_inter.mp (meet.symm ▸ h)).2
    exact zB ((minimal_same_of_subset mC bC mB.1).symm ▸ zC)
  have xC : x ∉ C := fun hx => by
    have h : x ∈ (insert t K : Finset (Fin k)) := meet ▸ mem_inter.mpr ⟨xA,hx⟩
    exact xB (sharedOnB h)
  have excluded (W : Finset (Fin k)) (mW : minimalWinner w q W) (kW : K ⊆ W)
      (aw : ¬ towardComplement B A W) (wa : ¬ towardComplement B W A)
      (cw : ¬ towardComplement B C W) (wc : ¬ towardComplement B W C) : False := by
    apply covering_anchors_avoid_three_incomparable rows complete bound mB mD cover bd ![A,C,W]
    · intro i
      fin_cases i <;> first | exact mA | exact mC | exact mW
    · rw [core]
      intro i
      fin_cases i <;> first | exact kA | exact kC | exact kW
    · intro i j ne
      fin_cases i <;> fin_cases j <;> first
      | exact (ne rfl).elim
      | exact missingOutside B xB xA xC | exact missingOutside B zB zC zA
      | exact aw | exact wa | exact cw | exact wc
  have cost_forces_core {S W : Finset (Fin k)} {a : Fin k}
      (mS : minimalWinner w q S) (mW : minimalWinner w q W)
      (missAxis : ∃ i, i ∉ W ∪ S) (overlap : W ∩ S ⊆ insert a K) : K ⊆ W := by
    intro j jK
    by_contra jW
    have properOverlap : W ∩ S ⊂ insert a K :=
      Finset.ssubset_iff_subset_ne.mpr ⟨overlap, fun eq =>
        jW (mem_inter.mp (eq.symm ▸ mem_insert_of_mem jK)).1⟩
    have small : (W ∩ S).card ≤ K.card :=
      by
        have lt := card_lt_card properOverlap
        have le := card_insert_le a K
        omega
    obtain ⟨i,hi⟩ := missAxis
    have properUnion : W ∪ S ⊂ univ := Finset.ssubset_iff_subset_ne.mpr
      ⟨subset_univ _,fun h => hi (h.symm ▸ mem_univ i)⟩
    have sz := card_lt_card properUnion
    rw [card_univ,Fintype.card_fin] at sz
    have mul := Nat.mul_le_mul_left r small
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
      · have h : i ∈ (insert t K : Finset (Fin k)) := aB ▸ mem_inter.mpr ⟨hiA,hi.1⟩
        exact hi.2 (mem_inter.mp (meet.symm ▸ h)).2
    have shared : W ∩ A ⊆ insert t K := by
      intro i hi
      obtain ⟨iW,iA⟩ := mem_inter.mp hi
      have iB := subB i iW (fun e => dA (e ▸ iA))
      exact aB ▸ mem_inter.mpr ⟨iA,iB⟩
    have ret := cost_forces_core mA mW missing shared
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
      exact iC (kC (core ▸ mem_inter.mpr ⟨iB,mem_of_mem_erase iS⟩))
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
    have ret : K ⊆ W := by
      apply cost_forces_core (a := z) mC mW ⟨d,fun h => (mem_union.mp h).elim (fun hd => dT (sub hd)) dC⟩
      intro i hi
      obtain ⟨iW,iC⟩ := mem_inter.mp hi
      obtain iS | iR := mem_union.mp (sub iW)
      · have iD := mem_of_mem_erase iS
        by_cases iB : i ∈ B
        · exact mem_insert_of_mem (core ▸ mem_inter.mpr ⟨iB,iD⟩)
        · exact mem_insert.mpr (Or.inl (mem_singleton.mp (cOut ▸ mem_sdiff.mpr ⟨iC,iB⟩)))
      · exact ((mem_sdiff.mp iR).2 iC).elim
    obtain ⟨u,uW,uR⟩ : ∃ u ∈ W, u ∈ R := by
      by_contra! none
      have inc : W ⊆ S := fun i hi => (mem_union.mp (sub hi)).resolve_right (none i hi)
      exact mD.2 W (inc.trans_ssubset (erase_ssubset dD)) mW.1
    have uB := (mem_sdiff.mp uR).1
    have uC := (mem_sdiff.mp uR).2
    have uA : u ∉ A := fun h => by
      have hh : u ∈ (insert t K : Finset (Fin k)) := aB ▸ mem_inter.mpr ⟨h,uB⟩
      exact uC (mem_inter.mp (meet.symm ▸ hh)).2
    have tW : t ∉ W := fun h => tT (sub h)
    exact excluded W mW ret (missingInside B uB uW uA) (missingInside B tB tA tW)
      (missingInside B uB uW uC) (missingInside B tB tC tW)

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
    core cover tB tK meet aB cOut hd dB dA dC lower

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
